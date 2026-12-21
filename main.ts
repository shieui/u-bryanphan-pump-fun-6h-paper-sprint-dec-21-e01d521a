// Pump.fun 6H paper sprint bot: buy the dip, with hard exits.
//
// Idea: on a bonding curve, chasing a burst of buying means buying the local
// top after latency and fees. Instead we wait for a coin that ran up, fell
// 40-65% from its recent high, still holds most of its peak real SOL reserve
// (liquidity has not drained away), and shows several distinct buyers stepping
// back in. We buy that dip in modest size (never above the reply cap of 1% of
// the curve's real SOL reserve), then leave on a take-profit, a stop loss, a
// trailing stop once the trade has worked, or a time limit - whichever comes
// first. One entry per coin keeps the book diversified across mints; late in
// the window, if closed round trips still lag the 20-coin guardrail, tiny
// probe trades on liquid curves top it up.
//
// Deterministic: no clock, no randomness, no I/O beyond the SDK wire. Every
// decision is a pure function of the batches received so far.

import { LAMPORTS_PER_SOL, runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

const SOL = Number(LAMPORTS_PER_SOL);

// Entry filters: buy a sharp dip from a recent high while buyers step back in.
const MIN_AGE_SLOTS = 500; // skip the chaotic first moments after creation
const HIGH_WINDOW_SLOTS = 2500; // lookback for the recent high
const DIP_MIN = 0.4; // price at least this far below the recent high
const DIP_MAX = 0.65; // further than this is a collapse, not a dip
const MIN_REAL_SHARE_OF_PEAK = 0.55; // liquidity must not have drained away since the high
const FLOW_WINDOW_SLOTS = 40; // recent tape that must show buyers returning
const MIN_NET_FLOW_SOL = 0; // net SOL bought inside the flow window
const MIN_BUYS = 3;
const MIN_BUYERS = 3; // distinct wallets, so one wallet cannot fake demand
const MIN_REAL_SOL = 5; // curve must hold real SOL (also makes the size cap usable)
const MAX_REAL_SOL = 60;
const STAKE_SOL = 0.25;
const MIN_BUY_SOL = 0.05;
const BUY_SLIPPAGE_BPS = 900;
const SELL_SLIPPAGE_BPS = 3000;

// Exit rules, as fractions of entry cost (liquidation value over cost).
const TAKE_PROFIT = 0.15;
const STOP_LOSS = -0.08;
const TRAIL_ARM = 0.06; // trailing stop arms once up this much
const TRAIL_DROP = 0.05; // ...and exits this far below the peak value
const MAX_HOLD_SLOTS = 800;

// Guardrail probes: late in the window, top up closed round trips toward 24
// distinct coins, safely above the 20-coin minimum.
const PROBE_SOL = 0.02;
const PROBE_MIN_REAL_SOL = 2.5;

interface TapeTrade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
  realSol: number;
}

interface Coin {
  createdSlot: number | null;
  trades: TapeTrade[];
  lastPrice: number;
}

interface HeldInfo {
  entrySlot: number;
  peakRatio: number;
  probe: boolean;
}

const coins = new Map<Pubkey, Coin>();
const heldInfo = new Map<Pubkey, HeldInfo>();
const attempted = new Set<Pubkey>(); // one real entry per coin
const pendingBuy = new Set<Pubkey>();
const pendingSell = new Set<Pubkey>();
const closedCoins = new Set<Pubkey>(); // distinct mints with a filled sell
let firstSlot: number | null = null;

function coinOf(mint: Pubkey): Coin {
  let c = coins.get(mint);
  if (c === undefined) {
    c = { createdSlot: null, trades: [], lastPrice: 0 };
    coins.set(mint, c);
  }
  return c;
}

function priceOf(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken === 0n) return 0;
  return Number(virtualQuote) / Number(virtualToken);
}

/** Estimated SOL received for selling the whole position now, fees included. */
function liquidationSol(state: BotState, mint: Pubkey): number | null {
  const pos = state.positions.get(mint);
  const curve = state.curves.get(mint);
  if (pos === undefined || curve === undefined || pos.token_amount === 0n) return null;
  const tokens = Number(pos.token_amount);
  const vq = Number(curve.virtual_quote_reserves) / SOL;
  const vt = Number(curve.virtual_token_reserves);
  if (vt <= 0) return null;
  const gross = (vq * tokens) / (vt + tokens);
  return gross * 0.9875 - Number(state.txFeeLamports()) / SOL;
}

function recordEvents(batch: Batch): Pubkey[] {
  const touched: Pubkey[] = [];
  const seen = new Set<Pubkey>();
  for (const e of batch.events) {
    const c = coinOf(e.mint);
    if (e.event === 'CreateEvent') {
      c.createdSlot = e.slot;
      c.lastPrice = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
    } else if (e.event === 'TradeEvent') {
      const price = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
      c.lastPrice = price;
      c.trades.push({
        slot: e.slot,
        buy: e.is_buy,
        sol: Number(BigInt(e.quote_amount)) / SOL,
        user: e.user,
        price,
        realSol: Number(BigInt(e.real_quote_reserves)) / SOL,
      });
      if (c.trades.length > 2500) c.trades.splice(0, c.trades.length - 2500);
    }
    if (!seen.has(e.mint)) {
      seen.add(e.mint);
      touched.push(e.mint);
    }
  }
  for (const fill of batch.fills) {
    if (fill.side === 'buy') {
      pendingBuy.delete(fill.mint);
      if (fill.status === 'filled' && !heldInfo.has(fill.mint)) {
        heldInfo.set(fill.mint, { entrySlot: fill.slot, peakRatio: 1, probe: false });
      }
    } else {
      pendingSell.delete(fill.mint);
      if (fill.status === 'filled') {
        closedCoins.add(fill.mint);
        heldInfo.delete(fill.mint);
      }
    }
  }
  return touched;
}

function dipOk(c: Coin, slot: number, realSol: number): boolean {
  if (c.createdSlot === null || slot - c.createdSlot < MIN_AGE_SLOTS) return false;
  if (c.lastPrice <= 0) return false;
  let high = 0;
  let peakReal = 0;
  let net = 0;
  let buys = 0;
  const buyers = new Set<string>();
  let lastBuy = false;
  for (const t of c.trades) {
    if (t.slot >= slot - HIGH_WINDOW_SLOTS) {
      if (t.price > high) high = t.price;
      if (t.realSol > peakReal) peakReal = t.realSol;
    }
    if (t.slot >= slot - FLOW_WINDOW_SLOTS) {
      net += t.buy ? t.sol : -t.sol;
      if (t.buy) {
        buys += 1;
        buyers.add(t.user);
      }
      lastBuy = t.buy;
    }
  }
  if (high <= 0) return false;
  const dip = 1 - c.lastPrice / high;
  if (dip < DIP_MIN || dip > DIP_MAX) return false;
  if (peakReal > 0 && realSol < MIN_REAL_SHARE_OF_PEAK * peakReal) return false;
  if (!lastBuy || buys < MIN_BUYS || buyers.size < MIN_BUYERS) return false;
  if (net < MIN_NET_FLOW_SOL) return false;
  return true;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    if (firstSlot === null) firstSlot = batch.slot;
    const touched = recordEvents(batch);
    const orders: OrderInput[] = [];
    const maxOrders = state.hello.caps.max_orders_per_batch;

    // Exits first: they free position slots for fresh entries.
    for (const [mint, pos] of state.positions) {
      if (orders.length >= maxOrders) break;
      if (pendingSell.has(mint)) continue;
      const info = heldInfo.get(mint);
      const value = liquidationSol(state, mint);
      const cost = Number(pos.cost_lamports) / SOL;
      let exit = false;
      if (info?.probe) exit = true;
      if (value !== null && cost > 0) {
        const ratio = value / cost;
        if (info !== undefined && ratio > info.peakRatio) info.peakRatio = ratio;
        if (ratio >= 1 + TAKE_PROFIT) exit = true;
        if (ratio <= 1 + STOP_LOSS) exit = true;
        if (info !== undefined && info.peakRatio >= 1 + TRAIL_ARM && ratio <= info.peakRatio - TRAIL_DROP) exit = true;
      }
      if (info !== undefined && batch.slot - info.entrySlot >= MAX_HOLD_SLOTS) exit = true;
      if (exit) {
        orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
        pendingSell.add(mint);
      }
    }

    // Entries on coins that traded in this batch.
    let slotsFree = state.hello.caps.max_open_positions - state.committedPositionCount();
    let free = state.freeCashLamports();
    const tx = state.txFeeLamports();
    const elapsed = batch.slot - (firstSlot ?? batch.slot);
    const probeDue = elapsed > 60000 && closedCoins.size < 24;

    for (const mint of touched) {
      if (orders.length >= maxOrders || slotsFree <= 0) break;
      if (state.positions.has(mint) || pendingBuy.has(mint) || pendingSell.has(mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const realSol = Number(curve.real_quote_reserves) / SOL;
      const cap = state.maxBuyLamports(mint);
      const c = coinOf(mint);

      const isProbe = probeDue && !closedCoins.has(mint) && realSol >= PROBE_MIN_REAL_SOL;
      if (!attempted.has(mint) && realSol >= MIN_REAL_SOL && realSol <= MAX_REAL_SOL && dipOk(c, batch.slot, realSol)) {
        const stake = BigInt(Math.round(STAKE_SOL * SOL));
        const amount = cap < stake ? cap : stake;
        if (amount >= BigInt(Math.round(MIN_BUY_SOL * SOL)) && free >= amount + tx) {
          orders.push({ side: 'buy', mint, quote_lamports: amount, max_slippage_bps: BUY_SLIPPAGE_BPS });
          attempted.add(mint);
          pendingBuy.add(mint);
          heldInfo.set(mint, { entrySlot: batch.slot, peakRatio: 1, probe: false });
          free -= amount + tx;
          slotsFree -= 1;
          continue;
        }
      }
      if (isProbe) {
        const stake = BigInt(Math.round(PROBE_SOL * SOL));
        const amount = cap < stake ? cap : stake;
        if (amount >= BigInt(Math.round(0.012 * SOL)) && free >= amount + tx) {
          orders.push({ side: 'buy', mint, quote_lamports: amount, max_slippage_bps: BUY_SLIPPAGE_BPS });
          pendingBuy.add(mint);
          heldInfo.set(mint, { entrySlot: batch.slot, peakRatio: 1, probe: true });
          free -= amount + tx;
          slotsFree -= 1;
        }
      }
    }
    return orders;
  },
});
