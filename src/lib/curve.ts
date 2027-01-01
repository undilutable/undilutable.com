/** Raydium's `swap_base_input`, as in LiquidityPool.lean, with a 0.25% fee and no creator fee. */
export type Curve = { x: number; y: number };

const MILLION = 1_000_000;

/** `a` of the first token goes in. Returns the new pool (fees set aside for Raydium are not in it). */
export function swap({ x, y }: Curve, a: number): Curve {
  const fee = Math.ceil((a * 2500) / MILLION);
  const raydium = Math.floor((fee * 120000) / MILLION) + Math.floor((fee * 40000) / MILLION);
  const net = a - fee;
  return { x: x + a - raydium, y: y - Math.floor((net * y) / (x + net)) };
}

const flip = ({ x, y }: Curve): Curve => ({ x: y, y: x });
export const sell = swap;
export const buy = (p: Curve, a: number) => flip(swap(flip(p), a));

/** The single trade that brings the price back to where `from` had it. */
export function goBack(p: Curve, from: Curve): Curve {
  const dear = p.y * from.x > from.y * p.x; // first token costs more than it did
  const trade = dear ? sell : buy;
  const before = (q: Curve) => (q.y * from.x > from.y * q.x) === dear;
  let [lo, hi] = [0, 20 * (dear ? p.x : p.y)]; // enough to move the price 400-fold
  while (hi - lo > 1) {
    const mid = Math.floor((lo + hi) / 2);
    if (before(trade(p, mid))) lo = mid;
    else hi = mid;
  }
  return lo ? trade(p, lo) : p;
}

/** What the pool holds once the price is back at `from`'s, worked out from x * y alone. */
export function settled(p: Curve, from: Curve): Curve {
  const grown = Math.sqrt((p.x / from.x) * (p.y / from.y));
  return { x: from.x * grown, y: from.y * grown };
}
