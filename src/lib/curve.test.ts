import assert from "node:assert/strict";
import test from "node:test";
import { buy, type Curve, goBack, sell, settled } from "./curve.ts";

const START: Curve = { x: 1_000_000, y: 10_000_000 };

test("matches LiquidityPool.lean", () => {
  // from `swapIn usual` in Lean, on the same pool
  assert.deepEqual(sell(START, 200_000), { x: 1_199_920, y: 8_336_808 });
  assert.deepEqual(buy(START, 2_000_000), { x: 833_681, y: 11_999_200 });
});

test("x * y never falls, and at the old price there is no less of either token", () => {
  for (let run = 0; run < 2000; run++) {
    let p = START;
    for (let i = 0; i < 12; i++) {
      const q = (Math.random() < 0.5 ? buy : sell)(p, 1 + Math.floor(Math.random() * p.x * 0.3));
      assert.ok(BigInt(q.x) * BigInt(q.y) >= BigInt(p.x) * BigInt(p.y));
      assert.ok(settled(q, START).x >= settled(p, START).x * (1 - 1e-12));
      p = q;
    }
    const end = goBack(p, START);
    assert.ok(Math.abs((end.y * START.x) / (START.y * end.x) - 1) < 1e-5);
    // goBack lands within rounding of the old price, so allow that much
    assert.ok(end.x >= START.x * (1 - 1e-5) && end.y >= START.y * (1 - 1e-5));
  }
});
