import assert from "node:assert/strict";
import test from "node:test";
import { deposit, dots, HELD, slash, START, withdraw, yours } from "./pool.ts";

test("deposits and withdrawals never take one of your lamports; slashing does", () => {
  let p = START;
  for (let i = 0; i < 20_000; i++) {
    const n = 1 + Math.floor(Math.random() * 200);
    const q = (Math.random() < 0.5 ? deposit(p, n) : withdraw(p, n)).pool;
    // cross-multiplied, as in Lean's NotDiluted
    assert.ok(BigInt(p.lamports) * BigInt(q.supply) <= BigInt(q.lamports) * BigInt(p.supply));
    assert.ok(yours(q) >= yours(p));
    assert.ok(q.supply >= HELD);
    p = q.lamports > 1e6 ? START : q;
  }
  assert.ok(yours(slash(START).pool) < yours(START));
  assert.equal(dots(0, 1300, 1300).split("M").length - 1, 1300); // one dot per lamport
});
