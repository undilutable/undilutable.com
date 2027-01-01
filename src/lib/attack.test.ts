import assert from "node:assert/strict";
import test from "node:test";
import { attack, DEPOSIT, SOL } from "./attack.ts";

test("the attack works without the locked SOL, and never with it", () => {
  // the worked example in SinglePool.lean
  assert.deepEqual(attack(5n * SOL, 0n), { victim: 7_500_000_000n, attacker: 7_500_000_000n, refused: false });
  for (let c = 0n; c <= 990n; c++) {
    const sent = (c * SOL) / 100n;
    const { victim, attacker } = attack(sent, SOL);
    // `deposit_is_safe`
    assert.ok(DEPOSIT <= victim + (SOL + 1n + sent) / SOL + 1n);
    assert.ok(attacker < 20n);
  }
});
