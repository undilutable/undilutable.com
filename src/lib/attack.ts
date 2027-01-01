/** The first-deposit attack, with the two pricing functions from SinglePool.lean. All amounts are lamports. */
export const SOL = 1_000_000_000n;
export const DEPOSIT = 10n * SOL;

export type Outcome = { victim: bigint; attacker: bigint; refused: boolean };

/** You deposit 1 lamport for 1 token and send `sent` more. Then someone deposits 10 SOL, and both cash out. */
export function attack(sent: bigint, locked: bigint): Outcome {
  const nav = locked + 1n + sent;
  const supply = locked + 1n;
  const minted = (DEPOSIT * supply) / nav;
  if (minted === 0n) return { victim: DEPOSIT, attacker: nav / supply, refused: true };
  const worth = (tokens: bigint) => (tokens * (nav + DEPOSIT)) / (supply + minted);
  return { victim: worth(minted), attacker: worth(1n), refused: false };
}
