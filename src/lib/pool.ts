/** The pool maths from Undilutable.lean in stake-pool-lean, on numbers small enough to draw every lamport. */
export type Pool = { lamports: number; supply: number };
export type Step = { pool: Pool; note: string };

/** Tokens held by "you", who never moves. */
export const HELD = 100;
export const START: Pool = { lamports: 1300, supply: 1000 };

/** What the program would pay for your tokens: `payoutFor` in the proof. */
export const yours = (p: Pool) => Math.floor((HELD * p.lamports) / p.supply);

const f = (n: number) => n.toLocaleString("en-US", { maximumFractionDigits: 2 });

export function deposit(p: Pool, x: number): Step {
  const exact = (x * p.supply) / p.lamports;
  const minted = Math.floor(exact);
  if (minted === 0) return { pool: p, note: "Too small. The program refused it." };
  return {
    pool: { lamports: p.lamports + x, supply: p.supply + minted },
    note: `${f(x)} lamports in. Worth ${f(exact)} tokens, given ${f(minted)}.`,
  };
}

export function withdraw(p: Pool, tokens: number): Step {
  const t = Math.min(tokens, p.supply - HELD); // your tokens are not theirs to burn
  const exact = (t * p.lamports) / p.supply;
  const paid = Math.floor(exact);
  if (paid === 0) return { pool: p, note: "Everyone else has left. Yours are still here." };
  return {
    pool: { lamports: p.lamports - paid, supply: p.supply - t },
    note: `${f(t)} tokens cashed in. Worth ${f(exact)} lamports, paid ${f(paid)}.`,
  };
}

/** Not covered by the theorem: the pool itself loses stake. */
export function slash(p: Pool): Step {
  const lost = Math.ceil(p.lamports * 0.05);
  return {
    pool: { ...p, lamports: p.lamports - lost },
    note: `Slashed. The pool lost ${f(lost)} lamports. The proof doesn’t cover this.`,
  };
}

/** Where lamport `i` sits: packed like sunflower seeds in a 1000 x 1000 box. */
export function spot(i: number, total: number): [number, number] {
  const r = (490 / Math.sqrt(Math.max(total, 1700))) * Math.sqrt(i + 0.5);
  const a = i * 2.399963;
  return [500 + r * Math.cos(a), 500 + r * Math.sin(a)];
}

/** Lamports `from`..`to` as an SVG path of round-capped points. */
export function dots(from: number, to: number, total: number): string {
  let d = "";
  for (let i = from; i < to; i++) {
    const [x, y] = spot(i, total);
    d += `M${Math.round(x)} ${Math.round(y)}h0`;
  }
  return d;
}
