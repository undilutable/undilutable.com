/** One entry per proof, in the order they are shown. To add one: add it here, and give it a page. */
export const proofs = [
  {
    href: "/stake-pool",
    subject: "SPL Stake Pool",
    question: "Can other people dilute your stake pool tokens?",
    answer: "Not by depositing or withdrawing.",
  },
  {
    href: "/single-pool",
    subject: "SPL Single Pool",
    question: "Can an attacker rob the next person to deposit?",
    answer: "Not here. 1 SOL stays locked in the pool forever, and that stops the attack.",
  },
  {
    href: "/liquidity-pool",
    subject: "Raydium CP-Swap",
    question: "Can traders drain your share of a liquidity pool?",
    answer: "No. If the price comes back, you have at least as much of both tokens.",
  },
  {
    href: "/alpenglow",
    subject: "Alpenglow",
    question: "If Alpenglow forks, can you prove who cheated?",
    answer: "In the same slot, always. Across slots, not from the cheater’s votes alone.",
  },
];
export const repoOf = (href: string) => `https://github.com/undilutable${href}-lean`;
