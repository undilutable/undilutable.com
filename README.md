# undilutable.com

The Undilutable website, built with Astro. To add a proof, add an entry to
`src/lib/proofs.ts` and give it a page.

```sh
npm install
npm run dev
```

Deploy with `vercel deploy --prod`. `src/Undilutable.lean` is a copy of the file in
the `stake-pool-lean` repo; copy it again whenever the proof changes.
Likewise `src/Alpenglow.lean`, `src/SinglePool.lean` and `src/LiquidityPool.lean` are copies
of the files in `alpenglow-lean`, `single-pool-lean` and `liquidity-pool-lean`.
