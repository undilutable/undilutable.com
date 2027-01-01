# undilutable.com

The Undilutable website, built with Astro.

```sh
npm install
npm run dev
```

Deploy with `vercel deploy --prod`. `src/Undilutable.lean` is a copy of the file in
the `stake-pool-lean` repo; copy it again whenever the proof changes.
`src/Alpenglow.lean` is the Alpenglow proof itself; it has no repo of its own. Check it with
`lean src/Alpenglow.lean` (Lean 4.36.0).
