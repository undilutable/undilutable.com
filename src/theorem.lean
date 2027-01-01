theorem undilutable {h : Nat} {p q : Pool} (st : Steps h p q) (h0 : 0 < h)
    (hp : h ≤ p.supply) (hL : p.lamports ≤ u64Max)
    (hS : p.supply ≤ u64Max) (hS' : q.supply ≤ u64Max) :
    ∃ before after, p.payoutFor h = some before ∧ q.payoutFor h = some after ∧
      before ≤ after
