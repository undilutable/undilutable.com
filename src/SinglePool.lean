/-!
# Single Pool: nobody can dilute you

SPL Single Pool gives one validator its own stake pool. No deposit, withdrawal
or reward, in any order, can lower what another holder's tokens are worth. And
nobody can rig the price so that the next stake deposit is rounded down to little.

Modelled on solana-program/single-pool @ f2f03f8bb672099d647756d314f2fc72c2dd7b03
(`program/src/processor.rs`).

Integers are `Nat`, with the Rust range checks written out: `none` is an aborted
transaction. Checks that can only abort (accounts, activation state, minimum
delegation) are left out, so the model accepts at least what the program accepts.

Not covered: losses (slashing), the stake and token programs, who may sign, and
a token supply within 1 SOL of the `u64` limit, where the program's sum saturates.
-/

namespace SinglePool

/-! ## Rust integer semantics -/

def u64Max : Nat := 18446744073709551615
def u128Max : Nat := 340282366920938463463374607431768211455

def ck64 (n : Nat) : Option Nat := if n ≤ u64Max then some n else none
def ck128 (n : Nat) : Option Nat := if n ≤ u128Max then some n else none

/-! ## The program -/

/-- `PHANTOM_TOKEN_AMOUNT`: one SOL of tokens that nobody owns, standing for the
stake locked in the pool for good. -/
def phantom : Nat := 1000000000

/-- `nav` is `pool_net_asset_value`: the lamports in both pool accounts, less rent.
`minted` is the real token supply. -/
structure Pool where
  nav : Nat
  minted : Nat
deriving DecidableEq, Repr

/-- `check_pool_mint_with_supply`: the supply every calculation uses. -/
def Pool.supply (p : Pool) : Nat := p.minted + phantom

/-- `calculate_deposit_amount`. -/
def tokensFor (supply nav deposit : Nat) : Option Nat :=
  if nav > 0 ∧ supply > 0 then do
    ck64 ((← ck128 (deposit * supply)) / nav)
  else some deposit

/-- `calculate_withdraw_amount`. -/
def payoutFor (supply nav tokens : Nat) : Option Nat := do
  let n ← ck128 (tokens * nav)
  if n ≥ supply ∧ supply > 0 then ck64 (n / supply) else some 0

/-- `process_deposit_stake`: the new pool, and the tokens minted. -/
def Pool.depositStake (p : Pool) (lamports : Nat) : Option (Pool × Nat) := do
  let new ← tokensFor p.supply p.nav lamports
  if new = 0 then none else
    let nav ← ck64 (p.nav + lamports)
    let _ ← ck64 (p.supply + new)
    some (⟨nav, p.minted + new⟩, new)

/-- `process_deposit_sol`: the same, less a 1% fee that is simply never minted. -/
def Pool.depositSol (p : Pool) (lamports : Nat) : Option (Pool × Nat) := do
  let raw ← tokensFor p.supply p.nav lamports
  let fee := (← ck64 (raw * 100)) / 10000
  if fee = 0 then none else
    let nav ← ck64 (p.nav + lamports)
    let _ ← ck64 (p.supply + (raw - fee))
    some (⟨nav, p.minted + (raw - fee)⟩, raw - fee)

/-- `process_withdraw_stake`: the new pool, and the lamports paid out. -/
def Pool.withdraw (p : Pool) (tokens : Nat) : Option (Pool × Nat) := do
  let out ← payoutFor p.supply p.nav tokens
  if out = 0 then none else
    if tokens ≤ p.minted ∧ out ≤ p.nav then
      some (⟨p.nav - out, p.minted - tokens⟩, out)
    else none

/-- Everything that changes the pool's value or supply. `ReplenishPool` only moves
lamports between the pool's own two accounts, so it changes neither. -/
inductive Op where
  | depositStake (lamports : Nat)
  | depositSol (lamports : Nat)
  | withdraw (tokens : Nat)
  /-- Staking rewards, or lamports anyone sends to the pool. -/
  | reward (lamports : Nat)

def Pool.step (p : Pool) : Op → Option Pool
  | .depositStake x => (p.depositStake x).map (·.1)
  | .depositSol x => (p.depositSol x).map (·.1)
  | .withdraw t => (p.withdraw t).map (·.1)
  | .reward r => (ck64 (p.nav + r)).map (⟨·, p.minted⟩)

def Pool.run (p : Pool) : List Op → Option Pool
  | [] => some p
  | op :: ops => do (← p.step op).run ops

/-! ## Arithmetic -/

theorem ck64_some {n m} (h : ck64 n = some m) : m = n := by
  unfold ck64 at h; split at h <;> simp_all
theorem ck128_some {n m} (h : ck128 n = some m) : m = n := by
  unfold ck128 at h; split at h <;> simp_all

theorem supply_pos (p : Pool) : 0 < p.supply := by
  unfold Pool.supply phantom; omega

/-- Minting rounds against the depositor. -/
theorem tokensFor_le {s n d k} (h : tokensFor s n d = some k) (hs : 0 < s) :
    k * n ≤ d * s := by
  unfold tokensFor at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hk⟩ := h
    rw [ck64_some hk, ck128_some hm]
    exact Nat.div_mul_le_self _ _
  · have : n = 0 := by omega
    subst this; simp

/-- Payouts round against the person leaving. -/
theorem payoutFor_le {s n t w} (h : payoutFor s n t = some w) : w * s ≤ t * n := by
  unfold payoutFor at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, hw⟩ := h
  have hm := ck128_some hm
  split at hw
  · rw [ck64_some hw, hm]; exact Nat.div_mul_le_self _ _
  · simp at hw; subst hw; simp

/-- Adding `d` lamports and at most the fair number of tokens. -/
theorem grow {n s d k : Nat} (h : k * n ≤ d * s) : n * (s + k) ≤ (n + d) * s := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm n k]; omega

/-- Burning `t` tokens for at most their fair share. -/
theorem shrink {n s t w : Nat} (h : w * s ≤ t * n) : n * (s - t) ≤ (n - w) * s := by
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm n t]; omega

/-! ## One step -/

theorem depositStake_some {p q : Pool} {x k} (h : p.depositStake x = some (q, k)) :
    tokensFor p.supply p.nav x = some k ∧ q = ⟨p.nav + x, p.minted + k⟩ := by
  unfold Pool.depositStake at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨new, hnew, h⟩ := h
  split at h
  · simp at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨nav, hnav, _, _, h⟩ := h
    have := ck64_some hnav
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hnew, by rw [this]⟩

theorem depositSol_some {p q : Pool} {x k} (h : p.depositSol x = some (q, k)) :
    ∃ raw, tokensFor p.supply p.nav x = some raw ∧ k ≤ raw ∧
      q = ⟨p.nav + x, p.minted + k⟩ := by
  unfold Pool.depositSol at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨raw, hraw, m, _, h⟩ := h
  split at h
  · simp at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨nav, hnav, _, _, h⟩ := h
    have := ck64_some hnav
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨raw, hraw, Nat.sub_le _ _, by rw [this]⟩

theorem withdraw_some {p q : Pool} {t w} (h : p.withdraw t = some (q, w)) :
    w * p.supply ≤ t * p.nav ∧ t ≤ p.minted ∧ q = ⟨p.nav - w, p.minted - t⟩ := by
  unfold Pool.withdraw at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨out, hout, h⟩ := h
  split at h
  · simp at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨payoutFor_le hout, hc.1, rfl⟩
    · simp at h

/-- No single action lowers the value of a token (`nav / supply`). -/
theorem step_value {p q : Pool} {op : Op} (h : p.step op = some q) :
    p.nav * q.supply ≤ q.nav * p.supply := by
  have hs := supply_pos p
  cases op with
  | depositStake x =>
    simp only [Pool.step, Option.map_eq_some_iff] at h
    obtain ⟨⟨q', k⟩, h, rfl⟩ := h
    obtain ⟨hk, rfl⟩ := depositStake_some h
    have := grow (tokensFor_le hk hs)
    simp only [Pool.supply] at this ⊢
    rwa [Nat.add_right_comm]
  | depositSol x =>
    simp only [Pool.step, Option.map_eq_some_iff] at h
    obtain ⟨⟨q', k⟩, h, rfl⟩ := h
    obtain ⟨raw, hraw, hle, rfl⟩ := depositSol_some h
    have := grow (Nat.le_trans (Nat.mul_le_mul_right p.nav hle) (tokensFor_le hraw hs))
    simp only [Pool.supply] at this ⊢
    rwa [Nat.add_right_comm]
  | withdraw t =>
    simp only [Pool.step, Option.map_eq_some_iff] at h
    obtain ⟨⟨q', w⟩, h, rfl⟩ := h
    obtain ⟨hw, ht, rfl⟩ := withdraw_some h
    have := shrink hw
    have e : p.minted - t + phantom = p.minted + phantom - t := by omega
    simp only [Pool.supply] at this ⊢
    rwa [e]
  | reward r =>
    simp only [Pool.step, Option.map_eq_some_iff] at h
    obtain ⟨n, hn, rfl⟩ := h
    have := ck64_some hn
    subst this
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-! ## The theorems -/

/-- What `tokens` are worth in lamports, rounded down. -/
def Pool.worth (p : Pool) (tokens : Nat) : Nat := tokens * p.nav / p.supply

/-- `worth` is exactly what the program would pay out. -/
theorem payout_eq_worth {p : Pool} {t w} (h : payoutFor p.supply p.nav t = some w) :
    w = p.worth t := by
  unfold payoutFor at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, hw⟩ := h
  have hm := ck128_some hm
  subst hm
  have hs := supply_pos p
  split at hw
  · exact ck64_some hw
  · simp at hw; subst hw
    exact (Nat.div_eq_of_lt (by omega)).symm

/-- **The value of a token never falls**, whatever anyone does, in any order. -/
theorem value_never_falls {p q : Pool} {ops : List Op} (h : p.run ops = some q) :
    p.nav * q.supply ≤ q.nav * p.supply := by
  induction ops generalizing p with
  | nil => simp [Pool.run] at h; subst h; exact Nat.le_refl _
  | cons op ops ih =>
    simp only [Pool.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    have h1 := step_value hm
    have h2 := ih h
    refine Nat.le_of_mul_le_mul_right ?_ (supply_pos m)
    calc p.nav * q.supply * m.supply
        = p.nav * m.supply * q.supply := Nat.mul_right_comm _ _ _
      _ ≤ m.nav * p.supply * q.supply := Nat.mul_le_mul_right _ h1
      _ = m.nav * q.supply * p.supply := Nat.mul_right_comm _ _ _
      _ ≤ q.nav * m.supply * p.supply := Nat.mul_le_mul_right _ h2
      _ = q.nav * p.supply * m.supply := Nat.mul_right_comm _ _ _

/-- **Nobody can dilute you.** Hold `mine` tokens and do nothing: after any run of
other people's actions, they are worth at least as many lamports as before. -/
theorem undilutable {p q : Pool} {ops : List Op} (mine : Nat)
    (h : p.run ops = some q) : p.worth mine ≤ q.worth mine := by
  unfold Pool.worth
  rw [Nat.le_div_iff_mul_le (supply_pos q)]
  refine Nat.le_of_mul_le_mul_right ?_ (supply_pos p)
  calc mine * p.nav / p.supply * q.supply * p.supply
      = mine * p.nav / p.supply * p.supply * q.supply := Nat.mul_right_comm _ _ _
    _ ≤ mine * p.nav * q.supply := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = mine * (p.nav * q.supply) := Nat.mul_assoc _ _ _
    _ ≤ mine * (q.nav * p.supply) := Nat.mul_le_mul_left _ (value_never_falls h)
    _ = mine * q.nav * p.supply := (Nat.mul_assoc _ _ _).symm

/-- **No free money.** Deposit stake and withdraw straight away, and you get back
at most what you put in. -/
theorem no_free_money {p q r : Pool} {x k w} (hd : p.depositStake x = some (q, k))
    (hw : q.withdraw k = some (r, w)) : w ≤ x := by
  obtain ⟨hk, rfl⟩ := depositStake_some hd
  obtain ⟨hw, -, -⟩ := withdraw_some hw
  have hk := tokensFor_le hk (supply_pos p)
  refine Nat.le_of_mul_le_mul_right ?_ (supply_pos ⟨p.nav + x, p.minted + k⟩)
  refine Nat.le_trans hw ?_
  simp only [Pool.supply] at hk ⊢
  rw [Nat.mul_add, Nat.add_right_comm, Nat.mul_add, Nat.mul_comm x k]
  omega

/-- Minting rounds down by less than one token. -/
theorem tokensFor_lt {s n d k} (h : tokensFor s n d = some k) (hs : 0 < s) (hn : 0 < n) :
    d * s < (k + 1) * n := by
  unfold tokensFor at h
  rw [ite_eq_left ⟨hn, hs⟩] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, hk⟩ := h
  rw [ck64_some hk, ck128_some hm, Nat.mul_comm _ n]
  exact Nat.lt_mul_div_succ _ hn

/-- **The next depositor can't be robbed.** In some pools an attacker can push the
price of a token so high that the next deposit is rounded down by a fortune. Here,
whatever was done to the pool first, a stake deposit of `x` is worth at least `x`
less a billionth of the pool and one lamport, because `phantom` is a billion. -/
theorem deposit_is_safe {p q : Pool} {x k} (hn : 0 < p.nav)
    (h : p.depositStake x = some (q, k)) :
    x ≤ q.worth k + p.nav / phantom + 1 := by
  obtain ⟨hk, rfl⟩ := depositStake_some h
  have hk := tokensFor_lt hk (supply_pos p) hn
  have hph : 0 < phantom := by decide
  have hS : phantom ≤ p.minted + k + phantom := by omega
  have e : Pool.worth ⟨p.nav + x, p.minted + k⟩ k
      = k * (p.nav + x) / (p.minted + k + phantom) := rfl
  rw [e]
  simp only [Pool.supply] at hk
  have a := Nat.lt_mul_div_succ (k * (p.nav + x)) (Nat.lt_of_lt_of_le hph hS)
  have b := Nat.lt_mul_div_succ p.nav hph
  generalize k * (p.nav + x) / (p.minted + k + phantom) = w at a ⊢
  generalize p.nav / phantom = c at b ⊢
  have b := Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right (c + 1) hS)
  have t : x * (p.minted + k + phantom) < (w + 1 + (c + 1)) * (p.minted + k + phantom) := by
    have e1 : x * (p.minted + k + phantom) = x * (p.minted + phantom) + k * x := by
      rw [Nat.add_right_comm, Nat.mul_add, Nat.mul_comm x k]
    have e2 : (k + 1) * p.nav = k * p.nav + p.nav := Nat.succ_mul _ _
    have e3 : k * (p.nav + x) = k * p.nav + k * x := Nat.mul_add _ _ _
    rw [Nat.add_mul (w + 1), Nat.mul_comm (w + 1), Nat.mul_comm (c + 1)]
    omega
  have := Nat.lt_of_mul_lt_mul_right t
  omega

/-! ## The model really runs

A new pool holds 1 SOL and no real tokens. Deposits, a reward and a withdrawal go
through, and a holder of 5 SOL of tokens ends up with more. -/

example : (Pool.mk 1000000000 0).run [.depositStake 5000000000, .reward 300000007,
    .depositSol 2000000000, .withdraw 1000000000] = some ⟨7247463774, 5885714283⟩ := by decide

/-- Without the locked SOL the attack works: one token backed by 5.000000001 SOL, and
a deposit of 10 SOL is rounded down to one token, worth about 7.5. -/
example : tokensFor 1 5000000001 10000000000 = some 1 ∧
    payoutFor 2 15000000001 1 = some 7500000000 := by decide

/-- Rounding up when minting would break it: one extra token and value falls. -/
example : ¬ 7 * (3 + (1 * 3 / 7 + 1)) ≤ (7 + 1) * 3 := by decide

/-! ## Audit: only Lean's standard axioms, or the file fails -/

/-- info: 'SinglePool.value_never_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value_never_falls
/-- info: 'SinglePool.undilutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms undilutable
/-- info: 'SinglePool.no_free_money' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_free_money
/-- info: 'SinglePool.deposit_is_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deposit_is_safe
/-- info: 'SinglePool.payout_eq_worth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payout_eq_worth

end SinglePool
