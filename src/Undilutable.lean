/-!
# Undilutable

No deposit, withdrawal or non-loss balance update in SPL Stake Pool can lower
what another holder's pool tokens are worth.

Modelled on solana-program/stake-pool @ 8e76c242cf0b25a2d9416ba124b9c88ced883d76
(`program/src/state.rs`, `program/src/processor.rs`).

Integers are `Nat`, with every Rust range check written out: `none` is a Rust
`None`/`Err`, i.e. an aborted transaction. Rust guards that can only abort (slippage,
account checks, reserve minimums) are omitted, so the model accepts at least
every transition the program accepts.
-/

namespace Undilutable

/-! ## Rust integer semantics -/

def u64Max : Nat := 18446744073709551615
def u128Max : Nat := 340282366920938463463374607431768211455

def ck64 (n : Nat) : Option Nat := if n ≤ u64Max then some n else none
def ck128 (n : Nat) : Option Nat := if n ≤ u128Max then some n else none
def csub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def cdiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

/-! ## `state.rs` -/

structure Fee where
  num : Nat
  den : Nat

/-- `Fee::apply` (rounds up). -/
def Fee.apply (f : Fee) (amt : Nat) : Option Nat :=
  if f.den = 0 then some 0 else do
    let n ← ck128 (amt * f.num)
    let n ← ck128 (n + f.den)
    let n ← csub n 1
    cdiv n f.den

/-- `calc_pool_tokens_*_fee`. -/
def Fee.apply64 (f : Fee) (amt : Nat) : Option Nat := do ck64 (← f.apply amt)

/-- `calc_pool_tokens_*_referral_fee`. -/
def referral (pct fee : Nat) : Option Nat := do
  ck64 (← cdiv (← ck128 (fee * pct)) 100)

/-- The two `StakePool` fields that set the exchange rate. -/
structure Pool where
  lamports : Nat
  supply : Nat
deriving DecidableEq, Repr

/-- `calc_pool_tokens_for_deposit`. -/
def Pool.mintFor (p : Pool) (x : Nat) : Option Nat :=
  if p.lamports = 0 ∨ p.supply = 0 then some x else do
    ck64 (← cdiv (← ck128 (x * p.supply)) p.lamports)

/-- `calc_lamports_withdraw_amount`. -/
def Pool.payoutFor (p : Pool) (t : Nat) : Option Nat := do
  let n ← ck128 (t * p.lamports)
  if n < p.supply ∨ p.supply = 0 then some 0 else ck64 (← cdiv n p.supply)

/-- `calc_epoch_fee_amount`. -/
def Pool.epochFee (p : Pool) (f : Fee) (reward : Nat) : Option Nat :=
  if reward = 0 then some 0 else do
    let total ← ck128 (p.lamports + reward)
    let fee ← f.apply reward
    if total = fee ∨ p.supply = 0 then some reward else
      ck64 (← cdiv (← ck128 (p.supply * fee)) (← csub total fee))

/-! ## `processor.rs` -/

/-- `process_deposit_sol`. -/
def Pool.depositSol (p : Pool) (fee : Fee) (pct x : Nat) : Option Pool := do
  let new ← p.mintFor x
  let feeT ← fee.apply64 new
  let user ← csub new feeT
  let ref ← referral pct feeT
  let _ ← csub feeT ref
  if user = 0 then none else
    let s ← ck64 (p.supply + new)
    let l ← ck64 (p.lamports + x)
    some ⟨l, s⟩

/-- `process_deposit_stake`: `total` lamports arrive, `stake` of them delegated. -/
def Pool.depositStake (p : Pool) (stakeFee solFee : Fee) (pct total stake : Nat) :
    Option Pool := do
  let _ ← csub total stake
  let new ← p.mintFor total
  let fromStake ← p.mintFor stake
  let fromSol ← csub new fromStake
  let feeT ← ck64 ((← stakeFee.apply64 fromStake) + (← solFee.apply64 fromSol))
  let user ← csub new feeT
  let ref ← referral pct feeT
  let _ ← csub feeT ref
  if user = 0 then none else
    let s ← ck64 (p.supply + new)
    let l ← ck64 (p.lamports + total)
    some ⟨l, s⟩

/-- The program waives a fee when the manager's fee account is invalid (or, on
withdrawal, is the account being burnt from). `none` is a waived fee. -/
def feeOrZero (fee : Option Fee) (g : Fee → Option Nat) : Option Nat :=
  match fee with
  | none => some 0
  | some f => g f

/-- Emptying a validator account cuts the payout down to its balance `b`. -/
def truncate (w : Nat) (removal : Option Nat) : Option Nat :=
  match removal with
  | none => some w
  | some b => if w < b then none else some b

/-- `process_withdraw_sol` and `process_withdraw_stake`. -/
def Pool.withdraw (p : Pool) (fee : Option Fee) (t : Nat) (removal : Option Nat) :
    Option Pool := do
  let feeT ← feeOrZero fee (·.apply64 t)
  let burnt ← csub t feeT
  let w ← p.payoutFor burnt
  if w = 0 then none else
    let w' ← truncate w removal
    let s ← csub p.supply burnt
    let l ← csub p.lamports w'
    some ⟨l, s⟩

/-- `process_update_stake_pool_balance`: `total` is the recounted balance,
`mint` the mint's real supply. -/
def Pool.update (p : Pool) (fee : Option Fee) (mint total : Nat) : Option Pool := do
  let total ← ck64 total
  let feeT ← feeOrZero fee (p.epochFee · (total - p.lamports))
  let s ← ck64 (mint + feeT)
  some ⟨total, s⟩

/-! ## Arithmetic lemmas -/

theorem ck64_some {n m} (h : ck64 n = some m) : m = n ∧ n ≤ u64Max := by
  unfold ck64 at h; split at h <;> simp_all
theorem ck128_some {n m} (h : ck128 n = some m) : m = n := by
  unfold ck128 at h; split at h <;> simp_all
theorem csub_some {a b m} (h : csub a b = some m) : m = a - b ∧ b ≤ a := by
  unfold csub at h; split at h <;> simp_all
theorem cdiv_some {a b m} (h : cdiv a b = some m) : m = a / b ∧ b ≠ 0 := by
  unfold cdiv at h; split at h <;> simp_all

theorem mul_u64 {a b : Nat} (ha : a ≤ u64Max) (hb : b ≤ u64Max) :
    a * b ≤ u64Max * u64Max := Nat.mul_le_mul ha hb

/-- Minting rounds against the depositor. -/
theorem mintFor_le {p : Pool} {x n} (h : p.mintFor x = some n) (hS : 0 < p.supply) :
    n * p.lamports ≤ x * p.supply := by
  unfold Pool.mintFor at h
  split at h
  · have : p.lamports = 0 := by omega
    simp [this]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, q, hq, hn⟩ := h
    rw [(ck64_some hn).1, (cdiv_some hq).1, ck128_some hm]
    exact Nat.div_mul_le_self _ _

/-- Payouts round against the withdrawer. -/
theorem payoutFor_le {p : Pool} {t w} (h : p.payoutFor t = some w) :
    w * p.supply ≤ t * p.lamports := by
  unfold Pool.payoutFor at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  split at h
  · cases h; simp
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, hw⟩ := h
    rw [(ck64_some hw).1, (cdiv_some hq).1, ck128_some hm]
    exact Nat.div_mul_le_self _ _

/-- A fee of at most 100% never exceeds the amount, even rounded up. -/
theorem Fee.apply_le {f : Fee} {amt n} (h : f.apply amt = some n) (hf : f.num ≤ f.den) :
    n ≤ amt := by
  unfold Fee.apply at h
  split at h
  · cases h; simp
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
    have h1 := ck128_some ha
    have h2 := ck128_some hb
    have h3 := (csub_some hc).1
    have h4 := (cdiv_some h).1
    have : amt * f.num ≤ amt * f.den := Nat.mul_le_mul_left _ hf
    have hlt : n < amt + 1 := by
      rw [h4, Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul]
      omega
    omega

/-! ## One step -/

/-- `q`'s exchange rate is at least `p`'s: `p.L / p.S ≤ q.L / q.S`, cross-multiplied. -/
def NotDiluted (p q : Pool) : Prop := p.lamports * q.supply ≤ q.lamports * p.supply

theorem deposit_core {L S x n : Nat} (h : n * L ≤ x * S) : L * (S + n) ≤ (L + x) * S := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm L n]; omega

theorem depositSol_spec {p q : Pool} {fee pct x} (h : p.depositSol fee pct x = some q)
    (hS : 0 < p.supply) : NotDiluted p q ∧ q.lamports ≤ u64Max := by
  unfold Pool.depositSol at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, _, _, _, _, _, _, _, _, h⟩ := h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, l, hl, h⟩ := h
    cases h
    obtain ⟨rfl, _⟩ := ck64_some hs
    obtain ⟨rfl, hl64⟩ := ck64_some hl
    exact ⟨deposit_core (mintFor_le hn hS), hl64⟩

theorem depositStake_spec {p q : Pool} {f g pct total stake}
    (h : p.depositStake f g pct total stake = some q)
    (hS : 0 < p.supply) : NotDiluted p q ∧ q.lamports ≤ u64Max := by
  unfold Pool.depositStake at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, n, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, l, hl, h⟩ := h
    cases h
    obtain ⟨rfl, _⟩ := ck64_some hs
    obtain ⟨rfl, hl64⟩ := ck64_some hl
    exact ⟨deposit_core (mintFor_le hn hS), hl64⟩

theorem withdraw_spec {p q : Pool} {fee t removal} (h : p.withdraw fee t removal = some q) :
    NotDiluted p q ∧ q.lamports ≤ p.lamports := by
  unfold Pool.withdraw at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, b, _, w, hw, h⟩ := h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨w', hw', s, hs, l, hl, h⟩ := h
    cases h
    have hle : w' ≤ w := by
      unfold truncate at hw'
      split at hw'
      · cases hw'; exact Nat.le_refl _
      · split at hw'
        · cases hw'
        · cases hw'; omega
    obtain ⟨rfl, _⟩ := csub_some hs
    obtain ⟨rfl, _⟩ := csub_some hl
    refine ⟨?_, Nat.sub_le _ _⟩
    have h1 := payoutFor_le hw
    have h2 : w' * p.supply ≤ w * p.supply := Nat.mul_le_mul_right _ hle
    show p.lamports * (p.supply - b) ≤ (p.lamports - w') * p.supply
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm p.lamports b]
    omega

/-- The epoch fee is paid only out of the reward, never out of principal. -/
theorem epochFee_core {L S T m n f : Nat} (hf : f ≤ T - L) (hT : L ≤ T) (hm : m ≤ S)
    (hn : n * (T - f) ≤ S * f) : L * (m + n) ≤ T * S := by
  have hL : L ≤ T - f := by omega
  have h1 : L * m ≤ (T - f) * S := Nat.mul_le_mul hL hm
  have h2 : L * n ≤ (T - f) * n := Nat.mul_le_mul_right _ hL
  have h3 : f * S ≤ T * S := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul] at h1
  rw [Nat.mul_comm (T - f) n] at h2
  rw [Nat.mul_comm S f] at hn
  rw [Nat.mul_add]; omega

theorem update_spec {p q : Pool} {fee : Option Fee} {mint total}
    (h : p.update fee mint total = some q) (hS : 0 < p.supply)
    (hfee : ∀ f, fee = some f → f.num ≤ f.den)
    (hmint : mint ≤ p.supply) (hloss : p.lamports ≤ total) :
    NotDiluted p q ∧ q.lamports ≤ u64Max := by
  unfold Pool.update at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨T, hT, n, hn, s, hs, h⟩ := h
  cases h
  obtain ⟨rfl, hT64⟩ := ck64_some hT
  obtain ⟨rfl, _⟩ := ck64_some hs
  refine ⟨?_, hT64⟩
  show p.lamports * (mint + n) ≤ T * p.supply
  have zero : n = 0 → p.lamports * (mint + n) ≤ T * p.supply := by
    rintro rfl; exact Nat.mul_le_mul hloss hmint
  unfold feeOrZero at hn
  split at hn
  · cases hn; exact zero rfl
  · rename_i f
    unfold Pool.epochFee at hn
    split at hn
    · cases hn; exact zero rfl
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hn
      obtain ⟨T', hT', a, ha, hn⟩ := hn
      have hT' := ck128_some hT'
      have hle := Fee.apply_le ha (hfee f rfl)
      split at hn
      · have : p.lamports = 0 := by omega
        simp [this]
      · simp only [Option.bind_eq_some_iff] at hn
        obtain ⟨m, hm, e, he, d, hd, hn⟩ := hn
        have he := (csub_some he).1
        have e1 : T' = T := by omega
        apply epochFee_core hle hloss hmint
        rw [(ck64_some hn).1, (cdiv_some hd).1, ck128_some hm, he, e1]
        exact Nat.div_mul_le_self _ _

/-! ## Any number of steps -/

/-- One instruction, by anyone but a holder who sits on `h` tokens throughout.
Fees are arbitrary at every step, so the manager may change them in between. -/
inductive Step (h : Nat) (p q : Pool) : Prop
  | depositSol (fee pct x) (_ : p.depositSol fee pct x = some q)
  | depositStake (f g pct total stake) (_ : p.depositStake f g pct total stake = some q)
  | withdraw (fee t removal) (_ : p.withdraw fee t removal = some q)
      /- the holder's own tokens were not the ones burnt -/
      (_ : h ≤ q.supply)
  | update (fee mint total) (_ : p.update fee mint total = some q)
      /- `check_too_high`: the epoch fee is at most 100% -/
      (_ : ∀ f, fee = some f → f.num ≤ f.den)
      /- the recorded supply is only ever stale from direct burns -/
      (_ : h ≤ mint) (_ : mint ≤ p.supply)
      /- the pool did not lose stake (no slashing) -/
      (_ : p.lamports ≤ total)

inductive Steps (h : Nat) : Pool → Pool → Prop
  | refl (p) : Steps h p p
  | tail {p q r} : Steps h p q → Step h q r → Steps h p r

theorem deposit_supply {p q : Pool} {h : Nat} (hp : h ≤ p.supply) :
    (∀ fee pct x, p.depositSol fee pct x = some q → h ≤ q.supply) ∧
    (∀ f g pct total stake, p.depositStake f g pct total stake = some q → h ≤ q.supply) := by
  constructor
  · intro fee pct x e
    unfold Pool.depositSol at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨n, _, _, _, _, _, _, _, _, _, e⟩ := e
    split at e
    · cases e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨s, hs, l, _, e⟩ := e
      cases e
      have := (ck64_some hs).1
      show h ≤ s
      omega
  · intro f g pct total stake e
    unfold Pool.depositStake at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := e
    split at e
    · cases e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨s, hs, l, _, e⟩ := e
      cases e
      have := (ck64_some hs).1
      show h ≤ s
      omega

theorem update_supply {p q : Pool} {fee mint total} (e : p.update fee mint total = some q) :
    mint ≤ q.supply := by
  unfold Pool.update at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨T, _, n, _, s, hs, e⟩ := e
  cases e
  have := (ck64_some hs).1
  show mint ≤ s
  omega

theorem Step.spec {h : Nat} {p q : Pool} (st : Step h p q) (h0 : 0 < h) (hp : h ≤ p.supply)
    (hL : p.lamports ≤ u64Max) : NotDiluted p q ∧ h ≤ q.supply ∧ q.lamports ≤ u64Max := by
  have hS : 0 < p.supply := by omega
  cases st with
  | depositSol fee pct x e =>
    have := depositSol_spec e hS
    exact ⟨this.1, (deposit_supply hp).1 _ _ _ e, this.2⟩
  | depositStake f g pct total stake e =>
    have := depositStake_spec e hS
    exact ⟨this.1, (deposit_supply hp).2 _ _ _ _ _ e, this.2⟩
  | withdraw fee t removal e hq =>
    have := withdraw_spec e
    exact ⟨this.1, hq, Nat.le_trans this.2 hL⟩
  | update fee mint total e hf hm hm' hl =>
    have := update_spec e hS hf hm' hl
    exact ⟨this.1, Nat.le_trans hm (update_supply e), this.2⟩

theorem NotDiluted.trans {p q r : Pool} (a : NotDiluted p q) (b : NotDiluted q r)
    (hq : 0 < q.supply) : NotDiluted p r := by
  unfold NotDiluted at *
  apply Nat.le_of_mul_le_mul_right _ hq
  calc p.lamports * r.supply * q.supply
      = p.lamports * q.supply * r.supply := Nat.mul_right_comm _ _ _
    _ ≤ q.lamports * p.supply * r.supply := Nat.mul_le_mul_right _ a
    _ = q.lamports * r.supply * p.supply := Nat.mul_right_comm _ _ _
    _ ≤ r.lamports * q.supply * p.supply := Nat.mul_le_mul_right _ b
    _ = r.lamports * p.supply * q.supply := Nat.mul_right_comm _ _ _

theorem Steps.spec {h : Nat} {p q : Pool} (st : Steps h p q) (h0 : 0 < h) (hp : h ≤ p.supply)
    (hL : p.lamports ≤ u64Max) : NotDiluted p q ∧ h ≤ q.supply ∧ q.lamports ≤ u64Max := by
  induction st with
  | refl => exact ⟨Nat.le_refl _, hp, hL⟩
  | tail _ s ih =>
    have b := s.spec h0 ih.2.1 ih.2.2
    exact ⟨ih.1.trans b.1 (by omega), b.2⟩

/-- Redeeming no more than the supply always succeeds, and pays the exact floor. -/
theorem payoutFor_eq {p : Pool} {t : Nat} (ht : t ≤ p.supply) (h0 : 0 < t)
    (hS : p.supply ≤ u64Max) (hL : p.lamports ≤ u64Max) :
    p.payoutFor t = some (t * p.lamports / p.supply) := by
  have h1 := mul_u64 (Nat.le_trans ht hS) hL
  have h2 : t * p.lamports ≤ u128Max := Nat.le_trans h1 (by decide)
  have h3 : t * p.lamports / p.supply ≤ u64Max := by
    apply Nat.le_trans _ hL
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ ht
  have hne : p.supply ≠ 0 := by omega
  unfold Pool.payoutFor
  simp only [ck128, ite_eq_left h2, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i h; rw [Nat.div_eq_of_lt (by omega)]
  · simp [cdiv, hne, ck64, h3]

/-- **Undilutable.** Take a holder who keeps `h > 0` pool tokens while anyone
else runs any sequence of deposits, withdrawals and non-loss balance updates.
What the program would pay for those `h` tokens (before the withdrawal fee)
never goes down, to the lamport. -/
theorem undilutable {h : Nat} {p q : Pool} (st : Steps h p q) (h0 : 0 < h)
    (hp : h ≤ p.supply) (hL : p.lamports ≤ u64Max)
    (hS : p.supply ≤ u64Max) (hS' : q.supply ≤ u64Max) :
    ∃ before after, p.payoutFor h = some before ∧ q.payoutFor h = some after ∧
      before ≤ after := by
  obtain ⟨nd, hq, hL'⟩ := st.spec h0 hp hL
  refine ⟨_, _, payoutFor_eq hp h0 hS hL, payoutFor_eq hq h0 hS' hL', ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p.supply by omega)
  calc h * p.lamports / p.supply * q.supply * p.supply
      = h * p.lamports / p.supply * p.supply * q.supply := Nat.mul_right_comm _ _ _
    _ ≤ h * p.lamports * q.supply := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = h * (p.lamports * q.supply) := Nat.mul_assoc _ _ _
    _ ≤ h * (q.lamports * p.supply) := Nat.mul_le_mul_left _ nd
    _ = h * q.lamports * p.supply := (Nat.mul_assoc _ _ _).symm

/-! ## Overflow -/

/-- `Fee::apply` never overflows on `u64` inputs. -/
theorem Fee.apply_total {f : Fee} {amt : Nat} (ha : amt ≤ u64Max) (hn : f.num ≤ u64Max)
    (hd : f.den ≤ u64Max) : (f.apply amt).isSome := by
  have h1 := mul_u64 ha hn
  have h2 : u64Max * u64Max + u64Max ≤ u128Max := by decide
  unfold Fee.apply
  split
  · rfl
  · rename_i h
    simp [ck128, csub, cdiv, h, show amt * f.num ≤ u128Max by omega,
      show amt * f.num + f.den ≤ u128Max by omega, show 1 ≤ amt * f.num + f.den by omega]

/-- Minting has no intermediate overflow: it is the exact floor, and aborts
only if that floor itself does not fit in a `u64`. -/
theorem mintFor_eq {p : Pool} {x : Nat} (hx : x ≤ u64Max) (hS : p.supply ≤ u64Max)
    (h1 : p.lamports ≠ 0) (h2 : p.supply ≠ 0) :
    p.mintFor x = ck64 (x * p.supply / p.lamports) := by
  have h := Nat.le_trans (mul_u64 hx hS) (show u64Max * u64Max ≤ u128Max by decide)
  simp [Pool.mintFor, h1, h2, ck128, h, cdiv]

/-! ## What the depositor risks

The theorem above protects existing holders. It does not protect the depositor. -/

/-- Into a pool with no tokens, the first deposit mints 1:1. -/
theorem first_deposit {p : Pool} {x : Nat} (h : p.supply = 0) : p.mintFor x = some x := by
  simp [Pool.mintFor, h]

/-- Rounding costs a depositor less than the price of one pool token. -/
theorem depositor_loss_lt_one_token {p : Pool} {x n : Nat} (h : p.mintFor x = some n)
    (hL : 0 < p.lamports) (hS : 0 < p.supply) : x * p.supply < (n + 1) * p.lamports := by
  unfold Pool.mintFor at h
  split at h
  · omega
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, q, hq, hn⟩ := h
    rw [(ck64_some hn).1, (cdiv_some hq).1, ck128_some hm, ← Nat.div_lt_iff_lt_mul hL]
    exact Nat.lt_succ_self _

def noFee : Fee := ⟨0, 0⟩

/-- ...but one pool token can be made expensive. In an empty, fee-free pool an
attacker deposits 1 lamport and donates 1 SOL to the reserve. A victim then
deposits 1.999999999 SOL, gets one token, and can redeem only 1.5 SOL. The
attacker's token, which cost 1.000000001 SOL, is worth 1.5 SOL too. -/
theorem first_deposit_inflation :
    (do let p ← Pool.depositSol ⟨0, 0⟩ noFee 0 1
        let p ← p.update (some noFee) p.supply (p.lamports + 1000000000)
        let q ← p.depositSol noFee 0 1999999999
        let w ← q.payoutFor 1
        some (p, q, w)) =
      some (⟨1000000001, 1⟩, ⟨3000000000, 2⟩, 1500000000) := by decide +kernel

/-! ## Axiom audit: the build fails if a `sorry` or extra axiom gets in -/

/-- info: 'Undilutable.undilutable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms undilutable

/-- info: 'Undilutable.Fee.apply_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fee.apply_total

/-- info: 'Undilutable.mintFor_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mintFor_eq

/-- info: 'Undilutable.payoutFor_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms payoutFor_eq

/-- info: 'Undilutable.depositor_loss_lt_one_token' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms depositor_loss_lt_one_token

/-- info: 'Undilutable.first_deposit_inflation' does not depend on any axioms -/
#guard_msgs in #print axioms first_deposit_inflation

end Undilutable
