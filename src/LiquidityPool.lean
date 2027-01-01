/-!
# Liquidity pool: nobody can drain your share

Raydium CP-Swap is a pool of two tokens, `x` and `y`, that people trade against.
No run of other people's trades, deposits and withdrawals can shrink the
liquidity behind your share; and if the price returns to where you joined, your
share holds at least as much of both tokens.

Modelled on raydium-io/raydium-cp-swap @ 4de13496fb3d80a69265cc9765f497f13a877908
(`programs/cp-swap/src/{curve,instructions,states/pool.rs}`).

Integers are `Nat`, with the Rust range checks written out: `none` is an aborted
transaction. Checks that can only abort (slippage, pool status, Raydium's own
runtime check that `x * y` did not fall) are left out, so the model accepts at
least what the program accepts.

Not covered: a price that stays moved ("impermanent loss" is real, see the end),
the token programs, and Token-2022 mints whose transfer fee or other extensions
deliver a different amount than the program worked out.
-/

namespace LiquidityPool

/-! ## Rust integer semantics -/

def u64Max : Nat := 18446744073709551615
def u128Max : Nat := 340282366920938463463374607431768211455

def ck64 (n : Nat) : Option Nat := if n ≤ u64Max then some n else none
def ck128 (n : Nat) : Option Nat := if n ≤ u128Max then some n else none
def csub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def cdiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

/-! ## `curve/fees.rs` -/

/-- `FEE_RATE_DENOMINATOR_VALUE`: rates are in millionths. -/
def million : Nat := 1000000

def feeCeil (amt num den : Nat) : Option Nat := do
  cdiv (← csub (← ck128 ((← ck128 (amt * num)) + den)) 1) den

def feeFloor (amt num den : Nat) : Option Nat := do
  cdiv (← ck128 (amt * num)) den

/-- `calculate_pre_fee_amount`. -/
def preFee (post rate : Nat) : Option Nat :=
  if rate = 0 then some post else do
    let n ← ck128 (post * million)
    let d ← csub million rate
    cdiv (← csub (← ck128 (n + d)) 1) d

structure Rates where
  trade : Nat
  creator : Nat
  protocol : Nat
  fund : Nat
  /-- Is the creator's fee taken from the token coming in? -/
  onInput : Bool

/-- `update_amm_config` refuses anything else. (`create_amm_config`, which only
Raydium's admin can call, does not check, so this is an assumption about them.) -/
def Rates.Valid (r : Rates) : Prop := r.protocol + r.fund ≤ million

/-- The whole fee rate on the token coming in. -/
def Rates.inRate (r : Rates) : Nat := if r.onInput then r.trade + r.creator else r.trade

/-- The creator's part of the input fee (`split_creator_fee`). -/
def Rates.creatorIn (r : Rates) (total : Nat) : Option Nat :=
  if r.onInput then feeFloor total r.creator (r.trade + r.creator) else some 0

/-- The creator's fee when it is taken from the token going out. -/
def Rates.creatorOut (r : Rates) (swapped : Nat) : Option Nat :=
  if r.onInput then some 0 else feeCeil swapped r.creator million

/-- What must leave the curve for the trader to receive `o`. -/
def Rates.gross (r : Rates) (o : Nat) : Option Nat :=
  if r.onInput then some o else preFee o r.creator

/-! ## `curve/constant_product.rs` and `curve/calculator.rs` -/

/-- `SwapResult`, with `input_vault` and `output_vault` being the new amounts. -/
structure Swap where
  inVault : Nat
  outVault : Nat
  input : Nat
  output : Nat
  trade : Nat
  protocol : Nat
  fund : Nat
  creator : Nat
deriving DecidableEq

/-- `swap_base_input`: the trader fixes what goes in. -/
def swapBaseInput (a x y : Nat) (r : Rates) : Option Swap := do
  let total ← feeCeil a r.inRate million
  let creatorIn ← r.creatorIn total
  let trade ← csub total creatorIn
  let net ← csub a total
  let protocol ← feeFloor trade r.protocol million
  let fund ← feeFloor trade r.fund million
  let swapped ← cdiv (← ck128 (net * y)) (← ck128 (x + net))
  let creatorOut ← r.creatorOut swapped
  let out ← csub swapped creatorOut
  let inV ← ck128 (x + net)
  let outV ← csub y swapped
  some ⟨inV, outV, a, out, trade, protocol, fund, creatorIn + creatorOut⟩

/-- `checked_ceil_div`. -/
def ceilDiv (a b : Nat) : Option Nat := do
  let q ← cdiv a b
  if a % b ≠ 0 then ck128 (q + 1) else some q

/-- `swap_base_output`: the trader fixes what comes out. -/
def swapBaseOutput (o x y : Nat) (r : Rates) : Option Swap := do
  let gross ← r.gross o
  let creatorOut ← csub gross o
  let net ← ceilDiv (← ck128 (x * gross)) (← csub y gross)
  let input ← preFee net r.inRate
  let total ← csub input net
  let creatorIn ← r.creatorIn total
  let trade ← csub total creatorIn
  let protocol ← feeFloor trade r.protocol million
  let fund ← feeFloor trade r.fund million
  let inV ← ck128 (x + net)
  let outV ← csub y gross
  some ⟨inV, outV, input, o, trade, protocol, fund, creatorIn + creatorOut⟩

/-- `lp_tokens_to_trading_tokens`, rounding down, for one of the two tokens. -/
def lpFloor (lp supply vault : Nat) : Option Nat := do
  cdiv (← ck128 (lp * vault)) supply

/-- The same, rounding up, except that an amount below 1 becomes 0. -/
def lpCeil (lp supply vault : Nat) : Option Nat := do
  let n ← ck128 (lp * vault)
  let q ← cdiv n supply
  some (if n % supply > 0 ∧ q > 0 then q + 1 else q)

/-! ## `instructions/` -/

/-- `x` and `y` are `vault_amount_without_fee`: what the vaults hold, less fees set
aside for Raydium and the pool's creator. -/
structure Pool where
  x : Nat
  y : Nat
  supply : Nat
deriving DecidableEq, Repr

def Pool.flip (p : Pool) : Pool := ⟨p.y, p.x, p.supply⟩

/-- Both swap instructions, trading `x` in for `y` out: `input` arrives, `output`
leaves, and `update_fees` sets the three fees aside. -/
def Pool.settle (p : Pool) (onInput : Bool) (s : Swap) : Option Pool := do
  let fees := s.protocol + s.fund + if onInput then s.creator else 0
  let x ← ck64 (← csub (p.x + s.input) fees)
  let y ← csub p.y (s.output + if onInput then 0 else s.creator)
  some ⟨x, y, p.supply⟩

def Pool.swapIn (p : Pool) (r : Rates) (a : Nat) : Option Pool := do
  p.settle r.onInput (← swapBaseInput a p.x p.y r)

def Pool.swapOut (p : Pool) (r : Rates) (o : Nat) : Option Pool := do
  p.settle r.onInput (← swapBaseOutput o p.x p.y r)

/-- `deposit`. -/
def Pool.deposit (p : Pool) (lp : Nat) : Option Pool := do
  let a ← lpCeil lp p.supply p.x
  let b ← lpCeil lp p.supply p.y
  if a = 0 ∨ b = 0 then none else
    let x ← ck64 (p.x + a)
    let y ← ck64 (p.y + b)
    let s ← ck64 (p.supply + lp)
    some ⟨x, y, s⟩

/-- LP tokens counted in the supply at launch but never minted to anyone. -/
def locked : Nat := 100

/-- `withdraw`. Nobody holds the locked tokens, so nobody can burn them. -/
def Pool.withdraw (p : Pool) (lp : Nat) : Option Pool := do
  let a ← lpFloor lp p.supply p.x
  let b ← lpFloor lp p.supply p.y
  if a = 0 ∨ b = 0 then none else
    if lp + locked ≤ p.supply then
      some ⟨← csub p.x a, ← csub p.y b, p.supply - lp⟩
    else none

/-- Everything that changes the pool. Collecting fees takes only what was already
set aside, so it does not. Fee rates may differ from one trade to the next. -/
inductive Op where
  | swapIn (xForY : Bool) (r : Rates) (amount : Nat)
  | swapOut (xForY : Bool) (r : Rates) (amount : Nat)
  | deposit (lp : Nat)
  | withdraw (lp : Nat)
  /-- Anyone can send tokens straight to the vaults. -/
  | donate (dx dy : Nat)

def Op.Valid : Op → Prop
  | .swapIn _ r _ | .swapOut _ r _ => r.Valid
  | _ => True

def Pool.step (p : Pool) : Op → Option Pool
  | .swapIn true r a => p.swapIn r a
  | .swapIn false r a => (p.flip.swapIn r a).map Pool.flip
  | .swapOut true r o => p.swapOut r o
  | .swapOut false r o => (p.flip.swapOut r o).map Pool.flip
  | .deposit lp => p.deposit lp
  | .withdraw lp => p.withdraw lp
  | .donate dx dy => some ⟨p.x + dx, p.y + dy, p.supply⟩

def Pool.run (p : Pool) : List Op → Option Pool
  | [] => some p
  | op :: ops => do (← p.step op).run ops

/-! ## Arithmetic -/

theorem ck64_some {n m} (h : ck64 n = some m) : m = n := by
  unfold ck64 at h; split at h <;> simp_all
theorem ck128_some {n m} (h : ck128 n = some m) : m = n := by
  unfold ck128 at h; split at h <;> simp_all
theorem csub_some {a b m} (h : csub a b = some m) : m = a - b ∧ b ≤ a := by
  unfold csub at h; split at h <;> simp_all
theorem cdiv_some {a b m} (h : cdiv a b = some m) : m = a / b ∧ 0 < b := by
  unfold cdiv at h; split at h
  · simp at h
  · simp at h; exact ⟨h.symm, by omega⟩

theorem feeFloor_le {a n d m} (h : feeFloor a n d = some m) : m * d ≤ a * n := by
  simp only [feeFloor, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨rfl, -⟩ := cdiv_some h
  rw [ck128_some hk]
  exact Nat.div_mul_le_self _ _

/-- Raydium's two cuts together never exceed the trade fee. -/
theorem cuts_le {t a b f g : Nat} (ha : feeFloor t f million = some a)
    (hb : feeFloor t g million = some b) (h : f + g ≤ million) : a + b ≤ t := by
  have ha := feeFloor_le ha
  have hb := feeFloor_le hb
  have := Nat.mul_le_mul_left t h
  rw [Nat.mul_add] at this
  refine Nat.le_of_mul_le_mul_right (c := million) ?_ (by decide)
  rw [Nat.add_mul]; omega

theorem ceilDiv_ge {a b q} (h : ceilDiv a b = some q) : a ≤ q * b := by
  simp only [ceilDiv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨rfl, hb⟩ := cdiv_some hk
  have e := Nat.div_add_mod a b
  have l := Nat.mod_lt a hb
  rw [Nat.mul_comm b] at e
  split at h
  · rw [ck128_some h, Nat.add_mul]; omega
  · simp at h; subst h; omega

/-- Paying out at most `n*y/(x+n)` keeps `x*y` from falling. -/
theorem k_in {x y n o : Nat} (h : o * (x + n) ≤ n * y) :
    x * y ≤ (x + n) * (y - o) := by
  rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm (x + n) o]; omega

/-- Charging at least `x*o/(y-o)` keeps `x*y` from falling. -/
theorem k_out {x y n o : Nat} (ho : o ≤ y) (h : x * o ≤ n * (y - o)) :
    x * y ≤ (x + n) * (y - o) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le ho
  rw [Nat.add_sub_cancel_left] at h ⊢
  rw [Nat.mul_add, Nat.add_mul]; omega

theorem lpFloor_le {l s v a} (h : lpFloor l s v = some a) : a * s ≤ l * v :=
  feeFloor_le h

/-- A deposit that is not rejected as zero is rounded up. -/
theorem lpCeil_ge {l s v a} (h : lpCeil l s v = some a) (ha : a ≠ 0) :
    l * v ≤ a * s := by
  simp only [lpCeil, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, q, hq, h⟩ := h
  rw [← ck128_some hn]
  obtain ⟨rfl, hs⟩ := cdiv_some hq
  have e := Nat.div_add_mod n s
  have b := Nat.mod_lt n hs
  rw [Nat.mul_comm s] at e
  simp only [Option.some.injEq] at h
  split at h
  · subst h; rw [Nat.add_mul]; omega
  · subst h; have := Nat.pos_of_ne_zero ha; omega

/-! ## One swap -/

/-- After a swap the vaults hold at least what the curve says, so `x*y` holds up. -/
theorem settle_k {p q : Pool} {b : Bool} {s : Swap} {n o : Nat}
    (h : p.settle b s = some q) (hk : p.x * p.y ≤ (p.x + n) * (p.y - o))
    (hin : n + s.protocol + s.fund + (if b then s.creator else 0) ≤ s.input)
    (hout : s.output + (if b then 0 else s.creator) = o) :
    p.x * p.y ≤ q.x * q.y ∧ q.supply = p.supply := by
  simp only [Pool.settle, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x0, hx0, x, hx, y, hy, h⟩ := h
  have hx := ck64_some hx
  have hx0 := (csub_some hx0).1
  have hy := (csub_some hy).1
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨Nat.le_trans hk (Nat.mul_le_mul ?_ ?_), rfl⟩
  · show p.x + n ≤ x
    omega
  · show p.y - o ≤ y
    omega

theorem swapIn_k {p q : Pool} {r : Rates} {a : Nat} (hr : r.Valid)
    (h : p.swapIn r a = some q) : p.x * p.y ≤ q.x * q.y ∧ q.supply = p.supply := by
  simp only [Pool.swapIn, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, h⟩ := h
  simp only [swapBaseInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨total, -, cIn, hcIn, trade, htrade, net, hnet, prot, hprot, fund, hfund,
    m, hm, d, hd, sw, hsw, cOut, hcOut, out, hout, inV, -, outV, -, hs⟩ := hs
  have cuts := cuts_le hprot hfund hr
  have htrade := csub_some htrade
  have hnet := csub_some hnet
  have hout := csub_some hout
  have hm := ck128_some hm
  have hd := ck128_some hd
  have hsw := (cdiv_some hsw).1
  have hk : sw * (p.x + net) ≤ net * p.y := by
    rw [hsw, hm, hd]; exact Nat.div_mul_le_self _ _
  simp only [Option.some.injEq] at hs
  subst hs
  refine settle_k h (k_in hk) ?_ ?_
  · cases hb : r.onInput <;> simp [Rates.creatorIn, Rates.creatorOut, hb] at hcIn hcOut ⊢ <;> omega
  · cases hb : r.onInput <;> simp [Rates.creatorIn, Rates.creatorOut, hb] at hcIn hcOut ⊢ <;> omega

theorem swapOut_k {p q : Pool} {r : Rates} {o : Nat} (hr : r.Valid)
    (h : p.swapOut r o = some q) : p.x * p.y ≤ q.x * q.y ∧ q.supply = p.supply := by
  simp only [Pool.swapOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, h⟩ := h
  simp only [swapBaseOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨gross, hgross, cOut, hcOut, m, hm, d, hd, net, hnet, input, -, total, htotal,
    cIn, hcIn, trade, htrade, prot, hprot, fund, hfund, inV, -, outV, -, hs⟩ := hs
  have cuts := cuts_le hprot hfund hr
  have hcOut := csub_some hcOut
  have htotal := csub_some htotal
  have htrade := csub_some htrade
  have hm := ck128_some hm
  have hd := csub_some hd
  have hnet := ceilDiv_ge hnet
  rw [hm, hd.1] at hnet
  simp only [Option.some.injEq] at hs
  subst hs
  refine settle_k h (k_out hd.2 hnet) ?_ ?_
  · cases hb : r.onInput <;> simp [Rates.creatorIn, Rates.gross, hb] at hcIn hgross ⊢ <;> omega
  · cases hb : r.onInput <;> simp [Rates.creatorIn, Rates.gross, hb] at hcIn hgross ⊢ <;> omega

/-! ## One step -/

/-- Liquidity per share, `√(x*y) / supply`, is no lower in `q` than in `p`. Squared
and cross-multiplied, so that it is about whole numbers. -/
def NoLess (p q : Pool) : Prop :=
  p.x * p.y * (q.supply * q.supply) ≤ q.x * q.y * (p.supply * p.supply)

theorem noLess_of_k {p q : Pool} (h : p.x * p.y ≤ q.x * q.y ∧ q.supply = p.supply) :
    NoLess p q := by
  unfold NoLess; rw [h.2]; exact Nat.mul_le_mul_right _ h.1

/-- If each token's amount per share holds up, so does the liquidity. -/
theorem noLess_of_each {p q : Pool} (hx : p.x * q.supply ≤ q.x * p.supply)
    (hy : p.y * q.supply ≤ q.y * p.supply) : NoLess p q := by
  have := Nat.mul_le_mul hx hy
  unfold NoLess
  rwa [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm q.x] at this

theorem step_noLess {p q : Pool} {op : Op} (hv : op.Valid) (hs : 0 < p.supply)
    (h : p.step op = some q) : NoLess p q ∧ 0 < q.supply := by
  cases op with
  | swapIn b r a =>
    cases b with
    | true => have := swapIn_k hv h; exact ⟨noLess_of_k this, this.2 ▸ hs⟩
    | false =>
      simp only [Pool.step, Option.map_eq_some_iff] at h
      obtain ⟨q', h, rfl⟩ := h
      have := swapIn_k hv h
      simp only [Pool.flip] at this
      refine ⟨noLess_of_k ⟨?_, this.2⟩, this.2 ▸ hs⟩
      simpa [Pool.flip, Nat.mul_comm] using this.1
  | swapOut b r o =>
    cases b with
    | true => have := swapOut_k hv h; exact ⟨noLess_of_k this, this.2 ▸ hs⟩
    | false =>
      simp only [Pool.step, Option.map_eq_some_iff] at h
      obtain ⟨q', h, rfl⟩ := h
      have := swapOut_k hv h
      simp only [Pool.flip] at this
      refine ⟨noLess_of_k ⟨?_, this.2⟩, this.2 ▸ hs⟩
      simpa [Pool.flip, Nat.mul_comm] using this.1
  | deposit lp =>
    simp only [Pool.step, Pool.deposit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    split at h
    · simp at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, s, hs', h⟩ := h
      have ha := lpCeil_ge ha (by omega)
      have hb := lpCeil_ge hb (by omega)
      have hx := ck64_some hx
      have hy := ck64_some hy
      have hs' := ck64_some hs'
      simp only [Option.some.injEq] at h
      subst h hx hy hs'
      refine ⟨noLess_of_each ?_ ?_, by show 0 < p.supply + lp; omega⟩
      · show p.x * (p.supply + lp) ≤ (p.x + a) * p.supply
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.x lp]; omega
      · show p.y * (p.supply + lp) ≤ (p.y + b) * p.supply
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.y lp]; omega
  | withdraw lp =>
    simp only [Pool.step, Pool.withdraw, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    split at h
    · simp at h
    · split at h
      · rename_i hl
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, h⟩ := h
        have ha := lpFloor_le ha
        have hb := lpFloor_le hb
        have hx := (csub_some hx).1
        have hy := (csub_some hy).1
        simp only [Option.some.injEq] at h
        subst h hx hy
        refine ⟨noLess_of_each ?_ ?_, by
          show 0 < p.supply - lp
          unfold locked at hl; omega⟩
        · show p.x * (p.supply - lp) ≤ (p.x - a) * p.supply
          rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm p.x lp]; omega
        · show p.y * (p.supply - lp) ≤ (p.y - b) * p.supply
          rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm p.y lp]; omega
      · simp at h
  | donate dx dy =>
    simp only [Pool.step, Option.some.injEq] at h
    subst h
    exact ⟨noLess_of_k ⟨Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _), rfl⟩, hs⟩

/-! ## The theorems -/

/-- **Liquidity per share never falls**, whatever anyone does, in any order. -/
theorem liquidity_never_falls {p q : Pool} {ops : List Op} (hv : ∀ op ∈ ops, op.Valid)
    (hs : 0 < p.supply) (h : p.run ops = some q) : NoLess p q ∧ 0 < q.supply := by
  induction ops generalizing p with
  | nil => simp [Pool.run] at h; subst h; exact ⟨Nat.le_refl _, hs⟩
  | cons op ops ih =>
    simp only [Pool.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    have ⟨h1, hsm⟩ := step_noLess (hv op (by simp)) hs hm
    have ⟨h2, hsq⟩ := ih (fun o ho => hv o (by simp [ho])) hsm h
    refine ⟨?_, hsq⟩
    unfold NoLess at *
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hsm hsm)
    calc p.x * p.y * (q.supply * q.supply) * (m.supply * m.supply)
        = p.x * p.y * (m.supply * m.supply) * (q.supply * q.supply) := Nat.mul_right_comm _ _ _
      _ ≤ m.x * m.y * (p.supply * p.supply) * (q.supply * q.supply) := Nat.mul_le_mul_right _ h1
      _ = m.x * m.y * (q.supply * q.supply) * (p.supply * p.supply) := Nat.mul_right_comm _ _ _
      _ ≤ q.x * q.y * (m.supply * m.supply) * (p.supply * p.supply) := Nat.mul_le_mul_right _ h2
      _ = q.x * q.y * (p.supply * p.supply) * (m.supply * m.supply) := Nat.mul_right_comm _ _ _

/-- What `mine` LP tokens would pay out, `(x, y)`, rounded down as `withdraw` does. -/
def Pool.share (p : Pool) (mine : Nat) : Nat × Nat :=
  (mine * p.x / p.supply, mine * p.y / p.supply)

theorem share_mono {a b s t mine : Nat} (ht : 0 < t) (hs : 0 < s) (h : a * t ≤ b * s) :
    mine * a / s ≤ mine * b / t := by
  rw [Nat.le_div_iff_mul_le ht]
  refine Nat.le_of_mul_le_mul_right ?_ hs
  calc mine * a / s * t * s
      = mine * a / s * s * t := Nat.mul_right_comm _ _ _
    _ ≤ mine * a * t := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = mine * (a * t) := Nat.mul_assoc _ _ _
    _ ≤ mine * (b * s) := Nat.mul_le_mul_left _ h
    _ = mine * b * s := (Nat.mul_assoc _ _ _).symm

/-- At an unchanged price, liquidity per share holding up means each token does. -/
theorem each_of_noLess {x y s x' y' s' : Nat} (hy : 0 < y) (price : x' * y = x * y')
    (h : x * y * (s' * s') ≤ x' * y' * (s * s)) : x * s' ≤ x' * s := by
  refine Nat.mul_self_le_mul_self_iff.mp ?_
  refine Nat.le_of_mul_le_mul_right ?_ hy
  calc x * s' * (x * s') * y
      = x * (x * y * (s' * s')) := by ac_rfl
    _ ≤ x * (x' * y' * (s * s)) := Nat.mul_le_mul_left _ h
    _ = x' * (x * y') * (s * s) := by ac_rfl
    _ = x' * (x' * y) * (s * s) := by rw [price]
    _ = x' * s * (x' * s) * y := by ac_rfl

/-- **Your share is safe.** Put liquidity in and do nothing. After any run of other
people's trades, deposits and withdrawals, if the price is back where it was, your
LP tokens pay out at least as much of both tokens as before. -/
theorem share_is_safe {p q : Pool} {ops : List Op} (mine : Nat)
    (hv : ∀ op ∈ ops, op.Valid) (hx : 0 < p.x) (hy : 0 < p.y) (hs : 0 < p.supply)
    (h : p.run ops = some q) (price : q.x * p.y = p.x * q.y) :
    (p.share mine).1 ≤ (q.share mine).1 ∧ (p.share mine).2 ≤ (q.share mine).2 := by
  have ⟨hl, hsq⟩ := liquidity_never_falls hv hs h
  refine ⟨share_mono hsq hs (each_of_noLess hy price hl),
    share_mono hsq hs (each_of_noLess (y' := q.x) hx ?_ ?_)⟩
  · rw [Nat.mul_comm, ← price, Nat.mul_comm]
  · unfold NoLess at hl
    rwa [Nat.mul_comm p.y, Nat.mul_comm q.y]

/-! ## The model really runs, and where the promise stops -/

/-- 0.25% trade fee, of which 12% and 4% are Raydium's. -/
def usual : Rates := ⟨2500, 0, 120000, 40000, true⟩

/-- Trades both ways, a deposit and a withdrawal all go through. -/
example : ((Pool.mk 1000000 2000000 1414213).run [.swapIn true usual 50000,
    .swapOut false usual 30000, .deposit 5000, .withdraw 9000]).isSome := by decide

/-- "Impermanent loss" is real: one big trade moves the price, and a share then
holds less `y` than before. Only the combined liquidity is promised. -/
example : ((Pool.mk 1000000 2000000 1414213).run [.swapIn true usual 500000]).any
    (fun q => (q.share 1000).2 < ((Pool.mk 1000000 2000000 1414213).share 1000).2) := by decide

/-- Raydium's check that a deposit is not zero matters: here one LP token is priced
at nothing, and only that check stops it being minted for free. -/
example : lpCeil 1 200 150 = some 0 ∧ (Pool.mk 150 150 200).deposit 1 = none := by decide

/-! ## Audit: only Lean's standard axioms, or the file fails -/

/-- info: 'LiquidityPool.liquidity_never_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liquidity_never_falls
/-- info: 'LiquidityPool.share_is_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_is_safe

end LiquidityPool
