/-!
# Who broke Alpenglow?

If Alpenglow finalizes two conflicting blocks, do the signed votes show who cheated?

* Same slot: yes. `same_slot_fork_exposes`: at least 20% of stake signed two
  notarization votes in that slot.
* Different slots: not always. `traceless_fork`: one validator with exactly 20% of stake
  forks the chain with one illegitimate vote, and its own votes are exactly those an honest
  validator casts in a run where everybody is honest.

Modelled on the Alpenglow White Paper v1.2 (July 29, 2026): Tables 5 and 6, Definitions
14-16, Algorithms 1 and 2. The model covers which votes the rules *permit*. It leaves out
timeouts, and votes that a node should have cast but did not: in an asynchronous network a
missing vote proves nothing.
-/

namespace Alpenglow

/-! ## Validators and stake -/

/-- Validators are `0, …, n - 1`. -/
structure Net where
  n : Nat
  stake : Nat → Nat

def sumTo (w : Nat → Nat) (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo w S k + if S k then w k else 0

/-- Stake of the validators in `S`. -/
def Net.st (N : Net) (S : Nat → Bool) : Nat := sumTo N.stake S N.n
def Net.total (N : Net) : Nat := N.st fun _ => true

/-! ## Blocks and votes -/

/-- A block is named by its hash. Block `0` is genesis, in slot `0`. -/
structure Tree where
  slot : Nat → Nat
  parent : Nat → Nat

/-- `b` is `c` or an ancestor of `c`. -/
inductive Tree.Anc (T : Tree) (b : Nat) : Nat → Prop
  | refl : T.Anc b b
  | step {c} : T.Anc b (T.parent c) → T.Anc b c

/-- Table 5. A block determines its slot. -/
inductive Vote
  | notar (b : Nat)
  | notarFb (b : Nat)
  | skip (s : Nat)
  | skipFb (s : Nat)
  | final (s : Nat)
deriving DecidableEq

/-- Every vote signed so far with its signer, newest first. -/
abbrev Log := List (Nat × Vote)

def Log.has (L : Log) (v : Nat) (x : Vote) : Bool := L.any fun e => e.1 == v && e.2 == x

/-- Leader windows are four slots long. -/
def firstOfWindow (s : Nat) : Bool := s % 4 == 0

section Rules
variable (N : Net) (T : Tree) (L : Log)

/-! ## Certificates (Table 6) -/

def fastCert (b : Nat) : Bool := 4 * N.total ≤ 5 * N.st fun v => L.has v (.notar b)
def notarCert (b : Nat) : Bool := 3 * N.total ≤ 5 * N.st fun v => L.has v (.notar b)
def notarFbCert (b : Nat) : Bool :=
  3 * N.total ≤ 5 * N.st fun v => L.has v (.notar b) || L.has v (.notarFb b)
def skipCert (s : Nat) : Bool :=
  3 * N.total ≤ 5 * N.st fun v => L.has v (.skip s) || L.has v (.skipFb s)
def finalCert (s : Nat) : Bool := 3 * N.total ≤ 5 * N.st fun v => L.has v (.final s)

/-- Definition 14: fast- or slow-finalized. -/
def finalized (b : Nat) : Bool :=
  fastCert N L b || (finalCert N L (T.slot b) && notarCert N L b)

/-! ## What an honest validator may sign -/

/-- `Voted`: a notarization or skip vote in slot `s`. -/
def voted (v s : Nat) : Bool := L.any fun e => e.1 == v && match e.2 with
  | .notar b => T.slot b == s
  | .skip t => t == s
  | _ => false

/-- `BadWindow`: a skip, skip-fallback or notar-fallback vote in slot `s`. -/
def badWindow (v s : Nat) : Bool := L.any fun e => e.1 == v && match e.2 with
  | .notarFb b => T.slot b == s
  | .skip t | .skipFb t => t == s
  | _ => false

/-- Definition 15, `ParentReady(s, p)`. -/
def parentReady (s p : Nat) : Bool :=
  T.slot p < s && (p == 0 || notarFbCert N L p) &&
  (List.range s).all fun t => t ≤ T.slot p || skipCert N L t

/-- Definition 16, `SafeToNotar`. In the first slot of a window the parent is not checked. -/
def safeToNotar (b : Nat) : Bool :=
  let notar := N.st fun v => L.has v (.notar b)
  let skip := N.st fun v => L.has v (.skip (T.slot b))
  (2 * N.total ≤ 5 * notar || (3 * N.total ≤ 5 * (skip + notar) && N.total ≤ 5 * notar)) &&
  (firstOfWindow (T.slot b) || T.parent b == 0 || notarFbCert N L (T.parent b))

/-- Stake that voted in slot `s` to skip, or to notarize a block other than `b`. -/
def against (s b : Nat) : Nat := N.st fun v => L.any fun e => e.1 == v && match e.2 with
  | .notar c => T.slot c == s && c != b
  | .skip t => t == s
  | _ => false

/-- Definition 16, `SafeToSkip`: 40% voted against each block, so also against the leading
one. Block `0` covers the case that no block has votes. -/
def safeToSkip (s : Nat) : Bool :=
  2 * N.total ≤ 5 * against N T L s 0 && L.all fun e => match e.2 with
    | .notar b => T.slot b != s || 2 * N.total ≤ 5 * against N T L s b
    | _ => true

/-- May an honest `v` sign this vote, when `L` was signed before? -/
def allowed (v : Nat) : Vote → Bool
  | .notar b =>
    let s := T.slot b
    0 < s && !voted T L v s &&
    if firstOfWindow s then parentReady N T L s (T.parent b)
    else T.slot (T.parent b) + 1 == s && L.has v (.notar (T.parent b))
  | .skip s => 0 < s && !voted T L v s
  | .notarFb b =>
    voted T L v (T.slot b) && !L.has v (.notar b) && !L.has v (.final (T.slot b)) &&
    safeToNotar N T L b
  | .skipFb s =>
    voted T L v s && !L.has v (.skip s) && !L.has v (.final s) && safeToSkip N T L s
  | .final s =>
    !badWindow T L v s && L.any fun e => e.1 == v && match e.2 with
      | .notar b => T.slot b == s && notarCert N L b
      | _ => false

end Rules

/-- `v` was allowed to sign each of its votes at the moment it signed it. -/
def honest (N : Net) (T : Tree) (v : Nat) : Log → Bool
  | [] => true
  | (u, x) :: L => (u != v || allowed N T L v x) && honest N T v L

/-- The votes that broke the rules. -/
def violations (N : Net) (T : Tree) : Log → Log
  | [] => []
  | (u, x) :: L => if allowed N T L u x then violations N T L else (u, x) :: violations N T L

def votesOf (v : Nat) (L : Log) : List Vote := (L.filter fun e => e.1 == v).map (·.2)

/-- Nobody can convict `v` from its own votes: there is a run in which *every* validator is
honest and `v` signs exactly the same votes in the same order. -/
def Deniable (N : Net) (T : Tree) (v : Nat) (L : Log) : Prop :=
  ∃ L' : Log, (∀ u < N.n, honest N T u L' = true) ∧ votesOf v L' = votesOf v L

/-- Neither block is an ancestor of the other. -/
def Conflict (T : Tree) (b c : Nat) : Prop := ¬ T.Anc b c ∧ ¬ T.Anc c b

/-! ## Same slot: the culprits are exposed -/

theorem sumTo_overlap (w : Nat → Nat) (A B : Nat → Bool) (n : Nat) :
    sumTo w A n + sumTo w B n ≤ sumTo w (fun _ => true) n + sumTo w (fun v => A v && B v) n := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih => 
    rcases Bool.eq_false_or_eq_true (A k) with hA | hA <;>
    rcases Bool.eq_false_or_eq_true (B k) with hB | hB <;>
    simp only [sumTo, hA, hB, Bool.and_true, Bool.and_false, ite_true, Bool.false_eq_true,
      ite_false] <;> omega

theorem sumTo_mono (w : Nat → Nat) {A B : Nat → Bool} (h : ∀ v, A v = true → B v = true)
    (n : Nat) : sumTo w A n ≤ sumTo w B n := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo]
    have := h k
    cases hA : A k <;> cases hB : B k <;> simp_all <;> omega

theorem finalized_notar {N T L b} (h : finalized N T L b = true) : notarCert N L b = true := by
  simp only [finalized, fastCert, notarCert, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-- **If two blocks in one slot are both finalized, at least 20% of stake signed
notarization votes for both.** Nothing is assumed about who is honest, or how many. -/
theorem same_slot_fork_exposes {N T L b c} (hb : finalized N T L b = true)
    (hc : finalized N T L c = true) :
    N.total ≤ 5 * N.st fun v => L.has v (.notar b) && L.has v (.notar c) := by
  have h1 := of_decide_eq_true (finalized_notar hb)
  have h2 := of_decide_eq_true (finalized_notar hc)
  have h3 := sumTo_overlap N.stake (fun v => L.has v (.notar b)) (fun v => L.has v (.notar c)) N.n
  simp only [Net.total, Net.st] at *
  omega

theorem has_voted {T : Tree} {L : Log} {v b} (h : L.has v (.notar b) = true) :
    voted T L v (T.slot b) = true := by
  simp only [Log.has, voted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, he, h1, by simp [h2]⟩

/-- An honest validator never signs two notarization votes in a slot, so the evidence of
`same_slot_fork_exposes` never hits an honest one. -/
theorem honest_notar_unique {N : Net} {T : Tree} {v b c} : ∀ {L : Log}, honest N T v L = true →
    L.has v (.notar b) = true → L.has v (.notar c) = true → T.slot b = T.slot c → b = c
  | [], _, hb, _, _ => by simp [Log.has] at hb
  | (u, x) :: L, h, hb, hc, hs => by
    simp only [honest, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    obtain ⟨h1, h2⟩ := h
    have split : ∀ d, Log.has ((u, x) :: L) v (.notar d) = true →
        (u = v ∧ x = .notar d) ∨ Log.has L v (.notar d) = true := by
      intro d hd; simpa [Log.has] using hd
    have fresh : ∀ d, u = v → x = .notar d → voted T L v (T.slot d) = false := by
      intro d hu hx
      rcases h1 with h1 | h1
      · exact absurd hu h1
      · subst hx; simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1.2
    rcases split b hb with ⟨hu, hx⟩ | hb' <;> rcases split c hc with ⟨hu', hx'⟩ | hc'
    · rw [hx] at hx'; exact Vote.notar.inj hx'
    · have := fresh b hu hx; rw [hs, has_voted hc'] at this; cases this
    · have := fresh c hu' hx'; rw [← hs, has_voted hb'] at this; cases this
    · exact honest_notar_unique h2 hb' hc' hs

/-- With less than 20% dishonest stake, a slot has at most one finalized block. -/
theorem same_slot_safe {N : Net} {T : Tree} {L : Log} {b c}
    (hA : 5 * N.st (fun v => !honest N T v L) < N.total)
    (hb : finalized N T L b = true) (hc : finalized N T L c = true)
    (hs : T.slot b = T.slot c) : b = c := by
  refine Decidable.byContradiction fun hne => ?_
  have h1 := same_slot_fork_exposes hb hc
  have h2 : N.st (fun v => L.has v (.notar b) && L.has v (.notar c)) ≤
      N.st (fun v => !honest N T v L) := sumTo_mono _ (fun v hv => by
    simp only [Bool.and_eq_true] at hv
    cases hh : honest N T v L
    · rfl
    · exact absurd (honest_notar_unique hh hv.1 hv.2 hs) hne) _
  omega

/-! ## Different slots: a fork that leaves no trace

Five validators with equal stake. Validator `0` cheats.

* Slot 4: the others notarize and finalize block `1`. Validator `0` skips.
* Slot 8: the leader proposes block `2` on top of *genesis*, as if slot 4 had been skipped.
  The others refuse it and skip. Validator `0` votes for it: its only illegitimate vote, as
  slot 4 has no skip certificate. Now 20% voted for block `2` and 80% to skip, so
  `SafeToNotar` holds and the others cast notar-fallback votes. Block `2` is certified.
* Slot 12: block `3` on top of block `2`. Its parent is ready. Everybody finalizes it.
* All other slots are skipped. -/

def net5 : Net := ⟨5, fun _ => 1⟩

def forkTree : Tree where
  slot | 1 => 4 | 2 => 8 | 3 => 12 | _ => 0
  parent | 3 => 2 | _ => 0

def by' (vs : List Nat) (x : Vote) : Log := vs.map (·, x)
def all5 := [0, 1, 2, 3, 4]
def others := [1, 2, 3, 4]
def skips (ss : List Nat) : Log := ss.flatMap fun s => by' all5 (.skip s)

/-- Written oldest first, hence the `reverse`. -/
def forkLog : Log := List.reverse <|
  skips [1, 2, 3] ++
  by' others (.notar 1) ++ by' [0] (.skip 4) ++ by' others (.final 4) ++
  skips [5, 6, 7] ++
  by' [0] (.notar 2) ++ by' others (.skip 8) ++ by' others (.notarFb 2) ++
  skips [9, 10, 11] ++
  by' all5 (.notar 3) ++ by' all5 (.final 12)

/-- The alibi: everybody honestly does what validator `0` did. Slot 4 really is skipped. -/
def alibiLog : Log := List.reverse <|
  skips [1, 2, 3, 4, 5, 6, 7] ++ by' all5 (.notar 2) ++
  skips [9, 10, 11] ++ by' all5 (.notar 3) ++ by' all5 (.final 12)

theorem fork_conflict : Conflict forkTree 1 3 := by
  have parent_ne : ∀ c, forkTree.parent c ≠ 1 ∧ forkTree.parent c ≠ 3 := by
    intro c; simp only [forkTree]; split <;> decide
  have only : ∀ b, (∀ c, forkTree.parent c ≠ b) → ∀ c, forkTree.Anc b c → c = b := by
    intro b hb c h
    induction h with
    | refl => rfl
    | step _ ih => exact absurd ih (hb _)
  exact ⟨fun h => absurd (only 1 (fun c => (parent_ne c).1) 3 h) (by decide),
    fun h => absurd (only 3 (fun c => (parent_ne c).2) 1 h) (by decide)⟩

/-- **A validator with exactly 20% of stake can fork the chain with one illegitimate vote,
and its own votes cannot convict it.** -/
theorem traceless_fork :
    -- two conflicting blocks are finalized
    finalized net5 forkTree forkLog 1 = true ∧ finalized net5 forkTree forkLog 3 = true ∧
    Conflict forkTree 1 3 ∧
    -- validator 0 holds exactly 20% of stake, and everybody else is honest
    5 * net5.st (· == 0) = net5.total ∧
    (∀ v < 5, v ≠ 0 → honest net5 forkTree v forkLog = true) ∧
    -- exactly one vote broke the rules
    violations net5 forkTree forkLog = [(0, .notar 2)] ∧
    -- an honest validator in an honest network could have signed all that validator 0 signed
    Deniable net5 forkTree 0 forkLog :=
  ⟨by decide +kernel, by decide +kernel, fork_conflict, by decide +kernel, by decide +kernel,
    by decide +kernel, alibiLog, by decide +kernel, by decide +kernel⟩

/-! ## Axiom audit: the build fails if a `sorry` or extra axiom gets in -/

/-- info: 'Alpenglow.same_slot_fork_exposes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_slot_fork_exposes

/-- info: 'Alpenglow.same_slot_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_slot_safe

/-- info: 'Alpenglow.traceless_fork' depends on axioms: [propext] -/
#guard_msgs in #print axioms traceless_fork

end Alpenglow
