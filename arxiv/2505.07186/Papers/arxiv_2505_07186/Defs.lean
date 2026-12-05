module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Salzberg, Hiroki Sayama, "Reflexive
   Composition of Elementary State Machines, with an Application to the Reversal of Cellular
   Automata Rule 90", arXiv:2505.07186, https://arxiv.org/abs/2505.07186. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Reflexive Composition of Elementary State Machines

Formalizes Section 2 and Section 3.1 of Salzberg and Sayama, *Reflexive Composition of
Elementary State
Machines, with an Application to the Reversal of Cellular Automata Rule 90* (`arXiv:2505.07186`).

## Main definitions

- `FSM`: deterministic finite-state transducer `(Q, A, δ, φ)` with conversion `FSM.toFLTS` to
  `Cslib.FLTS` and single-machine stream evolution `FSM.evolveState` / `FSM.evolveOutput`.
- `ElemFSM`, `elemFSMOfNat`, `elemFSMCode`, `elemFSMOfFin`: 2-state, 2-symbol elementary state
  machines and the 8-bit decimal naming scheme (`Table 1`).
- `m0`, `m7`, `m44`, `m45`, `m47`, `m52`, `m54`, `m60`, `m61`, `m88`, `m120`, `m135`, `m210`,
  `m218`: key elementary state machines studied in the paper (`Table 2`).
- `pairOutput`, `pairStep`: two-cell reflexive composition (`\eqref{output}`–`\eqref{transition}`).
- `latticeMsg`, `latticeOutput`, `latticeStepUnrev`, `latticeStepState`, `latticeStep`,
  `visualRow`, `trajectory`, `trajectoryOutput`: general `n`-cell lattice reflexive composition
  (`\eqref{outputn}`–`\eqref{transitionn}`) and alternating horizontal folding.
- `extendBoundary`, `extendNull`, `restrictInterior`: virtual boundary cell extensions.
- `ECA`, `ecaOfNat`, `ecaCode`, `ecaOfFin`, `ecaStep`, `ecaStepNull`, `ecaStepPeriodic`,
  `rule90`, `rule165`, `rule128`, `rule254`: Wolfram elementary cellular automata.
- `IsInputIndependent`, `IsStateReporting`, `IsMessagePropagating`: output-classification
  predicates (`\eqref{statereporting}`, Section 3.1).
-/

public section

namespace Papers.arxiv_2505_07186

/-! ### 1. Finite State Machines (Section 2.1) -/

/-- A deterministic finite-state machine (Mealy transducer) `G = (Q, A, δ, φ)` with state space
`Q`, alphabet `A`, state-transition function `delta : A → Q → Q`, and output function
`phi : A → Q → A` (`main.tex:66`). -/
@[ext]
structure FSM (Q A : Type*) where
  /-- State-transition function `δ(i, q) = δ_q(i)`. -/
  delta : A → Q → Q
  /-- Output function `φ(i, q) = φ_q(i)`. -/
  phi : A → Q → A

namespace FSM

variable {Q A : Type*}

/-- Underlying `Cslib.FLTS` obtained by forgetting the output function `φ` and flipping argument
order to match `Cslib.FLTS.tr : Q → A → Q`. -/
@[expose] def toFLTS (M : FSM Q A) : Cslib.FLTS Q A where
  tr q i := M.delta i q

/-- Dynamic state trajectory `q(t)` of a single FSM starting at `q₀` under input stream `i`
(`main.tex:68`): `q(0) = q₀` and `q(t + 1) = δ_{q(t)}(i(t))`. -/
@[expose] def evolveState (M : FSM Q A) (q₀ : Q) (i : ℕ → A) : ℕ → Q
  | 0 => q₀
  | t + 1 => M.delta (i t) (M.evolveState q₀ i t)

/-- Output stream `o(t) = φ_{q(t)}(i(t))` of a single FSM (`main.tex:68`). -/
@[expose] def evolveOutput (M : FSM Q A) (q₀ : Q) (i : ℕ → A) (t : ℕ) : A :=
  M.phi (i t) (M.evolveState q₀ i t)

@[simp]
theorem evolveState_zero (M : FSM Q A) (q₀ : Q) (i : ℕ → A) :
    M.evolveState q₀ i 0 = q₀ := rfl

@[simp]
theorem evolveState_succ (M : FSM Q A) (q₀ : Q) (i : ℕ → A) (t : ℕ) :
    M.evolveState q₀ i (t + 1) = M.delta (i t) (M.evolveState q₀ i t) := rfl

/-- Single-FSM state evolution agrees with multi-step transition `Cslib.FLTS.mtr` on the prefix of
the input stream. -/
theorem evolveState_eq_toFLTS_mtr (M : FSM Q A) (q₀ : Q) (i : ℕ → A) (t : ℕ) :
    M.evolveState q₀ i t = M.toFLTS.mtr q₀ (List.ofFn fun k : Fin t ↦ i k) := by
  induction t with
  | zero => rw [evolveState_zero, List.ofFn_zero, Cslib.FLTS.mtr_nil_eq]
  | succ t ih =>
    rw [evolveState_succ, List.ofFn_succ', List.concat_eq_append, Cslib.FLTS.mtr_concat_eq]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

end FSM

/-! ### 2. Elementary State Machines and 8-Bit Naming Scheme (Section 2.2) -/

/-- An elementary (2-state, 2-symbol) finite state machine, encoding `S0 = false`, `S1 = true`
and message symbols `0 = false`, `1 = true` (`main.tex:79`). -/
abbrev ElemFSM := FSM Bool Bool

instance : DecidableEq ElemFSM := fun M₁ M₂ ↦
  decidable_of_iff
    ((∀ i q, M₁.delta i q = M₂.delta i q) ∧ (∀ i q, M₁.phi i q = M₂.phi i q))
    ⟨fun ⟨hd, hp⟩ ↦ FSM.ext (funext fun i ↦ funext (hd i)) (funext fun i ↦ funext (hp i)),
     fun h ↦ h ▸ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Decode an 8-bit integer code into an `ElemFSM` using the bit layout of Table 1
(`\label{fsmdef}`, `main.tex:85-104`): bits 7..0 correspond to
`δ(0,S0), φ(0,S0), δ(1,S0), φ(1,S0), δ(0,S1), φ(0,S1), δ(1,S1), φ(1,S1)`. -/
@[expose] def elemFSMOfNat (m : ℕ) : ElemFSM where
  delta i q := Nat.testBit m (7 - (q.toNat * 4 + i.toNat * 2))
  phi i q := Nat.testBit m (6 - (q.toNat * 4 + i.toNat * 2))

/-- Encode an `ElemFSM` as a natural number in `0..255` (`Table 1`). -/
@[expose] def elemFSMCodeNat (M : ElemFSM) : ℕ :=
  (M.delta false false).toNat * 128 + (M.phi false false).toNat * 64 +
  (M.delta true false).toNat * 32 + (M.phi true false).toNat * 16 +
  (M.delta false true).toNat * 8 + (M.phi false true).toNat * 4 +
  (M.delta true true).toNat * 2 + (M.phi true true).toNat

/-- Every elementary FSM code is strictly less than 256. -/
theorem elemFSMCodeNat_lt (M : ElemFSM) : elemFSMCodeNat M < 256 := by
  unfold elemFSMCodeNat
  cases M.delta false false <;> cases M.phi false false <;>
  cases M.delta true false <;> cases M.phi true false <;>
  cases M.delta false true <;> cases M.phi false true <;>
  cases M.delta true true <;> cases M.phi true true <;> decide

/-- Encode an `ElemFSM` into `Fin 256` (`Table 1`). -/
@[expose] def elemFSMCode (M : ElemFSM) : Fin 256 :=
  ⟨elemFSMCodeNat M, elemFSMCodeNat_lt M⟩

private theorem elemFSM_bit_roundtrip (b7 b6 b5 b4 b3 b2 b1 b0 i q : Bool) :
    let m := b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
      b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat
    Nat.testBit m (7 - (q.toNat * 4 + i.toNat * 2)) =
      (match q, i with
       | false, false => b7 | false, true => b5 | true, false => b3 | true, true => b1) ∧
    Nat.testBit m (6 - (q.toNat * 4 + i.toNat * 2)) =
      (match q, i with
       | false, false => b6 | false, true => b4 | true, false => b2 | true, true => b0) := by
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;>
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;>
  cases i <;> cases q <;> decide

/-- Decoding after encoding recovers the original elementary FSM. -/
theorem elemFSMOfNat_elemFSMCodeNat (M : ElemFSM) :
    elemFSMOfNat (elemFSMCodeNat M) = M := by
  ext i q
  · have h := (elemFSM_bit_roundtrip
      (M.delta false false) (M.phi false false) (M.delta true false) (M.phi true false)
      (M.delta false true) (M.phi false true) (M.delta true true) (M.phi true true) i q).1
    cases i <;> cases q <;> exact h
  · have h := (elemFSM_bit_roundtrip
      (M.delta false false) (M.phi false false) (M.delta true false) (M.phi true false)
      (M.delta false true) (M.phi false true) (M.delta true true) (M.phi true true) i q).2
    cases i <;> cases q <;> exact h

private theorem nat_eq_sum_eight_bits {n : ℕ} (hn : n < 256) :
    (n.testBit 7).toNat * 128 + (n.testBit 6).toNat * 64 +
    (n.testBit 5).toNat * 32 + (n.testBit 4).toNat * 16 +
    (n.testBit 3).toNat * 8 + (n.testBit 2).toNat * 4 +
    (n.testBit 1).toNat * 2 + (n.testBit 0).toNat = n := by
  have hbit : ∀ k, (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    intro k
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]
  simp only [hbit]
  omega

/-- Encoding after decoding recovers the `Fin 256` code. -/
theorem elemFSMCode_elemFSMOfNat (n : Fin 256) :
    elemFSMCode (elemFSMOfNat n.val) = n := by
  ext
  simpa [elemFSMCode, elemFSMCodeNat, elemFSMOfNat] using nat_eq_sum_eight_bits n.isLt

/-- Bijection between `Fin 256` and `ElemFSM` (`Table 1`, `main.tex:79`). -/
@[expose] def elemFSMOfFin : Fin 256 ≃ ElemFSM where
  toFun n := elemFSMOfNat n.val
  invFun := elemFSMCode
  left_inv := elemFSMCode_elemFSMOfNat
  right_inv := elemFSMOfNat_elemFSMCodeNat

instance : Fintype ElemFSM := Fintype.ofEquiv (Fin 256) elemFSMOfFin

/-- There are exactly 256 elementary 2-state, 2-symbol finite state machines (`main.tex:79`). -/
theorem card_elemFSM : Fintype.card ElemFSM = 256 := by
  rw [Fintype.card_congr elemFSMOfFin.symm, Fintype.card_fin]

/-! ### 3. Distinguished Elementary State Machines (`Table 2`) -/

/-- `M0`: constant-zero machine (`δ = 0`, `φ = 0`). -/
@[expose] def m0 : ElemFSM := elemFSMOfNat 0

/-- `M7`: state-reporting logical-AND machine corresponding to ECA Rule 128 (`Table 2`). -/
@[expose] def m7 : ElemFSM := elemFSMOfNat 7

/-- `M44`: reversible billiard-ball machine (`Table 2`, Section 3.3.1). -/
@[expose] def m44 : ElemFSM := elemFSMOfNat 44

/-- `M45`: state-reporting modulo-2 adder corresponding to ECA Rule 90 (`Table 2`, Fig. 4). -/
@[expose] def m45 : ElemFSM := elemFSMOfNat 45

/-- `M47`: complementary mirror of `M7`, corresponding to ECA Rule 254 (`Table 2`). -/
@[expose] def m47 : ElemFSM := elemFSMOfNat 47

/-- `M52`: state-message transpose of `M44` (`main.tex:409` footnote). -/
@[expose] def m52 : ElemFSM := elemFSMOfNat 52

/-- `M54`: state-message transpose of `M45`, reversing ECA Rule 90 (`Table 2`, Section 3.4). -/
@[expose] def m54 : ElemFSM := elemFSMOfNat 54

/-- `M60`: self-transpose machine reversing ECA Rule 90 (`Table 2`, Section 3.4). -/
@[expose] def m60 : ElemFSM := elemFSMOfNat 60

/-- `M61`: substitution / binary-counter machine (`Fig. 2`, Section 3.3.2). -/
@[expose] def m61 : ElemFSM := elemFSMOfNat 61

/-- `M88`: complement of `M7`, corresponding to ECA Rule 128 (`Table 2`). -/
@[expose] def m88 : ElemFSM := elemFSMOfNat 88

/-- `M120`: mirror of `M45`, corresponding to ECA Rule 165 (`Table 2`). -/
@[expose] def m120 : ElemFSM := elemFSMOfNat 120

/-- `M135`: complementary mirror of `M45`, corresponding to ECA Rule 165 (`Table 2`). -/
@[expose] def m135 : ElemFSM := elemFSMOfNat 135

/-- `M210`: complement of `M45`, corresponding to ECA Rule 90 (`Table 2`). -/
@[expose] def m210 : ElemFSM := elemFSMOfNat 210

/-- `M218`: mirror of `M7`, corresponding to ECA Rule 254 (`Table 2`). -/
@[expose] def m218 : ElemFSM := elemFSMOfNat 218

/-- Explicit transition function of `M0`. -/
theorem m0_delta (i q : Bool) : m0.delta i q = false := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M0`. -/
theorem m0_phi (i q : Bool) : m0.phi i q = false := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M7`: logical AND `q && i`. -/
theorem m7_delta (i q : Bool) : m7.delta i q = (q && i) := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M7`: reports current state `q`. -/
theorem m7_phi (i q : Bool) : m7.phi i q = q := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M44`: `q ^^ i`. -/
theorem m44_delta (i q : Bool) : m44.delta i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M44`: `q && !i`. -/
theorem m44_phi (i q : Bool) : m44.phi i q = (q && !i) := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M45`: modulo-2 addition `q ^^ i` (`main.tex:195, 269`). -/
theorem m45_delta (i q : Bool) : m45.delta i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M45`: always reports current state `q` (`main.tex:250`). -/
theorem m45_phi (i q : Bool) : m45.phi i q = q := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M54`: sets destination state directly to input `i`
(`main.tex:376`). -/
theorem m54_delta (i q : Bool) : m54.delta i q = i := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M54`: `q ^^ i`. -/
theorem m54_phi (i q : Bool) : m54.phi i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M60`: `q ^^ i`. -/
theorem m60_delta (i q : Bool) : m60.delta i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M60`: `q ^^ i`. -/
theorem m60_phi (i q : Bool) : m60.phi i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit transition function of `M61`: `q ^^ i` (`Fig. 2`, `main.tex:119`). -/
theorem m61_delta (i q : Bool) : m61.delta i q = xor q i := by cases i <;> cases q <;> rfl

/-- Explicit output function of `M61`: logical OR `q || i` (`Fig. 2`). -/
theorem m61_phi (i q : Bool) : m61.phi i q = (q || i) := by cases i <;> cases q <;> rfl

/-- Verification of the transition/output table of `M61` (`Fig. 2`,
`main.tex:119-126`). -/
theorem m61_table :
    m61.delta false false = false ∧ m61.phi false false = false ∧
    m61.delta true false = true ∧ m61.phi true false = true ∧
    m61.delta false true = true ∧ m61.phi false true = true ∧
    m61.delta true true = false ∧ m61.phi true true = true ∧
    elemFSMCodeNat m61 = 61 := by
  decide

/-! ### 4. Reflexive Composition (Section 2.3) -/

section ReflexiveComposition

variable {Q A : Type*}

/-- Output of two-cell reflexive composition (`\eqref{output}`, `main.tex:138`):
`o(t) = φ_r(φ_s(i(t)))`. -/
@[expose] def pairOutput (M : FSM Q A) (i : A) (qs qr : Q) : A :=
  M.phi (M.phi i qs) qr

/-- State update of two-cell reflexive composition (`\eqref{transition}`, `main.tex:148-149`),
returning `(q_s(t+1), q_r(t+1)) = (δ_r(φ_s(i(t))), δ_s(i(t)))`. -/
@[expose] def pairStep (M : FSM Q A) (i : A) (qs qr : Q) : Q × Q :=
  (M.delta (M.phi i qs) qr, M.delta i qs)

/-- Message sequence piped across an `n`-cell lattice `q : Fin n → Q` starting from boundary
input `i`: `latticeMsg M i q 0 = i` and `latticeMsg M i q (k+1) = φ_{q k}(latticeMsg M i q k)`. -/
@[expose] def latticeMsg (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) : Fin (n + 1) → A :=
  Fin.induction i (fun k acc ↦ M.phi acc (q k))

@[simp]
theorem latticeMsg_zero (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) :
    latticeMsg M i q 0 = i :=
  Fin.induction_zero _ _

@[simp]
theorem latticeMsg_succ (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) (k : Fin n) :
    latticeMsg M i q k.succ = M.phi (latticeMsg M i q k.castSucc) (q k) :=
  Fin.induction_succ _ _ k

/-- Lattice (row) output (`\eqref{outputn}`, `main.tex:172`):
`o(t) = (φ_{n-1} ∘ ⋯ ∘ φ_0)(i(t))`. -/
@[expose] def latticeOutput (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) : A :=
  latticeMsg M i q (Fin.last n)

/-- Un-reversed next-state vector: cell `k` transitions under its incoming message
`latticeMsg M i q k.castSucc`. This coincides with the horizontally folded visual grid on odd
steps (`main.tex:157`). -/
@[expose] def latticeStepUnrev (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) : Fin n → Q :=
  fun k ↦ M.delta (latticeMsg M i q k.castSucc) (q k)

/-- Reflexive-composition state update (`\eqref{transitionn}`, `main.tex:180-183`): applies
`latticeStepUnrev` and reverses the lattice index order (`k ↦ k.rev`). -/
@[expose] def latticeStepState (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) : Fin n → Q :=
  fun k ↦ latticeStepUnrev M i q k.rev

/-- Combined reflexive-composition step returning `(q(t+1), o(t))`. -/
@[expose] def latticeStep (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) : (Fin n → Q) × A :=
  (latticeStepState M i q, latticeOutput M i q)

/-- `latticeOutput` equals the terminal message at `Fin.last n`. -/
theorem latticeOutput_eq_last_msg (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) :
    latticeOutput M i q = latticeMsg M i q (Fin.last n) := rfl

/-- `latticeOutput` on an empty lattice returns the boundary input `i`. -/
@[simp]
theorem latticeOutput_zero (M : FSM Q A) (i : A) (q : Fin 0 → Q) :
    latticeOutput M i q = i :=
  latticeMsg_zero M i q

/-- `latticeOutput` on a non-empty `(n + 1)`-cell lattice applies `M.phi` at the final cell. -/
theorem latticeOutput_succ (M : FSM Q A) (i : A) {n : ℕ} (q : Fin (n + 1) → Q) :
    latticeOutput M i q = M.phi (latticeMsg M i q (Fin.last n).castSucc) (q (Fin.last n)) :=
  latticeMsg_succ M i q (Fin.last n)

/-- Pointwise evaluation of `latticeStepUnrev` at cell `k`. -/
theorem latticeStepUnrev_eq_delta (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) (k : Fin n) :
    latticeStepUnrev M i q k = M.delta (latticeMsg M i q k.castSucc) (q k) := rfl

/-- Pointwise evaluation of `latticeStepState` in terms of `latticeStepUnrev`. -/
theorem latticeStepState_eq_unrev_rev (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) (k : Fin n) :
    latticeStepState M i q k = latticeStepUnrev M i q k.rev := rfl

/-- `latticeStepState` at reversed index `k.rev` equals the un-reversed transition at `k`. -/
@[simp]
theorem latticeStepState_rev (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) (k : Fin n) :
    latticeStepState M i q k.rev = M.delta (latticeMsg M i q k.castSucc) (q k) := by
  simp [latticeStepState, latticeStepUnrev]

/-- Composing `latticeStepState` with `Fin.rev` recovers `latticeStepUnrev`. -/
theorem latticeStepState_comp_rev (M : FSM Q A) (i : A) {n : ℕ} (q : Fin n → Q) :
    latticeStepState M i q ∘ Fin.rev = latticeStepUnrev M i q := by
  funext k
  exact latticeStepState_rev M i q k

/-- Visual (horizontally folded) lattice display at step `t` (`main.tex:157`): even rows preserve
index order and odd rows reverse it so physical cell positions remain vertically aligned. -/
@[expose] def visualRow (t : ℕ) {n : ℕ} (q : Fin n → Q) : Fin n → Q :=
  if Even t then q else q ∘ Fin.rev

/-- On even steps `visualRow` preserves the algebraic cell ordering. -/
theorem visualRow_of_even {t : ℕ} (ht : Even t) {n : ℕ} (q : Fin n → Q) :
    visualRow t q = q := by
  simp [visualRow, ht]

/-- On odd steps `visualRow` reverses the algebraic cell ordering. -/
theorem visualRow_of_not_even {t : ℕ} (ht : ¬ Even t) {n : ℕ} (q : Fin n → Q) :
    visualRow t q = q ∘ Fin.rev := by
  simp [visualRow, ht]

/-- Multi-step trajectory `q(t)` of an `n`-cell lattice under input stream `inputs : ℕ → A`. -/
@[expose] def trajectory (M : FSM Q A) {n : ℕ} (q₀ : Fin n → Q) (inputs : ℕ → A) :
    ℕ → Fin n → Q
  | 0 => q₀
  | t + 1 => latticeStepState M (inputs t) (trajectory M q₀ inputs t)

/-- Output stream `o(t)` of an `n`-cell lattice trajectory under input stream `inputs`. -/
@[expose] def trajectoryOutput (M : FSM Q A) {n : ℕ} (q₀ : Fin n → Q) (inputs : ℕ → A)
    (t : ℕ) : A :=
  latticeOutput M (inputs t) (trajectory M q₀ inputs t)

@[simp]
theorem trajectory_zero (M : FSM Q A) {n : ℕ} (q₀ : Fin n → Q) (inputs : ℕ → A) :
    trajectory M q₀ inputs 0 = q₀ := rfl

@[simp]
theorem trajectory_succ (M : FSM Q A) {n : ℕ} (q₀ : Fin n → Q) (inputs : ℕ → A) (t : ℕ) :
    trajectory M q₀ inputs (t + 1) =
      latticeStepState M (inputs t) (trajectory M q₀ inputs t) := rfl

/-- Reduction of general `n`-cell output (`\eqref{outputn}`) to two-cell output (`\eqref{output}`)
when `n = 2` (`main.tex:187`). -/
theorem latticeOutput_two (M : FSM Q A) (i : A) (q : Fin 2 → Q) :
    latticeOutput M i q = pairOutput M i (q 0) (q 1) := by
  have h2 : Fin.last 2 = (1 : Fin 2).succ := rfl
  have h1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have h0 : (0 : Fin 2).castSucc = 0 := rfl
  rw [latticeOutput, h2, latticeMsg_succ, h1, latticeMsg_succ, h0, latticeMsg_zero, pairOutput]

/-- Reduction of general `n`-cell transition (`\eqref{transitionn}`) to two-cell transition
(`\eqref{transition}`) when `n = 2` (`main.tex:187`). -/
theorem latticeStepState_two (M : FSM Q A) (i : A) (q : Fin 2 → Q) :
    (latticeStepState M i q 0, latticeStepState M i q 1) = pairStep M i (q 0) (q 1) := by
  apply Prod.ext
  · dsimp only
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    have h1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    have h0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [latticeStepState, hrev0, latticeStepUnrev, h1, latticeMsg_succ, h0, latticeMsg_zero]
    rfl
  · dsimp only
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    have h0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [latticeStepState, hrev1, latticeStepUnrev, h0, latticeMsg_zero]
    rfl

/-- Extend an `n`-cell lattice `q` by a left virtual boundary state `bL` and right virtual
boundary state `bR`, forming an `(n + 2)`-cell lattice (`main.tex:271, 376`). -/
@[expose] def extendBoundary {n : ℕ} (bL bR : Q) (q : Fin n → Q) : Fin (n + 2) → Q :=
  Fin.cons bL (Fin.snoc q bR)

/-- Restrict an `(n + 2)`-cell extended lattice back to its `n` interior cells. -/
@[expose] def restrictInterior {n : ℕ} (ext : Fin (n + 2) → Q) : Fin n → Q :=
  fun k ↦ ext k.succ.castSucc

@[simp]
theorem extendBoundary_zero {n : ℕ} (bL bR : Q) (q : Fin n → Q) :
    extendBoundary bL bR q 0 = bL := rfl

@[simp]
theorem extendBoundary_last {n : ℕ} (bL bR : Q) (q : Fin n → Q) :
    extendBoundary bL bR q (Fin.last (n + 1)) = bR := by
  have h : Fin.last (n + 1) = (Fin.last n).succ := rfl
  rw [h, extendBoundary, Fin.cons_succ, Fin.snoc_last]

@[simp]
theorem extendBoundary_interior {n : ℕ} (bL bR : Q) (q : Fin n → Q) (k : Fin n) :
    extendBoundary bL bR q k.castSucc.succ = q k := by
  rw [extendBoundary, Fin.cons_succ, Fin.snoc_castSucc]

@[simp]
theorem restrictInterior_extendBoundary {n : ℕ} (bL bR : Q) (q : Fin n → Q) :
    restrictInterior (extendBoundary bL bR q) = q := by
  funext k
  exact extendBoundary_interior bL bR q k

/-- Null virtual-boundary extension `[S0, q_0, ..., q_{n-1}, S0]` on a Boolean lattice. -/
abbrev extendNull {n : ℕ} (q : Fin n → Bool) : Fin (n + 2) → Bool :=
  extendBoundary false false q

/-- `extendNull` is `extendBoundary` with `false` boundary cells. -/
theorem extendNull_eq_extendBoundary {n : ℕ} (q : Fin n → Bool) :
    extendNull q = extendBoundary false false q := rfl

/-- Message propagation inside an extended `(n + 2)`-cell lattice equals message propagation on the
interior `n`-cell lattice seeded with `M.phi i bL`. -/
theorem latticeMsg_extendBoundary_succ (M : FSM Q A) (i : A) {n : ℕ} (bL bR : Q)
    (q : Fin n → Q) (k : Fin (n + 1)) :
    latticeMsg M i (extendBoundary bL bR q) k.succ.castSucc =
      latticeMsg M (M.phi i bL) q k := by
  refine Fin.induction ?_ ?_ k
  · have h : (0 : Fin (n + 1)).succ.castSucc = (0 : Fin (n + 2)).succ := rfl
    have h0 : (0 : Fin (n + 2)).castSucc = 0 := rfl
    rw [h, latticeMsg_succ, h0, latticeMsg_zero, latticeMsg_zero, extendBoundary_zero]
  · intro j ih
    have h1 : j.succ.succ.castSucc = j.succ.castSucc.succ := rfl
    have h2 : j.succ.castSucc.castSucc = j.castSucc.succ.castSucc := rfl
    rw [h1, latticeMsg_succ, h2, ih, latticeMsg_succ, Fin.castSucc_succ, extendBoundary_interior]

/-- Output of an extended `(n + 2)`-cell lattice equals `M.phi` applied to the interior output
and the right virtual boundary state `bR`. -/
theorem latticeOutput_extendBoundary (M : FSM Q A) (i : A) {n : ℕ} (bL bR : Q)
    (q : Fin n → Q) :
    latticeOutput M i (extendBoundary bL bR q) =
      M.phi (latticeOutput M (M.phi i bL) q) bR := by
  have hlast : Fin.last (n + 2) = (Fin.last (n + 1)).succ := rfl
  have hcast : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := rfl
  rw [latticeOutput, hlast, latticeMsg_succ, hcast, latticeMsg_extendBoundary_succ,
    extendBoundary_last, latticeOutput]

/-- One step on an extended `(n + 2)`-cell lattice yields an extended lattice whose interior is the
one-step evolution of `q` under input `M.phi i bL`, with updated boundary states
`bL' = M.delta (latticeOutput M (M.phi i bL) q) bR` and `bR' = M.delta i bL`. -/
theorem latticeStepState_extendBoundary (M : FSM Q A) (i : A) {n : ℕ} (bL bR : Q)
    (q : Fin n → Q) :
    latticeStepState M i (extendBoundary bL bR q) =
      extendBoundary
        (M.delta (latticeOutput M (M.phi i bL) q) bR)
        (M.delta i bL)
        (latticeStepState M (M.phi i bL) q) := by
  funext j
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [extendBoundary_zero]
    have hrev : (0 : Fin (n + 2)).rev = Fin.last (n + 1) := by ext; simp
    rw [latticeStepState, hrev, latticeStepUnrev]
    have hcast : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := rfl
    rw [hcast, latticeMsg_extendBoundary_succ, extendBoundary_last, latticeOutput]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j'
    · have h : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [h, extendBoundary_last]
      have hrev : (Fin.last (n + 1)).rev = (0 : Fin (n + 2)) := by ext; simp
      rw [latticeStepState, hrev, latticeStepUnrev]
      have h0' : (0 : Fin (n + 2)).castSucc = 0 := rfl
      rw [h0', latticeMsg_zero, extendBoundary_zero]
    · rw [extendBoundary_interior]
      have hrev : k.castSucc.succ.rev = k.rev.castSucc.succ := by
        ext
        simp [Fin.val_rev]
        omega
      rw [latticeStepState, hrev, latticeStepUnrev]
      have hmsg : latticeMsg M i (extendBoundary bL bR q) k.rev.castSucc.succ.castSucc =
          latticeMsg M (M.phi i bL) q k.rev.castSucc := by
        simpa [Fin.castSucc_succ] using
          latticeMsg_extendBoundary_succ M i bL bR q k.rev.castSucc
      rw [hmsg, extendBoundary_interior, latticeStepState, latticeStepUnrev]

end ReflexiveComposition

/-! ### 5. Elementary Cellular Automata and Row Parity -/

/-- An Elementary Cellular Automaton (ECA) local rule mapping `(left, center, right)` to the next
center bit (`main.tex:52, 269`). -/
@[ext]
structure ECA where
  /-- Local transition function `rule left center right`. -/
  rule : Bool → Bool → Bool → Bool

instance : DecidableEq ECA := fun E₁ E₂ ↦
  decidable_of_iff (∀ l c r, E₁.rule l c r = E₂.rule l c r)
    ⟨fun h ↦ ECA.ext (funext fun l ↦ funext fun c ↦ funext (h l c)),
     fun h ↦ h ▸ fun _ _ _ ↦ rfl⟩

/-- Decode a Wolfram ECA rule number `0..255` (`main.tex:41, 83`). -/
@[expose] def ecaOfNat (w : ℕ) : ECA where
  rule l c r := Nat.testBit w (l.toNat * 4 + c.toNat * 2 + r.toNat)

/-- Encode an `ECA` as its Wolfram rule number in `0..255`. -/
@[expose] def ecaCodeNat (E : ECA) : ℕ :=
  (E.rule true true true).toNat * 128 + (E.rule true true false).toNat * 64 +
  (E.rule true false true).toNat * 32 + (E.rule true false false).toNat * 16 +
  (E.rule false true true).toNat * 8 + (E.rule false true false).toNat * 4 +
  (E.rule false false true).toNat * 2 + (E.rule false false false).toNat

/-- Every Wolfram ECA rule number is strictly less than 256. -/
theorem ecaCodeNat_lt (E : ECA) : ecaCodeNat E < 256 := by
  unfold ecaCodeNat
  cases E.rule true true true <;> cases E.rule true true false <;>
  cases E.rule true false true <;> cases E.rule true false false <;>
  cases E.rule false true true <;> cases E.rule false true false <;>
  cases E.rule false false true <;> cases E.rule false false false <;> decide

/-- Encode an `ECA` into `Fin 256`. -/
@[expose] def ecaCode (E : ECA) : Fin 256 := ⟨ecaCodeNat E, ecaCodeNat_lt E⟩

private theorem eca_bit_roundtrip (b7 b6 b5 b4 b3 b2 b1 b0 l c r : Bool) :
    let w := b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
      b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat
    Nat.testBit w (l.toNat * 4 + c.toNat * 2 + r.toNat) =
      match l, c, r with
      | true, true, true => b7 | true, true, false => b6
      | true, false, true => b5 | true, false, false => b4
      | false, true, true => b3 | false, true, false => b2
      | false, false, true => b1 | false, false, false => b0 := by
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;>
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;>
  cases l <;> cases c <;> cases r <;> decide

/-- Decoding after encoding recovers the original ECA. -/
theorem ecaOfNat_ecaCodeNat (E : ECA) : ecaOfNat (ecaCodeNat E) = E := by
  ext l c r
  have h := eca_bit_roundtrip
    (E.rule true true true) (E.rule true true false)
    (E.rule true false true) (E.rule true false false)
    (E.rule false true true) (E.rule false true false)
    (E.rule false false true) (E.rule false false false) l c r
  cases l <;> cases c <;> cases r <;> exact h

/-- Encoding after decoding recovers the `Fin 256` Wolfram code. -/
theorem ecaCode_ecaOfNat (w : Fin 256) : ecaCode (ecaOfNat w.val) = w := by
  ext
  simpa [ecaCode, ecaCodeNat, ecaOfNat] using nat_eq_sum_eight_bits w.isLt

/-- Bijection between `Fin 256` and `ECA`. -/
@[expose] def ecaOfFin : Fin 256 ≃ ECA where
  toFun w := ecaOfNat w.val
  invFun := ecaCode
  left_inv := ecaCode_ecaOfNat
  right_inv := ecaOfNat_ecaCodeNat

instance : Fintype ECA := Fintype.ofEquiv (Fin 256) ecaOfFin

/-- There are 256 Elementary Cellular Automata rules. -/
theorem card_eca : Fintype.card ECA = 256 := by
  rw [Fintype.card_congr ecaOfFin.symm, Fintype.card_fin]

/-- Wolfram ECA Rule 90 (`l ^^ r`). -/
@[expose] def rule90 : ECA := ecaOfNat 90

/-- Wolfram ECA Rule 165 (`!(l ^^ r)`). -/
@[expose] def rule165 : ECA := ecaOfNat 165

/-- Wolfram ECA Rule 128 (`l && c && r`). -/
@[expose] def rule128 : ECA := ecaOfNat 128

/-- Wolfram ECA Rule 254 (`l || c || r`). -/
@[expose] def rule254 : ECA := ecaOfNat 254

/-- Local rule of Rule 90: XOR of left and right neighbors (`main.tex:269`). -/
theorem rule90_rule (l c r : Bool) : rule90.rule l c r = xor l r := by
  cases l <;> cases c <;> cases r <;> rfl

/-- Local rule of Rule 165: XNOR of left and right neighbors (`Table 2`). -/
theorem rule165_rule (l c r : Bool) : rule165.rule l c r = !(xor l r) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- Local rule of Rule 128: 3-input AND (`Table 2`). -/
theorem rule128_rule (l c r : Bool) : rule128.rule l c r = (l && c && r) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- Local rule of Rule 254: 3-input OR (`Table 2`). -/
theorem rule254_rule (l c r : Bool) : rule254.rule l c r = (l || c || r) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- One synchronous step of an `ECA` on an `n`-cell lattice with fixed left boundary `bL` and
right boundary `bR`. -/
@[expose] def ecaStep (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) : Bool :=
  let left := if h : 0 < k.val then q ⟨k.val - 1, by omega⟩ else bL
  let right := if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ else bR
  E.rule left (q k) right

/-- Pointwise evaluation of `ecaStep` in terms of `E.rule` and boundary conditionals. -/
theorem ecaStep_eq_rule (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    ecaStep E bL bR q k =
      E.rule
        (if h : 0 < k.val then q ⟨k.val - 1, by omega⟩ else bL)
        (q k)
        (if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ else bR) := rfl

/-- Evaluation of `ecaStep` at an interior cell `0 < k < n - 1`. -/
theorem ecaStep_interior (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin n)
    (hk0 : 0 < k.val) (hkn : k.val + 1 < n) :
    ecaStep E bL bR q k = E.rule (q ⟨k.val - 1, by omega⟩) (q k) (q ⟨k.val + 1, hkn⟩) := by
  simp only [ecaStep, hk0, hkn, ↓reduceDIte]

/-- Evaluation of `ecaStep` at the left boundary cell `0` when `n ≥ 2`. -/
theorem ecaStep_zero_of_lt (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin (n + 1) → Bool)
    (hn : 0 < n) :
    ecaStep E bL bR q 0 = E.rule bL (q 0) (q ⟨1, by omega⟩) := by
  have h1 : 0 + 1 < n + 1 := by omega
  simp only [ecaStep, Fin.val_zero, lt_irrefl, h1, ↓reduceDIte]

/-- Evaluation of `ecaStep` on a single-cell lattice `n = 1`. -/
theorem ecaStep_zero_one (E : ECA) (bL bR : Bool) (q : Fin 1 → Bool) :
    ecaStep E bL bR q 0 = E.rule bL (q 0) bR := by
  simp [ecaStep]

/-- Evaluation of `ecaStep` at the right boundary cell `Fin.last (n + 1)` when `n + 2 ≥ 2`. -/
theorem ecaStep_last_of_lt (E : ECA) (bL bR : Bool) {n : ℕ} (q : Fin (n + 2) → Bool) :
    ecaStep E bL bR q (Fin.last (n + 1)) = E.rule (q ⟨n, by omega⟩) (q (Fin.last (n + 1))) bR := by
  simp [ecaStep]

/-- One synchronous step of an `ECA` with null (`0`) boundary conditions (`main.tex:271`). -/
abbrev ecaStepNull (E : ECA) {n : ℕ} (q : Fin n → Bool) : Fin n → Bool :=
  ecaStep E false false q

/-- `ecaStepNull` is `ecaStep` with `false` boundary conditions. -/
theorem ecaStepNull_eq_ecaStep (E : ECA) {n : ℕ} (q : Fin n → Bool) :
    ecaStepNull E q = ecaStep E false false q := rfl

/-- One synchronous step of an `ECA` with periodic boundary conditions (`main.tex:351`). -/
@[expose] def ecaStepPeriodic (E : ECA) {n : ℕ} (q : Fin n → Bool) (k : Fin n) : Bool :=
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  let left := q ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩
  let right := q ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  E.rule left (q k) right

/-- Pointwise evaluation of `ecaStepPeriodic` in terms of `E.rule`. -/
theorem ecaStepPeriodic_eq_rule (E : ECA) {n : ℕ} (q : Fin n → Bool) (k : Fin n) :
    ecaStepPeriodic E q k =
      E.rule
        (q ⟨(k.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)
        (q k)
        (q ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩) := rfl

/-- XOR parity (sum modulo 2) of a Boolean lattice configuration `q : Fin n → Bool`. -/
@[expose] def rowParity {n : ℕ} (q : Fin n → Bool) : Bool :=
  Fin.foldl n (fun acc k ↦ xor acc (q k)) false

/-- `rowParity` on an empty lattice is `false`. -/
@[simp]
theorem rowParity_zero (q : Fin 0 → Bool) : rowParity q = false := rfl

/-- `rowParity` splits off the last coordinate of a `(n + 1)`-cell lattice. -/
theorem rowParity_succ {n : ℕ} (q : Fin (n + 1) → Bool) :
    rowParity q = xor (rowParity (fun k : Fin n ↦ q k.castSucc)) (q (Fin.last n)) := by
  simp [rowParity, Fin.foldl_succ_last]

/-- `rowParity` is additive with respect to pointwise XOR. -/
theorem rowParity_xor {n : ℕ} (p q : Fin n → Bool) :
    rowParity (fun k ↦ xor (p k) (q k)) = xor (rowParity p) (rowParity q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowParity_succ, rowParity_succ, rowParity_succ, ih]
    cases rowParity (fun k : Fin n ↦ p k.castSucc) <;>
    cases rowParity (fun k : Fin n ↦ q k.castSucc) <;>
    cases p (Fin.last n) <;> cases q (Fin.last n) <;> rfl

/-- `rowParity q = true` if and only if the number of `true` cells in `q` is odd. -/
theorem rowParity_eq_true_iff_odd_card {n : ℕ} (q : Fin n → Bool) :
    rowParity q = true ↔ Odd (Finset.univ.filter fun k : Fin n ↦ q k = true).card := by
  induction n with
  | zero =>
    simp [rowParity]
  | succ n ih =>
    rw [rowParity_succ]
    have hcard :
        (Finset.univ.filter fun k : Fin (n + 1) ↦ q k = true).card =
          (Finset.univ.filter fun k : Fin n ↦ q k.castSucc = true).card +
            if q (Fin.last n) = true then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc]
    rw [hcard]
    have ih' := ih (fun k : Fin n ↦ q k.castSucc)
    cases hlast : q (Fin.last n)
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih'
    · simp only [Bool.xor_true, Bool.not_eq_true', ↓reduceIte]
      rw [Nat.odd_add_one, ← ih']
      cases rowParity (fun k : Fin n ↦ q k.castSucc) <;> simp

/-- `rowParity` is invariant under arbitrary permutations of the lattice indices. -/
theorem rowParity_comp_equiv {n : ℕ} (q : Fin n → Bool) (e : Fin n ≃ Fin n) :
    rowParity (q ∘ e) = rowParity q := by
  suffices h : rowParity (q ∘ e) = true ↔ rowParity q = true by
    cases h1 : rowParity (q ∘ e) <;> cases h2 : rowParity q <;> simp_all
  rw [rowParity_eq_true_iff_odd_card, rowParity_eq_true_iff_odd_card]
  have hcard :
      (Finset.univ.filter fun k : Fin n ↦ (q ∘ e) k = true).card =
        (Finset.univ.filter fun k : Fin n ↦ q k = true).card := by
    refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ heq
      exact e.injective heq
    · intro k hk
      refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] at hk ⊢
      exact hk
  rw [hcard]

/-! ### 6. State-Reporting and Message-Propagating FSMs (Section 3.1) -/

section OutputClassification

variable {Q A : Type*}

/-- An FSM has input-independent (Moore-type) output if `φ_q(i)` does not depend on the input `i`.
This is the exact negation of `IsMessagePropagating`. -/
@[expose] def IsInputIndependent (M : FSM Q A) : Prop :=
  ∀ q i₁ i₂, M.phi i₁ q = M.phi i₂ q

/-- An FSM is strictly *state-reporting* (`\eqref{statereporting}`, `main.tex:241-248`) if for
every state `q`, `φ_q(i) = O q` is independent of the input `i` and distinct states yield distinct
outputs (`Function.Injective O`). -/
@[expose] def IsStateReporting (M : FSM Q A) : Prop :=
  ∃ O : Q → A, Function.Injective O ∧ ∀ q i, M.phi i q = O q

/-- An FSM is *message-propagating* (`main.tex:252-256`) if some state produces different outputs
for two distinct inputs: `∃ q i₁ i₂, φ_q(i₁) ≠ φ_q(i₂)`. -/
@[expose] def IsMessagePropagating (M : FSM Q A) : Prop :=
  ∃ q i₁ i₂, M.phi i₁ q ≠ M.phi i₂ q

/-- `IsMessagePropagating` is the exact logical negation of `IsInputIndependent`. -/
theorem isMessagePropagating_iff_not_isInputIndependent (M : FSM Q A) :
    IsMessagePropagating M ↔ ¬ IsInputIndependent M := by
  unfold IsMessagePropagating IsInputIndependent
  push Not
  rfl

/-- Every state-reporting FSM has input-independent output. -/
theorem IsStateReporting.isInputIndependent {M : FSM Q A} (h : IsStateReporting M) :
    IsInputIndependent M := by
  rcases h with ⟨O, _, hO⟩
  intro q i₁ i₂
  rw [hO, hO]

/-- No state-reporting FSM is message-propagating. -/
theorem IsStateReporting.not_isMessagePropagating {M : FSM Q A} (h : IsStateReporting M) :
    ¬ IsMessagePropagating M :=
  (isMessagePropagating_iff_not_isInputIndependent M).not.mpr (not_not.mpr h.isInputIndependent)

end OutputClassification

/-- `M45` is state-reporting (`main.tex:250`). -/
theorem m45_isStateReporting : IsStateReporting m45 :=
  ⟨id, Function.injective_id, fun q i ↦ m45_phi i q⟩

/-- `M7` is state-reporting. -/
theorem m7_isStateReporting : IsStateReporting m7 :=
  ⟨id, Function.injective_id, fun q i ↦ m7_phi i q⟩

/-- `M61` is message-propagating since `φ_{S0}(0) = 0 ≠ 1 = φ_{S0}(1)` (`main.tex:258`). -/
theorem m61_isMessagePropagating : IsMessagePropagating m61 :=
  ⟨false, false, true, by decide⟩

/-- `M44` is message-propagating (`Section 3.3.1`). -/
theorem m44_isMessagePropagating : IsMessagePropagating m44 :=
  ⟨true, false, true, by decide⟩

/-- `M54` is message-propagating (`Section 3.4`). -/
theorem m54_isMessagePropagating : IsMessagePropagating m54 :=
  ⟨false, false, true, by decide⟩

/-- `M60` is message-propagating (`Section 3.4`). -/
theorem m60_isMessagePropagating : IsMessagePropagating m60 :=
  ⟨false, false, true, by decide⟩

/-- Formalization Note (`main.tex:245-256`): `M0` is neither strictly state-reporting (since both
`S0` and `S1` output `0`, violating injectivity of `q ↦ O_q`) nor message-propagating (since its
output never depends on the input). Thus `IsMessagePropagating` is strictly the negation of
`IsInputIndependent`, rather than the negation of injective `IsStateReporting`. -/
theorem m0_not_stateReporting_and_not_messagePropagating :
    ¬ IsStateReporting m0 ∧ ¬ IsMessagePropagating m0 := by
  constructor
  · rintro ⟨O, hinj, hO⟩
    have h0 : O false = false := (hO false false).symm.trans (m0_phi false false)
    have h1 : O true = false := (hO true false).symm.trans (m0_phi false true)
    have : false = true := hinj (h0.trans h1.symm)
    exact Bool.false_ne_true this
  · rintro ⟨q, i₁, i₂, hne⟩
    exact hne ((m0_phi i₁ q).trans (m0_phi i₂ q).symm)

/-- Decidable characterization of `IsStateReporting` on `ElemFSM`. -/
theorem isStateReporting_elemFSM_iff (M : ElemFSM) :
    IsStateReporting M ↔
      (∀ q i₁ i₂, M.phi i₁ q = M.phi i₂ q) ∧ M.phi false false ≠ M.phi false true := by
  constructor
  · rintro ⟨O, hinj, hO⟩
    refine ⟨fun q i₁ i₂ ↦ (hO q i₁).trans (hO q i₂).symm, ?_⟩
    rw [hO false false, hO true false]
    intro heq
    exact Bool.false_ne_true (hinj heq)
  · rintro ⟨hindep, hne⟩
    refine ⟨fun q ↦ M.phi false q, ?_, fun q i ↦ hindep q i false⟩
    intro q₁ q₂ hq
    cases q₁ <;> cases q₂
    · rfl
    · exact absurd hq hne
    · exact absurd hq.symm hne
    · rfl

/-- Equivalence separating an `ElemFSM` into its 4-bit transition table and 4-bit output table. -/
@[expose] def elemFSMEquivProd : ElemFSM ≃ (Bool → Bool → Bool) × (Bool → Bool → Bool) where
  toFun M := (M.delta, M.phi)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_boolFun2 : Fintype.card (Bool → Bool → Bool) = 16 := by
  simp

private theorem card_filter_phi_classes :
    (Finset.univ.filter fun φ : Bool → Bool → Bool ↦
        (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧ φ false false ≠ φ false true).card = 2 ∧
    (Finset.univ.filter fun φ : Bool → Bool → Bool ↦
        (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧ φ false false = φ false true).card = 2 ∧
    (Finset.univ.filter fun φ : Bool → Bool → Bool ↦
        ∃ q i₁ i₂, φ i₁ q ≠ φ i₂ q).card = 12 := by
  let s1 := Finset.univ.filter fun φ : Bool → Bool → Bool ↦
    (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧ φ false false ≠ φ false true
  let s2 := Finset.univ.filter fun φ : Bool → Bool → Bool ↦
    (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧ φ false false = φ false true
  let s3 := Finset.univ.filter fun φ : Bool → Bool → Bool ↦
    ∃ q i₁ i₂, φ i₁ q ≠ φ i₂ q
  have hs1 : s1 = ({(fun _ q ↦ q), (fun _ q ↦ !q)} : Finset (Bool → Bool → Bool)) := by
    ext φ
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hindep, hne⟩
      cases h0 : φ false false <;> cases h1 : φ false true
      · exact absurd (h0.trans h1.symm) hne
      · left; funext i q; rw [hindep q i false]; cases q <;> assumption
      · right; funext i q; rw [hindep q i false]; cases q <;> assumption
      · exact absurd (h0.trans h1.symm) hne
    · rintro (rfl | rfl) <;> simp
  have hs2 : s2 = ({(fun _ _ ↦ false), (fun _ _ ↦ true)} : Finset (Bool → Bool → Bool)) := by
    ext φ
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hindep, heq⟩
      cases h0 : φ false false
      · left; funext i q; rw [hindep q i false]; cases q
        · exact h0
        · exact heq.symm.trans h0
      · right; funext i q; rw [hindep q i false]; cases q
        · exact h0
        · exact heq.symm.trans h0
    · rintro (rfl | rfl) <;> simp
  have hc1 : s1.card = 2 := by
    rw [hs1, Finset.card_pair]
    intro h
    have := congrFun (congrFun h false) false
    exact Bool.false_ne_true this
  have hc2 : s2.card = 2 := by
    rw [hs2, Finset.card_pair]
    intro h
    have := congrFun (congrFun h false) false
    exact Bool.false_ne_true this
  have hdisj12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro φ h1 h2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2.2
  have hdisj123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro φ h12 h3
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at h12 h3
    rcases h3 with ⟨q, i₁, i₂, hne⟩
    rcases h12 with ⟨hindep, _⟩ | ⟨hindep, _⟩ <;> exact hne (hindep q i₁ i₂)
  have hunion : (s1 ∪ s2) ∪ s3 = Finset.univ := by
    ext φ
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases h : ∀ q i₁ i₂, φ i₁ q = φ i₂ q
    · by_cases heq : φ false false = φ false true
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inl (Or.inl ⟨h, heq⟩)
    · push Not at h
      exact Or.inr h
  have htot : (s1 ∪ s2).card + s3.card = 16 := by
    rw [← Finset.card_union_of_disjoint hdisj123, hunion, Finset.card_univ, card_boolFun2]
  rw [Finset.card_union_of_disjoint hdisj12, hc1, hc2] at htot
  have hc3 : s3.card = 12 := by omega
  exact ⟨hc1, hc2, hc3⟩

private theorem card_filter_elemFSM_of_phi (p : (Bool → Bool → Bool) → Prop) [DecidablePred p] :
    (Finset.univ.filter fun M : ElemFSM ↦ p M.phi).card =
      16 * (Finset.univ.filter p).card := by
  have hbij :
      (Finset.univ.filter fun M : ElemFSM ↦ p M.phi).card =
        ((Finset.univ : Finset (Bool → Bool → Bool)) ×ˢ (Finset.univ.filter p)).card := by
    refine Finset.card_bij (fun M _ ↦ (M.delta, M.phi)) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hM ⊢
      exact hM
    · intro M₁ _ M₂ _ h
      exact FSM.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨d, φ⟩ h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at h
      exact ⟨⟨d, φ⟩, by simp [h], rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, card_boolFun2]

/-- Exact partition of the 256 elementary FSMs: 32 strictly state-reporting, 32 constant-output
(input-independent but non-injective), and 192 message-propagating. -/
theorem card_elemFSM_output_partition :
    (Finset.univ.filter fun M : ElemFSM ↦
        (∀ q i₁ i₂, M.phi i₁ q = M.phi i₂ q) ∧ M.phi false false ≠ M.phi false true).card = 32 ∧
    (Finset.univ.filter fun M : ElemFSM ↦
        (∀ q i₁ i₂, M.phi i₁ q = M.phi i₂ q) ∧ M.phi false false = M.phi false true).card = 32 ∧
    (Finset.univ.filter fun M : ElemFSM ↦
        ∃ q i₁ i₂, M.phi i₁ q ≠ M.phi i₂ q).card = 192 := by
  rcases card_filter_phi_classes with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [card_filter_elemFSM_of_phi (fun φ ↦ (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧
        φ false false ≠ φ false true), h1]
  · rw [card_filter_elemFSM_of_phi (fun φ ↦ (∀ q i₁ i₂, φ i₁ q = φ i₂ q) ∧
        φ false false = φ false true), h2]
  · rw [card_filter_elemFSM_of_phi (fun φ ↦ ∃ q i₁ i₂, φ i₁ q ≠ φ i₂ q), h3]

/-! ### 7. Concrete Figure Verification Examples (Figs. 1, 3, and 4) -/

/-- Verification of Fig. 1 (`\label{fsm}`, `main.tex:68-74`): three steps of `M45` starting in `S0`
on inputs `(0, 1, 0)` produce states `S0 → S0 → S1 → S1` and outputs `(0, 0, 1)`. -/
theorem fig1_m45_single_fsm :
    let inp : ℕ → Bool := fun t ↦ if t = 1 then true else false
    m45.evolveState false inp 0 = false ∧
    m45.evolveState false inp 1 = false ∧
    m45.evolveState false inp 2 = true ∧
    m45.evolveState false inp 3 = true ∧
    m45.evolveOutput false inp 0 = false ∧
    m45.evolveOutput false inp 1 = false ∧
    m45.evolveOutput false inp 2 = true := by
  decide

/-- Verification of Fig. 3 (`\label{formulation}`, `main.tex:159-164`): four steps of reflexive
composition on a 2-cell `M45` lattice starting at `(S0, S0)` with alternating input sequence
`(0, 1, 0, 1)`. -/
theorem fig3_m45_two_cell :
    let inp : ℕ → Bool := fun t ↦ t % 2 == 1
    trajectory m45 ![false, false] inp 0 = ![false, false] ∧
    visualRow 1 (trajectory m45 ![false, false] inp 1) = ![false, false] ∧
    visualRow 2 (trajectory m45 ![false, false] inp 2) = ![false, true] ∧
    visualRow 3 (trajectory m45 ![false, false] inp 3) = ![false, true] ∧
    visualRow 4 (trajectory m45 ![false, false] inp 4) = ![true, false] := by
  intro inp
  have h1 : trajectory m45 ![false, false] inp 1 = ![false, false] := by
    funext k; fin_cases k <;> decide
  have h2 : trajectory m45 ![false, false] inp 2 = ![false, true] := by
    rw [trajectory_succ, h1]; funext k; fin_cases k <;> decide
  have h3 : trajectory m45 ![false, false] inp 3 = ![true, false] := by
    rw [trajectory_succ, h2]; funext k; fin_cases k <;> decide
  have h4 : trajectory m45 ![false, false] inp 4 = ![true, false] := by
    rw [trajectory_succ, h3]; funext k; fin_cases k <;> decide
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [h1]; funext k; fin_cases k <;> decide
  · rw [h2]; funext k; fin_cases k <;> decide
  · rw [h3]; funext k; fin_cases k <;> decide
  · rw [h4]; funext k; fin_cases k <;> decide

/-- Verification of Fig. 4(b) (`\label{M45}`, `main.tex:195`): four steps of a 5-cell `M45`
lattice from `(0, 1, 0, 0, 1)` under null-input boundary conditions (`i(t) = 0`). -/
theorem fig4_m45_five_cell :
    let q0 : Fin 5 → Bool := ![false, true, false, false, true]
    let inp : ℕ → Bool := fun _ ↦ false
    visualRow 1 (trajectory m45 q0 inp 1) = ![false, true, true, false, true] ∧
    visualRow 2 (trajectory m45 q0 inp 2) = ![true, false, true, true, true] ∧
    visualRow 3 (trajectory m45 q0 inp 3) = ![true, true, true, false, false] ∧
    visualRow 4 (trajectory m45 q0 inp 4) = ![false, false, true, false, false] := by
  intro q0 inp
  have h1 : trajectory m45 q0 inp 1 = ![true, false, true, true, false] := by
    funext k; fin_cases k <;> decide
  have h2 : trajectory m45 q0 inp 2 = ![true, false, true, true, true] := by
    rw [trajectory_succ, h1]; funext k; fin_cases k <;> decide
  have h3 : trajectory m45 q0 inp 3 = ![false, false, true, true, true] := by
    rw [trajectory_succ, h2]; funext k; fin_cases k <;> decide
  have h4 : trajectory m45 q0 inp 4 = ![false, false, true, false, false] := by
    rw [trajectory_succ, h3]; funext k; fin_cases k <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; funext k; fin_cases k <;> decide
  · rw [h2]; funext k; fin_cases k <;> decide
  · rw [h3]; funext k; fin_cases k <;> decide
  · rw [h4]; funext k; fin_cases k <;> decide

end Papers.arxiv_2505_07186
