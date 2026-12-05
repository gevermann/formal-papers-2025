module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Long Phuoc Pham, Yeow Meng Chee, Kui
   Cai, Van Khu Vu, "Sequence Reconstruction for Sticky Insertion/Deletion Channels",
   arXiv:2504.19363 (v2), https://arxiv.org/abs/2504.19363. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StickyInsdel
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Size of Sticky Insertion-Deletion Error Balls

This module formalizes Sections 2 and 3 of Pham, Chee, Cai, and Vu, *"Sequence Reconstruction
for Sticky Insertion/Deletion Channels"* (`arXiv:2504.19363v2`), proved in Lean with standard
axioms:

1. **Sticky and asymmetric error balls and recursive maximum size (`stickyBall`,
   `stickyBallInter`, `asymBallInter`, `ballMaxRec`, `ballMaxRecInt`)**:
   defining the `(t, s)` sticky insertion-deletion error ball `B_{t,s}(x)` on words, two-ball
   intersections `B_{t,s}(x₁, x₂)` and `A_{t,s}(u₁, u₂)`, the recursive maximum ball size
   `A_{t,s}(r)` (`ballMaxRec`), and its integer-indexed extension (`ballMaxRecInt`) vanishing
   for negative budgets.
2. **Shift monotonicity and exact maximum ball cardinalities (`lemma1_card_asymBall_le_shift`,
   `lemma2_card_asymBall_eq_of_ge`, `max_card_asymBall_eq`, `max_card_stickyBall_eq`)**:
   proving that shifting all run lengths upward by `s` never decreases asymmetric ball size,
   that every run-length tuple with entries at least `s + 1` attains `ballMaxRec t s r`, and
   that the supremum of `(t, s)` ball cardinalities over all `r`-run tuples (`1 ≤ r`) and over
   all `r`-run words (for any alphabet admitting an `r`-run word) equals `ballMaxRec t s r`.
3. **Bivariate generating function and repaired closed-form formula (`ballMaxGenFun`,
   `ballMaxGenFun_recurrence`, `ballMaxGenFun_zero`, `ballMaxGenFun_one`,
   `ballMaxGenFun_closed_form`, `ballMaxClosedForm`, `ballMaxRec_eq_closedForm`)**:
   proving the bivariate ordinary generating-function recurrence
   `(1 - y)(1 - x) f_{r+1}(x, y) = (1 - xy) f_r(x, y)` in `ℤ⟦y⟧⟦x⟧`, deriving the rational
   identity `(1 - y)^{r+1}(1 - x)^{r+1} f_r(x, y) = (1 - xy)^r`, and extracting coefficients
   to prove the repaired alternating binomial sum formula for `A_{t,s}(r)`.

## Main declarations

- `stickyBall`, `stickyBallInter`, `asymBallInter`, `card_stickyBall_eq`,
  `card_stickyBallInter_eq`, `card_stickyBall_le`, `card_stickyBall_eq_of_ge`:
  paper wrappers and basic cardinality identities for `(t, s)` sticky error balls and their
  intersections.
- `ballMaxRec`, `ballMaxRec_zero`, `ballMaxRec_one`, `ballMaxRec_succ`, `ballMaxRec_pos`,
  `ballMaxRec_comm`, `ballMaxRec_mono_left`, `ballMaxRec_mono_right`, `ballMaxRecInt`,
  `ballMaxRecInt_natCast`, `ballMaxRecInt_of_neg_left`, `ballMaxRecInt_of_neg_right`,
  `ballMaxRecInt_of_nonneg`, `ballMaxRecInt_mono_left`, `ballMaxRecInt_mono_right`:
  the recursive function `A_{t,s}(r)` and its integer-budget extension.
- `lemma1_card_asymBall_le_shift`, `lemma2_card_asymBall_eq_of_ge`, `max_card_asymBall_eq`,
  `max_card_stickyBall_eq`:
  shift inequality, interior attainment, and exact supremum characterizations of maximum ball
  size.
- `ballMaxGenFun`, `ballMaxGenFun_recurrence`, `ballMaxGenFun_zero`, `ballMaxGenFun_one`,
  `ballMaxGenFun_closed_form`, `ballMaxClosedForm`, `ballMaxRec_eq_closedForm`,
  `erratum_closedForm_sign_witness`:
  bivariate generating function, functional equation, closed-form product identity, repaired
  alternating binomial formula, and counterexample witness for the sign typo in the source.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2504.19363v2`):
  - Section 2: `stickyBall`, `stickyBallInter`, `asymBallInter`,
    `card_stickyBall_eq`, `card_stickyBallInter_eq`.
  - Section 3:
    - Eq. (1): `ballMaxRec`, `ballMaxRec_zero`, `ballMaxRec_one`,
      `ballMaxRec_succ`, `ballMaxRecInt`.
    - Lemma 1: `lemma1_card_asymBall_le_shift`.
    - Lemma 2: `lemma2_card_asymBall_eq_of_ge`.
    - Theorem 1 / Eq. (2): `max_card_asymBall_eq`, `max_card_stickyBall_eq`.
    - Eqs. (4)–(6): `ballMaxGenFun`, `ballMaxGenFun_recurrence`, `ballMaxGenFun_zero`,
      `ballMaxGenFun_one`, `ballMaxGenFun_closed_form`.
    - Eq. (7): `ballMaxClosedForm`, `ballMaxRec_eq_closedForm`.
-/

@[expose] public section

open scoped Finset Nat

namespace Papers.arxiv_2504_19363

section Definitions

/-- The `(t, s)` sticky insertion-deletion error ball centered at `x : List α`. -/
def stickyBall {α : Type*} [DecidableEq α] (t s : ℕ) (x : List α) : Finset (List α) :=
  x.stickyInsdelBall t s

/-- Definitional unfolding of `stickyBall`. -/
theorem stickyBall_def {α : Type*} [DecidableEq α] (t s : ℕ) (x : List α) :
    stickyBall t s x = x.stickyInsdelBall t s :=
  rfl

@[simp]
theorem mem_stickyBall_iff {α : Type*} [DecidableEq α] (t s : ℕ) (x y : List α) :
    y ∈ stickyBall t s x ↔ List.IsStickyInsdelReachable t s x y :=
  List.mem_stickyInsdelBall_iff_isStickyInsdelReachable t s x y

/-- The intersection of two `(t, s)` sticky insertion-deletion error balls centered at `x₁` and
`x₂`. -/
def stickyBallInter {α : Type*} [DecidableEq α] (t s : ℕ) (x₁ x₂ : List α) :
    Finset (List α) :=
  stickyBall t s x₁ ∩ stickyBall t s x₂

/-- Definitional unfolding of `stickyBallInter`. -/
theorem stickyBallInter_def {α : Type*} [DecidableEq α] (t s : ℕ) (x₁ x₂ : List α) :
    stickyBallInter t s x₁ x₂ = stickyBall t s x₁ ∩ stickyBall t s x₂ :=
  rfl

@[simp]
theorem mem_stickyBallInter_iff {α : Type*} [DecidableEq α] (t s : ℕ) (x₁ x₂ y : List α) :
    y ∈ stickyBallInter t s x₁ x₂ ↔ y ∈ stickyBall t s x₁ ∧ y ∈ stickyBall t s x₂ :=
  Finset.mem_inter

/-- The intersection of two `(t, s)` asymmetric run-length error balls centered at `u₁` and `u₂`. -/
def asymBallInter (t s : ℕ) {r : ℕ} (u₁ u₂ : Combinatorics.PosRunTuple r) :
    Finset (Combinatorics.PosRunTuple r) :=
  Combinatorics.asymBall t s u₁ ∩ Combinatorics.asymBall t s u₂

/-- Definitional unfolding of `asymBallInter`. -/
theorem asymBallInter_def (t s : ℕ) {r : ℕ} (u₁ u₂ : Combinatorics.PosRunTuple r) :
    asymBallInter t s u₁ u₂ = Combinatorics.asymBall t s u₁ ∩ Combinatorics.asymBall t s u₂ :=
  rfl

@[simp]
theorem mem_asymBallInter_iff (t s : ℕ) {r : ℕ} (u₁ u₂ v : Combinatorics.PosRunTuple r) :
    v ∈ asymBallInter t s u₁ u₂ ↔
      v ∈ Combinatorics.asymBall t s u₁ ∧ v ∈ Combinatorics.asymBall t s u₂ :=
  Finset.mem_inter

/-- The cardinality of `stickyBall t s x` equals the cardinality of the `(t, s)` asymmetric
run-length error ball around `List.runTupleOfWord x`. -/
theorem card_stickyBall_eq {α : Type*} [DecidableEq α] (t s : ℕ) (x : List α) :
    #(stickyBall t s x) = #(Combinatorics.asymBall t s (List.runTupleOfWord x)) :=
  List.card_stickyInsdelBall_eq t s x

/-- Exact cardinality of `stickyBallInter t s x₁ x₂`: zero when `x₁` and `x₂` have distinct
Smirnov collapses, and `#(asymBallInter t s ...)` when their Smirnov collapses agree. -/
theorem card_stickyBallInter_eq {α : Type*} [DecidableEq α] (t s : ℕ) (x₁ x₂ : List α) :
    #(stickyBallInter t s x₁ x₂) =
      if h : x₁.collapse = x₂.collapse then
        #(asymBallInter t s (List.runTupleOfWord x₁)
          ((List.runTupleOfWord x₂).cast (congrArg List.length h.symm)))
      else 0 :=
  List.card_stickyInsdelBall_inter_eq t s t s x₁ x₂

/-- Recursive function `A_{t,s}(r)` giving the maximum cardinality of a `(t, s)` sticky
insertion-deletion error ball over `r`-run words (extended to `r = 0` by `A_{t,s}(0) = 1`). -/
def ballMaxRec (t s r : ℕ) : ℕ :=
  Combinatorics.asymBallMaxSize t s r

/-- Definitional unfolding of `ballMaxRec`. -/
theorem ballMaxRec_def (t s r : ℕ) :
    ballMaxRec t s r = Combinatorics.asymBallMaxSize t s r :=
  rfl

@[simp, grind =]
theorem ballMaxRec_zero (t s : ℕ) : ballMaxRec t s 0 = 1 :=
  Combinatorics.asymBallMaxSize_zero t s

@[simp, grind =]
theorem ballMaxRec_one (t s : ℕ) : ballMaxRec t s 1 = t + s + 1 :=
  Combinatorics.asymBallMaxSize_one t s

/-- One-step recurrence unfolding of `ballMaxRec`. -/
theorem ballMaxRec_succ (t s r : ℕ) :
    ballMaxRec t s (r + 1) =
      (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s r) +
        (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) r) +
        ballMaxRec t s r :=
  Combinatorics.asymBallMaxSize_succ t s r

/-- Every value of `ballMaxRec` is at least `1`. -/
theorem ballMaxRec_pos (t s r : ℕ) : 1 ≤ ballMaxRec t s r :=
  Combinatorics.asymBallMaxSize_pos t s r

/-- Symmetry of `ballMaxRec` in the insertion and deletion budgets `t` and `s`. -/
theorem ballMaxRec_comm (t s r : ℕ) : ballMaxRec t s r = ballMaxRec s t r :=
  Combinatorics.asymBallMaxSize_comm t s r

/-- Monotonicity of `ballMaxRec` in the insertion budget `t`. -/
theorem ballMaxRec_mono_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (s r : ℕ) :
    ballMaxRec t₁ s r ≤ ballMaxRec t₂ s r :=
  Combinatorics.asymBallMaxSize_mono_left ht s r

/-- Monotonicity of `ballMaxRec` in the deletion budget `s`. -/
theorem ballMaxRec_mono_right (t : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (r : ℕ) :
    ballMaxRec t s₁ r ≤ ballMaxRec t s₂ r :=
  Combinatorics.asymBallMaxSize_mono_right t hs r

/-- Universal upper bound on the cardinality of `stickyBall t s x` in terms of `x.numRuns`. -/
theorem card_stickyBall_le {α : Type*} [DecidableEq α] (t s : ℕ) (x : List α) :
    #(stickyBall t s x) ≤ ballMaxRec t s x.numRuns :=
  List.card_stickyInsdelBall_le t s x

/-- Exact cardinality of `stickyBall t s x` when every run of `x` has length at least `s + 1`. -/
theorem card_stickyBall_eq_of_ge {α : Type*} [DecidableEq α] (t s : ℕ) (x : List α)
    (hx : ∀ i : Fin x.collapse.length, s + 1 ≤ (List.runTupleOfWord x).1 i) :
    #(stickyBall t s x) = ballMaxRec t s x.numRuns :=
  List.card_stickyInsdelBall_eq_of_ge t s x hx

/-- Integer-indexed extension of `ballMaxRec`, returning `0` whenever `t < 0` or `s < 0`
(matching the source convention `A_{t,s}(r) = 0` for `t, s < 0`). -/
def ballMaxRecInt (t s : ℤ) (r : ℕ) : ℕ :=
  if 0 ≤ t then if 0 ≤ s then ballMaxRec t.toNat s.toNat r else 0 else 0

/-- Definitional unfolding of `ballMaxRecInt`. -/
theorem ballMaxRecInt_def (t s : ℤ) (r : ℕ) :
    ballMaxRecInt t s r =
      if 0 ≤ t then if 0 ≤ s then ballMaxRec t.toNat s.toNat r else 0 else 0 :=
  rfl

@[simp]
theorem ballMaxRecInt_natCast (t s r : ℕ) :
    ballMaxRecInt (t : ℤ) (s : ℤ) r = ballMaxRec t s r := by
  simp [ballMaxRecInt]

@[simp]
theorem ballMaxRecInt_of_neg_left {t : ℤ} (ht : t < 0) (s : ℤ) (r : ℕ) :
    ballMaxRecInt t s r = 0 := by
  rw [ballMaxRecInt, ite_eq_right (not_le.mpr ht)]

@[simp]
theorem ballMaxRecInt_of_neg_right (t : ℤ) {s : ℤ} (hs : s < 0) (r : ℕ) :
    ballMaxRecInt t s r = 0 := by
  rw [ballMaxRecInt, ite_eq_right (not_le.mpr hs), ite_self]

/-- Evaluation of `ballMaxRecInt` on nonnegative integer budgets `t` and `s`. -/
theorem ballMaxRecInt_of_nonneg {t s : ℤ} (ht : 0 ≤ t) (hs : 0 ≤ s) (r : ℕ) :
    ballMaxRecInt t s r = ballMaxRec t.toNat s.toNat r := by
  rw [ballMaxRecInt, ite_eq_left ht, ite_eq_left hs]

/-- Symmetry of `ballMaxRecInt` in the two integer budgets `t` and `s`. -/
theorem ballMaxRecInt_comm (t s : ℤ) (r : ℕ) :
    ballMaxRecInt t s r = ballMaxRecInt s t r := by
  by_cases ht : 0 ≤ t <;> by_cases hs : 0 ≤ s
  · rw [ballMaxRecInt_of_nonneg ht hs, ballMaxRecInt_of_nonneg hs ht, ballMaxRec_comm]
  · rw [ballMaxRecInt_of_neg_right t (not_le.mp hs), ballMaxRecInt_of_neg_left (not_le.mp hs)]
  · rw [ballMaxRecInt_of_neg_left (not_le.mp ht), ballMaxRecInt_of_neg_right s (not_le.mp ht)]
  · rw [ballMaxRecInt_of_neg_left (not_le.mp ht), ballMaxRecInt_of_neg_left (not_le.mp hs)]

/-- Monotonicity of `ballMaxRecInt` in the first integer budget `t`. -/
theorem ballMaxRecInt_mono_left {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂) (s : ℤ) (r : ℕ) :
    ballMaxRecInt t₁ s r ≤ ballMaxRecInt t₂ s r := by
  by_cases h1 : 0 ≤ t₁
  · have h2 : 0 ≤ t₂ := h1.trans ht
    by_cases hs : 0 ≤ s
    · rw [ballMaxRecInt_of_nonneg h1 hs, ballMaxRecInt_of_nonneg h2 hs]
      exact ballMaxRec_mono_left (Int.toNat_le_toNat ht) s.toNat r
    · rw [ballMaxRecInt_of_neg_right t₁ (not_le.mp hs),
        ballMaxRecInt_of_neg_right t₂ (not_le.mp hs)]
  · rw [ballMaxRecInt_of_neg_left (not_le.mp h1)]
    exact Nat.zero_le _

/-- Monotonicity of `ballMaxRecInt` in the second integer budget `s`. -/
theorem ballMaxRecInt_mono_right (t : ℤ) {s₁ s₂ : ℤ} (hs : s₁ ≤ s₂) (r : ℕ) :
    ballMaxRecInt t s₁ r ≤ ballMaxRecInt t s₂ r := by
  rw [ballMaxRecInt_comm t s₁ r, ballMaxRecInt_comm t s₂ r]
  exact ballMaxRecInt_mono_left hs t r

end Definitions

section MaxBallSize

/-- Shifting a run-length tuple upward by `s` never decreases the cardinality of its `(t, s)`
asymmetric error ball. -/
theorem lemma1_card_asymBall_le_shift (t s : ℕ) {r : ℕ} (u : Combinatorics.PosRunTuple r) :
    #(Combinatorics.asymBall t s u) ≤ #(Combinatorics.asymBall t s (u.shift s)) :=
  Combinatorics.card_asymBall_le_shift t s u

/-- Whenever every run length of `u` is at least `s + 1`, the `(t, s)` asymmetric error ball
around `u` attains `ballMaxRec t s r`. -/
theorem lemma2_card_asymBall_eq_of_ge (t s : ℕ) {r : ℕ} (u : Combinatorics.PosRunTuple r)
    (hu : ∀ i : Fin r, s + 1 ≤ u.1 i) :
    #(Combinatorics.asymBall t s u) = ballMaxRec t s r :=
  Combinatorics.card_asymBall_eq_of_ge t s u hu

/-- The maximum cardinality of a `(t, s)` asymmetric error ball over positive `r`-run tuples
(`1 ≤ r`) equals `ballMaxRec t s r`. -/
theorem max_card_asymBall_eq (t s : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    sSup {k : ℕ | ∃ u : Combinatorics.PosRunTuple r, #(Combinatorics.asymBall t s u) = k} =
      ballMaxRec t s r := by
  cases r with
  | zero => exact absurd hr (Nat.not_succ_le_zero 0)
  | succ r =>
    let S : Set ℕ :=
      {k : ℕ | ∃ u : Combinatorics.PosRunTuple (r + 1), #(Combinatorics.asymBall t s u) = k}
    have hbdd : BddAbove S := by
      refine ⟨ballMaxRec t s (r + 1), ?_⟩
      rintro k ⟨u, rfl⟩
      exact Combinatorics.card_asymBall_le t s u
    let u₀ : Combinatorics.PosRunTuple (r + 1) :=
      ⟨fun _ ↦ s + 1, fun _ ↦ Nat.le_add_left 1 s⟩
    have hmem : ballMaxRec t s (r + 1) ∈ S :=
      ⟨u₀, lemma2_card_asymBall_eq_of_ge t s u₀ fun _ ↦ le_rfl⟩
    refine le_antisymm ?_ (le_csSup hbdd hmem)
    refine csSup_le ⟨ballMaxRec t s (r + 1), hmem⟩ ?_
    rintro k ⟨u, rfl⟩
    exact Combinatorics.card_asymBall_le t s u

/-- For any alphabet `α` and run count `r` admitting at least one `r`-run word, the maximum
cardinality of a `(t, s)` sticky insertion-deletion error ball over `r`-run words equals
`ballMaxRec t s r`. -/
theorem max_card_stickyBall_eq {α : Type*} [DecidableEq α] (t s : ℕ) {r : ℕ}
    (hne : Nonempty (List.WordsWithRuns α r)) :
    sSup {k : ℕ | ∃ x : List.WordsWithRuns α r, #(stickyBall t s x.1) = k} =
      ballMaxRec t s r := by
  let S : Set ℕ := {k : ℕ | ∃ x : List.WordsWithRuns α r, #(stickyBall t s x.1) = k}
  have hbdd : BddAbove S := by
    refine ⟨ballMaxRec t s r, ?_⟩
    rintro k ⟨x, rfl⟩
    have hle := card_stickyBall_le t s x.1
    have hruns : x.1.numRuns = r := x.2
    rwa [hruns] at hle
  rcases hne with ⟨x₀⟩
  let c : List.SmirnovWordsOfLength α r := (List.runSkeletonEquiv α r x₀).1
  let u₀ : Combinatorics.PosRunTuple r := ⟨fun _ ↦ s + 1, fun _ ↦ Nat.le_add_left 1 s⟩
  let x_max : List.WordsWithRuns α r := (List.runSkeletonEquiv α r).symm (c, u₀)
  have hskel : List.runSkeletonEquiv α r x_max = (c, u₀) :=
    (List.runSkeletonEquiv α r).apply_symm_apply (c, u₀)
  have hge : ∀ j : Fin x_max.1.collapse.length, s + 1 ≤ (List.runTupleOfWord x_max.1).1 j := by
    intro j
    let i : Fin r := j.cast x_max.2
    have hi : ((List.runSkeletonEquiv α r x_max).2).1 i = u₀.1 i :=
      congrArg (fun p : List.SmirnovWordsOfLength α r × Combinatorics.PosRunTuple r ↦ p.2.1 i)
        hskel
    change ((List.runSkeletonEquiv α r x_max).2).1 i ≥ s + 1
    rw [hi]
  have hcard : #(stickyBall t s x_max.1) = ballMaxRec t s r := by
    rw [card_stickyBall_eq_of_ge t s x_max.1 hge]
    have hruns : x_max.1.numRuns = r := x_max.2
    rw [hruns]
  have hmem : ballMaxRec t s r ∈ S := ⟨x_max, hcard⟩
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨ballMaxRec t s r, hmem⟩ ?_
  rintro k ⟨x, rfl⟩
  have hle := card_stickyBall_le t s x.1
  have hruns : x.1.numRuns = r := x.2
  rwa [hruns] at hle

end MaxBallSize

section GeneratingFunctionAndClosedForm

private theorem sum_Icc_one_sub (t : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc 1 t, g (t - i)) = ∑ k ∈ Finset.range t, g k := by
  refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem ballMaxRec_succ_range (t s r : ℕ) :
    ballMaxRec t s (r + 1) =
      (∑ k ∈ Finset.range t, ballMaxRec k s r) +
        (∑ l ∈ Finset.range s, ballMaxRec t l r) +
        ballMaxRec t s r := by
  rw [ballMaxRec_succ, sum_Icc_one_sub t (fun k ↦ ballMaxRec k s r),
    sum_Icc_one_sub s (fun l ↦ ballMaxRec t l r)]

private theorem ballMaxRec_succ_step_left (t s r : ℕ) :
    (ballMaxRec (t + 1) s (r + 1) : ℤ) - (ballMaxRec t s (r + 1) : ℤ) =
      (ballMaxRec (t + 1) s r : ℤ) +
        ∑ l ∈ Finset.range s, ((ballMaxRec (t + 1) l r : ℤ) - (ballMaxRec t l r : ℤ)) := by
  simp only [ballMaxRec_succ_range, Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum,
    Finset.sum_sub_distrib]
  ring

private theorem ballMaxRec_diff4 (t s r : ℕ) :
    (ballMaxRec (t + 1) (s + 1) (r + 1) : ℤ) - (ballMaxRec t (s + 1) (r + 1) : ℤ) -
        ((ballMaxRec (t + 1) s (r + 1) : ℤ) - (ballMaxRec t s (r + 1) : ℤ)) =
      (ballMaxRec (t + 1) (s + 1) r : ℤ) - (ballMaxRec t s r : ℤ) := by
  rw [ballMaxRec_succ_step_left t (s + 1) r, ballMaxRec_succ_step_left t s r,
    Finset.sum_range_succ]
  ring

/-- Bivariate ordinary generating function
`f_r(x, y) = ∑_{t, s ≥ 0} A_{t,s}(r) x^t y^s` in `ℤ⟦y⟧⟦x⟧`, where the outer indeterminate
`PowerSeries.X` corresponds to `t` and the inner indeterminate `PowerSeries.C PowerSeries.X`
corresponds to `s`. -/
noncomputable def ballMaxGenFun (r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun t ↦ PowerSeries.mk fun s ↦ (ballMaxRec t s r : ℤ)

/-- Definitional unfolding of `ballMaxGenFun`. -/
theorem ballMaxGenFun_def (r : ℕ) :
    ballMaxGenFun r = PowerSeries.mk fun t ↦ PowerSeries.mk fun s ↦ (ballMaxRec t s r : ℤ) :=
  rfl

@[simp]
theorem coeff_ballMaxGenFun (t s r : ℕ) :
    PowerSeries.coeff s (PowerSeries.coeff t (ballMaxGenFun r)) = (ballMaxRec t s r : ℤ) := by
  simp [ballMaxGenFun]

private theorem coeff_outer_X_mul (F : PowerSeries (PowerSeries ℤ)) (t s : ℕ) :
    PowerSeries.coeff s (PowerSeries.coeff (t + 1) (PowerSeries.X * F)) =
      PowerSeries.coeff s (PowerSeries.coeff t F) := by
  rw [PowerSeries.coeff_succ_X_mul]

private theorem coeff_outer_zero_X_mul (F : PowerSeries (PowerSeries ℤ)) (s : ℕ) :
    PowerSeries.coeff s (PowerSeries.coeff 0 (PowerSeries.X * F)) = 0 := by
  simp

private theorem coeff_outer_C_X_mul (F : PowerSeries (PowerSeries ℤ)) (t s : ℕ) :
    PowerSeries.coeff (s + 1) (PowerSeries.coeff t (PowerSeries.C PowerSeries.X * F)) =
      PowerSeries.coeff s (PowerSeries.coeff t F) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private theorem coeff_outer_C_X_mul_zero (F : PowerSeries (PowerSeries ℤ)) (t : ℕ) :
    PowerSeries.coeff 0 (PowerSeries.coeff t (PowerSeries.C PowerSeries.X * F)) = 0 := by
  simp [PowerSeries.coeff_C_mul]

private theorem coeff_one_sub_mul_one_sub (F : PowerSeries (PowerSeries ℤ)) (t s : ℕ) :
    PowerSeries.coeff s
        (PowerSeries.coeff t ((1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * F)) =
      PowerSeries.coeff s (PowerSeries.coeff t F) -
        PowerSeries.coeff s (PowerSeries.coeff t (PowerSeries.X * F)) -
        PowerSeries.coeff s (PowerSeries.coeff t (PowerSeries.C PowerSeries.X * F)) +
        PowerSeries.coeff s
          (PowerSeries.coeff t (PowerSeries.C PowerSeries.X * (PowerSeries.X * F))) := by
  have hring :
      (1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * F =
        F - PowerSeries.X * F - PowerSeries.C PowerSeries.X * F +
          PowerSeries.C PowerSeries.X * (PowerSeries.X * F) := by
    ring
  rw [hring, map_add, map_sub, map_sub, map_add, map_sub, map_sub]

/-- Bivariate generating-function recurrence
`(1 - y)(1 - x) f_{r+1}(x, y) = (1 - xy) f_r(x, y)`. -/
theorem ballMaxGenFun_recurrence (r : ℕ) :
    (1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * ballMaxGenFun (r + 1) =
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * ballMaxGenFun r := by
  ext t s
  rw [coeff_one_sub_mul_one_sub]
  have hrhs :
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * ballMaxGenFun r =
        ballMaxGenFun r - PowerSeries.C PowerSeries.X * (PowerSeries.X * ballMaxGenFun r) := by
    ring
  rw [hrhs, map_sub, map_sub]
  cases t with
  | zero =>
    cases s with
    | zero =>
      simp only [coeff_ballMaxGenFun, coeff_outer_zero_X_mul, coeff_outer_C_X_mul_zero,
        sub_zero, add_zero]
      simp [ballMaxRec_succ_range]
    | succ s =>
      simp only [coeff_ballMaxGenFun, coeff_outer_zero_X_mul, coeff_outer_C_X_mul,
        sub_zero, add_zero]
      have hcomm :
          (ballMaxRec 0 (s + 1) (r + 1) : ℤ) - (ballMaxRec 0 s (r + 1) : ℤ) =
            (ballMaxRec 0 (s + 1) r : ℤ) := by
        rw [ballMaxRec_comm 0 (s + 1) (r + 1), ballMaxRec_comm 0 s (r + 1),
          ballMaxRec_comm 0 (s + 1) r]
        exact ballMaxRec_succ_step_left s 0 r
      exact hcomm
  | succ t =>
    cases s with
    | zero =>
      simp only [coeff_ballMaxGenFun, coeff_outer_X_mul, coeff_outer_C_X_mul_zero,
        sub_zero, add_zero]
      exact ballMaxRec_succ_step_left t 0 r
    | succ s =>
      simp only [coeff_ballMaxGenFun, coeff_outer_X_mul, coeff_outer_C_X_mul]
      linarith [ballMaxRec_diff4 t s r]

/-- Base generating-function identity at `r = 0`:
`(1 - y)(1 - x) f_0(x, y) = 1`. -/
theorem ballMaxGenFun_zero :
    (1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * ballMaxGenFun 0 = 1 := by
  ext t s
  rw [coeff_one_sub_mul_one_sub]
  cases t with
  | zero =>
    cases s with
    | zero =>
      simp only [coeff_outer_zero_X_mul, coeff_outer_C_X_mul_zero, coeff_ballMaxGenFun,
        ballMaxRec_zero, Nat.cast_one]
      simp
    | succ s =>
      simp only [coeff_outer_zero_X_mul, coeff_outer_C_X_mul, coeff_ballMaxGenFun,
        ballMaxRec_zero, Nat.cast_one]
      simp
  | succ t =>
    cases s with
    | zero =>
      simp only [coeff_outer_X_mul, coeff_outer_C_X_mul_zero, coeff_ballMaxGenFun,
        ballMaxRec_zero, Nat.cast_one]
      simp
    | succ s =>
      simp only [coeff_outer_X_mul, coeff_outer_C_X_mul, coeff_ballMaxGenFun,
        ballMaxRec_zero, Nat.cast_one]
      simp

/-- Generating-function identity at `r = 1`:
`(1 - y)^2 (1 - x)^2 f_1(x, y) = 1 - xy`. -/
theorem ballMaxGenFun_one :
    (1 - PowerSeries.C PowerSeries.X) ^ 2 * (1 - PowerSeries.X) ^ 2 * ballMaxGenFun 1 =
      1 - PowerSeries.C PowerSeries.X * PowerSeries.X := by
  calc (1 - PowerSeries.C PowerSeries.X) ^ 2 * (1 - PowerSeries.X) ^ 2 * ballMaxGenFun 1
      = (1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) *
          ((1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * ballMaxGenFun (0 + 1)) := by
        ring
    _ = (1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) *
          ((1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * ballMaxGenFun 0) := by
        rw [ballMaxGenFun_recurrence 0]
    _ = (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) *
          ((1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) * ballMaxGenFun 0) := by
        ring
    _ = 1 - PowerSeries.C PowerSeries.X * PowerSeries.X := by
        rw [ballMaxGenFun_zero, mul_one]

/-- Closed-form generating-function identity for every `r : ℕ`:
`(1 - y)^{r+1} (1 - x)^{r+1} f_r(x, y) = (1 - xy)^r`. -/
theorem ballMaxGenFun_closed_form (r : ℕ) :
    (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
        ballMaxGenFun r =
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r := by
  induction r with
  | zero =>
    simpa using ballMaxGenFun_zero
  | succ r ih =>
    calc (1 - PowerSeries.C PowerSeries.X) ^ (r + 1 + 1) * (1 - PowerSeries.X) ^ (r + 1 + 1) *
            ballMaxGenFun (r + 1)
        = (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
            ((1 - PowerSeries.C PowerSeries.X) * (1 - PowerSeries.X) *
              ballMaxGenFun (r + 1)) := by
          ring
      _ = (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
            ((1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * ballMaxGenFun r) := by
          rw [ballMaxGenFun_recurrence r]
      _ = (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) *
            ((1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
              ballMaxGenFun r) := by
          ring
      _ = (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) *
            (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r := by
          rw [ih]
      _ = (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ (r + 1) := by
          ring

/-- Repaired closed-form alternating binomial sum for `A_{t,s}(r)`:
`∑_{i=0}^{\min(t, s, r)} \binom{r + t - i}{r} \binom{r + s - i}{r} \binom{r}{i} (-1)^i`. -/
def ballMaxClosedForm (t s r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (min (min t s) r + 1),
    (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
      (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i

/-- Definitional unfolding of `ballMaxClosedForm`. -/
theorem ballMaxClosedForm_def (t s r : ℕ) :
    ballMaxClosedForm t s r =
      ∑ i ∈ Finset.range (min (min t s) r + 1),
        (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
          (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i :=
  rfl

private noncomputable def binomSeries (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Nat.choose (r + n) r : ℤ)

private noncomputable def embOuter : PowerSeries ℤ →+* PowerSeries (PowerSeries ℤ) :=
  PowerSeries.map (PowerSeries.C : ℤ →+* PowerSeries ℤ)

private theorem one_sub_X_mul_binomSeries (r : ℕ) :
    (1 - PowerSeries.X) * binomSeries (r + 1) = binomSeries r := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [binomSeries]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [binomSeries, PowerSeries.coeff_mk]
    have hchoose : Nat.choose (r + 1 + (n + 1)) (r + 1) =
        Nat.choose (r + (n + 1)) r + Nat.choose (r + 1 + n) (r + 1) := by
      have h := Nat.choose_succ_succ (r + n + 1) r
      simp only [Nat.succ_eq_add_one] at h
      have heq1 : r + n + 1 + 1 = r + 1 + (n + 1) := by omega
      have heq2 : r + n + 1 = r + (n + 1) := by omega
      have heq23 : r + (n + 1) = r + 1 + n := by omega
      calc Nat.choose (r + 1 + (n + 1)) (r + 1)
          = Nat.choose (r + n + 1 + 1) (r + 1) := by rw [heq1]
        _ = Nat.choose (r + n + 1) r + Nat.choose (r + n + 1) (r + 1) := h
        _ = Nat.choose (r + (n + 1)) r + Nat.choose (r + 1 + n) (r + 1) := by
          rw [heq2]
          congr 1
          rw [heq23]
    push_cast [hchoose]
    ring

private theorem one_sub_X_pow_mul_binomSeries (r : ℕ) :
    (1 - PowerSeries.X) ^ (r + 1) * binomSeries r = 1 := by
  induction r with
  | zero =>
    ext n
    rw [pow_one, sub_mul, one_mul, map_sub]
    cases n with
    | zero => simp [binomSeries]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp [binomSeries]
  | succ r ih =>
    calc (1 - PowerSeries.X) ^ (r + 1 + 1) * binomSeries (r + 1)
        = (1 - PowerSeries.X) ^ (r + 1) * ((1 - PowerSeries.X) * binomSeries (r + 1)) := by
          ring
      _ = (1 - PowerSeries.X) ^ (r + 1) * binomSeries r := by
          rw [one_sub_X_mul_binomSeries]
      _ = 1 := ih

private theorem one_sub_X_pow_mul_embOuter (r : ℕ) :
    (1 - PowerSeries.X) ^ (r + 1) * embOuter (binomSeries r) = 1 := by
  have h : embOuter ((1 - PowerSeries.X) ^ (r + 1) * binomSeries r) = embOuter 1 :=
    congrArg embOuter (one_sub_X_pow_mul_binomSeries r)
  simpa [embOuter] using h

private theorem one_sub_C_X_pow_mul_C (r : ℕ) :
    (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * PowerSeries.C (binomSeries r) = 1 := by
  have h : PowerSeries.C ((1 - PowerSeries.X) ^ (r + 1) * binomSeries r) = PowerSeries.C 1 :=
    congrArg PowerSeries.C (one_sub_X_pow_mul_binomSeries r)
  simpa using h

private noncomputable def closedGenFun (r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r *
    embOuter (binomSeries r) * PowerSeries.C (binomSeries r)

private theorem closedGenFun_mul_denom (r : ℕ) :
    (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
        closedGenFun r =
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r := by
  calc (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) *
          closedGenFun r
      = ((1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * PowerSeries.C (binomSeries r)) *
          ((1 - PowerSeries.X) ^ (r + 1) * embOuter (binomSeries r)) *
          (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r := by
        dsimp only [closedGenFun]
        ring
    _ = (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r := by
        rw [one_sub_C_X_pow_mul_C, one_sub_X_pow_mul_embOuter, one_mul, one_mul]

private theorem denom_ne_zero (r : ℕ) :
    (1 - PowerSeries.C PowerSeries.X) ^ (r + 1) * (1 - PowerSeries.X) ^ (r + 1) ≠
      (0 : PowerSeries (PowerSeries ℤ)) := by
  intro h
  have h1 := congrArg (fun p : PowerSeries (PowerSeries ℤ) ↦
    PowerSeries.constantCoeff (PowerSeries.constantCoeff p)) h
  simp at h1

private theorem ballMaxGenFun_eq_closedGenFun (r : ℕ) :
    ballMaxGenFun r = closedGenFun r := by
  apply mul_left_cancel₀ (denom_ne_zero r)
  rw [ballMaxGenFun_closed_form r, closedGenFun_mul_denom r]

private theorem coeff_closedGenFun_term (t s r i : ℕ) :
    PowerSeries.coeff s (PowerSeries.coeff t
      (PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
        (PowerSeries.X ^ i * binomSeries r)) *
        (PowerSeries.X ^ i * embOuter (binomSeries r)))) =
      if i ≤ t ∧ i ≤ s then
        (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
          (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i
      else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases ht : i ≤ t
  · dsimp only [embOuter]
    rw [ite_eq_left ht, PowerSeries.coeff_map, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    by_cases hs : i ≤ s
    · rw [ite_eq_left hs, ite_eq_left ⟨ht, hs⟩]
      simp only [binomSeries, PowerSeries.coeff_mk]
      have hti : r + (t - i) = r + t - i := by omega
      have hsi : r + (s - i) = r + s - i := by omega
      rw [hti, hsi]
      ring
    · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs h.2)]
      simp
  · rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht h.1)]
    simp

/-- Exact closed-form evaluation of `ballMaxRec t s r` for all `t, s, r : ℕ`. -/
theorem ballMaxRec_eq_closedForm (t s r : ℕ) :
    (ballMaxRec t s r : ℤ) = ballMaxClosedForm t s r := by
  have hpow :
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) ^ r =
        ∑ i ∈ Finset.range (r + 1),
          PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            PowerSeries.X ^ i) * PowerSeries.X ^ i := by
    rw [sub_eq_add_neg, add_comm 1 _, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, mul_pow]
    have hneg1 : (-1 : PowerSeries (PowerSeries ℤ)) ^ i =
        PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i)) := by
      symm
      simp only [map_pow, map_neg, map_one]
    have hchoose : (Nat.choose r i : PowerSeries (PowerSeries ℤ)) =
        PowerSeries.C (PowerSeries.C (Nat.choose r i : ℤ)) := by
      simp
    rw [hneg1, hchoose, ← map_pow]
    simp only [map_mul]
    ring
  have hexpand :
      closedGenFun r =
        ∑ i ∈ Finset.range (r + 1),
          PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            (PowerSeries.X ^ i * binomSeries r)) *
            (PowerSeries.X ^ i * embOuter (binomSeries r)) := by
    dsimp only [closedGenFun]
    rw [hpow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            PowerSeries.X ^ i) * PowerSeries.X ^ i) *
          embOuter (binomSeries r) * PowerSeries.C (binomSeries r)
        = (PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            PowerSeries.X ^ i) * PowerSeries.C (binomSeries r)) *
            (PowerSeries.X ^ i * embOuter (binomSeries r)) := by
          ring
      _ = PowerSeries.C (PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            (PowerSeries.X ^ i * binomSeries r)) *
            (PowerSeries.X ^ i * embOuter (binomSeries r)) := by
          rw [← map_mul, mul_assoc]
  have hcoeff :
      PowerSeries.coeff s (PowerSeries.coeff t (closedGenFun r)) =
        ∑ i ∈ Finset.range (r + 1),
          if i ≤ t ∧ i ≤ s then
            (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
              (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i
          else 0 := by
    rw [hexpand, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ coeff_closedGenFun_term t s r i
  calc (ballMaxRec t s r : ℤ)
      = PowerSeries.coeff s (PowerSeries.coeff t (ballMaxGenFun r)) :=
        (coeff_ballMaxGenFun t s r).symm
    _ = PowerSeries.coeff s (PowerSeries.coeff t (closedGenFun r)) := by
        rw [ballMaxGenFun_eq_closedGenFun r]
    _ = ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ i ≤ t ∧ i ≤ s),
          (Nat.choose (r + t - i) r : ℤ) * (Nat.choose (r + s - i) r : ℤ) *
            (Nat.choose r i : ℤ) * (-1 : ℤ) ^ i := by
        rw [hcoeff, Finset.sum_filter]
    _ = ballMaxClosedForm t s r := by
        have hfilt : (Finset.range (r + 1)).filter (fun i ↦ i ≤ t ∧ i ≤ s) =
            Finset.range (min (min t s) r + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt, ballMaxClosedForm]

/-- Counterexample witness for the sign typo `(-1)^{r - i}` in the source closed-form sum:
for `t = 1`, `s = 1`, `r = 1` (all positive integers), `ballMaxRec 1 1 1 = 3` and
`ballMaxClosedForm 1 1 1 = 3`, whereas replacing `(-1)^i` by `(-1)^{r - i}` yields `-3`. -/
theorem erratum_closedForm_sign_witness :
    (ballMaxRec 1 1 1 : ℤ) = 3 ∧
      ballMaxClosedForm 1 1 1 = 3 ∧
      (∑ i ∈ Finset.range (min (min 1 1) 1 + 1),
        (Nat.choose (1 + 1 - i) 1 : ℤ) * (Nat.choose (1 + 1 - i) 1 : ℤ) *
          (Nat.choose 1 i : ℤ) * (-1 : ℤ) ^ (1 - i)) = -3 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [← ballMaxRec_eq_closedForm 1 1 1]
    norm_num
  · simp [Finset.sum_range_succ]

end GeneratingFunctionAndClosedForm

end Papers.arxiv_2504_19363
