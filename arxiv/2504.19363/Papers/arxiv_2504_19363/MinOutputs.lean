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

public import Papers.arxiv_2504_19363.MaxBallSize
public import Papers.arxiv_2504_19363.Algorithms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Number of Distinct Outputs for Sticky-Insdel Reconstruction

This module formalizes Section 4 of Pham, Chee, Cai, and Vu, *"Sequence Reconstruction for Sticky
Insertion/Deletion Channels"* (`arXiv:2504.19363v2`), together with the end-to-end channel
reconstruction theorem connecting Section 4 to the reconstruction algorithms of Section 5, proved
under standard Lean axioms:

1. **Minimum outputs formula and algebraic identities (`minOutputsFormula`,
   `minOutputsClosedForm`, `ballMaxRec_eq_sub_add_minOutputs`, `minOutputsFormula_eq_closedForm`,
   `minOutputsFormula_zero_right`)**:
   defining `N_{t,s}(r) = ∑_{i=1}^t A_{t-i,s}(r-1) + ∑_{i=1}^s A_{t,s-i}(r-1) + 1`, establishing
   its symmetry, base case `N_{t,s}(1) = t + s + 1`, difference identity
   `N_{t,s}(r) = A_{t,s}(r) - A_{t,s}(r-1) + 1`, repaired alternating binomial closed form, and
   specialization `N_{t,0}(r) = \binom{t+r-1}{r} + 1` for pure sticky-insertion channels.
2. **Explicit lower-bound construction (`lowerBoundTupleU`, `lowerBoundTupleV`,
   `lower_bound_card_asymBallInter`, `lower_bound_card_stickyBallInter`)**:
   constructing distinct positive run-length tuples `u ≠ v` whose `(t, s)` asymmetric error balls
   intersect in at least `N_{t,s}(r) - 1` tuples (via first-coordinate stratification and the
   large-tuple ball-size formula), and lifting this witness to `r`-run words over any alphabet
   admitting distinct `r`-run words.
3. **Coordinatewise reconstruction conditions and uniqueness (`coordMin`, `coordMax`, `coordFreq`,
   `lemma3_reconstruction_conditions`, `lemma4_reconstruction_uniqueness`)**:
   proving that any nonempty sample of run-length tuples inside `asymBall t s u` satisfies the
   coordinatewise interval and frequency upper-bound conditions at every run index `j`, and that
   any sample of size at least `N_{t,s}(r)` uniquely determines `u_j` at every coordinate.
4. **Exact minimum distinct outputs and end-to-end reconstruction (`theorem1_minOutputsTuple_eq`,
   `theorem1_minOutputsWord_eq_of_one`, `theorem1_minOutputsWord_eq_of_two_le`,
   `isLeast_unique_reconstruction_outputs`, `reconstruct_channel_outputs_eq_some`)**:
   proving `N_{t,s}(r)` equals the least number of distinct channel outputs guaranteeing unique
   reconstruction, and proving that both `reconstructNaive` and `reconstructOptimized` uniquely
   recover any transmitted `r`-run word `x` from `N_{t,s}(r)` or more distinct received outputs in
   `stickyBall t s x`.

## Main declarations

- `minOutputsFormula`, `minOutputsFormula_def`, `minOutputsFormula_pos`, `minOutputsFormula_comm`,
  `minOutputsFormula_one`, `ballMaxRec_eq_sub_add_minOutputs`, `minOutputsFormula_int_eq_sub`,
  `minOutputsClosedForm`, `minOutputsFormula_eq_closedForm`, `minOutputsFormula_zero_right`:
  the minimum-outputs formula, difference identity, closed form, and `s = 0` specialization.
- `lowerBoundTupleU`, `lowerBoundTupleV`, `lowerBoundTupleU_ne_lowerBoundTupleV`,
  `lower_bound_card_asymBallInter`, `lower_bound_card_stickyBallInter`:
  explicit lower-bound tuple and word witnesses achieving intersection cardinality at least
  `minOutputsFormula t s r - 1`.
- `coordMin`, `coordMax`, `coordFreq`, `coordMin_le_coordMax`, `sum_coordFreq_Icc`,
  `ballMaxInt_eq_ballMaxRecInt`, `lemma3_reconstruction_conditions`,
  `lemma4_reconstruction_uniqueness`:
  coordinatewise sample statistics, necessary reconstruction conditions, and coordinatewise
  uniqueness.
- `unique_tuple_of_subset_asymBall`, `unique_word_of_subset_stickyBall`,
  `card_asymBallInter_le_of_ne`, `card_stickyBallInter_le_of_ne`, `maxDistinctTupleInter`,
  `maxDistinctWordInter`, `minOutputsTuple`, `minOutputsWord`, `theorem1_minOutputsTuple_eq`,
  `theorem1_minOutputsWord_eq_of_one`, `theorem1_minOutputsWord_eq_of_two_le`,
  `isLeast_unique_reconstruction_outputs`:
  upper bounds, exact maximum distinct-ball intersections, and exact minimum distinct outputs.
- `reconstruct_channel_outputs_eq_some`, `erratum_distinct_pair_witness`,
  `erratum_minOutputs_closedForm_witness`:
  end-to-end correctness of `reconstructNaive` and `reconstructOptimized` from `minOutputsFormula`
  distinct channel outputs, together with concrete witnesses for the source discrepancies.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2504.19363v2`):
  - Section 1 & Section 2: `minOutputsFormula_zero_right`
    (Yehezkeally–Schwartz specialization $s = 0$), `maxDistinctWordInter`,
    `maxDistinctTupleInter` (with distinctness `x₁ ≠ x₂` / `u₁ ≠ u₂`).
  - Section 4 (Theorem 2):
    `minOutputsFormula`, `ballMaxRec_eq_sub_add_minOutputs`, `minOutputsClosedForm`,
    `minOutputsFormula_eq_closedForm`, `theorem1_minOutputsTuple_eq`,
    `theorem1_minOutputsWord_eq_of_one`, `theorem1_minOutputsWord_eq_of_two_le`,
    `isLeast_unique_reconstruction_outputs`.
  - Section 4.1:
    `lowerBoundTupleU`, `lowerBoundTupleV`, `lowerBoundTupleU_ne_lowerBoundTupleV`,
    `lower_bound_card_asymBallInter`, `lower_bound_card_stickyBallInter`.
  - Section 4.2 (Lemma 3 and Lemma 4):
    `coordMin`, `coordMax`, `coordFreq`, `lemma3_reconstruction_conditions`,
    `lemma4_reconstruction_uniqueness`, `unique_tuple_of_subset_asymBall`,
    `unique_word_of_subset_stickyBall`, `card_asymBallInter_le_of_ne`,
    `card_stickyBallInter_le_of_ne`.
  - Section 5 Algorithm 2 (`Reconstruction`): `reconstruct_channel_outputs_eq_some`.

See `Papers/arxiv_2504_19363/README.md` (`## Formalization Notes`) for formalization notes and
counterexamples.
-/

@[expose] public section

open scoped Finset Nat

namespace Papers.arxiv_2504_19363

section MinOutputsFormula

/-- Minimum number `N_{t,s}(r)` of distinct outputs from a `(t, s)` sticky insertion-deletion
channel required to uniquely reconstruct an `r`-run sequence (`1 ≤ r`). -/
def minOutputsFormula (t s r : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1)) +
    (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1)) + 1

/-- Definitional unfolding of `minOutputsFormula`. -/
theorem minOutputsFormula_def (t s r : ℕ) :
    minOutputsFormula t s r =
      (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1)) +
        (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1)) + 1 :=
  rfl

/-- Unfolding of `minOutputsFormula t s r - 1` as the sum of the two recursive budget terms. -/
@[simp]
theorem minOutputsFormula_sub_one (t s r : ℕ) :
    minOutputsFormula t s r - 1 =
      (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1)) +
        (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1)) := by
  rw [minOutputsFormula, Nat.add_sub_cancel]

/-- Every value of `minOutputsFormula` is at least `1`. -/
theorem minOutputsFormula_pos (t s r : ℕ) : 1 ≤ minOutputsFormula t s r :=
  Nat.le_add_left 1 _

/-- Symmetry of `minOutputsFormula` in the insertion and deletion budgets `t` and `s`. -/
theorem minOutputsFormula_comm (t s r : ℕ) :
    minOutputsFormula t s r = minOutputsFormula s t r := by
  unfold minOutputsFormula
  have h1 : (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1)) =
      ∑ i ∈ Finset.Icc 1 t, ballMaxRec s (t - i) (r - 1) :=
    Finset.sum_congr rfl fun i _ ↦ ballMaxRec_comm (t - i) s (r - 1)
  have h2 : (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1)) =
      ∑ i ∈ Finset.Icc 1 s, ballMaxRec (s - i) t (r - 1) :=
    Finset.sum_congr rfl fun i _ ↦ ballMaxRec_comm t (s - i) (r - 1)
  rw [h1, h2]
  omega

/-- Evaluation of `minOutputsFormula` at `r = 1`: `N_{t,s}(1) = t + s + 1`. -/
@[simp, grind =]
theorem minOutputsFormula_one (t s : ℕ) : minOutputsFormula t s 1 = t + s + 1 := by
  unfold minOutputsFormula
  simp only [Nat.sub_self, ballMaxRec_zero, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

/-- Decomposition of `ballMaxRec t s r` (`1 ≤ r`) into `(minOutputsFormula t s r - 1)` and
`ballMaxRec t s (r - 1)`. -/
theorem ballMaxRec_eq_sub_add_minOutputs {r : ℕ} (hr : 1 ≤ r) (t s : ℕ) :
    ballMaxRec t s r = (minOutputsFormula t s r - 1) + ballMaxRec t s (r - 1) := by
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr_eq]
  rw [ballMaxRec_succ, minOutputsFormula_sub_one]

/-- Integer difference identity `N_{t,s}(r) = A_{t,s}(r) - A_{t,s}(r - 1) + 1` for `1 ≤ r`. -/
theorem minOutputsFormula_int_eq_sub {r : ℕ} (hr : 1 ≤ r) (t s : ℕ) :
    (minOutputsFormula t s r : ℤ) =
      (ballMaxRec t s r : ℤ) - (ballMaxRec t s (r - 1) : ℤ) + 1 := by
  have hrec := ballMaxRec_eq_sub_add_minOutputs hr t s
  have hpos := minOutputsFormula_pos t s r
  omega

/-- Repaired closed-form expression for `N_{t,s}(r)` as `ballMaxClosedForm t s r -
ballMaxClosedForm t s (r - 1) + 1`. -/
def minOutputsClosedForm (t s r : ℕ) : ℤ :=
  ballMaxClosedForm t s r - ballMaxClosedForm t s (r - 1) + 1

/-- Definitional unfolding of `minOutputsClosedForm`. -/
theorem minOutputsClosedForm_def (t s r : ℕ) :
    minOutputsClosedForm t s r =
      ballMaxClosedForm t s r - ballMaxClosedForm t s (r - 1) + 1 :=
  rfl

/-- Exact equality between `minOutputsFormula` and `minOutputsClosedForm` for all `1 ≤ r`. -/
theorem minOutputsFormula_eq_closedForm {r : ℕ} (hr : 1 ≤ r) (t s : ℕ) :
    (minOutputsFormula t s r : ℤ) = minOutputsClosedForm t s r := by
  rw [minOutputsFormula_int_eq_sub hr t s, minOutputsClosedForm,
    ballMaxRec_eq_closedForm t s r, ballMaxRec_eq_closedForm t s (r - 1)]

/-- Evaluation of `ballMaxRec t 0 r` as the binomial coefficient `Nat.choose (r + t) r`. -/
theorem ballMaxRec_zero_right (t r : ℕ) :
    ballMaxRec t 0 r = Nat.choose (r + t) r := by
  have h := ballMaxRec_eq_closedForm t 0 r
  have hmin : min (min t 0) r + 1 = 1 := by omega
  rw [ballMaxClosedForm_def, hmin, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.choose_self, Nat.cast_one, Nat.choose_zero_right,
    pow_zero, mul_one] at h
  exact Int.ofNat.inj h

/-- Specialization of `minOutputsFormula` to pure sticky-insertion channels (`s = 0`):
`N_{t,0}(r) = \binom{t + r - 1}{r} + 1` for all `1 ≤ r`. -/
theorem minOutputsFormula_zero_right {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    minOutputsFormula t 0 r = Nat.choose (t + r - 1) r + 1 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hrec := ballMaxRec_eq_sub_add_minOutputs hr t 0
  rw [ballMaxRec_zero_right t (r' + 1), ballMaxRec_zero_right t (r' + 1 - 1)] at hrec
  simp only [Nat.succ_eq_add_one] at hrec ⊢
  have hchoose : Nat.choose (r' + 1 + t) (r' + 1) =
      Nat.choose (r' + t) r' + Nat.choose (r' + t) (r' + 1) := by
    have hp : Nat.choose (r' + t + 1) (r' + 1) =
        Nat.choose (r' + t) r' + Nat.choose (r' + t) (r' + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ (r' + t) r'
    rwa [show r' + t + 1 = r' + 1 + t by omega] at hp
  have hpos := minOutputsFormula_pos t 0 (r' + 1)
  rw [show r' + 1 - 1 + t = r' + t by omega, show r' + 1 - 1 = r' by omega] at hrec
  rw [show t + (r' + 1) - 1 = r' + t by omega]
  omega

/-- Specialization of `minOutputsFormula` to pure sticky-deletion channels (`t = 0`):
`N_{0,s}(r) = \binom{s + r - 1}{r} + 1` for all `1 ≤ r`. -/
theorem minOutputsFormula_zero_left {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    minOutputsFormula 0 s r = Nat.choose (s + r - 1) r + 1 := by
  rw [minOutputsFormula_comm, minOutputsFormula_zero_right hr s]

end MinOutputsFormula

section LowerBound

/-- First witness positive run-length tuple `u` for the lower bound on maximum asymmetric ball
intersection: `(s + 1)` when `r = 1`, and `(s + 2, s + 1, s + k, s + 1, ..., s + 1)` when
`r ≥ 2` (with entry `s + k` at index `2` when `r ≥ 3`). -/
def lowerBoundTupleU (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    Combinatorics.PosRunTuple r :=
  ⟨fun j ↦
    if r = 1 then s + 1
    else if j = ⟨0, hr⟩ then s + 2
    else if j.1 = 2 then s + k
    else s + 1,
   fun j ↦ by
    dsimp only
    split_ifs
    · exact Nat.le_add_left 1 s
    · exact Nat.le_add_left 1 (s + 1)
    · exact (Nat.le_add_left 1 s).trans (Nat.add_le_add_left hk s)
    · exact Nat.le_add_left 1 s⟩

/-- Definitional unfolding of `lowerBoundTupleU`. -/
theorem lowerBoundTupleU_def (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    lowerBoundTupleU s hr k hk =
      ⟨fun j ↦
        if r = 1 then s + 1
        else if j = ⟨0, hr⟩ then s + 2
        else if j.1 = 2 then s + k
        else s + 1, (lowerBoundTupleU s hr k hk).2⟩ :=
  rfl

/-- Entrywise evaluation of `lowerBoundTupleU`. -/
@[simp, grind =]
theorem lowerBoundTupleU_apply (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) (j : Fin r) :
    (lowerBoundTupleU s hr k hk).1 j =
      if r = 1 then s + 1
      else if j = ⟨0, hr⟩ then s + 2
      else if j.1 = 2 then s + k
      else s + 1 :=
  rfl

/-- Second witness positive run-length tuple `v` for the lower bound on maximum asymmetric ball
intersection: `(s + 2)` when `r = 1`, and `(s + 1, s + 2, s + k, s + 1, ..., s + 1)` when
`r ≥ 2` (with entry `s + k` at index `2` when `r ≥ 3`). -/
def lowerBoundTupleV (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    Combinatorics.PosRunTuple r :=
  ⟨fun j ↦
    if hr1 : r = 1 then s + 2
    else if j = ⟨1, by omega⟩ then s + 2
    else if j.1 = 2 then s + k
    else s + 1,
   fun j ↦ by
    dsimp only
    split_ifs
    · exact Nat.le_add_left 1 (s + 1)
    · exact Nat.le_add_left 1 (s + 1)
    · exact (Nat.le_add_left 1 s).trans (Nat.add_le_add_left hk s)
    · exact Nat.le_add_left 1 s⟩

/-- Definitional unfolding of `lowerBoundTupleV`. -/
theorem lowerBoundTupleV_def (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    lowerBoundTupleV s hr k hk =
      ⟨fun j ↦
        if hr1 : r = 1 then s + 2
        else if j = ⟨1, by omega⟩ then s + 2
        else if j.1 = 2 then s + k
        else s + 1, (lowerBoundTupleV s hr k hk).2⟩ :=
  rfl

/-- Entrywise evaluation of `lowerBoundTupleV`. -/
@[simp, grind =]
theorem lowerBoundTupleV_apply (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) (j : Fin r) :
    (lowerBoundTupleV s hr k hk).1 j =
      if hr1 : r = 1 then s + 2
      else if j = ⟨1, by omega⟩ then s + 2
      else if j.1 = 2 then s + k
      else s + 1 :=
  rfl

/-- The two witness tuples `lowerBoundTupleU` and `lowerBoundTupleV` differ at coordinate `0`. -/
theorem lowerBoundTupleU_ne_lowerBoundTupleV (s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    lowerBoundTupleU s hr k hk ≠ lowerBoundTupleV s hr k hk := by
  intro h
  have h0 := congrArg (fun w : Combinatorics.PosRunTuple r ↦ w.1 ⟨0, hr⟩) h
  rw [lowerBoundTupleU_apply, lowerBoundTupleV_apply] at h0
  simp only [Fin.ext_iff] at h0
  split_ifs at h0 <;> omega

private theorem mem_asymBall_insertIdx_zero (t s : ℕ) {r : ℕ}
    (u : Combinatorics.PosRunTuple (r + 1)) (w : Combinatorics.PosRunTuple r) (a : ℕ)
    (ha : 1 ≤ a) :
    w.insertIdx 0 a ha ∈ Combinatorics.asymBall t s u ↔
      (u.1 0 - a) + (∑ j : Fin r, ((u.removeIdx 0).1 j - w.1 j)) ≤ s ∧
        (a - u.1 0) + (∑ j : Fin r, (w.1 j - (u.removeIdx 0).1 j)) ≤ t := by
  rw [Combinatorics.mem_asymBall_iff, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 :
      (∑ j : Fin r, (u.1 j.succ - (w.insertIdx 0 a ha).1 j.succ)) =
        ∑ j : Fin r, ((u.removeIdx 0).1 j - w.1 j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.succ = (0 : Fin (r + 1)).succAbove j := (congrFun Fin.succAbove_zero j).symm
    rw [Combinatorics.PosRunTuple.removeIdx_apply, ← hsucc, hsucc,
      Combinatorics.PosRunTuple.insertIdx_apply_succAbove]
  have h2 :
      (∑ j : Fin r, ((w.insertIdx 0 a ha).1 j.succ - u.1 j.succ)) =
        ∑ j : Fin r, (w.1 j - (u.removeIdx 0).1 j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.succ = (0 : Fin (r + 1)).succAbove j := (congrFun Fin.succAbove_zero j).symm
    rw [Combinatorics.PosRunTuple.removeIdx_apply, ← hsucc, hsucc,
      Combinatorics.PosRunTuple.insertIdx_apply_succAbove]
  rw [Combinatorics.PosRunTuple.insertIdx_apply_same, h1, h2]

private theorem insertIdx_zero_val_eq {r : ℕ} {w₁ w₂ : Combinatorics.PosRunTuple r}
    {a₁ a₂ : ℕ} {ha₁ : 1 ≤ a₁} {ha₂ : 1 ≤ a₂}
    (heq : w₁.insertIdx 0 a₁ ha₁ = w₂.insertIdx 0 a₂ ha₂) : a₁ = a₂ := by
  simpa using congrArg (fun z : Combinatorics.PosRunTuple (r + 1) ↦ z.1 0) heq

private theorem disjoint_image_insertIdx_zero {r a₁ a₂ : ℕ} {ha₁ : 1 ≤ a₁} {ha₂ : 1 ≤ a₂}
    (hne : a₁ ≠ a₂) (S₁ S₂ : Finset (Combinatorics.PosRunTuple r)) :
    Disjoint (S₁.image fun w ↦ w.insertIdx 0 a₁ ha₁)
      (S₂.image fun w ↦ w.insertIdx 0 a₂ ha₂) := by
  rw [Finset.disjoint_left]
  intro _ h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩
  exact hne (insertIdx_zero_val_eq heq).symm

private theorem lowerBoundTupleU_zero_of_two_le (s : ℕ) {r' : ℕ} (hr' : 1 ≤ r') (k : ℕ)
    (hk : 1 ≤ k) :
    (lowerBoundTupleU s (by omega : 1 ≤ r' + 1) k hk).1 0 = s + 2 := by
  rw [lowerBoundTupleU_apply]
  simp only [Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

private theorem lowerBoundTupleV_zero_of_two_le (s : ℕ) {r' : ℕ} (hr' : 1 ≤ r') (k : ℕ)
    (hk : 1 ≤ k) :
    (lowerBoundTupleV s (by omega : 1 ≤ r' + 1) k hk).1 0 = s + 1 := by
  rw [lowerBoundTupleV_apply, dite_eq_right (by omega)]
  have h1 : (0 : Fin (r' + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
  have h2 : ¬ ((0 : Fin (r' + 1)).1 = 2) := by simp
  rw [ite_eq_right h1, ite_eq_right h2]

private theorem lowerBoundTupleU_removeIdx_ge (s : ℕ) {r' : ℕ} (hr' : 1 ≤ r') (k : ℕ)
    (hk : 1 ≤ k) (j : Fin r') :
    s + 1 ≤ ((lowerBoundTupleU s (by omega : 1 ≤ r' + 1) k hk).removeIdx 0).1 j := by
  rw [Combinatorics.PosRunTuple.removeIdx_apply, lowerBoundTupleU_apply]
  split_ifs <;> omega

private theorem lowerBoundTupleV_removeIdx_ge (s : ℕ) {r' : ℕ} (hr' : 1 ≤ r') (k : ℕ)
    (hk : 1 ≤ k) (j : Fin r') :
    s + 1 ≤ ((lowerBoundTupleV s (by omega : 1 ≤ r' + 1) k hk).removeIdx 0).1 j := by
  rw [Combinatorics.PosRunTuple.removeIdx_apply, lowerBoundTupleV_apply]
  split_ifs <;> omega

private theorem lowerBoundTuple_removeIdx_rel (s : ℕ) {r' : ℕ} (hr' : 1 ≤ r') (k : ℕ)
    (hk : 1 ≤ k) (j : Fin r') :
    ((lowerBoundTupleV s (by omega : 1 ≤ r' + 1) k hk).removeIdx 0).1 j =
      ((lowerBoundTupleU s (by omega : 1 ≤ r' + 1) k hk).removeIdx 0).1 j +
        if j.1 = 0 then 1 else 0 := by
  rw [Combinatorics.PosRunTuple.removeIdx_apply, Combinatorics.PosRunTuple.removeIdx_apply,
    lowerBoundTupleU_apply, lowerBoundTupleV_apply]
  have hsucc : (0 : Fin (r' + 1)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
  rw [hsucc, dite_eq_right (by omega)]
  have hne0 : j.succ ≠ ⟨0, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
  have hval : j.succ.1 = j.1 + 1 := Fin.val_succ j
  by_cases hj0 : j.1 = 0
  · have h1 : j.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
    rw [ite_eq_left h1, ite_eq_left hj0]
    split_ifs <;> omega
  · have h1 : j.succ ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [hj0] at hv
    rw [ite_eq_right h1, ite_eq_right hj0]
    split_ifs <;> omega

private theorem sum_ite_val_zero_eq_one {r' : ℕ} (hr' : 1 ≤ r') :
    (∑ j : Fin r', if j.1 = 0 then 1 else 0) = 1 := by
  let j₀ : Fin r' := ⟨0, hr'⟩
  have hcongr : (∑ j : Fin r', if j.1 = 0 then 1 else 0) =
      ∑ j : Fin r', if j = j₀ then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : j.1 = 0 ↔ j = j₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    by_cases h : j.1 = 0
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h (hiff.mpr heq))]
  rw [hcongr, Finset.sum_ite_eq']
  simp

private theorem lower_bound_card_asymBallInter_one (t s k : ℕ) (hk : 1 ≤ k) :
    minOutputsFormula t s 1 - 1 ≤
      #(asymBallInter t s (lowerBoundTupleU s le_rfl k hk) (lowerBoundTupleV s le_rfl k hk)) := by
  let u := lowerBoundTupleU s le_rfl k hk
  let v := lowerBoundTupleV s le_rfl k hk
  let f : ℕ → Combinatorics.PosRunTuple 1 :=
    fun m ↦ ⟨fun _ ↦ max m 1, fun _ ↦ Nat.le_max_right m 1⟩
  have hinj : Set.InjOn f ↑(Finset.Icc 2 (s + 1 + t)) := by
    intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    have h0 := congrArg (fun w : Combinatorics.PosRunTuple 1 ↦ w.1 0) h
    dsimp only [f] at h0
    omega
  have hsub : (Finset.Icc 2 (s + 1 + t)).image f ⊆ asymBallInter t s u v := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    have hu0 : u.1 0 = s + 1 := by simp [u]
    have hv0 : v.1 0 = s + 2 := by simp [v]
    rw [mem_asymBallInter_iff, Combinatorics.mem_asymBall_iff, Combinatorics.mem_asymBall_iff,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hu0, hv0]
    dsimp only [f]
    omega
  calc
    minOutputsFormula t s 1 - 1 = t + s := by rw [minOutputsFormula_one]; omega
    _ = #(Finset.Icc 2 (s + 1 + t)) := by rw [Nat.card_Icc]; omega
    _ = #((Finset.Icc 2 (s + 1 + t)).image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(asymBallInter t s u v) := Finset.card_le_card hsub

/-- Lower bound on the intersection cardinality of the `(t, s)` asymmetric error balls centered
at `lowerBoundTupleU` and `lowerBoundTupleV`:
`minOutputsFormula t s r - 1 ≤ #(asymBallInter t s u v)` for every `1 ≤ r`. -/
theorem lower_bound_card_asymBallInter (t s : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    minOutputsFormula t s r - 1 ≤
      #(asymBallInter t s (lowerBoundTupleU s hr k hk) (lowerBoundTupleV s hr k hk)) := by
  by_cases hr1 : r = 1
  · subst hr1
    exact lower_bound_card_asymBallInter_one t s k hk
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hr' : 1 ≤ r' := by omega
    let u := lowerBoundTupleU s hr k hk
    let v := lowerBoundTupleV s hr k hk
    let u' := u.removeIdx 0
    let v' := v.removeIdx 0
    have hu0 : u.1 0 = s + 2 := lowerBoundTupleU_zero_of_two_le s hr' k hk
    have hv0 : v.1 0 = s + 1 := lowerBoundTupleV_zero_of_two_le s hr' k hk
    have hu'_ge : ∀ j : Fin r', s + 1 ≤ u'.1 j := lowerBoundTupleU_removeIdx_ge s hr' k hk
    have hv'_ge : ∀ j : Fin r', s + 1 ≤ v'.1 j := lowerBoundTupleV_removeIdx_ge s hr' k hk
    have hrel : ∀ j : Fin r', v'.1 j = u'.1 j + if j.1 = 0 then 1 else 0 :=
      lowerBoundTuple_removeIdx_rel s hr' k hk
    have hsum_ite : (∑ j : Fin r', if j.1 = 0 then 1 else 0) = 1 := sum_ite_val_zero_eq_one hr'
    let S_ins : Finset (Combinatorics.PosRunTuple (r' + 1)) :=
      (Finset.Icc 1 t).attach.biUnion fun i ↦
        (Combinatorics.asymBall (t - i.1) s v').image fun w ↦
          w.insertIdx 0 (s + 1 + i.1) (by omega)
    let S_del : Finset (Combinatorics.PosRunTuple (r' + 1)) :=
      (Finset.Icc 1 s).attach.biUnion fun i ↦
        (Combinatorics.asymBall t (s - i.1) u').image fun w ↦
          w.insertIdx 0 (s + 2 - i.1) (by have hi := Finset.mem_Icc.mp i.2; omega)
    have hsub : S_ins ∪ S_del ⊆ asymBallInter t s u v := by
      intro z hz
      rw [Finset.mem_union] at hz
      rw [mem_asymBallInter_iff]
      rcases hz with hz_ins | hz_del
      · rcases Finset.mem_biUnion.mp hz_ins with ⟨i, _, hw_img⟩
        rcases Finset.mem_image.mp hw_img with ⟨w, hw, rfl⟩
        have hi := Finset.mem_Icc.mp i.2
        rcases (Combinatorics.mem_asymBall_iff (t - i.1) s v' w).mp hw with ⟨hs_w, ht_w⟩
        refine ⟨?_, ?_⟩
        · rw [mem_asymBall_insertIdx_zero]
          refine ⟨?_, ?_⟩
          · have hle : ∑ j : Fin r', (u'.1 j - w.1 j) ≤ ∑ j : Fin r', (v'.1 j - w.1 j) :=
              Finset.sum_le_sum fun j _ ↦ by have := hrel j; omega
            dsimp only [u'] at hle ⊢
            omega
          · have hle : ∑ j : Fin r', (w.1 j - u'.1 j) ≤
                ∑ j : Fin r', ((w.1 j - v'.1 j) + if j.1 = 0 then 1 else 0) :=
              Finset.sum_le_sum fun j _ ↦ by have := hrel j; omega
            rw [Finset.sum_add_distrib, hsum_ite] at hle
            dsimp only [u'] at hle ⊢
            omega
        · rw [mem_asymBall_insertIdx_zero]
          dsimp only [v'] at hs_w ht_w
          omega
      · rcases Finset.mem_biUnion.mp hz_del with ⟨i, _, hw_img⟩
        rcases Finset.mem_image.mp hw_img with ⟨w, hw, rfl⟩
        have hi := Finset.mem_Icc.mp i.2
        rcases (Combinatorics.mem_asymBall_iff t (s - i.1) u' w).mp hw with ⟨hs_w, ht_w⟩
        refine ⟨?_, ?_⟩
        · rw [mem_asymBall_insertIdx_zero]
          dsimp only [u'] at hs_w ht_w
          omega
        · rw [mem_asymBall_insertIdx_zero]
          refine ⟨?_, ?_⟩
          · have hle : ∑ j : Fin r', (v'.1 j - w.1 j) ≤
                ∑ j : Fin r', ((u'.1 j - w.1 j) + if j.1 = 0 then 1 else 0) :=
              Finset.sum_le_sum fun j _ ↦ by have := hrel j; omega
            rw [Finset.sum_add_distrib, hsum_ite] at hle
            dsimp only [v'] at hle ⊢
            omega
          · have hle : ∑ j : Fin r', (w.1 j - v'.1 j) ≤ ∑ j : Fin r', (w.1 j - u'.1 j) :=
              Finset.sum_le_sum fun j _ ↦ by have := hrel j; omega
            dsimp only [v'] at hle ⊢
            omega
    have hdisj : Disjoint S_ins S_del := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact disjoint_image_insertIdx_zero
        (by have hi := Finset.mem_Icc.mp i.2; have hj := Finset.mem_Icc.mp j.2; omega)
        _ _
    have hcard_ins : #S_ins = ∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s r' := by
      rw [Finset.card_biUnion]
      · have hterm :
            ∀ i ∈ (Finset.Icc 1 t).attach,
              #((Combinatorics.asymBall (t - i.1) s v').image
                fun w ↦ w.insertIdx 0 (s + 1 + i.1) (by omega)) =
                ballMaxRec (t - i.1) s r' := by
          intro i _
          rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦
            (Combinatorics.PosRunTuple.insertIdx_inj.mp h).1)]
          exact lemma2_card_asymBall_eq_of_ge (t - i.1) s v' hv'_ge
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_attach (Finset.Icc 1 t) fun i ↦ ballMaxRec (t - i) s r'
      · exact fun i₁ _ i₂ _ hne ↦
          disjoint_image_insertIdx_zero (fun h0 ↦ hne (Subtype.ext (by omega))) _ _
    have hcard_del : #S_del = ∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) r' := by
      rw [Finset.card_biUnion]
      · have hterm :
            ∀ i ∈ (Finset.Icc 1 s).attach,
              #((Combinatorics.asymBall t (s - i.1) u').image
                fun w ↦ w.insertIdx 0 (s + 2 - i.1)
                  (by have hi := Finset.mem_Icc.mp i.2; omega)) =
                ballMaxRec t (s - i.1) r' := by
          intro i _
          rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦
            (Combinatorics.PosRunTuple.insertIdx_inj.mp h).1)]
          exact lemma2_card_asymBall_eq_of_ge t (s - i.1) u' fun j ↦ by
            have hj := hu'_ge j; omega
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_attach (Finset.Icc 1 s) fun i ↦ ballMaxRec t (s - i) r'
      · exact fun i₁ _ i₂ _ hne ↦
          disjoint_image_insertIdx_zero (fun h0 ↦ hne (Subtype.ext (by
            have hi₁ := (Finset.mem_Icc.mp i₁.2).2
            have hi₂ := (Finset.mem_Icc.mp i₂.2).2
            omega))) _ _
    calc
      minOutputsFormula t s (r' + 1) - 1
          = (∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s r') +
              (∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) r') := by
            rw [minOutputsFormula_sub_one, Nat.add_sub_cancel]
      _ = #S_ins + #S_del := by rw [hcard_ins, hcard_del]
      _ = #(S_ins ∪ S_del) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #(asymBallInter t s u v) := Finset.card_le_card hsub

private theorem exists_smirnovWord_of_cases {α : Type*} {r : ℕ}
    (hα : (r = 1 ∧ Nonempty α) ∨ (2 ≤ r ∧ Nontrivial α)) :
    Nonempty (List.SmirnovWordsOfLength α r) := by
  rcases hα with ⟨rfl, ⟨a⟩⟩ | ⟨hr, _⟩
  · exact ⟨⟨[a], rfl, List.isChain_singleton a⟩⟩
  · rcases exists_pair_ne α with ⟨a, b, hab⟩
    let c : List α := List.ofFn fun i : Fin r ↦ if i.1 % 2 = 0 then a else b
    refine ⟨⟨c, List.length_ofFn, ?_⟩⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [c, List.getElem_ofFn]
    have hmod : i % 2 ≠ (i + 1) % 2 := by omega
    by_cases h0 : i % 2 = 0
    · have h1 : (i + 1) % 2 ≠ 0 := by omega
      simp [h0, h1, hab]
    · have h1 : (i + 1) % 2 = 0 := by omega
      simp [h0, h1, hab.symm]

private theorem card_asymBallInter_cast (t s : ℕ) {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (u₁ u₂ : Combinatorics.PosRunTuple r₁) :
    #(asymBallInter t s (u₁.cast h) (u₂.cast h)) = #(asymBallInter t s u₁ u₂) := by
  subst h
  simp

/-- Lower bound on the intersection cardinality of two `(t, s)` sticky insertion-deletion error
balls centered at distinct `r`-run words: whenever `r = 1` with `Nonempty α` or `2 ≤ r` with
`Nontrivial α`, there exist `x₁ ≠ x₂` in `List.WordsWithRuns α r` with
`minOutputsFormula t s r - 1 ≤ #(stickyBallInter t s x₁.1 x₂.1)`. -/
theorem lower_bound_card_stickyBallInter {α : Type*} [DecidableEq α] (t s : ℕ) {r : ℕ}
    (hα : (r = 1 ∧ Nonempty α) ∨ (2 ≤ r ∧ Nontrivial α)) :
    ∃ x₁ x₂ : List.WordsWithRuns α r,
      x₁ ≠ x₂ ∧ minOutputsFormula t s r - 1 ≤ #(stickyBallInter t s x₁.1 x₂.1) := by
  have hr : 1 ≤ r := by rcases hα with ⟨rfl, _⟩ | ⟨hr, _⟩ <;> omega
  rcases exists_smirnovWord_of_cases hα with ⟨c⟩
  let u := lowerBoundTupleU s hr 1 le_rfl
  let v := lowerBoundTupleV s hr 1 le_rfl
  let x₁ : List.WordsWithRuns α r := (List.runSkeletonEquiv α r).symm (c, u)
  let x₂ : List.WordsWithRuns α r := (List.runSkeletonEquiv α r).symm (c, v)
  have hx_ne : x₁ ≠ x₂ := by
    intro h
    have heq := congrArg (List.runSkeletonEquiv α r) h
    simp only [x₁, x₂, Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at heq
    exact lowerBoundTupleU_ne_lowerBoundTupleV s hr 1 le_rfl heq
  have hcol₁ : x₁.1.collapse = c.1 := by
    change ((List.runSkeletonEquiv α r x₁).1).1 = c.1
    simp [x₁]
  have hcol₂ : x₂.1.collapse = c.1 := by
    change ((List.runSkeletonEquiv α r x₂).1).1 = c.1
    simp [x₂]
  have hcol : x₁.1.collapse = x₂.1.collapse := hcol₁.trans hcol₂.symm
  have hrt₁ : (List.runTupleOfWord x₁.1).cast x₁.2 = u := by
    ext i
    have hsnd : ((List.runSkeletonEquiv α r x₁).2).1 i = u.1 i := by
      simp [x₁]
    rw [List.runSkeletonEquiv_apply_snd_apply] at hsnd
    simpa [Combinatorics.PosRunTuple.cast_apply, List.runTupleOfWord_apply] using hsnd
  have hrt₂ : (List.runTupleOfWord x₂.1).cast x₂.2 = v := by
    ext i
    have hsnd : ((List.runSkeletonEquiv α r x₂).2).1 i = v.1 i := by
      simp [x₂]
    rw [List.runSkeletonEquiv_apply_snd_apply] at hsnd
    simpa [Combinatorics.PosRunTuple.cast_apply, List.runTupleOfWord_apply] using hsnd
  have hcard_eq : #(stickyBallInter t s x₁.1 x₂.1) = #(asymBallInter t s u v) := by
    rw [card_stickyBallInter_eq, dite_eq_left hcol,
      ← card_asymBallInter_cast t s x₁.2]
    have hcast₂ :
        ((List.runTupleOfWord x₂.1).cast (congrArg List.length hcol.symm)).cast x₁.2 =
          (List.runTupleOfWord x₂.1).cast x₂.2 := by
      ext i
      rfl
    rw [hcast₂, hrt₁, hrt₂]
  refine ⟨x₁, x₂, hx_ne, ?_⟩
  rw [hcard_eq]
  exact lower_bound_card_asymBallInter t s hr 1 le_rfl

end LowerBound

section UpperBoundAndUniqueness

/-- Minimum `j`-th coordinate among a nonempty finite set `V` of positive `r`-run tuples. -/
def coordMin {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) : ℕ :=
  (V.image fun v ↦ v.1 j).min' (hV.image _)

/-- Definitional unfolding of `coordMin`. -/
theorem coordMin_def {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    coordMin V hV j = (V.image fun v ↦ v.1 j).min' (hV.image _) :=
  rfl

/-- Maximum `j`-th coordinate among a nonempty finite set `V` of positive `r`-run tuples. -/
def coordMax {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) : ℕ :=
  (V.image fun v ↦ v.1 j).max' (hV.image _)

/-- Definitional unfolding of `coordMax`. -/
theorem coordMax_def {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    coordMax V hV j = (V.image fun v ↦ v.1 j).max' (hV.image _) :=
  rfl

/-- Number of tuples `v ∈ V` whose `j`-th coordinate equals `k`. -/
def coordFreq {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (j : Fin r) (k : ℕ) : ℕ :=
  #(V.filter fun v ↦ v.1 j = k)

/-- Definitional unfolding of `coordFreq`. -/
theorem coordFreq_def {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (j : Fin r) (k : ℕ) :
    coordFreq V j k = #(V.filter fun v ↦ v.1 j = k) :=
  rfl

/-- For every `v ∈ V`, `coordMin V hV j ≤ v.1 j`. -/
theorem coordMin_le_of_mem {r : ℕ} {V : Finset (Combinatorics.PosRunTuple r)} (hV : V.Nonempty)
    (j : Fin r) {v : Combinatorics.PosRunTuple r} (hv : v ∈ V) :
    coordMin V hV j ≤ v.1 j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

/-- For every `v ∈ V`, `v.1 j ≤ coordMax V hV j`. -/
theorem le_coordMax_of_mem {r : ℕ} {V : Finset (Combinatorics.PosRunTuple r)} (hV : V.Nonempty)
    (j : Fin r) {v : Combinatorics.PosRunTuple r} (hv : v ∈ V) :
    v.1 j ≤ coordMax V hV j := by
  unfold coordMax
  exact Finset.le_max' (V.image fun v ↦ v.1 j) (v.1 j)
    (Finset.mem_image_of_mem (fun v : Combinatorics.PosRunTuple r ↦ v.1 j) hv)

/-- Some tuple `v ∈ V` attains `coordMin V hV j`. -/
theorem coordMin_mem {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    ∃ v ∈ V, v.1 j = coordMin V hV j := by
  have hm := Finset.min'_mem (V.image fun v ↦ v.1 j) (hV.image _)
  rcases Finset.mem_image.mp hm with ⟨v, hv, heq⟩
  exact ⟨v, hv, heq⟩

/-- Some tuple `v ∈ V` attains `coordMax V hV j`. -/
theorem coordMax_mem {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    ∃ v ∈ V, v.1 j = coordMax V hV j := by
  have hm := Finset.max'_mem (V.image fun v ↦ v.1 j) (hV.image _)
  rcases Finset.mem_image.mp hm with ⟨v, hv, heq⟩
  exact ⟨v, hv, heq⟩

/-- For any nonempty `V`, `coordMin V hV j ≤ coordMax V hV j`. -/
theorem coordMin_le_coordMax {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    coordMin V hV j ≤ coordMax V hV j := by
  rcases hV with ⟨v, hv⟩
  exact (coordMin_le_of_mem ⟨v, hv⟩ j hv).trans (le_coordMax_of_mem ⟨v, hv⟩ j hv)

/-- Summing `coordFreq V j k` across `k ∈ [coordMin V hV j, coordMax V hV j]` recovers `#V`. -/
theorem sum_coordFreq_Icc {r : ℕ} (V : Finset (Combinatorics.PosRunTuple r)) (hV : V.Nonempty)
    (j : Fin r) :
    ∑ k ∈ Finset.Icc (coordMin V hV j) (coordMax V hV j), coordFreq V j k = #V := by
  unfold coordFreq
  refine (Finset.card_eq_sum_card_fiberwise
    (s := V) (t := Finset.Icc (coordMin V hV j) (coordMax V hV j))
    (f := fun v : Combinatorics.PosRunTuple r ↦ v.1 j) fun v hv ↦ ?_).symm
  exact Finset.mem_Icc.mpr ⟨coordMin_le_of_mem hV j hv, le_coordMax_of_mem hV j hv⟩

/-- Definitional agreement between `ballMaxInt` and `ballMaxRecInt`. -/
theorem ballMaxInt_eq_ballMaxRecInt : ballMaxInt = ballMaxRecInt :=
  rfl

private theorem insertIdx_removeIdx_of_eq {r : ℕ} (v : Combinatorics.PosRunTuple (r + 1))
    (i : Fin (r + 1)) (a : ℕ) (ha : 1 ≤ a) (heq : v.1 i = a) :
    (v.removeIdx i).insertIdx i a ha = v := by
  subst a
  exact Combinatorics.PosRunTuple.insertIdx_removeIdx v i

/-- Necessary coordinatewise reconstruction conditions: for any nonempty subset
`V ⊆ Combinatorics.asymBall t s u` and any coordinate `j : Fin r`, the true run length `u.1 j`
satisfies `SatisfiesReconConditions t s r (coordMin V hV j) (coordMax V hV j) (coordFreq V j)`. -/
theorem lemma3_reconstruction_conditions {t s r : ℕ} (hr : 1 ≤ r)
    (u : Combinatorics.PosRunTuple r) {V : Finset (Combinatorics.PosRunTuple r)}
    (hV : V.Nonempty) (hsub : V ⊆ Combinatorics.asymBall t s u) (j : Fin r) :
    SatisfiesReconConditions t s r (coordMin V hV j) (coordMax V hV j)
      (coordFreq V j) (u.1 j : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hcoord_le : ∀ v ∈ V, u.1 j - v.1 j ≤ s ∧ v.1 j - u.1 j ≤ t := by
    intro v hv
    rcases (Combinatorics.mem_asymBall_iff t s u v).mp (hsub hv) with ⟨hs_le, ht_le⟩
    have hle₁ : u.1 j - v.1 j ≤ ∑ i : Fin (r' + 1), (u.1 i - v.1 i) :=
      Finset.single_le_sum (f := fun i ↦ u.1 i - v.1 i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have hle₂ : v.1 j - u.1 j ≤ ∑ i : Fin (r' + 1), (v.1 i - u.1 i) :=
      Finset.single_le_sum (f := fun i ↦ v.1 i - u.1 i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    exact ⟨hle₁.trans hs_le, hle₂.trans ht_le⟩
  have hlo : (coordMax V hV j : ℤ) - (t : ℤ) ≤ (u.1 j : ℤ) := by
    rcases coordMax_mem V hV j with ⟨v, hv, hvj⟩
    have hvt := (hcoord_le v hv).2
    omega
  have hhi : (u.1 j : ℤ) ≤ (coordMin V hV j : ℤ) + (s : ℤ) := by
    rcases coordMin_mem V hV j with ⟨v, hv, hvj⟩
    have hvs := (hcoord_le v hv).1
    omega
  have hinj : ∀ k : ℕ, Set.InjOn (fun v : Combinatorics.PosRunTuple (r' + 1) ↦ v.removeIdx j)
      ↑(V.filter fun v ↦ v.1 j = k) := by
    intro k v₁ hv₁ v₂ hv₂ hrem
    rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
    have h1 := insertIdx_removeIdx_of_eq v₁ j k (hv₁.2 ▸ v₁.2 j) hv₁.2
    have h2 := insertIdx_removeIdx_of_eq v₂ j k (hv₂.2 ▸ v₂.2 j) hv₂.2
    rw [← h1, ← h2]
    congr 1
  have hcond1 : SatisfiesCond1 t s (r' + 1) (coordMin V hV j) (coordFreq V j) (u.1 j : ℤ) := by
    intro k _ hku
    by_cases hneg : (s : ℤ) - (u.1 j : ℤ) + (k : ℤ) < 0
    · have hemp : (V.filter fun v ↦ v.1 j = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        have hvs := (hcoord_le v hv.1).1
        omega
      rw [coordFreq, hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hnonneg : 0 ≤ (s : ℤ) - (u.1 j : ℤ) + (k : ℤ) := not_lt.mp hneg
      have htoNat : ((s : ℤ) - (u.1 j : ℤ) + (k : ℤ)).toNat = s + k - u.1 j := by omega
      have hsub_ball :
          (V.filter fun v ↦ v.1 j = k).image (fun v ↦ v.removeIdx j) ⊆
            Combinatorics.asymBall t (s + k - u.1 j) (u.removeIdx j) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        rcases (Combinatorics.mem_asymBall_iff t s u v).mp (hsub hv.1) with ⟨hs_le, ht_le⟩
        rw [Combinatorics.mem_asymBall_iff]
        rw [Fin.sum_univ_succAbove (fun i : Fin (r' + 1) ↦ u.1 i - v.1 i) j] at hs_le
        rw [Fin.sum_univ_succAbove (fun i : Fin (r' + 1) ↦ v.1 i - u.1 i) j] at ht_le
        simp only [Combinatorics.PosRunTuple.removeIdx_apply]
        omega
      rw [Nat.add_sub_cancel, ballMaxInt_of_nonneg (Nat.cast_nonneg t) hnonneg, htoNat, coordFreq,
        ← Finset.card_image_of_injOn (hinj k)]
      exact (Finset.card_le_card hsub_ball).trans
        (Combinatorics.card_asymBall_le t (s + k - u.1 j) (u.removeIdx j))
  have hcond2 : SatisfiesCond2 t s (r' + 1) (coordMax V hV j) (coordFreq V j) (u.1 j : ℤ) := by
    intro k huk _
    by_cases hneg : (t : ℤ) - (k : ℤ) + (u.1 j : ℤ) < 0
    · have hemp : (V.filter fun v ↦ v.1 j = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        have hvt := (hcoord_le v hv.1).2
        omega
      rw [coordFreq, hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hnonneg : 0 ≤ (t : ℤ) - (k : ℤ) + (u.1 j : ℤ) := not_lt.mp hneg
      have htoNat : ((t : ℤ) - (k : ℤ) + (u.1 j : ℤ)).toNat = t + u.1 j - k := by omega
      have hsub_ball :
          (V.filter fun v ↦ v.1 j = k).image (fun v ↦ v.removeIdx j) ⊆
            Combinatorics.asymBall (t + u.1 j - k) s (u.removeIdx j) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        rcases (Combinatorics.mem_asymBall_iff t s u v).mp (hsub hv.1) with ⟨hs_le, ht_le⟩
        rw [Combinatorics.mem_asymBall_iff]
        rw [Fin.sum_univ_succAbove (fun i : Fin (r' + 1) ↦ u.1 i - v.1 i) j] at hs_le
        rw [Fin.sum_univ_succAbove (fun i : Fin (r' + 1) ↦ v.1 i - u.1 i) j] at ht_le
        simp only [Combinatorics.PosRunTuple.removeIdx_apply]
        omega
      rw [Nat.add_sub_cancel, ballMaxInt_of_nonneg hnonneg (Nat.cast_nonneg s), htoNat, coordFreq,
        ← Finset.card_image_of_injOn (hinj k)]
      exact (Finset.card_le_card hsub_ball).trans
        (Combinatorics.card_asymBall_le (t + u.1 j - k) s (u.removeIdx j))
  exact ⟨hlo, hhi, hcond1, hcond2⟩

private theorem not_satisfiesReconConditions_of_lt {t s r a b : ℕ} (hr : 1 ≤ r)
    {freq : ℕ → ℕ} (hsum : minOutputsFormula t s r ≤ ∑ k ∈ Finset.Icc a b, freq k)
    {u₁ u₂ : ℤ} (h₁ : SatisfiesReconConditions t s r a b freq u₁)
    (h₂ : SatisfiesReconConditions t s r a b freq u₂) (hlt : u₁ < u₂) : False := by
  let S₁ : Finset ℕ := (Finset.Icc a b).filter fun k ↦ (k : ℤ) ≤ u₁
  let S₂ : Finset ℕ := (Finset.Icc a b).filter fun k ↦ ¬ (k : ℤ) ≤ u₁
  have hpart : ∑ k ∈ Finset.Icc a b, freq k = (∑ k ∈ S₁, freq k) + (∑ k ∈ S₂, freq k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (fun k ↦ (k : ℤ) ≤ u₁) freq).symm
  let φ₁ : ℕ → ℕ := fun k ↦ (u₂ - (k : ℤ)).toNat
  have hinj₁ : Set.InjOn φ₁ ↑S₁ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    dsimp only [φ₁] at heq; omega
  have hmap₁ : S₁.image φ₁ ⊆ Finset.Icc 1 s := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hu₂_hi := h₂.2.1
    rw [Finset.mem_Icc]; dsimp only [φ₁]; omega
  have hbound₁ : ∑ k ∈ S₁, freq k ≤ ∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1) := by
    have hle : ∑ k ∈ S₁, freq k ≤ ∑ k ∈ S₁, ballMaxRec t (s - φ₁ k) (r - 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hc := h₂.2.2.1 k hk.1.1 (lt_of_le_of_lt hk.2 hlt)
      have hu₂_hi := h₂.2.1
      have hnonneg : 0 ≤ (s : ℤ) - u₂ + (k : ℤ) := by omega
      have htoNat : ((s : ℤ) - u₂ + (k : ℤ)).toNat = s - φ₁ k := by dsimp only [φ₁]; omega
      rwa [ballMaxInt_of_nonneg (Nat.cast_nonneg t) hnonneg, htoNat] at hc
    calc
      ∑ k ∈ S₁, freq k ≤ ∑ k ∈ S₁, ballMaxRec t (s - φ₁ k) (r - 1) := hle
      _ = ∑ i ∈ S₁.image φ₁, ballMaxRec t (s - i) (r - 1) :=
        (Finset.sum_image (f := fun i ↦ ballMaxRec t (s - i) (r - 1)) hinj₁).symm
      _ ≤ ∑ i ∈ Finset.Icc 1 s, ballMaxRec t (s - i) (r - 1) := Finset.sum_le_sum_of_subset hmap₁
  let φ₂ : ℕ → ℕ := fun k ↦ ((k : ℤ) - u₁).toNat
  have hinj₂ : Set.InjOn φ₂ ↑S₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    dsimp only [φ₂] at heq; omega
  have hmap₂ : S₂.image φ₂ ⊆ Finset.Icc 1 t := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hu₁_lo := h₁.1
    rw [Finset.mem_Icc]; dsimp only [φ₂]; omega
  have hbound₂ : ∑ k ∈ S₂, freq k ≤ ∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1) := by
    have hle : ∑ k ∈ S₂, freq k ≤ ∑ k ∈ S₂, ballMaxRec (t - φ₂ k) s (r - 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hc := h₁.2.2.2 k (not_le.mp hk.2) hk.1.2
      have hu₁_lo := h₁.1
      have hnonneg : 0 ≤ (t : ℤ) - (k : ℤ) + u₁ := by omega
      have htoNat : ((t : ℤ) - (k : ℤ) + u₁).toNat = t - φ₂ k := by dsimp only [φ₂]; omega
      rwa [ballMaxInt_of_nonneg hnonneg (Nat.cast_nonneg s), htoNat] at hc
    calc
      ∑ k ∈ S₂, freq k ≤ ∑ k ∈ S₂, ballMaxRec (t - φ₂ k) s (r - 1) := hle
      _ = ∑ i ∈ S₂.image φ₂, ballMaxRec (t - i) s (r - 1) :=
        (Finset.sum_image (f := fun i ↦ ballMaxRec (t - i) s (r - 1)) hinj₂).symm
      _ ≤ ∑ i ∈ Finset.Icc 1 t, ballMaxRec (t - i) s (r - 1) := Finset.sum_le_sum_of_subset hmap₂
  have hrec := ballMaxRec_eq_sub_add_minOutputs hr t s
  have hball_pos := ballMaxRec_pos t s (r - 1)
  have hsub1 := minOutputsFormula_sub_one t s r
  have hpos := minOutputsFormula_pos t s r
  rw [hpart] at hsum
  omega

/-- Coordinatewise uniqueness when the frequency total is at least `minOutputsFormula t s r`. -/
theorem lemma4_reconstruction_uniqueness_of_le {t s r a b : ℕ} (hr : 1 ≤ r)
    {freq : ℕ → ℕ} (hsum : minOutputsFormula t s r ≤ ∑ k ∈ Finset.Icc a b, freq k)
    {u₁ u₂ : ℤ} (h₁ : SatisfiesReconConditions t s r a b freq u₁)
    (h₂ : SatisfiesReconConditions t s r a b freq u₂) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact absurd hlt (not_satisfiesReconConditions_of_lt hr hsum h₁ h₂)
  · rfl
  · exact absurd hgt (not_satisfiesReconConditions_of_lt hr hsum h₂ h₁)

/-- Coordinatewise uniqueness: when `∑ k ∈ Finset.Icc a b, freq k = minOutputsFormula t s r`, at
most one integer `u : ℤ` satisfies `SatisfiesReconConditions t s r a b freq u`. -/
theorem lemma4_reconstruction_uniqueness {t s r a b : ℕ} (hr : 1 ≤ r)
    {freq : ℕ → ℕ} (hsum : ∑ k ∈ Finset.Icc a b, freq k = minOutputsFormula t s r)
    {u₁ u₂ : ℤ} (h₁ : SatisfiesReconConditions t s r a b freq u₁)
    (h₂ : SatisfiesReconConditions t s r a b freq u₂) : u₁ = u₂ :=
  lemma4_reconstruction_uniqueness_of_le hr (le_of_eq hsum.symm) h₁ h₂

end UpperBoundAndUniqueness

section ExactMinOutputsAndReconstruction

/-- Any two positive `r`-run tuples (`1 ≤ r`) whose `(t, s)` asymmetric error balls share at least
`minOutputsFormula t s r` tuples must be equal. -/
theorem unique_tuple_of_subset_asymBall {t s r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Combinatorics.PosRunTuple r} {V : Finset (Combinatorics.PosRunTuple r)}
    (hcard : minOutputsFormula t s r ≤ #V)
    (h₁ : V ⊆ Combinatorics.asymBall t s u₁)
    (h₂ : V ⊆ Combinatorics.asymBall t s u₂) : u₁ = u₂ := by
  rcases Finset.exists_subset_card_eq hcard with ⟨V', hV'_sub, hV'_card⟩
  have hV'_ne : V'.Nonempty :=
    Finset.card_pos.mp (by have := minOutputsFormula_pos t s r; omega)
  ext j
  apply Int.ofNat.inj
  have hc₁ := lemma3_reconstruction_conditions hr u₁ hV'_ne (hV'_sub.trans h₁) j
  have hc₂ := lemma3_reconstruction_conditions hr u₂ hV'_ne (hV'_sub.trans h₂) j
  have hsum :
      ∑ k ∈ Finset.Icc (coordMin V' hV'_ne j) (coordMax V' hV'_ne j), coordFreq V' j k =
        minOutputsFormula t s r :=
    (sum_coordFreq_Icc V' hV'_ne j).trans hV'_card
  exact lemma4_reconstruction_uniqueness hr hsum hc₁ hc₂

private theorem runSkeleton_snd_mem_asymBall {α : Type*} [DecidableEq α]
    {t s r : ℕ} {x : List.WordsWithRuns α r} {y : List α}
    (hy : y ∈ stickyBall t s x.1) (hy_len : y.collapse.length = r) :
    (List.runSkeletonEquiv α r ⟨y, hy_len⟩).2 ∈
      Combinatorics.asymBall t s (List.runSkeletonEquiv α r x).2 := by
  rw [stickyBall_def, List.mem_stickyInsdelBall_iff] at hy
  rcases hy with ⟨w, hw, rfl⟩
  have hrl : (List.expandRuns x.1.collapse w.1).runLengths = List.ofFn w.1 :=
    List.runLengths_expandRuns (List.isChain_ne_collapse x.1) w.2
  have hv_eq : (List.runSkeletonEquiv α r ⟨List.expandRuns x.1.collapse w.1, hy_len⟩).2 =
      w.cast x.2 := by
    ext i
    rw [List.runSkeletonEquiv_apply_snd_apply, Combinatorics.PosRunTuple.cast_apply]
    have hget : (List.expandRuns x.1.collapse w.1).runLengths[i.1]'(by
        rw [List.runLengths_length, hy_len]; exact i.isLt) =
        (List.ofFn w.1)[i.1]'(by simp [x.2, i.isLt]) := by
      congr 1
    rw [hget]
    simp only [List.getElem_ofFn]
    congr 1
  have hu_eq : (List.runSkeletonEquiv α r x).2 = (List.runTupleOfWord x.1).cast x.2 := by
    ext i
    rw [List.runSkeletonEquiv_apply_snd_apply, Combinatorics.PosRunTuple.cast_apply,
      List.runTupleOfWord_apply]
    rfl
  rw [hv_eq, hu_eq, Combinatorics.mem_asymBall_cast_iff]
  exact hw

/-- Any two `r`-run words (`1 ≤ r`) whose `(t, s)` sticky insertion-deletion error balls contain
a common finite set `Y` of at least `minOutputsFormula t s r` words must be equal. -/
theorem unique_word_of_subset_stickyBall {α : Type*} [DecidableEq α] {t s r : ℕ} (hr : 1 ≤ r)
    {x₁ x₂ : List.WordsWithRuns α r} {Y : Finset (List α)}
    (hcard : minOutputsFormula t s r ≤ #Y)
    (h₁ : (↑Y : Set (List α)) ⊆ stickyBall t s x₁.1)
    (h₂ : (↑Y : Set (List α)) ⊆ stickyBall t s x₂.1) : x₁ = x₂ := by
  have hY_ne : Y.Nonempty :=
    Finset.card_pos.mp (by have := minOutputsFormula_pos t s r; omega)
  rcases hY_ne with ⟨y₀, hy₀⟩
  have hy₀_1 : y₀ ∈ stickyBall t s x₁.1 := h₁ hy₀
  have hy₀_2 : y₀ ∈ stickyBall t s x₂.1 := h₂ hy₀
  have hcol : x₁.1.collapse = x₂.1.collapse :=
    (List.collapse_eq_of_mem_stickyInsdelBall hy₀_1).symm.trans
      (List.collapse_eq_of_mem_stickyInsdelBall hy₀_2)
  let emb : {y : List α // y ∈ Y} ↪ Combinatorics.PosRunTuple r :=
    ⟨fun y ↦
      (List.runSkeletonEquiv α r ⟨y.1,
        (congrArg List.length (List.collapse_eq_of_mem_stickyInsdelBall (h₁ y.2))).trans
          x₁.2⟩).2,
     fun y₁' y₂' h ↦ by
      let w₁ : List.WordsWithRuns α r :=
        ⟨y₁'.1,
          (congrArg List.length (List.collapse_eq_of_mem_stickyInsdelBall (h₁ y₁'.2))).trans
            x₁.2⟩
      let w₂ : List.WordsWithRuns α r :=
        ⟨y₂'.1,
          (congrArg List.length (List.collapse_eq_of_mem_stickyInsdelBall (h₁ y₂'.2))).trans
            x₁.2⟩
      have hfst : (List.runSkeletonEquiv α r w₁).1 = (List.runSkeletonEquiv α r w₂).1 := by
        apply Subtype.ext
        simp only [List.runSkeletonEquiv_apply_fst_val, w₁, w₂]
        exact (List.collapse_eq_of_mem_stickyInsdelBall (h₁ y₁'.2)).trans
          (List.collapse_eq_of_mem_stickyInsdelBall (h₁ y₂'.2)).symm
      have heq_pair : List.runSkeletonEquiv α r w₁ = List.runSkeletonEquiv α r w₂ :=
        Prod.ext hfst h
      have hw : w₁ = w₂ := (List.runSkeletonEquiv α r).injective heq_pair
      exact Subtype.ext (congrArg (fun w : List.WordsWithRuns α r ↦ w.1) hw)⟩
  let V : Finset (Combinatorics.PosRunTuple r) := Y.attach.map emb
  have hV_card : minOutputsFormula t s r ≤ #V := by
    rw [Finset.card_map, Finset.card_attach]
    exact hcard
  have hV₁ : V ⊆ Combinatorics.asymBall t s (List.runSkeletonEquiv α r x₁).2 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
    exact runSkeleton_snd_mem_asymBall (h₁ y.2) _
  have hV₂ : V ⊆ Combinatorics.asymBall t s (List.runSkeletonEquiv α r x₂).2 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
    exact runSkeleton_snd_mem_asymBall (h₂ y.2) _
  have hsnd : (List.runSkeletonEquiv α r x₁).2 = (List.runSkeletonEquiv α r x₂).2 :=
    unique_tuple_of_subset_asymBall hr hV_card hV₁ hV₂
  have hfst : (List.runSkeletonEquiv α r x₁).1 = (List.runSkeletonEquiv α r x₂).1 := by
    apply Subtype.ext
    simpa using hcol
  exact (List.runSkeletonEquiv α r).injective (Prod.ext hfst hsnd)

/-- Upper bound on the intersection cardinality of two `(t, s)` asymmetric error balls with
distinct centers `u₁ ≠ u₂` (`1 ≤ r`). -/
theorem card_asymBallInter_le_of_ne (t s : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Combinatorics.PosRunTuple r} (hne : u₁ ≠ u₂) :
    #(asymBallInter t s u₁ u₂) ≤ minOutputsFormula t s r - 1 := by
  by_contra hlt
  have hpos := minOutputsFormula_pos t s r
  have hcard : minOutputsFormula t s r ≤ #(asymBallInter t s u₁ u₂) := by omega
  exact hne (unique_tuple_of_subset_asymBall hr hcard
    Finset.inter_subset_left Finset.inter_subset_right)

/-- Upper bound on the intersection cardinality of two `(t, s)` sticky insertion-deletion error
balls centered at distinct `r`-run words `x₁ ≠ x₂` (`1 ≤ r`). -/
theorem card_stickyBallInter_le_of_ne {α : Type*} [DecidableEq α] (t s : ℕ) {r : ℕ}
    (hr : 1 ≤ r) {x₁ x₂ : List.WordsWithRuns α r} (hne : x₁ ≠ x₂) :
    #(stickyBallInter t s x₁.1 x₂.1) ≤ minOutputsFormula t s r - 1 := by
  by_contra hlt
  have hpos := minOutputsFormula_pos t s r
  have hcard : minOutputsFormula t s r ≤ #(stickyBallInter t s x₁.1 x₂.1) := by omega
  have h₁ : (↑(stickyBallInter t s x₁.1 x₂.1) : Set (List α)) ⊆ stickyBall t s x₁.1 :=
    Finset.coe_subset.mpr Finset.inter_subset_left
  have h₂ : (↑(stickyBallInter t s x₁.1 x₂.1) : Set (List α)) ⊆ stickyBall t s x₂.1 :=
    Finset.coe_subset.mpr Finset.inter_subset_right
  exact hne (unique_word_of_subset_stickyBall hr hcard h₁ h₂)

/-- Maximum cardinality of the intersection `asymBallInter t s u₁ u₂` over distinct positive
`r`-run tuples `u₁ ≠ u₂`. -/
noncomputable def maxDistinctTupleInter (t s r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ u₁ u₂ : Combinatorics.PosRunTuple r,
    u₁ ≠ u₂ ∧ #(asymBallInter t s u₁ u₂) = k}

/-- Definitional unfolding of `maxDistinctTupleInter`. -/
theorem maxDistinctTupleInter_def (t s r : ℕ) :
    maxDistinctTupleInter t s r =
      sSup {k : ℕ | ∃ u₁ u₂ : Combinatorics.PosRunTuple r,
        u₁ ≠ u₂ ∧ #(asymBallInter t s u₁ u₂) = k} :=
  rfl

/-- Maximum cardinality of the intersection `stickyBallInter t s x₁.1 x₂.1` over distinct `r`-run
words `x₁ ≠ x₂`. -/
noncomputable def maxDistinctWordInter (α : Type*) [DecidableEq α] (t s r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns α r,
    x₁ ≠ x₂ ∧ #(stickyBallInter t s x₁.1 x₂.1) = k}

/-- Definitional unfolding of `maxDistinctWordInter`. -/
theorem maxDistinctWordInter_def (α : Type*) [DecidableEq α] (t s r : ℕ) :
    maxDistinctWordInter α t s r =
      sSup {k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns α r,
        x₁ ≠ x₂ ∧ #(stickyBallInter t s x₁.1 x₂.1) = k} :=
  rfl

/-- Minimum number of distinct outputs required for unique tuple reconstruction, defined as
`maxDistinctTupleInter t s r + 1`. -/
noncomputable def minOutputsTuple (t s r : ℕ) : ℕ :=
  maxDistinctTupleInter t s r + 1

/-- Definitional unfolding of `minOutputsTuple`. -/
theorem minOutputsTuple_def (t s r : ℕ) :
    minOutputsTuple t s r = maxDistinctTupleInter t s r + 1 :=
  rfl

/-- Minimum number of distinct outputs required for unique `r`-run word reconstruction, defined
as `maxDistinctWordInter α t s r + 1`. -/
noncomputable def minOutputsWord (α : Type*) [DecidableEq α] (t s r : ℕ) : ℕ :=
  maxDistinctWordInter α t s r + 1

/-- Definitional unfolding of `minOutputsWord`. -/
theorem minOutputsWord_def (α : Type*) [DecidableEq α] (t s r : ℕ) :
    minOutputsWord α t s r = maxDistinctWordInter α t s r + 1 :=
  rfl

/-- Exact maximum intersection cardinality of two distinct `(t, s)` asymmetric error balls for
all `1 ≤ r`. -/
theorem maxDistinctTupleInter_eq {r : ℕ} (hr : 1 ≤ r) (t s : ℕ) :
    maxDistinctTupleInter t s r = minOutputsFormula t s r - 1 := by
  let S : Set ℕ :=
    {k : ℕ | ∃ u₁ u₂ : Combinatorics.PosRunTuple r, u₁ ≠ u₂ ∧ #(asymBallInter t s u₁ u₂) = k}
  have hbdd : BddAbove S := by
    refine ⟨minOutputsFormula t s r - 1, ?_⟩
    rintro k ⟨u₁, u₂, hne, rfl⟩
    exact card_asymBallInter_le_of_ne t s hr hne
  let u₀ := lowerBoundTupleU s hr 1 le_rfl
  let v₀ := lowerBoundTupleV s hr 1 le_rfl
  have hmem : #(asymBallInter t s u₀ v₀) ∈ S :=
    ⟨u₀, v₀, lowerBoundTupleU_ne_lowerBoundTupleV s hr 1 le_rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, hmem⟩ ?_
    rintro k ⟨u₁, u₂, hne, rfl⟩
    exact card_asymBallInter_le_of_ne t s hr hne
  · exact (lower_bound_card_asymBallInter t s hr 1 le_rfl).trans (le_csSup hbdd hmem)

/-- Exact maximum intersection cardinality of two distinct `(t, s)` sticky error balls over
`r`-run words whenever `r = 1 ∧ Nonempty α` or `2 ≤ r ∧ Nontrivial α`. -/
theorem maxDistinctWordInter_eq {α : Type*} [DecidableEq α] (t s : ℕ) {r : ℕ}
    (hα : (r = 1 ∧ Nonempty α) ∨ (2 ≤ r ∧ Nontrivial α)) :
    maxDistinctWordInter α t s r = minOutputsFormula t s r - 1 := by
  have hr : 1 ≤ r := by rcases hα with ⟨rfl, _⟩ | ⟨hr, _⟩ <;> omega
  let S : Set ℕ :=
    {k : ℕ | ∃ x₁ x₂ : List.WordsWithRuns α r, x₁ ≠ x₂ ∧ #(stickyBallInter t s x₁.1 x₂.1) = k}
  have hbdd : BddAbove S := by
    refine ⟨minOutputsFormula t s r - 1, ?_⟩
    rintro k ⟨x₁, x₂, hne, rfl⟩
    exact card_stickyBallInter_le_of_ne t s hr hne
  rcases lower_bound_card_stickyBallInter t s hα with ⟨x₁, x₂, hne, hle⟩
  have hmem : #(stickyBallInter t s x₁.1 x₂.1) ∈ S := ⟨x₁, x₂, hne, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, hmem⟩ ?_
    rintro k ⟨y₁, y₂, hyne, rfl⟩
    exact card_stickyBallInter_le_of_ne t s hr hyne
  · exact hle.trans (le_csSup hbdd hmem)

/-- Exact formula for `minOutputsTuple t s r` for all `1 ≤ r`. -/
theorem theorem1_minOutputsTuple_eq {r : ℕ} (hr : 1 ≤ r) (t s : ℕ) :
    minOutputsTuple t s r = minOutputsFormula t s r := by
  rw [minOutputsTuple, maxDistinctTupleInter_eq hr t s]
  have hpos := minOutputsFormula_pos t s r
  omega

/-- Exact formula for `minOutputsWord α t s 1` over any nonempty alphabet `α`. -/
theorem theorem1_minOutputsWord_eq_of_one {α : Type*} [DecidableEq α] [Nonempty α] (t s : ℕ) :
    minOutputsWord α t s 1 = minOutputsFormula t s 1 := by
  rw [minOutputsWord, maxDistinctWordInter_eq t s (Or.inl ⟨rfl, inferInstance⟩)]
  have hpos := minOutputsFormula_pos t s 1
  omega

/-- Exact formula for `minOutputsWord α t s r` for all `2 ≤ r` over any nontrivial alphabet `α`. -/
theorem theorem1_minOutputsWord_eq_of_two_le {α : Type*} [DecidableEq α] [Nontrivial α]
    {r : ℕ} (hr : 2 ≤ r) (t s : ℕ) :
    minOutputsWord α t s r = minOutputsFormula t s r := by
  rw [minOutputsWord, maxDistinctWordInter_eq t s (Or.inr ⟨hr, inferInstance⟩)]
  have hpos := minOutputsFormula_pos t s r
  omega

/-- `minOutputsFormula t s r` is the least number `K` of distinct channel outputs guaranteeing
unique reconstruction of any `r`-run word `x : List.WordsWithRuns α r`. -/
theorem isLeast_unique_reconstruction_outputs {α : Type*} [DecidableEq α] (t s : ℕ) {r : ℕ}
    (hα : (r = 1 ∧ Nonempty α) ∨ (2 ≤ r ∧ Nontrivial α)) :
    IsLeast
      { K : ℕ | ∀ (x : List.WordsWithRuns α r) (Y : Finset (List α)),
          #Y = K → (↑Y : Set (List α)) ⊆ stickyBall t s x.1 →
          ∀ x' : List.WordsWithRuns α r, (↑Y : Set (List α)) ⊆ stickyBall t s x'.1 → x' = x }
      (minOutputsFormula t s r) := by
  have hr : 1 ≤ r := by rcases hα with ⟨rfl, _⟩ | ⟨hr, _⟩ <;> omega
  refine ⟨?_, ?_⟩
  · intro x Y hY h₁ x' h₂
    exact unique_word_of_subset_stickyBall hr (by omega) h₂ h₁
  · intro K hK
    rcases lower_bound_card_stickyBallInter t s hα with ⟨x₁, x₂, hne, hle⟩
    by_contra hlt
    have hK_le : K ≤ #(stickyBallInter t s x₁.1 x₂.1) := by omega
    rcases Finset.exists_subset_card_eq hK_le with ⟨Y, hY_sub, hY_card⟩
    have hY₁ : (↑Y : Set (List α)) ⊆ stickyBall t s x₁.1 :=
      Finset.coe_subset.mpr (hY_sub.trans Finset.inter_subset_left)
    have hY₂ : (↑Y : Set (List α)) ⊆ stickyBall t s x₂.1 :=
      Finset.coe_subset.mpr (hY_sub.trans Finset.inter_subset_right)
    exact hne (hK x₁ Y hY_card hY₁ x₂ hY₂).symm

private theorem nodup_count_map_eq_card_filter {β : Type*} [DecidableEq β]
    (l : List β) (hl : l.Nodup) (g : β → ℕ) (k : ℕ) :
    (l.map g).count k = #(l.toFinset.filter fun y ↦ g y = k) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hy_notMem, hys_nodup⟩
    rw [List.map_cons, List.count_cons, ih hys_nodup, List.toFinset_cons, Finset.filter_insert]
    by_cases hgy : g y = k
    · rw [ite_eq_left hgy]
      have hy_not : y ∉ ys.toFinset.filter (fun z ↦ g z = k) := by
        simp [hy_notMem]
      rw [Finset.card_insert_of_notMem hy_not]
      simp [hgy]
    · rw [ite_eq_right hgy]
      have hbeq : (g y == k) = false := beq_eq_false_iff_ne.mpr hgy
      simp [hbeq]

private theorem expandRuns_cast_eq {α : Type*} {c₁ c₂ : List α} (h : c₁ = c₂)
    (u : Combinatorics.PosRunTuple c₁.length) :
    List.expandRuns c₂ (u.cast (congrArg List.length h)).1 = List.expandRuns c₁ u.1 := by
  subst h
  simp

private theorem coordRunLengths_eq_map {α : Type*} [DecidableEq α] (ys : List (List α)) (j : ℕ) :
    coordRunLengths ys j = ys.map fun y ↦ y.runLengths.getD j 0 :=
  rfl

private theorem freqLookup_eq_zero_of_not_between {a b k : ℕ} (hk : ¬ (a ≤ k ∧ k ≤ b))
    (vals : List ℕ) :
    freqLookup a b vals k = 0 :=
  ite_eq_right hk

/-- End-to-end channel reconstruction theorem: given `1 ≤ r`, an `r`-run transmitted word `x`, and
a duplicate-free list `ys` of at least `minOutputsFormula t s r` received words all lying in
`stickyBall t s x.1`, both `reconstructNaive` and `reconstructOptimized` uniquely reconstruct
`some x.1`. -/
theorem reconstruct_channel_outputs_eq_some {α : Type*} [DecidableEq α]
    {t s r : ℕ} (hr : 1 ≤ r) (x : List.WordsWithRuns α r) (ys : List (List α))
    (hnodup : ys.Nodup) (hlen : minOutputsFormula t s r ≤ ys.length)
    (hsub : ∀ y ∈ ys, y ∈ stickyBall t s x.1) :
    reconstructNaive t s ys = some x.1 ∧ reconstructOptimized t s ys = some x.1 := by
  have hpos := minOutputsFormula_pos t s r
  have hys_ne : ys ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  rcases List.exists_cons_of_ne_nil hys_ne with ⟨y₁, ys', rfl⟩
  have hcol_all : ∀ y ∈ y₁ :: ys', y.collapse = x.1.collapse :=
    fun y hy ↦ List.collapse_eq_of_mem_stickyInsdelBall (hsub y hy)
  have hcol₁ : y₁.collapse = x.1.collapse := hcol_all y₁ (List.mem_cons_self ..)
  have hlen₁ : y₁.collapse.length = r := (congrArg List.length hcol₁).trans x.2
  have hy₁_ne : y₁ ≠ [] := by
    intro h
    rw [h, List.collapse_nil, List.length_nil] at hlen₁
    omega
  have hvalid : checkValid (y₁ :: ys') = true := by
    rw [checkValid_eq_true_iff]
    refine ⟨y₁, ys', rfl, hy₁_ne, fun y hy ↦ ⟨?_, (hcol_all y hy).trans hcol₁.symm⟩⟩
    intro hy_nil
    have hcy := hcol_all y hy
    rw [hy_nil, List.collapse_nil] at hcy
    exact hy₁_ne ((List.collapse_eq_nil_iff y₁).mp (hcol₁.trans hcy.symm))
  let Y : Finset (List α) := (y₁ :: ys').toFinset
  have hY_card : #Y = (y₁ :: ys').length := List.toFinset_card_of_nodup hnodup
  let emb : {y : List α // y ∈ Y} ↪ Combinatorics.PosRunTuple r :=
    ⟨fun y ↦
      (List.runSkeletonEquiv α r ⟨y.1,
        (congrArg List.length (hcol_all y.1 (List.mem_toFinset.mp y.2))).trans x.2⟩).2,
     fun y₁' y₂' h ↦ by
      let w₁ : List.WordsWithRuns α r :=
        ⟨y₁'.1, (congrArg List.length (hcol_all y₁'.1 (List.mem_toFinset.mp y₁'.2))).trans x.2⟩
      let w₂ : List.WordsWithRuns α r :=
        ⟨y₂'.1, (congrArg List.length (hcol_all y₂'.1 (List.mem_toFinset.mp y₂'.2))).trans x.2⟩
      have hfst : (List.runSkeletonEquiv α r w₁).1 = (List.runSkeletonEquiv α r w₂).1 := by
        apply Subtype.ext
        change y₁'.1.collapse = y₂'.1.collapse
        exact (hcol_all y₁'.1 (List.mem_toFinset.mp y₁'.2)).trans
          (hcol_all y₂'.1 (List.mem_toFinset.mp y₂'.2)).symm
      exact Subtype.ext (congrArg (fun w : List.WordsWithRuns α r ↦ w.1)
        ((List.runSkeletonEquiv α r).injective (Prod.ext hfst h)))⟩
  let V : Finset (Combinatorics.PosRunTuple r) := Y.attach.map emb
  have hV_card : #V = (y₁ :: ys').length := by
    rw [Finset.card_map, Finset.card_attach, hY_card]
  have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hV_sub : V ⊆ Combinatorics.asymBall t s (List.runSkeletonEquiv α r x).2 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
    exact runSkeleton_snd_mem_asymBall (hsub y.1 (List.mem_toFinset.mp y.2)) _
  let u_y₁ : Combinatorics.PosRunTuple y₁.collapse.length :=
    (List.runTupleOfWord x.1).cast (congrArg List.length hcol₁.symm)
  have hexp_eq : List.expandRuns y₁.collapse u_y₁.1 = x.1 :=
    (expandRuns_cast_eq hcol₁.symm (List.runTupleOfWord x.1)).trans
      (List.expandRuns_runTupleOfWord x.1)
  have hcond_and_uniq :
      ∀ j : Fin y₁.collapse.length,
        let vals := coordRunLengths (y₁ :: ys') j.1
        SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) (u_y₁.1 j : ℤ) ∧
        (∃! z : ℤ, SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) z) := by
    intro j
    dsimp only
    let vals := coordRunLengths (y₁ :: ys') j.1
    have hvals_ne : vals ≠ [] := coordRunLengths_ne_nil y₁ ys' j.1
    let i : Fin r := j.cast hlen₁
    have hemb_apply : ∀ (y : List α) (hy : y ∈ Y),
        (emb ⟨y, hy⟩).1 i = y.runLengths.getD j.1 0 := by
      intro y hy
      have hy_mem : y ∈ y₁ :: ys' := List.mem_toFinset.mp hy
      have hy_len : j.1 < y.runLengths.length := by
        rw [List.runLengths_length, hcol_all y hy_mem, ← hcol₁]
        exact j.isLt
      change ((List.runSkeletonEquiv α r ⟨y,
        (congrArg List.length (hcol_all y hy_mem)).trans x.2⟩).2).1 (j.cast hlen₁) =
        y.runLengths.getD j.1 0
      rw [List.runSkeletonEquiv_apply_snd_apply, List.getD_eq_getElem _ _ hy_len]
      rfl
    have hmem_iff : ∀ m : ℕ, m ∈ V.image (fun v ↦ v.1 i) ↔ m ∈ vals := by
      intro m
      dsimp only [vals]
      rw [coordRunLengths_eq_map]
      simp only [V, Finset.mem_image, Finset.mem_map, Finset.mem_attach,
        true_and, List.mem_map]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y.1, List.mem_toFinset.mp y.2, (hemb_apply y.1 y.2).symm⟩
      · rintro ⟨y, hy_mem, rfl⟩
        have hy : y ∈ Y := List.mem_toFinset.mpr hy_mem
        exact ⟨emb ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hemb_apply y hy⟩
    have ha_eq : coordMin V hV_ne i = listMin vals := by
      apply le_antisymm
      · exact Finset.min'_le _ _ ((hmem_iff _).mpr (listMin_mem hvals_ne))
      · exact (mem_bounds_listMin_listMax hvals_ne
          ((hmem_iff _).mp (Finset.min'_mem _ (hV_ne.image _)))).1
    have hb_eq : coordMax V hV_ne i = listMax vals := by
      apply le_antisymm
      · exact (mem_bounds_listMin_listMax hvals_ne
          ((hmem_iff _).mp (Finset.max'_mem _ (hV_ne.image _)))).2
      · exact Finset.le_max' _ _ ((hmem_iff _).mpr (listMax_mem hvals_ne))
    have hfreq_eq : freqLookup (listMin vals) (listMax vals) vals = coordFreq V i := by
      funext k
      by_cases hk : listMin vals ≤ k ∧ k ≤ listMax vals
      · rw [freqLookup_eq_count hk.1 hk.2 vals]
        dsimp only [vals]
        rw [coordRunLengths_eq_map, nodup_count_map_eq_card_filter (y₁ :: ys') hnodup]
        unfold coordFreq
        have hcard_map :
            #((Y.filter fun y ↦ y.runLengths.getD j.1 0 = k).attach) =
              #(V.filter fun v ↦ v.1 i = k) := by
          refine Finset.card_bij
            (fun y _ ↦ emb ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
            (fun y _ ↦ ?_)
            (fun y₁' _ y₂' _ h ↦ ?_)
            (fun v hv ↦ ?_)
          · have hy_filt := Finset.mem_filter.mp y.2
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · exact Finset.mem_map.mpr ⟨⟨y.1, hy_filt.1⟩, Finset.mem_attach _ _, rfl⟩
            · rw [hemb_apply y.1 hy_filt.1, hy_filt.2]
          · exact Subtype.ext (congrArg (fun z : {y : List α // y ∈ Y} ↦ z.1) (emb.injective h))
          · rcases Finset.mem_filter.mp hv with ⟨hv_mem, hvi⟩
            rcases Finset.mem_map.mp hv_mem with ⟨⟨y, hy⟩, _, rfl⟩
            have hy_get : y.runLengths.getD j.1 0 = k := by
              rw [← hemb_apply y hy]
              exact hvi
            exact ⟨⟨y, Finset.mem_filter.mpr ⟨hy, hy_get⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [← hcard_map, Finset.card_attach]
      · rw [freqLookup_eq_zero_of_not_between hk vals]
        symm
        unfold coordFreq
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hv_mem, hvi⟩
        have hmin_le : listMin vals ≤ k := by
          rw [← ha_eq, ← hvi]
          exact coordMin_le_of_mem hV_ne i hv_mem
        have hle_max : k ≤ listMax vals := by
          rw [← hb_eq, ← hvi]
          exact le_coordMax_of_mem hV_ne i hv_mem
        exact hk ⟨hmin_le, hle_max⟩
    have hu_eq : (u_y₁.1 j : ℤ) = (((List.runSkeletonEquiv α r x).2).1 i : ℤ) := rfl
    have hcond_r :
        SatisfiesReconConditions t s r (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) (u_y₁.1 j : ℤ) := by
      rw [hfreq_eq, ← ha_eq, ← hb_eq, hu_eq]
      exact lemma3_reconstruction_conditions hr (List.runSkeletonEquiv α r x).2 hV_ne hV_sub i
    have hcond_len :
        SatisfiesReconConditions t s y₁.collapse.length (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) (u_y₁.1 j : ℤ) :=
      (congrArg (fun n : ℕ ↦
        SatisfiesReconConditions t s n (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) (u_y₁.1 j : ℤ)) hlen₁).mpr hcond_r
    refine ⟨hcond_len, (u_y₁.1 j : ℤ), hcond_len, fun z hz ↦ ?_⟩
    have hz_r :
        SatisfiesReconConditions t s r (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) z :=
      (congrArg (fun n : ℕ ↦
        SatisfiesReconConditions t s n (listMin vals) (listMax vals)
          (freqLookup (listMin vals) (listMax vals) vals) z) hlen₁).mp hz
    have hsum_ge :
        minOutputsFormula t s r ≤
          ∑ k ∈ Finset.Icc (listMin vals) (listMax vals),
            freqLookup (listMin vals) (listMax vals) vals k := by
      rw [hfreq_eq, ← ha_eq, ← hb_eq, sum_coordFreq_Icc V hV_ne i, hV_card]
      exact hlen
    exact lemma4_reconstruction_uniqueness_of_le hr hsum_ge hz_r hcond_r
  have hres := reconstructWith_eq_some hvalid u_y₁
    (fun j ↦ (hcond_and_uniq j).1) (fun j ↦ (hcond_and_uniq j).2)
  rwa [hexp_eq] at hres

end ExactMinOutputsAndReconstruction

section ErrataWitnesses

/-- Counterexample witness showing that omitting `u₁ ≠ u₂` in the maximum ball-intersection
definition yields `ballMaxRec t s r` rather than `minOutputsFormula t s r - 1`: at
`t = 1, s = 1, r = 1`, `minOutputsFormula 1 1 1 - 1 = 2` (and `#(asymBallInter 1 1 u₁ u₂) ≤ 2`
for all `u₁ ≠ u₂`), whereas `u₀ = (2)` satisfies `#(asymBallInter 1 1 u₀ u₀) = 3`. -/
theorem erratum_distinct_pair_witness :
    minOutputsFormula 1 1 1 - 1 = 2 ∧
      (∀ u₁ u₂ : Combinatorics.PosRunTuple 1, u₁ ≠ u₂ →
        #(asymBallInter 1 1 u₁ u₂) ≤ 2) ∧
      ∃ u₀ : Combinatorics.PosRunTuple 1, #(asymBallInter 1 1 u₀ u₀) = 3 := by
  let u₀ : Combinatorics.PosRunTuple 1 := ⟨fun _ ↦ 2, by decide⟩
  refine ⟨by decide, fun u₁ u₂ hne ↦ ?_, ⟨u₀, ?_⟩⟩
  · exact (card_asymBallInter_le_of_ne 1 1 le_rfl hne).trans (by decide)
  · have hself : asymBallInter 1 1 u₀ u₀ = Combinatorics.asymBall 1 1 u₀ :=
      Finset.inter_self _
    rw [hself]
    exact lemma2_card_asymBall_eq_of_ge 1 1 u₀ (by decide)

/-- Counterexample witness for the source closed-form expansion of `N_{t,s}(r)`: at
`t = 1, s = 1, r = 1`, `(minOutputsFormula 1 1 1 : ℤ) = 3` and `minOutputsClosedForm 1 1 1 = 3`,
whereas the source expansion with `+` between the two sums, lower index `r` in the second sum,
and sign factor `(-1)^{r - i}` evaluates to `-3`. -/
theorem erratum_minOutputs_closedForm_witness :
    (minOutputsFormula 1 1 1 : ℤ) = 3 ∧
      minOutputsClosedForm 1 1 1 = 3 ∧
      ((∑ i ∈ Finset.range (min (min 1 1) 1 + 1),
          (Nat.choose (1 + 1 - i) 1 : ℤ) * (Nat.choose (1 + 1 - i) 1 : ℤ) *
            (Nat.choose 1 i : ℤ) * (-1 : ℤ) ^ (1 - i)) +
        (∑ i ∈ Finset.range (min (min 1 1) (1 - 1) + 1),
          (Nat.choose (1 - 1 + 1 - i) 1 : ℤ) * (Nat.choose (1 - 1 + 1 - i) 1 : ℤ) *
            (Nat.choose (1 - 1) i : ℤ) * (-1 : ℤ) ^ (1 - i)) + 1) = -3 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [← minOutputsFormula_eq_closedForm le_rfl 1 1]
  decide

end ErrataWitnesses

end Papers.arxiv_2504_19363
