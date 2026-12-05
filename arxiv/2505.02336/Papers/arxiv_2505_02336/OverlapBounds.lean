module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import Papers.arxiv_2505_02336.MatrixCones
public import Papers.arxiv_2505_02336.Symbolic

import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius

/-!
# Overlap Word-Count State Vectors and Universal Survivor-Word Bounds

This module formalizes the word-count state vector `MovingHole.wordCountVec` for moving-hole
base-$b$ expansions (`arXiv:2505.02336`), its ratio-cone memberships and companion-matrix shift
evolutions, the mixed-pattern recurrence and exponential growth bounds, two-sided Pisot growth
estimates for progressively overlapping and totally distinct sequences (including finite-horizon
and eventual regimes), extremal survivor-word comparisons across all hole sequences, and universal
two-sided exponential bounds on extended survivor words and De Bruijn transition-matrix products.

## Main declarations

* `MovingHole.wordCountVec`: word-count state vector
  `N_k^ω = (|Σ_{k+1}^ω|, ..., |Σ_{k+m}^ω|)` in ascending shift order, together with positivity,
  cone memberships (`ratioCone`, `lowerRatioCone`, normalized `simplexCone`), sum-to-cardinality
  comparisons, shift growth bounds, and companion-matrix evolution laws
  `MovingHole.wordCountVec_succ_eq_vecMul_poMatrix`,
  `MovingHole.wordCountVec_succ_eq_vecMul_tdMatrix`,
  `MovingHole.wordCountVec_add_eq_vecMul_poMatrix_pow`, and
  `MovingHole.wordCountVec_add_eq_vecMul_tdMatrix_pow`.
* `MovingHole.IsMixedPatternAt`, `MovingHole.IsMixedPattern`: mixed overlap-distinctness pattern,
  non-vacuity and non-tautology witnesses, exact four-term recurrence
  `MovingHole.card_survivorWords_add_eq_of_isMixedPatternAt`, companion-matrix evolution
  `MovingHole.wordCountVec_succ_eq_vecMul_mixMatrix`, and two-sided exponential bounds
  `MovingHole.exists_card_survivorWords_bounds_of_isMixedPattern`.
* `MovingHole.exists_card_survivorWords_bounds_po_td_upto`,
  `MovingHole.exists_card_survivorWords_bounds_po_td`,
  `MovingHole.exists_card_survivorWords_bounds_eventually_po`,
  `MovingHole.exists_card_survivorWords_bounds_eventually_td`: uniform finite-horizon, global, and
  eventual two-sided Pisot word-count bounds.
* `MovingHole.le_card_survivorWords_of_isTotallyDistinct`,
  `MovingHole.card_survivorWords_le_of_isProgressivelyOverlapping`,
  `MovingHole.card_survivorWords_td_le_le_po`,
  `MovingHole.exists_card_survivorWords_universal_bounds`,
  `MovingHole.exists_card_survivorWordsExt_universal_bounds`,
  `MovingHole.exists_entryL1Norm_prod_transitionMatrix_bounds`: extremal word-count comparisons and
  universal two-sided exponential bounds on survivor words, prefix extensions, and transition
  matrix products.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Remark `\label{rem:eventually-PO}` (word-count growth):
    `MovingHole.exists_card_survivorWords_bounds_eventually_po`,
    `MovingHole.exists_card_survivorWords_bounds_eventually_td`.
  - Remark `\label{rem:multifractal}` (ii):
    `MovingHole.exists_entryL1Norm_prod_transitionMatrix_bounds`.
  - Proposition `\label{prop:TD-PO}`: `MovingHole.exists_card_survivorWords_bounds_po_td`.
  - Remark `\label{rem:TD-PO}`: `MovingHole.exists_card_survivorWords_bounds_po_td_upto`.
  - Lemma `\label{lem:bound-cardinality-2}`:
    `MovingHole.card_survivorWords_td_le_le_po`,
    `MovingHole.exists_card_survivorWords_universal_bounds`.
  - Equation `\label{eq:bound-c}`: `MovingHole.exists_card_survivorWordsExt_universal_bounds`.
  - Lemma `\label{lem:control}` (state vector and matrix evolution):
    `MovingHole.wordCountVec`, `MovingHole.wordCountVec_add_eq_vecMul_poMatrix_pow`,
    `MovingHole.wordCountVec_add_eq_vecMul_tdMatrix_pow`.
  - Equation `\label{eq:mix}` (mixed-pattern recurrence and growth):
    `MovingHole.IsMixedPatternAt`, `MovingHole.IsMixedPattern`,
    `MovingHole.card_survivorWords_add_eq_of_isMixedPatternAt`,
    `MovingHole.wordCountVec_succ_eq_vecMul_mixMatrix`,
    `MovingHole.exists_card_survivorWords_bounds_of_isMixedPattern`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MovingHole

/-! ### 1. Word-count state vector, cone memberships, and companion-matrix evolution -/

section WordCountVec
variable {b m : ℕ}
/-- The ascending-order word-count state vector `N_k^ω` with coordinates
`((survivorWords ω (k + 1 + i)).card : ℝ)` for `i : Fin m`. -/
def wordCountVec (ω : ℕ → Fin m → Fin b) (k : ℕ) : Fin m → ℝ :=
  fun i ↦ ((survivorWords ω (k + 1 + i.1)).card : ℝ)
theorem wordCountVec_def (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    wordCountVec ω k = fun i ↦ ((survivorWords ω (k + 1 + i.1)).card : ℝ) := rfl
@[simp, grind =]
theorem wordCountVec_apply (ω : ℕ → Fin m → Fin b) (k : ℕ) (i : Fin m) :
    wordCountVec ω k i = ((survivorWords ω (k + 1 + i.1)).card : ℝ) := rfl
/-- Every coordinate of `wordCountVec ω k` is nonnegative. -/
theorem wordCountVec_nonneg (ω : ℕ → Fin m → Fin b) (k : ℕ) (i : Fin m) :
    0 ≤ wordCountVec ω k i := by rw [wordCountVec_apply]; exact Nat.cast_nonneg _
/-- For `2 ≤ b`, every coordinate of `wordCountVec ω k` is strictly positive. -/
theorem wordCountVec_pos (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) (i : Fin m) :
    0 < wordCountVec ω k i := by
  rw [wordCountVec_apply]
  exact Nat.cast_pos.mpr (card_survivorWords_pos hb (Nat.one_le_of_lt i.2) ω (k + 1 + i.1))
/-- For `2 ≤ b` and `1 ≤ m`, the `ℓ¹` coordinate sum of `wordCountVec ω k` is strictly positive. -/
theorem sum_wordCountVec_pos (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    0 < ∑ i : Fin m, wordCountVec ω k i :=
  Finset.sum_pos (fun i _ ↦ wordCountVec_pos hb ω k i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
private lemma card_survivorWords_congr (ω : ℕ → Fin m → Fin b) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (survivorWords ω k₁).card = (survivorWords ω k₂).card := h ▸ rfl
/-- For `2 ≤ b`, `wordCountVec ω k` belongs to the two-sided ratio cone `ratioCone b m`. -/
theorem wordCountVec_mem_ratioCone (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    wordCountVec ω k ∈ ratioCone b m := by
  rw [mem_ratioCone_iff]
  refine ⟨fun i ↦ wordCountVec_pos hb ω k i, fun i hi ↦ ?_⟩
  have hstep := card_survivorWords_succ_bounds (Nat.one_le_of_lt i.2) ω (k + 1 + i.1)
  rw [wordCountVec_apply, wordCountVec_apply, show (⟨(i : ℕ) + 1, hi⟩ : Fin m).1 = i.1 + 1 from rfl,
    card_survivorWords_congr ω (show k + 1 + (i.1 + 1) = k + 1 + i.1 + 1 by omega)]
  refine ⟨?_, by exact_mod_cast hstep.2⟩
  have hlo : (((b - 1) * (survivorWords ω (k + 1 + i.1)).card : ℕ) : ℝ) ≤
      ((survivorWords ω (k + 1 + i.1 + 1)).card : ℝ) := by exact_mod_cast hstep.1
  rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hlo
/-- For `2 ≤ b`, `wordCountVec ω k` belongs to `lowerRatioCone b m`. -/
theorem wordCountVec_mem_lowerRatioCone (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    wordCountVec ω k ∈ lowerRatioCone b m :=
  ratioCone_subset_lowerRatioCone b m (wordCountVec_mem_ratioCone hb ω k)
/-- For `2 ≤ b` and `1 ≤ m`, the `ℓ¹`-normalized state vector of `wordCountVec ω k` belongs to
`simplexCone b m`. -/
theorem wordCountVec_div_sum_mem_simplexCone (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (fun i ↦ wordCountVec ω k i / ∑ j : Fin m, wordCountVec ω k j) ∈ simplexCone b m := by
  have hS := sum_wordCountVec_pos hb hm ω k
  have hrat := (mem_ratioCone_iff b m (wordCountVec ω k)).mp (wordCountVec_mem_ratioCone hb ω k)
  rw [mem_simplexCone_iff]
  refine ⟨fun i ↦ div_nonneg (wordCountVec_nonneg ω k i) hS.le,
    by rw [← Finset.sum_div, div_self hS.ne'], fun i hi ↦ ?_⟩
  rw [mul_div_assoc', mul_div_assoc']
  exact ⟨div_le_div_of_nonneg_right (hrat.2 i hi).1 hS.le,
    div_le_div_of_nonneg_right (hrat.2 i hi).2 hS.le⟩
private lemma sum_fin_succ_eq_sum_Icc {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i : Fin m, f (i.1 + 1)) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ i.1 + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro _ _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; exact Fin.ext (by omega)
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
/-- Lower bound comparing `∑ i, wordCountVec ω k i` with the geometric sum of `(b - 1) ^ j`. -/
theorem mul_sum_sub_one_pow_le_sum_wordCountVec (hb : 1 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ((survivorWords ω k).card : ℝ) * ∑ j ∈ Finset.Icc 1 m, ((b : ℝ) - 1) ^ j ≤
      ∑ i : Fin m, wordCountVec ω k i := by
  rw [← sum_fin_succ_eq_sum_Icc (fun j ↦ ((b : ℝ) - 1) ^ j) m, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlo : (((b - 1) ^ (i.1 + 1) * (survivorWords ω k).card : ℕ) : ℝ) ≤
      ((survivorWords ω (k + (i.1 + 1))).card : ℝ) := by
    exact_mod_cast (card_survivorWords_add_bounds (Nat.one_le_of_lt i.2) ω k (i.1 + 1)).1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hb, Nat.cast_one, mul_comm] at hlo
  rwa [wordCountVec_apply, card_survivorWords_congr ω (show k + 1 + i.1 = k + (i.1 + 1) by omega)]
/-- Upper bound comparing `∑ i, wordCountVec ω k i` with the geometric sum of `b ^ j`. -/
theorem sum_wordCountVec_le_mul_sum_pow (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ∑ i : Fin m, wordCountVec ω k i ≤
      ((survivorWords ω k).card : ℝ) * ∑ j ∈ Finset.Icc 1 m, (b : ℝ) ^ j := by
  rw [← sum_fin_succ_eq_sum_Icc (fun j ↦ (b : ℝ) ^ j) m, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhi : ((survivorWords ω (k + (i.1 + 1))).card : ℝ) ≤
      ((b ^ (i.1 + 1) * (survivorWords ω k).card : ℕ) : ℝ) := by
    exact_mod_cast (card_survivorWords_add_bounds (Nat.one_le_of_lt i.2) ω k (i.1 + 1)).2
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm] at hhi
  rwa [wordCountVec_apply, card_survivorWords_congr ω (show k + 1 + i.1 = k + (i.1 + 1) by omega)]
/-- Two-sided geometric-sum bounds on `∑ i, wordCountVec ω k i` in terms of
`(survivorWords ω k).card`. -/
theorem sum_wordCountVec_geom_bounds (hb : 1 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ((survivorWords ω k).card : ℝ) * ∑ j ∈ Finset.Icc 1 m, ((b : ℝ) - 1) ^ j ≤
        ∑ i : Fin m, wordCountVec ω k i ∧
      ∑ i : Fin m, wordCountVec ω k i ≤
        ((survivorWords ω k).card : ℝ) * ∑ j ∈ Finset.Icc 1 m, (b : ℝ) ^ j :=
  ⟨mul_sum_sub_one_pow_le_sum_wordCountVec hb ω k, sum_wordCountVec_le_mul_sum_pow ω k⟩
/-- For `2 ≤ b` and `1 ≤ m`, `((survivorWords ω k).card : ℝ)` is bounded above by
`∑ i, wordCountVec ω k i`. -/
theorem card_survivorWords_le_sum_wordCountVec (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ((survivorWords ω k).card : ℝ) ≤ ∑ i : Fin m, wordCountVec ω k i := by
  have h1 : (survivorWords ω k).card ≤ (survivorWords ω (k + 1)).card :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < b - 1)).trans
      (card_survivorWords_succ_bounds hm ω k).1
  have hcast : ((survivorWords ω k).card : ℝ) ≤ wordCountVec ω k ⟨0, hm⟩ := by
    rw [wordCountVec_apply, Nat.add_zero]; exact_mod_cast h1
  exact hcast.trans (Finset.single_le_sum (fun i _ ↦ wordCountVec_nonneg ω k i)
    (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
/-- For `2 ≤ b`, `∑ i, wordCountVec ω k i` is bounded above by
`(b : ℝ) ^ (m + 1) * ((survivorWords ω k).card : ℝ)`. -/
theorem sum_wordCountVec_le_pow_mul_card_survivorWords (hb : 2 ≤ b)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ∑ i : Fin m, wordCountVec ω k i ≤ (b : ℝ) ^ (m + 1) * ((survivorWords ω k).card : ℝ) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hgeom : ∑ j ∈ Finset.Icc 1 m, (b : ℝ) ^ j ≤ (b : ℝ) ^ (m + 1) := by
    have hle1 : ∑ j ∈ Finset.Icc 1 m, (b : ℝ) ^ j ≤ ∑ j ∈ Finset.range (m + 1), (b : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hj).2]))
        fun _ _ _ ↦ pow_nonneg (by linarith) _
    have hmul : ((b : ℝ) - 1) * ∑ j ∈ Finset.range (m + 1), (b : ℝ) ^ j = (b : ℝ) ^ (m + 1) - 1 :=
      by rw [mul_comm, geom_sum_mul]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (b : ℝ) - 1)
      (Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + 1)) ↦
        pow_nonneg (by linarith : (0 : ℝ) ≤ b) j)
    linarith
  calc ∑ i : Fin m, wordCountVec ω k i
      ≤ ((survivorWords ω k).card : ℝ) * ∑ j ∈ Finset.Icc 1 m, (b : ℝ) ^ j :=
        sum_wordCountVec_le_mul_sum_pow ω k
    _ ≤ ((survivorWords ω k).card : ℝ) * (b : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)
    _ = (b : ℝ) ^ (m + 1) * ((survivorWords ω k).card : ℝ) := mul_comm _ _
/-- Two-sided comparison between `((survivorWords ω k).card : ℝ)` and
`∑ i, wordCountVec ω k i`. -/
theorem sum_wordCountVec_card_bounds (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ((survivorWords ω k).card : ℝ) ≤ ∑ i : Fin m, wordCountVec ω k i ∧
      ∑ i : Fin m, wordCountVec ω k i ≤ (b : ℝ) ^ (m + 1) * ((survivorWords ω k).card : ℝ) :=
  ⟨card_survivorWords_le_sum_wordCountVec hb hm ω k,
    sum_wordCountVec_le_pow_mul_card_survivorWords hb ω k⟩
/-- Monotonicity of `∑ i, wordCountVec ω k i` under an index shift by `r : ℕ` when `2 ≤ b`. -/
theorem sum_wordCountVec_le_add (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k r : ℕ) :
    ∑ i : Fin m, wordCountVec ω k i ≤ ∑ i : Fin m, wordCountVec ω (k + r) i := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (survivorWords ω (k + 1 + i.1)).card ≤ (survivorWords ω ((k + 1 + i.1) + r)).card :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < b - 1) r)).trans
      (card_survivorWords_add_bounds (Nat.one_le_of_lt i.2) ω (k + 1 + i.1) r).1
  rw [wordCountVec_apply, wordCountVec_apply,
    card_survivorWords_congr ω (show k + r + 1 + i.1 = (k + 1 + i.1) + r by omega)]
  exact_mod_cast h1
/-- Upper growth bound on `∑ i, wordCountVec ω (k + r) i` under an index shift by `r : ℕ`. -/
theorem sum_wordCountVec_add_le (ω : ℕ → Fin m → Fin b) (k r : ℕ) :
    ∑ i : Fin m, wordCountVec ω (k + r) i ≤ (b : ℝ) ^ r * ∑ i : Fin m, wordCountVec ω k i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2 := (card_survivorWords_add_bounds (Nat.one_le_of_lt i.2) ω (k + 1 + i.1) r).2
  rw [wordCountVec_apply, wordCountVec_apply,
    card_survivorWords_congr ω (show k + r + 1 + i.1 = (k + 1 + i.1) + r by omega)]
  exact_mod_cast h2
/-- Two-sided shift growth bounds on `∑ i, wordCountVec ω (k + r) i` for all `r : ℕ`. -/
theorem sum_wordCountVec_add_bounds (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k r : ℕ) :
    ∑ i : Fin m, wordCountVec ω k i ≤ ∑ i : Fin m, wordCountVec ω (k + r) i ∧
      ∑ i : Fin m, wordCountVec ω (k + r) i ≤ (b : ℝ) ^ r * ∑ i : Fin m, wordCountVec ω k i :=
  ⟨sum_wordCountVec_le_add hb ω k r, sum_wordCountVec_add_le ω k r⟩
/-- One-step shift growth bounds on `∑ i, wordCountVec ω (k + 1) i` for `2 ≤ b`. -/
theorem sum_wordCountVec_succ_bounds (hb : 2 ≤ b) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ∑ i : Fin m, wordCountVec ω k i ≤ ∑ i : Fin m, wordCountVec ω (k + 1) i ∧
      ∑ i : Fin m, wordCountVec ω (k + 1) i ≤ (b : ℝ) * ∑ i : Fin m, wordCountVec ω k i := by
  simpa [pow_one] using sum_wordCountVec_add_bounds hb ω k 1
private lemma wordCountVec_succ_eq_vecMul_of_last (hm : 1 ≤ m) {ω : ℕ → Fin m → Fin b} {k : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ}
    (hlt : ∀ (j : Fin m) (hj : (j : ℕ) + 1 < m),
      (wordCountVec ω k ᵥ* M) j = wordCountVec ω k ⟨(j : ℕ) + 1, hj⟩)
    (hlast : ((survivorWords ω ((k + 1) + m)).card : ℝ) =
      (wordCountVec ω k ᵥ* M) ⟨m - 1, by omega⟩) :
    wordCountVec ω (k + 1) = wordCountVec ω k ᵥ* M := by
  ext j
  have hjlt := j.isLt
  by_cases hj : (j : ℕ) + 1 < m
  · rw [hlt j hj, wordCountVec_apply, wordCountVec_apply,
      show (⟨(j : ℕ) + 1, hj⟩ : Fin m).1 = j.1 + 1 from rfl,
      card_survivorWords_congr ω (show k + 1 + 1 + j.1 = k + 1 + (j.1 + 1) by omega)]
  · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), wordCountVec_apply,
      show (⟨m - 1, by omega⟩ : Fin m).1 = m - 1 from rfl,
      card_survivorWords_congr ω (show k + 1 + 1 + (m - 1) = (k + 1) + m by omega), hlast]
/-- One-step companion-matrix evolution under `poMatrix b m` when `ω` is progressively overlapping
at position `k + 1`. -/
theorem wordCountVec_succ_eq_vecMul_poMatrix (hm : 1 ≤ m) {ω : ℕ → Fin m → Fin b} {k : ℕ}
    (hpo : IsProgressivelyOverlappingAt ω (k + 1)) :
    wordCountVec ω (k + 1) = wordCountVec ω k ᵥ* poMatrix b m := by
  have hb1 : 1 ≤ b := Nat.one_le_of_lt (ω 0 ⟨0, hm⟩).isLt
  refine wordCountVec_succ_eq_vecMul_of_last hm (vecMul_poMatrix_lt _) ?_
  rw [vecMul_poMatrix_last hm]
  have h1 : ((survivorWords ω ((k + 1) + m)).card : ℝ) =
      (((b - 1) * ∑ i ∈ Finset.range m, (survivorWords ω (k + 1 + i)).card : ℕ) : ℝ) := by
    exact_mod_cast card_survivorWords_add_eq_of_isProgressivelyOverlappingAt hm hpo
  rw [h1, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_one, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ((survivorWords ω (k + 1 + i)).card : ℝ)) m]
  rfl
/-- One-step companion-matrix evolution under `tdMatrix b m` when `2 ≤ m` and `ω` is totally
distinct at position `k + 1`. -/
theorem wordCountVec_succ_eq_vecMul_tdMatrix (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} {k : ℕ}
    (htd : IsTotallyDistinctAt ω (k + 1)) :
    wordCountVec ω (k + 1) = wordCountVec ω k ᵥ* tdMatrix b m := by
  refine wordCountVec_succ_eq_vecMul_of_last (by omega) (vecMul_tdMatrix_lt _) ?_
  rw [vecMul_tdMatrix_last hm, wordCountVec_apply, wordCountVec_apply,
    show (⟨m - 1, by omega⟩ : Fin m).1 = m - 1 from rfl,
    show (⟨0, by omega⟩ : Fin m).1 = 0 from rfl, Nat.add_zero,
    card_survivorWords_congr ω (show k + 1 + (m - 1) = k + m by omega)]
  have hcast : ((survivorWords ω ((k + 1) + m)).card : ℝ) + ((survivorWords ω (k + 1)).card : ℝ) =
      (b : ℝ) * ((survivorWords ω ((k + 1) + m - 1)).card : ℝ) := by
    exact_mod_cast card_survivorWords_add_eq_of_isTotallyDistinctAt (by omega : 1 ≤ m) htd
  rw [card_survivorWords_congr ω (show (k + 1) + m - 1 = k + m by omega)] at hcast
  linarith
/-- Multi-step companion-matrix evolution under `(poMatrix b m) ^ p` across a progressively
overlapping block `(k, k + p]`. -/
theorem wordCountVec_add_eq_vecMul_poMatrix_pow (hm : 1 ≤ m) {ω : ℕ → Fin m → Fin b} {k p : ℕ}
    (hpo : ∀ j : ℕ, k < j → j ≤ k + p → IsProgressivelyOverlappingAt ω j) :
    wordCountVec ω (k + p) = wordCountVec ω k ᵥ* (poMatrix b m) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc, wordCountVec_succ_eq_vecMul_poMatrix hm
        (hpo (k + p + 1) (by omega) (by omega)),
      ih (fun j hj1 hj2 ↦ hpo j hj1 (by omega)), pow_succ, Matrix.vecMul_vecMul]
/-- Multi-step companion-matrix evolution under `(tdMatrix b m) ^ q` across a totally distinct
block `(k, k + q]`. -/
theorem wordCountVec_add_eq_vecMul_tdMatrix_pow (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} {k q : ℕ}
    (htd : ∀ j : ℕ, k < j → j ≤ k + q → IsTotallyDistinctAt ω j) :
    wordCountVec ω (k + q) = wordCountVec ω k ᵥ* (tdMatrix b m) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, wordCountVec_succ_eq_vecMul_tdMatrix hm
        (htd (k + q + 1) (by omega) (by omega)),
      ih (fun j hj1 hj2 ↦ htd j hj1 (by omega)), pow_succ, Matrix.vecMul_vecMul]
end WordCountVec

/-! ### 2. Mixed-pattern recurrence, companion-matrix evolution, and Pisot growth -/

section MixedPattern

private lemma card_bounds_at_add_of_simplexCone_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {M : Matrix (Fin m) (Fin m) ℝ} {r C₁ : ℝ}
    (hr_pos : 0 < r) (hC₁ : 1 < C₁)
    (hM : ∀ v ∈ simplexCone b m, ∀ p : ℕ,
      C₁⁻¹ * r ^ p ≤ ∑ i : Fin m, (v ᵥ* M ^ p) i ∧ ∑ i : Fin m, (v ᵥ* M ^ p) i ≤ C₁ * r ^ p)
    {k₀ p : ℕ} (hevol : wordCountVec ω (k₀ + p) = wordCountVec ω k₀ ᵥ* M ^ p) :
    (C₁ * (b : ℝ) ^ (m + 1))⁻¹ * r ^ p ≤ ((survivorWords ω (k₀ + p)).card : ℝ) ∧
      ((survivorWords ω (k₀ + p)).card : ℝ) ≤ (C₁ * (b : ℝ) ^ (m + 1 + k₀)) * r ^ p := by
  have hb2 : 2 ≤ b := by omega
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  let S₀ : ℝ := ∑ i : Fin m, wordCountVec ω k₀ i
  have hS₀_pos : 0 < S₀ := sum_wordCountVec_pos hb2 hm ω k₀
  have hS₀_ge1 : 1 ≤ S₀ := by
    have hge : 1 ≤ (survivorWords ω k₀).card :=
      (Nat.one_le_pow k₀ (b - 1) (by omega)).trans (card_survivorWords_bounds hm ω k₀).1
    exact (by exact_mod_cast hge : (1 : ℝ) ≤ (survivorWords ω k₀).card).trans
      (card_survivorWords_le_sum_wordCountVec hb2 hm ω k₀)
  have hS₀_le : S₀ ≤ (b : ℝ) ^ (m + 1 + k₀) := by
    have hle : ((survivorWords ω k₀).card : ℝ) ≤ (b : ℝ) ^ k₀ := by
      exact_mod_cast (card_survivorWords_bounds hm ω k₀).2
    calc S₀ ≤ (b : ℝ) ^ (m + 1) * ((survivorWords ω k₀).card : ℝ) :=
          sum_wordCountVec_le_pow_mul_card_survivorWords hb2 ω k₀
      _ ≤ (b : ℝ) ^ (m + 1) * (b : ℝ) ^ k₀ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (by linarith) _)
      _ = (b : ℝ) ^ (m + 1 + k₀) := (pow_add (b : ℝ) (m + 1) k₀).symm
  let v₀ : Fin m → ℝ := fun i ↦ wordCountVec ω k₀ i / S₀
  have hMp := hM v₀ (wordCountVec_div_sum_mem_simplexCone hb2 hm ω k₀) p
  have hMp_nn : 0 ≤ ∑ i : Fin m, (v₀ ᵥ* M ^ p) i := le_trans (by positivity) hMp.1
  have hsum_eq : ∑ i : Fin m, wordCountVec ω (k₀ + p) i = S₀ * ∑ i : Fin m, (v₀ ᵥ* M ^ p) i := by
    have hw : wordCountVec ω k₀ = S₀ • v₀ := funext fun i ↦ by
      simp [v₀, mul_div_cancel₀ _ hS₀_pos.ne']
    rw [hevol, hw, Matrix.smul_vecMul]; simp [Finset.mul_sum]
  have hcard := sum_wordCountVec_card_bounds hb2 hm ω (k₀ + p)
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < C₁ * (b : ℝ) ^ (m + 1))]
    calc r ^ p ≤ C₁ * ∑ i : Fin m, (v₀ ᵥ* M ^ p) i :=
          (inv_mul_le_iff₀ (zero_lt_one.trans hC₁)).mp hMp.1
      _ = 1 * (C₁ * ∑ i : Fin m, (v₀ ᵥ* M ^ p) i) := (one_mul _).symm
      _ ≤ S₀ * (C₁ * ∑ i : Fin m, (v₀ ᵥ* M ^ p) i) :=
          mul_le_mul_of_nonneg_right hS₀_ge1 (mul_nonneg (zero_lt_one.trans hC₁).le hMp_nn)
      _ = C₁ * ∑ i : Fin m, wordCountVec ω (k₀ + p) i := by rw [hsum_eq]; ring
      _ ≤ C₁ * ((b : ℝ) ^ (m + 1) * ((survivorWords ω (k₀ + p)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard.2 (by linarith)
      _ = C₁ * (b : ℝ) ^ (m + 1) * ((survivorWords ω (k₀ + p)).card : ℝ) := by ring
  · calc ((survivorWords ω (k₀ + p)).card : ℝ) ≤ ∑ i : Fin m, wordCountVec ω (k₀ + p) i := hcard.1
      _ = S₀ * ∑ i : Fin m, (v₀ ᵥ* M ^ p) i := hsum_eq
      _ ≤ (b : ℝ) ^ (m + 1 + k₀) * (C₁ * r ^ p) :=
          mul_le_mul hS₀_le hMp.2 hMp_nn (by positivity)
      _ = C₁ * (b : ℝ) ^ (m + 1 + k₀) * r ^ p := by ring

private lemma exists_card_bounds_of_vecMul_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} {M : Matrix (Fin m) (Fin m) ℝ} {r C₁ : ℝ}
    (hr1 : 1 < r) (hrb : r < b) (hC₁ : 1 < C₁)
    (hM : ∀ v ∈ simplexCone b m, ∀ n : ℕ,
      C₁⁻¹ * r ^ n ≤ ∑ i : Fin m, (v ᵥ* M ^ n) i ∧ ∑ i : Fin m, (v ᵥ* M ^ n) i ≤ C₁ * r ^ n)
    (k₀ : ℕ) (hevol : ∀ n : ℕ, wordCountVec ω (k₀ + n) = wordCountVec ω k₀ ᵥ* M ^ n) :
    ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ,
      C⁻¹ * r ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C * r ^ k := by
  have hm1 : 1 ≤ m := by omega
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let C : ℝ := C₁ * (b : ℝ) ^ (m + 1 + k₀)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by linarith : 1 < C₁ * 1)
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith))
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt1
  refine ⟨C, hC_gt1, fun k ↦ ?_⟩
  by_cases hkk₀ : k₀ ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkk₀
    have hbnd := card_bounds_at_add_of_simplexCone_pow hb hm1 hr_pos hC₁ hM (hevol n)
    constructor
    · rw [inv_mul_le_iff₀ hC_pos]
      have hlo := (inv_mul_le_iff₀ (by positivity : 0 < C₁ * (b : ℝ) ^ (m + 1))).mp hbnd.1
      calc r ^ (k₀ + n) = r ^ k₀ * r ^ n := pow_add r k₀ n
        _ ≤ (b : ℝ) ^ k₀ * (C₁ * (b : ℝ) ^ (m + 1) * ((survivorWords ω (k₀ + n)).card : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ hr_pos.le hrb.le k₀) hlo
              (pow_nonneg hr_pos.le _) (by positivity)
        _ = C * ((survivorWords ω (k₀ + n)).card : ℝ) := by dsimp [C]; rw [pow_add]; ring
    · exact hbnd.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr1.le (Nat.le_add_left n k₀)) hC_pos.le)
  · have hcard_ge1 : (1 : ℝ) ≤ ((survivorWords ω k).card : ℝ) := by
      exact_mod_cast
        (Nat.one_le_pow k (b - 1) (by omega)).trans (card_survivorWords_bounds hm1 ω k).1
    have hcard_le : ((survivorWords ω k).card : ℝ) ≤ (b : ℝ) ^ k := by
      exact_mod_cast (card_survivorWords_bounds hm1 ω k).2
    have hbk_le : (b : ℝ) ^ k ≤ C :=
      (pow_le_pow_right₀ (by linarith) (by omega : k ≤ m + 1 + k₀)).trans
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hC₁.le (by positivity)))
    refine ⟨(inv_mul_le_iff₀ hC_pos).mpr ?_, ?_⟩
    · calc r ^ k ≤ (b : ℝ) ^ k := pow_le_pow_left₀ hr_pos.le hrb.le k
        _ ≤ C * 1 := by linarith
        _ ≤ C * ((survivorWords ω k).card : ℝ) := mul_le_mul_of_nonneg_left hcard_ge1 hC_pos.le
    · calc ((survivorWords ω k).card : ℝ) ≤ (b : ℝ) ^ k := hcard_le
        _ ≤ C * 1 := by linarith
        _ ≤ C * r ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1.le) hC_pos.le

variable {b m : ℕ}
/-- Mixed overlap-distinctness pattern at position `k`: for every `1 ≤ j ≤ min k (m - 2)` the
length-`(m - j)` prefix of `ω k` differs from the length-`(m - j)` suffix of `ω (k - j)`, while for
`1 ≤ m` and `m - 1 ≤ k` the initial digit of `ω k` equals the final digit of `ω (k - (m - 1))`. -/
def IsMixedPatternAt (ω : ℕ → Fin m → Fin b) (k : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 2) →
    ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩) ∧
  ∀ hm : 1 ≤ m, m - 1 ≤ k → ω k ⟨0, hm⟩ = ω (k - (m - 1)) ⟨m - 1, by omega⟩
theorem isMixedPatternAt_def (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsMixedPatternAt ω k =
      ((∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 2) →
          ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩) ∧
        ∀ hm : 1 ≤ m, m - 1 ≤ k → ω k ⟨0, hm⟩ = ω (k - (m - 1)) ⟨m - 1, by omega⟩) := rfl
@[simp, grind =]
theorem isMixedPatternAt_iff (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsMixedPatternAt ω k ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 2) →
        ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩) ∧
      ∀ hm : 1 ≤ m, m - 1 ≤ k → ω k ⟨0, hm⟩ = ω (k - (m - 1)) ⟨m - 1, by omega⟩ := Iff.rfl
/-- `ω` satisfies the mixed overlap-distinctness pattern if `IsMixedPatternAt ω k` holds for every
`k ≥ m - 1`. -/
def IsMixedPattern (ω : ℕ → Fin m → Fin b) : Prop :=
  ∀ k : ℕ, m - 1 ≤ k → IsMixedPatternAt ω k
theorem isMixedPattern_def (ω : ℕ → Fin m → Fin b) :
    IsMixedPattern ω = (∀ k : ℕ, m - 1 ≤ k → IsMixedPatternAt ω k) := rfl
@[simp, grind =]
theorem isMixedPattern_iff (ω : ℕ → Fin m → Fin b) :
    IsMixedPattern ω ↔ ∀ k : ℕ, m - 1 ≤ k → IsMixedPatternAt ω k := Iff.rfl
/-- Non-vacuity witness: for `3 ≤ b` and `3 ≤ m`, there exists a sequence `ω` satisfying
`IsMixedPattern ω`. -/
theorem exists_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, IsMixedPattern ω := by
  let ω : ℕ → Fin m → Fin b := fun _ p ↦
    if p.1 = 0 ∨ p.1 = m - 1 then ⟨0, by omega⟩ else ⟨2, hb⟩
  refine ⟨ω, fun k _ ↦ ⟨fun j hj1 hj2 ↦ ⟨0, by omega, ?_⟩, fun _ _ ↦ by simp [ω]⟩⟩
  have hjm : j ≤ m - 2 := le_trans hj2 (min_le_right _ _)
  simp only [ω, true_or, ↓reduceIte, Nat.add_zero, show ¬ (j = 0 ∨ j = m - 1) by omega]
  intro h; have hv := congrArg Fin.val h; simp at hv
/-- Non-tautology witness: for `3 ≤ b` and `3 ≤ m`, there exists a sequence `ω` violating
`IsMixedPattern ω`. -/
theorem exists_not_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, ¬ IsMixedPattern ω :=
  ⟨fun _ _ ↦ ⟨2, hb⟩, fun h ↦
    ((h (m - 1) le_rfl).1 1 le_rfl (by omega)).choose_spec.choose_spec rfl⟩

private lemma mixedPattern_oneStep_card {b m : ℕ} (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (hk : m - 1 ≤ k) :
    let a₀ : Fin b := ω (k - (m - 1)) ⟨m - 1, by omega⟩
    let S₁ : Finset (Fin k → Fin b) :=
      (survivorWords ω k).filter fun c ↦ wordAppend c (fun _ : Fin 1 ↦ a₀) ∈ survivorWords ω (k + 1)
    (survivorWords ω (k + 1)).card = (b - 1) * (survivorWords ω k).card + S₁.card := by
  classical
  intro a₀ S₁
  rw [card_survivorWords_add_eq_sum_ext ω k 1]
  have hext : ∀ c ∈ survivorWords ω k, (survivorWordsExt ω c 1).card =
      (b - 1) + if wordAppend c (fun _ : Fin 1 ↦ a₀) ∈ survivorWords ω (k + 1) then 1 else 0 := by
    intro c hc
    let f₀ : Fin 1 → Fin b := fun _ ↦ a₀
    have herase_sub : (Finset.univ : Finset (Fin 1 → Fin b)).erase f₀ ⊆
        survivorWordsExt ω c 1 := by
      intro d hd; rw [Finset.mem_erase] at hd
      rw [mem_survivorWordsExt_iff, mem_survivorWords_iff]; intro n hn
      by_cases hnk : n + m ≤ k
      · rw [wordSubword_wordAppend_left c d hnk]; exact (mem_survivorWords_iff ω c).mp hc n hnk
      · obtain rfl : n = k - (m - 1) := by omega
        intro heq; apply hd.1; funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
        have hv := congr_fun heq ⟨m - 1, by omega⟩; simp only [wordSubword_apply] at hv
        exact (congrArg d (Subsingleton.elim 0 _)).trans
          ((wordAppend_apply_ge c d (by omega : k ≤ k - (m - 1) + (m - 1)) (by omega)).symm.trans
            hv)
    by_cases hmem : wordAppend c f₀ ∈ survivorWords ω (k + 1)
    · have huniv : survivorWordsExt ω c 1 = Finset.univ := by
        ext d; simp only [Finset.mem_univ, iff_true]
        by_cases hdf : d = f₀
        · subst hdf; exact (mem_survivorWordsExt_iff ω c f₀).mpr hmem
        · exact herase_sub (Finset.mem_erase.mpr ⟨hdf, Finset.mem_univ d⟩)
      have hb1 : 1 ≤ b := Nat.one_le_of_lt a₀.isLt
      rw [huniv, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, pow_one, f₀, hmem, ↓reduceIte]; omega
    · have heq_er : survivorWordsExt ω c 1 = Finset.univ.erase f₀ :=
        Finset.Subset.antisymm (fun d hd ↦ Finset.mem_erase.mpr
          ⟨by rintro rfl; exact hmem ((mem_survivorWordsExt_iff ω c f₀).mp hd),
            Finset.mem_univ d⟩) herase_sub
      rw [heq_er, Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ]
      simp [f₀, hmem]
  rw [Finset.sum_congr rfl hext, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_comm, Finset.card_filter]

private lemma mixedPattern_allExt_card {b m : ℕ} (hm : 3 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (Finset.univ.filter fun w : Fin (k + m) → Fin b ↦
        wordSubword w 0 (k + (m - 1)) (by omega) ∈ survivorWords ω (k + (m - 1))).card =
      b * (survivorWords ω (k + m - 1)).card := by
  classical
  rw [show k + m - 1 = k + (m - 1) by omega, mul_comm,
    ← show (survivorWords ω (k + (m - 1)) ×ˢ (Finset.univ : Finset (Fin 1 → Fin b))).card =
        (survivorWords ω (k + (m - 1))).card * b by simp]
  symm; refine Finset.card_bij (fun p _ i ↦ wordAppend p.1 p.2 ⟨i.1, by omega⟩) ?_ ?_ ?_
  · rintro ⟨d, e⟩ hp; rw [Finset.mem_product] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    convert hp.1 using 1; funext i; simp [wordSubword_apply, wordAppend_apply_lt d e i.2]
  · rintro ⟨d₁, e₁⟩ _ ⟨d₂, e₂⟩ _ h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simpa [wordAppend_apply_lt _ _ i.2] using congr_fun h ⟨i.1, by omega⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      simpa [wordAppend_apply_ge d₁ e₁ (le_rfl : k + (m - 1) ≤ k + (m - 1)) (by omega),
        wordAppend_apply_ge d₂ e₂ (le_rfl : k + (m - 1) ≤ k + (m - 1)) (by omega)] using
        congr_fun h ⟨k + (m - 1), by omega⟩
  · intro w hw; rw [Finset.mem_filter] at hw
    refine ⟨(wordSubword w 0 (k + (m - 1)) (by omega), fun _ ↦ w ⟨k + (m - 1), by omega⟩),
      Finset.mem_product.mpr ⟨hw.2, Finset.mem_univ _⟩, funext fun i ↦ ?_⟩
    by_cases hi : i.1 < k + (m - 1)
    · simpa using wordAppend_apply_lt (wordSubword w 0 (k + (m - 1)) (by omega))
        (fun _ : Fin 1 ↦ w ⟨k + (m - 1), by omega⟩) hi
    · rw [wordAppend_apply_ge (wordSubword w 0 (k + (m - 1)) (by omega))
          (fun _ : Fin 1 ↦ w ⟨k + (m - 1), by omega⟩) (by omega) (by omega)]
      exact congrArg w (Fin.ext (by simp; omega))

/-- Exact natural-number four-term recurrence for `(survivorWords ω (k + m)).card` when `3 ≤ m`,
`m - 1 ≤ k`, and `IsMixedPatternAt ω k`. -/
theorem card_survivorWords_add_eq_of_isMixedPatternAt_nat (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (hk : m - 1 ≤ k) (hmix : IsMixedPatternAt ω k) :
    (survivorWords ω (k + m)).card + (survivorWords ω (k + 1)).card =
      b * (survivorWords ω (k + m - 1)).card + (b - 1) * (survivorWords ω k).card := by
  classical
  have hm1 : 1 ≤ m := by omega
  let a₀ : Fin b := ω (k - (m - 1)) ⟨m - 1, by omega⟩
  have ha₀_eq : ω k ⟨0, hm1⟩ = a₀ := hmix.2 hm1 hk
  let S₁ : Finset (Fin k → Fin b) :=
    (survivorWords ω k).filter fun c ↦ wordAppend c (fun _ : Fin 1 ↦ a₀) ∈ survivorWords ω (k + 1)
  have hstep1 : (survivorWords ω (k + 1)).card = (b - 1) * (survivorWords ω k).card + S₁.card :=
    mixedPattern_oneStep_card hm hk
  let u₀ : Fin (m - 1) → Fin b := wordSubword (ω k) 0 (m - 1) (by omega)
  let S₂ : Finset (Fin k → Fin b) :=
    (survivorWords ω k).filter fun c ↦ wordAppend c u₀ ∈ survivorWords ω (k + (m - 1))
  have hS_eq : S₁ = S₂ := by
    ext c; simp only [S₁, S₂, Finset.mem_filter, ← ha₀_eq]
    refine ⟨fun ⟨hc, h1⟩ ↦ ⟨hc, (mem_survivorWords_iff ω _).mpr fun n hn ↦ ?_⟩,
      fun ⟨hc, h2⟩ ↦ ⟨hc, ?_⟩⟩
    · by_cases hnk1 : n + m ≤ k + 1
      · rw [show wordSubword (wordAppend c u₀) n m hn =
            wordSubword (wordAppend c (fun _ : Fin 1 ↦ ω k ⟨0, hm1⟩)) n m hnk1 from
              funext fun i ↦ by
          simp only [wordSubword_apply]
          by_cases hik : n + i.1 < k
          · rw [wordAppend_apply_lt _ _ hik, wordAppend_apply_lt _ _ hik]
          · rw [wordAppend_apply_ge _ _ (by omega) (by omega),
              wordAppend_apply_ge _ _ (by omega) (by omega)]
            simp [u₀, wordSubword_apply, show n + i.1 - k = 0 by omega]]
        exact (mem_survivorWords_iff ω _).mp h1 n hnk1
      · obtain ⟨i, hi, hne⟩ := hmix.1 (k - n) (by omega) (by omega)
        intro heq; have hv := congr_fun heq ⟨(k - n) + i, by omega⟩
        simp only [wordSubword_apply] at hv
        have happ := wordAppend_apply_ge c u₀ (by omega : k ≤ n + ((k - n) + i)) (by omega)
        simp only [u₀, wordSubword_apply, Nat.zero_add,
          show n + ((k - n) + i) - k = i by omega] at happ
        rw [show k - (k - n) = n by omega] at hne; exact hne (happ.symm.trans hv)
    · convert wordSubword_mem_survivorWords h2 (by omega : k + 1 ≤ k + (m - 1)) using 1
      funext i; have hilt := i.isLt
      by_cases hik : i.1 < k
      · simp [wordSubword_apply, wordAppend_apply_lt _ _ hik]
      · rw [show i = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega), wordSubword_apply]
        simp only [Nat.zero_add,
          wordAppend_apply_ge c (fun _ : Fin 1 ↦ ω k ⟨0, hm1⟩) le_rfl (by omega : k < k + 1),
          wordAppend_apply_ge c u₀ le_rfl (by omega : k < k + (m - 1)), u₀, wordSubword_apply,
          Nat.sub_self]
  let AllExt : Finset (Fin (k + m) → Fin b) := Finset.univ.filter fun w ↦
    wordSubword w 0 (k + (m - 1)) (by omega) ∈ survivorWords ω (k + (m - 1))
  have hAll_card : AllExt.card = b * (survivorWords ω (k + m - 1)).card :=
    mixedPattern_allExt_card hm ω k
  let Bad : Finset (Fin (k + m) → Fin b) := S₂.image fun c ↦ wordAppend c (ω k)
  have hdisj : Disjoint (survivorWords ω (k + m)) Bad := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [Finset.mem_image] at hw₂
    obtain ⟨c, _, rfl⟩ := hw₂
    exact (mem_survivorWords_iff ω _).mp hw₁ k le_rfl (funext fun j ↦ by
      rw [wordSubword_apply, wordAppend_apply_ge c (ω k) (by omega) (by omega)]
      exact congrArg (ω k) (Fin.ext (by simp)))
  have hunion : survivorWords ω (k + m) ∪ Bad = AllExt := by
    ext w; simp only [Finset.mem_union, AllExt, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro (hw | hw)
      · exact wordSubword_mem_survivorWords hw (by omega)
      · rw [Finset.mem_image] at hw; obtain ⟨c, hc, rfl⟩ := hw
        simp only [S₂, Finset.mem_filter] at hc; convert hc.2 using 1
        funext i; have hilt := i.isLt
        by_cases hik : i.1 < k
        · simp [wordSubword_apply, wordAppend_apply_lt _ _ hik]
        · rw [wordSubword_apply]; simp only [Nat.zero_add,
            wordAppend_apply_ge c (ω k) (by omega) (by omega : i.1 < k + m),
            wordAppend_apply_ge c u₀ (by omega) hilt, u₀, wordSubword_apply]
    · by_cases hsurv : w ∈ survivorWords ω (k + m)
      · exact Or.inl hsurv
      · refine Or.inr ?_
        obtain ⟨n, hn, hwn⟩ : ∃ n, ∃ h : n + m ≤ k + m, wordSubword w n m h = ω n := by
          by_contra! hall; exact hsurv ((mem_survivorWords_iff ω w).mpr hall)
        have hnk : n = k := by
          by_contra hne; have hnm : n + m ≤ k + (m - 1) := by omega
          have hsub := (mem_survivorWords_iff ω _).mp hw n hnm
          rw [wordSubword_wordSubword w (by omega) hnm] at hsub; exact hsub hwn
        subst hnk; rw [Finset.mem_image]
        let c : Fin n → Fin b := wordSubword w 0 n (by omega)
        have hc_surv : c ∈ survivorWords ω n := by
          have := wordSubword_mem_survivorWords hw (by omega : n ≤ n + (m - 1))
          rwa [wordSubword_wordSubword w (by omega) (by omega)] at this
        refine ⟨c, Finset.mem_filter.mpr ⟨hc_surv, ?_⟩, funext fun i ↦ ?_⟩
        · convert hw using 1; funext i
          by_cases hi : i.1 < n
          · simp [c, wordSubword_apply, wordAppend_apply_lt _ _ hi]
          · rw [wordAppend_apply_ge c u₀ (by omega) i.2, wordSubword_apply]
            simp only [u₀, wordSubword_apply, Nat.zero_add, ← hwn]
            exact congrArg w (Fin.ext (by simp; omega))
        · by_cases hi : i.1 < n
          · simpa [c] using wordAppend_apply_lt c (ω n) hi
          · rw [wordAppend_apply_ge c (ω n) (by omega) i.2, ← hwn]
            exact congrArg w (Fin.ext (by simp; omega))
  have hstep2 : (survivorWords ω (k + m)).card + S₂.card =
      b * (survivorWords ω (k + m - 1)).card := by
    rw [← hAll_card, ← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ fun _ _ h ↦ (wordAppend_eq_iff.mp h).1]
  rw [hS_eq] at hstep1; omega

/-- Exact real four-term recurrence for `((survivorWords ω (k + m)).card : ℝ)` when `3 ≤ m`,
`m - 1 ≤ k`, and `IsMixedPatternAt ω k`. -/
theorem card_survivorWords_add_eq_of_isMixedPatternAt (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (hk : m - 1 ≤ k) (hmix : IsMixedPatternAt ω k) :
    ((survivorWords ω (k + m)).card : ℝ) =
      (b : ℝ) * ((survivorWords ω (k + m - 1)).card : ℝ) -
        ((survivorWords ω (k + 1)).card : ℝ) +
        ((b : ℝ) - 1) * ((survivorWords ω k).card : ℝ) := by
  have hb1 : 1 ≤ b := Nat.one_le_of_lt (ω 0 ⟨0, by omega⟩).isLt
  have hcast : ((survivorWords ω (k + m)).card : ℝ) + ((survivorWords ω (k + 1)).card : ℝ) =
      (b : ℝ) * ((survivorWords ω (k + m - 1)).card : ℝ) +
        ((b - 1 : ℕ) : ℝ) * ((survivorWords ω k).card : ℝ) := by
    exact_mod_cast card_survivorWords_add_eq_of_isMixedPatternAt_nat hm hk hmix
  rw [Nat.cast_sub hb1, Nat.cast_one] at hcast; linarith

/-- One-step companion-matrix evolution under `mixMatrix b m` when `3 ≤ m`, `m - 1 ≤ k + 1`, and
`IsMixedPatternAt ω (k + 1)`. -/
theorem wordCountVec_succ_eq_vecMul_mixMatrix (hm : 3 ≤ m) {ω : ℕ → Fin m → Fin b} {k : ℕ}
    (hk : m - 1 ≤ k + 1) (hmix : IsMixedPatternAt ω (k + 1)) :
    wordCountVec ω (k + 1) = wordCountVec ω k ᵥ* mixMatrix b m := by
  refine wordCountVec_succ_eq_vecMul_of_last (by omega) (vecMul_mixMatrix_lt _) ?_
  rw [vecMul_mixMatrix_last hm, wordCountVec_apply, wordCountVec_apply, wordCountVec_apply,
    show (⟨m - 1, by omega⟩ : Fin m).1 = m - 1 from rfl,
    show (⟨0, by omega⟩ : Fin m).1 = 0 from rfl,
    show (⟨1, by omega⟩ : Fin m).1 = 1 from rfl, Nat.add_zero,
    card_survivorWords_congr ω (show k + 1 + (m - 1) = k + m by omega)]
  have hrec := card_survivorWords_add_eq_of_isMixedPatternAt hm hk hmix
  rw [card_survivorWords_congr ω (show (k + 1) + m - 1 = k + m by omega)] at hrec; linarith

/-- Multi-step companion-matrix evolution under `(mixMatrix b m) ^ p` across a mixed-pattern
block `(k, k + p]`. -/
theorem wordCountVec_add_eq_vecMul_mixMatrix_pow (hm : 3 ≤ m) {ω : ℕ → Fin m → Fin b} {k p : ℕ}
    (hmix : ∀ j : ℕ, k < j → j ≤ k + p → m - 1 ≤ j ∧ IsMixedPatternAt ω j) :
    wordCountVec ω (k + p) = wordCountVec ω k ᵥ* (mixMatrix b m) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hstep := hmix (k + p + 1) (by omega) (by omega)
    rw [← Nat.add_assoc, wordCountVec_succ_eq_vecMul_mixMatrix hm hstep.1 hstep.2,
      ih (fun j hj1 hj2 ↦ hmix j hj1 (by omega)), pow_succ, Matrix.vecMul_vecMul]

/-- Two-sided exponential Pisot growth bounds for `((survivorWords ω k).card : ℝ)` when `3 ≤ b`,
`3 ≤ m`, and `IsMixedPattern ω`. -/
theorem exists_card_survivorWords_bounds_of_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hmix : IsMixedPattern ω) :
    ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ,
      C⁻¹ * (mixRoot b m) ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C * (mixRoot b m) ^ k := by
  rw [isMixedPattern_def] at hmix
  obtain ⟨C₁, hC₁, hpow⟩ := exists_bound_mixMatrix_pow hb hm
  exact exists_card_bounds_of_vecMul_pow hb (by omega) (one_lt_mixRoot hb hm) (mixRoot_lt hb hm)
    hC₁ hpow (m - 2) fun n ↦
      wordCountVec_add_eq_vecMul_mixMatrix_pow hm fun j hj1 _ ↦ ⟨by omega, hmix j (by omega)⟩

end MixedPattern

/-! ### 3. Finite-horizon, global, and eventual PO/TD word-count bounds -/

section OverlapGrowthBounds

private lemma card_bounds_upto_of_vecMul_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} {M : Matrix (Fin m) (Fin m) ℝ} {r C₁ : ℝ}
    (hr1 : 1 < r) (hrb : r < b) (hC₁ : 1 < C₁)
    (hM : ∀ v ∈ simplexCone b m, ∀ p : ℕ,
      C₁⁻¹ * r ^ p ≤ ∑ i : Fin m, (v ᵥ* M ^ p) i ∧ ∑ i : Fin m, (v ᵥ* M ^ p) i ≤ C₁ * r ^ p)
    {n : ℕ} (hevol : ∀ p : ℕ, p ≤ n → wordCountVec ω p = wordCountVec ω 0 ᵥ* M ^ p)
    {k : ℕ} (hk : k ≤ n + m) :
    (C₁ * (b : ℝ) ^ (2 * m + 1))⁻¹ * r ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
      ((survivorWords ω k).card : ℝ) ≤ (C₁ * (b : ℝ) ^ (2 * m + 1)) * r ^ k := by
  have hm1 : 1 ≤ m := by omega
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hp_bnd : ∀ p : ℕ, p ≤ n →
      (C₁ * (b : ℝ) ^ (m + 1))⁻¹ * r ^ p ≤ ((survivorWords ω p).card : ℝ) ∧
        ((survivorWords ω p).card : ℝ) ≤ (C₁ * (b : ℝ) ^ (m + 1)) * r ^ p := fun p hp ↦ by
    have hb0 := card_bounds_at_add_of_simplexCone_pow hb hm1 hr_pos hC₁ hM (k₀ := 0) (p := p)
      (by simpa using hevol p hp)
    rwa [card_survivorWords_congr ω (Nat.zero_add p), Nat.add_zero] at hb0
  let C₂ : ℝ := C₁ * (b : ℝ) ^ (2 * m + 1)
  have hC₂_pos : 0 < C₂ := by positivity
  by_cases hkn : k ≤ n
  · have hbk := hp_bnd k hkn
    have hC_le : C₁ * (b : ℝ) ^ (m + 1) ≤ C₂ := by
      calc C₁ * (b : ℝ) ^ (m + 1) = C₁ * (b : ℝ) ^ (m + 1) * 1 := (mul_one _).symm
        _ ≤ C₁ * (b : ℝ) ^ (m + 1) * (b : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = C₂ := by dsimp [C₂]; rw [mul_assoc, ← pow_add]; ring_nf
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hC_le)
        (pow_nonneg hr_pos.le k)).trans hbk.1,
      hbk.2.trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hr_pos.le k))⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ k)
    have hbn := hp_bnd n le_rfl
    have hadd := card_survivorWords_add_bounds hm1 ω n d
    have hnd_ge : ((survivorWords ω n).card : ℝ) ≤ ((survivorWords ω (n + d)).card : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ (pow_pos (by omega) d)).trans hadd.1
    have hnd_le : ((survivorWords ω (n + d)).card : ℝ) ≤
        (b : ℝ) ^ d * ((survivorWords ω n).card : ℝ) := by exact_mod_cast hadd.2
    have hbd_le : (b : ℝ) ^ d ≤ (b : ℝ) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
    constructor
    · rw [inv_mul_le_iff₀ hC₂_pos]
      have hlo_n := (inv_mul_le_iff₀ (by positivity)).mp hbn.1
      calc r ^ (n + d) = r ^ d * r ^ n := by rw [pow_add, mul_comm]
        _ ≤ (b : ℝ) ^ m * (C₁ * (b : ℝ) ^ (m + 1) * ((survivorWords ω n).card : ℝ)) :=
            mul_le_mul ((pow_le_pow_left₀ hr_pos.le hrb.le d).trans hbd_le) hlo_n
              (pow_nonneg hr_pos.le _) (by positivity)
        _ ≤ (b : ℝ) ^ m * (C₁ * (b : ℝ) ^ (m + 1) * ((survivorWords ω (n + d)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnd_ge (by positivity)) (by positivity)
        _ = C₂ * ((survivorWords ω (n + d)).card : ℝ) := by
            dsimp [C₂]; rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
    · calc ((survivorWords ω (n + d)).card : ℝ)
          ≤ (b : ℝ) ^ d * ((survivorWords ω n).card : ℝ) := hnd_le
        _ ≤ (b : ℝ) ^ m * (C₁ * (b : ℝ) ^ (m + 1) * r ^ n) :=
            mul_le_mul hbd_le hbn.2 (Nat.cast_nonneg _) (by positivity)
        _ = C₂ * r ^ n := by dsimp [C₂]; rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
        _ ≤ C₂ * r ^ (n + d) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hr1.le (Nat.le_add_right n d)) hC₂_pos.le

/-- Finite-horizon Pisot word-count bounds: for `3 ≤ b` and `2 ≤ m`, there exists `C₂ > 1`
depending only on `b` and `m` such that for every `n : ℕ`, progressive overlap on `[1, n]` gives
two-sided `(poRoot b m) ^ k` bounds for all `k ≤ n + m`, and total distinctness on `[1, n]` gives
two-sided `(tdRoot b m) ^ k` bounds for all `k ≤ n + m`. -/
theorem exists_card_survivorWords_bounds_po_td_upto {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₂ : ℝ, 1 < C₂ ∧ ∀ n : ℕ,
      (∀ ζ : ℕ → Fin m → Fin b,
        (∀ k : ℕ, 1 ≤ k → k ≤ n → IsProgressivelyOverlappingAt ζ k) →
        ∀ k : ℕ, k ≤ n + m →
          C₂⁻¹ * (poRoot b m) ^ k ≤ ((survivorWords ζ k).card : ℝ) ∧
            ((survivorWords ζ k).card : ℝ) ≤ C₂ * (poRoot b m) ^ k) ∧
      (∀ ξ : ℕ → Fin m → Fin b,
        (∀ k : ℕ, 1 ≤ k → k ≤ n → IsTotallyDistinctAt ξ k) →
        ∀ k : ℕ, k ≤ n + m →
          C₂⁻¹ * (tdRoot b m) ^ k ≤ ((survivorWords ξ k).card : ℝ) ∧
            ((survivorWords ξ k).card : ℝ) ≤ C₂ * (tdRoot b m) ^ k) := by
  obtain ⟨C₁, hC₁, hpow⟩ := exists_bound_simplexCone_pow hb hm
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hC₂_gt1 : 1 < C₁ * (b : ℝ) ^ (2 * m + 1) := lt_of_lt_of_le (by linarith : 1 < C₁ * 1)
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith))
  refine ⟨C₁ * (b : ℝ) ^ (2 * m + 1), hC₂_gt1, fun n ↦ ⟨fun ζ hζ k hk ↦ ?_, fun ξ hξ k hk ↦ ?_⟩⟩
  · exact card_bounds_upto_of_vecMul_pow hb hm (one_lt_poRoot hb hm) (poRoot_lt hb hm) hC₁
      (fun v hv p ↦ ⟨(hpow v hv p).1, (hpow v hv p).2.1⟩)
      (fun p hp ↦ by
        simpa using wordCountVec_add_eq_vecMul_poMatrix_pow (by omega) (k := 0) (p := p)
          fun j hj1 hj2 ↦ hζ j (by omega) (by omega)) hk
  · exact card_bounds_upto_of_vecMul_pow hb hm (one_lt_tdRoot hb hm) (tdRoot_lt hb hm) hC₁
      (fun v hv p ↦ ⟨(hpow v hv p).2.2.1, (hpow v hv p).2.2.2⟩)
      (fun p hp ↦ by
        simpa using wordCountVec_add_eq_vecMul_tdMatrix_pow hm (k := 0) (q := p)
          fun j hj1 hj2 ↦ hξ j (by omega) (by omega)) hk
/-- Uniform two-sided Pisot word-count bounds for every progressively overlapping sequence `ζ` and
every totally distinct sequence `ξ` when `3 ≤ b` and `2 ≤ m`. -/
theorem exists_card_survivorWords_bounds_po_td {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₂ : ℝ, 1 < C₂ ∧
      (∀ ζ : ℕ → Fin m → Fin b, IsProgressivelyOverlapping ζ →
        ∀ k : ℕ,
          C₂⁻¹ * (poRoot b m) ^ k ≤ ((survivorWords ζ k).card : ℝ) ∧
            ((survivorWords ζ k).card : ℝ) ≤ C₂ * (poRoot b m) ^ k) ∧
      (∀ ξ : ℕ → Fin m → Fin b, IsTotallyDistinct ξ →
        ∀ k : ℕ,
          C₂⁻¹ * (tdRoot b m) ^ k ≤ ((survivorWords ξ k).card : ℝ) ∧
            ((survivorWords ξ k).card : ℝ) ≤ C₂ * (tdRoot b m) ^ k) := by
  obtain ⟨C₂, hC₂, hupto⟩ := exists_card_survivorWords_bounds_po_td_upto hb hm
  refine ⟨C₂, hC₂, fun ζ hζ k ↦ ?_, fun ξ hξ k ↦ ?_⟩
  · rw [isProgressivelyOverlapping_def] at hζ
    exact (hupto k).1 ζ (fun j _ _ ↦ hζ j) k (Nat.le_add_right k m)
  · rw [isTotallyDistinct_def] at hξ
    exact (hupto k).2 ξ (fun j _ _ ↦ hξ j) k (Nat.le_add_right k m)
/-- Eventual progressive overlap yields two-sided exponential `(poRoot b m) ^ k` word-count bounds
for `3 ≤ b` and `2 ≤ m`. -/
theorem exists_card_survivorWords_bounds_eventually_po {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hev : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → IsProgressivelyOverlappingAt ω k) :
    ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ,
      C⁻¹ * (poRoot b m) ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C * (poRoot b m) ^ k := by
  obtain ⟨k₀, hk₀⟩ := hev
  obtain ⟨C₁, hC₁, hpow⟩ := exists_bound_simplexCone_pow hb hm
  exact exists_card_bounds_of_vecMul_pow hb hm (one_lt_poRoot hb hm) (poRoot_lt hb hm) hC₁
    (fun v hv n ↦ ⟨(hpow v hv n).1, (hpow v hv n).2.1⟩) k₀ fun n ↦
      wordCountVec_add_eq_vecMul_poMatrix_pow (by omega) fun j hj1 _ ↦ hk₀ j (by omega)
/-- Eventual total distinctness yields two-sided exponential `(tdRoot b m) ^ k` word-count bounds
for `3 ≤ b` and `2 ≤ m`. -/
theorem exists_card_survivorWords_bounds_eventually_td {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hev : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → IsTotallyDistinctAt ω k) :
    ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ,
      C⁻¹ * (tdRoot b m) ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C * (tdRoot b m) ^ k := by
  obtain ⟨k₀, hk₀⟩ := hev
  obtain ⟨C₁, hC₁, hpow⟩ := exists_bound_simplexCone_pow hb hm
  exact exists_card_bounds_of_vecMul_pow hb hm (one_lt_tdRoot hb hm) (tdRoot_lt hb hm) hC₁
    (fun v hv n ↦ ⟨(hpow v hv n).2.2.1, (hpow v hv n).2.2.2⟩) k₀ fun n ↦
      wordCountVec_add_eq_vecMul_tdMatrix_pow hm fun j hj1 _ ↦ hk₀ j (by omega)
end OverlapGrowthBounds

/-! ### 4. Extremal word-count comparisons and universal bounds -/

section UniversalBounds
private lemma card_survivorWords_eq_of_le_m {b m : ℕ} (ω₁ ω₂ : ℕ → Fin m → Fin b)
    {k : ℕ} (hk : k ≤ m) :
    (survivorWords ω₁ k).card = (survivorWords ω₂ k).card := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [card_survivorWords_of_eq, card_survivorWords_of_eq]
  · rw [card_survivorWords_of_lt _ hlt, card_survivorWords_of_lt _ hlt]
/-- For `1 ≤ m`, every progressively overlapping sequence `ζ` maximizes `(survivorWords · k).card`
across all hole sequences `ω : ℕ → Fin m → Fin b`. -/
theorem card_survivorWords_le_of_isProgressivelyOverlapping {b m : ℕ} (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) {ζ : ℕ → Fin m → Fin b} (hζ : IsProgressivelyOverlapping ζ) (k : ℕ) :
    (survivorWords ω k).card ≤ (survivorWords ζ k).card := by
  rw [isProgressivelyOverlapping_def] at hζ
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkm : k ≤ m
    · exact (card_survivorWords_eq_of_le_m ω ζ hkm).le
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : m ≤ k)
      calc (survivorWords ω (r + m)).card
          ≤ (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ω (r + j)).card :=
            card_survivorWords_add_le_upper ω r
        _ ≤ (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ζ (r + j)).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j hj ↦
              ih (r + j) (by rw [Finset.mem_range] at hj; omega))
        _ = (survivorWords ζ (r + m)).card :=
            (card_survivorWords_add_eq_of_isProgressivelyOverlappingAt hm (hζ r)).symm

/-- For `3 ≤ b` and `2 ≤ m`, every totally distinct sequence `ξ` minimizes
`(survivorWords · k).card` across all hole sequences `ω : ℕ → Fin m → Fin b`. -/
theorem le_card_survivorWords_of_isTotallyDistinct {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b) {ξ : ℕ → Fin m → Fin b} (hξ : IsTotallyDistinct ξ) (k : ℕ) :
    (survivorWords ξ k).card ≤ (survivorWords ω k).card := by
  rw [isTotallyDistinct_def] at hξ
  let η : ℝ := tdRoot b m
  have hη_pos : 0 < η := tdRoot_pos hb hm
  have hη_root : η ^ m = (b : ℝ) * η ^ (m - 1) - 1 := by
    have haev := tdRoot_aeval hb hm; rw [aeval_tdPoly] at haev; linarith
  let Δ : ℕ → ℝ := fun j ↦ ((survivorWords ω j).card : ℝ) - ((survivorWords ξ j).card : ℝ)
  have hstep : ∀ j : ℕ, η * Δ j ≤ Δ (j + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hjm : j < m
      · dsimp only [Δ]
        rw [card_survivorWords_eq_of_le_m ω ξ (by omega : j ≤ m),
          card_survivorWords_eq_of_le_m ω ξ (by omega : j + 1 ≤ m)]
        simp
      · let r : ℕ := j + 1 - m
        have hiter : ∀ s : ℕ, s ≤ m - 1 → η ^ s * Δ r ≤ Δ (r + s) := fun s hs ↦ by
          induction s with
          | zero => simp
          | succ s ihs =>
            calc η ^ (s + 1) * Δ r = η * (η ^ s * Δ r) := by rw [pow_succ']; ring
              _ ≤ η * Δ (r + s) := mul_le_mul_of_nonneg_left (ihs (by omega)) hη_pos.le
              _ ≤ Δ (r + (s + 1)) := by simpa [Nat.add_assoc] using ih (r + s) (by omega)
        have hpow_le : η ^ (m - 1) * Δ r ≤ Δ (r + (m - 1)) := hiter (m - 1) le_rfl
        have hω_lo : (b : ℝ) * ((survivorWords ω (r + (m - 1))).card : ℝ) ≤
            ((survivorWords ω (r + m)).card : ℝ) + ((survivorWords ω r).card : ℝ) := by
          have h := le_card_survivorWords_add_lower (by omega : 1 ≤ m) ω r
          rw [show r + m - 1 = r + (m - 1) by omega] at h; exact_mod_cast h
        have hξ_eq : ((survivorWords ξ (r + m)).card : ℝ) + ((survivorWords ξ r).card : ℝ) =
            (b : ℝ) * ((survivorWords ξ (r + (m - 1))).card : ℝ) := by
          have h := card_survivorWords_add_eq_of_isTotallyDistinctAt (by omega : 1 ≤ m) (hξ r)
          rw [show r + m - 1 = r + (m - 1) by omega] at h; exact_mod_cast h
        have hΔ_diff : (b : ℝ) * Δ (r + (m - 1)) - Δ r ≤ Δ (r + m) := by dsimp [Δ]; linarith
        have hmul_ineq : η ^ (m - 1) * (η * Δ (r + (m - 1))) ≤ η ^ (m - 1) * Δ (r + m) := by
          calc η ^ (m - 1) * (η * Δ (r + (m - 1)))
              = η ^ m * Δ (r + (m - 1)) := by
                rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
            _ = ((b : ℝ) * η ^ (m - 1) - 1) * Δ (r + (m - 1)) := by rw [hη_root]
            _ ≤ (b : ℝ) * η ^ (m - 1) * Δ (r + (m - 1)) - η ^ (m - 1) * Δ r := by linarith
            _ = η ^ (m - 1) * ((b : ℝ) * Δ (r + (m - 1)) - Δ r) := by ring
            _ ≤ η ^ (m - 1) * Δ (r + m) :=
                mul_le_mul_of_nonneg_left hΔ_diff (pow_nonneg hη_pos.le _)
        rw [show j + 1 = r + m by omega, show j = r + (m - 1) by omega]
        exact le_of_mul_le_mul_left hmul_ineq (pow_pos hη_pos _)
  have hΔ_nonneg : ∀ j : ℕ, 0 ≤ Δ j := fun j ↦ by
    induction j with
    | zero => simp [Δ, card_survivorWords_eq_of_le_m ω ξ (Nat.zero_le m)]
    | succ j ih => exact (mul_nonneg hη_pos.le ih).trans (hstep j)
  have hk_nn := hΔ_nonneg k; dsimp [Δ] at hk_nn
  exact (Nat.cast_le (α := ℝ)).mp (by linarith)

/-- Two-sided extremal survivor-word comparison: for `3 ≤ b` and `2 ≤ m`, every sequence `ω` has
word counts sandwiched between any totally distinct sequence `ξ` and any progressively overlapping
sequence `ζ`. -/
theorem card_survivorWords_td_le_le_po {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b) {ξ ζ : ℕ → Fin m → Fin b}
    (hξ : IsTotallyDistinct ξ) (hζ : IsProgressivelyOverlapping ζ) (k : ℕ) :
    (survivorWords ξ k).card ≤ (survivorWords ω k).card ∧
      (survivorWords ω k).card ≤ (survivorWords ζ k).card :=
  ⟨le_card_survivorWords_of_isTotallyDistinct hb hm ω hξ k,
    card_survivorWords_le_of_isProgressivelyOverlapping (by omega) ω hζ k⟩
/-- Universal two-sided Pisot bounds on `((survivorWords ω k).card : ℝ)` across all sequences
`ω : ℕ → Fin m → Fin b` and word lengths `k : ℕ` when `3 ≤ b` and `2 ≤ m`. -/
theorem exists_card_survivorWords_universal_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₂ : ℝ, 1 < C₂ ∧ ∀ (ω : ℕ → Fin m → Fin b) (k : ℕ),
      C₂⁻¹ * (tdRoot b m) ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C₂ * (poRoot b m) ^ k := by
  have hpo_ne : ({ζ : ℕ → Fin m → Fin b | IsProgressivelyOverlapping ζ}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact uncountable_isProgressivelyOverlapping (by omega) (by omega) (hemp ▸ Set.countable_empty)
  have htd_ne : ({ξ : ℕ → Fin m → Fin b | IsTotallyDistinct ξ}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact uncountable_isTotallyDistinct (by omega) hm (hemp ▸ Set.countable_empty)
  obtain ⟨ζ, hζ⟩ := hpo_ne; obtain ⟨ξ, hξ⟩ := htd_ne
  obtain ⟨C₂, hC₂, hpo_bnd, htd_bnd⟩ := exists_card_survivorWords_bounds_po_td hb hm
  refine ⟨C₂, hC₂, fun ω k ↦ ?_⟩
  have hcmp := card_survivorWords_td_le_le_po hb hm ω hξ hζ k
  exact ⟨(htd_bnd ξ hξ k).1.trans (by exact_mod_cast hcmp.1),
    le_trans (by exact_mod_cast hcmp.2) (hpo_bnd ζ hζ k).2⟩

/-- Universal two-sided Pisot bounds on extended survivor-word counts
`((survivorWordsExt ω c n).card : ℝ)` for `3 ≤ b`, `2 ≤ m`, `m ≤ n`, and `c ∈ survivorWords ω k`. -/
theorem exists_card_survivorWordsExt_universal_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₂ : ℝ, 1 < C₂ ∧ ∀ (ω : ℕ → Fin m → Fin b) (k n : ℕ), m ≤ n →
      ∀ c ∈ survivorWords ω k,
        C₂⁻¹ * (tdRoot b m) ^ (n - m + 1) ≤ ((survivorWordsExt ω c n).card : ℝ) ∧
          ((survivorWordsExt ω c n).card : ℝ) ≤
            C₂ * (b : ℝ) ^ (m - 1) * (poRoot b m) ^ (n - m + 1) := by
  obtain ⟨C₂, hC₂, huniv⟩ := exists_card_survivorWords_universal_bounds hb hm
  refine ⟨C₂, hC₂, fun ω k n hn c hc ↦ ?_⟩
  let τ : ℕ → Fin m → Fin b := fun j ↦ ω (k + (m - 1) + j)
  have hsub_eq : n - (m - 1) = n - m + 1 := by omega
  have hlo_ext : ((survivorWords τ (n - m + 1)).card : ℝ) ≤ ((survivorWordsExt ω c n).card : ℝ) :=
    by rw [← hsub_eq]; exact_mod_cast le_card_survivorWordsExt_shifted_pred hb (by omega) n hc
  have hhi_ext : ((survivorWordsExt ω c n).card : ℝ) ≤
      (b : ℝ) ^ (m - 1) * ((survivorWords τ (n - m + 1)).card : ℝ) := by
    rw [← hsub_eq]; exact_mod_cast card_survivorWordsExt_le_pow_mul_shifted (by omega) hn ω c
  have hτ := huniv τ (n - m + 1)
  refine ⟨hτ.1.trans hlo_ext, hhi_ext.trans ?_⟩
  calc (b : ℝ) ^ (m - 1) * ((survivorWords τ (n - m + 1)).card : ℝ)
      ≤ (b : ℝ) ^ (m - 1) * (C₂ * (poRoot b m) ^ (n - m + 1)) :=
        mul_le_mul_of_nonneg_left hτ.2 (pow_nonneg (Nat.cast_nonneg b) _)
    _ = C₂ * (b : ℝ) ^ (m - 1) * (poRoot b m) ^ (n - m + 1) := by ring
private lemma list_prod_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℝ)) (hL : ∀ A ∈ L, ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 ≤ L.prod i j := by
  induction L generalizing i j with
  | nil => rw [List.prod_nil, Matrix.one_apply]; split_ifs <;> positivity
  | cons A L ih =>
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hL A List.mem_cons_self i r)
        (ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)) r j)
private lemma entryL1Norm_prod_transitionMatrix_aux {b m : ℕ} (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm =
      ((survivorWords ω (n + (m - 1))).card : ℝ) := by
  classical
  have hnn : ∀ u v, 0 ≤ (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod u v :=
    list_prod_nonneg _ fun A hA u v ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact transitionMatrix_apply_nonneg (ω i.1) u v
  rw [Matrix.entryL1Norm_eq_sum_of_nonneg hnn, ← card_survivorWords_eq_sum_prod hm ω n]
/-- Universal two-sided Pisot bounds on the entrywise `ℓ¹` norm of the `n`-step transition-matrix
product `∏_{i=0}^{n-1} transitionMatrix (ω i)` for `3 ≤ b` and `2 ≤ m`. -/
theorem exists_entryL1Norm_prod_transitionMatrix_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C : ℝ, 1 < C ∧ ∀ (ω : ℕ → Fin m → Fin b) (n : ℕ),
      C⁻¹ * (tdRoot b m) ^ n ≤
          ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm ∧
        ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm ≤
          C * (poRoot b m) ^ n := by
  obtain ⟨C₂, hC₂, huniv⟩ := exists_card_survivorWords_universal_bounds hb hm
  have hpo1 : 1 < poRoot b m := one_lt_poRoot hb hm
  have htd1 : 1 < tdRoot b m := one_lt_tdRoot hb hm
  let C : ℝ := C₂ * (poRoot b m) ^ (m - 1)
  have hC₂_le_C : C₂ ≤ C := (mul_one C₂).symm.trans_le
    (mul_le_mul_of_nonneg_left (one_le_pow₀ hpo1.le) (by linarith))
  refine ⟨C, lt_of_lt_of_le hC₂ hC₂_le_C, fun ω n ↦ ?_⟩
  rw [entryL1Norm_prod_transitionMatrix_aux (by omega) ω n]
  have hbnd := huniv ω (n + (m - 1))
  refine ⟨?_, hbnd.2.trans_eq (by dsimp [C]; rw [pow_add]; ring)⟩
  calc C⁻¹ * (tdRoot b m) ^ n
      ≤ C₂⁻¹ * (tdRoot b m) ^ n := mul_le_mul_of_nonneg_right
        (inv_anti₀ (zero_lt_one.trans hC₂) hC₂_le_C) (pow_nonneg (zero_lt_one.trans htd1).le n)
    _ ≤ C₂⁻¹ * (tdRoot b m) ^ (n + (m - 1)) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ htd1.le (Nat.le_add_right n (m - 1))) (by positivity)
    _ ≤ ((survivorWords ω (n + (m - 1))).card : ℝ) := hbnd.1
end UniversalBounds

end MovingHole
