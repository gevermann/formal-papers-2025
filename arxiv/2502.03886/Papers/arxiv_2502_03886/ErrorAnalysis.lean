module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03886.Admissibility
public import Papers.arxiv_2502_03886.CrossApproximation

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Error Analysis, Optimal Genetic ACA Pivots, and Accuracy Gain (`arXiv:2502.03886`)

This module formalizes the Frobenius error analysis, greedy optimal ("genetic") pivot selection,
relative excess error above the truncated singular value decomposition (SVD), base-10 logarithmic
sample statistics, accuracy gain factor, and separated 2D Green-kernel suboptimality and gain
theorems from Sections 2.3 and 3 of Vladislav A. Yastrebov and Camille Noûs, *Adaptive Cross
Approximation with a Geometrical Pivot Choice: ACA-GP Method* (`arXiv:2502.03886v1`), inside
`namespace Matrix`:

1. **Optimal rank-one and multi-step greedy ("genetic") ACA pivot selection**:
   relative Frobenius error `relFrobeniusError`, exhaustive rank-one Frobenius minimizer
   `geneticRankOnePivot`, constrained residual-step minimizer `geneticStepPivot`, and recursive
   multi-step greedy genetic pivot stream `geneticPivots` with index sets `geneticRowSet`,
   `geneticColSet` and approximants `geneticApprox`, proving rank bounds, rank-one consistency,
   distinctness of selected rows/columns up to `min (Fintype.card N) (Fintype.card M)`, and
   stepwise Frobenius optimality over `(Finset.univ \ I_{k-1}) ×ˢ (Finset.univ \ J_{k-1})`.
2. **Relative excess error above the rank-`k` truncated SVD**:
   `svdExcessError`, exact norm-ratio identity `svdExcessError_eq_div_sub_one`, Frobenius best
   rank-`k` approximation bound `frobenius_norm_truncatedSVD_sub_le_of_rank_le`, strict and
   unconditional nonnegativity `svdExcessError_nonneg_of_ne` / `svdExcessError_nonneg`, and ACA
   specialization `svdExcessError_acaApprox_nonneg`.
3. **Base-10 logarithmic error statistics and ACA-GP accuracy gain factor**:
   `logRelError`, `sampleLogMean`, `sampleLogStdDev` with nonnegativity, constant-sample zero
   characterization, and exact base-10 geometric-mean identity `rpow_ten_sampleLogMean_eq_geomMean`,
   together with `acaGpGain`, its excess-error ratio identity `acaGpGain_eq_svdExcessError_div`,
   nonnegativity `acaGpGain_nonneg`, strict improvement characterization `one_lt_acaGpGain_iff`,
   and geometric-mean logarithmic midpoint identity `logRelError_eq_avg_of_geomMean`.
4. **Separated admissible 2D Green-kernel suboptimality and strict gain (> 1)**:
   ray-nonstationarity strict SVD gap `frobenius_norm_sub_truncatedSVD_lt_of_sum_mul_ne_zero`, and
   non-collinear separated admissible point clouds in `EuclideanSpace ℝ (Fin 2)` proving
   `exists_admissible_greenMatrix_classicalACA_suboptimal` and
   `exists_admissible_greenMatrix_acaGpGain_gt_one`.

## Main declarations

* **Genetic ACA pivot selection (`Matrix`)**:
  `relFrobeniusError`, `relFrobeniusError_le_iff`,
  `geneticRankOnePivot`, `frobenius_norm_geneticRankOnePivot_le`,
  `geneticStepPivot`, `geneticStepPivot_mem`,
  `frobenius_norm_geneticStepPivot_le`, `relFrobeniusError_geneticStepPivot_le`,
  `geneticPivots`, `geneticRowSet`, `geneticColSet`, `geneticApprox`,
  `rank_geneticApprox_le`, `geneticApprox_one`,
  `frobenius_norm_geneticApprox_succ_le`, `frobenius_norm_geneticApprox_le`,
  `relFrobeniusError_geneticApprox_le`, `geneticApprox_step_optimal`.
* **Relative excess error above SVD (`Matrix`)**:
  `svdExcessError`, `svdExcessError_eq_div_sub_one`,
  `frobenius_norm_truncatedSVD_sub_le_of_rank_le`,
  `svdExcessError_nonneg_of_ne`, `svdExcessError_nonneg`,
  `svdExcessError_acaApprox_nonneg`, `svdExcessError_truncatedSVD_eq_zero`.
* **Logarithmic statistics and ACA-GP gain (`Matrix`)**:
  `logRelError`, `sampleLogMean`, `sampleLogStdDev`,
  `sampleLogStdDev_nonneg`, `sampleLogStdDev_eq_zero_iff`,
  `rpow_ten_sampleLogMean_eq_geomMean`, `acaGpGain`,
  `acaGpGain_eq_svdExcessError_div`, `acaGpGain_nonneg`,
  `one_lt_acaGpGain_iff`, `logRelError_eq_avg_of_geomMean`.
* **Admissible 2D Green-kernel suboptimality and gain witnesses (`Matrix`)**:
  `frobenius_norm_sub_truncatedSVD_lt_of_sum_mul_ne_zero`,
  `exists_admissible_greenMatrix_classicalACA_suboptimal`,
  `exists_admissible_greenMatrix_acaGpGain_gt_one`.

## Source correspondence

* `arxiv_article.tex`, Section 2.3 (lines 318–357): exhaustive optimal first pivot
  (`geneticRankOnePivot`, `frobenius_norm_geneticRankOnePivot_le`), relative
  Frobenius error (`relFrobeniusError`), and greedy multi-rank genetic pivot search over
  `(N \ I) × (M \ J)` (`geneticStepPivot`, `geneticPivots`, `geneticApprox`,
  `rank_geneticApprox_le`, `geneticApprox_one`,
  `frobenius_norm_geneticApprox_le`, `relFrobeniusError_geneticApprox_le`,
  `geneticApprox_step_optimal`).
* `arxiv_article.tex`, Section 2.3, Equation `\label{eq:tildeE}` (lines 366–372): relative excess
  error above the rank-`k` SVD (`svdExcessError`, `svdExcessError_eq_div_sub_one`,
  `frobenius_norm_truncatedSVD_sub_le_of_rank_le`, `svdExcessError_nonneg`).
* `arxiv_article.tex`, Section 3.1 (lines 729–750, Equations `\label{eq:gain}` and log-error
  displays): base-10 log relative error, sample log-mean and log-standard deviation, geometric-mean
  characterization, and ACA-GP accuracy gain factor (`logRelError`, `sampleLogMean`,
  `sampleLogStdDev`, `rpow_ten_sampleLogMean_eq_geomMean`, `acaGpGain`,
  `acaGpGain_eq_svdExcessError_div`, `acaGpGain_nonneg`,
  `one_lt_acaGpGain_iff`, `logRelError_eq_avg_of_geomMean`).
* `arxiv_article.tex`, Section 2.3 (lines 320–334, 373–378) and Section 3.1 (lines 738–746):
  suboptimality of maximum-modulus pivot choice vs. central cloud pivots and strict gain `> 1` on
  separated admissible 2D Green-kernel clouds
  (`exists_admissible_greenMatrix_classicalACA_suboptimal`,
  `exists_admissible_greenMatrix_acaGpGain_gt_one`).

## Formalization Notes

* **Section 2.3, unnumbered residual display (lines 342–343)**: The display writes
  `ũ_l = R^{l-1}_{i, j_l} = a_{i, j_l} - a'^{l-1}_{i, j_{l-1}}` and
  `ṽ_l = R^{l-1}_{i_l, j} = a_{i_l, j} - a'^{l-1}_{i_{l-1}, j}`, indexing `a'^{l-1}` at the
  previous pivot indices `j_{l-1}` / `i_{l-1}` rather than the current candidate column `j_l` and
  row `i_l`. As confirmed on line 375 (`R_{k-1} = A - A'_{k-1}`), the residual evaluates `A - A'`
  at `(i, j_l)` and `(i_l, j)`, formalized via `acaResidual` and `geneticApprox`.
* **Section 3.1, Figure 6 caption (`\label{fig:effect_of_center}`, line 729) vs. Equation
  `\label{eq:gain}` (line 739)**: The caption of Figure 6 writes the gain factor as the inverted
  ratio `Ẽ_k^{ACA-GP} / Ẽ_k^{ACA}`, whereas Equation `\label{eq:gain}` defines
  `gain = (‖A - A'_{ACA}‖_F - ‖A - A_{SVD}‖_F) / (‖A - A'_{ACA-GP}‖_F - ‖A - A_{SVD}‖_F)`, which
  equals `Ẽ_k^{ACA} / Ẽ_k^{ACA-GP}` (so that `gain > 1` signifies lower error for ACA-GP than for
  classical ACA). `acaGpGain` formalizes Equation `\label{eq:gain}`, and
  `acaGpGain_eq_svdExcessError_div` proves its exact equivalence with
  `svdExcessError A k A_aca / svdExcessError A k A_acagp`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix


open scoped Matrix.Norms.Frobenius

/-! ### 1. Optimal Rank-One and Multi-Step Greedy ("Genetic") ACA Pivot Selection -/

section RelFrobeniusError

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Relative Frobenius approximation error $\|B - A\|_F / \|A\|_F$ of a candidate matrix $B$ with
respect to a target matrix $A$ (taking value $0$ when $A = 0$ by `x / 0 = 0`). -/
noncomputable def relFrobeniusError (A B : Matrix N M ℝ) : ℝ := ‖B - A‖ / ‖A‖

/-- Definitional expansion of `relFrobeniusError`. -/
theorem relFrobeniusError_def (A B : Matrix N M ℝ) : relFrobeniusError A B = ‖B - A‖ / ‖A‖ := rfl

@[simp, grind =] theorem relFrobeniusError_self (A : Matrix N M ℝ) :
    relFrobeniusError A A = 0 := by simp [relFrobeniusError_def]

@[simp, grind =] theorem relFrobeniusError_zero_left (B : Matrix N M ℝ) :
    relFrobeniusError (0 : Matrix N M ℝ) B = 0 := by simp [relFrobeniusError_def]

/-- Symmetric difference rewrite `relFrobeniusError A B = ‖A - B‖ / ‖A‖`. -/
theorem relFrobeniusError_eq_norm_sub_div (A B : Matrix N M ℝ) :
    relFrobeniusError A B = ‖A - B‖ / ‖A‖ := by rw [relFrobeniusError_def, norm_sub_rev]

/-- The relative Frobenius error `relFrobeniusError A B` is always nonnegative. -/
theorem relFrobeniusError_nonneg (A B : Matrix N M ℝ) : 0 ≤ relFrobeniusError A B :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero target matrix `A ≠ 0` and `B ≠ A`, `relFrobeniusError A B` is strictly
positive. -/
theorem relFrobeniusError_pos {A B : Matrix N M ℝ} (hA : A ≠ 0) (hBA : B ≠ A) :
    0 < relFrobeniusError A B :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)) (norm_pos_iff.mpr hA)

/-- For a nonzero target matrix `A ≠ 0`, comparing relative Frobenius errors is equivalent to
comparing absolute Frobenius residual norms. -/
theorem relFrobeniusError_le_iff {A : Matrix N M ℝ} (hA : A ≠ 0) (B₁ B₂ : Matrix N M ℝ) :
    relFrobeniusError A B₁ ≤ relFrobeniusError A B₂ ↔ ‖B₁ - A‖ ≤ ‖B₂ - A‖ := by
  rw [relFrobeniusError_def, relFrobeniusError_def,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hA)]

end RelFrobeniusError

section GeneticRankOne

variable {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

/-- Exhaustive rank-one **genetic ACA pivot** `(i₁*, j₁*)` minimizing the Frobenius residual norm
`‖rankOneCross A p.1 p.2 - A‖` across all `(i₁, j₁) ∈ N × M` on nonempty finite index types. -/
noncomputable def geneticRankOnePivot (A : Matrix N M ℝ) : N × M :=
  (Finset.exists_min_image (Finset.univ ×ˢ Finset.univ)
    (fun p : N × M ↦ ‖rankOneCross A p.1 p.2 - A‖)
    (Finset.univ_nonempty.product Finset.univ_nonempty)).choose

/-- Definitional expansion of `geneticRankOnePivot`. -/
theorem geneticRankOnePivot_def (A : Matrix N M ℝ) :
    geneticRankOnePivot A =
      (Finset.exists_min_image (Finset.univ ×ˢ Finset.univ)
        (fun p : N × M ↦ ‖rankOneCross A p.1 p.2 - A‖)
        (Finset.univ_nonempty.product Finset.univ_nonempty)).choose := rfl

/-- **Global rank-one Frobenius optimality of `geneticRankOnePivot`**: for every candidate pivot
`(i₁, j₁) : N × M`, `‖rankOneCross A (geneticRankOnePivot A).1 (geneticRankOnePivot A).2 - A‖ ≤
‖rankOneCross A i₁ j₁ - A‖`. -/
theorem frobenius_norm_geneticRankOnePivot_le (A : Matrix N M ℝ) (i₁ : N) (j₁ : M) :
    ‖rankOneCross A (geneticRankOnePivot A).1 (geneticRankOnePivot A).2 - A‖ ≤
      ‖rankOneCross A i₁ j₁ - A‖ :=
  (Finset.exists_min_image (Finset.univ ×ˢ Finset.univ)
    (fun p : N × M ↦ ‖rankOneCross A p.1 p.2 - A‖)
    (Finset.univ_nonempty.product Finset.univ_nonempty)).choose_spec.2
    (i₁, j₁) (Finset.mem_product.mpr ⟨Finset.mem_univ i₁, Finset.mem_univ j₁⟩)

/-- Relative Frobenius error optimality of `geneticRankOnePivot A` across all `(i₁, j₁) : N × M`. -/
theorem relFrobeniusError_geneticRankOnePivot_le (A : Matrix N M ℝ) (i₁ : N) (j₁ : M) :
    relFrobeniusError A
        (rankOneCross A (geneticRankOnePivot A).1 (geneticRankOnePivot A).2) ≤
      relFrobeniusError A (rankOneCross A i₁ j₁) :=
  div_le_div_of_nonneg_right (frobenius_norm_geneticRankOnePivot_le A i₁ j₁) (norm_nonneg A)

end GeneticRankOne

@[simp, grind =] theorem geneticRankOnePivot_unique {N M : Type*} [Fintype N] [Unique N]
    [Fintype M] [Unique M] (A : Matrix N M ℝ) : geneticRankOnePivot A = default :=
  Subsingleton.elim _ _

section GeneticStep

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Single-step greedy **genetic ACA pivot** `(i_k*, j_k*)` minimizing the updated Frobenius error
`‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖` over the remaining unvisited index product
`remRows ×ˢ remCols`. -/
noncomputable def geneticStepPivot (A R_prev A_prev : Matrix N M ℝ)
    (remRows : Finset N) (remCols : Finset M)
    (hR : remRows.Nonempty) (hC : remCols.Nonempty) : N × M :=
  (Finset.exists_min_image (remRows ×ˢ remCols)
    (fun p : N × M ↦ ‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖)
    (hR.product hC)).choose

/-- Definitional expansion of `geneticStepPivot`. -/
theorem geneticStepPivot_def (A R_prev A_prev : Matrix N M ℝ)
    (remRows : Finset N) (remCols : Finset M)
    (hR : remRows.Nonempty) (hC : remCols.Nonempty) :
    geneticStepPivot A R_prev A_prev remRows remCols hR hC =
      (Finset.exists_min_image (remRows ×ˢ remCols)
        (fun p : N × M ↦ ‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖)
        (hR.product hC)).choose := rfl

/-- Membership of `geneticStepPivot` in the remaining row and column candidate sets. -/
theorem geneticStepPivot_mem (A R_prev A_prev : Matrix N M ℝ)
    (remRows : Finset N) (remCols : Finset M)
    (hR : remRows.Nonempty) (hC : remCols.Nonempty) :
    (geneticStepPivot A R_prev A_prev remRows remCols hR hC).1 ∈ remRows ∧
      (geneticStepPivot A R_prev A_prev remRows remCols hR hC).2 ∈ remCols :=
  Finset.mem_product.mp
    (Finset.exists_min_image (remRows ×ˢ remCols)
      (fun p : N × M ↦ ‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖)
      (hR.product hC)).choose_spec.1

@[simp, grind =] theorem geneticStepPivot_singleton (A R_prev A_prev : Matrix N M ℝ)
    (i₀ : N) (j₀ : M) (hR : ({i₀} : Finset N).Nonempty) (hC : ({j₀} : Finset M).Nonempty) :
    geneticStepPivot A R_prev A_prev {i₀} {j₀} hR hC = (i₀, j₀) := by
  obtain ⟨hi, hj⟩ := geneticStepPivot_mem A R_prev A_prev {i₀} {j₀} hR hC
  exact Prod.ext (Finset.mem_singleton.mp hi) (Finset.mem_singleton.mp hj)

/-- **Stepwise Frobenius optimality of `geneticStepPivot`**: for all `i ∈ remRows` and
`j ∈ remCols`, the chosen pivot minimizes `‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖`. -/
theorem frobenius_norm_geneticStepPivot_le (A R_prev A_prev : Matrix N M ℝ)
    (remRows : Finset N) (remCols : Finset M)
    (hR : remRows.Nonempty) (hC : remCols.Nonempty)
    {i : N} (hi : i ∈ remRows) {j : M} (hj : j ∈ remCols) :
    ‖(A_prev + rankOneCross R_prev
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).1
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).2) - A‖ ≤
      ‖(A_prev + rankOneCross R_prev i j) - A‖ :=
  (Finset.exists_min_image (remRows ×ˢ remCols)
    (fun p : N × M ↦ ‖(A_prev + rankOneCross R_prev p.1 p.2) - A‖)
    (hR.product hC)).choose_spec.2 (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)

/-- **Stepwise relative-error optimality of `geneticStepPivot`**: for all `i ∈ remRows` and
`j ∈ remCols`, `geneticStepPivot` minimizes
`relFrobeniusError A (A_prev + rankOneCross R_prev i j)`. -/
theorem relFrobeniusError_geneticStepPivot_le (A R_prev A_prev : Matrix N M ℝ)
    (remRows : Finset N) (remCols : Finset M)
    (hR : remRows.Nonempty) (hC : remCols.Nonempty)
    {i : N} (hi : i ∈ remRows) {j : M} (hj : j ∈ remCols) :
    relFrobeniusError A (A_prev + rankOneCross R_prev
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).1
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).2) ≤
      relFrobeniusError A (A_prev + rankOneCross R_prev i j) :=
  div_le_div_of_nonneg_right
    (frobenius_norm_geneticStepPivot_le A R_prev A_prev remRows remCols hR hC hi hj)
    (norm_nonneg A)

/-- Under the ACA additive invariant `A_prev + R_prev = A`, `geneticStepPivot` equivalently
minimizes the deflated residual Frobenius norm `‖acaStep R_prev i j‖` over `remRows ×ˢ remCols`. -/
theorem frobenius_norm_acaStep_geneticStepPivot_le
    {A R_prev A_prev : Matrix N M ℝ} (hdecomp : A_prev + R_prev = A)
    (remRows : Finset N) (remCols : Finset M) (hR : remRows.Nonempty) (hC : remCols.Nonempty)
    {i : N} (hi : i ∈ remRows) {j : M} (hj : j ∈ remCols) :
    ‖acaStep R_prev
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).1
        (geneticStepPivot A R_prev A_prev remRows remCols hR hC).2‖ ≤
      ‖acaStep R_prev i j‖ := by
  have hrew : ∀ (r : N) (c : M), ‖(A_prev + rankOneCross R_prev r c) - A‖ =
      ‖acaStep R_prev r c‖ := fun r c ↦ by
    rw [acaStep_def, ← hdecomp, show A_prev + rankOneCross R_prev r c - (A_prev + R_prev) =
      -(R_prev - rankOneCross R_prev r c) by abel, norm_neg]
  rw [← hrew, ← hrew]
  exact frobenius_norm_geneticStepPivot_le A R_prev A_prev remRows remCols hR hC hi hj

/-- At initial state `A_prev = 0`, `R_prev = A`, and full candidate sets `Finset.univ`,
`geneticStepPivot` coincides with `geneticRankOnePivot A`. -/
theorem geneticStepPivot_init_eq_geneticRankOnePivot [Nonempty N] [Nonempty M]
    (A : Matrix N M ℝ)
    (hR : (Finset.univ : Finset N).Nonempty) (hC : (Finset.univ : Finset M).Nonempty) :
    geneticStepPivot A A 0 Finset.univ Finset.univ hR hC = geneticRankOnePivot A := by
  rw [geneticStepPivot_def, geneticRankOnePivot_def]
  let pick (f : N × M → ℝ)
      (hp : (Finset.univ ×ˢ Finset.univ : Finset (N × M)).Nonempty) : N × M :=
    (Finset.exists_min_image (Finset.univ ×ˢ Finset.univ) f hp).choose
  change pick (fun p ↦ ‖(0 + rankOneCross A p.1 p.2) - A‖) (hR.product hC) =
    pick (fun p ↦ ‖rankOneCross A p.1 p.2 - A‖)
      (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hfun : (fun p : N × M ↦ ‖(0 + rankOneCross A p.1 p.2) - A‖) =
      (fun p : N × M ↦ ‖rankOneCross A p.1 p.2 - A‖) := by
    funext p; rw [zero_add]
  rw [hfun]

end GeneticStep

private lemma sdiff_univ_nonempty_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.card < Fintype.card α) :
    (Finset.univ \ S).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hS (Finset.card_univ (α := α) ▸ Finset.card_le_card hemp))

section GeneticSequence

variable {N M : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype M] [DecidableEq M] [Nonempty M]

/-- Multi-step greedy **genetic ACA pivot sequence** `ℕ → N × M`: at each rank step `l`, selects
`geneticStepPivot` over the remaining unvisited rows and columns `(Finset.univ \ I_l) ×ˢ
(Finset.univ \ J_l)` whenever both remain nonempty (and defaults to `geneticRankOnePivot A` once a
dimension is exhausted). -/
noncomputable def geneticPivots (A : Matrix N M ℝ) (l : ℕ) : N × M :=
  let st : Matrix N M ℝ × Matrix N M ℝ × Finset N × Finset M :=
    Nat.rec (A, 0, ∅, ∅) (fun _ s ↦
      let p : N × M :=
        if h : (Finset.univ \ s.2.2.1).Nonempty ∧ (Finset.univ \ s.2.2.2).Nonempty then
          geneticStepPivot A s.1 s.2.1 (Finset.univ \ s.2.2.1) (Finset.univ \ s.2.2.2) h.1 h.2
        else
          geneticRankOnePivot A
      (acaStep s.1 p.1 p.2, s.2.1 + rankOneCross s.1 p.1 p.2,
        insert p.1 s.2.2.1, insert p.2 s.2.2.2)) l
  if h : (Finset.univ \ st.2.2.1).Nonempty ∧ (Finset.univ \ st.2.2.2).Nonempty then
    geneticStepPivot A st.1 st.2.1 (Finset.univ \ st.2.2.1) (Finset.univ \ st.2.2.2) h.1 h.2
  else
    geneticRankOnePivot A

/-- Set `I_k` of the first `k` row indices selected by `geneticPivots A`. -/
noncomputable def geneticRowSet (A : Matrix N M ℝ) (k : ℕ) : Finset N :=
  (Finset.range k).image fun l ↦ (geneticPivots A l).1

/-- Definitional expansion of `geneticRowSet`. -/
theorem geneticRowSet_def (A : Matrix N M ℝ) (k : ℕ) :
    geneticRowSet A k = (Finset.range k).image fun l ↦ (geneticPivots A l).1 := rfl

@[simp, grind =] theorem geneticRowSet_zero (A : Matrix N M ℝ) : geneticRowSet A 0 = ∅ := by
  simp [geneticRowSet_def]

@[simp, grind =] theorem geneticRowSet_succ (A : Matrix N M ℝ) (k : ℕ) :
    geneticRowSet A (k + 1) = insert (geneticPivots A k).1 (geneticRowSet A k) := by
  rw [geneticRowSet_def, geneticRowSet_def, Finset.range_add_one, Finset.image_insert]

/-- Set `J_k` of the first `k` column indices selected by `geneticPivots A`. -/
noncomputable def geneticColSet (A : Matrix N M ℝ) (k : ℕ) : Finset M :=
  (Finset.range k).image fun l ↦ (geneticPivots A l).2

/-- Definitional expansion of `geneticColSet`. -/
theorem geneticColSet_def (A : Matrix N M ℝ) (k : ℕ) :
    geneticColSet A k = (Finset.range k).image fun l ↦ (geneticPivots A l).2 := rfl

@[simp, grind =] theorem geneticColSet_zero (A : Matrix N M ℝ) : geneticColSet A 0 = ∅ := by
  simp [geneticColSet_def]

@[simp, grind =] theorem geneticColSet_succ (A : Matrix N M ℝ) (k : ℕ) :
    geneticColSet A (k + 1) = insert (geneticPivots A k).2 (geneticColSet A k) := by
  rw [geneticColSet_def, geneticColSet_def, Finset.range_add_one, Finset.image_insert]

/-- Greedy **rank-`k` genetic ACA approximant** `acaApprox A (geneticPivots A) k`. -/
noncomputable def geneticApprox (A : Matrix N M ℝ) (k : ℕ) : Matrix N M ℝ :=
  acaApprox A (geneticPivots A) k

/-- Definitional expansion of `geneticApprox`. -/
theorem geneticApprox_def (A : Matrix N M ℝ) (k : ℕ) :
    geneticApprox A k = acaApprox A (geneticPivots A) k := rfl

@[simp, grind =] theorem geneticApprox_zero (A : Matrix N M ℝ) : geneticApprox A 0 = 0 := by
  rw [geneticApprox_def, acaApprox_zero]

@[simp, grind =] theorem geneticApprox_succ (A : Matrix N M ℝ) (k : ℕ) :
    geneticApprox A (k + 1) = geneticApprox A k +
      rankOneCross (acaResidual A (geneticPivots A) k)
        (geneticPivots A k).1 (geneticPivots A k).2 := by
  rw [geneticApprox_def, geneticApprox_def, acaApprox_succ]

private noncomputable def geneticTraceAux (A : Matrix N M ℝ) :
    ℕ → Matrix N M ℝ × Matrix N M ℝ × Finset N × Finset M :=
  Nat.rec (A, 0, ∅, ∅) fun _ s ↦
    let p : N × M :=
      if h : (Finset.univ \ s.2.2.1).Nonempty ∧ (Finset.univ \ s.2.2.2).Nonempty then
        geneticStepPivot A s.1 s.2.1 (Finset.univ \ s.2.2.1) (Finset.univ \ s.2.2.2) h.1 h.2
      else
        geneticRankOnePivot A
    (acaStep s.1 p.1 p.2, s.2.1 + rankOneCross s.1 p.1 p.2,
      insert p.1 s.2.2.1, insert p.2 s.2.2.2)

private lemma geneticTraceAux_eq (A : Matrix N M ℝ) (k : ℕ) :
    geneticTraceAux A k =
      (acaResidual A (geneticPivots A) k, geneticApprox A k,
        geneticRowSet A k, geneticColSet A k) := by
  induction k with
  | zero => simp [geneticTraceAux]
  | succ k ih =>
    change (acaStep (geneticTraceAux A k).1 (geneticPivots A k).1 (geneticPivots A k).2,
      (geneticTraceAux A k).2.1 +
        rankOneCross (geneticTraceAux A k).1 (geneticPivots A k).1 (geneticPivots A k).2,
      insert (geneticPivots A k).1 (geneticTraceAux A k).2.2.1,
      insert (geneticPivots A k).2 (geneticTraceAux A k).2.2.2) = _
    rw [ih]; simp

/-- Unfolded step equation for `geneticPivots` in terms of `acaResidual`, `geneticApprox`,
`geneticRowSet`, and `geneticColSet`. -/
theorem geneticPivots_def (A : Matrix N M ℝ) (k : ℕ) :
    geneticPivots A k =
      if h : (Finset.univ \ geneticRowSet A k).Nonempty ∧
          (Finset.univ \ geneticColSet A k).Nonempty then
        geneticStepPivot A (acaResidual A (geneticPivots A) k) (geneticApprox A k)
          (Finset.univ \ geneticRowSet A k) (Finset.univ \ geneticColSet A k) h.1 h.2
      else
        geneticRankOnePivot A := by
  change (let st := geneticTraceAux A k
    if h : (Finset.univ \ st.2.2.1).Nonempty ∧ (Finset.univ \ st.2.2.2).Nonempty then
      geneticStepPivot A st.1 st.2.1 (Finset.univ \ st.2.2.1) (Finset.univ \ st.2.2.2) h.1 h.2
    else geneticRankOnePivot A) = _
  rw [geneticTraceAux_eq A k]

/-- The first greedy genetic pivot `geneticPivots A 0` equals `geneticRankOnePivot A`. -/
@[simp, grind =] theorem geneticPivots_zero (A : Matrix N M ℝ) :
    geneticPivots A 0 = geneticRankOnePivot A := by
  rw [geneticPivots_def]
  simp only [geneticRowSet_zero, geneticColSet_zero, Finset.sdiff_empty, acaResidual_zero,
    geneticApprox_zero]
  split_ifs with h
  · exact geneticStepPivot_init_eq_geneticRankOnePivot A h.1 h.2
  · rfl

/-- The `k`-step genetic ACA approximant `geneticApprox A k` has matrix rank at most `k`. -/
theorem rank_geneticApprox_le (A : Matrix N M ℝ) (k : ℕ) : (geneticApprox A k).rank ≤ k := by
  rw [geneticApprox_def]; exact rank_acaApprox_le A (geneticPivots A) k

/-- At rank `k = 1`, `geneticApprox A 1` coincides with the optimal rank-one cross approximation
`rankOneCross A (geneticRankOnePivot A).1 (geneticRankOnePivot A).2`. -/
theorem geneticApprox_one (A : Matrix N M ℝ) :
    geneticApprox A 1 = rankOneCross A (geneticRankOnePivot A).1 (geneticRankOnePivot A).2 := by
  rw [geneticApprox_succ, geneticApprox_zero, zero_add, acaResidual_zero, geneticPivots_zero]

/-- For every `k ≤ min (Fintype.card N) (Fintype.card M)`, `geneticRowSet A k` and
`geneticColSet A k` have exact cardinality `k`. -/
theorem card_geneticRowSet_and_colSet (A : Matrix N M ℝ) {k : ℕ}
    (hk : k ≤ min (Fintype.card N) (Fintype.card M)) :
    (geneticRowSet A k).card = k ∧ (geneticColSet A k).card = k := by
  induction k with
  | zero => simp
  | succ l ih =>
    obtain ⟨hcR, hcC⟩ := ih (Nat.le_of_succ_le hk)
    have hlN : (geneticRowSet A l).card < Fintype.card N := by
      rw [hcR]; exact lt_of_lt_of_le (Nat.lt_succ_self l) (hk.trans (min_le_left _ _))
    have hlM : (geneticColSet A l).card < Fintype.card M := by
      rw [hcC]; exact lt_of_lt_of_le (Nat.lt_succ_self l) (hk.trans (min_le_right _ _))
    have hne : (Finset.univ \ geneticRowSet A l).Nonempty ∧
        (Finset.univ \ geneticColSet A l).Nonempty :=
      ⟨sdiff_univ_nonempty_of_card_lt hlN, sdiff_univ_nonempty_of_card_lt hlM⟩
    have hpiv : geneticPivots A l =
        geneticStepPivot A (acaResidual A (geneticPivots A) l) (geneticApprox A l)
          (Finset.univ \ geneticRowSet A l) (Finset.univ \ geneticColSet A l) hne.1 hne.2 := by
      rw [geneticPivots_def]; split_ifs; rfl
    obtain ⟨hmemR, hmemC⟩ :=
      geneticStepPivot_mem A (acaResidual A (geneticPivots A) l) (geneticApprox A l)
        (Finset.univ \ geneticRowSet A l) (Finset.univ \ geneticColSet A l) hne.1 hne.2
    rw [← hpiv] at hmemR hmemC
    rw [geneticRowSet_succ, geneticColSet_succ,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmemR).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmemC).2, hcR, hcC]
    exact ⟨rfl, rfl⟩

/-- Whenever `k + 1 ≤ min (Fintype.card N) (Fintype.card M)`, the `(k + 1)`-st genetic pivot lies
in `(Finset.univ \ geneticRowSet A k) ×ˢ (Finset.univ \ geneticColSet A k)`. -/
theorem geneticPivots_mem_sdiff (A : Matrix N M ℝ) {k : ℕ}
    (hk : k + 1 ≤ min (Fintype.card N) (Fintype.card M)) :
    (geneticPivots A k).1 ∈ Finset.univ \ geneticRowSet A k ∧
      (geneticPivots A k).2 ∈ Finset.univ \ geneticColSet A k := by
  obtain ⟨hcR, hcC⟩ := card_geneticRowSet_and_colSet A (Nat.le_of_succ_le hk)
  have hkN : (geneticRowSet A k).card < Fintype.card N := by
    rw [hcR]; exact lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (min_le_left _ _))
  have hkM : (geneticColSet A k).card < Fintype.card M := by
    rw [hcC]; exact lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (min_le_right _ _))
  have hne : (Finset.univ \ geneticRowSet A k).Nonempty ∧
      (Finset.univ \ geneticColSet A k).Nonempty :=
    ⟨sdiff_univ_nonempty_of_card_lt hkN, sdiff_univ_nonempty_of_card_lt hkM⟩
  rw [geneticPivots_def]; split_ifs
  exact geneticStepPivot_mem A _ _ _ _ hne.1 hne.2

/-- **Stepwise Frobenius optimality of `geneticApprox` (`k + 1` form)**: whenever
`(i, j) ∈ (Finset.univ \ I_k) ×ˢ (Finset.univ \ J_k)`, `geneticApprox A (k + 1)` has Frobenius
error at most that of the candidate rank-one update at `(i, j)`. -/
theorem frobenius_norm_geneticApprox_succ_le (A : Matrix N M ℝ) {k : ℕ}
    {i : N} (hi : i ∈ Finset.univ \ geneticRowSet A k)
    {j : M} (hj : j ∈ Finset.univ \ geneticColSet A k) :
    ‖geneticApprox A (k + 1) - A‖ ≤
      ‖(geneticApprox A k + rankOneCross (acaResidual A (geneticPivots A) k) i j) - A‖ := by
  have hne : (Finset.univ \ geneticRowSet A k).Nonempty ∧
      (Finset.univ \ geneticColSet A k).Nonempty := ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [geneticApprox_succ, geneticPivots_def]; split_ifs
  exact frobenius_norm_geneticStepPivot_le A _ _ _ _ hne.1 hne.2 hi hj

/-- **Stepwise Frobenius optimality of `geneticApprox` (`1 ≤ k` form)**: for `1 ≤ k`,
`geneticApprox A k` minimizes the Frobenius error over all remaining candidate pivots
`(i, j) ∈ (Finset.univ \ I_{k-1}) ×ˢ (Finset.univ \ J_{k-1})`. -/
theorem frobenius_norm_geneticApprox_le (A : Matrix N M ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    {i : N} (hi : i ∈ Finset.univ \ geneticRowSet A (k - 1))
    {j : M} (hj : j ∈ Finset.univ \ geneticColSet A (k - 1)) :
    ‖geneticApprox A k - A‖ ≤
      ‖(geneticApprox A (k - 1) +
        rankOneCross (acaResidual A (geneticPivots A) (k - 1)) i j) - A‖ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  simpa only [Nat.add_sub_cancel] using frobenius_norm_geneticApprox_succ_le A hi hj

/-- **Stepwise relative Frobenius error optimality of `geneticApprox`**: for `1 ≤ k`,
`geneticApprox A k` minimizes `relFrobeniusError` over all
`(i, j) ∈ (Finset.univ \ I_{k-1}) ×ˢ (Finset.univ \ J_{k-1})`. -/
theorem relFrobeniusError_geneticApprox_le (A : Matrix N M ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    {i : N} (hi : i ∈ Finset.univ \ geneticRowSet A (k - 1))
    {j : M} (hj : j ∈ Finset.univ \ geneticColSet A (k - 1)) :
    relFrobeniusError A (geneticApprox A k) ≤
      relFrobeniusError A (geneticApprox A (k - 1) +
        rankOneCross (acaResidual A (geneticPivots A) (k - 1)) i j) :=
  div_le_div_of_nonneg_right (frobenius_norm_geneticApprox_le A hk1 hi hj) (norm_nonneg A)

/-- **Combined step-`k` unvisited membership and Frobenius optimality for
`1 ≤ k ≤ min (Fintype.card N) (Fintype.card M)`**: the selected pivot `geneticPivots A (k - 1)`
lies in `(Finset.univ \ I_{k-1}) ×ˢ (Finset.univ \ J_{k-1})` and achieves minimum Frobenius error
over that unvisited product set. -/
theorem geneticApprox_step_optimal (A : Matrix N M ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ min (Fintype.card N) (Fintype.card M)) :
    (geneticPivots A (k - 1)).1 ∈ Finset.univ \ geneticRowSet A (k - 1) ∧
      (geneticPivots A (k - 1)).2 ∈ Finset.univ \ geneticColSet A (k - 1) ∧
      ∀ i ∈ Finset.univ \ geneticRowSet A (k - 1),
        ∀ j ∈ Finset.univ \ geneticColSet A (k - 1),
          ‖geneticApprox A k - A‖ ≤
            ‖(geneticApprox A (k - 1) +
              rankOneCross (acaResidual A (geneticPivots A) (k - 1)) i j) - A‖ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  simp only [Nat.add_sub_cancel]
  obtain ⟨hR, hC⟩ := geneticPivots_mem_sdiff A hk
  exact ⟨hR, hC, fun _ hi _ hj ↦ frobenius_norm_geneticApprox_succ_le A hi hj⟩

end GeneticSequence

/-! ### 2. Relative Excess Error Above the Rank-`k` Truncated SVD -/

section SVDExcessError

variable {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]

/-- **Relative excess Frobenius error above the rank-`k` truncated SVD**
$(E_k(B) - E_k^{\mathrm{SVD}}) / E_k^{\mathrm{SVD}}$, comparing the relative Frobenius error of a
candidate matrix `B` against that of `A.truncatedSVD k`. -/
noncomputable def svdExcessError (A : Matrix N M ℝ) (k : ℕ) (B : Matrix N M ℝ) : ℝ :=
  (relFrobeniusError A B - relFrobeniusError A (A.truncatedSVD k)) /
    relFrobeniusError A (A.truncatedSVD k)

/-- Definitional expansion of `svdExcessError`. -/
theorem svdExcessError_def (A : Matrix N M ℝ) (k : ℕ) (B : Matrix N M ℝ) :
    svdExcessError A k B =
      (relFrobeniusError A B - relFrobeniusError A (A.truncatedSVD k)) /
        relFrobeniusError A (A.truncatedSVD k) := rfl

/-- Evaluating `svdExcessError` at `A.truncatedSVD k` itself yields `0`. -/
@[simp, grind =] theorem svdExcessError_truncatedSVD_eq_zero (A : Matrix N M ℝ) (k : ℕ) :
    svdExcessError A k (A.truncatedSVD k) = 0 := by rw [svdExcessError_def, sub_self, zero_div]

@[simp, grind =] theorem svdExcessError_zero_left (k : ℕ) (B : Matrix N M ℝ) :
    svdExcessError (0 : Matrix N M ℝ) k B = 0 := by simp [svdExcessError_def]

/-- When `A ≠ 0` and `A.truncatedSVD k ≠ A`, the common normalization factor `‖A‖` cancels in
`svdExcessError`, yielding `svdExcessError A k B = ‖B - A‖ / ‖A.truncatedSVD k - A‖ - 1`. -/
theorem svdExcessError_eq_div_sub_one {A : Matrix N M ℝ} {k : ℕ}
    (hA : A ≠ 0) (hSVD : A.truncatedSVD k ≠ A) (B : Matrix N M ℝ) :
    svdExcessError A k B = ‖B - A‖ / ‖A.truncatedSVD k - A‖ - 1 := by
  have hAnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hSnorm : ‖A.truncatedSVD k - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hSVD)
  rw [svdExcessError_def, relFrobeniusError_def, relFrobeniusError_def]
  field_simp [hAnorm, hSnorm]

/-- **Mirsky–Eckart–Young Frobenius optimality of `A.truncatedSVD k`**: for every matrix
`B : Matrix N M ℝ` of rank at most `k`, `‖A.truncatedSVD k - A‖ ≤ ‖B - A‖`. -/
theorem frobenius_norm_truncatedSVD_sub_le_of_rank_le (A : Matrix N M ℝ)
    {B : Matrix N M ℝ} {k : ℕ} (hB : B.rank ≤ k) :
    ‖A.truncatedSVD k - A‖ ≤ ‖B - A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_rev (A.truncatedSVD k) A, norm_sub_rev B A, A.frobenius_norm_sub_truncatedSVD_sq k]
  exact A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

/-- Symmetric form `‖A - A.truncatedSVD k‖ ≤ ‖A - B‖` of Frobenius best rank-`k` optimality. -/
theorem frobenius_norm_sub_truncatedSVD_le_of_rank_le (A : Matrix N M ℝ)
    {B : Matrix N M ℝ} {k : ℕ} (hB : B.rank ≤ k) :
    ‖A - A.truncatedSVD k‖ ≤ ‖A - B‖ := by
  simpa only [norm_sub_rev] using frobenius_norm_truncatedSVD_sub_le_of_rank_le A hB

/-- **Nonnegativity of `svdExcessError` on the strict domain** (`A ≠ 0`, `A.truncatedSVD k ≠ A`):
for every `B : Matrix N M ℝ` with `B.rank ≤ k`, `0 ≤ svdExcessError A k B`. -/
theorem svdExcessError_nonneg_of_ne {A B : Matrix N M ℝ} {k : ℕ}
    (hA : A ≠ 0) (hSVD : A.truncatedSVD k ≠ A) (hB : B.rank ≤ k) :
    0 ≤ svdExcessError A k B := by
  rw [svdExcessError_eq_div_sub_one hA hSVD B, sub_nonneg,
    one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hSVD))]
  exact frobenius_norm_truncatedSVD_sub_le_of_rank_le A hB

/-- **Unconditional nonnegativity of `svdExcessError`**: for every `A B : Matrix N M ℝ` and `k : ℕ`
with `B.rank ≤ k`, `0 ≤ svdExcessError A k B`. -/
theorem svdExcessError_nonneg (A : Matrix N M ℝ) {B : Matrix N M ℝ} {k : ℕ} (hB : B.rank ≤ k) :
    0 ≤ svdExcessError A k B := by
  by_cases hA : A = 0
  · simp [hA]
  · by_cases hSVD : A.truncatedSVD k = A
    · rw [svdExcessError_def, hSVD, relFrobeniusError_self, div_zero]
    · exact svdExcessError_nonneg_of_ne hA hSVD hB

/-- Every `k`-step ACA cross approximation `acaApprox A pivots k` has nonnegative relative excess
error `0 ≤ svdExcessError A k (acaApprox A pivots k)` above the rank-`k` truncated SVD. -/
theorem svdExcessError_acaApprox_nonneg (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) :
    0 ≤ svdExcessError A k (acaApprox A pivots k) :=
  svdExcessError_nonneg A (rank_acaApprox_le A pivots k)

end SVDExcessError

/-! ### 3. Base-10 Logarithmic Error Statistics and ACA-GP Accuracy Gain Factor -/

section LogError

variable {N M : Type*} [Fintype N] [Fintype M]

/-- **Base-10 logarithmic relative Frobenius error** $\log_{10}(\|A - B\|_F / \|A\|_F)$ of a
candidate approximation `B` to `A`. -/
noncomputable def logRelError (A B : Matrix N M ℝ) : ℝ := Real.logb 10 (relFrobeniusError A B)

/-- Definitional expansion of `logRelError`. -/
theorem logRelError_def (A B : Matrix N M ℝ) :
    logRelError A B = Real.logb 10 (relFrobeniusError A B) := rfl

@[simp, grind =] theorem logRelError_self (A : Matrix N M ℝ) : logRelError A A = 0 := by
  rw [logRelError_def, relFrobeniusError_self, Real.logb_zero]

@[simp, grind =] theorem logRelError_zero_left (B : Matrix N M ℝ) :
    logRelError (0 : Matrix N M ℝ) B = 0 := by
  rw [logRelError_def, relFrobeniusError_zero_left, Real.logb_zero]

/-- Exponentiating `logRelError A B` in base `10` recovers `relFrobeniusError A B` whenever
`A ≠ 0` and `B ≠ A`. -/
theorem rpow_ten_logRelError {A B : Matrix N M ℝ} (hA : A ≠ 0) (hBA : B ≠ A) :
    (10 : ℝ) ^ logRelError A B = relFrobeniusError A B :=
  Real.rpow_logb (by norm_num) (by norm_num) (relFrobeniusError_pos hA hBA)

end LogError

private lemma logb_finset_prod {ι : Type*} (b : ℝ) (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ t, f x ≠ 0) :
    Real.logb b (∏ x ∈ t, f x) = ∑ x ∈ t, Real.logb b (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Real.logb_mul ha0 hs0, Finset.sum_insert ha,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

section SampleLogStats

variable {S : Type*} [Fintype S]

/-- Arithmetic mean $|S|^{-1} \sum_{s \in S} \mathrm{vals}(s)$ over a finite realization index
type `S`. -/
noncomputable def sampleLogMean (vals : S → ℝ) : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ s : S, vals s

/-- Definitional expansion of `sampleLogMean`. -/
theorem sampleLogMean_def (vals : S → ℝ) :
    sampleLogMean vals = (Fintype.card S : ℝ)⁻¹ * ∑ s : S, vals s := rfl

@[simp, grind =] theorem sampleLogMean_zero : sampleLogMean (0 : S → ℝ) = 0 := by
  simp [sampleLogMean_def]

@[simp, grind =] theorem sampleLogMean_const [Nonempty S] (c : ℝ) :
    sampleLogMean (Function.const S c) = c := by simp [sampleLogMean_def]

/-- Sample standard deviation $\sqrt{|S|^{-1} \sum_{s \in S} (\mathrm{vals}(s) -
\overline{\mathrm{vals}})^2}$ over a finite realization index type `S`. -/
noncomputable def sampleLogStdDev (vals : S → ℝ) : ℝ :=
  Real.sqrt ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, (vals s - sampleLogMean vals) ^ 2)

/-- Definitional expansion of `sampleLogStdDev`. -/
theorem sampleLogStdDev_def (vals : S → ℝ) :
    sampleLogStdDev vals =
      Real.sqrt ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, (vals s - sampleLogMean vals) ^ 2) := rfl

@[simp, grind =] theorem sampleLogStdDev_zero : sampleLogStdDev (0 : S → ℝ) = 0 := by
  simp [sampleLogStdDev_def]

@[simp, grind =] theorem sampleLogStdDev_const (c : ℝ) :
    sampleLogStdDev (Function.const S c) = 0 := by
  rcases isEmpty_or_nonempty S with _ | _ <;> simp [sampleLogStdDev_def]

/-- Nonnegativity of the sample standard deviation `sampleLogStdDev vals`. -/
theorem sampleLogStdDev_nonneg (vals : S → ℝ) : 0 ≤ sampleLogStdDev vals := Real.sqrt_nonneg _

/-- On a nonempty finite sample type `S`, `sampleLogStdDev vals = 0` holds if and only if `vals`
is constant across all realizations `s₁, s₂ : S`. -/
theorem sampleLogStdDev_eq_zero_iff [Nonempty S] (vals : S → ℝ) :
    sampleLogStdDev vals = 0 ↔ ∀ s₁ s₂ : S, vals s₁ = vals s₂ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum_nn : 0 ≤ ∑ s : S, (vals s - sampleLogMean vals) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sampleLogStdDev_def, Real.sqrt_eq_zero (mul_nonneg hcard_pos.le hsum_nn),
    mul_eq_zero_iff_left hcard_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h s₁ s₂
    have h₁ : vals s₁ = sampleLogMean vals :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h s₁ (Finset.mem_univ s₁)))
    have h₂ : vals s₂ = sampleLogMean vals :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h s₂ (Finset.mem_univ s₂)))
    exact h₁.trans h₂.symm
  · intro hconst s _
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hfn : vals = Function.const S (vals s₀) := funext fun t ↦ hconst t s₀
    rw [hfn, sampleLogMean_const, Function.const_apply, sub_self, zero_pow two_ne_zero]

/-- **Base-10 log-mean to geometric-mean identity**: for a finite sample `E : S → ℝ` with strictly
positive values `0 < E s`, raising `10` to the sample mean of `log₁₀ (E s)` equals the geometric
mean `(∏ s : S, E s) ^ (|S| : ℝ)⁻¹`. -/
theorem rpow_ten_sampleLogMean_eq_geomMean {E : S → ℝ} (hE : ∀ s : S, 0 < E s) :
    (10 : ℝ) ^ (sampleLogMean fun s ↦ Real.logb 10 (E s)) =
      (∏ s : S, E s) ^ ((Fintype.card S : ℝ)⁻¹) := by
  have hprod_pos : 0 < ∏ s : S, E s := Finset.prod_pos fun s _ ↦ hE s
  rw [sampleLogMean_def, ← logb_finset_prod 10 Finset.univ E fun s _ ↦ (hE s).ne',
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num) (by norm_num) hprod_pos]

end SampleLogStats

/-- Matrix-realization form of `rpow_ten_sampleLogMean_eq_geomMean`: across a finite sample of
nonzero target matrices `A s ≠ 0` and distinct approximants `B s ≠ A s`, `10` raised to the sample
mean of `logRelError (A s) (B s)` equals the geometric mean of `relFrobeniusError`. -/
theorem rpow_ten_sampleLogMean_logRelError_eq_geomMean {S N M : Type*} [Fintype S]
    [Fintype N] [Fintype M] {A B : S → Matrix N M ℝ}
    (hA : ∀ s : S, A s ≠ 0) (hBA : ∀ s : S, B s ≠ A s) :
    (10 : ℝ) ^ (sampleLogMean fun s ↦ logRelError (A s) (B s)) =
      (∏ s : S, relFrobeniusError (A s) (B s)) ^ ((Fintype.card S : ℝ)⁻¹) := by
  simp only [logRelError_def]
  exact rpow_ten_sampleLogMean_eq_geomMean fun s ↦ relFrobeniusError_pos (hA s) (hBA s)

section GainAndGeomMean

variable {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]

/-- **ACA-GP accuracy gain factor** $(\|A - A_{\mathrm{ACA}}\|_F - \|A - A_{\mathrm{SVD}}\|_F) /
(\|A - A_{\mathrm{ACA\text{-}GP}}\|_F - \|A - A_{\mathrm{SVD}}\|_F)$ comparing the Frobenius excess
error of classical ACA against that of ACA-GP relative to `A.truncatedSVD k`. -/
noncomputable def acaGpGain (A A_aca A_acagp : Matrix N M ℝ) (k : ℕ) : ℝ :=
  (‖A - A_aca‖ - ‖A - A.truncatedSVD k‖) / (‖A - A_acagp‖ - ‖A - A.truncatedSVD k‖)

/-- Definitional expansion of `acaGpGain`. -/
theorem acaGpGain_def (A A_aca A_acagp : Matrix N M ℝ) (k : ℕ) :
    acaGpGain A A_aca A_acagp k =
      (‖A - A_aca‖ - ‖A - A.truncatedSVD k‖) /
        (‖A - A_acagp‖ - ‖A - A.truncatedSVD k‖) := rfl

@[simp, grind =] theorem acaGpGain_truncatedSVD_left (A A_acagp : Matrix N M ℝ) (k : ℕ) :
    acaGpGain A (A.truncatedSVD k) A_acagp k = 0 := by rw [acaGpGain_def, sub_self, zero_div]

/-- **Reconciliation of `acaGpGain` with `svdExcessError`**: when `A ≠ 0` and
`A.truncatedSVD k ≠ A`, `acaGpGain A A_aca A_acagp k` equals the ratio
`svdExcessError A k A_aca / svdExcessError A k A_acagp`. -/
theorem acaGpGain_eq_svdExcessError_div {A : Matrix N M ℝ} {k : ℕ}
    (hA : A ≠ 0) (hSVD : A.truncatedSVD k ≠ A) (A_aca A_acagp : Matrix N M ℝ) :
    acaGpGain A A_aca A_acagp k =
      svdExcessError A k A_aca / svdExcessError A k A_acagp := by
  have hSnorm : ‖A - A.truncatedSVD k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hSVD.symm)
  rw [svdExcessError_eq_div_sub_one hA hSVD A_aca,
    svdExcessError_eq_div_sub_one hA hSVD A_acagp,
    norm_sub_rev A_aca A, norm_sub_rev A_acagp A, norm_sub_rev (A.truncatedSVD k) A,
    div_sub_one hSnorm, div_sub_one hSnorm, div_div_div_cancel_right₀ hSnorm, acaGpGain_def]

/-- **Nonnegativity of `acaGpGain`**: whenever `A_aca.rank ≤ k` and `A_acagp.rank ≤ k`,
`0 ≤ acaGpGain A A_aca A_acagp k`. -/
theorem acaGpGain_nonneg (A : Matrix N M ℝ) {A_aca A_acagp : Matrix N M ℝ} {k : ℕ}
    (h_aca : A_aca.rank ≤ k) (h_gp : A_acagp.rank ≤ k) :
    0 ≤ acaGpGain A A_aca A_acagp k := by
  rw [acaGpGain_def]
  exact div_nonneg
    (sub_nonneg.mpr (frobenius_norm_sub_truncatedSVD_le_of_rank_le A h_aca))
    (sub_nonneg.mpr (frobenius_norm_sub_truncatedSVD_le_of_rank_le A h_gp))

/-- **Strict accuracy improvement characterization (`1 < acaGpGain`)**: whenever `A_acagp` has
strictly positive excess Frobenius error above `A.truncatedSVD k`
(`‖A - A.truncatedSVD k‖ < ‖A - A_acagp‖`), `1 < acaGpGain A A_aca A_acagp k` holds if and only if
`‖A - A_acagp‖ < ‖A - A_aca‖`. -/
theorem one_lt_acaGpGain_iff {A A_aca A_acagp : Matrix N M ℝ} {k : ℕ}
    (hgt : ‖A - A.truncatedSVD k‖ < ‖A - A_acagp‖) :
    1 < acaGpGain A A_aca A_acagp k ↔ ‖A - A_acagp‖ < ‖A - A_aca‖ := by
  rw [acaGpGain_def, one_lt_div (sub_pos.mpr hgt), sub_lt_sub_iff_right]

/-- **Geometric-mean log-error midpoint identity**: when `A ≠ 0`, `A_aca ≠ A`,
`A.truncatedSVD k ≠ A`, and the relative Frobenius error of `A_acagp` equals the geometric mean
$\sqrt{E_{\mathrm{ACA}} \cdot E_{\mathrm{SVD}}}$, its base-10 log error `logRelError A A_acagp`
equals the arithmetic midpoint `(logRelError A A_aca + logRelError A (A.truncatedSVD k)) / 2`. -/
theorem logRelError_eq_avg_of_geomMean {A A_aca A_acagp : Matrix N M ℝ} {k : ℕ}
    (hA : A ≠ 0) (hACA : A_aca ≠ A) (hSVD : A.truncatedSVD k ≠ A)
    (hgeom : relFrobeniusError A A_acagp =
      Real.sqrt (relFrobeniusError A A_aca * relFrobeniusError A (A.truncatedSVD k))) :
    logRelError A A_acagp =
      (logRelError A A_aca + logRelError A (A.truncatedSVD k)) / 2 := by
  have he₁ : 0 < relFrobeniusError A A_aca := relFrobeniusError_pos hA hACA
  have he₂ : 0 < relFrobeniusError A (A.truncatedSVD k) := relFrobeniusError_pos hA hSVD
  have hprod : 0 < relFrobeniusError A A_aca * relFrobeniusError A (A.truncatedSVD k) :=
    mul_pos he₁ he₂
  rw [logRelError_def, logRelError_def, logRelError_def, hgeom, Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos hprod, Real.logb_mul he₁.ne' he₂.ne']
  ring

end GainAndGeomMean

/-! ### 4. Separated Admissible 2D Green-Kernel Suboptimality and Gain Witnesses -/

section GreenKernelWitnesses

open scoped InnerProductSpace

private lemma frobenius_norm_sq_eq_sum_sq {N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix N M ℝ) :
    ‖A‖ ^ 2 = ∑ i : N, ∑ j : M, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma rank_smul_le {N M : Type*} [Fintype M] (t : ℝ) (B : Matrix N M ℝ) :
    (t • B).rank ≤ B.rank := by
  have hle : LinearMap.range (t • B).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨t • x, ?_⟩
    ext i
    simp [mulVec, dotProduct, Finset.mul_sum]
  exact Submodule.finrank_mono hle

/-- **Strict SVD Frobenius gap from ray non-orthogonality**: if `B : Matrix N M ℝ` has rank at most
`k` and the residual `A - B` has nonzero Frobenius inner product with `B`
(`∑ i, ∑ j, (A i j - B i j) * B i j ≠ 0`), then rescaling `B` along `ℝ • B` strictly reduces the
Frobenius distance to `A`, whence `‖A - A.truncatedSVD k‖ < ‖A - B‖`. -/
theorem frobenius_norm_sub_truncatedSVD_lt_of_sum_mul_ne_zero {N M : Type*}
    [Fintype N] [Fintype M] [DecidableEq M] (A : Matrix N M ℝ) {B : Matrix N M ℝ} {k : ℕ}
    (hB : B.rank ≤ k) (hinner : (∑ i : N, ∑ j : M, (A i j - B i j) * B i j) ≠ 0) :
    ‖A - A.truncatedSVD k‖ < ‖A - B‖ := by
  have hinnerF : ⟪A - B, B⟫_ℝ ≠ 0 := by
    rwa [frobenius_real_inner_eq_sum_mul]
  have hB_ne : B ≠ 0 := fun h0 ↦ hinnerF (by simp [h0])
  have hb2_pos : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
  let c : ℝ := ⟪A - B, B⟫_ℝ / ‖B‖ ^ 2
  let t : ℝ := 1 + c
  have hsub : A - t • B = (A - B) - c • B := by
    dsimp only [t]
    rw [add_smul, one_smul, sub_add_eq_sub_sub]
  have hsq_lt : ‖A - t • B‖ ^ 2 < ‖A - B‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpos : 0 < 2 * (c * ⟪A - B, B⟫_ℝ) - c ^ 2 * ‖B‖ ^ 2 := by
      dsimp only [c]
      have hcalc : 2 * (⟪A - B, B⟫_ℝ / ‖B‖ ^ 2 * ⟪A - B, B⟫_ℝ) -
          (⟪A - B, B⟫_ℝ / ‖B‖ ^ 2) ^ 2 * ‖B‖ ^ 2 = ⟪A - B, B⟫_ℝ ^ 2 / ‖B‖ ^ 2 := by
        field_simp [hb2_pos.ne']
        ring
      rw [hcalc]
      exact div_pos (sq_pos_of_ne_zero hinnerF) hb2_pos
    have hinner_smul : ⟪A - B, c • B⟫_ℝ = c * ⟪A - B, B⟫_ℝ := by
      simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hlt : ‖A - t • B‖ < ‖A - B‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt
  exact lt_of_le_of_lt
    (frobenius_norm_sub_truncatedSVD_le_of_rank_le A ((rank_smul_le t B).trans hB)) hlt

private noncomputable def witnessCloudX : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-19, 0], WithLp.toLp 2 ![-16, 12], WithLp.toLp 2 ![-16, -12]]

private noncomputable def witnessCloudY : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![19, 0], WithLp.toLp 2 ![16, 12], WithLp.toLp 2 ![16, -12]]

private def witnessDistTable : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![38, 37, 37], ![37, 32, 40], ![37, 40, 32]]

private lemma norm_fin_two_eq_of_sq {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (hsq : (v 0) ^ 2 + (v 1) ^ 2 = r ^ 2) :
    ‖v‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_sq hr]

private lemma norm_witnessCloudX_sub_witnessCloudY (i j : Fin 3) :
    ‖witnessCloudX i - witnessCloudY j‖ = witnessDistTable i j := by
  fin_cases i <;> fin_cases j <;>
    exact norm_fin_two_eq_of_sq (by norm_num [witnessDistTable])
      (by simp [witnessCloudX, witnessCloudY, witnessDistTable]; norm_num)

private lemma cloudDist_witnessClouds :
    cloudDist witnessCloudX witnessCloudY = 32 := by
  apply le_antisymm
  · simpa only [norm_witnessCloudX_sub_witnessCloudY, witnessDistTable, of_apply, cons_val_one,
      cons_val_zero] using
      cloudDist_le_norm_sub witnessCloudX witnessCloudY 1 1
  · rw [le_cloudDist_iff]
    intro i j
    rw [norm_witnessCloudX_sub_witnessCloudY]
    fin_cases i <;> fin_cases j <;> norm_num [witnessDistTable]

private lemma cloudDiam_witnessCloudX :
    cloudDiam witnessCloudX = 24 := by
  apply le_antisymm
  · rw [cloudDiam_def, Finset.sup'_le_iff]
    rintro ⟨i, k⟩ -
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [witnessCloudX, Real.norm_eq_abs, sq_abs] <;> norm_num
  · have h12 : ‖witnessCloudX 1 - witnessCloudX 2‖ = 24 :=
      norm_fin_two_eq_of_sq (by norm_num) (by simp [witnessCloudX]; norm_num)
    exact h12 ▸ norm_sub_le_cloudDiam witnessCloudX 1 2

private lemma cloudDiam_witnessCloudY :
    cloudDiam witnessCloudY = 24 := by
  apply le_antisymm
  · rw [cloudDiam_def, Finset.sup'_le_iff]
    rintro ⟨i, k⟩ -
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [witnessCloudY, Real.norm_eq_abs, sq_abs] <;> norm_num
  · have h12 : ‖witnessCloudY 1 - witnessCloudY 2‖ = 24 :=
      norm_fin_two_eq_of_sq (by norm_num) (by simp [witnessCloudY]; norm_num)
    exact h12 ▸ norm_sub_le_cloudDiam witnessCloudY 1 2

private lemma cloudBarycenter_witnessCloudX :
    cloudBarycenter witnessCloudX = WithLp.toLp 2 ![-17, 0] := by
  rw [cloudBarycenter_eq_smul_sum, Fin.sum_univ_three]
  ext c
  fin_cases c
  · simp [witnessCloudX]; norm_num
  · simp [witnessCloudX]

private lemma cloudBarycenter_witnessCloudY :
    cloudBarycenter witnessCloudY = WithLp.toLp 2 ![17, 0] := by
  rw [cloudBarycenter_eq_smul_sum, Fin.sum_univ_three]
  ext c
  fin_cases c
  · simp [witnessCloudY]; norm_num
  · simp [witnessCloudY]

private lemma central_witnessCloudX (i : Fin 3) :
    ‖witnessCloudX 0 - cloudBarycenter witnessCloudX‖ ≤
      ‖witnessCloudX i - cloudBarycenter witnessCloudX‖ := by
  rw [cloudBarycenter_witnessCloudX]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [witnessCloudX, Real.norm_eq_abs, sq_abs] <;> norm_num

private lemma central_witnessCloudY (j : Fin 3) :
    ‖witnessCloudY 0 - cloudBarycenter witnessCloudY‖ ≤
      ‖witnessCloudY j - cloudBarycenter witnessCloudY‖ := by
  rw [cloudBarycenter_witnessCloudY]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j <;> simp [witnessCloudY, Real.norm_eq_abs, sq_abs] <;> norm_num

private lemma greenMatrix_witnessClouds_apply (i j : Fin 3) :
    greenMatrix witnessCloudX witnessCloudY i j = (witnessDistTable i j)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def, norm_witnessCloudX_sub_witnessCloudY]

private lemma max_entry_witnessGreen (i j : Fin 3) :
    |greenMatrix witnessCloudX witnessCloudY i j| ≤
      |greenMatrix witnessCloudX witnessCloudY 1 1| := by
  rw [greenMatrix_witnessClouds_apply, greenMatrix_witnessClouds_apply]
  fin_cases i <;> fin_cases j <;> norm_num [witnessDistTable]

private lemma witnessGreen_central_lt_max :
    let A := greenMatrix witnessCloudX witnessCloudY
    ‖rankOneCross A 0 0 - A‖ < ‖rankOneCross A 1 1 - A‖ := by
  intro A
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, rankOneCross_apply, A,
    greenMatrix_witnessClouds_apply, witnessDistTable, of_apply, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  norm_num

/-- **Suboptimality of maximum-modulus ACA pivot selection on separated admissible 2D Green-kernel
clouds**: there exist separated `η`-admissible planar point clouds `x, y : Fin 3 →
EuclideanSpace ℝ (Fin 2)` with `0 < η < 1` and `0 < cloudDist x y` such that the global
maximum-entry pivot `(i_max, j_max)` of `A = greenMatrix x y` incurs strictly larger Frobenius
rank-one approximation error than the barycenter-closest central pivot `(i_c, j_c)`. -/
theorem exists_admissible_greenMatrix_classicalACA_suboptimal :
    ∃ (x y : Fin 3 → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (i_c j_c i_max j_max : Fin 3),
      0 < η ∧ η < 1 ∧
      0 < cloudDist x y ∧
      IsAdmissibleClouds η
        (cloudDiam x) (cloudDiam y) x y ∧
      (∀ i : Fin 3,
        ‖x i_c - cloudBarycenter x‖ ≤
          ‖x i - cloudBarycenter x‖) ∧
      (∀ j : Fin 3,
        ‖y j_c - cloudBarycenter y‖ ≤
          ‖y j - cloudBarycenter y‖) ∧
      (∀ i j : Fin 3,
        |greenMatrix x y i j| ≤ |greenMatrix x y i_max j_max|) ∧
      ‖rankOneCross (greenMatrix x y)
          (geneticRankOnePivot (greenMatrix x y)).1
          (geneticRankOnePivot (greenMatrix x y)).2 - greenMatrix x y‖ ≤
        ‖rankOneCross (greenMatrix x y) i_c j_c - greenMatrix x y‖ ∧
      ‖rankOneCross (greenMatrix x y) i_c j_c - greenMatrix x y‖ <
        ‖rankOneCross (greenMatrix x y) i_max j_max - greenMatrix x y‖ := by
  refine ⟨witnessCloudX, witnessCloudY, 3 / 4, 0, 0, 1, 1, by norm_num, by norm_num,
    by rw [cloudDist_witnessClouds]; norm_num, ?_, central_witnessCloudX, central_witnessCloudY,
    max_entry_witnessGreen,
    frobenius_norm_geneticRankOnePivot_le (greenMatrix witnessCloudX witnessCloudY) 0 0,
    witnessGreen_central_lt_max⟩
  rw [isAdmissibleClouds_iff, cloudDiam_witnessCloudX, cloudDiam_witnessCloudY,
    cloudDist_witnessClouds]
  norm_num

/-- **Strict rank-one SVD excess gap and `1 < acaGpGain` on separated admissible 2D Green-kernel
clouds**: on separated `η`-admissible planar clouds `x, y : Fin 3 → EuclideanSpace ℝ (Fin 2)` with
`0 < η < 1`, the central pivot `(i_c, j_c)` satisfies
`‖A - A.truncatedSVD 1‖ < ‖A - rankOneCross A i_c j_c‖` and achieves a strictly greater-than-unity
accuracy gain `1 < acaGpGain A (rankOneCross A i_max j_max) (rankOneCross A i_c j_c) 1` over the
maximum-entry pivot `(i_max, j_max)`. -/
theorem exists_admissible_greenMatrix_acaGpGain_gt_one :
    ∃ (x y : Fin 3 → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (i_c j_c i_max j_max : Fin 3),
      0 < η ∧ η < 1 ∧
      0 < cloudDist x y ∧
      IsAdmissibleClouds η
        (cloudDiam x) (cloudDiam y) x y ∧
      (∀ i : Fin 3,
        ‖x i_c - cloudBarycenter x‖ ≤
          ‖x i - cloudBarycenter x‖) ∧
      (∀ j : Fin 3,
        ‖y j_c - cloudBarycenter y‖ ≤
          ‖y j - cloudBarycenter y‖) ∧
      (∀ i j : Fin 3,
        |greenMatrix x y i j| ≤ |greenMatrix x y i_max j_max|) ∧
      ‖greenMatrix x y - (greenMatrix x y).truncatedSVD 1‖ <
        ‖greenMatrix x y - rankOneCross (greenMatrix x y) i_c j_c‖ ∧
      1 < acaGpGain (greenMatrix x y)
        (rankOneCross (greenMatrix x y) i_max j_max)
        (rankOneCross (greenMatrix x y) i_c j_c) 1 := by
  let A := greenMatrix witnessCloudX witnessCloudY
  have hB_rk : (rankOneCross A 0 0).rank ≤ 1 := by
    have heq : rankOneCross A 0 0 = acaApprox A (fun _ ↦ (0, 0)) 1 := by
      rw [acaApprox_succ, acaApprox_zero, zero_add, acaResidual_zero]
    rw [heq]
    exact rank_acaApprox_le A (fun _ ↦ (0, 0)) 1
  have hinner : (∑ i : Fin 3, ∑ j : Fin 3,
      (A i j - rankOneCross A 0 0 i j) * rankOneCross A 0 0 i j) ≠ 0 := by
    simp only [Fin.sum_univ_three, rankOneCross_apply, A, greenMatrix_witnessClouds_apply,
      witnessDistTable, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    norm_num
  have hsvd_lt : ‖A - A.truncatedSVD 1‖ < ‖A - rankOneCross A 0 0‖ :=
    frobenius_norm_sub_truncatedSVD_lt_of_sum_mul_ne_zero A hB_rk hinner
  have hlt_max : ‖A - rankOneCross A 0 0‖ < ‖A - rankOneCross A 1 1‖ := by
    simpa only [norm_sub_rev] using witnessGreen_central_lt_max
  have hgain : 1 < acaGpGain A (rankOneCross A 1 1) (rankOneCross A 0 0) 1 :=
    (one_lt_acaGpGain_iff hsvd_lt).mpr hlt_max
  refine ⟨witnessCloudX, witnessCloudY, 3 / 4, 0, 0, 1, 1, by norm_num, by norm_num,
    by rw [cloudDist_witnessClouds]; norm_num, ?_, central_witnessCloudX, central_witnessCloudY,
    max_entry_witnessGreen, hsvd_lt, hgain⟩
  rw [isAdmissibleClouds_iff, cloudDiam_witnessCloudX, cloudDiam_witnessCloudY,
    cloudDist_witnessClouds]
  norm_num

end GreenKernelWitnesses


end Papers.arxiv_2502_03886
