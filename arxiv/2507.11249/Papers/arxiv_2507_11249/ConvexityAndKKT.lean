module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2507_11249.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convexity, Strong Duality, Primal Existence, and KKT Optimality

This module formalizes the Hessian and Schur complement analysis of the cross-root term `q(w, z)`,
joint convexity of the lifted objective, Slater constraint qualification, Lagrangian duality,
primal existence, active-mode strict positivity, and Karush–Kuhn–Tucker (KKT) necessary and
sufficient optimality conditions of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong Qu,
*"Fast and Efficient Implementation of the Maximum Likelihood Estimation for the Linear Regression
with Gaussian Model Uncertainty"*, `arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.isHermitian_hessianMatrixQ`, `hessianMatrixQ_inr_inr_pos`,
  `hessianMatrixQ_inl_inl_nonneg`, `hessianMatrixQ_inl_inl_pos`,
  `schurComplement_hessianMatrixQ_eq_zero`, `dotProduct_mulVec_hessianMatrixQ`,
  `posSemidef_hessianMatrixQ`, `hasDerivAt_quadTermQ_line`, `convexOn_quadTermQ`,
  `convexOn_quadTermQ_pos`: block Hessian symmetry, diagonal positivity, exact Schur complement
  vanishing, sum-of-squares quadratic form, positive semidefiniteness, directional derivatives, and
  joint convexity of `q(w, z)`.
* `Papers.arxiv_2507_11249.convex_liftedDomain`, `convexOn_liftedObj`,
  `exists_slater_liftedFeasible`: convexity of `liftedDomain`, convexity of `liftedObj`, and
  strictly interior Slater feasible point.
* `Papers.arxiv_2507_11249.isGeneralKKT_of_isInteriorKKT`, `liftedLagrangian_ge_of_isGeneralKKT`,
  `liftedDualObj_eq_of_isGeneralKKT`, `weak_duality_lifted`, `isLiftedOptimal_of_isGeneralKKT`,
  `isLiftedOptimal_of_isInteriorKKT`: exact Lagrangian minimization under `IsGeneralKKT`, weak
  duality, and KKT sufficiency.
* `Papers.arxiv_2507_11249.exists_isLiftedOptimal`,
  `w_pos_of_isLiftedOptimal_of_yTilde_ne_zero`, `exists_isGeneralKKT_of_isLiftedOptimal`,
  `exists_isInteriorKKT_of_isLiftedOptimal`, `isLiftedOptimal_iff_exists_isGeneralKKT`,
  `strong_duality_lifted`: global primal existence, active-mode positivity `wStar_j > 0` when
  `ỹ_j ≠ 0`, KKT necessity, necessary-and-sufficient KKT equivalence, and strong duality.

## Source correspondence

* `main_SP.tex`, Section 3, Proposition 1 (`\label{henssian}`, lines 324–345):
  `isHermitian_hessianMatrixQ`,
  `hessianMatrixQ_inr_inr_pos`, `hessianMatrixQ_inl_inl_nonneg`, `hessianMatrixQ_inl_inl_pos`,
  `schurComplement_hessianMatrixQ_eq_zero`, `dotProduct_mulVec_hessianMatrixQ`,
  `posSemidef_hessianMatrixQ`, `hasDerivAt_quadTermQ_line`, `convexOn_quadTermQ`,
  `convexOn_quadTermQ_pos`.
* Section 3 (`\label{optobj}`, lines 321, 346–366):
  `convex_liftedDomain`, `convexOn_liftedObj`, `exists_slater_liftedFeasible`,
  `isGeneralKKT_of_isInteriorKKT`, `liftedLagrangian_ge_of_isGeneralKKT`,
  `liftedDualObj_eq_of_isGeneralKKT`, `weak_duality_lifted`, `isLiftedOptimal_of_isGeneralKKT`,
  `isLiftedOptimal_of_isInteriorKKT`, `exists_isLiftedOptimal`,
  `w_pos_of_isLiftedOptimal_of_yTilde_ne_zero`, `exists_isGeneralKKT_of_isLiftedOptimal`,
  `exists_isInteriorKKT_of_isLiftedOptimal`, `isLiftedOptimal_iff_exists_isGeneralKKT`,
  `strong_duality_lifted`.

## Formalization Notes

See `README.md#formalization-notes` for boundary refinements when `ỹ_j = 0` for some
`1 ≤ j ≤ R`, captured by `IsGeneralKKT` alongside `IsInteriorKKT`.
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix
open scoped BigOperators Topology

/-! ### 1. Hessian, Schur Complement, and Convexity of `q(w, z)` (`§3`, Lines 324–345) -/

/-- The block Hessian matrix `hessianMatrixQ C w z` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_hessianMatrixQ {R : ℕ} (C w : Fin R → ℝ) (z : ℝ) :
    (hessianMatrixQ C w z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hessianMatrixQ_def]
  ext (i | i) (j | j)
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks, hij, hij.symm]

/-- For `∀ j, 0 < C j`, `∀ j, 0 < w j`, and `0 < z`, each lower-right diagonal entry `p_j` of
`hessianMatrixQ C w z` is strictly positive. -/
theorem hessianMatrixQ_inr_inr_pos {R : ℕ} {C w : Fin R → ℝ} {z : ℝ}
    (hC : ∀ j : Fin R, 0 < C j) (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) (j : Fin R) :
    0 < hessianMatrixQ C w z (Sum.inr j) (Sum.inr j) := by
  rw [hessianMatrixQ_def]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]
  have h1 := hC j
  have h2 := hw j
  have h3 : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr h2
  have h4 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  positivity

/-- For `∀ j, 0 ≤ C j` and `0 < z`, the top-left entry `∂²q/∂z²` of `hessianMatrixQ C w z` is
nonnegative. -/
theorem hessianMatrixQ_inl_inl_nonneg {R : ℕ} {C : Fin R → ℝ} (w : Fin R → ℝ) {z : ℝ}
    (hC : ∀ j : Fin R, 0 ≤ C j) (hz : 0 < z) :
    0 ≤ hessianMatrixQ C w z (Sum.inl ()) (Sum.inl ()) := by
  rw [hessianMatrixQ_def]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
  have h1 := hC j
  have h2 : 0 ≤ Real.sqrt (w j) := Real.sqrt_nonneg _
  have h3 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  positivity

/-- When `0 < R`, `∀ j, 0 < C j`, `∀ j, 0 < w j`, and `0 < z`, the top-left entry `∂²q/∂z²` of
`hessianMatrixQ C w z` is strictly positive. -/
theorem hessianMatrixQ_inl_inl_pos {R : ℕ} (hR : 0 < R) {C w : Fin R → ℝ} {z : ℝ}
    (hC : ∀ j : Fin R, 0 < C j) (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) :
    0 < hessianMatrixQ C w z (Sum.inl ()) (Sum.inl ()) := by
  rw [hessianMatrixQ_def]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
  refine mul_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hR⟩, Finset.mem_univ _⟩)
  have h1 := hC j
  have h2 : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr (hw j)
  have h3 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  positivity

/-- Exact vanishing of the Schur complement of the positive-definite diagonal block `D` in
`hessianMatrixQ C w z` for `∀ j, 0 < C j`, `∀ j, 0 < w j`, and `0 < z`. -/
theorem schurComplement_hessianMatrixQ_eq_zero {R : ℕ} {C w : Fin R → ℝ} {z : ℝ}
    (hC : ∀ j : Fin R, 0 < C j) (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) :
    ((1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z)) -
      ∑ j : Fin R, (-(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) ^ 2 /
        ((1 / 4 : ℝ) * C j * Real.sqrt z / (w j * Real.sqrt (w j))) = 0 := by
  rw [Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set sw := Real.sqrt (w j)
  set sz := Real.sqrt z
  have hsw : sw ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
  have hsz : sz ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hCj : C j ≠ 0 := (hC j).ne'
  have hw_sq : w j = sw ^ 2 := (Real.sq_sqrt (hw j).le).symm
  have hz_sq : z = sz ^ 2 := (Real.sq_sqrt hz.le).symm
  rw [hw_sq, hz_sq]
  field_simp [hsw, hsz, hCj]

/-- Sum-of-squares quadratic-form factorization of `hessianMatrixQ C w z` on `Unit ⊕ Fin R → ℝ`. -/
theorem dotProduct_mulVec_hessianMatrixQ {R : ℕ} (C : Fin R → ℝ) {w : Fin R → ℝ} {z : ℝ}
    (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) (v : Unit ⊕ Fin R → ℝ) :
    v ⬝ᵥ (hessianMatrixQ C w z *ᵥ v) =
      ∑ j : Fin R, ((1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) *
        (v (Sum.inl ()) * Real.sqrt (w j) / Real.sqrt z -
          v (Sum.inr j) * Real.sqrt z / Real.sqrt (w j)) ^ 2 := by
  rw [hessianMatrixQ_def, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  have hinl : (Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦
        (1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z))
      (Matrix.of fun (_ : Unit) j ↦ -(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z))
      (Matrix.of fun j (_ : Unit) ↦ -(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z))
      (Matrix.diagonal fun j ↦ (1 / 4 : ℝ) * C j * Real.sqrt z / (w j * Real.sqrt (w j))) *ᵥ v)
      (Sum.inl ()) =
      ((1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z)) * v (Sum.inl ()) +
        ∑ j : Fin R, (-(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) * v (Sum.inr j) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique]
  have hinr : ∀ j : Fin R, (Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦
        (1 / 4 : ℝ) * ∑ k : Fin R, C k * Real.sqrt (w k) / (z * Real.sqrt z))
      (Matrix.of fun (_ : Unit) k ↦ -(1 / 4 : ℝ) * C k / (Real.sqrt (w k) * Real.sqrt z))
      (Matrix.of fun k (_ : Unit) ↦ -(1 / 4 : ℝ) * C k / (Real.sqrt (w k) * Real.sqrt z))
      (Matrix.diagonal fun k ↦ (1 / 4 : ℝ) * C k * Real.sqrt z / (w k * Real.sqrt (w k))) *ᵥ v)
      (Sum.inr j) =
      (-(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) * v (Sum.inl ()) +
        ((1 / 4 : ℝ) * C j * Real.sqrt z / (w j * Real.sqrt (w j))) * v (Sum.inr j) := by
    intro j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change v (Sum.inl ()) * _ + ∑ j : Fin R, v (Sum.inr j) * _ = _
  rw [hinl]
  simp_rw [hinr]
  have hpull : v (Sum.inl ()) *
      (((1 / 4 : ℝ) * ∑ j : Fin R, C j * Real.sqrt (w j) / (z * Real.sqrt z)) * v (Sum.inl ()) +
        ∑ j : Fin R, (-(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) * v (Sum.inr j)) =
      ∑ j : Fin R,
        (v (Sum.inl ()) ^ 2 * ((1 / 4 : ℝ) * (C j * Real.sqrt (w j) / (z * Real.sqrt z))) +
          v (Sum.inl ()) * (-(1 / 4 : ℝ) * C j / (Real.sqrt (w j) * Real.sqrt z)) *
            v (Sum.inr j)) := by
    rw [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set sw := Real.sqrt (w j)
  set sz := Real.sqrt z
  have hsw : sw ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
  have hsz : sz ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hw_sq : w j = sw ^ 2 := (Real.sq_sqrt (hw j).le).symm
  have hz_sq : z = sz ^ 2 := (Real.sq_sqrt hz.le).symm
  rw [hw_sq, hz_sq]
  field_simp [hsw, hsz]
  ring

/-- Positive semidefiniteness of the Hessian matrix `hessianMatrixQ C w z` on the open positive
orthant (`∀ j, 0 ≤ C j`, `∀ j, 0 < w j`, `0 < z`). -/
theorem posSemidef_hessianMatrixQ {R : ℕ} {C w : Fin R → ℝ} {z : ℝ}
    (hC : ∀ j : Fin R, 0 ≤ C j) (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) :
    (hessianMatrixQ C w z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hessianMatrixQ C w z)
    fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (hessianMatrixQ C w z *ᵥ v)
  rw [dotProduct_mulVec_hessianMatrixQ C hw hz v]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 := hC j
  have h2 : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr (hw j)
  have h3 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  positivity

/-- First and second directional derivatives of `quadTermQ C` along any line
`(w + t • Δw, z + t * Δz)` through an interior point `(w, z)` (`∀ j, 0 < w j`, `0 < z`),
identifying `hessianMatrixQ C w z` with the exact second-derivative bilinear form of `quadTermQ`. -/
theorem hasDerivAt_quadTermQ_line {R : ℕ} (C : Fin R → ℝ) {w : Fin R → ℝ} {z : ℝ}
    (hw : ∀ j : Fin R, 0 < w j) (hz : 0 < z) (Δw : Fin R → ℝ) (Δz : ℝ) :
    HasDerivAt (fun t : ℝ ↦ quadTermQ C (fun j ↦ w j + t * Δw j) (z + t * Δz))
      (-∑ j : Fin R, C j *
        (Δz * Real.sqrt (w j) / (2 * Real.sqrt z) +
          Δw j * Real.sqrt z / (2 * Real.sqrt (w j)))) 0 ∧
    HasDerivAt
      (fun t : ℝ ↦ -∑ j : Fin R, C j *
        (Δz * Real.sqrt (w j + t * Δw j) / (2 * Real.sqrt (z + t * Δz)) +
          Δw j * Real.sqrt (z + t * Δz) / (2 * Real.sqrt (w j + t * Δw j))))
      (Sum.elim (fun _ : Unit ↦ Δz) Δw ⬝ᵥ
        (hessianMatrixQ C w z *ᵥ Sum.elim (fun _ : Unit ↦ Δz) Δw)) 0 := by
  have hz_lin : HasDerivAt (fun t : ℝ ↦ z + t * Δz) Δz 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const Δz |>.const_add z
  have hw_lin : ∀ j : Fin R, HasDerivAt (fun t : ℝ ↦ w j + t * Δw j) (Δw j) 0 := fun j ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Δw j) |>.const_add (w j)
  have hz0 : z + (0 : ℝ) * Δz = z := by ring
  have hw0 : ∀ j : Fin R, w j + (0 : ℝ) * Δw j = w j := fun j ↦ by ring
  have hz_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (z + t * Δz)) (Δz / (2 * Real.sqrt z)) 0 := by
    simpa only [hz0] using hz_lin.sqrt (hz0.symm ▸ hz.ne')
  have hw_sqrt : ∀ j : Fin R,
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (w j + t * Δw j)) (Δw j / (2 * Real.sqrt (w j))) 0 :=
    fun j ↦ by simpa only [hw0 j] using (hw_lin j).sqrt ((hw0 j).symm ▸ (hw j).ne')
  constructor
  · have hfn : (fun t : ℝ ↦ quadTermQ C (fun j ↦ w j + t * Δw j) (z + t * Δz)) =
        fun t ↦ -∑ j : Fin R, C j * (Real.sqrt (z + t * Δz) * Real.sqrt (w j + t * Δw j)) := by
      ext t
      rw [quadTermQ_def, neg_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).neg
    have hprod := (hz_sqrt.mul (hw_sqrt j)).const_mul (C j)
    refine hprod.congr_deriv ?_
    rw [hz0, hw0 j]
    ring
  · rw [dotProduct_mulVec_hessianMatrixQ C hw hz]
    have hsum_d := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
      have h2z_ne : 2 * Real.sqrt (z + (0 : ℝ) * Δz) ≠ 0 := by
        rw [hz0]; exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hz).ne'
      have h2w_ne : 2 * Real.sqrt (w j + (0 : ℝ) * Δw j) ≠ 0 := by
        rw [hw0 j]; exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hw j)).ne'
      have hd1 := ((hw_sqrt j).const_mul Δz).div (hz_sqrt.const_mul 2) h2z_ne
      have hd2 := (hz_sqrt.const_mul (Δw j)).div ((hw_sqrt j).const_mul 2) h2w_ne
      exact (hd1.add hd2).const_mul (C j)).neg
    refine hsum_d.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, hz0, hw0 j]
    set sw := Real.sqrt (w j)
    set sz := Real.sqrt z
    have hsw : sw ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    have hsz : sz ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    field_simp [hsw, hsz]
    ring

private lemma sqrt_convex_comb_ge {a b w₁ w₂ z₁ z₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    a * (Real.sqrt z₁ * Real.sqrt w₁) + b * (Real.sqrt z₂ * Real.sqrt w₂) ≤
      Real.sqrt (a * z₁ + b * z₂) * Real.sqrt (a * w₁ + b * w₂) := by
  rw [← Real.sqrt_mul (add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂))]
  refine Real.le_sqrt_of_sq_le ?_
  set sw₁ := Real.sqrt w₁
  set sw₂ := Real.sqrt w₂
  set sz₁ := Real.sqrt z₁
  set sz₂ := Real.sqrt z₂
  have hw₁_sq : w₁ = sw₁ ^ 2 := (Real.sq_sqrt hw₁).symm
  have hw₂_sq : w₂ = sw₂ ^ 2 := (Real.sq_sqrt hw₂).symm
  have hz₁_sq : z₁ = sz₁ ^ 2 := (Real.sq_sqrt hz₁).symm
  have hz₂_sq : z₂ = sz₂ ^ 2 := (Real.sq_sqrt hz₂).symm
  rw [hw₁_sq, hw₂_sq, hz₁_sq, hz₂_sq]
  have hdiff : (a * sz₁ ^ 2 + b * sz₂ ^ 2) * (a * sw₁ ^ 2 + b * sw₂ ^ 2) -
      (a * (sz₁ * sw₁) + b * (sz₂ * sw₂)) ^ 2 =
      a * b * (sw₁ * sz₂ - sw₂ * sz₁) ^ 2 := by ring
  linarith [show 0 ≤ a * b * (sw₁ * sz₂ - sw₂ * sz₁) ^ 2 by positivity]

/-- Joint convexity of `quadTermQ C (w, z) = -√z ∑_{j=1}^R C_j √w_j` on the nonnegative orthant
`{(w, z) | (∀ j, 0 ≤ w j) ∧ 0 ≤ z}` for `∀ j, 0 ≤ C j`. -/
theorem convexOn_quadTermQ {R : ℕ} {C : Fin R → ℝ} (hC : ∀ j : Fin R, 0 ≤ C j) :
    ConvexOn ℝ {p : (Fin R → ℝ) × ℝ | (∀ j : Fin R, 0 ≤ p.1 j) ∧ 0 ≤ p.2}
      (fun p ↦ quadTermQ C p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w₁, z₁⟩ ⟨hw₁, hz₁⟩ ⟨w₂, z₂⟩ ⟨hw₂, hz₂⟩ a b ha hb _
    exact ⟨fun j ↦ add_nonneg (mul_nonneg ha (hw₁ j)) (mul_nonneg hb (hw₂ j)),
      add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)⟩
  · rintro ⟨w₁, z₁⟩ ⟨hw₁, hz₁⟩ ⟨w₂, z₂⟩ ⟨hw₂, hz₂⟩ a b ha hb _
    dsimp only at hw₁ hz₁ hw₂ hz₂
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
      quadTermQ_def]
    have hrewrite : ∀ (w : Fin R → ℝ) (z : ℝ),
        -Real.sqrt z * ∑ j : Fin R, C j * Real.sqrt (w j) =
          -∑ j : Fin R, C j * (Real.sqrt z * Real.sqrt (w j)) := by
      intro w z
      rw [neg_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrewrite, hrewrite, hrewrite]
    have hge : a * (∑ j : Fin R, C j * (Real.sqrt z₁ * Real.sqrt (w₁ j))) +
        b * (∑ j : Fin R, C j * (Real.sqrt z₂ * Real.sqrt (w₂ j))) ≤
        ∑ j : Fin R, C j *
          (Real.sqrt (a * z₁ + b * z₂) * Real.sqrt (a * w₁ j + b * w₂ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      gcongr with j _
      have hcs := sqrt_convex_comb_ge ha hb (hw₁ j) (hw₂ j) hz₁ hz₂
      have hmul := mul_le_mul_of_nonneg_left hcs (hC j)
      linarith
    linarith

/-- Joint convexity of `quadTermQ C (w, z)` on the strictly positive orthant
`{(w, z) | (∀ j, 0 < w j) ∧ 0 < z}` for `∀ j, 0 < C j`. -/
theorem convexOn_quadTermQ_pos {R : ℕ} {C : Fin R → ℝ} (hC : ∀ j : Fin R, 0 < C j) :
    ConvexOn ℝ {p : (Fin R → ℝ) × ℝ | (∀ j : Fin R, 0 < p.1 j) ∧ 0 < p.2}
      (fun p ↦ quadTermQ C p.1 p.2) := by
  refine (convexOn_quadTermQ fun j ↦ (hC j).le).subset
    (fun p hp ↦ ⟨fun j ↦ (hp.1 j).le, hp.2.le⟩) ?_
  rintro ⟨w₁, z₁⟩ ⟨hw₁, hz₁⟩ ⟨w₂, z₂⟩ ⟨hw₂, hz₂⟩ a b ha hb hab
  have hab_pos : 0 < a ∨ 0 < b := by
    by_contra h
    push Not at h
    linarith
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hab_pos with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hw₁ j)) (mul_nonneg hb (hw₂ j).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hw₁ j).le) (mul_pos hb' (hw₂ j))
  · rcases hab_pos with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hz₁.le) (mul_pos hb' hz₂)

/-! ### 2. Convexity of `liftedObj`, Slater Point, Strong Duality, and KKT (`§3`, Lines 346–366) -/

/-- The lifted domain `liftedDomain N = {(w, z) | (∀ i, 0 ≤ w i) ∧ 0 < z}` is convex. -/
theorem convex_liftedDomain (N : ℕ) : Convex ℝ (liftedDomain N) := by
  rintro ⟨w₁, z₁⟩ hp₁ ⟨w₂, z₂⟩ hp₂ a b ha hb hab
  rw [mem_liftedDomain_iff] at hp₁ hp₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp₁.1 i)) (mul_nonneg hb (hp₂.1 i)), ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hp₂.2
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁.2) (mul_nonneg hb hp₂.2.le)

/-- Joint convexity of the lifted objective `liftedObj` on `liftedDomain N` when `∀ j, 0 ≤ lam j`.
-/
theorem convexOn_liftedObj {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j) (yTilde : Fin M → ℝ) :
    ConvexOn ℝ (liftedDomain N) (fun p ↦ liftedObj hRM hRN lam yTilde p.1 p.2) := by
  refine ⟨convex_liftedDomain N, ?_⟩
  rintro ⟨w₁, z₁⟩ hp₁ ⟨w₂, z₂⟩ hp₂ a b ha hb hab
  rw [mem_liftedDomain_iff] at hp₁ hp₂
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
    liftedObj_def]
  have hlog : a * Real.log z₁ + b * Real.log z₂ ≤ Real.log (a * z₁ + b * z₂) := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 hp₁.2 hp₂.2 ha hb hab
  have hMlog : -(1 / 2 : ℝ) * (M : ℝ) * Real.log (a * z₁ + b * z₂) ≤
      a * (-(1 / 2 : ℝ) * (M : ℝ) * Real.log z₁) +
        b * (-(1 / 2 : ℝ) * (M : ℝ) * Real.log z₂) := by
    have hM_nonneg : 0 ≤ (1 / 2 : ℝ) * (M : ℝ) := by positivity
    nlinarith
  have hsum_le : (∑ j : Fin R,
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * (a * z₁ + b * z₂) +
        lam j ^ 2 * (a * w₁ (Fin.castLE hRN j) + b * w₂ (Fin.castLE hRN j)) -
        2 * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt ((a * w₁ (Fin.castLE hRN j) + b * w₂ (Fin.castLE hRN j)) *
            (a * z₁ + b * z₂)))) ≤
      a * (∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z₁ +
          lam j ^ 2 * w₁ (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w₁ (Fin.castLE hRN j) * z₁))) +
      b * (∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z₂ +
          lam j ^ 2 * w₂ (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w₂ (Fin.castLE hRN j) * z₂))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    gcongr with j _
    have hcs := sqrt_convex_comb_ge ha hb (hp₁.1 (Fin.castLE hRN j))
      (hp₂.1 (Fin.castLE hRN j)) hp₁.2.le hp₂.2.le
    rw [← Real.sqrt_mul hp₁.2.le, ← Real.sqrt_mul hp₂.2.le,
      ← Real.sqrt_mul (add_nonneg (mul_nonneg ha hp₁.2.le) (mul_nonneg hb hp₂.2.le)),
      mul_comm z₁, mul_comm z₂, mul_comm (a * z₁ + b * z₂)] at hcs
    have hcoeff : 0 ≤ |yTilde (Fin.castLE hRM j)| * lam j :=
      mul_nonneg (abs_nonneg _) (hlam j)
    have hmul := mul_le_mul_of_nonneg_left hcs hcoeff
    linarith
  linarith

/-- Slater constraint qualification: for `0 < σeSq` and `0 < σepsSq`, there exists a strictly
interior feasible point `(w₀, z₀)` with `∀ i, 0 < w₀ i`, `0 < z₀`, and
`IsLiftedFeasible σeSq σepsSq w₀ z₀`. -/
theorem exists_slater_liftedFeasible {N : ℕ} {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) :
    ∃ w₀ : Fin N → ℝ, ∃ z₀ : ℝ,
      (∀ i : Fin N, 0 < w₀ i) ∧ 0 < z₀ ∧ IsLiftedFeasible σeSq σepsSq w₀ z₀ := by
  let w₀ : Fin N → ℝ := fun _ ↦ 1 / (((N : ℝ) + 1) * σeSq)
  let z₀ : ℝ := 1 / (((N : ℝ) + 1) * σepsSq)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hw₀_pos : ∀ i : Fin N, 0 < w₀ i := fun _ ↦ by dsimp [w₀]; positivity
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; positivity
  refine ⟨w₀, z₀, hw₀_pos, hz₀_pos, (isLiftedFeasible_iff _ _ _ _).mpr ⟨hz₀_pos,
    fun i ↦ (hw₀_pos i).le, ?_⟩⟩
  simp only [w₀, z₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN1.ne', hσe.ne', hσeps.ne']

/-- Every interior KKT point (`IsInteriorKKT`) satisfies `IsGeneralKKT`. -/
theorem isGeneralKKT_of_isInteriorKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (h : IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq w z ν η) :
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η := by
  rw [isInteriorKKT_def] at h
  rcases h with ⟨hfeas, hw_pos, hη, hcomp, hstat_R, hstat_tail, hstat_z⟩
  rw [isGeneralKKT_def]
  exact ⟨hfeas, hη, hcomp, fun j ↦ Or.inl ⟨hw_pos j, hstat_R j⟩, hstat_tail, hstat_z⟩

private lemma sum_fin_split {K R : ℕ} (hRK : R ≤ K) (f : Fin K → ℝ) :
    ∑ i : Fin K, f i =
      (∑ j : Fin R, f (Fin.castLE hRK j)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ R ≤ (i : ℕ)), f i := by
  have hpref : (∑ j : Fin R, f (Fin.castLE hRK j)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < R), f i := by
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hRK j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ (Fin.castLE_injective hRK) h)
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have htail : Finset.univ.filter (fun i : Fin K ↦ R ≤ (i : ℕ)) =
      Finset.univ.filter (fun i : Fin K ↦ ¬ (i : ℕ) < R) := by
    ext i; simp
  rw [hpref, htail, Finset.sum_filter_add_sum_filter_not]

/-- Exact Lagrangian minimization under `IsGeneralKKT`: for `∀ j, 0 ≤ lam j`, `(wStar, zStar)`
minimizes `liftedLagrangian ... νStar ηStar` over the entire `liftedDomain N`, with Lagrangian
value equal to `liftedObj ... wStar zStar`. -/
theorem liftedLagrangian_ge_of_isGeneralKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j)
    {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {wStar : Fin N → ℝ} {zStar νStar : ℝ} {ηStar : Fin N → ℝ}
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar) :
    liftedLagrangian hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar =
      liftedObj hRM hRN lam yTilde wStar zStar ∧
    ∀ w z, (w, z) ∈ liftedDomain N →
      liftedLagrangian hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar ≤
        liftedLagrangian hRM hRN lam yTilde σeSq σepsSq w z νStar ηStar := by
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, _, hcomp, hstat_R, hstat_tail, hstat_z⟩
  rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨hzStar, hwStar, hconsStar⟩
  have hLagStar : liftedLagrangian hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar =
      liftedObj hRM hRN lam yTilde wStar zStar := by
    rw [liftedLagrangian_def, hconsStar, sub_self, mul_zero, add_zero,
      Finset.sum_eq_zero fun i _ ↦ hcomp i, sub_zero]
  refine ⟨hLagStar, fun w z hp ↦ ?_⟩
  rw [hLagStar]
  rcases (mem_liftedDomain_iff).mp hp with ⟨hw, hz⟩
  dsimp only at hw hz
  let a : Fin R → ℝ := fun j ↦
    (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt zStar /
      Real.sqrt (wStar (Fin.castLE hRN j))
  let b : Fin R → ℝ := fun j ↦
    (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (wStar (Fin.castLE hRN j)) /
      Real.sqrt zStar
  have hstat_a : ∀ j : Fin R,
      (1 / 2 : ℝ) * lam j ^ 2 - a j + νStar * σeSq - ηStar (Fin.castLE hRN j) = 0 := by
    intro j
    rcases hstat_R j with ⟨_, hst⟩ | ⟨_, hy0, hst⟩
    · exact hst
    · have ha0 : a j = 0 := by simp [a, hy0]
      linarith
  have hsqrt_ineq : ∀ j : Fin R,
      -a j * (w (Fin.castLE hRN j) - wStar (Fin.castLE hRN j)) - b j * (z - zStar) ≤
        -|yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z) +
          |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (wStar (Fin.castLE hRN j) * zStar) := by
    intro j
    rcases hstat_R j with ⟨hwj_pos, _⟩ | ⟨_, hy0, _⟩
    · set sw := Real.sqrt (w (Fin.castLE hRN j))
      set sws := Real.sqrt (wStar (Fin.castLE hRN j))
      set sz := Real.sqrt z
      set szs := Real.sqrt zStar
      have hsws_pos : 0 < sws := Real.sqrt_pos.mpr hwj_pos
      have hszs_pos : 0 < szs := Real.sqrt_pos.mpr hzStar
      have hid : (-|yTilde (Fin.castLE hRM j)| * lam j * (sw * sz) +
            |yTilde (Fin.castLE hRM j)| * lam j * (sws * szs)) -
          (-a j * (sw ^ 2 - sws ^ 2) - b j * (sz ^ 2 - szs ^ 2)) =
          |yTilde (Fin.castLE hRM j)| * lam j *
            (sw * szs - sws * sz) ^ 2 / (2 * sws * szs) := by
        dsimp only [a, b]
        field_simp [hsws_pos.ne', hszs_pos.ne']
        ring
      have hge0 : 0 ≤ (-|yTilde (Fin.castLE hRM j)| * lam j * (sw * sz) +
            |yTilde (Fin.castLE hRM j)| * lam j * (sws * szs)) -
          (-a j * (sw ^ 2 - sws ^ 2) - b j * (sz ^ 2 - szs ^ 2)) := by
        rw [hid]
        have hlamj := hlam j
        positivity
      have h1 : sw ^ 2 = w (Fin.castLE hRN j) := Real.sq_sqrt (hw (Fin.castLE hRN j))
      have h2 : sws ^ 2 = wStar (Fin.castLE hRN j) := Real.sq_sqrt hwj_pos.le
      have h3 : sz ^ 2 = z := Real.sq_sqrt hz.le
      have h4 : szs ^ 2 = zStar := Real.sq_sqrt hzStar.le
      have h5 : sw * sz = Real.sqrt (w (Fin.castLE hRN j) * z) :=
        (Real.sqrt_mul (hw (Fin.castLE hRN j)) z).symm
      have h6 : sws * szs = Real.sqrt (wStar (Fin.castLE hRN j) * zStar) :=
        (Real.sqrt_mul hwj_pos.le zStar).symm
      rw [h1, h2, h3, h4, h5, h6] at hge0
      linarith
    · simp [a, b, hy0]
  have hlog_ineq : -((1 / 2 : ℝ) * (M : ℝ) / zStar) * (z - zStar) ≤
      -(1 / 2 : ℝ) * (M : ℝ) * Real.log z + (1 / 2 : ℝ) * (M : ℝ) * Real.log zStar := by
    have hlog_div : Real.log z - Real.log zStar ≤ (z - zStar) / zStar := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hz hzStar)
      rw [Real.log_div hz.ne' hzStar.ne'] at h1
      have h2 : z / zStar - 1 = (z - zStar) / zStar := by
        field_simp [hzStar.ne']
      linarith
    have hM_nonneg : 0 ≤ (1 / 2 : ℝ) * (M : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog_div hM_nonneg
    linarith [show (1 / 2 : ℝ) * (M : ℝ) * ((z - zStar) / zStar) =
      ((1 / 2 : ℝ) * (M : ℝ) / zStar) * (z - zStar) by ring]
  have hw_lin : νStar * ((∑ i : Fin N, σeSq * w i) + σepsSq * z - 1) -
        ∑ i : Fin N, ηStar i * w i =
      (∑ i : Fin N, (νStar * σeSq - ηStar i) * (w i - wStar i)) +
        νStar * σepsSq * (z - zStar) := by
    have hcomp_sum : ∑ i : Fin N, ηStar i * wStar i = 0 := Finset.sum_eq_zero fun i _ ↦ hcomp i
    have h1 : (∑ i : Fin N, (νStar * σeSq - ηStar i) * (w i - wStar i)) =
        νStar * (∑ i : Fin N, σeSq * w i) - νStar * (∑ i : Fin N, σeSq * wStar i) -
          (∑ i : Fin N, ηStar i * w i) + ∑ i : Fin N, ηStar i * wStar i := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hcomp_sum, ← hconsStar]
    ring
  rw [liftedLagrangian_def]
  have hrhs_eq : liftedObj hRM hRN lam yTilde w z +
      νStar * ((∑ i : Fin N, σeSq * w i) + σepsSq * z - 1) - ∑ i : Fin N, ηStar i * w i =
      liftedObj hRM hRN lam yTilde w z +
        (νStar * ((∑ i : Fin N, σeSq * w i) + σepsSq * z - 1) - ∑ i : Fin N, ηStar i * w i) := by
    ring
  rw [hrhs_eq, hw_lin, liftedObj_def, liftedObj_def,
    sum_fin_split hRN (fun i ↦ (νStar * σeSq - ηStar i) * (w i - wStar i))]
  have htail_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)),
      (νStar * σeSq - ηStar i) * (w i - wStar i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hstat_tail i (Finset.mem_filter.mp hi).2, zero_mul]
  rw [htail_zero, add_zero]
  have hsum_R : (∑ j : Fin R,
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z + lam j ^ 2 * w (Fin.castLE hRN j) -
        2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z))) -
      (∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * zStar +
          lam j ^ 2 * wStar (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (wStar (Fin.castLE hRN j) * zStar))) +
      (∑ j : Fin R,
        (νStar * σeSq - ηStar (Fin.castLE hRN j)) *
          (w (Fin.castLE hRN j) - wStar (Fin.castLE hRN j))) ≥
      ((∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) - ∑ j : Fin R, b j) *
        (z - zStar) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    gcongr with j _
    have hst := hstat_a j
    have hsq := hsqrt_ineq j
    linarith [show ((1 / 2 : ℝ) * lam j ^ 2 - a j + νStar * σeSq - ηStar (Fin.castLE hRN j)) *
      (w (Fin.castLE hRN j) - wStar (Fin.castLE hRN j)) = 0 by rw [hst, zero_mul]]
  have hstat_z' : ((∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) - ∑ j : Fin R, b j +
      (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / zStar + νStar * σepsSq) *
      (z - zStar) = 0 := by
    rw [hstat_z, zero_mul]
  linarith

/-- Under `IsGeneralKKT`, the dual function `liftedDualObj` at `(νStar, ηStar)` attains the finite
primal objective value `(liftedObj ... wStar zStar : EReal)`. -/
theorem liftedDualObj_eq_of_isGeneralKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j)
    {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {wStar : Fin N → ℝ} {zStar νStar : ℝ} {ηStar : Fin N → ℝ}
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar) :
    liftedDualObj hRM hRN lam yTilde σeSq σepsSq νStar ηStar =
      (liftedObj hRM hRN lam yTilde wStar zStar : EReal) := by
  obtain ⟨hLagStar, hmin⟩ := liftedLagrangian_ge_of_isGeneralKKT hlam hKKT
  have hfeas := ((isGeneralKKT_def hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar).mp
    hKKT).1
  rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨hzStar, hwStar, _⟩
  rw [liftedDualObj_def]
  refine le_antisymm ?_ ?_
  · rw [← hLagStar]
    exact sInf_le ⟨(wStar, zStar), (mem_liftedDomain_iff).mpr ⟨hwStar, hzStar⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨⟨w, z⟩, hp, rfl⟩
    rw [← hLagStar, EReal.coe_le_coe_iff]
    exact hmin w z hp

/-- Weak Lagrangian duality for the lifted convex problem: for any lifted-feasible `(w, z)` and
dual-feasible `(ν, η)` (`∀ i, 0 ≤ η i`), `liftedDualObj ... ν η ≤ liftedObj ... w z`. -/
theorem weak_duality_lifted {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z : ℝ} (hw : IsLiftedFeasible σeSq σepsSq w z)
    (ν : ℝ) {η : Fin N → ℝ} (hη : ∀ i : Fin N, 0 ≤ η i) :
    liftedDualObj hRM hRN lam yTilde σeSq σepsSq ν η ≤
      (liftedObj hRM hRN lam yTilde w z : EReal) := by
  rcases (isLiftedFeasible_iff _ _ _ _).mp hw with ⟨hz, hw_nonneg, hcons⟩
  have hle : liftedDualObj hRM hRN lam yTilde σeSq σepsSq ν η ≤
      (liftedLagrangian hRM hRN lam yTilde σeSq σepsSq w z ν η : EReal) := by
    rw [liftedDualObj_def]
    exact sInf_le ⟨(w, z), (mem_liftedDomain_iff).mpr ⟨hw_nonneg, hz⟩, rfl⟩
  refine hle.trans ?_
  rw [EReal.coe_le_coe_iff, liftedLagrangian_def, hcons, sub_self, mul_zero, add_zero]
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, η i * w i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη i) (hw_nonneg i)
  linarith

/-- KKT sufficiency: any primal-dual tuple satisfying `IsGeneralKKT` (with `∀ j, 0 ≤ lam j`) is
globally primal optimal (`IsLiftedOptimal`). -/
theorem isLiftedOptimal_of_isGeneralKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j)
    {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {wStar : Fin N → ℝ} {zStar νStar : ℝ} {ηStar : Fin N → ℝ}
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar := by
  have hKKT' := (isGeneralKKT_def hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar).mp hKKT
  rcases hKKT' with ⟨hfeas, hη, _⟩
  refine (isLiftedOptimal_iff _ _ _ _ _ _ _ _).mpr ⟨hfeas, fun w z hw ↦ ?_⟩
  rw [← EReal.coe_le_coe_iff, ← liftedDualObj_eq_of_isGeneralKKT hlam hKKT]
  exact weak_duality_lifted hRM hRN lam yTilde hw νStar hη

/-- Interior KKT sufficiency: any primal-dual tuple satisfying `IsInteriorKKT` (with
`∀ j, 0 ≤ lam j`) is globally primal optimal (`IsLiftedOptimal`). -/
theorem isLiftedOptimal_of_isInteriorKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 ≤ lam j)
    {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {wStar : Fin N → ℝ} {zStar νStar : ℝ} {ηStar : Fin N → ℝ}
    (hKKT : IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar :=
  isLiftedOptimal_of_isGeneralKKT hlam (isGeneralKKT_of_isInteriorKKT hKKT)

/-- Existence of a global optimal solution `(wStar, zStar)` to the lifted convex problem whenever
`1 ≤ M`, `0 < σeSq`, and `0 < σepsSq`. -/
theorem exists_isLiftedOptimal {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) :
    ∃ wStar : Fin N → ℝ, ∃ zStar : ℝ,
      IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar := by
  obtain ⟨w₀, z₀, _, _, hfeas₀⟩ := exists_slater_liftedFeasible (N := N) hσe hσeps
  let B : ℝ := liftedObj hRM hRN lam yTilde w₀ z₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hz₀ : 0 < z₀ := ((isLiftedFeasible_iff _ _ _ _).mp hfeas₀).1
  let δ : ℝ := min z₀ (Real.exp (-2 * (|B| + 1) / (M : ℝ)))
  have hδ_pos : 0 < δ := lt_min hz₀ (Real.exp_pos _)
  have hlower : ∀ (w : Fin N → ℝ) (z : ℝ), (∀ i, 0 ≤ w i) → 0 < z →
      -(1 / 2 : ℝ) * (M : ℝ) * Real.log z ≤ liftedObj hRM hRN lam yTilde w z := by
    intro w z hw hz
    rw [liftedObj_def]
    have hsum_nn : 0 ≤ ∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z + lam j ^ 2 * w (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z)) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hsq : yTilde (Fin.castLE hRM j) ^ 2 * z + lam j ^ 2 * w (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (w (Fin.castLE hRN j) * z) =
          (|yTilde (Fin.castLE hRM j)| * Real.sqrt z -
            lam j * Real.sqrt (w (Fin.castLE hRN j))) ^ 2 := by
        rw [Real.sqrt_mul (hw (Fin.castLE hRN j))]
        set sw := Real.sqrt (w (Fin.castLE hRN j))
        set sz := Real.sqrt z
        have h1 : yTilde (Fin.castLE hRM j) ^ 2 = |yTilde (Fin.castLE hRM j)| ^ 2 := (sq_abs _).symm
        have h2 : z = sz ^ 2 := (Real.sq_sqrt hz.le).symm
        have h3 : w (Fin.castLE hRN j) = sw ^ 2 := (Real.sq_sqrt (hw (Fin.castLE hRN j))).symm
        rw [h1, h2, h3]
        ring
      rw [hsq]
      positivity
    have htail_nn : 0 ≤ (1 / 2 : ℝ) * tailNormSq R yTilde * z := by
      rw [tailNormSq_def]
      have htnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R ≤ (i : ℕ)), yTilde i ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    linarith
  have hbounds : ∀ (w : Fin N → ℝ) (z : ℝ), IsLiftedFeasible σeSq σepsSq w z →
      (∀ i, w i ≤ 1 / σeSq) ∧ z ≤ 1 / σepsSq := by
    intro w z hfeas
    rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨hz, hw, hcons⟩
    have hsum_nn : 0 ≤ ∑ k : Fin N, σeSq * w k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg hσe.le (hw k)
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi_le : σeSq * w i ≤ ∑ k : Fin N, σeSq * w k :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg hσe.le (hw k)) (Finset.mem_univ i)
      have hwi : σeSq * w i ≤ 1 := by linarith [mul_pos hσeps hz]
      rwa [le_div_iff₀' hσe]
    · have hz_le : σepsSq * z ≤ 1 := by linarith
      rwa [le_div_iff₀' hσeps]
  let box : Set ((Fin N → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) (1 / σeSq)) ×ˢ Set.Icc δ (1 / σepsSq)
  let hyp : Set ((Fin N → ℝ) × ℝ) :=
    {p | (∑ i : Fin N, σeSq * p.1 i) + σepsSq * p.2 = 1}
  let K : Set ((Fin N → ℝ) × ℝ) := box ∩ hyp
  have hK_compact : IsCompact K := by
    have hbox : IsCompact box :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    have hhyp : IsClosed hyp := isClosed_eq (by fun_prop) continuous_const
    exact hbox.inter_right hhyp
  have hw₀_mem : (w₀, z₀) ∈ K := by
    obtain ⟨hw_ub, hz_ub⟩ := hbounds w₀ z₀ hfeas₀
    rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas₀ with ⟨_, hw₀_nn, hcons₀⟩
    exact ⟨⟨fun i _ ↦ ⟨hw₀_nn i, hw_ub i⟩, ⟨min_le_left _ _, hz_ub⟩⟩, hcons₀⟩
  have hcont : ContinuousOn (fun p : (Fin N → ℝ) × ℝ ↦ liftedObj hRM hRN lam yTilde p.1 p.2) K := by
    intro p hp
    have hpz_ne : p.2 ≠ 0 := (lt_of_lt_of_le hδ_pos hp.1.2.1).ne'
    have hca :
        ContinuousAt (fun q : (Fin N → ℝ) × ℝ ↦ liftedObj hRM hRN lam yTilde q.1 q.2) p := by
      simp only [liftedObj_def]
      refine ContinuousAt.sub (ContinuousAt.add ?_ (by fun_prop)) ?_
      · exact Continuous.continuousAt (by fun_prop)
      · exact
          continuousAt_const.mul ((Real.continuousAt_log hpz_ne).comp_of_eq continuousAt_snd rfl)
    exact hca.continuousWithinAt
  obtain ⟨⟨wStar, zStar⟩, hStar_mem, hStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨(w₀, z₀), hw₀_mem⟩ hcont
  have hStar_feas : IsLiftedFeasible σeSq σepsSq wStar zStar :=
    (isLiftedFeasible_iff _ _ _ _).mpr
      ⟨lt_of_lt_of_le hδ_pos hStar_mem.1.2.1, fun i ↦ (hStar_mem.1.1 i trivial).1, hStar_mem.2⟩
  refine ⟨wStar, zStar,
    (isLiftedOptimal_iff _ _ _ _ _ _ _ _).mpr ⟨hStar_feas, fun w z hwz ↦ ?_⟩⟩
  by_cases hz_ge : δ ≤ z
  · obtain ⟨hw_ub, hz_ub⟩ := hbounds w z hwz
    rcases (isLiftedFeasible_iff _ _ _ _).mp hwz with ⟨_, hw_nn, hcons⟩
    exact isMinOn_iff.mp hStar_min (w, z)
      ⟨⟨fun i _ ↦ ⟨hw_nn i, hw_ub i⟩, ⟨hz_ge, hz_ub⟩⟩, hcons⟩
  · push Not at hz_ge
    rcases (isLiftedFeasible_iff _ _ _ _).mp hwz with ⟨hz_pos, hw_nn, _⟩
    have hz_lt_exp : z < Real.exp (-2 * (|B| + 1) / (M : ℝ)) :=
      lt_of_lt_of_le hz_ge (min_le_right _ _)
    have hlog_lt : Real.log z < -2 * (|B| + 1) / (M : ℝ) := by
      simpa only [Real.log_exp] using Real.log_lt_log hz_pos hz_lt_exp
    have hbig : |B| + 1 < -(1 / 2 : ℝ) * (M : ℝ) * Real.log z := by
      have hmul := mul_lt_mul_of_pos_left hlog_lt
        (show (0 : ℝ) < (1 / 2 : ℝ) * (M : ℝ) by positivity)
      have hrhs : (1 / 2 : ℝ) * (M : ℝ) * (-2 * (|B| + 1) / (M : ℝ)) = -(|B| + 1) := by
        field_simp [hM_pos.ne']
      linarith
    have hB_ge : liftedObj hRM hRN lam yTilde wStar zStar ≤ B :=
      isMinOn_iff.mp hStar_min (w₀, z₀) hw₀_mem
    have hB_le : B ≤ |B| := le_abs_self B
    linarith [hlower w z hw_nn hz_pos]

private lemma isLiftedFeasible_update_sub {N : ℕ} {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) {wStar : Fin N → ℝ} {zStar : ℝ}
    (hfeas : IsLiftedFeasible σeSq σepsSq wStar zStar) (i : Fin N) {t : ℝ}
    (hwt : 0 ≤ wStar i + t) (hzt : t < zStar / (σeSq / σepsSq)) :
    IsLiftedFeasible σeSq σepsSq (Function.update wStar i (wStar i + t))
      (zStar - (σeSq / σepsSq) * t) := by
  rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨_, hwStar, hconsStar⟩
  have hr_pos : 0 < σeSq / σepsSq := div_pos hσe hσeps
  have hzt_pos : 0 < zStar - (σeSq / σepsSq) * t := by
    have := (lt_div_iff₀' hr_pos).mp hzt
    linarith
  refine (isLiftedFeasible_iff _ _ _ _).mpr ⟨hzt_pos, fun k ↦ ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki; simpa using hwt
    · simp [hki, hwStar k]
  · have hsum_upd : (∑ k : Fin N, σeSq * Function.update wStar i (wStar i + t) k) =
        (∑ k : Fin N, σeSq * wStar k) + σeSq * t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k ↦ σeSq * wStar k) (Finset.mem_univ i)]
      have heq : (∑ k ∈ Finset.univ.erase i, σeSq * Function.update wStar i (wStar i + t) k) =
          ∑ k ∈ Finset.univ.erase i, σeSq * wStar k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
      simp [heq]
      ring
    rw [hsum_upd]
    have hcancel : σepsSq * (zStar - σeSq / σepsSq * t) = σepsSq * zStar - σeSq * t := by
      field_simp [hσeps.ne']
    linarith

/-- Strict positivity of active-mode primal variables: if `(wStar, zStar)` is lifted-optimal,
`0 < σeSq`, `0 < σepsSq`, `0 < lam j`, and `yTilde_j ≠ 0`, then `0 < wStar_j`. -/
theorem w_pos_of_isLiftedOptimal_of_yTilde_ne_zero {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {wStar : Fin N → ℝ} {zStar : ℝ}
    (hOpt : IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar)
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) {j : Fin R}
    (hlamj : 0 < lam j) (hyj : yTilde (Fin.castLE hRM j) ≠ 0) :
    0 < wStar (Fin.castLE hRN j) := by
  classical
  rcases (isLiftedOptimal_iff _ _ _ _ _ _ _ _).mp hOpt with ⟨hfeas, hmin⟩
  rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨hzStar, hwStar, _⟩
  let i₀ : Fin N := Fin.castLE hRN j
  by_contra hnotpos
  have hw0 : wStar i₀ = 0 := le_antisymm (not_lt.mp hnotpos) (hwStar i₀)
  let r : ℝ := σeSq / σepsSq
  have hr_pos : 0 < r := div_pos hσe hσeps
  let εMax : ℝ := zStar / (2 * r)
  have hεMax_pos : 0 < εMax := div_pos hzStar (by positivity)
  let Ksum : ℝ := ∑ k ∈ Finset.univ.erase j,
    |yTilde (Fin.castLE hRM k)| * |lam k| * Real.sqrt (wStar (Fin.castLE hRN k)) * r /
      Real.sqrt zStar
  let K : ℝ := (1 / 2 : ℝ) * lam j ^ 2 + Ksum + (M : ℝ) * r / zStar
  have hK_pos : 0 < K := by
    have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun k _ ↦ by
      have := Real.sqrt_pos.mpr hzStar
      positivity
    have hM_nn : 0 ≤ (M : ℝ) * r / zStar := by positivity
    have hlam_pos : 0 < (1 / 2 : ℝ) * lam j ^ 2 := by positivity
    dsimp only [K]
    linarith
  let c : ℝ := |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (zStar / 2)
  have hc_pos : 0 < c := by
    have habs : 0 < |yTilde (Fin.castLE hRM j)| := abs_pos.mpr hyj
    have hsz : 0 < Real.sqrt (zStar / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  let ε : ℝ := min εMax ((c / (2 * K)) ^ 2)
  have hε_pos : 0 < ε := lt_min hεMax_pos (by positivity)
  have hε_le_max : ε ≤ εMax := min_le_left _ _
  let wε : Fin N → ℝ := Function.update wStar i₀ ε
  let zε : ℝ := zStar - r * ε
  have hzε_ge : zStar / 2 ≤ zε := by
    have h1 : r * ε ≤ zStar / 2 := by
      have := mul_le_mul_of_nonneg_left hε_le_max hr_pos.le
      have hr_eq : r * εMax = zStar / 2 := by dsimp [εMax]; field_simp [hr_pos.ne']
      linarith
    linarith
  have hzε_pos : 0 < zε := lt_of_lt_of_le (half_pos hzStar) hzε_ge
  have hwε_feas : IsLiftedFeasible σeSq σepsSq wε zε := by
    have hzt : ε < zStar / r := by
      have hmax_lt : εMax < zStar / r := by
        dsimp only [εMax]
        have hpos : 0 < zStar / r := div_pos hzStar hr_pos
        have : zStar / (2 * r) = (zStar / r) / 2 := by ring
        linarith
      exact lt_of_le_of_lt hε_le_max hmax_lt
    simpa only [wε, zε, r, hw0, zero_add] using
      isLiftedFeasible_update_sub hσe hσeps hfeas i₀ (by rw [hw0, zero_add]; exact hε_pos.le) hzt
  have hdiff_le : liftedObj hRM hRN lam yTilde wε zε -
      liftedObj hRM hRN lam yTilde wStar zStar ≤ K * ε - c * Real.sqrt ε := by
    rw [liftedObj_def, liftedObj_def]
    have htail_le : (1 / 2 : ℝ) * tailNormSq R yTilde * zε -
        (1 / 2 : ℝ) * tailNormSq R yTilde * zStar ≤ 0 := by
      have htnn : 0 ≤ tailNormSq R yTilde := by
        rw [tailNormSq_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hz_diff : zε - zStar = -(r * ε) := by ring
      nlinarith [mul_pos hr_pos hε_pos]
    have hlog_le : -(1 / 2 : ℝ) * (M : ℝ) * Real.log zε -
        (-(1 / 2 : ℝ) * (M : ℝ) * Real.log zStar) ≤ ((M : ℝ) * r / zStar) * ε := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hzStar hzε_pos)
      rw [Real.log_div hzStar.ne' hzε_pos.ne'] at h1
      have h2 : zStar / zε - 1 = r * ε / zε := by
        have hz_sub : zStar - zε = r * ε := by dsimp only [zε]; ring
        rw [div_sub_one hzε_pos.ne', hz_sub]
      have h3 : r * ε / zε ≤ 2 * r * ε / zStar := by
        rw [div_le_div_iff₀ hzε_pos hzStar]
        nlinarith [mul_pos hr_pos hε_pos]
      have hM_nn : 0 ≤ (1 / 2 : ℝ) * (M : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) hM_nn
      linarith [show (1 / 2 : ℝ) * (M : ℝ) * (2 * r * ε / zStar) = ((M : ℝ) * r / zStar) * ε by
        ring]
    have hsum_split : (∑ k : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM k) ^ 2 * zε + lam k ^ 2 * wε (Fin.castLE hRN k) -
          2 * |yTilde (Fin.castLE hRM k)| * lam k * Real.sqrt (wε (Fin.castLE hRN k) * zε))) -
        (∑ k : Fin R,
          (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM k) ^ 2 * zStar +
            lam k ^ 2 * wStar (Fin.castLE hRN k) -
            2 * |yTilde (Fin.castLE hRM k)| * lam k *
              Real.sqrt (wStar (Fin.castLE hRN k) * zStar))) ≤
        (1 / 2 : ℝ) * lam j ^ 2 * ε - c * Real.sqrt ε + Ksum * ε := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj_le : (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * zε +
            lam j ^ 2 * wε (Fin.castLE hRN j) -
            2 * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt (wε (Fin.castLE hRN j) * zε)) -
          (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * zStar +
            lam j ^ 2 * wStar (Fin.castLE hRN j) -
            2 * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (wStar (Fin.castLE hRN j) * zStar)) ≤
          (1 / 2 : ℝ) * lam j ^ 2 * ε - c * Real.sqrt ε := by
        have hwε_j : wε (Fin.castLE hRN j) = ε := by simp [wε, i₀]
        have hwStar_j : wStar (Fin.castLE hRN j) = 0 := hw0
        simp only [hwε_j, hwStar_j, zero_mul, Real.sqrt_zero, mul_zero, add_zero, sub_zero]
        have hy_le : yTilde (Fin.castLE hRM j) ^ 2 * (zε - zStar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by dsimp [zε]; nlinarith)
        have hsqrt_ge : Real.sqrt (zStar / 2) * Real.sqrt ε ≤ Real.sqrt (ε * zε) := by
          rw [Real.sqrt_mul hε_pos.le, mul_comm (Real.sqrt ε)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hzε_ge) (Real.sqrt_nonneg _)
        have hcoeff_nn : 0 ≤ |yTilde (Fin.castLE hRM j)| * lam j :=
          mul_nonneg (abs_nonneg _) hlamj.le
        have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hcoeff_nn
        dsimp only [c]
        linarith
      have herase_le : (∑ k ∈ Finset.univ.erase j,
          ((1 / 2 : ℝ) * (yTilde (Fin.castLE hRM k) ^ 2 * zε + lam k ^ 2 * wε (Fin.castLE hRN k) -
              2 * |yTilde (Fin.castLE hRM k)| * lam k * Real.sqrt (wε (Fin.castLE hRN k) * zε)) -
            (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM k) ^ 2 * zStar +
              lam k ^ 2 * wStar (Fin.castLE hRN k) -
              2 * |yTilde (Fin.castLE hRM k)| * lam k *
                Real.sqrt (wStar (Fin.castLE hRN k) * zStar)))) ≤ Ksum * ε := by
        dsimp only [Ksum]
        rw [Finset.sum_mul]
        gcongr with k hk
        have hne : Fin.castLE hRN k ≠ i₀ := fun h ↦
          (Finset.ne_of_mem_erase hk) ((Fin.castLE_injective hRN) h)
        have hwε_k : wε (Fin.castLE hRN k) = wStar (Fin.castLE hRN k) :=
          Function.update_of_ne hne _ _
        rw [hwε_k]
        have hy_le : (1 / 2 : ℝ) * yTilde (Fin.castLE hRM k) ^ 2 * (zε - zStar) ≤ 0 := by
          have : 0 ≤ (1 / 2 : ℝ) * yTilde (Fin.castLE hRM k) ^ 2 := by positivity
          have : zε - zStar ≤ 0 := by dsimp [zε]; nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos ‹_› ‹_›
        have hsz_diff : Real.sqrt zStar - Real.sqrt zε ≤ r * ε / Real.sqrt zStar := by
          have hsz_sum_pos : 0 < Real.sqrt zStar + Real.sqrt zε :=
            add_pos (Real.sqrt_pos.mpr hzStar) (Real.sqrt_pos.mpr hzε_pos)
          have hident : (Real.sqrt zStar - Real.sqrt zε) * (Real.sqrt zStar + Real.sqrt zε) =
              r * ε := by
            calc
              (Real.sqrt zStar - Real.sqrt zε) * (Real.sqrt zStar + Real.sqrt zε)
                  = Real.sqrt zStar ^ 2 - Real.sqrt zε ^ 2 := by ring
              _ = zStar - zε := by rw [Real.sq_sqrt hzStar.le, Real.sq_sqrt hzε_pos.le]
              _ = r * ε := by dsimp [zε]; ring
          calc
            Real.sqrt zStar - Real.sqrt zε
                = r * ε / (Real.sqrt zStar + Real.sqrt zε) := by
                  rw [← hident, mul_div_cancel_right₀ _ hsz_sum_pos.ne']
            _ ≤ r * ε / Real.sqrt zStar := by
                  refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hzStar) ?_
                  linarith [Real.sqrt_nonneg zε]
        rw [Real.sqrt_mul (hwStar _), Real.sqrt_mul (hwStar _)]
        have hterm_le : -|yTilde (Fin.castLE hRM k)| * lam k *
            (Real.sqrt (wStar (Fin.castLE hRN k)) * Real.sqrt zε -
              Real.sqrt (wStar (Fin.castLE hRN k)) * Real.sqrt zStar) ≤
            |yTilde (Fin.castLE hRM k)| * |lam k| * Real.sqrt (wStar (Fin.castLE hRN k)) *
              (Real.sqrt zStar - Real.sqrt zε) := by
          have hsz_ge : 0 ≤ Real.sqrt zStar - Real.sqrt zε :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (by dsimp [zε]; linarith [mul_pos hr_pos hε_pos]))
          have hsw_nn : 0 ≤ Real.sqrt (wStar (Fin.castLE hRN k)) := Real.sqrt_nonneg _
          have habs_lam : lam k ≤ |lam k| := le_abs_self _
          have h1 := mul_le_mul_of_nonneg_left habs_lam (abs_nonneg (yTilde (Fin.castLE hRM k)))
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hsw_nn hsz_ge)
          linarith
        have hcoeff_nn : 0 ≤ |yTilde (Fin.castLE hRM k)| * |lam k| *
            Real.sqrt (wStar (Fin.castLE hRN k)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsz_diff hcoeff_nn
        linarith [show |yTilde (Fin.castLE hRM k)| * |lam k| *
            Real.sqrt (wStar (Fin.castLE hRN k)) * (r * ε / Real.sqrt zStar) =
          (|yTilde (Fin.castLE hRM k)| * |lam k| * Real.sqrt (wStar (Fin.castLE hRN k)) * r /
            Real.sqrt zStar) * ε by ring]
      linarith
    dsimp only [K]
    linarith
  have hneg : K * ε - c * Real.sqrt ε < 0 := by
    have hsqrt_le : Real.sqrt ε ≤ c / (2 * K) := by
      have h1 := Real.sqrt_le_sqrt (min_le_right εMax ((c / (2 * K)) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hK_sqrt : K * Real.sqrt ε ≤ c / 2 := by
      have := mul_le_mul_of_nonneg_left hsqrt_le hK_pos.le
      have h2 : K * (c / (2 * K)) = c / 2 := by field_simp [hK_pos.ne']
      linarith
    have hsq_ε : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
    have hε_sqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    nlinarith
  linarith [hmin wε zε hwε_feas]

private lemma hasDerivAt_liftedObj_update_sub {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ} (hσeps : 0 < σepsSq)
    {wStar : Fin N → ℝ} {zStar : ℝ} (hwStar : ∀ k, 0 ≤ wStar k) (hzStar : 0 < zStar)
    (hboundary : ∀ j : Fin R, wStar (Fin.castLE hRN j) = 0 → yTilde (Fin.castLE hRM j) = 0)
    (i : Fin N) :
    let dz : ℝ :=
      (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
        (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (wStar (Fin.castLE hRN j)) / Real.sqrt zStar) +
        (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / zStar
    let dw : ℝ :=
      if hi : (i : ℕ) < R then
        (1 / 2 : ℝ) * lam ⟨i.1, hi⟩ ^ 2 -
          (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM ⟨i.1, hi⟩)| * lam ⟨i.1, hi⟩ *
            Real.sqrt zStar / Real.sqrt (wStar i)
      else 0
    HasDerivAt
      (fun t : ℝ ↦
        liftedObj hRM hRN lam yTilde (Function.update wStar i (wStar i + t))
          (zStar - (σeSq / σepsSq) * t))
      (dw + (-dz / σepsSq) * σeSq) 0 := by
  intro dz dw
  let r : ℝ := σeSq / σepsSq
  have hz_lin : HasDerivAt (fun t : ℝ ↦ zStar - r * t) (-r) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r |>.const_sub zStar
  have hz0 : zStar - r * (0 : ℝ) = zStar := by ring
  have hz_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (zStar - r * t))
      (-r / (2 * Real.sqrt zStar)) 0 := by
    simpa only [hz0] using hz_lin.sqrt (hz0.symm ▸ hzStar.ne')
  have hlog_d : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (M : ℝ) * Real.log (zStar - r * t))
      (-((1 / 2 : ℝ) * (M : ℝ) / zStar) * (-r)) 0 := by
    have h1 := ((Real.hasDerivAt_log (hz0.symm ▸ hzStar.ne')).comp (0 : ℝ) hz_lin).const_mul
      (-(1 / 2 : ℝ) * (M : ℝ))
    exact h1.congr_deriv (by rw [hz0]; field_simp [hzStar.ne'])
  have htail_d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * tailNormSq R yTilde * (zStar - r * t))
      ((1 / 2 : ℝ) * tailNormSq R yTilde * (-r)) 0 := by
    simpa only [mul_assoc] using hz_lin.const_mul ((1 / 2 : ℝ) * tailNormSq R yTilde)
  have hsum_d : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * (zStar - r * t) +
          lam j ^ 2 * Function.update wStar i (wStar i + t) (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (Function.update wStar i (wStar i + t) (Fin.castLE hRN j) *
              (zStar - r * t))))
      (dw + ((∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
        ∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (wStar (Fin.castLE hRN j)) / Real.sqrt zStar) * (-r)) 0 := by
    have hd_each : ∀ j : Fin R, HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * (zStar - r * t) +
            lam j ^ 2 * Function.update wStar i (wStar i + t) (Fin.castLE hRN j) -
            2 * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (Function.update wStar i (wStar i + t) (Fin.castLE hRN j) *
                (zStar - r * t))))
        ((if Fin.castLE hRN j = i then
            (1 / 2 : ℝ) * lam j ^ 2 -
              (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt zStar /
                Real.sqrt (wStar (Fin.castLE hRN j))
          else 0) +
          ((1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 -
            (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (wStar (Fin.castLE hRN j)) / Real.sqrt zStar) * (-r)) 0 := by
      intro j
      by_cases hji : Fin.castLE hRN j = i
      · have hupd : ∀ t : ℝ,
            Function.update wStar i (wStar i + t) (Fin.castLE hRN j) =
              wStar (Fin.castLE hRN j) + t := fun t ↦ by rw [hji, Function.update_self]
        simp_rw [hupd]
        simp only [hji, ↓reduceIte]
        simp_rw [← hji]
        have hw_lin : HasDerivAt (fun t : ℝ ↦ wStar (Fin.castLE hRN j) + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (wStar (Fin.castLE hRN j))
        by_cases hw0 : wStar (Fin.castLE hRN j) = 0
        · have hy0 := hboundary j hw0
          simp only [hy0, abs_zero, mul_zero, zero_mul, zero_div, sub_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have hd_zero := (hw_lin.const_mul (lam j ^ 2)).const_mul (1 / 2 : ℝ)
          simp only [zero_add, add_zero]
          refine hd_zero.congr_deriv ?_
          ring
        · have hw_pos : 0 < wStar (Fin.castLE hRN j) :=
            lt_of_le_of_ne (hwStar _) (Ne.symm hw0)
          have hw0_eq : wStar (Fin.castLE hRN j) + (0 : ℝ) = wStar (Fin.castLE hRN j) :=
            add_zero _
          have hw_sqrt : HasDerivAt
              (fun t : ℝ ↦ Real.sqrt (wStar (Fin.castLE hRN j) + t))
              (1 / (2 * Real.sqrt (wStar (Fin.castLE hRN j)))) 0 := by
            simpa only [hw0_eq] using hw_lin.sqrt (hw0_eq.symm ▸ hw_pos.ne')
          have hcont_w : Continuous (fun t : ℝ ↦ wStar (Fin.castLE hRN j) + t) := by fun_prop
          have hfn_eq : (fun t : ℝ ↦
              Real.sqrt ((wStar (Fin.castLE hRN j) + t) * (zStar - r * t))) =ᶠ[𝓝 0]
              fun t ↦ Real.sqrt (wStar (Fin.castLE hRN j) + t) * Real.sqrt (zStar - r * t) := by
            have h_ev : ∀ᶠ t : ℝ in 𝓝 0, 0 < wStar (Fin.castLE hRN j) + t :=
              hcont_w.tendsto 0 |>.eventually
                (Ioi_mem_nhds (by simpa only [hw0_eq] using hw_pos))
            exact h_ev.mono fun t ht ↦ Real.sqrt_mul ht.le _
          have hsqrt_prod : HasDerivAt
              (fun t : ℝ ↦ Real.sqrt ((wStar (Fin.castLE hRN j) + t) * (zStar - r * t)))
              (1 / (2 * Real.sqrt (wStar (Fin.castLE hRN j))) * Real.sqrt zStar +
                Real.sqrt (wStar (Fin.castLE hRN j)) * (-r / (2 * Real.sqrt zStar))) 0 := by
            refine ((hw_sqrt.mul hz_sqrt).congr_of_eventuallyEq hfn_eq).congr_deriv ?_
            simp only [hw0_eq, hz0]
          have hcomb := (((hz_lin.const_mul (yTilde (Fin.castLE hRM j) ^ 2)).add
            (hw_lin.const_mul (lam j ^ 2))).sub
            (hsqrt_prod.const_mul (2 * |yTilde (Fin.castLE hRM j)| * lam j))).const_mul
            (1 / 2 : ℝ)
          refine hcomb.congr_deriv ?_
          ring
      · have hupd : ∀ t : ℝ,
            Function.update wStar i (wStar i + t) (Fin.castLE hRN j) =
              wStar (Fin.castLE hRN j) := fun t ↦ Function.update_of_ne hji _ _
        simp_rw [hupd]
        simp only [hji, ↓reduceIte]
        have hfn_eq : ∀ t : ℝ, Real.sqrt (wStar (Fin.castLE hRN j) * (zStar - r * t)) =
            Real.sqrt (wStar (Fin.castLE hRN j)) * Real.sqrt (zStar - r * t) :=
          fun t ↦ Real.sqrt_mul (hwStar _) _
        simp_rw [hfn_eq]
        have hsqrt_c := hz_sqrt.const_mul (Real.sqrt (wStar (Fin.castLE hRN j)))
        have hcomb := (((hz_lin.const_mul (yTilde (Fin.castLE hRM j) ^ 2)).add
          (hasDerivAt_const 0 (lam j ^ 2 * wStar (Fin.castLE hRN j)))).sub
          (hsqrt_c.const_mul (2 * |yTilde (Fin.castLE hRM j)| * lam j))).const_mul (1 / 2 : ℝ)
        refine hcomb.congr_deriv ?_
        ring
    refine (HasDerivAt.fun_sum fun j _ ↦ hd_each j).congr_deriv ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    by_cases hi : (i : ℕ) < R
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · have hcast : Fin.castLE hRN ⟨i.1, hi⟩ = i := Fin.ext rfl
        simp [dw, hi, hcast]
      · intro j _ hj
        have hne : Fin.castLE hRN j ≠ i := fun h ↦
          hj (Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [dw, hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE hRN j ≠ i := fun h ↦ hi (h ▸ j.2)
      simp [hne]
  have hall := (hsum_d.add htail_d).add hlog_d
  have hfn_lifted : (fun t : ℝ ↦
      liftedObj hRM hRN lam yTilde (Function.update wStar i (wStar i + t)) (zStar - r * t)) =
      fun t ↦ (∑ j : Fin R,
        (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * (zStar - r * t) +
          lam j ^ 2 * Function.update wStar i (wStar i + t) (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (Function.update wStar i (wStar i + t) (Fin.castLE hRN j) *
              (zStar - r * t)))) +
        (1 / 2 : ℝ) * tailNormSq R yTilde * (zStar - r * t) +
        (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (zStar - r * t)) := by
    ext t
    rw [liftedObj_def]
    ring
  rw [hfn_lifted]
  refine hall.congr_deriv ?_
  dsimp only [dz, r]
  field_simp [hσeps.ne']
  ring

/-- KKT necessity: for `0 < σeSq`, `0 < σepsSq`, and `∀ j, 0 < lam j`, every lifted-optimal point
`(wStar, zStar)` admits multipliers `(νStar, ηStar)` satisfying `IsGeneralKKT`. -/
theorem exists_isGeneralKKT_of_isLiftedOptimal {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 < lam j)
    {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    {wStar : Fin N → ℝ} {zStar : ℝ}
    (hOpt : IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar) :
    ∃ νStar : ℝ, ∃ ηStar : Fin N → ℝ,
      IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar := by
  classical
  have hfeas := ((isLiftedOptimal_iff _ _ _ _ _ _ _ _).mp hOpt).1
  have hmin := ((isLiftedOptimal_iff _ _ _ _ _ _ _ _).mp hOpt).2
  rcases (isLiftedFeasible_iff _ _ _ _).mp hfeas with ⟨hzStar, hwStar, _⟩
  have hboundary : ∀ j : Fin R, wStar (Fin.castLE hRN j) = 0 → yTilde (Fin.castLE hRM j) = 0 := by
    intro j hw0
    by_contra hy_ne
    exact (w_pos_of_isLiftedOptimal_of_yTilde_ne_zero hOpt hσe hσeps (hlam j) hy_ne).ne' hw0
  let dz : ℝ :=
    (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
      (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
        Real.sqrt (wStar (Fin.castLE hRN j)) / Real.sqrt zStar) +
      (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / zStar
  let νStar : ℝ := -dz / σepsSq
  let dw : Fin N → ℝ := fun i ↦
    if hi : (i : ℕ) < R then
      (1 / 2 : ℝ) * lam ⟨i.1, hi⟩ ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM ⟨i.1, hi⟩)| * lam ⟨i.1, hi⟩ *
          Real.sqrt zStar / Real.sqrt (wStar i)
    else 0
  let ηStar : Fin N → ℝ := fun i ↦ dw i + νStar * σeSq
  let r : ℝ := σeSq / σepsSq
  have hr_pos : 0 < r := div_pos hσe hσeps
  have hderiv_pert : ∀ i : Fin N,
      HasDerivAt
        (fun t : ℝ ↦
          liftedObj hRM hRN lam yTilde (Function.update wStar i (wStar i + t)) (zStar - r * t))
        (ηStar i) 0 :=
    fun i ↦ hasDerivAt_liftedObj_update_sub hRM hRN lam yTilde hσeps hwStar hzStar hboundary i
  have hη_props : ∀ i : Fin N, 0 ≤ ηStar i ∧ ηStar i * wStar i = 0 := by
    intro i
    let φ : ℝ → ℝ := fun t ↦
      liftedObj hRM hRN lam yTilde (Function.update wStar i (wStar i + t)) (zStar - r * t)
    have hφ0 : φ 0 = liftedObj hRM hRN lam yTilde wStar zStar := by
      simp [φ]
    by_cases hwi : 0 < wStar i
    · have hloc : IsLocalMin φ 0 := by
        have hmem : Set.Ioo (-wStar i) (zStar / r) ∈ 𝓝 (0 : ℝ) :=
          Ioo_mem_nhds (neg_lt_zero.mpr hwi) (div_pos hzStar hr_pos)
        refine Filter.eventually_of_mem hmem fun t ht ↦ ?_
        rw [hφ0]
        exact hmin _ _ (isLiftedFeasible_update_sub hσe hσeps hfeas i (by linarith [ht.1]) ht.2)
      have hzero : ηStar i = 0 := hloc.hasDerivAt_eq_zero (hderiv_pert i)
      exact ⟨hzero.ge, by rw [hzero, zero_mul]⟩
    · have hw0 : wStar i = 0 := le_antisymm (not_lt.mp hwi) (hwStar i)
      refine ⟨?_, by rw [hw0, mul_zero]⟩
      have hslope_tendsto :
          Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 (ηStar i)) :=
        (hderiv_pert i).tendsto_slope_zero_right
      have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
        have hmem : Set.Ioo (0 : ℝ) (zStar / r) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (div_pos hzStar hr_pos)
        refine Filter.eventually_of_mem hmem fun t ht ↦ ?_
        rw [zero_add, smul_eq_mul, hφ0]
        have hge : liftedObj hRM hRN lam yTilde wStar zStar ≤ φ t :=
          hmin _ _ (isLiftedFeasible_update_sub hσe hσeps hfeas i (by linarith [hw0, ht.1]) ht.2)
        exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hge)
      exact ge_of_tendsto hslope_tendsto h_ev
  refine ⟨νStar, ηStar, (isGeneralKKT_def _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hfeas, fun i ↦ (hη_props i).1, fun i ↦ (hη_props i).2, ?_, ?_, ?_⟩⟩
  · intro j
    have hdw_j : dw (Fin.castLE hRN j) =
        (1 / 2 : ℝ) * lam j ^ 2 -
          (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt zStar / Real.sqrt (wStar (Fin.castLE hRN j)) := by
      dsimp only [dw]
      simp only [Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta]
    by_cases hwj : 0 < wStar (Fin.castLE hRN j)
    · left
      refine ⟨hwj, ?_⟩
      dsimp only [ηStar]
      rw [hdw_j]
      ring
    · right
      have hw0 : wStar (Fin.castLE hRN j) = 0 := le_antisymm (not_lt.mp hwj) (hwStar _)
      have hy0 : yTilde (Fin.castLE hRM j) = 0 := hboundary j hw0
      refine ⟨hw0, hy0, ?_⟩
      dsimp only [ηStar]
      rw [hdw_j, hy0]
      simp only [abs_zero, mul_zero, zero_mul, zero_div, sub_zero]
      ring
  · intro i hi
    have hnot : ¬ (i : ℕ) < R := not_lt.mpr hi
    simp [ηStar, dw, hnot]
  · dsimp only [νStar, dz]
    field_simp [hσeps.ne']
    ring

/-- Interior KKT necessity when all active singular modes have nonzero rotated observation
`yTilde_j ≠ 0` (`j : Fin R`). -/
theorem exists_isInteriorKKT_of_isLiftedOptimal {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 < lam j)
    {yTilde : Fin M → ℝ} (hy : ∀ j : Fin R, yTilde (Fin.castLE hRM j) ≠ 0)
    {σeSq σepsSq : ℝ} (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    {wStar : Fin N → ℝ} {zStar : ℝ}
    (hOpt : IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar) :
    ∃ νStar : ℝ, ∃ ηStar : Fin N → ℝ,
      IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar := by
  obtain ⟨νStar, ηStar, hKKT⟩ :=
    exists_isGeneralKKT_of_isLiftedOptimal hlam hσe hσeps hOpt
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, hη, hcomp, hstat_R, hstat_tail, hstat_z⟩
  have hR_int : ∀ j : Fin R, 0 < wStar (Fin.castLE hRN j) ∧
      (1 / 2 : ℝ) * lam j ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt zStar / Real.sqrt (wStar (Fin.castLE hRN j)) +
        νStar * σeSq - ηStar (Fin.castLE hRN j) = 0 := by
    intro j
    rcases hstat_R j with h1 | ⟨_, hy0, _⟩
    · exact h1
    · exact absurd hy0 (hy j)
  exact ⟨νStar, ηStar, (isInteriorKKT_def _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hfeas, fun j ↦ (hR_int j).1, hη, hcomp, fun j ↦ (hR_int j).2, hstat_tail, hstat_z⟩⟩

/-- Necessary and sufficient KKT characterization of global optimality for the lifted convex
program when `0 < σeSq`, `0 < σepsSq`, and `∀ j, 0 < lam j`. -/
theorem isLiftedOptimal_iff_exists_isGeneralKKT {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 < lam j)
    (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (wStar : Fin N → ℝ) (zStar : ℝ) :
    IsLiftedOptimal hRM hRN lam yTilde σeSq σepsSq wStar zStar ↔
      ∃ νStar : ℝ, ∃ ηStar : Fin N → ℝ,
        IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar :=
  ⟨exists_isGeneralKKT_of_isLiftedOptimal hlam hσe hσeps,
    fun ⟨_, _, hKKT⟩ ↦ isLiftedOptimal_of_isGeneralKKT (fun j ↦ (hlam j).le) hKKT⟩

/-- Strong Lagrangian duality for the lifted convex program: when `1 ≤ M`, `0 < σeSq`,
`0 < σepsSq`, and `∀ j, 0 < lam j`, the dual supremum over `ν ∈ ℝ` and `η ≥ 0` equals the primal
infimum over `liftedFeasibleSet N σeSq σepsSq`. -/
theorem strong_duality_lifted {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (hlam : ∀ j : Fin R, 0 < lam j)
    (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) :
    sSup ((fun q : ℝ × (Fin N → ℝ) ↦
        liftedDualObj hRM hRN lam yTilde σeSq σepsSq q.1 q.2) '' {q | ∀ i : Fin N, 0 ≤ q.2 i}) =
      sInf ((fun p : (Fin N → ℝ) × ℝ ↦
        (liftedObj hRM hRN lam yTilde p.1 p.2 : EReal)) '' liftedFeasibleSet N σeSq σepsSq) := by
  obtain ⟨wStar, zStar, hOpt⟩ := exists_isLiftedOptimal hRM hRN lam yTilde hM hσe hσeps
  obtain ⟨νStar, ηStar, hKKT⟩ := exists_isGeneralKKT_of_isLiftedOptimal hlam hσe hσeps hOpt
  have hKKT' := (isGeneralKKT_def hRM hRN lam yTilde σeSq σepsSq wStar zStar νStar ηStar).mp hKKT
  rcases hKKT' with ⟨hfeasStar, hηStar, _⟩
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨⟨ν, η⟩, hη, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨⟨w, z⟩, hw, rfl⟩
    exact weak_duality_lifted hRM hRN lam yTilde ((mem_liftedFeasibleSet_iff _ _).mp hw) ν hη
  · calc
      sInf ((fun p : (Fin N → ℝ) × ℝ ↦
          (liftedObj hRM hRN lam yTilde p.1 p.2 : EReal)) '' liftedFeasibleSet N σeSq σepsSq)
          ≤ (liftedObj hRM hRN lam yTilde wStar zStar : EReal) :=
            sInf_le ⟨(wStar, zStar), (mem_liftedFeasibleSet_iff _ _).mpr hfeasStar, rfl⟩
      _ = liftedDualObj hRM hRN lam yTilde σeSq σepsSq νStar ηStar :=
            (liftedDualObj_eq_of_isGeneralKKT (fun j ↦ (hlam j).le) hKKT).symm
      _ ≤ sSup ((fun q : ℝ × (Fin N → ℝ) ↦
            liftedDualObj hRM hRN lam yTilde σeSq σepsSq q.1 q.2) ''
              {q | ∀ i : Fin N, 0 ≤ q.2 i}) :=
            le_sSup ⟨(νStar, ηStar), hηStar, rfl⟩

end Papers.arxiv_2507_11249
