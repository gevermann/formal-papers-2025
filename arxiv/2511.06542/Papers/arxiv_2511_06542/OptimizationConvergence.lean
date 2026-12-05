module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.OptimizationIPG
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# IPG Global Convergence for Linear Regression, General Regression, and Logistic Models

Global cluster-point convergence of the Inexact Proximal Gradient (IPG) method for unweighted and
adaptive linear PVF-LASSO (`thm_opt_ls`), boundedness of sublevel sets under full column rank,
general nonlinear regression (`AssumptionGlmOpt`, `thm_opt_glm`, `thm_opt_glm_univ`), and
logistic regression step-size majorization (`logisticStepSize`,
`logisticSmoothLoss_quad_upper_bound`).

## Main declarations

- **Linear regression IPG convergence**: `linSmoothGrad`, `linSmoothGrad_def`,
  `hasGradientAt_linSmoothLoss`, `linStepSize`, `linStepSize_def`, `linStepSize_pos`,
  `pvfSmoothLoss_quad_upper_bound`, `isBounded_sublevel_pvfLinearObj_of_injective`, `thm_opt_ls`.
- **General regression IPG convergence & logistic regression**: `AssumptionGlmOpt`,
  `assumptionGlmOpt_def`, `assumptionGlmOpt_iff`, `thm_opt_glm`, `thm_opt_glm_univ`,
  `logisticSmoothLoss`, `logisticSmoothLoss_def`, `logisticSmoothGrad`,
  `logisticSmoothGrad_def`, `hasGradientAt_logisticSmoothLoss`, `convexOn_logisticSmoothLoss`,
  `logisticStepSize`, `logisticStepSize_def`, `logisticStepSize_pos`,
  `logisticSmoothLoss_quad_upper_bound`.
- **Non-vacuity benchmark witness**: `ipg_optimization_benchmark_witness`.

## Source correspondence

Formalizes Section 4 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- `\label{thm_opt_ls}` (`thm_opt_ls`, `isBounded_sublevel_pvfLinearObj_of_injective`);
- `\label{eq_opt_problem_glm}`, `\label{assu_glm_opt}` (`AssumptionGlmOpt`),
  `\label{thm_opt_glm}` (`thm_opt_glm`, `thm_opt_glm_univ`);
- Logistic regression objective, gradient, and step-size majorization (`logisticSmoothLoss`,
  `logisticSmoothGrad`, `hasGradientAt_logisticSmoothLoss`, `convexOn_logisticSmoothLoss`,
  `logisticStepSize`, `logisticSmoothLoss_quad_upper_bound`).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### Private helpers -/

section PrivateHelpers

private lemma piLp_sum_apply {ι κ : Type*} {F : κ → Type*} [∀ j, NormedAddCommGroup (F j)]
    (s : Finset ι) (f : ι → PiLp 2 F) (j : κ) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma sum_inv_bound_lo {m : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u) (u : Fin m) :
    (1 + ∑ v : Fin m, (α v)⁻¹)⁻¹ ≤ α u := by
  have hle : (α u)⁻¹ ≤ ∑ v : Fin m, (α v)⁻¹ :=
    Finset.single_le_sum (fun v _ ↦ inv_nonneg.2 (hα v).le) (Finset.mem_univ u)
  simpa using inv_anti₀ (inv_pos.2 (hα u)) (by linarith : (α u)⁻¹ ≤ 1 + ∑ v : Fin m, (α v)⁻¹)

private lemma quad_upper_bound_on_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {G : E → E} {K : ℝ}
    {x y : E} (hgrad : ∀ t ∈ Icc (0 : ℝ) 1,
      HasGradientAt f (G (AffineMap.lineMap x y t)) (AffineMap.lineMap x y t))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖G (AffineMap.lineMap x y t) - G x‖ ≤ K * ‖AffineMap.lineMap x y t - x‖) :
    f y ≤ f x + ⟪G x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪G x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ t :=
    fun t ht ↦ by simpa [InnerProductSpace.toDual_apply_apply] using
      (hgrad t ht).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪G x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪G x, y - x⟫_ℝ; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const (2 : ℝ)).const_mul
      (K * ‖y - x‖ ^ 2)
    rw [show K * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = K * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ ≤
        ⟪G x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (G (AffineMap.lineMap (k := ℝ) x y t) - G x) (y - x)
    rw [inner_sub_left, AffineMap.lineMap_apply_module'] at hcs
    have hlt := hlip t (Ico_subset_Icc_self ht)
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht.1] at hlt
    rw [AffineMap.lineMap_apply_module']
    nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  simpa [φ, B, div_eq_mul_inv] using hle.trans_eq (by simp [B]; ring)

private lemma opNorm_transpose_mul_self_pos {p n : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    (hA : A ≠ 0) : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.l2_opNorm_conjTranspose_mul_self]
  exact mul_pos (norm_pos_iff.2 hA) (norm_pos_iff.2 hA)

private lemma norm_toEuclideanLin_sq_le_opNorm {p n : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)‖ * ‖v‖ ^ 2 := by
  have hadj : ⟪A.toEuclideanLin v, A.toEuclideanLin v⟫_ℝ =
      ⟪v, A.conjTranspose.toEuclideanLin (A.toEuclideanLin v)⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : A.conjTranspose.toEuclideanLin (A.toEuclideanLin v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A) v := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [← real_inner_self_eq_norm_sq, hadj, hmul]
  nlinarith [real_inner_le_norm v (Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A) v),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)).le_opNorm v, norm_nonneg v]

private lemma inv_le_half_inv_of_le_inv {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hle : α ≤ c⁻¹) :
    c / 2 ≤ (2 * α)⁻¹ := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [inv_nonneg.2 hα.le]
  · have hinv := inv_anti₀ hα hle; rw [inv_inv] at hinv
    linarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 1 / 2),
      (by field_simp [hα.ne'] : (1 / 2 : ℝ) * α⁻¹ = (2 * α)⁻¹)]

private lemma quad_inv_lower_bound {m p : ℕ} {α : Fin m → ℝ} {c : ℝ}
    (hα : ∀ u, 0 < α u) (hle : ∀ u, α u ≤ c) (z : BlockVec m p) :
    (2 * c)⁻¹ * ‖z‖ ^ 2 ≤ ∑ u : Fin m, (2 * α u)⁻¹ * ‖z u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos two_pos (hα u)) (by linarith [hle u])) (sq_nonneg _)

private lemma quad_opNorm_le_stepSize_inv {p n : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {c α : ℝ} (hc : 0 < c) (hα_pos : 0 < α)
    (hα_le : α ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)‖ / c)⁻¹)
    (d : EuclideanSpace ℝ (Fin p)) :
    (1 / (2 * c)) * ‖A.toEuclideanLin d‖ ^ 2 ≤ (2 * α)⁻¹ * ‖d‖ ^ 2 := by
  have hinv := inv_le_half_inv_of_le_inv (div_nonneg (norm_nonneg _) hc.le) hα_pos hα_le
  rw [show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)‖ / c / 2 =
    (1 / (2 * c)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.transpose * A)‖ by field_simp [hc.ne']]
    at hinv
  exact (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_sq_le_opNorm A d) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _))

private lemma norm_sq_add_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

private lemma log_one_add_exp_quad_upper (a b : ℝ) :
    Real.log (1 + Real.exp b) ≤
      Real.log (1 + Real.exp a) + Real.sigmoid a * (b - a) + (1 / 8) * (b - a) ^ 2 := by
  have hsig_lip : ∀ x y : ℝ, |Real.sigmoid y - Real.sigmoid x| ≤ (1 / 4) * |y - x| := fun x y ↦ by
    have hdb : ∀ z : ℝ, ‖deriv Real.sigmoid z‖ ≤ 1 / 4 := fun z ↦ by
      rw [(Real.hasDerivAt_sigmoid z).deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.2 (Real.sigmoid_le_one z)))]
      nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (Real.hasDerivAt_sigmoid z).differentiableAt)
        (fun z _ ↦ hdb z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  have hseg := quad_upper_bound_on_segment (f := fun z : ℝ ↦ Real.log (1 + Real.exp z))
    (G := Real.sigmoid) (K := 1 / 4) (x := a) (y := b)
    (fun t _ ↦ (Real.hasDerivAt_log_one_add_exp _).hasGradientAt)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hsig_lip a (AffineMap.lineMap a b t))
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm (b - a) (Real.sigmoid a),
    Real.norm_eq_abs, sq_abs, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using hseg

private lemma inner_euclidean_single_left {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma hasGradientAt_block_coord {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (u : Fin m) (i : Fin (n u))
    (β : BlockVec m p) :
    HasGradientAt (fun z : BlockVec m p ↦ ((X u).toEuclideanLin (z u)) i)
      (blockEmbed u ((X u).transpose.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))) β := by
  let e : BlockVec m p :=
    blockEmbed u ((X u).transpose.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))
  have hfn : (fun z : BlockVec m p ↦ ((X u).toEuclideanLin (z u)) i) = fun z ↦ ⟪e, z⟫_ℝ := by
    funext z; dsimp [e]
    rw [inner_blockEmbed_left, ← Matrix.conjTranspose_eq_transpose_of_trivial (X u),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      inner_euclidean_single_left]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ e).hasFDerivAt

end PrivateHelpers

/-! ### 1. Linear regression IPG convergence (Theorem 4.1) -/

section LinearRegressionIPG

/-- Smooth gradient `∇ L₁(β)` for unweighted PVF-LASSO linear regression, with `u`-th block
`2 X_uᵀ (X_u β_u - Y_u)`. -/
noncomputable def linSmoothGrad {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (β : BlockVec m p) : BlockVec m p :=
  WithLp.toLp 2 (fun u ↦
    (2 : ℝ) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u))

/-- Definitional unfolding of `linSmoothGrad`. -/
theorem linSmoothGrad_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    linSmoothGrad X Y β = WithLp.toLp 2 (fun u ↦
      (2 : ℝ) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u)) := rfl

/-- Gradient of `pvfSmoothLoss X Y (fun _ ↦ 1)` is `linSmoothGrad X Y`. -/
theorem hasGradientAt_linSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    HasGradientAt (pvfSmoothLoss X Y (fun _ ↦ 1)) (linSmoothGrad X Y β) β := by
  simpa [linSmoothGrad_def] using hasGradientAt_pvfSmoothLoss X Y (fun _ ↦ 1) β

/-- Block step size `(2 ‖X_uᵀ X_u‖)⁻¹` for linear regression IPG. -/
noncomputable def linStepSize {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (u : Fin m) : ℝ :=
  (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((X u).transpose * X u)‖)⁻¹

/-- Definitional unfolding of `linStepSize`. -/
theorem linStepSize_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (u : Fin m) :
    linStepSize X u = (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((X u).transpose * X u)‖)⁻¹ := rfl

/-- Strict positivity of `linStepSize X u` whenever `X u ≠ 0`. -/
theorem linStepSize_pos {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) {u : Fin m} (hXu : X u ≠ 0) :
    0 < linStepSize X u := by
  rw [linStepSize_def]; exact inv_pos.2 (mul_pos two_pos (opNorm_transpose_mul_self_pos hXu))

/-- Quadratic upper bound (descent majorization) for the linear regression smooth loss whenever
`0 < α u` and `α u ≤ linStepSize X u`. -/
theorem pvfSmoothLoss_quad_upper_bound {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    {α : Fin m → ℝ} (hα : ∀ u, 0 < α u ∧ α u ≤ linStepSize X u)
    (β β' : BlockVec m p) :
    pvfSmoothLoss X Y (fun _ ↦ 1) β' ≤
      pvfSmoothLoss X Y (fun _ ↦ 1) β + ⟪linSmoothGrad X Y β, β' - β⟫_ℝ +
        ∑ u : Fin m, (2 * α u)⁻¹ * ‖β' u - β u‖ ^ 2 := by
  rw [pvfSmoothLoss_def, pvfSmoothLoss_def, PiLp.inner_apply]
  have hsum : ∑ u : Fin m, 1 * ‖Y u - (X u).toEuclideanLin (β' u)‖ ^ 2 ≤
      ∑ u : Fin m, (1 * ‖Y u - (X u).toEuclideanLin (β u)‖ ^ 2 +
        ⟪linSmoothGrad X Y β u, (β' - β) u⟫_ℝ + (2 * α u)⁻¹ * ‖β' u - β u‖ ^ 2) := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    simp only [one_mul, linSmoothGrad_def, PiLp.toLp_apply, PiLp.sub_apply]
    let r : EuclideanSpace ℝ (Fin (n u)) := Y u - (X u).toEuclideanLin (β u)
    let d : EuclideanSpace ℝ (Fin (n u)) := (X u).toEuclideanLin (β' u - β u)
    have hres : Y u - (X u).toEuclideanLin (β' u) = r - d := by dsimp [r, d]; rw [map_sub]; abel
    have hinner : ⟪(2 : ℝ) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u),
        β' u - β u⟫_ℝ = -2 * ⟪r, d⟫_ℝ := by
      rw [real_inner_smul_left, ← Matrix.conjTranspose_eq_transpose_of_trivial (X u),
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        (by dsimp [r]; abel : (X u).toEuclideanLin (β u) - Y u = -r), inner_neg_left]
      dsimp [d]; ring
    have hd_sq : ‖d‖ ^ 2 ≤ (2 * α u)⁻¹ * ‖β' u - β u‖ ^ 2 := by
      simpa [d] using quad_opNorm_le_stepSize_inv (X u) (by norm_num : (0 : ℝ) < 1 / 2)
        (hα u).1 (by simpa [linStepSize_def, div_eq_mul_inv, mul_comm] using (hα u).2) (β' u - β u)
    rw [hres, norm_sub_sq_real, hinner]; linarith
  simpa only [Finset.sum_add_distrib] using hsum

/-- Boundedness of sublevel sets of `pvfLinearObj` when each design matrix `X u` has full column
rank (`Function.Injective (X u).mulVec`). -/
theorem isBounded_sublevel_pvfLinearObj_of_injective {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    {lam : Fin m → Fin m → ℝ} (hinj : ∀ u, Function.Injective (X u).mulVec)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (β₀ : BlockVec m p) :
    Bornology.IsBounded
      {β : BlockVec m p | pvfLinearObj X Y (fun _ ↦ 1) lam β ≤
        pvfLinearObj X Y (fun _ ↦ 1) lam β₀} := by
  have hex_c : ∀ u : Fin m, ∃ c : ℝ, 0 < c ∧
      ∀ v : EuclideanSpace ℝ (Fin p), c * ‖v‖ ≤ ‖(X u).toEuclideanLin v‖ := fun u ↦ by
    by_cases hp : p = 0
    · exact ⟨1, zero_lt_one, fun v ↦ by
        simp [(PiLp.ext fun i : Fin p ↦ absurd i.isLt (by omega) : v = 0)]⟩
    · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).exists_isMinOn
          ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hp⟩ (1 : ℝ), by simp⟩
          ((X u).toEuclideanLin.continuous_of_finiteDimensional.norm).continuousOn
      have hTv₀_ne : (X u).toEuclideanLin v₀ ≠ 0 := by
        intro h0
        have hmul0 : (X u).mulVec v₀.ofLp = 0 := by
          simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp h0
        have hv0 : v₀ = 0 := PiLp.ext fun i ↦
          congrFun (hinj u (hmul0.trans (Matrix.mulVec_zero _).symm)) i
        simp [hv0] at hv₀_mem
      refine ⟨‖(X u).toEuclideanLin v₀‖, norm_pos_iff.2 hTv₀_ne, fun v ↦ ?_⟩
      rcases eq_or_ne v 0 with rfl | hv_ne
      · simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
        have hmin_w := hv₀_min (Metric.mem_sphere.2 (by
          rw [dist_zero_right, norm_smul (‖v‖⁻¹) v, Real.norm_of_nonneg (inv_nonneg.2 hvn.le),
            inv_mul_cancel₀ hvn.ne']))
        have hinv_smul : (Matrix.toEuclideanLin (X u)) (‖v‖⁻¹ • v) =
            ‖v‖⁻¹ • (Matrix.toEuclideanLin (X u)) v := map_smul _ _ _
        change ‖(Matrix.toEuclideanLin (X u)) v₀‖ ≤
          ‖(Matrix.toEuclideanLin (X u)) (‖v‖⁻¹ • v)‖ at hmin_w
        rw [hinv_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le)] at hmin_w
        have hmul := mul_le_mul_of_nonneg_left hmin_w hvn.le
        rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul] at hmul
  choose c hc_pos hc_bound using hex_c
  let cMin : ℝ := (1 + ∑ u : Fin m, (c u)⁻¹)⁻¹
  have hcMin_pos : 0 < cMin := inv_pos.2
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun u _ ↦ inv_nonneg.2 (hc_pos u).le))
  let M₀ : ℝ := pvfLinearObj X Y (fun _ ↦ 1) lam β₀
  let B_sq : ℝ := (2 * (m : ℝ) * M₀ + 2 * ‖Y‖ ^ 2) / cMin ^ 2
  refine (Metric.isBounded_closedBall (x := (0 : BlockVec m p)) (r := max 1 B_sq)).subset
    fun β hβ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hloss_le : pvfSmoothLoss X Y (fun _ ↦ 1) β ≤ M₀ := by
    have hobj : pvfLinearObj X Y (fun _ ↦ 1) lam β ≤ M₀ := hβ
    rw [pvfLinearObj_def] at hobj
    rw [pvfSmoothLoss_def]
    linarith [pairPenalty_nonneg (p := p) hlam β]
  have hnorm_sq : ‖β‖ ^ 2 ≤ B_sq := by
    refine (le_div_iff₀' (sq_pos_of_pos hcMin_pos)).2 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
    have hsum_le : ∑ u : Fin m, cMin ^ 2 * ‖β u‖ ^ 2 ≤ ∑ u : Fin m, (2 * M₀ + 2 * ‖Y u‖ ^ 2) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hcu_sq : cMin ^ 2 * ‖β u‖ ^ 2 ≤ ‖(X u).toEuclideanLin (β u)‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hcMin_pos.le (norm_nonneg _))
          ((mul_le_mul_of_nonneg_right (sum_inv_bound_lo hc_pos u) (norm_nonneg _)).trans
            (hc_bound u (β u))) 2
      have htri := norm_sq_add_le_two_mul ((X u).toEuclideanLin (β u) - Y u) (Y u)
      rw [show ((X u).toEuclideanLin (β u) - Y u) + Y u = (X u).toEuclideanLin (β u) by abel,
        norm_sub_rev] at htri
      rw [pvfSmoothLoss_def] at hloss_le
      linarith [Finset.single_le_sum (f := fun v ↦ 1 * ‖Y v - (X v).toEuclideanLin (β v)‖ ^ 2)
        (fun v _ ↦ by positivity) (Finset.mem_univ u)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    linarith
  rcases le_or_gt ‖β‖ 1 with hle1 | hgt1
  · exact hle1.trans (le_max_left 1 B_sq)
  · exact ((by nlinarith : ‖β‖ ≤ ‖β‖ ^ 2).trans hnorm_sq).trans (le_max_right 1 B_sq)

/-- Global convergence of the Inexact Proximal Gradient algorithm for linear regression
(PVF-LASSO and adaptive PVF-LASSO): if the initial sublevel set is bounded, then `{β t}` admits
cluster points and every cluster point globally minimizes `pvfLinearObj X Y (fun _ ↦ 1) lam`. -/
theorem thm_opt_ls {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ}
    (hα : ∀ u, 0 < α u ∧ α u ≤ linStepSize X u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    {β : ℕ → BlockVec m p}
    (hΩ : Bornology.IsBounded
      {z : BlockVec m p | pvfLinearObj X Y (fun _ ↦ 1) lam z ≤
        pvfLinearObj X Y (fun _ ↦ 1) lam (β 0)})
    (hstep : ∀ t, IsInexactProxGradStep (linSmoothGrad X Y) α lam (fun u ↦ (hα u).1) hlam τ
      (β t) (β (t + 1))) :
    (∃ βStar, MapClusterPt βStar atTop β) ∧
      ∀ βStar, MapClusterPt βStar atTop β →
        IsMinOn (pvfLinearObj X Y (fun _ ↦ 1) lam) Set.univ βStar := by
  have hbdd : ∃ B : ℝ, ∀ t, B ≤ pvfSmoothLoss X Y (fun _ ↦ 1) (β t) + pairPenalty lam (β t) := by
    refine ⟨0, fun t ↦ add_nonneg ?_ (pairPenalty_nonneg hlam (β t))⟩
    rw [pvfSmoothLoss_def]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg zero_le_one (sq_nonneg _)
  have hcont_g : Continuous (linSmoothGrad X Y) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun u ↦
      (continuous_const : Continuous fun _ : BlockVec m p ↦ (2 : ℝ)).smul
        (((X u).transpose.toEuclideanLin.continuous_of_finiteDimensional).comp
          ((((X u).toEuclideanLin.continuous_of_finiteDimensional).comp
            (PiLp.continuous_apply 2 _ u)).sub
            (continuous_const : Continuous fun _ : BlockVec m p ↦ Y u))))
  have habs := ipg_clusterPt_isMinOn_univ (convexOn_pvfSmoothLoss X Y (fun _ ↦ zero_le_one))
    (hasGradientAt_linSmoothLoss X Y) hcont_g (fun u ↦ (hα u).1) hlam hτ hstep
    (fun t ↦ pvfSmoothLoss_quad_upper_bound X Y hα (β t) (β (t + 1))) hbdd
  let Ω : Set (BlockVec m p) :=
    {z : BlockVec m p | pvfLinearObj X Y (fun _ ↦ 1) lam z ≤ pvfLinearObj X Y (fun _ ↦ 1) lam (β 0)}
  have hβ_mem : ∀ t : ℕ, β t ∈ Ω := by
    intro t
    induction t with
    | zero => change pvfLinearObj X Y (fun _ ↦ 1) lam (β 0) ≤ _; exact le_rfl
    | succ k ih => exact (habs.1 k).trans ih
  have hΩ_comp : IsCompact Ω := Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (continuous_pvfLinearObj X Y (fun _ ↦ 1) lam)) hΩ
  obtain ⟨βStar, _, φ, hφ_mono, hφ_lim⟩ := hΩ_comp.tendsto_subseq hβ_mem
  exact ⟨⟨βStar, (hφ_lim.mapClusterPt).of_comp hφ_mono.tendsto_atTop⟩, habs.2.2⟩

end LinearRegressionIPG

/-! ### 2. General regression IPG convergence (Theorem 4.3) and logistic regression -/

section GeneralRegressionAndLogistic

/-- Standing assumptions for Inexact Proximal Gradient convergence in general regression. -/
def AssumptionGlmOpt {m p : ℕ} (X_set : Set (BlockVec m p)) (L₁ : BlockVec m p → ℝ)
    (G : BlockVec m p → BlockVec m p) (lam : Fin m → Fin m → ℝ) : Prop :=
  let L : BlockVec m p → ℝ := fun β ↦ L₁ β + pairPenalty lam β
  X_set.Nonempty ∧ IsOpen X_set ∧ Convex ℝ X_set ∧
    (∃ x ∈ X_set, ∃ y ∈ X_set, L₁ x ≠ L₁ y) ∧
    ConvexOn ℝ X_set L₁ ∧
    (∀ x ∈ X_set, HasGradientAt L₁ (G x) x) ∧
    (∃ βTilde ∈ X_set, IsMinOn L X_set βTilde) ∧
    ∀ βHat ∈ X_set,
      Bornology.IsBounded {β ∈ X_set | L β ≤ L βHat} ∧
      ∃ K : ℝ≥0, LipschitzOnWith K G {β ∈ X_set | L β ≤ L βHat}

/-- Definitional unfolding of `AssumptionGlmOpt`. -/
theorem assumptionGlmOpt_def {m p : ℕ} (X_set : Set (BlockVec m p)) (L₁ : BlockVec m p → ℝ)
    (G : BlockVec m p → BlockVec m p) (lam : Fin m → Fin m → ℝ) :
    AssumptionGlmOpt X_set L₁ G lam =
      (let L : BlockVec m p → ℝ := fun β ↦ L₁ β + pairPenalty lam β
       X_set.Nonempty ∧ IsOpen X_set ∧ Convex ℝ X_set ∧
         (∃ x ∈ X_set, ∃ y ∈ X_set, L₁ x ≠ L₁ y) ∧
         ConvexOn ℝ X_set L₁ ∧
         (∀ x ∈ X_set, HasGradientAt L₁ (G x) x) ∧
         (∃ βTilde ∈ X_set, IsMinOn L X_set βTilde) ∧
         ∀ βHat ∈ X_set,
           Bornology.IsBounded {β ∈ X_set | L β ≤ L βHat} ∧
           ∃ K : ℝ≥0, LipschitzOnWith K G {β ∈ X_set | L β ≤ L βHat}) := rfl

/-- Characterization of `AssumptionGlmOpt`. -/
@[simp, grind =]
theorem assumptionGlmOpt_iff {m p : ℕ} {X_set : Set (BlockVec m p)} {L₁ : BlockVec m p → ℝ}
    {G : BlockVec m p → BlockVec m p} {lam : Fin m → Fin m → ℝ} :
    AssumptionGlmOpt X_set L₁ G lam ↔
      X_set.Nonempty ∧ IsOpen X_set ∧ Convex ℝ X_set ∧
        (∃ x ∈ X_set, ∃ y ∈ X_set, L₁ x ≠ L₁ y) ∧
        ConvexOn ℝ X_set L₁ ∧
        (∀ x ∈ X_set, HasGradientAt L₁ (G x) x) ∧
        (∃ βTilde ∈ X_set, IsMinOn (fun β ↦ L₁ β + pairPenalty lam β) X_set βTilde) ∧
        ∀ βHat ∈ X_set,
          Bornology.IsBounded
            {β ∈ X_set | L₁ β + pairPenalty lam β ≤ L₁ βHat + pairPenalty lam βHat} ∧
          ∃ K : ℝ≥0, LipschitzOnWith K G
            {β ∈ X_set | L₁ β + pairPenalty lam β ≤ L₁ βHat + pairPenalty lam βHat} := Iff.rfl

/-- Global convergence of the Inexact Proximal Gradient algorithm for general regression under
compact sublevel set and sublevel collar conditions. -/
theorem thm_opt_glm {m p : ℕ} {X_set : Set (BlockVec m p)} {L₁ : BlockVec m p → ℝ}
    {G : BlockVec m p → BlockVec m p} {lam : Fin m → Fin m → ℝ}
    (hassu : AssumptionGlmOpt X_set L₁ G lam)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    {β₀ : BlockVec m p} (hβ₀ : β₀ ∈ X_set)
    (hcomp : IsCompact {β ∈ X_set | L₁ β + pairPenalty lam β ≤ L₁ β₀ + pairPenalty lam β₀})
    (hcollar : ∃ r > 0, ∃ β₁ ∈ X_set,
      Metric.cthickening r {β ∈ X_set | L₁ β + pairPenalty lam β ≤ L₁ β₀ + pairPenalty lam β₀} ⊆
        X_set ∧
      ∀ y ∈ Metric.cthickening r
        {β ∈ X_set | L₁ β + pairPenalty lam β ≤ L₁ β₀ + pairPenalty lam β₀},
        L₁ y + pairPenalty lam y ≤ L₁ β₁ + pairPenalty lam β₁) :
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    ∃ α' > 0, ∀ (α : Fin m → ℝ) (hα : ∀ u, 0 < α u ∧ α u ≤ α') (β : ℕ → BlockVec m p),
      β 0 = β₀ →
      (∀ t, IsInexactProxGradStep G α lam (fun u ↦ (hα u).1) hlam τ (β t) (β (t + 1))) →
      (∀ t, β t ∈ X_set) ∧
        (∃ βStar ∈ X_set, MapClusterPt βStar atTop β) ∧
        ∀ βStar, MapClusterPt βStar atTop β → βStar ∈ X_set ∧ IsMinOn L X_set βStar := by
  intro L
  obtain ⟨_, hopen, hconv, _, hL₁_conv, hgrad, ⟨βTilde, _, hmin_tilde⟩, hsub_props⟩ := hassu
  let Ω₀ : Set (BlockVec m p) := {β ∈ X_set | L β ≤ L β₀}
  have hβ₀_mem : β₀ ∈ Ω₀ := ⟨hβ₀, le_rfl⟩
  obtain ⟨K₀, hK₀⟩ := (hsub_props β₀ hβ₀).2
  obtain ⟨zMax, _, hzMax⟩ := hcomp.exists_isMaxOn ⟨β₀, hβ₀_mem⟩ hK₀.continuousOn.norm
  let K_lam : ℝ := ∑ q ∈ orderedPairs m, 2 * lam q.1 q.2
  have hK_nn : 0 ≤ K_lam :=
    Finset.sum_nonneg fun q hq ↦ mul_nonneg zero_le_two (hlam q.1 q.2 (mem_orderedPairs.1 hq))
  let B : ℝ := ‖G zMax‖ + K_lam + 1
  have hB_pos : 0 < B := by linarith [norm_nonneg (G zMax)]
  obtain ⟨r, hr_pos, β₁, hβ₁_mem, hcollar_sub, hcollar_le⟩ := hcollar
  obtain ⟨K₁, hK₁⟩ := (hsub_props β₁ hβ₁_mem).2
  let Ω₁ : Set (BlockVec m p) := {β ∈ X_set | L β ≤ L β₁}
  have hcollar_Ω₁ : Metric.cthickening r Ω₀ ⊆ Ω₁ := fun y hy ↦ ⟨hcollar_sub hy, hcollar_le y hy⟩
  let α' : ℝ := min (r / (2 * B)) ((K₁ + 1 : ℝ)⁻¹)
  have hα'_pos : 0 < α' :=
    lt_min (div_pos hr_pos (mul_pos two_pos hB_pos)) (inv_pos.2 (by positivity))
  refine ⟨α', hα'_pos, fun α hα β hβ0 hstep ↦ ?_⟩
  have hstep_maj : ∀ x y : BlockVec m p, x ∈ Ω₀ →
      IsInexactProxGradStep G α lam (fun u ↦ (hα u).1) hlam τ x y →
      (∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y s ∈ Ω₁) ∧
      (L₁ y ≤ L₁ x + ⟪G x, y - x⟫_ℝ + ∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2) := by
    intro x y hx hxy
    have hsub := ipg_subproblem_decrease_and_step_bound hτ hxy hα'_pos (fun u ↦ (hα u).2)
    have hx_norm : ‖G x‖ ≤ ‖G zMax‖ := hzMax hx
    have h1 := hsub.2.2.2.trans (mul_le_mul_of_nonneg_left
      (by change ‖G x‖ + K_lam ≤ B; dsimp [B]; linarith) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (r / (2 * B)) ((K₁ + 1 : ℝ)⁻¹))
      (by positivity : 0 ≤ 2 * B)
    have hcancel : 2 * B * (r / (2 * B)) = r := by field_simp [hB_pos.ne']
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y s ∈ Ω₁ := fun s hs ↦
      hcollar_Ω₁ (Metric.mem_cthickening_of_dist_le (AffineMap.lineMap x y s) x r Ω₀ hx (by
        rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg hs.1]
        nlinarith [norm_nonneg (y - x), hs.2, (by linarith : ‖y - x‖ ≤ r)]))
    have hquad_L₁ := quad_upper_bound_on_segment (K := (K₁ : ℝ))
      (fun s hs ↦ hgrad (AffineMap.lineMap x y s) (hseg s hs).1)
      (fun s hs ↦ by
        have h0mem : AffineMap.lineMap x y (0 : ℝ) ∈ Ω₁ := hseg (0 : ℝ) (left_mem_Icc.2 zero_le_one)
        rw [AffineMap.lineMap_apply_zero] at h0mem
        simpa only [dist_eq_norm] using
          hK₁.dist_le_mul (x := AffineMap.lineMap x y s) (y := x) (hseg s hs) h0mem)
    have hinv := inv_le_half_inv_of_le_inv (by positivity : (0 : ℝ) ≤ (K₁ : ℝ) + 1)
      hα'_pos (min_le_right (r / (2 * B)) (((K₁ : ℝ) + 1)⁻¹))
    have hK_le_α := (mul_le_mul_of_nonneg_right (by linarith : (K₁ : ℝ) / 2 ≤ (2 * α')⁻¹)
      (sq_nonneg ‖y - x‖)).trans
      (quad_inv_lower_bound (fun u ↦ (hα u).1) (fun u ↦ (hα u).2) (y - x))
    simp only [PiLp.sub_apply] at hK_le_α
    exact ⟨hseg, hquad_L₁.trans (by linarith)⟩
  have hβ_Ω₀ : ∀ t : ℕ, β t ∈ Ω₀ := fun t ↦ by
    induction t with
    | zero => simpa [hβ0] using hβ₀_mem
    | succ k ih =>
      have ⟨hseg, hmaj_k⟩ := hstep_maj (β k) (β (k + 1)) ih (hstep k)
      exact ⟨by simpa using (hseg 1 (right_mem_Icc.2 zero_le_one)).1,
        (ipg_step_decrease hτ (hstep k) hmaj_k).1.trans ih.2⟩
  have habs := ipg_clusterPt_isMinOn_of_continuousAt hopen hconv hL₁_conv hgrad
    (fun u ↦ (hα u).1) hlam hτ hstep
    (fun t ↦ (hstep_maj (β t) (β (t + 1)) (hβ_Ω₀ t) (hstep t)).2)
    ⟨L βTilde, fun t ↦ hmin_tilde (hβ_Ω₀ t).1⟩
  obtain ⟨βStar_ex, hβStar_ex_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hβ_Ω₀
  refine ⟨fun t ↦ (hβ_Ω₀ t).1,
    ⟨βStar_ex, hβStar_ex_mem.1, (hφ_lim.mapClusterPt).of_comp hφ_mono.tendsto_atTop⟩,
    fun βStar hclust ↦ ?_⟩
  have hβStar_Ω₀ := hcomp.isClosed.mem_of_mapClusterPt hclust (Eventually.of_forall hβ_Ω₀)
  have hmem_thick := Metric.self_subset_thickening hr_pos Ω₀ hβStar_Ω₀
  exact ⟨hβStar_Ω₀.1, habs.2.2 βStar hβStar_Ω₀.1 (((hK₁.mono ((Metric.thickening_subset_cthickening
    r Ω₀).trans hcollar_Ω₁)).continuousOn.continuousWithinAt hmem_thick).continuousAt
    (Metric.isOpen_thickening.mem_nhds hmem_thick)) hclust⟩

/-- Global convergence of the Inexact Proximal Gradient algorithm on `X_set = Set.univ`, where
`AssumptionGlmOpt Set.univ L₁ G lam` alone guarantees existence of a uniform step-size cap
`α' > 0`. -/
theorem thm_opt_glm_univ {m p : ℕ} {L₁ : BlockVec m p → ℝ}
    {G : BlockVec m p → BlockVec m p} {lam : Fin m → Fin m → ℝ}
    (hassu : AssumptionGlmOpt Set.univ L₁ G lam)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    (β₀ : BlockVec m p) :
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    ∃ α' > 0, ∀ (α : Fin m → ℝ) (hα : ∀ u, 0 < α u ∧ α u ≤ α') (β : ℕ → BlockVec m p),
      β 0 = β₀ →
      (∀ t, IsInexactProxGradStep G α lam (fun u ↦ (hα u).1) hlam τ (β t) (β (t + 1))) →
      (∃ βStar, MapClusterPt βStar atTop β) ∧
        ∀ βStar, MapClusterPt βStar atTop β → IsMinOn L Set.univ βStar := by
  intro L
  have hL_cont : Continuous L := (continuous_iff_continuousAt.2 fun x ↦
    (hassu.2.2.2.2.2.1 x (Set.mem_univ x)).differentiableAt.continuousAt).add
    (continuous_pairPenalty lam)
  let Ω₀ : Set (BlockVec m p) := {β ∈ Set.univ | L β ≤ L β₀}
  have hΩ₀_comp : IsCompact Ω₀ := Metric.isCompact_of_isClosed_isBounded
    ((by ext z; simp [Ω₀] : Ω₀ = L ⁻¹' Set.Iic (L β₀)) ▸ isClosed_Iic.preimage hL_cont)
    (hassu.2.2.2.2.2.2.2 β₀ (Set.mem_univ β₀)).1
  obtain ⟨β₁, _, hβ₁_max⟩ := hΩ₀_comp.cthickening.exists_isMaxOn
    ⟨β₀, Metric.self_subset_cthickening Ω₀ ⟨Set.mem_univ β₀, le_rfl⟩⟩ hL_cont.continuousOn
  obtain ⟨α', hα'_pos, hmain⟩ := thm_opt_glm hassu hlam hτ (Set.mem_univ β₀) hΩ₀_comp
    ⟨1, zero_lt_one, β₁, Set.mem_univ β₁, Set.subset_univ _, fun y hy ↦ hβ₁_max hy⟩
  exact ⟨α', hα'_pos, fun α hα β hβ0 hstep ↦
    ⟨⟨(hmain α hα β hβ0 hstep).2.1.choose, (hmain α hα β hβ0 hstep).2.1.choose_spec.2⟩,
      fun βStar hclust ↦ ((hmain α hα β hβ0 hstep).2.2 βStar hclust).2⟩⟩

/-- Smooth negative log-likelihood term `L₁(β) = ∑_u (1ᵀ log(1 + exp(X_u β_u)) - ⟪X_uᵀ Y_u, β_u⟫)`
for PVF-LASSO logistic regression. -/
noncomputable def logisticSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) : ℝ :=
  ∑ u : Fin m, ((∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β u)) i))) -
    ⟪(X u).transpose.toEuclideanLin (Y u), β u⟫_ℝ)

/-- Definitional unfolding of `logisticSmoothLoss`. -/
theorem logisticSmoothLoss_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    logisticSmoothLoss X Y β = ∑ u : Fin m,
      ((∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β u)) i))) -
        ⟪(X u).transpose.toEuclideanLin (Y u), β u⟫_ℝ) := rfl

/-- Gradient `∇ L₁(β)` for logistic regression, with `u`-th block `X_uᵀ (p_u(β_u) - Y_u)` where
`p_u(β_u)_i = (1 + exp(-(X_u β_u)_i))⁻¹ = Real.sigmoid ((X_u β_u)_i)`. -/
noncomputable def logisticSmoothGrad {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (β : BlockVec m p) : BlockVec m p :=
  WithLp.toLp 2 fun u ↦ (X u).transpose.toEuclideanLin
    (WithLp.toLp 2 (fun i ↦ Real.sigmoid (((X u).toEuclideanLin (β u)) i)) - Y u)

/-- Definitional unfolding of `logisticSmoothGrad`. -/
theorem logisticSmoothGrad_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    logisticSmoothGrad X Y β = WithLp.toLp 2 (fun u ↦ (X u).transpose.toEuclideanLin
      (WithLp.toLp 2 (fun i ↦ Real.sigmoid (((X u).toEuclideanLin (β u)) i)) - Y u)) := rfl

/-- Gradient of `logisticSmoothLoss X Y` is `logisticSmoothGrad X Y`. -/
theorem hasGradientAt_logisticSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    HasGradientAt (logisticSmoothLoss X Y) (logisticSmoothGrad X Y β) β := by
  let g_log : Fin m → BlockVec m p := fun u ↦
    ∑ i : Fin (n u), Real.sigmoid (((X u).toEuclideanLin (β u)) i) •
      blockEmbed u ((X u).transpose.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))
  let g_lin : Fin m → BlockVec m p := fun u ↦ blockEmbed u ((X u).transpose.toEuclideanLin (Y u))
  have hterm : ∀ u : Fin m, HasFDerivAt
      (fun z : BlockVec m p ↦
        (∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (z u)) i))) -
          ⟪(X u).transpose.toEuclideanLin (Y u), z u⟫_ℝ)
      (InnerProductSpace.toDual ℝ (BlockVec m p) (g_log u - g_lin u)) β := fun u ↦ by
    have hlog_i : ∀ i : Fin (n u), HasFDerivAt
        (fun z : BlockVec m p ↦ Real.log (1 + Real.exp (((X u).toEuclideanLin (z u)) i)))
        (InnerProductSpace.toDual ℝ (BlockVec m p)
          (Real.sigmoid (((X u).toEuclideanLin (β u)) i) •
            blockEmbed u
              ((X u).transpose.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))))) β := fun i ↦ by
      refine ((Real.hasDerivAt_log_one_add_exp (((X u).toEuclideanLin (β u)) i)).comp_hasFDerivAt
        β (hasGradientAt_block_coord X u i β).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    have hsum_log : HasFDerivAt
        (fun z : BlockVec m p ↦
          ∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (z u)) i)))
        (InnerProductSpace.toDual ℝ (BlockVec m p) (g_log u)) β := by
      convert HasFDerivAt.sum (fun i (_ : i ∈ Finset.univ) ↦ hlog_i i) using 1
      · funext z; simp
      · rw [map_sum]
    have hlin_u : HasFDerivAt
        (fun z : BlockVec m p ↦ ⟪(X u).transpose.toEuclideanLin (Y u), z u⟫_ℝ)
        (InnerProductSpace.toDual ℝ (BlockVec m p) (g_lin u)) β := by
      rw [(funext fun z ↦ (inner_blockEmbed_left u _ z).symm :
        (fun z : BlockVec m p ↦ ⟪(X u).transpose.toEuclideanLin (Y u), z u⟫_ℝ) =
          fun z ↦ ⟪g_lin u, z⟫_ℝ)]
      refine (innerSL ℝ (g_lin u)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [map_sub]; exact hsum_log.sub hlin_u
  rw [hasGradientAt_iff_hasFDerivAt]
  convert HasFDerivAt.sum (fun u (_ : u ∈ Finset.univ) ↦ hterm u) using 1
  · funext z; simp [logisticSmoothLoss_def]
  · rw [← map_sum]; congr 1
    refine PiLp.ext fun u ↦ ?_
    rw [logisticSmoothGrad_def, PiLp.toLp_apply, piLp_sum_apply, Finset.sum_eq_single u]
    · rw [PiLp.sub_apply]; dsimp only [g_lin, g_log]
      rw [blockEmbed_apply_self, map_sub, piLp_sum_apply]
      congr 1
      have hvec : WithLp.toLp 2 (fun i ↦ Real.sigmoid (((X u).toEuclideanLin (β u)) i)) =
          ∑ i : Fin (n u), Real.sigmoid (((X u).toEuclideanLin (β u)) i) •
            EuclideanSpace.single i (1 : ℝ) := PiLp.ext fun j ↦ by
        rw [PiLp.toLp_apply, piLp_sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [EuclideanSpace.single, hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hvec, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, PiLp.smul_apply, blockEmbed_apply_self]
    · intro v _ hvu
      rw [PiLp.sub_apply]; dsimp only [g_log, g_lin]
      rw [blockEmbed_apply_of_ne hvu.symm, sub_zero, piLp_sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [PiLp.smul_apply, blockEmbed_apply_of_ne hvu.symm, smul_zero]
    · intro hu; exact (hu (Finset.mem_univ u)).elim

/-- Global convexity of `logisticSmoothLoss X Y`. -/
theorem convexOn_logisticSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) :
    ConvexOn ℝ Set.univ (logisticSmoothLoss X Y) := by
  have hlog_conv := (StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (Continuous.log (by fun_prop : Continuous fun t : ℝ ↦ 1 + Real.exp t)
      (fun t ↦ (add_pos zero_lt_one (Real.exp_pos t)).ne')).continuousOn (by
      rw [interior_univ, Real.deriv_log_one_add_exp]
      exact Real.sigmoid_strictMono.strictMonoOn Set.univ)).convexOn
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [logisticSmoothLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hcoord_le :
      (∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin ((a • β₁ + b • β₂) u)) i))) ≤
        a * (∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β₁ u)) i))) +
          b * (∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β₂ u)) i))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlin : ((X u).toEuclideanLin ((a • β₁ + b • β₂) u)) i =
        a * ((X u).toEuclideanLin (β₁ u)) i + b * ((X u).toEuclideanLin (β₂ u)) i := by
      simp [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul]
    rw [hlin]; simpa [smul_eq_mul] using hlog_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hlin_eq : ⟪(X u).transpose.toEuclideanLin (Y u), (a • β₁ + b • β₂) u⟫_ℝ =
      a * ⟪(X u).transpose.toEuclideanLin (Y u), β₁ u⟫_ℝ +
        b * ⟪(X u).transpose.toEuclideanLin (Y u), β₂ u⟫_ℝ := by
    simp [PiLp.add_apply, PiLp.smul_apply, inner_add_right, real_inner_smul_right]
  linarith

/-- Block step size `(‖X_uᵀ X_u‖ / 4)⁻¹` for logistic regression IPG. -/
noncomputable def logisticStepSize {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (u : Fin m) : ℝ :=
  (‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((X u).transpose * X u)‖ / 4)⁻¹

/-- Definitional unfolding of `logisticStepSize`. -/
theorem logisticStepSize_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (u : Fin m) :
    logisticStepSize X u = (‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((X u).transpose * X u)‖ / 4)⁻¹ := rfl

/-- Strict positivity of `logisticStepSize X u` whenever `X u ≠ 0`. -/
theorem logisticStepSize_pos {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) {u : Fin m} (hXu : X u ≠ 0) :
    0 < logisticStepSize X u := by
  rw [logisticStepSize_def]
  exact inv_pos.2 (div_pos (opNorm_transpose_mul_self_pos hXu) (by norm_num))

/-- Quadratic upper bound (descent majorization) for the logistic regression smooth loss whenever
`0 < α u` and `α u ≤ logisticStepSize X u` (in particular for `α u = logisticStepSize X u` when
`X u ≠ 0`). -/
theorem logisticSmoothLoss_quad_upper_bound {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    {α : Fin m → ℝ} (hα : ∀ u, 0 < α u ∧ α u ≤ logisticStepSize X u)
    (β β' : BlockVec m p) :
    logisticSmoothLoss X Y β' ≤
      logisticSmoothLoss X Y β + ⟪logisticSmoothGrad X Y β, β' - β⟫_ℝ +
        ∑ u : Fin m, (2 * α u)⁻¹ * ‖β' u - β u‖ ^ 2 := by
  rw [logisticSmoothLoss_def, logisticSmoothLoss_def, PiLp.inner_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hlog_sum :
      ∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β' u)) i)) ≤
        (∑ i : Fin (n u), Real.log (1 + Real.exp (((X u).toEuclideanLin (β u)) i))) +
          (∑ i : Fin (n u), Real.sigmoid (((X u).toEuclideanLin (β u)) i) *
            (((X u).toEuclideanLin (β' u)) i - ((X u).toEuclideanLin (β u)) i)) +
          (1 / 8) * ‖(X u).toEuclideanLin (β' u - β u)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    conv_rhs => rw [show ((X u).toEuclideanLin (β' u - β u)) i =
      ((X u).toEuclideanLin (β' u)) i - ((X u).toEuclideanLin (β u)) i by
        rw [map_sub, PiLp.sub_apply], Real.norm_eq_abs, sq_abs]
    exact log_one_add_exp_quad_upper (((X u).toEuclideanLin (β u)) i)
      (((X u).toEuclideanLin (β' u)) i)
  have hinner_u : ⟪logisticSmoothGrad X Y β u, (β' - β) u⟫_ℝ =
      (∑ i : Fin (n u), Real.sigmoid (((X u).toEuclideanLin (β u)) i) *
        (((X u).toEuclideanLin (β' u)) i - ((X u).toEuclideanLin (β u)) i)) -
      ⟪(X u).transpose.toEuclideanLin (Y u), β' u - β u⟫_ℝ := by
    rw [logisticSmoothGrad_def, PiLp.toLp_apply, PiLp.sub_apply, map_sub, inner_sub_left]
    congr 1
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (X u),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      PiLp.inner_apply, map_sub]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.toLp_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hquad_u := quad_opNorm_le_stepSize_inv (X u) (by norm_num : (0 : ℝ) < 4)
    (hα u).1 (by simpa [logisticStepSize_def, div_eq_mul_inv, mul_comm] using (hα u).2) (β' u - β u)
  rw [show (1 : ℝ) / (2 * 4) = 1 / 8 by norm_num] at hquad_u
  have hlin_sub : ⟪(X u).transpose.toEuclideanLin (Y u), β' u - β u⟫_ℝ =
      ⟪(X u).transpose.toEuclideanLin (Y u), β' u⟫_ℝ -
        ⟪(X u).transpose.toEuclideanLin (Y u), β u⟫_ℝ := inner_sub_right _ _ _
  linarith

end GeneralRegressionAndLogistic

/-! ### 3. Non-vacuity benchmark witness -/

section BenchmarkWitness

private lemma mat_one_toEuclideanLin (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
  PiLp.ext fun j ↦ by simp [Matrix.toEuclideanLin]

/-- Non-degenerate 2-category, `p = 2` benchmark witness showing joint consistency of
`linStepSize`, `logisticStepSize`, `exactProxGradMap`,
`isBounded_sublevel_pvfLinearObj_of_injective`, `thm_opt_ls`, and `AssumptionGlmOpt`. -/
theorem ipg_optimization_benchmark_witness :
    let X : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Y : RespVec (m := 2) (fun _ ↦ 2) := 0
    let lam : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let α : Fin 2 → ℝ := linStepSize X
    let β : ℕ → BlockVec 2 2 := fun _ ↦ 0
    ∀ (hαPos : ∀ u, 0 < α u),
      (∀ u, 0 < α u ∧ α u ≤ linStepSize X u) ∧
        (∀ u, 0 < logisticStepSize X u) ∧
        Bornology.IsBounded
          {z : BlockVec 2 2 | pvfLinearObj X Y (fun _ ↦ 1) lam z ≤
            pvfLinearObj X Y (fun _ ↦ 1) lam (β 0)} ∧
        (∀ t, IsInexactProxGradStep (linSmoothGrad X Y) α lam hαPos
          (fun _ _ _ ↦ zero_le_one) 1 (β t) (β (t + 1))) ∧
        ((∃ βStar, MapClusterPt βStar atTop β) ∧
          ∀ βStar, MapClusterPt βStar atTop β →
            IsMinOn (pvfLinearObj X Y (fun _ ↦ 1) lam) Set.univ βStar) ∧
        AssumptionGlmOpt Set.univ (pvfSmoothLoss X Y (fun _ ↦ 1)) (linSmoothGrad X Y) lam := by
  intro X Y lam α β hαPos
  have hX_ne : ∀ u : Fin 2, X u ≠ 0 := fun _ h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [X] at h00
  have hinj : ∀ u : Fin 2, Function.Injective (X u).mulVec := fun u v₁ v₂ h ↦ by simpa [X] using h
  have hΩ := isBounded_sublevel_pvfLinearObj_of_injective X Y hinj (fun _ _ _ ↦ zero_le_one) (β 0)
  have hmin0 : IsMinOn (pvfLinearObj X Y (fun _ ↦ 1) lam) Set.univ 0 := fun z _ ↦ by
    change pvfLinearObj X Y (fun _ ↦ 1) lam 0 ≤ pvfLinearObj X Y (fun _ ↦ 1) lam z
    rw [pvfLinearObj_def, pvfLinearObj_def]
    refine add_le_add ?_ ?_
    · refine le_of_eq_of_le ?_
        (Finset.sum_nonneg fun u _ ↦ mul_nonneg zero_le_one (sq_nonneg _))
      simp [Y]
    · have h0 : pairPenalty lam (0 : BlockVec 2 2) = 0 := by
        rw [pairPenalty_def]; simp
      simpa [h0] using pairPenalty_nonneg (lam := lam) (fun _ _ _ ↦ zero_le_one) z
  have hshift0 : (WithLp.toLp 2 fun u ↦ (0 : BlockVec 2 2) u - α u • linSmoothGrad X Y 0 u) = 0 :=
    PiLp.ext fun u ↦ PiLp.ext fun j ↦ by simp [linSmoothGrad_def, Y]
  have hshift0' :
      (WithLp.toLp 2 fun u ↦ (0 : EuclideanSpace ℝ (Fin 2)) - α u • linSmoothGrad X Y 0 u) = 0 :=
    by simpa using hshift0
  have hfix0 : exactProxGradMap α lam hαPos (fun _ _ _ ↦ zero_le_one) (0 : BlockVec 2 2) = 0 := by
    have h := (exactProxGradMap_grad_eq_self_iff_isMinOn
      (convexOn_pvfSmoothLoss X Y (fun _ ↦ zero_le_one))
      (hasGradientAt_linSmoothLoss X Y 0) α lam hαPos (fun _ _ _ ↦ zero_le_one)).2 hmin0
    change exactProxGradMap α lam hαPos (fun _ _ _ ↦ zero_le_one)
      (WithLp.toLp 2 fun u ↦ (0 : EuclideanSpace ℝ (Fin 2)) - α u • linSmoothGrad X Y 0 u) = 0
      at h
    rwa [hshift0'] at h
  have hstep : ∀ t, IsInexactProxGradStep (linSmoothGrad X Y) α lam hαPos
      (fun _ _ _ ↦ zero_le_one) 1 (β t) (β (t + 1)) := fun t ↦ by
    rw [isInexactProxGradStep_iff]; dsimp [β]; rw [hshift0', hfix0]; simp
  refine ⟨fun u ↦ ⟨hαPos u, le_rfl⟩, fun u ↦ logisticStepSize_pos X (hX_ne u), hΩ, hstep,
    thm_opt_ls (lam := lam) (β := β) X Y (fun u ↦ ⟨hαPos u, le_rfl⟩)
      (fun _ _ _ ↦ zero_le_one) zero_lt_one hΩ hstep,
    assumptionGlmOpt_iff.2 ⟨Set.univ_nonempty, isOpen_univ, convex_univ,
      ⟨0, Set.mem_univ _, WithLp.toLp 2 (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)), Set.mem_univ _,
        fun heq ↦ by linarith [(by simp [pvfSmoothLoss_def, Y] :
            pvfSmoothLoss X Y (fun _ ↦ 1) 0 = 0),
          (by rw [pvfSmoothLoss_def]; simp [Y, X] :
            pvfSmoothLoss X Y (fun _ ↦ 1)
              (WithLp.toLp 2 (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ))) = 2)]⟩,
      convexOn_pvfSmoothLoss X Y (fun _ ↦ zero_le_one), fun x _ ↦ hasGradientAt_linSmoothLoss X Y x,
      ⟨0, Set.mem_univ 0, hmin0⟩, fun βHat _ ↦ ⟨?_,
        2, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩⟩⟩
  · have hsub := isBounded_sublevel_pvfLinearObj_of_injective X Y hinj
      (fun _ _ _ ↦ zero_le_one) βHat
    simpa only [Set.mem_univ, true_and, pvfLinearObj_def, pvfSmoothLoss_def] using hsub
  have hdiff : linSmoothGrad X Y x - linSmoothGrad X Y y = (2 : ℝ) • (x - y) :=
    PiLp.ext fun u ↦ PiLp.ext fun j ↦ by
      simp [linSmoothGrad_def, Y, X, sub_eq_add_neg]
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg zero_le_two]; simp

end BenchmarkWitness

end Papers.arxiv_2511_06542
