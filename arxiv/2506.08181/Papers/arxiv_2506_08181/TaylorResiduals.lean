module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.CubicSubproblem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor Bounds, Derivative Residuals, and Single-Step Cubic Decrease Estimates

This module formalizes the gradient and Hessian approximation residuals, second-order Lipschitz
Taylor bounds, and the single-step decrease and weighted-gradient estimates from Section 2 of
`arXiv:2506.08181v1` over `EuclideanSpace ℝ (Fin n)`, proved under standard Lean axioms:

- **Derivative approximation residuals**: `gradResidual` (`∇ F_j(x) - g_j`) and `hessResidual`
  (`∇² F_j(x) - H_j`), matching the exact signs in `\label{definition-approxGrad-Hessian}`,
  together with norm-symmetry helpers `norm_sub_grad_eq_gradResidual` and
  `norm_sub_hessianOp_eq_hessResidual`.
- **Lipschitz-Hessian Taylor remainder bounds**: `abs_sub_quadApprox_le` and
  `norm_grad_sub_hessianOp_le`, derived from the fundamental theorem of calculus
  along the segment `t ↦ x + t • (y - x)`.
- **Single-step model decrease and two-point recursive bound**: exact residual bound
  `apply_le_of_cubicModel_nonpos_residual`,
  two-point bound `apply_le_of_cubicModel_nonpos`, and threshold recursive bounds
  `apply_sub_le_of_sigma_ge_threshold` and `sub_apply_le_of_sigma_ge_threshold`.
- **Approximate-KKT convex-combination gradient norm bound**: exact pointwise-maximum residual
  bound `norm_weightedGrad_le_max_residual` and its two-point
  specializations `norm_weightedGrad_le_of_sum_grad_cubicModelComp_le`,
  `norm_weightedGrad_le_of_isApproxKKTPair`, and `norm_weightedGrad_le_of_isApproxKKTPair_max`,
  proved without assuming symmetry of the Hessian approximations `H j` via the symmetrization
  identity `∇² F_j - (1 / 2) • (H_j + H_j*) = (1 / 2) • (E^H_j + (E^H_j)*)`.

## Main declarations

- `Papers.arxiv_2506_08181.gradResidual`, `Papers.arxiv_2506_08181.hessResidual`
- `Papers.arxiv_2506_08181.abs_sub_quadApprox_le`,
  `Papers.arxiv_2506_08181.norm_grad_sub_hessianOp_le`
- `Papers.arxiv_2506_08181.apply_le_of_cubicModel_nonpos_residual`,
  `Papers.arxiv_2506_08181.apply_le_of_cubicModel_nonpos`,
  `Papers.arxiv_2506_08181.apply_sub_le_of_sigma_ge_threshold`,
  `Papers.arxiv_2506_08181.sub_apply_le_of_sigma_ge_threshold`
- `Papers.arxiv_2506_08181.norm_weightedGrad_le_max_residual`,
  `Papers.arxiv_2506_08181.norm_weightedGrad_le_of_sum_grad_cubicModelComp_le`,
  `Papers.arxiv_2506_08181.norm_weightedGrad_le_of_isApproxKKTPair`,
  `Papers.arxiv_2506_08181.norm_weightedGrad_le_of_isApproxKKTPair_max`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`, Section 2):
- Quadratic Taylor remainder `\label{eq:2.2}` (lines 362–365): `abs_sub_quadApprox_le`.
- Gradient Taylor remainder `\label{eq:2.3}` (lines 367–370): `norm_grad_sub_hessianOp_le`.
- Residuals `\label{definition-approxGrad-Hessian}` (lines 385–387):
  `gradResidual`, `hessResidual`.
- Lemma 2.2 (`\label{lem:basic1}`, lines 383–407):
  `apply_le_of_cubicModelComp_nonpos`, `apply_le_of_cubicModel_nonpos_residual`,
  `apply_le_of_cubicModel_nonpos` (without requiring the unused scalar `κ_G > 0` in the printed
  statement of Lemma 2.2).
- Corollary 2.3 (`\label{lem:2.2}`, lines 413–448):
  `apply_sub_le_of_sigma_ge_threshold`, `sub_apply_le_of_sigma_ge_threshold`.
- Lemma 2.4 (`\label{lem3:basic-gt+1<Deltax}`, lines 453–485):
  `norm_weightedGrad_le_max_residual`, `norm_weightedGrad_le_of_sum_grad_cubicModelComp_le`,
  `norm_weightedGrad_le_of_isApproxKKTPair`, `norm_weightedGrad_le_of_isApproxKKTPair_max`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient ContDiff

section ResidualsAndTaylorBounds

/-- Gradient approximation residual vector `E^G_j(x) := ∇ F_j(x) - g_j` between the exact gradient
of `F · j` at `x` and its approximation `g j`. -/
noncomputable def gradResidual {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ F y j) x - g j

/-- Definitional unfolding of `gradResidual`. -/
theorem gradResidual_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    gradResidual F g x j = gradient (fun y ↦ F y j) x - g j := by
  rfl

/-- Evaluation formula for `gradResidual`. -/
@[simp, grind =]
theorem gradResidual_apply {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    gradResidual F g x j = gradient (fun y ↦ F y j) x - g j := by
  rfl

/-- Norm symmetry `‖g j - gradient (fun y ↦ F y j) x‖ = ‖gradResidual F g x j‖`. -/
theorem norm_sub_grad_eq_gradResidual {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖g j - gradient (fun y ↦ F y j) x‖ = ‖gradResidual F g x j‖ := by
  rw [gradResidual_def, norm_sub_rev]

/-- Hessian approximation residual operator `E^H_j(x) := ∇² F_j(x) - H_j` between the exact Hessian
operator of `F · j` at `x` and its approximation `H j`. -/
noncomputable def hessResidual {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  hessianOp (fun y ↦ F y j) x - H j

/-- Definitional unfolding of `hessResidual`. -/
theorem hessResidual_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    hessResidual F H x j = hessianOp (fun y ↦ F y j) x - H j := by
  rfl

/-- Evaluation formula for `hessResidual`. -/
@[simp, grind =]
theorem hessResidual_apply {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (u : EuclideanSpace ℝ (Fin n)) :
    hessResidual F H x j u = hessianOp (fun y ↦ F y j) x u - H j u := by
  rfl

/-- Operator-norm symmetry `‖H j - hessianOp (fun y ↦ F y j) x‖ = ‖hessResidual F H x j‖`. -/
theorem norm_sub_hessianOp_eq_hessResidual {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ‖H j - hessianOp (fun y ↦ F y j) x‖ = ‖hessResidual F H x j‖ := by
  rw [hessResidual_def, norm_sub_rev]

/-- First-order Lipschitz-Hessian gradient Taylor remainder bound:
`‖∇ f(y) - ∇ f(x) - ∇² f(x)(y - x)‖ ≤ (L_j / 2) * ‖y - x‖ ^ 2` when `f` is `C^2` with
`L_j`-Lipschitz `hessianOp f`. -/
theorem norm_grad_sub_hessianOp_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_j : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hlip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖hessianOp f y - hessianOp f z‖ ≤ L_j * ‖y - z‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f y - gradient f x - hessianOp f x (y - x)‖ ≤ (L_j / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  let gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient f
  have hgrad_cd : ContDiff ℝ 1 gradF := by
    let toDualInv :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have heq : gradF = toDualInv ∘ fderiv ℝ f := rfl
    rw [heq]
    exact toDualInv.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
  have hgrad_diff : Differentiable ℝ gradF := hgrad_cd.differentiable one_ne_zero
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ gradF (x + t • (y - x)) - t • hessianOp f x (y - x)
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ((hessianOp f (x + t • (y - x)) - hessianOp f x) (y - x)) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ gradF (x + s • (y - x)))
        (hessianOp f (x + t • (y - x)) (y - x)) t := by
      simpa only [Function.comp_def, hessianOp_def] using
        (hgrad_diff (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hpath
    have h2 : HasDerivAt (fun s : ℝ ↦ s • hessianOp f x (y - x))
        (hessianOp f x (y - x)) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (hessianOp f x (y - x))
    exact h1.sub h2
  have hcont_v : Continuous (fun t : ℝ ↦
      (hessianOp f (x + t • (y - x)) - hessianOp f x) (y - x)) := by
    have hcont_op : Continuous (hessianOp f) := by
      have heq : hessianOp f = fun z ↦ fderiv ℝ gradF z := funext fun z ↦ hessianOp_def f z
      rw [heq]
      exact hgrad_cd.continuous_fderiv one_ne_zero
    exact ((hcont_op.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).clm_apply continuous_const
  have h1 : φ 1 - φ 0 = gradient f y - gradient f x - hessianOp f x (y - x) := by
    simp only [φ, one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero]
    abel
  have hint_eq :
      (∫ t in (0 : ℝ)..1, (hessianOp f (x + t • (y - x)) - hessianOp f x) (y - x)) =
        φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (hcont_v.intervalIntegrable 0 1)
  rw [← h1, ← hint_eq]
  have hle_int :
      ‖∫ t in (0 : ℝ)..1, (hessianOp f (x + t • (y - x)) - hessianOp f x) (y - x)‖ ≤
        ∫ t in (0 : ℝ)..1, L_j * ‖y - x‖ ^ 2 * t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hlip_t := hlip (x + t • (y - x)) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip_t
    calc
      ‖(hessianOp f (x + t • (y - x)) - hessianOp f x) (y - x)‖
          ≤ ‖hessianOp f (x + t • (y - x)) - hessianOp f x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_j * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
      _ = L_j * ‖y - x‖ ^ 2 * t := by ring
  refine hle_int.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Quadratic Taylor remainder bound under Lipschitz `hessianOp`:
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2) * ⟪∇² f(x)(y - x), y - x⟫_ℝ| ≤ (L_j / 6) * ‖y - x‖ ^ 3`. -/
theorem abs_sub_quadApprox_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_j : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hlip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖hessianOp f y - hessianOp f z‖ ≤ L_j * ‖y - z‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪hessianOp f x (y - x), y - x⟫_ℝ| ≤
      (L_j / 6 : ℝ) * ‖y - x‖ ^ 3 := by
  let ψ : ℝ → ℝ := fun t ↦
    f (x + t • (y - x)) - f x - t * ⟪gradient f x, y - x⟫_ℝ -
      (t ^ 2 / 2 : ℝ) * ⟪hessianOp f x (y - x), y - x⟫_ℝ
  let dψ : ℝ → ℝ := fun t ↦
    ⟪gradient f (x + t • (y - x)) - gradient f x - t • hessianOp f x (y - x), y - x⟫_ℝ
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (dψ t) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have hf0 : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := by
      have hg := (hf_diff (x + t • (y - x))).hasGradientAt.hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hg.comp_hasDerivAt t hpath
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, y - x⟫_ℝ)
        ⟪gradient f x, y - x⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪gradient f x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2 : ℝ) * ⟪hessianOp f x (y - x), y - x⟫_ℝ)
        (t * ⟪hessianOp f x (y - x), y - x⟫_ℝ) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1
        ring
      exact hp.mul_const _
    convert ((hf0.sub (hasDerivAt_const t (f x))).sub hlin).sub hquad using 1
    simp only [dψ, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hcont_dψ : Continuous dψ := by
    have hgrad_cd : ContDiff ℝ 1 (gradient f) := by
      let toDualInv :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      have heq : gradient f = toDualInv ∘ fderiv ℝ f := rfl
      rw [heq]
      exact toDualInv.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
    have hvec : Continuous (fun t : ℝ ↦
        gradient f (x + t • (y - x)) - gradient f x - t • hessianOp f x (y - x)) :=
      ((hgrad_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
        continuous_const).sub (continuous_id.smul continuous_const)
    exact hvec.inner continuous_const
  have hint_eq : (∫ t in (0 : ℝ)..1, dψ t) = ψ 1 - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (hcont_dψ.intervalIntegrable 0 1)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 =
      f y - f x - ⟪gradient f x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪hessianOp f x (y - x), y - x⟫_ℝ := by
    simp [ψ]
  rw [← hψ1, ← sub_zero (ψ 1), ← hψ0, ← hint_eq, ← Real.norm_eq_abs]
  have hbound :
      ‖∫ t in (0 : ℝ)..1, dψ t‖ ≤ ∫ t in (0 : ℝ)..1, (L_j / 2 : ℝ) * ‖y - x‖ ^ 3 * t ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hrem_t := norm_grad_sub_hessianOp_le hf hlip x (x + t • (y - x))
    have hsub_t : x + t • (y - x) - x = t • (y - x) := add_sub_cancel_left _ _
    rw [hsub_t, map_smul, norm_smul, Real.norm_of_nonneg ht.1.le] at hrem_t
    have hcs : |dψ t| ≤
        ‖gradient f (x + t • (y - x)) - gradient f x - t • hessianOp f x (y - x)‖ * ‖y - x‖ :=
      abs_real_inner_le_norm _ _
    rw [Real.norm_eq_abs]
    calc
      |dψ t| ≤ ((L_j / 2 : ℝ) * (t * ‖y - x‖) ^ 2) * ‖y - x‖ :=
        hcs.trans (mul_le_mul_of_nonneg_right hrem_t (norm_nonneg _))
      _ = (L_j / 2 : ℝ) * ‖y - x‖ ^ 3 * t ^ 2 := by ring
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Componentwise cubic-model residual bound: if `HasLipschitzHessian F L_vec` and
`cubicModelComp g H x σ j x_plus ≤ 0`, then
`F x_plus j ≤ F x j + ‖gradResidual F g x j‖ * ‖x_plus - x‖ +`
`(1 / 2) * ‖hessResidual F H x j‖ * ‖x_plus - x‖ ^ 2 + ((L_vec j - σ) / 6) * ‖x_plus - x‖ ^ 3`. -/
theorem apply_le_of_cubicModelComp_nonpos {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_plus : EuclideanSpace ℝ (Fin n)} {σ : ℝ} {j : Fin m}
    (hMj : cubicModelComp g H x σ j x_plus ≤ 0) :
    F x_plus j ≤
      F x j + ‖gradResidual F g x j‖ * ‖x_plus - x‖ +
        (1 / 2 : ℝ) * ‖hessResidual F H x j‖ * ‖x_plus - x‖ ^ 2 +
        ((L_vec j - σ) / 6 : ℝ) * ‖x_plus - x‖ ^ 3 := by
  let d : EuclideanSpace ℝ (Fin n) := x_plus - x
  have htay : F x_plus j - F x j ≤
      ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x d, d⟫_ℝ +
        (L_vec j / 6 : ℝ) * ‖d‖ ^ 3 := by
    have hrem := (abs_le.mp (abs_sub_quadApprox_le (hF.contDiff j) (hF.lipschitz j) x x_plus)).2
    linarith
  have hMj' : ⟪g j, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H j d, d⟫_ℝ + (σ / 6 : ℝ) * ‖d‖ ^ 3 ≤ 0 := by
    rwa [cubicModelComp_apply] at hMj
  have hEG : ⟪gradResidual F g x j, d⟫_ℝ ≤ ‖gradResidual F g x j‖ * ‖d‖ :=
    (abs_le.mp (abs_real_inner_le_norm (gradResidual F g x j) d)).2
  have hEH :
      (1 / 2 : ℝ) * ⟪hessResidual F H x j d, d⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖hessResidual F H x j‖ * ‖d‖ ^ 2 := by
    have hc := (abs_le.mp (abs_real_inner_le_norm (hessResidual F H x j d) d)).2
    have hop : ‖hessResidual F H x j d‖ ≤ ‖hessResidual F H x j‖ * ‖d‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h1 : ⟪hessResidual F H x j d, d⟫_ℝ ≤ ‖hessResidual F H x j‖ * ‖d‖ ^ 2 := by
      calc
        ⟪hessResidual F H x j d, d⟫_ℝ ≤ ‖hessResidual F H x j d‖ * ‖d‖ := hc
        _ ≤ (‖hessResidual F H x j‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ = ‖hessResidual F H x j‖ * ‖d‖ ^ 2 := by ring
    linarith
  have hsplit :
      ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪hessianOp (fun y ↦ F y j) x d, d⟫_ℝ =
        (⟪g j, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H j d, d⟫_ℝ) +
          ⟪gradResidual F g x j, d⟫_ℝ +
          (1 / 2 : ℝ) * ⟪hessResidual F H x j d, d⟫_ℝ := by
    simp only [gradResidual_apply, hessResidual_apply, inner_sub_left]
    ring
  linarith

/-- Single-step cubic-model objective bound in terms of the derivative residuals: if
`HasLipschitzHessian F L_vec` and `cubicModel g H x σ x_plus ≤ 0`, then for every `j`,
`F x_plus j ≤ F x j + ‖gradResidual F g x j‖ * ‖x_plus - x‖ +`
`(1 / 2) * ‖hessResidual F H x j‖ * ‖x_plus - x‖ ^ 2 + ((L - σ) / 6) * ‖x_plus - x‖ ^ 3`,
where `L = maxLipschitzConst L_vec`. -/
theorem apply_le_of_cubicModel_nonpos_residual {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_plus : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hM : cubicModel g H x σ x_plus ≤ 0) (j : Fin m) :
    F x_plus j ≤
      F x j + ‖gradResidual F g x j‖ * ‖x_plus - x‖ +
        (1 / 2 : ℝ) * ‖hessResidual F H x j‖ * ‖x_plus - x‖ ^ 2 +
        ((maxLipschitzConst L_vec - σ) / 6 : ℝ) * ‖x_plus - x‖ ^ 3 := by
  have hMj : cubicModelComp g H x σ j x_plus ≤ 0 :=
    (cubicModel_le_iff g H x σ x_plus 0).mp hM j
  have hcomp := apply_le_of_cubicModelComp_nonpos hF hMj
  have hL : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  have hmul :
      ((L_vec j - σ) / 6 : ℝ) * ‖x_plus - x‖ ^ 3 ≤
        ((maxLipschitzConst L_vec - σ) / 6 : ℝ) * ‖x_plus - x‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) 3)
  linarith

/-- Two-point cubic-model objective bound when residuals at `x` satisfy
`‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2` and
`‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖` with `0 ≤ κ_G, 0 ≤ κ_H` and
`cubicModel g H x σ x_plus ≤ 0`. -/
theorem apply_le_of_cubicModel_nonpos {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H σ : ℝ}
    (hκG : 0 ≤ κ_G) (hκH : 0 ≤ κ_H)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖)
    (hM : cubicModel g H x σ x_plus ≤ 0) (j : Fin m) :
    F x_plus j - F x j ≤
      ((L_vec j / 6 : ℝ) - σ / 6) * ‖x_plus - x‖ ^ 3 +
        (κ_G + κ_H / 2 : ℝ) * (‖x_plus - x‖ ^ 3 + ‖x - x_hat‖ ^ 3) := by
  let d : EuclideanSpace ℝ (Fin n) := x_plus - x
  let d_hat : EuclideanSpace ℝ (Fin n) := x - x_hat
  have hMj : cubicModelComp g H x σ j x_plus ≤ 0 :=
    (cubicModel_le_iff g H x σ x_plus 0).mp hM j
  have hcomp := apply_le_of_cubicModelComp_nonpos hF hMj
  have hEG : ‖gradResidual F g x j‖ * ‖d‖ ≤ κ_G * (‖d‖ ^ 3 + ‖d_hat‖ ^ 3) := by
    have h1 : ‖gradResidual F g x j‖ * ‖d‖ ≤ κ_G * (‖d_hat‖ ^ 2 * ‖d‖) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hG j) (norm_nonneg d)
    have h3a : ‖d_hat‖ ^ 2 * ‖d‖ ≤ ‖d‖ ^ 3 + ‖d_hat‖ ^ 3 := by
      have hd_nn : 0 ≤ ‖d‖ := norm_nonneg d
      have hdh_nn : 0 ≤ ‖d_hat‖ := norm_nonneg d_hat
      nlinarith [sq_nonneg (‖d‖ - ‖d_hat‖),
        mul_nonneg (sq_nonneg (‖d‖ - ‖d_hat‖)) (add_nonneg hd_nn hdh_nn)]
    exact h1.trans (mul_le_mul_of_nonneg_left h3a hκG)
  have hEH :
      (1 / 2 : ℝ) * ‖hessResidual F H x j‖ * ‖d‖ ^ 2 ≤
        (κ_H / 2 : ℝ) * (‖d‖ ^ 3 + ‖d_hat‖ ^ 3) := by
    have h1 : (1 / 2 : ℝ) * ‖hessResidual F H x j‖ * ‖d‖ ^ 2 ≤
        (κ_H / 2 : ℝ) * (‖d_hat‖ * ‖d‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (hH j) (sq_nonneg ‖d‖)
      linarith
    have h3b : ‖d_hat‖ * ‖d‖ ^ 2 ≤ ‖d‖ ^ 3 + ‖d_hat‖ ^ 3 := by
      have hd_nn : 0 ≤ ‖d‖ := norm_nonneg d
      have hdh_nn : 0 ≤ ‖d_hat‖ := norm_nonneg d_hat
      nlinarith [mul_nonneg (sq_nonneg ‖d_hat‖) hd_nn,
        mul_nonneg (sq_nonneg (‖d‖ - ‖d_hat‖)) (add_nonneg hd_nn hdh_nn)]
    exact h1.trans (mul_le_mul_of_nonneg_left h3b (by linarith))
  linarith

/-- Recursive two-point decrease bound when `1 ≤ ρ` and
`σ ≥ 2 * (maxLipschitzConst L_vec + 3 * ρ * (2 * κ_G + κ_H))`:
`F x_plus j - F x j ≤ (σ / (12 * ρ)) * ‖x - x_hat‖ ^ 3 - (σ / 12) * ‖x_plus - x‖ ^ 3`. -/
theorem apply_sub_le_of_sigma_ge_threshold {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H ρ σ : ℝ}
    (hκG : 0 ≤ κ_G) (hκH : 0 ≤ κ_H) (hρ : 1 ≤ ρ)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖)
    (hM : cubicModel g H x σ x_plus ≤ 0)
    (hσ : 2 * (maxLipschitzConst L_vec + 3 * ρ * (2 * κ_G + κ_H)) ≤ σ) (j : Fin m) :
    F x_plus j - F x j ≤
      (σ / (12 * ρ)) * ‖x - x_hat‖ ^ 3 - (σ / 12 : ℝ) * ‖x_plus - x‖ ^ 3 := by
  have hL : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
  have h1 :
      F x_plus j - F x j ≤
        ((maxLipschitzConst L_vec / 6 : ℝ) - σ / 6 + (κ_G + κ_H / 2)) * ‖x_plus - x‖ ^ 3 +
          (κ_G + κ_H / 2 : ℝ) * ‖x - x_hat‖ ^ 3 := by
    have hlem := apply_le_of_cubicModel_nonpos hF hκG hκH hG hH hM j
    have hLmul : (L_vec j / 6 : ℝ) * ‖x_plus - x‖ ^ 3 ≤
        (maxLipschitzConst L_vec / 6 : ℝ) * ‖x_plus - x‖ ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) 3)
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have hcoef1 :
      (maxLipschitzConst L_vec / 6 : ℝ) - σ / 6 + (κ_G + κ_H / 2) ≤ -(σ / 12) := by
    have hκ_le : (κ_G + κ_H / 2 : ℝ) ≤ ρ * (κ_G + κ_H / 2) :=
      le_mul_of_one_le_left (by linarith) hρ
    linarith
  have hcoef2 : (κ_G + κ_H / 2 : ℝ) ≤ σ / (12 * ρ) := by
    have h12 : 12 * ρ * (κ_G + κ_H / 2) ≤ σ := by
      have hLnn : 0 ≤ maxLipschitzConst L_vec := maxLipschitzConst_nonneg hF.nonneg
      linarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hmul1 :
      ((maxLipschitzConst L_vec / 6 : ℝ) - σ / 6 + (κ_G + κ_H / 2)) * ‖x_plus - x‖ ^ 3 ≤
        -(σ / 12 : ℝ) * ‖x_plus - x‖ ^ 3 :=
    mul_le_mul_of_nonneg_right hcoef1 (pow_nonneg (norm_nonneg _) 3)
  have hmul2 : (κ_G + κ_H / 2 : ℝ) * ‖x - x_hat‖ ^ 3 ≤ (σ / (12 * ρ)) * ‖x - x_hat‖ ^ 3 :=
    mul_le_mul_of_nonneg_right hcoef2 (pow_nonneg (norm_nonneg _) 3)
  linarith

/-- Equivalent lower-bound form of `apply_sub_le_of_sigma_ge_threshold` matching the line-search
direction `F x j - F x_plus j ≥ (σ / 12) * ‖x_plus - x‖ ^ 3 - (σ / (12 * ρ)) * ‖x - x_hat‖ ^ 3`. -/
theorem sub_apply_le_of_sigma_ge_threshold {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H ρ σ : ℝ}
    (hκG : 0 ≤ κ_G) (hκH : 0 ≤ κ_H) (hρ : 1 ≤ ρ)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖)
    (hM : cubicModel g H x σ x_plus ≤ 0)
    (hσ : 2 * (maxLipschitzConst L_vec + 3 * ρ * (2 * κ_G + κ_H)) ≤ σ) (j : Fin m) :
    (σ / 12 : ℝ) * ‖x_plus - x‖ ^ 3 - (σ / (12 * ρ)) * ‖x - x_hat‖ ^ 3 ≤
      F x j - F x_plus j := by
  have h := apply_sub_le_of_sigma_ge_threshold hF hκG hκH hρ hG hH hM hσ j
  linarith

/-- Componentwise norm bound on `∇ F_j(x_plus) - ∇ M^j_{x,σ}(x_plus)` in terms of
`gradResidual F g x j` and `hessResidual F H x j`, without assuming symmetry of `H j`. -/
private theorem norm_grad_sub_grad_cubicModelComp_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x x_plus : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin m) :
    ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖ ≤
      (L_vec j / 2 + σ / 2 : ℝ) * ‖x_plus - x‖ ^ 2 +
        ‖gradResidual F g x j‖ + ‖hessResidual F H x j‖ * ‖x_plus - x‖ := by
  let d : EuclideanSpace ℝ (Fin n) := x_plus - x
  have hgradM : gradient (cubicModelComp g H x σ j) x_plus =
      g j + (1 / 2 : ℝ) • (H j d + (H j).adjoint d) + ((σ / 2 : ℝ) * ‖d‖) • d :=
    (hasGradientAt_cubicModelComp g H x σ j x_plus).gradient
  have hsym_res :
      ‖hessianOp (fun y ↦ F y j) x d - (1 / 2 : ℝ) • (H j d + (H j).adjoint d)‖ ≤
        ‖hessResidual F H x j‖ * ‖d‖ := by
    have hself : (hessianOp (fun y ↦ F y j) x).adjoint = hessianOp (fun y ↦ F y j) x :=
      isSelfAdjoint_hessianOp ((hF.contDiff j).contDiffAt)
    have hsplit_op :
        hessianOp (fun y ↦ F y j) x d - (1 / 2 : ℝ) • (H j d + (H j).adjoint d) =
          (1 / 2 : ℝ) • (hessResidual F H x j d + (hessResidual F H x j).adjoint d) := by
      have heq : (hessResidual F H x j).adjoint =
          (hessianOp (fun y ↦ F y j) x).adjoint - (H j).adjoint := by
        rw [hessResidual_def, map_sub]
      rw [heq, hself]
      simp only [hessResidual_apply, sub_apply, smul_add, smul_sub]
      module
    rw [hsplit_op, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : ‖hessResidual F H x j d‖ ≤ ‖hessResidual F H x j‖ * ‖d‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖(hessResidual F H x j).adjoint d‖ ≤ ‖hessResidual F H x j‖ * ‖d‖ := by
      have hnorm_adj : ‖(hessResidual F H x j).adjoint‖ = ‖hessResidual F H x j‖ :=
        LinearIsometryEquiv.norm_map _ _
      simpa only [hnorm_adj] using ContinuousLinearMap.le_opNorm (hessResidual F H x j).adjoint d
    have h3 : ‖hessResidual F H x j d + (hessResidual F H x j).adjoint d‖ ≤
        2 * (‖hessResidual F H x j‖ * ‖d‖) :=
      (norm_add_le _ _).trans (by linarith)
    linarith
  have hsplit :
      gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus =
        (gradient (fun y ↦ F y j) x_plus - gradient (fun y ↦ F y j) x -
            hessianOp (fun y ↦ F y j) x d) +
          gradResidual F g x j +
          (hessianOp (fun y ↦ F y j) x d - (1 / 2 : ℝ) • (H j d + (H j).adjoint d)) -
          ((σ / 2 : ℝ) * ‖d‖) • d := by
    rw [hgradM, gradResidual_def]
    abel
  have htay := norm_grad_sub_hessianOp_le (hF.contDiff j) (hF.lipschitz j) x x_plus
  have hcub : ‖((σ / 2 : ℝ) * ‖d‖) • d‖ = (σ / 2 : ℝ) * ‖d‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (norm_nonneg d)), mul_assoc, sq]
  have htri1 := norm_sub_le
    ((gradient (fun y ↦ F y j) x_plus - gradient (fun y ↦ F y j) x -
        hessianOp (fun y ↦ F y j) x d) +
      gradResidual F g x j +
      (hessianOp (fun y ↦ F y j) x d - (1 / 2 : ℝ) • (H j d + (H j).adjoint d)))
    (((σ / 2 : ℝ) * ‖d‖) • d)
  have htri2 := norm_add_le
    ((gradient (fun y ↦ F y j) x_plus - gradient (fun y ↦ F y j) x -
        hessianOp (fun y ↦ F y j) x d) +
      gradResidual F g x j)
    (hessianOp (fun y ↦ F y j) x d - (1 / 2 : ℝ) • (H j d + (H j).adjoint d))
  have htri3 := norm_add_le
    (gradient (fun y ↦ F y j) x_plus - gradient (fun y ↦ F y j) x -
      hessianOp (fun y ↦ F y j) x d)
    (gradResidual F g x j)
  rw [hsplit]
  linarith [htri1, htri2, htri3, htay, hsym_res, hcub]

/-- Convex-combination gradient norm bound in terms of the maximum derivative residual across
objectives: if `HasLipschitzHessian F L_vec`, `0 ≤ σ`, `lam` lies in the probability simplex, and
`‖∑ j, lam j • gradient (cubicModelComp g H x σ j) x_plus‖ ≤ θ * ‖x_plus - x‖ ^ 2`, then
`‖∑ j, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤ ((L + σ + 2 * θ) / 2) * ‖x_plus - x‖ ^ 2 +`
`max_j (‖gradResidual F g x j‖ + ‖hessResidual F H x j‖ * ‖x_plus - x‖)`, without assuming symmetry
of `H j`. -/
theorem norm_weightedGrad_le_max_residual {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_plus : EuclideanSpace ℝ (Fin n)} {σ θ : ℝ} (hσ : 0 ≤ σ)
    {lam : Fin m → ℝ} (hnn : ∀ j : Fin m, 0 ≤ lam j) (hsum : ∑ j : Fin m, lam j = 1)
    (hgrad : ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus‖ ≤
      θ * ‖x_plus - x‖ ^ 2) :
    ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
      ((maxLipschitzConst L_vec + σ + 2 * θ) / 2 : ℝ) * ‖x_plus - x‖ ^ 2 +
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (‖gradResidual F g x j‖ + ‖hessResidual F H x j‖ * ‖x_plus - x‖) := by
  let d : EuclideanSpace ℝ (Fin n) := x_plus - x
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    (‖gradResidual F g x j‖ + ‖hessResidual F H x j‖ * ‖d‖)
  have hcomp : ∀ j : Fin m,
      ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖ ≤
        ((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 + R := by
    intro j
    have hbase := norm_grad_sub_grad_cubicModelComp_le hF g H x x_plus hσ j
    have hL : L_vec j ≤ maxLipschitzConst L_vec := le_maxLipschitzConst L_vec j
    have hLmul :
        (L_vec j / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 ≤
          ((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hR : ‖gradResidual F g x j‖ + ‖hessResidual F H x j‖ * ‖d‖ ≤ R :=
      Finset.le_sup' (fun k ↦ ‖gradResidual F g x k‖ + ‖hessResidual F H x k‖ * ‖d‖)
        (Finset.mem_univ j)
    linarith
  have hsum_split :
      ∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus =
        (∑ j : Fin m,
            lam j •
              (gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus)) +
          ∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, sub_add_cancel]
  have hmain_tri :
      ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
        (∑ j : Fin m,
            lam j *
              ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖) +
          ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus‖ := by
    rw [hsum_split]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hnn j)]
  have hsum_le :
      (∑ j : Fin m,
          lam j *
            ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖) ≤
        ((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 + R := by
    calc
      ∑ j : Fin m,
          lam j *
            ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖
          ≤ ∑ j : Fin m, lam j * (((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 + R) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcomp j) (hnn j)
      _ = (∑ j : Fin m, lam j) * (((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 + R) :=
            (Finset.sum_mul _ _ _).symm
      _ = ((maxLipschitzConst L_vec + σ) / 2 : ℝ) * ‖d‖ ^ 2 + R := by rw [hsum, one_mul]
  linarith

/-- Weighted-Lipschitz two-point convex-combination gradient norm bound at `x_plus`, without
assuming symmetry of `H j`. -/
theorem norm_weightedGrad_le_of_sum_grad_cubicModelComp_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H σ θ : ℝ} (hσ : 0 ≤ σ)
    {lam : Fin m → ℝ} (hnn : ∀ j : Fin m, 0 ≤ lam j) (hsum : ∑ j : Fin m, lam j = 1)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖)
    (hgrad : ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus‖ ≤
      θ * ‖x_plus - x‖ ^ 2) :
    ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
      ((∑ j : Fin m, lam j * L_vec j) / 2 + σ / 2 + θ) * ‖x_plus - x‖ ^ 2 +
        κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖x_plus - x‖ := by
  let d : EuclideanSpace ℝ (Fin n) := x_plus - x
  have hcomp_bound : ∀ j : Fin m,
      ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖ ≤
        (L_vec j / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
          κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖ := by
    intro j
    have hbase := norm_grad_sub_grad_cubicModelComp_le hF g H x x_plus hσ j
    have hHm : ‖hessResidual F H x j‖ * ‖d‖ ≤ κ_H * ‖x - x_hat‖ * ‖d‖ :=
      mul_le_mul_of_nonneg_right (hH j) (norm_nonneg d)
    linarith [hG j]
  have hsum_split :
      ∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus =
        (∑ j : Fin m,
            lam j •
              (gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus)) +
          ∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, sub_add_cancel]
  have hmain_tri :
      ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
        (∑ j : Fin m,
            lam j *
              ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖) +
          ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) x_plus‖ := by
    rw [hsum_split]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hnn j)]
  have hsum_bound :
      (∑ j : Fin m,
          lam j *
            ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖) ≤
        ((∑ j : Fin m, lam j * L_vec j) / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
          κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖ := by
    have hle1 :
        ∑ j : Fin m,
            lam j *
              ‖gradient (fun y ↦ F y j) x_plus - gradient (cubicModelComp g H x σ j) x_plus‖ ≤
          ∑ j : Fin m,
            lam j * ((L_vec j / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
              κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcomp_bound j) (hnn j)
    have hsplit_sum :
        ∑ j : Fin m,
            lam j * ((L_vec j / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
              κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖) =
          ((∑ j : Fin m, lam j * L_vec j) / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
            κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖ := by
      have hexpand : ∀ j : Fin m,
          lam j * ((L_vec j / 2 + σ / 2 : ℝ) * ‖d‖ ^ 2 +
            κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖d‖) =
          ((lam j * L_vec j) * (‖d‖ ^ 2 / 2) + lam j * ((σ / 2 : ℝ) * ‖d‖ ^ 2)) +
            (lam j * (κ_G * ‖x - x_hat‖ ^ 2) + lam j * (κ_H * ‖x - x_hat‖ * ‖d‖)) := fun _ ↦ by
        ring
      simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      ring
    exact hle1.trans_eq hsplit_sum
  linarith

/-- Approximate-KKT specialization of `norm_weightedGrad_le_of_sum_grad_cubicModelComp_le` taking an
`IsApproxKKTPair` witness directly. -/
theorem norm_weightedGrad_le_of_isApproxKKTPair {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H σ θ : ℝ} (hσ : 0 ≤ σ)
    {lam : Fin m → ℝ} (hkkt : IsApproxKKTPair g H x σ θ x_plus lam)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖) :
    ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
      ((∑ j : Fin m, lam j * L_vec j) / 2 + σ / 2 + θ) * ‖x_plus - x‖ ^ 2 +
        κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖x_plus - x‖ := by
  rw [isApproxKKTPair_iff] at hkkt
  exact norm_weightedGrad_le_of_sum_grad_cubicModelComp_le hF hσ hkkt.2.1 hkkt.2.2.1 hG hH
    hkkt.2.2.2

/-- Uniform Lipschitz-constant corollary of `norm_weightedGrad_le_of_isApproxKKTPair` replacing
`∑ j, lam j * L_vec j` by `maxLipschitzConst L_vec`. -/
theorem norm_weightedGrad_le_of_isApproxKKTPair_max {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec)
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x x_hat x_plus : EuclideanSpace ℝ (Fin n)} {κ_G κ_H σ θ : ℝ} (hσ : 0 ≤ σ)
    {lam : Fin m → ℝ} (hkkt : IsApproxKKTPair g H x σ θ x_plus lam)
    (hG : ∀ j : Fin m, ‖gradResidual F g x j‖ ≤ κ_G * ‖x - x_hat‖ ^ 2)
    (hH : ∀ j : Fin m, ‖hessResidual F H x j‖ ≤ κ_H * ‖x - x_hat‖) :
    ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) x_plus‖ ≤
      (maxLipschitzConst L_vec / 2 + σ / 2 + θ) * ‖x_plus - x‖ ^ 2 +
        κ_G * ‖x - x_hat‖ ^ 2 + κ_H * ‖x - x_hat‖ * ‖x_plus - x‖ := by
  have hbase := norm_weightedGrad_le_of_isApproxKKTPair hF hσ hkkt hG hH
  rw [isApproxKKTPair_iff] at hkkt
  have hsum_le : ∑ j : Fin m, lam j * L_vec j ≤ maxLipschitzConst L_vec := by
    calc
      ∑ j : Fin m, lam j * L_vec j ≤ ∑ j : Fin m, lam j * maxLipschitzConst L_vec :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (le_maxLipschitzConst L_vec j) (hkkt.2.1 j)
      _ = (∑ j : Fin m, lam j) * maxLipschitzConst L_vec := (Finset.sum_mul _ _ _).symm
      _ = maxLipschitzConst L_vec := by rw [hkkt.2.2.1, one_mul]
  have hcoef :
      ((∑ j : Fin m, lam j * L_vec j) / 2 + σ / 2 + θ) * ‖x_plus - x‖ ^ 2 ≤
        (maxLipschitzConst L_vec / 2 + σ / 2 + θ) * ‖x_plus - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

end ResidualsAndTaylorBounds

end Papers.arxiv_2506_08181
