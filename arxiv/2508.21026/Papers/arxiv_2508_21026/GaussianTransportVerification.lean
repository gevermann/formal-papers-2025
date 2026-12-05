module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21026.GaussianTransport

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 2.4.1: Global Optimality, Pontryagin Verification, and Unbounded Derivatives

This module completes the formalization of Example 2.4.1 ("Transporting a Gaussian", Section 2.4.1)
from Corella and González-Sánchez (arXiv:2508.21026): global optimality of the limiting policy
`gaussianTransportOptPolicy`, verification of `pontryagin_unconstrained_corollary` and
`syntheticGradientStep_fixed_ae_of_optimal`, unboundedness of `partialX (gaussianTransportDyn 0)` in
the unconstrained control `u`, and instantiation at the paper parameters ($m = (4, 4)^\top$,
$\alpha = 3 / 20$, $\varphi^0(p, q) = p$).

## Main declarations

- `Papers.arxiv_2508_21026.isOptimalPolicy_gaussianTransportOptPolicy`: global optimality of
  `gaussianTransportOptPolicy` over all Borel policies.
- `Papers.arxiv_2508_21026.gaussianTransport_pontryagin_unconstrained`: verification of the
  unconstrained Pontryagin first-order condition for `gaussianTransportOptPolicy`.
- `Papers.arxiv_2508_21026.gaussianTransport_syntheticGradientStep_fixed_ae`: fixed-point
  stationarity under `syntheticGradientStep` for any `α > 0`.
- `Papers.arxiv_2508_21026.gaussianTransport_not_partialX_bdd`: proof that `partialX` is
  unbounded in `(x, u)` for `gaussianTransportDyn`.
- `Papers.arxiv_2508_21026.gaussianTransport_paperParams`: instantiation at $m = (4, 4)^\top$,
  $\alpha = 3 / 20$, and $\varphi^0(p, q) = p$.

## Source correspondence

- Section 2.4.1 ("Transporting a Gaussian"): `isOptimalPolicy_gaussianTransportOptPolicy`,
  `gaussianTransport_pontryagin_unconstrained`, `gaussianTransport_syntheticGradientStep_fixed_ae`,
  `gaussianTransport_paperParams`.
- Section 2.4.1 vs Theorem `\label{Pontryagin}`: `gaussianTransport_not_partialX_bdd`.

## Formalization Notes

- For `gaussianTransportDyn`, `partialX` depends linearly on the unconstrained control `u` via
  `-(u 0) * Real.sin (x 0)`, so `‖partialX (gaussianTransportDyn 0) x u‖` is unbounded over
  `(x, u)` (`gaussianTransport_not_partialX_bdd`). Fixed-point stationarity of
  `gaussianTransportOptPolicy` therefore follows via `syntheticGradientStep_fixed_ae_of_optimal`
  (with direct residual integrability at `T = 1`) rather than the uniform-partial-bound wrapper
  `syntheticGradientStep_fixed_ae_of_optimal_of_bdd`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2508_21026

/-! ### Auxiliary Euclidean Coordinate Helpers -/

section Helpers

private noncomputable def basisTwoV (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

private noncomputable def coordTwoV (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ (basisTwoV i)

private noncomputable def basisOneZeroV : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.basisFun (Fin 1) ℝ 0

private noncomputable def coordOneZeroV : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  innerSL ℝ basisOneZeroV

private lemma coordTwoV_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordTwoV i x = x i :=
  EuclideanSpace.basisFun_inner (Fin 2) ℝ x i

private lemma coordOneZeroV_apply (u : EuclideanSpace ℝ (Fin 1)) : coordOneZeroV u = u 0 :=
  EuclideanSpace.basisFun_inner (Fin 1) ℝ u 0

private lemma basisTwoV_norm (i : Fin 2) : ‖basisTwoV i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

end Helpers

/-! ### Example 2.4.1: Global Optimality and Variational Verification -/

section GaussianTransportVerification

private lemma gaussianTransportOptPolicy_residual_sq_eq (m : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    let v := gaussianTransportDrift x + m
    let u₀ := gaussianTransportOptPolicy m x 0
    ‖v + u • gaussianTransportCtrlVec x‖ ^ 2 =
      ‖v + u₀ • gaussianTransportCtrlVec x‖ ^ 2 +
        (u - u₀) ^ 2 * ‖gaussianTransportCtrlVec x‖ ^ 2 := by
  intro v u₀
  have hG_ne : ‖gaussianTransportCtrlVec x‖ ^ 2 ≠ 0 := by
    linarith [(gaussianTransportCtrlVec_norm_sq_bounds x).1]
  have horth : ⟪v + u₀ • gaussianTransportCtrlVec x, gaussianTransportCtrlVec x⟫ = 0 := by
    dsimp only [u₀, v]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      gaussianTransportOptPolicy_apply_zero, real_inner_comm (gaussianTransportCtrlVec x),
      neg_mul, div_mul_cancel₀ _ hG_ne, add_neg_cancel]
  have hdecomp : v + u • gaussianTransportCtrlVec x =
      (v + u₀ • gaussianTransportCtrlVec x) + (u - u₀) • gaussianTransportCtrlVec x := by
    rw [sub_smul]; abel
  rw [hdecomp, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma continuous_gaussianTransportOptPolicy (m : EuclideanSpace ℝ (Fin 2)) :
    Continuous (gaussianTransportOptPolicy m) := by
  have hG_ne : ∀ x, ‖gaussianTransportCtrlVec x‖ ^ 2 ≠ 0 := fun x ↦ by
    linarith [(gaussianTransportCtrlVec_norm_sq_bounds x).1]
  have hnum : Continuous (fun x ↦
      ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫) :=
    continuous_gaussianTransportCtrlVec.inner
      (continuous_gaussianTransportDrift.add continuous_const)
  have hden : Continuous (fun x ↦ ‖gaussianTransportCtrlVec x‖ ^ 2) :=
    continuous_gaussianTransportCtrlVec.norm.pow 2
  have hcoeff : Continuous (fun x ↦
      -(⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
        ‖gaussianTransportCtrlVec x‖ ^ 2)) :=
    (hnum.div hden hG_ne).neg
  have heq : gaussianTransportOptPolicy m = fun x ↦
      (-(⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
        ‖gaussianTransportCtrlVec x‖ ^ 2)) • EuclideanSpace.basisFun (Fin 1) ℝ 0 :=
    funext (gaussianTransportOptPolicy_def m)
  rw [heq]
  exact hcoeff.smul continuous_const

/-- Global optimality of `gaussianTransportOptPolicy` in Example 2.4.1, proved by pointwise
orthogonality of the residual $f(x) + m + \hat{\varphi}(x) G(x)$ to $G(x)$. -/
theorem isOptimalPolicy_gaussianTransportOptPolicy (m : EuclideanSpace ℝ (Fin 2)) :
    IsOptimalPolicy
      (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 Set.univ gaussianTransportDyn id (gaussianTransportTarget m)
      (fun _ ↦ gaussianTransportOptPolicy m) := by
  let P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let φ_opt : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ gaussianTransportOptPolicy m
  have hpol : IsMarkovPolicy 1 Set.univ φ_opt :=
    fun _ _ ↦ ⟨(continuous_gaussianTransportOptPolicy m).measurable, fun _ ↦ Set.mem_univ _⟩
  have hres_eq : ∀ x (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)),
      closedLoopState gaussianTransportDyn ψ (id x) 1 - gaussianTransportTarget m (id x) =
        (gaussianTransportDrift x + m) + (ψ 0 x 0) • gaussianTransportCtrlVec x := by
    intro x ψ
    rw [closedLoopState_succ, closedLoopState_zero, id_eq, gaussianTransportDyn_def,
      gaussianTransportTarget_def]
    abel
  have hres_bd : ∀ x,
      ‖closedLoopState gaussianTransportDyn φ_opt (id x) 1 -
          gaussianTransportTarget m (id x)‖ ≤ 2 + ‖m‖ := by
    intro x
    have h0 := gaussianTransportOptPolicy_residual_sq_eq m x 0
    simp only [zero_smul, add_zero, zero_sub, neg_sq] at h0
    have hsq : ‖(gaussianTransportDrift x + m) +
        (gaussianTransportOptPolicy m x 0) • gaussianTransportCtrlVec x‖ ^ 2 ≤
        ‖gaussianTransportDrift x + m‖ ^ 2 := by
      linarith [mul_nonneg (sq_nonneg (gaussianTransportOptPolicy m x 0))
        (sq_nonneg ‖gaussianTransportCtrlVec x‖)]
    rw [hres_eq x φ_opt]
    calc ‖(gaussianTransportDrift x + m) +
            (gaussianTransportOptPolicy m x 0) • gaussianTransportCtrlVec x‖
        ≤ ‖gaussianTransportDrift x + m‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      _ ≤ ‖gaussianTransportDrift x‖ + ‖m‖ := norm_add_le _ _
      _ ≤ 2 + ‖m‖ := add_le_add (gaussianTransportDrift_norm_le x) le_rfl
  have hres_meas : Measurable (fun x ↦
      closedLoopState gaussianTransportDyn φ_opt (id x) 1 - gaussianTransportTarget m (id x)) :=
    ((measurable_closedLoopState (t := 1)
      (fun t _ ↦ (gaussianTransportDyn_differentiable t).continuous.measurable)
      (fun t ht ↦ hpol.measurable ht)).comp measurable_id).sub
      (continuous_id.sub continuous_const).measurable
  have hcost_fin :
      steeringCost P 1 gaussianTransportDyn id (gaussianTransportTarget m) φ_opt < ⊤ := by
    rw [steeringCost_lt_top_iff_memLp hres_meas.aestronglyMeasurable]
    exact (memLp_const (2 + ‖m‖)).mono' hres_meas.aestronglyMeasurable (ae_of_all P hres_bd)
  refine ⟨hpol, hcost_fin, fun ψ _ ↦ ?_⟩
  rw [steeringCost_def, steeringCost_def]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ ?_) (by positivity)
  have hpt : ‖closedLoopState gaussianTransportDyn φ_opt (id x) 1 -
        gaussianTransportTarget m (id x)‖ ≤
      ‖closedLoopState gaussianTransportDyn ψ (id x) 1 -
        gaussianTransportTarget m (id x)‖ := by
    rw [hres_eq x φ_opt, hres_eq x ψ]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [gaussianTransportOptPolicy_residual_sq_eq m x (ψ 0 x 0)]
    linarith [mul_nonneg (sq_nonneg (ψ 0 x 0 - gaussianTransportOptPolicy m x 0))
      (sq_nonneg ‖gaussianTransportCtrlVec x‖)]
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hpt

private lemma gaussianTransport_partialX_formula (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let c0 := innerSL ℝ e0
    let c1 := innerSL ℝ e1
    partialX (gaussianTransportDyn t) x u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (Real.cos (x 0) • c0).smulRight e0 + (-Real.cos (x 1) • c1).smulRight e1 +
        ((-(u 0) * Real.sin (x 0)) • c0).smulRight e1 := by
  have hfun : (fun y ↦ gaussianTransportDyn t y u) = fun y ↦
      y + (Real.sin (coordTwoV 0 y) • basisTwoV 0 +
          (-Real.sin (coordTwoV 1 y)) • basisTwoV 1) +
        ((u 0) • basisTwoV 0 + ((u 0) * (1 + Real.cos (coordTwoV 0 y))) • basisTwoV 1) := by
    funext y
    rw [gaussianTransportDyn_def, gaussianTransportDrift_def, gaussianTransportCtrlVec_def,
      coordTwoV_apply, coordTwoV_apply, smul_add, smul_smul, smul_smul, mul_one]
    rfl
  have hd_sin0 : HasFDerivAt (fun y ↦ Real.sin (coordTwoV 0 y) • basisTwoV 0)
      ((Real.cos (x 0) • coordTwoV 0).smulRight (basisTwoV 0)) x := by
    have h0 := ((Real.hasDerivAt_sin (coordTwoV 0 x)).comp_hasFDerivAt x
      (coordTwoV 0).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [coordTwoV_apply] at h0
    exact h0.smul_const (basisTwoV 0)
  have hd_sin1 : HasFDerivAt (fun y ↦ (-Real.sin (coordTwoV 1 y)) • basisTwoV 1)
      ((-Real.cos (x 1) • coordTwoV 1).smulRight (basisTwoV 1)) x := by
    have h1 : HasFDerivAt (fun y ↦ -Real.sin (coordTwoV 1 y))
        ((-Real.cos (x 1)) • coordTwoV 1) x := by
      have h := ((Real.hasDerivAt_sin (coordTwoV 1 x)).comp_hasFDerivAt x
        (coordTwoV 1).hasFDerivAt).neg
      rw [coordTwoV_apply, ← neg_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact h1.smul_const (basisTwoV 1)
  have hd_cos0 : HasFDerivAt
      (fun y ↦ ((u 0) * (1 + Real.cos (coordTwoV 0 y))) • basisTwoV 1)
      (((-(u 0) * Real.sin (x 0)) • coordTwoV 0).smulRight (basisTwoV 1)) x := by
    have hc : HasFDerivAt (fun y ↦ Real.cos (coordTwoV 0 y))
        ((-Real.sin (x 0)) • coordTwoV 0) x := by
      have h := (Real.hasDerivAt_cos (coordTwoV 0 x)).comp_hasFDerivAt x
        (coordTwoV 0).hasFDerivAt
      rw [coordTwoV_apply] at h
      exact h
    have hmul := (hc.const_add (1 : ℝ)).const_mul (u 0)
    have hsmul := hmul.smul_const (basisTwoV 1)
    rw [show (u 0 • ((-Real.sin (x 0)) • coordTwoV 0)).smulRight (basisTwoV 1) =
        ((-(u 0) * Real.sin (x 0)) • coordTwoV 0).smulRight (basisTwoV 1) by
      congr 1
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring] at hsmul
    exact hsmul
  have hd_all : HasFDerivAt (fun y ↦ gaussianTransportDyn t y u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (Real.cos (x 0) • coordTwoV 0).smulRight (basisTwoV 0) +
        (-Real.cos (x 1) • coordTwoV 1).smulRight (basisTwoV 1) +
        ((-(u 0) * Real.sin (x 0)) • coordTwoV 0).smulRight (basisTwoV 1)) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).add (hd_sin0.add hd_sin1)).add
      (hd_cos0.const_add ((u 0) • basisTwoV 0))
    have h1' : HasFDerivAt (fun y ↦ gaussianTransportDyn t y u)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          ((Real.cos (x 0) • coordTwoV 0).smulRight (basisTwoV 0) +
            (-Real.cos (x 1) • coordTwoV 1).smulRight (basisTwoV 1)) +
          ((-(u 0) * Real.sin (x 0)) • coordTwoV 0).smulRight (basisTwoV 1)) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        rw [hfun]
        simp only [Pi.add_apply, id_eq])
    rwa [← add_assoc (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))] at h1'
  rw [partialX_def]
  exact hd_all.fderiv

private lemma continuous_gaussianTransport_partialX (t : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialX (gaussianTransportDyn t) p.1 p.2) := by
  have hsm : ∀ (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)),
      Continuous g → Continuous (fun p ↦ (g p).smulRight v) :=
    fun g v hg ↦ ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).continuous.comp hg).clm_apply continuous_const
  simp_rw [gaussianTransport_partialX_formula t]
  have hc0_p : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordTwoV 0 p.1) := (coordTwoV 0).continuous.comp continuous_fst
  have hc1_p : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordTwoV 1 p.1) := (coordTwoV 1).continuous.comp continuous_fst
  have hcu_p : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordOneZeroV p.2) := coordOneZeroV.continuous.comp continuous_snd
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (Real.cos (coordTwoV 0 p.1) • coordTwoV 0).smulRight (basisTwoV 0)) :=
    continuous_const.add (hsm _ (basisTwoV 0) ((Real.continuous_cos.comp hc0_p).smul
      continuous_const))
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      (-Real.cos (coordTwoV 1 p.1) • coordTwoV 1).smulRight (basisTwoV 1)) :=
    hsm _ (basisTwoV 1) ((Real.continuous_cos.comp hc1_p).neg.smul continuous_const)
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      ((-(coordOneZeroV p.2) * Real.sin (coordTwoV 0 p.1)) • coordTwoV 0).smulRight
        (basisTwoV 1)) :=
    hsm _ (basisTwoV 1) (((hcu_p.neg).mul (Real.continuous_sin.comp hc0_p)).smul
      continuous_const)
  exact ((h1.add h2).add h3).congr fun p ↦ by
    simp only [Pi.add_apply, coordTwoV_apply, coordOneZeroV_apply]
    rfl

private lemma continuous_gaussianTransport_partialU (t : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialU (gaussianTransportDyn t) p.1 p.2) := by
  have hsmul : ∀ (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      partialU (gaussianTransportDyn t) p.1 p.2 =
        coordOneZeroV.smulRight (gaussianTransportCtrlVec p.1) := fun p ↦ by
    have hderiv : HasFDerivAt (fun w ↦ gaussianTransportDyn t p.1 w)
        (coordOneZeroV.smulRight (gaussianTransportCtrlVec p.1)) p.2 := by
      have heq : (fun w ↦ gaussianTransportDyn t p.1 w) =
          fun w ↦ (p.1 + gaussianTransportDrift p.1) +
            (coordOneZeroV.smulRight (gaussianTransportCtrlVec p.1)) w := by
        funext w
        simp [gaussianTransportDyn_def, coordOneZeroV_apply]
      rw [heq]
      exact (coordOneZeroV.smulRight (gaussianTransportCtrlVec p.1)).hasFDerivAt.const_add _
    rw [partialU_def]
    exact hderiv.fderiv
  simp_rw [hsmul]
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2))).continuous.comp continuous_const).clm_apply
    (continuous_gaussianTransportCtrlVec.comp continuous_fst)

private lemma gaussianTransportOptPolicy_differentiable_and_continuous_fderiv
    (m : EuclideanSpace ℝ (Fin 2)) :
    Differentiable ℝ (gaussianTransportOptPolicy m) ∧
      Continuous (fderiv ℝ (gaussianTransportOptPolicy m)) := by
  let num : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -((Real.sin (coordTwoV 0 x) + m 0) +
      (1 + Real.cos (coordTwoV 0 x)) * (-Real.sin (coordTwoV 1 x) + m 1))
  let den : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    1 + (1 + Real.cos (coordTwoV 0 x)) * (1 + Real.cos (coordTwoV 0 x))
  have hden_pos : ∀ x, 1 ≤ den x := fun x ↦ by
    dsimp only [den]
    linarith [mul_self_nonneg (1 + Real.cos (coordTwoV 0 x))]
  have hopt_eq : gaussianTransportOptPolicy m = fun x ↦ (num x * (den x)⁻¹) • basisOneZeroV := by
    funext x
    rw [gaussianTransportOptPolicy_def]
    have hinner : ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ = -num x := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply,
        gaussianTransportCtrlVec_apply_zero, gaussianTransportCtrlVec_apply_one,
        gaussianTransportDrift_apply_zero, gaussianTransportDrift_apply_one,
        coordTwoV_apply, num]
      ring
    have hnorm : ‖gaussianTransportCtrlVec x‖ ^ 2 = den x := by
      rw [gaussianTransportCtrlVec_norm_sq_eq, sq]
      simp only [den, coordTwoV_apply]
    rw [hinner, hnorm, div_eq_mul_inv, ← neg_mul, neg_neg]
    rfl
  let num' : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦
    -(Real.cos (coordTwoV 0 x) • coordTwoV 0 +
      ((-Real.sin (coordTwoV 0 x) * (-Real.sin (coordTwoV 1 x) + m 1)) • coordTwoV 0 +
        ((1 + Real.cos (coordTwoV 0 x)) * (-Real.cos (coordTwoV 1 x))) • coordTwoV 1))
  let den' : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦
    (2 * (1 + Real.cos (coordTwoV 0 x)) * (-Real.sin (coordTwoV 0 x))) • coordTwoV 0
  have hnum_deriv : ∀ x, HasFDerivAt num (num' x) x := fun x ↦ by
    have hsin0 : HasFDerivAt (fun y ↦ Real.sin (coordTwoV 0 y) + m 0)
        (Real.cos (coordTwoV 0 x) • coordTwoV 0) x :=
      (((Real.hasDerivAt_sin (coordTwoV 0 x)).comp_hasFDerivAt x
        (coordTwoV 0).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).add_const (m 0)
    have hcos0 : HasFDerivAt (fun y ↦ 1 + Real.cos (coordTwoV 0 y))
        ((-Real.sin (coordTwoV 0 x)) • coordTwoV 0) x :=
      (((Real.hasDerivAt_cos (coordTwoV 0 x)).comp_hasFDerivAt x
        (coordTwoV 0).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).const_add 1
    have hsin1 : HasFDerivAt (fun y ↦ -Real.sin (coordTwoV 1 y) + m 1)
        ((-Real.cos (coordTwoV 1 x)) • coordTwoV 1) x := by
      have h := (((Real.hasDerivAt_sin (coordTwoV 1 x)).comp_hasFDerivAt x
        (coordTwoV 1).hasFDerivAt).neg).add_const (m 1)
      rw [← neg_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hneg := (hsin0.add (hcos0.mul hsin1)).neg
    rw [show num' x =
        -(Real.cos (coordTwoV 0 x) • coordTwoV 0 +
          ((1 + Real.cos (coordTwoV 0 x)) • ((-Real.cos (coordTwoV 1 x)) • coordTwoV 1) +
            (-Real.sin (coordTwoV 1 x) + m 1) • ((-Real.sin (coordTwoV 0 x)) • coordTwoV 0))) by
      dsimp only [num']
      ext v
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
      ring]
    exact hneg
  have hden_deriv : ∀ x, HasFDerivAt den (den' x) x := fun x ↦ by
    have hcos0 : HasFDerivAt (fun y ↦ 1 + Real.cos (coordTwoV 0 y))
        ((-Real.sin (coordTwoV 0 x)) • coordTwoV 0) x :=
      (((Real.hasDerivAt_cos (coordTwoV 0 x)).comp_hasFDerivAt x
        (coordTwoV 0).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).const_add 1
    have hsq := (hcos0.mul hcos0).const_add 1
    rw [show den' x =
        (1 + Real.cos (coordTwoV 0 x)) • ((-Real.sin (coordTwoV 0 x)) • coordTwoV 0) +
          (1 + Real.cos (coordTwoV 0 x)) • ((-Real.sin (coordTwoV 0 x)) • coordTwoV 0) by
      dsimp only [den']
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring]
    exact hsq
  let q' : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦
    num x • ((-(den x ^ 2)⁻¹) • den' x) + (den x)⁻¹ • num' x
  have hq_deriv : ∀ x, HasFDerivAt (fun y ↦ num y * (den y)⁻¹) (q' x) x := fun x ↦ by
    have hinv : HasFDerivAt (fun y ↦ (den y)⁻¹) ((-(den x ^ 2)⁻¹) • den' x) x :=
      (hasDerivAt_inv (by linarith [hden_pos x] : den x ≠ 0)).comp_hasFDerivAt x (hden_deriv x)
    exact (hnum_deriv x).mul hinv
  have hopt_deriv : ∀ x,
      HasFDerivAt (gaussianTransportOptPolicy m) ((q' x).smulRight basisOneZeroV) x := by
    intro x
    rw [hopt_eq]
    exact (hq_deriv x).smul_const basisOneZeroV
  have hc0_cont : Continuous (fun x ↦ coordTwoV 0 x) := (coordTwoV 0).continuous
  have hc1_cont : Continuous (fun x ↦ coordTwoV 1 x) := (coordTwoV 1).continuous
  have hnum_cont : Continuous num :=
    (((Real.continuous_sin.comp hc0_cont).add continuous_const).add
      ((continuous_const.add (Real.continuous_cos.comp hc0_cont)).mul
        ((Real.continuous_sin.comp hc1_cont).neg.add continuous_const))).neg
  have hden_cont : Continuous den :=
    continuous_const.add ((continuous_const.add (Real.continuous_cos.comp hc0_cont)).mul
      (continuous_const.add (Real.continuous_cos.comp hc0_cont)))
  have hnum'_cont : Continuous num' := by
    refine ((Real.continuous_cos.comp hc0_cont).smul continuous_const |>.add ?_).neg
    refine (((Real.continuous_sin.comp hc0_cont).neg.mul
      ((Real.continuous_sin.comp hc1_cont).neg.add continuous_const)).smul continuous_const).add ?_
    exact (((continuous_const.add (Real.continuous_cos.comp hc0_cont)).mul
      (Real.continuous_cos.comp hc1_cont).neg).smul continuous_const)
  have hden'_cont : Continuous den' :=
    (((continuous_const.mul (continuous_const.add (Real.continuous_cos.comp hc0_cont))).mul
      (Real.continuous_sin.comp hc0_cont).neg).smul continuous_const)
  have hinv_cont : Continuous (fun x ↦ (den x)⁻¹) :=
    hden_cont.inv₀ fun x ↦ by linarith [hden_pos x]
  have hinv_sq_cont : Continuous (fun x ↦ -(den x ^ 2)⁻¹) :=
    (((continuous_pow 2).comp hden_cont).inv₀ fun x ↦
      pow_ne_zero 2 (by linarith [hden_pos x])).neg
  have hq'_cont : Continuous q' :=
    (hnum_cont.smul (hinv_sq_cont.smul hden'_cont)).add (hinv_cont.smul hnum'_cont)
  refine ⟨fun x ↦ (hopt_deriv x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (gaussianTransportOptPolicy m) = fun x ↦ (q' x).smulRight basisOneZeroV from
    funext fun x ↦ (hopt_deriv x).fderiv]
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 1))).continuous.comp hq'_cont).clm_apply continuous_const

/-- Verification of `pontryagin_unconstrained_corollary` for `gaussianTransportOptPolicy`. -/
theorem gaussianTransport_pontryagin_unconstrained (m : EuclideanSpace ℝ (Fin 2)) :
    ∀ t < 1, ∀ᵐ ω ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      (partialU (gaussianTransportDyn t)
        (closedLoopState gaussianTransportDyn (fun _ ↦ gaussianTransportOptPolicy m) (id ω) t)
        (gaussianTransportOptPolicy m
          (closedLoopState gaussianTransportDyn (fun _ ↦ gaussianTransportOptPolicy m)
            (id ω) t))).adjoint
        (adjointVar (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
          1 gaussianTransportDyn id (gaussianTransportTarget m)
          (fun _ ↦ gaussianTransportOptPolicy m) (t + 1) ω) = 0 := by
  obtain ⟨hφ_diff, hφ_cont⟩ := gaussianTransportOptPolicy_differentiable_and_continuous_fderiv m
  exact pontryagin_unconstrained_corollary measurable_id
    (continuous_id.sub continuous_const).measurable
    (fun t _ ↦ gaussianTransportDyn_differentiable t)
    (fun t _ ↦ continuous_gaussianTransport_partialX t)
    (fun t _ ↦ continuous_gaussianTransport_partialU t)
    (fun _ _ ↦ hφ_diff) (fun _ _ ↦ hφ_cont) (isOptimalPolicy_gaussianTransportOptPolicy m)

/-- Verification of `syntheticGradientStep_fixed_ae_of_optimal` for `gaussianTransportOptPolicy`
and any positive step size `α > 0`. -/
theorem gaussianTransport_syntheticGradientStep_fixed_ae (m : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : 0 < α) :
    ∀ t < 1, ∀ᵐ ω ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      syntheticGradientStep
        (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
        1 Set.univ gaussianTransportDyn id (gaussianTransportTarget m) α
        (fun _ ↦ gaussianTransportOptPolicy m) t
        (closedLoopState gaussianTransportDyn (fun _ ↦ gaussianTransportOptPolicy m) (id ω) t) =
        gaussianTransportOptPolicy m
          (closedLoopState gaussianTransportDyn (fun _ ↦ gaussianTransportOptPolicy m)
            (id ω) t) := by
  let P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let φ_opt : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ gaussianTransportOptPolicy m
  obtain ⟨hφ_diff, hφ_cont⟩ := gaussianTransportOptPolicy_differentiable_and_continuous_fderiv m
  have hopt := isOptimalPolicy_gaussianTransportOptPolicy m
  have hint : ∀ t < 1, Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (gaussianTransportDyn s) (φ_opt s)
        (closedLoopState gaussianTransportDyn φ_opt (id ω) s)) (t + 1) 1
      (closedLoopState gaussianTransportDyn φ_opt (id ω) 1 -
        gaussianTransportTarget m (id ω))) P := by
    intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    simp_rw [zero_add, adjointTransition_self, ContinuousLinearMap.id_apply]
    have hmeas : Measurable (fun ω ↦
        closedLoopState gaussianTransportDyn φ_opt (id ω) 1 -
          gaussianTransportTarget m (id ω)) :=
      ((measurable_closedLoopState (t := 1)
        (fun s _ ↦ (gaussianTransportDyn_differentiable s).continuous.measurable)
        (fun s hs ↦ hopt.1.measurable ht)).comp measurable_id).sub
        (continuous_id.sub continuous_const).measurable
    exact ((steeringCost_lt_top_iff_memLp hmeas.aestronglyMeasurable).mp hopt.2.1).integrable
      one_le_two
  exact syntheticGradientStep_fixed_ae_of_optimal isClosed_univ convex_univ measurable_id
    (continuous_id.sub continuous_const).measurable
    (fun t _ ↦ gaussianTransportDyn_differentiable t)
    (fun t _ ↦ continuous_gaussianTransport_partialX t)
    (fun t _ ↦ continuous_gaussianTransport_partialU t)
    (fun _ _ ↦ hφ_diff) (fun _ _ ↦ hφ_cont) hopt hint hα

/-- Unboundedness of `partialX (gaussianTransportDyn t)` in the unconstrained control `u`:
at $x = (\pi/2, 0)$ and $u = R \cdot b_0$, $\|\partial_x f_0(x, u)\| \ge |R|$. -/
theorem gaussianTransport_not_partialX_bdd :
    ¬ (∀ t < 1, ∃ C : ℝ, ∀ x u, ‖partialX (gaussianTransportDyn t) x u‖ ≤ C) := by
  intro h
  obtain ⟨C, hC⟩ := h 0 Nat.zero_lt_one
  let x₀ : EuclideanSpace ℝ (Fin 2) := (Real.pi / 2) • basisTwoV 0
  let R : ℝ := |C| + 1
  let u₀ : EuclideanSpace ℝ (Fin 1) := R • basisOneZeroV
  have hx0 : x₀ 0 = Real.pi / 2 := by simp [x₀, basisTwoV, EuclideanSpace.basisFun_apply]
  have hx1 : x₀ 1 = 0 := by simp [x₀, basisTwoV, EuclideanSpace.basisFun_apply]
  have hu0 : u₀ 0 = R := by simp [u₀, basisOneZeroV, EuclideanSpace.basisFun_apply]
  have he0_norm : ‖basisTwoV 0‖ = 1 := basisTwoV_norm 0
  have heval : partialX (gaussianTransportDyn 0) x₀ u₀ (basisTwoV 0) =
      basisTwoV 0 - R • basisTwoV 1 := by
    rw [gaussianTransport_partialX_formula 0 x₀ u₀]
    ext i
    have hc0 : innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) (basisTwoV 0) = 1 := by
      rw [show innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) = coordTwoV 0 from rfl,
        coordTwoV_apply]
      simp [basisTwoV, EuclideanSpace.basisFun_apply]
    have hc1 : innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) (basisTwoV 0) = 0 := by
      rw [show innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) = coordTwoV 1 from rfl,
        coordTwoV_apply]
      simp [basisTwoV, EuclideanSpace.basisFun_apply]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, hc0, hc1, PiLp.sub_apply, PiLp.smul_apply]
    fin_cases i <;>
      simp [basisTwoV, hx0, hx1, hu0, Real.cos_pi_div_two, Real.sin_pi_div_two,
        EuclideanSpace.basisFun_apply]
  have hnorm : R ≤ ‖partialX (gaussianTransportDyn 0) x₀ u₀ (basisTwoV 0)‖ := by
    rw [heval]
    have hsq : R ^ 2 ≤ ‖basisTwoV 0 - R • basisTwoV 1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [basisTwoV, EuclideanSpace.basisFun_apply]
    exact (sq_le_sq₀ (by dsimp [R]; positivity) (norm_nonneg _)).mp hsq
  have hle : ‖partialX (gaussianTransportDyn 0) x₀ u₀ (basisTwoV 0)‖ ≤ C := by
    calc ‖partialX (gaussianTransportDyn 0) x₀ u₀ (basisTwoV 0)‖
        ≤ ‖partialX (gaussianTransportDyn 0) x₀ u₀‖ * ‖basisTwoV 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖partialX (gaussianTransportDyn 0) x₀ u₀‖ := by rw [he0_norm, mul_one]
      _ ≤ C := hC x₀ u₀
  linarith [le_abs_self C]

/-- Paper parameter instantiation for Example 2.4.1 with $m = (4, 4)^\top$, $\alpha = 3 / 20$,
and initial policy $\varphi^0(p, q) = p$. -/
theorem gaussianTransport_paperParams :
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let b0 := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let m : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • e0 + (4 : ℝ) • e1
    let P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let α : ℝ := 3 / 20
    let φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (x 0) • b0
    (0 < α ∧ α < 2 / 5) ∧
      (∀ i, ∀ᵐ x ∂P,
        projectedGradientDescent P 1 Set.univ gaussianTransportDyn id
          (gaussianTransportTarget m) α (fun _ ↦ φ₀) i 0 x =
          gaussianTransportIterate m α φ₀ i x) ∧
      (∀ x, Tendsto (fun i ↦ gaussianTransportIterate m α φ₀ i x) atTop
        (𝓝 (gaussianTransportOptPolicy m x))) ∧
      (∀ᵐ x ∂P, Tendsto (fun i ↦ projectedGradientDescent P 1 Set.univ gaussianTransportDyn id
          (gaussianTransportTarget m) α (fun _ ↦ φ₀) i 0 x) atTop
        (𝓝 (gaussianTransportOptPolicy m x))) ∧
      IsOptimalPolicy P 1 Set.univ gaussianTransportDyn id (gaussianTransportTarget m)
        (fun _ ↦ gaussianTransportOptPolicy m) := by
  dsimp only
  let m : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • basisTwoV 0 + (4 : ℝ) • basisTwoV 1
  let φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (x 0) • basisOneZeroV
  have hφ₀_meas : Measurable φ₀ := by
    have hfun : φ₀ = fun x ↦ (coordTwoV 0 x) • basisOneZeroV := by
      funext x
      rw [coordTwoV_apply]
    rw [hfun]
    exact ((coordTwoV 0).continuous.smul continuous_const).measurable
  have hα0 : (0 : ℝ) < 3 / 20 := by norm_num
  have hα5 : (3 / 20 : ℝ) < 2 / 5 := by norm_num
  exact ⟨⟨hα0, hα5⟩,
    fun i ↦ gaussianTransport_gd_ae_eq_iterate m (3 / 20) hφ₀_meas i,
    fun x ↦ (gaussianTransportIterate_tendsto m hα0 hα5 φ₀ x).2,
    gaussianTransport_gd_tendsto_ae m hα0 hα5 hφ₀_meas,
    isOptimalPolicy_gaussianTransportOptPolicy m⟩

end GaussianTransportVerification

end Papers.arxiv_2508_21026
