module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Duan, Dongmei Chen, "Cosine-Similarity
   Methods for Efficient Training and Sampling in High-Dimensional Latent Spaces",
   arXiv:2512.00684 (v1), https://arxiv.org/abs/2512.00684v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2512_00684.Interpolants
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Probability Flow ODE and $v$-Prediction Optimality

Formalization of the probability flow ODE, marginal continuity equation, Gaussian marginal
transport, and $v$-prediction $L^2$ optimality results in Section 3 (Eqs. (2)–(4)) of Xu Duan and
Dongmei Chen, *Cosine-Similarity Methods for Efficient Training and Sampling in High-Dimensional
Latent Spaces* (`arXiv:2512.00684v1`).

## Main declarations

- `interpolant_exists_isContinuityEquation`: existence of a barycentric velocity field solving the
  distributional continuity equation for the marginal laws of $\mathbf{x}_t = \alpha_t \mathbf{x}_*
  + \sigma_t \epsilon$, via `TauCeti.exists_isContinuityEquation_map`.
- `gaussianInterpolantVelocity`, `gaussianInterpolantFlow`,
  `hasDerivWithinAt_gaussianInterpolantFlow`, `hasDerivAt_gaussianInterpolantFlow`,
  `isIntegralCurveOn_gaussianInterpolantFlow`, `isIntegralCurve_gaussianInterpolantFlow`,
  `gaussianInterpolantFlow_map_eq_interpolant_law`, `linearInterpolant_probFlowODE_marginal_eq`:
  closed-form Gaussian probability flow ODE via Mathlib's `IsIntegralCurveOn` and
  `IsIntegralCurve`, radial flow map $\mathbf{x}_1 \mapsto \sqrt{\alpha_t^2 +
  \sigma_t^2}\,\mathbf{x}_1$, and exact marginal pushforward agreement with $\alpha_t \mathbf{x}_*
  + \sigma_t \epsilon$ for independent standard Gaussian variables $\mathbf{x}_*, \epsilon \sim
  \mathcal{N}(0, I)$.
- `exists_measurable_condVelocity_comp`, `vPredictionLoss_integrand_eq_add`,
  `vPredictionLoss_integrand_condVelocity_le`, `vPredictionLoss_integrand_comp_condVelocity_le`,
  `vPredictionLoss_comp_condVelocity_le`, `condVelocity_gaussian_ae_eq`: factorization of
  `condVelocity` through `interpolantState`, $L^2$ orthogonality showing that the conditional
  expectation $\mathbb{E}[\dot{\mathbf{x}}_t \mid \mathbf{x}_t]$ minimizes the $v$-prediction
  mean-squared error both pointwise in time and integrated over $(0, T]$ (Eqs. (3)–(4)), and
  closed-form identification with `gaussianInterpolantVelocity` for independent standard Gaussians.
-/

@[expose] public section

namespace Papers.arxiv_2512_00684

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

/-! ### Part 1: Probability Flow ODE (Eq. (2)) and Marginal Transport -/

section ProbabilityFlowODE

variable {E : Type*}

/-- Marginal continuity equation for the stochastic interpolant `x_t = α_t x_* + σ_t ε` on
`(a, b)`: for $C^1$ schedules `α, σ` and measurable integrable `xStar, eps`, there exists a
barycentric velocity field `v` solving `TauCeti.IsContinuityEquation`, agreeing with the
conditional expectation of `pathVelocity` given `(t, x_t)`, and satisfying the $L^p$ action
bound for every `1 ≤ p`. -/
theorem interpolant_exists_isContinuityEquation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α σ αDot σDot : ℝ → ℝ}
    (hα : ∀ t, HasDerivAt α (αDot t) t) (hσ : ∀ t, HasDerivAt σ (σDot t) t)
    (hαDot : Continuous αDot) (hσDot : Continuous σDot)
    {xStar eps : Ω → E}
    (hx_meas : Measurable xStar) (he_meas : Measurable eps)
    (hx_int : Integrable xStar P) (he_int : Integrable eps P)
    {a b : ℝ} :
    ∃ v : ℝ → E → E,
      TauCeti.IsContinuityEquation (fun t => P.map (interpolantState α σ xStar eps t)) v a b ∧
      (fun q : ℝ × Ω => v q.1 (interpolantState α σ xStar eps q.1 q.2)) =
        ((volume.restrict (Set.Ioo a b)).prod P)[
          fun q : ℝ × Ω => pathVelocity αDot σDot xStar eps q.1 q.2 |
            MeasurableSpace.comap
              (fun q : ℝ × Ω => (q.1, interpolantState α σ xStar eps q.1 q.2))
              inferInstance] ∧
      ∀ p : ℝ, 1 ≤ p →
        ∫⁻ t in Set.Ioo a b, ∫⁻ x, ‖v t x‖ₑ ^ p ∂P.map (interpolantState α σ xStar eps t) ≤
          ∫⁻ ω, (∫⁻ t in Set.Ioo a b, ‖pathVelocity αDot σDot xStar eps t ω‖ₑ ^ p) ∂P := by
  have hα_cd : ContDiff ℝ 1 α := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hα t).differentiableAt, (funext fun t => (hα t).deriv).symm ▸ hαDot⟩
  have hσ_cd : ContDiff ℝ 1 σ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hσ t).differentiableAt, (funext fun t => (hσ t).deriv).symm ▸ hσDot⟩
  have hγ_meas : Measurable (Function.uncurry fun ω t => interpolantState α σ xStar eps t ω) := by
    change Measurable fun q : Ω × ℝ => α q.2 • xStar q.1 + σ q.2 • eps q.1
    exact ((hα_cd.continuous.measurable.comp measurable_snd).smul
      (hx_meas.comp measurable_fst)).add
      ((hσ_cd.continuous.measurable.comp measurable_snd).smul (he_meas.comp measurable_fst))
  have hV_meas : Measurable (Function.uncurry fun ω t => pathVelocity αDot σDot xStar eps t ω) := by
    change Measurable fun q : Ω × ℝ => αDot q.2 • xStar q.1 + σDot q.2 • eps q.1
    exact ((hαDot.measurable.comp measurable_snd).smul (hx_meas.comp measurable_fst)).add
      ((hσDot.measurable.comp measurable_snd).smul (he_meas.comp measurable_fst))
  have hac : ∀ᵐ ω ∂P,
      AbsolutelyContinuousOnInterval (fun t => interpolantState α σ xStar eps t ω) a b := by
    refine Eventually.of_forall fun ω => ?_
    have hcd : ContDiff ℝ 1 (fun t => α t • xStar ω + σ t • eps ω) :=
      (hα_cd.smul contDiff_const).add (hσ_cd.smul contDiff_const)
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ ω ∂P, ∀ᵐ t, t ∈ Set.Ioo a b →
      HasDerivAt (fun s => interpolantState α σ xStar eps s ω)
        (pathVelocity αDot σDot xStar eps t ω) t :=
    Eventually.of_forall fun ω => Eventually.of_forall fun t _ =>
      hasDerivAt_interpolantState xStar eps ω (hα t) (hσ t)
  obtain ⟨Cα0, hCα0⟩ := isCompact_Icc.exists_bound_of_continuousOn hαDot.continuousOn
  obtain ⟨Cσ0, hCσ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hσDot.continuousOn
  set Cα := max Cα0 0
  set Cσ := max Cσ0 0
  have hint :
      ∫⁻ ω, (∫⁻ t in Set.Ioo a b, ‖pathVelocity αDot σDot xStar eps t ω‖ₑ) ∂P < ∞ := by
    have hpt (ω : Ω) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
        ‖pathVelocity αDot σDot xStar eps t ω‖ₑ ≤
          ENNReal.ofReal Cα * ‖xStar ω‖ₑ + ENNReal.ofReal Cσ * ‖eps ω‖ₑ := by
      have h1 : ‖αDot t‖ ≤ Cα := (hCα0 t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
      have h2 : ‖σDot t‖ ≤ Cσ := (hCσ0 t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
      refine (eNorm_add_le _ _).trans ?_
      rw [eNorm_smul, eNorm_smul, ← ofReal_norm (αDot t), ← ofReal_norm (σDot t)]
      gcongr
    have hinner (ω : Ω) :
        ∫⁻ t in Set.Ioo a b, ‖pathVelocity αDot σDot xStar eps t ω‖ₑ ≤
          volume (Set.Ioo a b) *
            (ENNReal.ofReal Cα * ‖xStar ω‖ₑ + ENNReal.ofReal Cσ * ‖eps ω‖ₑ) :=
      (setLIntegral_mono' measurableSet_Ioo (hpt ω)).trans_eq
        (by rw [setLIntegral_const, mul_comm])
    refine (lintegral_mono hinner).trans_lt ?_
    rw [lintegral_const_mul' _ _ measure_Ioo_lt_top.ne,
      lintegral_add_left (hx_meas.eNorm.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx_int.2,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top he_int.2⟩)
  exact TauCeti.exists_isContinuityEquation_map P hγ_meas hV_meas hac hderiv hint

/-- Closed-form probability flow ODE velocity field
`((α t * αDot t + σ t * σDot t) / (α t ^ 2 + σ t ^ 2)) • x` when `x_*` and `ε` are independent
standard Gaussians. -/
noncomputable def gaussianInterpolantVelocity [AddCommMonoid E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (t : ℝ) (x : E) : E :=
  ((α t * αDot t + σ t * σDot t) / (α t ^ 2 + σ t ^ 2)) • x

/-- Unfolding lemma for `gaussianInterpolantVelocity`. -/
theorem gaussianInterpolantVelocity_def [AddCommMonoid E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (t : ℝ) (x : E) :
    gaussianInterpolantVelocity α σ αDot σDot t x =
      ((α t * αDot t + σ t * σDot t) / (α t ^ 2 + σ t ^ 2)) • x :=
  rfl

/-- Radial flow map `x₁ ↦ Real.sqrt (α t ^ 2 + σ t ^ 2) • x₁` solving the Gaussian probability
flow ODE. -/
noncomputable def gaussianInterpolantFlow [AddCommMonoid E] [Module ℝ E]
    (α σ : ℝ → ℝ) (t : ℝ) (x₁ : E) : E :=
  Real.sqrt (α t ^ 2 + σ t ^ 2) • x₁

/-- Unfolding lemma for `gaussianInterpolantFlow`. -/
theorem gaussianInterpolantFlow_def [AddCommMonoid E] [Module ℝ E]
    (α σ : ℝ → ℝ) (t : ℝ) (x₁ : E) :
    gaussianInterpolantFlow α σ t x₁ = Real.sqrt (α t ^ 2 + σ t ^ 2) • x₁ :=
  rfl

/-- Time derivative within `I` of `gaussianInterpolantFlow` solves `gaussianInterpolantVelocity`
whenever `0 < α t ^ 2 + σ t ^ 2`. -/
theorem hasDerivWithinAt_gaussianInterpolantFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α σ αDot σDot : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (x₁ : E)
    (hα : HasDerivWithinAt α (αDot t) I t) (hσ : HasDerivWithinAt σ (σDot t) I t)
    (hpos : 0 < α t ^ 2 + σ t ^ 2) :
    HasDerivWithinAt (fun s => gaussianInterpolantFlow α σ s x₁)
      (gaussianInterpolantVelocity α σ αDot σDot t (gaussianInterpolantFlow α σ t x₁)) I t := by
  have hr : HasDerivWithinAt (fun s => α s ^ 2 + σ s ^ 2)
      (2 * α t * αDot t + 2 * σ t * σDot t) I t := by
    simpa using (hα.pow 2).fun_add (hσ.pow 2)
  have hvec := (hr.sqrt hpos.ne').smul_const x₁
  have hsq_ne : Real.sqrt (α t ^ 2 + σ t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcoeff :
      (2 * α t * αDot t + 2 * σ t * σDot t) / (2 * Real.sqrt (α t ^ 2 + σ t ^ 2)) =
        ((α t * αDot t + σ t * σDot t) / (α t ^ 2 + σ t ^ 2)) *
          Real.sqrt (α t ^ 2 + σ t ^ 2) := by
    nth_rw 2 [← Real.sq_sqrt hpos.le]
    field_simp [hsq_ne]
  simpa only [gaussianInterpolantFlow_def, gaussianInterpolantVelocity_def,
    hcoeff, mul_smul] using hvec

/-- Time derivative of `gaussianInterpolantFlow` solves `gaussianInterpolantVelocity` whenever
`0 < α t ^ 2 + σ t ^ 2`. -/
theorem hasDerivAt_gaussianInterpolantFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α σ αDot σDot : ℝ → ℝ} {t : ℝ} (x₁ : E)
    (hα : HasDerivAt α (αDot t) t) (hσ : HasDerivAt σ (σDot t) t)
    (hpos : 0 < α t ^ 2 + σ t ^ 2) :
    HasDerivAt (fun s => gaussianInterpolantFlow α σ s x₁)
      (gaussianInterpolantVelocity α σ αDot σDot t (gaussianInterpolantFlow α σ t x₁)) t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_gaussianInterpolantFlow x₁ hα.hasDerivWithinAt hσ.hasDerivWithinAt hpos)

/-- Every radial trajectory `s ↦ gaussianInterpolantFlow α σ s x₁` is an integral curve of
`gaussianInterpolantVelocity` on any set `I` where `0 < α t ^ 2 + σ t ^ 2`. -/
theorem isIntegralCurveOn_gaussianInterpolantFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α σ αDot σDot : ℝ → ℝ} {I : Set ℝ}
    (hα : ∀ t ∈ I, HasDerivWithinAt α (αDot t) I t)
    (hσ : ∀ t ∈ I, HasDerivWithinAt σ (σDot t) I t)
    (hpos : ∀ t ∈ I, 0 < α t ^ 2 + σ t ^ 2) (x₁ : E) :
    IsIntegralCurveOn (fun s => gaussianInterpolantFlow α σ s x₁)
      (gaussianInterpolantVelocity α σ αDot σDot) I :=
  fun t ht => hasDerivWithinAt_gaussianInterpolantFlow x₁ (hα t ht) (hσ t ht) (hpos t ht)

/-- Every radial trajectory `s ↦ gaussianInterpolantFlow α σ s x₁` is a global integral curve of
`gaussianInterpolantVelocity` whenever `0 < α t ^ 2 + σ t ^ 2` for all `t : ℝ`. -/
theorem isIntegralCurve_gaussianInterpolantFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α σ αDot σDot : ℝ → ℝ}
    (hα : ∀ t : ℝ, HasDerivAt α (αDot t) t) (hσ : ∀ t : ℝ, HasDerivAt σ (σDot t) t)
    (hpos : ∀ t : ℝ, 0 < α t ^ 2 + σ t ^ 2) (x₁ : E) :
    IsIntegralCurve (fun s => gaussianInterpolantFlow α σ s x₁)
      (gaussianInterpolantVelocity α σ αDot σDot) :=
  fun t => hasDerivAt_gaussianInterpolantFlow x₁ (hα t) (hσ t) (hpos t)

/-- Marginal distribution preservation: when `xStar` and `eps` are independent standard Gaussian
random vectors on a finite-dimensional real inner product space `E`, pushing `stdGaussian E`
forward by `gaussianInterpolantFlow α σ t` yields the exact law of
`interpolantState α σ xStar eps t`. -/
theorem gaussianInterpolantFlow_map_eq_interpolant_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α σ : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : HasLaw xStar (stdGaussian E) P) (he : HasLaw eps (stdGaussian E) P)
    (hindep : IndepFun xStar eps P) (t : ℝ) :
    (stdGaussian E).map (gaussianInterpolantFlow α σ t) =
      P.map (interpolantState α σ xStar eps t) := by
  have hflow_meas : Measurable (gaussianInterpolantFlow α σ t) :=
    (measurable_id : Measurable (id : E → E)).const_smul (Real.sqrt (α t ^ 2 + σ t ^ 2))
  have hx_smul : AEMeasurable (fun ω => α t • xStar ω) P :=
    (measurable_const_smul (α t)).comp_aemeasurable hx.aemeasurable
  have he_smul : AEMeasurable (fun ω => σ t • eps ω) P :=
    (measurable_const_smul (σ t)).comp_aemeasurable he.aemeasurable
  have hindep_smul : IndepFun (fun ω => α t • xStar ω) (fun ω => σ t • eps ω) P :=
    hindep.comp (measurable_const_smul (α t)) (measurable_const_smul (σ t))
  have : IsProbabilityMeasure ((stdGaussian E).map (gaussianInterpolantFlow α σ t)) :=
    (Measure.isProbabilityMeasure_map_iff hflow_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (interpolantState α σ xStar eps t)) :=
    (Measure.isProbabilityMeasure_map_iff (hx_smul.add he_smul)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have hLHS :
      charFun ((stdGaussian E).map (gaussianInterpolantFlow α σ t)) ξ =
        Complex.exp (-((α t ^ 2 + σ t ^ 2) * ‖ξ‖ ^ 2 : ℝ) / 2) := by
    change charFun ((stdGaussian E).map (Real.sqrt (α t ^ 2 + σ t ^ 2) • ·)) ξ = _
    rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow,
      mul_pow, sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hRHS :
      charFun (P.map (interpolantState α σ xStar eps t)) ξ =
        Complex.exp (-((α t ^ 2 + σ t ^ 2) * ‖ξ‖ ^ 2 : ℝ) / 2) := by
    have hsum : interpolantState α σ xStar eps t =
        (fun ω => α t • xStar ω) + (fun ω => σ t • eps ω) := rfl
    rw [hsum, hindep_smul.charFun_map_add_eq_mul hx_smul he_smul, Pi.mul_apply,
      charFun_map_smul_comp hx.aemeasurable, charFun_map_smul_comp he.aemeasurable,
      hx.map_eq, he.map_eq, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    push_cast
    ring_nf
  exact hLHS.trans hRHS.symm

/-- For the Appendix B Table 2 linear schedule (`α_t = 1 - t`, `σ_t = t`), the denominator
`α_t^2 + σ_t^2` is strictly positive for all `t : ℝ`, `gaussianInterpolantFlow` is an integral
curve of `gaussianInterpolantVelocity`, matches all marginal distributions of `interpolantState`,
equals `id` at `t = 1`, and maps `stdGaussian E` to `stdGaussian E = P.map xStar` at `t = 0`. -/
theorem linearInterpolant_probFlowODE_marginal_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {xStar eps : Ω → E}
    (hx : HasLaw xStar (stdGaussian E) P) (he : HasLaw eps (stdGaussian E) P)
    (hindep : IndepFun xStar eps P) :
    (∀ t : ℝ, 0 < linearAlpha t ^ 2 + linearSigma t ^ 2) ∧
    (∀ x₁ : E, IsIntegralCurve
      (fun s => gaussianInterpolantFlow linearAlpha linearSigma s x₁)
      (gaussianInterpolantVelocity linearAlpha linearSigma linearAlphaDot linearSigmaDot)) ∧
    (∀ t : ℝ, (stdGaussian E).map (gaussianInterpolantFlow linearAlpha linearSigma t) =
      P.map (interpolantState linearAlpha linearSigma xStar eps t)) ∧
    gaussianInterpolantFlow linearAlpha linearSigma 1 = (id : E → E) ∧
    (stdGaussian E).map (gaussianInterpolantFlow linearAlpha linearSigma 0) = stdGaussian E ∧
    stdGaussian E = P.map xStar := by
  have hpos : ∀ t : ℝ, 0 < linearAlpha t ^ 2 + linearSigma t ^ 2 := by
    intro t
    rw [linearAlpha_def, linearSigma_def]
    have hsq : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
    have hnn : 0 ≤ 2 * (t - 1 / 2) ^ 2 := by positivity
    linarith
  refine ⟨hpos, ?_, ?_, ?_, ?_, hx.map_eq.symm⟩
  · exact fun x₁ => isIntegralCurve_gaussianInterpolantFlow
      hasDerivAt_linearAlpha hasDerivAt_linearSigma hpos x₁
  · exact gaussianInterpolantFlow_map_eq_interpolant_law linearAlpha linearSigma hx he hindep
  · funext x₁
    simp [gaussianInterpolantFlow_def, linearAlpha_def, linearSigma_def]
  · have hflow0 : gaussianInterpolantFlow linearAlpha linearSigma 0 = (id : E → E) := by
      funext x₁
      simp [gaussianInterpolantFlow_def, linearAlpha_def, linearSigma_def]
    rw [hflow0, Measure.map_id]

end ProbabilityFlowODE

/-! ### Part 2: $v$-Prediction Conditional Expectation and $L^2$ Optimality (Eqs. (3)–(4)) -/

section VPredictionOptimality

variable {Ω E : Type*}

/-- Factorization of the conditional velocity field `condVelocity` through the interpolant state
`interpolantState α σ xStar eps t` as a strongly measurable vector field `vField : E → E`. -/
theorem exists_measurable_condVelocity_comp
    [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (α σ αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) :
    ∃ vField : E → E, StronglyMeasurable vField ∧
      condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t =
        vField ∘ interpolantState α σ xStar eps t := by
  obtain ⟨vField, hv_sm, hv_eq⟩ :=
    (stronglyMeasurable_condExp (μ := P) (f := pathVelocity αDot σDot xStar eps t)
      (m := interpolantSigma α σ xStar eps t)).exists_eq_measurable_comp
  exact ⟨vField, hv_sm, by rw [condVelocity_def]; exact hv_eq⟩

/-- Hilbert-space $L^2$ orthogonality property for conditional expectation on a finite measure
space: `∫ ω, ⟪P[f | m] ω, h ω⟫ ∂P = ∫ ω, ⟪f ω, h ω⟫ ∂P` for `m`-almost everywhere strongly
measurable `h ∈ L²(P; E)`. -/
private theorem integral_condExp_inner_eq_of_memLp
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f h : Ω → E} (hf : MemLp f 2 P) (hh : MemLp h 2 P)
    (hh_meas : AEStronglyMeasurable[m] h P) :
    ∫ ω, ⟪P[f | m] ω, h ω⟫ ∂P = ∫ ω, ⟪f ω, h ω⟫ ∂P := by
  let u : Ω →₂[P] E := hf.toLp f
  let v : Ω →₂[P] E := hh.toLp h
  have hv_meas : AEStronglyMeasurable[m] (v : Ω → E) P := hh_meas.congr hh.coeFn_toLp.symm
  have hinner : ⟪(condExpL2 E ℝ hm u : Ω →₂[P] E), v⟫ = ⟪u, v⟫ :=
    inner_condExpL2_eq_inner_fun hm u v hv_meas
  rw [L2.inner_def, L2.inner_def] at hinner
  have hleft : ∫ ω, ⟪(condExpL2 E ℝ hm u : Ω → E) ω, (v : Ω → E) ω⟫ ∂P =
      ∫ ω, ⟪P[f | m] ω, h ω⟫ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hh.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  have hright : ∫ ω, ⟪(u : Ω → E) ω, (v : Ω → E) ω⟫ ∂P = ∫ ω, ⟪f ω, h ω⟫ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  rwa [hleft, hright] at hinner

/-- $L^2$ orthogonality decomposition of the time-slice $v$-prediction MSE integrand (Eq. (4)):
for any sub-$\sigma$-algebra `m ≤ mΩ` and any `m`-strongly measurable square-integrable predictor
`g : Ω → E`, the expected squared error splits cleanly around `condVelocity`. -/
theorem vPredictionLoss_integrand_eq_add
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (αDot σDot : ℝ → ℝ) {xStar eps g : Ω → E} (t : ℝ)
    (hV : MemLp (pathVelocity αDot σDot xStar eps t) 2 P)
    (hg_meas : StronglyMeasurable[m] g) (hg_L2 : MemLp g 2 P) :
    ∫ ω, ‖g ω - pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P =
      ∫ ω, ‖g ω - (@condVelocity Ω E m mΩ P) αDot σDot xStar eps t ω‖ ^ 2 ∂P +
        ∫ ω, ‖(@condVelocity Ω E m mΩ P) αDot σDot xStar eps t ω -
          pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  set V := pathVelocity αDot σDot xStar eps t
  have hVhat_L2 : MemLp (P[V | m]) 2 P := hV.condExp one_le_two
  have hVhat_meas : StronglyMeasurable[m] (P[V | m]) := stronglyMeasurable_condExp
  have hdiff_meas : StronglyMeasurable[m] (fun ω => g ω - P[V | m] ω) :=
    hg_meas.sub hVhat_meas
  have hdiff_L2 : MemLp (fun ω => g ω - P[V | m] ω) 2 P := hg_L2.sub hVhat_L2
  have horth1 : ∫ ω, ⟪P[V | m] ω, g ω - P[V | m] ω⟫ ∂P = ∫ ω, ⟪V ω, g ω - P[V | m] ω⟫ ∂P :=
    integral_condExp_inner_eq_of_memLp hm hV hdiff_L2 hdiff_meas.aestronglyMeasurable
  have horth2 : ∫ ω, ⟪g ω - P[V | m] ω, P[V | m] ω⟫ ∂P = ∫ ω, ⟪g ω - P[V | m] ω, V ω⟫ ∂P := by
    simpa only [real_inner_comm] using horth1
  have horth : ∫ ω, ⟪g ω - P[V | m] ω, P[V | m] ω - V ω⟫ ∂P = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_sub (MemLp.integrable_inner hdiff_L2 hVhat_L2)
      (MemLp.integrable_inner hdiff_L2 hV), horth2, sub_self]
  have hsq1 : Integrable (fun ω => ‖g ω - P[V | m] ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq hdiff_L2.norm.aestronglyMeasurable).mp hdiff_L2.norm
  have hsq2 : Integrable (fun ω => ‖P[V | m] ω - V ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq (hVhat_L2.sub hV).norm.aestronglyMeasurable).mp
      (hVhat_L2.sub hV).norm
  have hsq12 : Integrable (fun ω => ‖g ω - P[V | m] ω‖ ^ 2 + ‖P[V | m] ω - V ω‖ ^ 2) P :=
    hsq1.add hsq2
  have hcross : Integrable (fun ω => 2 * ⟪g ω - P[V | m] ω, P[V | m] ω - V ω⟫) P :=
    (MemLp.integrable_inner hdiff_L2 (hVhat_L2.sub hV)).const_mul 2
  have hpt : ∀ ω, ‖g ω - V ω‖ ^ 2 =
      (‖g ω - P[V | m] ω‖ ^ 2 + ‖P[V | m] ω - V ω‖ ^ 2) +
        2 * ⟪g ω - P[V | m] ω, P[V | m] ω - V ω⟫ := fun ω => by
    rw [show g ω - V ω = (g ω - P[V | m] ω) + (P[V | m] ω - V ω) by abel, norm_add_sq_real]
    ring
  change ∫ ω, ‖g ω - V ω‖ ^ 2 ∂P =
    ∫ ω, ‖g ω - P[V | m] ω‖ ^ 2 ∂P + ∫ ω, ‖P[V | m] ω - V ω‖ ^ 2 ∂P
  simp_rw [hpt]
  rw [integral_add hsq12 hcross, integral_add hsq1 hsq2, integral_const_mul, horth,
    mul_zero, add_zero]

/-- $L^2$ Bayes optimality of `condVelocity`: for any sub-$\sigma$-algebra `m ≤ mΩ` and any
`m`-strongly measurable square-integrable predictor `g : Ω → E`, `condVelocity` achieves a
smaller or equal expected squared $v$-prediction error at time `t`. -/
theorem vPredictionLoss_integrand_condVelocity_le
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (αDot σDot : ℝ → ℝ) {xStar eps g : Ω → E} (t : ℝ)
    (hV : MemLp (pathVelocity αDot σDot xStar eps t) 2 P)
    (hg_meas : StronglyMeasurable[m] g) (hg_L2 : MemLp g 2 P) :
    ∫ ω, ‖(@condVelocity Ω E m mΩ P) αDot σDot xStar eps t ω -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖g ω - pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  rw [vPredictionLoss_integrand_eq_add hm αDot σDot t hV hg_meas hg_L2]
  have hnonneg : 0 ≤ ∫ ω, ‖g ω - condVelocity m P αDot σDot xStar eps t ω‖ ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Specialization of `vPredictionLoss_integrand_condVelocity_le` to predictors of the form
`vModel ∘ interpolantState α σ xStar eps t` conditioned on `interpolantSigma α σ xStar eps t`. -/
theorem vPredictionLoss_integrand_comp_condVelocity_le
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (α σ αDot σDot : ℝ → ℝ) {xStar eps : Ω → E} {vModel : E → E} (t : ℝ)
    (hm : interpolantSigma α σ xStar eps t ≤ mΩ)
    (hV : MemLp (pathVelocity αDot σDot xStar eps t) 2 P)
    (hv_meas : StronglyMeasurable vModel)
    (hv_L2 : MemLp (vModel ∘ interpolantState α σ xStar eps t) 2 P) :
    ∫ ω, ‖condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t ω -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖vModel (interpolantState α σ xStar eps t ω) -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P :=
  vPredictionLoss_integrand_condVelocity_le hm αDot σDot t hV
    (hv_meas.comp_measurable (comap_measurable (interpolantState α σ xStar eps t))) hv_L2

/-- Integrated $v$-prediction Bayes optimality over `(0, T]`: if `vStar` agrees `P`-almost
everywhere with `condVelocity` along `interpolantState α σ xStar eps t` for every `t ∈ Set.Ioc 0 T`
and both time-slice MSE curves are integrable on `Set.Ioc 0 T`, then `vStar` achieves a smaller
or equal integrated `vPredictionLoss` than any measurable square-integrable field `vTheta`. -/
theorem vPredictionLoss_comp_condVelocity_le
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (α σ αDot σDot : ℝ → ℝ) {xStar eps : Ω → E} (T : ℝ)
    {vStar vTheta : ℝ → E → E}
    (hm : ∀ t ∈ Set.Ioc 0 T, interpolantSigma α σ xStar eps t ≤ mΩ)
    (hV : ∀ t ∈ Set.Ioc 0 T, MemLp (pathVelocity αDot σDot xStar eps t) 2 P)
    (hv_meas : ∀ t ∈ Set.Ioc 0 T, StronglyMeasurable (vTheta t))
    (hv_L2 : ∀ t ∈ Set.Ioc 0 T, MemLp (vTheta t ∘ interpolantState α σ xStar eps t) 2 P)
    (hvStar : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ ω ∂P,
      vStar t (interpolantState α σ xStar eps t ω) =
        condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t ω)
    (hint_star : IntegrableOn (fun t =>
      ∫ ω, ‖vStar t (interpolantState α σ xStar eps t ω) -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P) (Set.Ioc 0 T))
    (hint_theta : IntegrableOn (fun t =>
      ∫ ω, ‖vTheta t (interpolantState α σ xStar eps t ω) -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P) (Set.Ioc 0 T)) :
    vPredictionLoss α σ αDot σDot xStar eps P T vStar ≤
      vPredictionLoss α σ αDot σDot xStar eps P T vTheta := by
  rw [vPredictionLoss_def, vPredictionLoss_def]
  refine setIntegral_mono_on hint_star hint_theta measurableSet_Ioc fun t ht => ?_
  have hcongr :
      ∫ ω, ‖vStar t (interpolantState α σ xStar eps t ω) -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P =
      ∫ ω, ‖condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t ω -
        pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hvStar t ht] with ω hω
    rw [hω]
  rw [hcongr]
  exact vPredictionLoss_integrand_comp_condVelocity_le α σ αDot σDot t
    (hm t ht) (hV t ht) (hv_meas t ht) (hv_L2 t ht)

universe u in
/-- For independent standard Gaussian random vectors `X, Y` in `E`, the orthogonal linear
combinations `b • X - a • Y` and `a • X + b • Y` are independent. -/
private theorem indepFun_orthogonal_stdGaussian
    {Ω : Type*} {E : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : HasLaw X (stdGaussian E) P) (hY : HasLaw Y (stdGaussian E) P)
    (hXY : IndepFun X Y P) (a b : ℝ) :
    IndepFun (fun ω => b • X ω - a • Y ω) (fun ω => a • X ω + b • Y ω) P := by
  have hW : AEMeasurable (fun ω => b • X ω - a • Y ω) P :=
    (hX.aemeasurable.const_smul b).sub (hY.aemeasurable.const_smul a)
  have hZ : AEMeasurable (fun ω => a • X ω + b • Y ω) P :=
    (hX.aemeasurable.const_smul a).add (hY.aemeasurable.const_smul b)
  rw [indepFun_iff_charFunDual_prod hW hZ]
  intro L
  let L₁ : StrongDual ℝ E := L ∘SL ContinuousLinearMap.inl ℝ E E
  let L₂ : StrongDual ℝ E := L ∘SL ContinuousLinearMap.inr ℝ E E
  have hcf {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [MeasurableSpace G] [BorelSpace G] (S : E × E →L[ℝ] G) (M : StrongDual ℝ G) :
      charFunDual (P.map fun ω => S (X ω, Y ω)) M = Complex.exp
        (-((‖(M ∘SL S) ∘SL .inl ℝ E E‖ ^ 2 + ‖(M ∘SL S) ∘SL .inr ℝ E E‖ ^ 2 : ℝ) : ℂ) / 2) := by
    have hcomp : (fun ω => S (X ω, Y ω)) = S ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable S.continuous.aemeasurable
      (hX.aemeasurable.prodMk hY.aemeasurable), charFunDual_map,
      (indepFun_iff_charFunDual_prod hX.aemeasurable hY.aemeasurable).mp hXY (M ∘SL S),
      hX.map_eq, hY.map_eq, charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add]
    push_cast; ring_nf
  let T₁ : E × E →L[ℝ] E :=
    b • ContinuousLinearMap.fst ℝ E E - a • ContinuousLinearMap.snd ℝ E E
  let T₂ : E × E →L[ℝ] E :=
    a • ContinuousLinearMap.fst ℝ E E + b • ContinuousLinearMap.snd ℝ E E
  have h1 := hcf (T₁.prod T₂) L
  have h2 := hcf T₁ L₁
  have h3 := hcf T₂ L₂
  have h1l : (L ∘SL (T₁.prod T₂)) ∘SL ContinuousLinearMap.inl ℝ E E = b • L₁ + a • L₂ := by
    ext x
    change L (b • x - a • 0, a • x + b • 0) = b * L (x, 0) + a * L (0, x)
    simp only [smul_zero, sub_zero, add_zero]
    rw [show (b • x, a • x) = b • (x, (0 : E)) + a • ((0 : E), x) by ext <;> simp,
      map_add, map_smul, map_smul]; rfl
  have h1r : (L ∘SL (T₁.prod T₂)) ∘SL ContinuousLinearMap.inr ℝ E E = (-a) • L₁ + b • L₂ := by
    ext y
    change L (b • 0 - a • y, a • 0 + b • y) = (-a) * L (y, 0) + b * L (0, y)
    simp only [smul_zero, zero_sub, zero_add]
    rw [show (-(a • y), b • y) = (-a) • (y, (0 : E)) + b • ((0 : E), y) by ext <;> simp,
      map_add, map_smul, map_smul]; rfl
  have h2l : (L₁ ∘SL T₁) ∘SL ContinuousLinearMap.inl ℝ E E = b • L₁ := by ext x; simp [T₁]
  have h2r : (L₁ ∘SL T₁) ∘SL ContinuousLinearMap.inr ℝ E E = (-a) • L₁ := by ext y; simp [T₁]
  have h3l : (L₂ ∘SL T₂) ∘SL ContinuousLinearMap.inl ℝ E E = a • L₂ := by ext x; simp [T₂]
  have h3r : (L₂ ∘SL T₂) ∘SL ContinuousLinearMap.inr ℝ E E = b • L₂ := by ext y; simp [T₂]
  change charFunDual (P.map fun ω => (T₁.prod T₂) (X ω, Y ω)) L =
    charFunDual (P.map fun ω => T₁ (X ω, Y ω)) L₁ *
      charFunDual (P.map fun ω => T₂ (X ω, Y ω)) L₂
  rw [h1, h2, h3, h1l, h1r, h2l, h2r, h3l, h3r, ← Complex.exp_add]
  congr 1
  let e := (InnerProductSpace.toDual ℝ E).symm
  have hnorm : ‖b • L₁ + a • L₂‖ ^ 2 + ‖(-a) • L₁ + b • L₂‖ ^ 2 =
      (‖b • L₁‖ ^ 2 + ‖(-a) • L₁‖ ^ 2) + (‖a • L₂‖ ^ 2 + ‖b • L₂‖ ^ 2) := by
    simp only [← e.norm_map, map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs]
    ring
  rw [hnorm]; push_cast; ring

/-- For independent standard Gaussian endpoints `xStar, eps ~ stdGaussian E` with
`0 < α t ^ 2 + σ t ^ 2` and `interpolantSigma α σ xStar eps t ≤ mΩ`, the conditional velocity field
`condVelocity` agrees `P`-almost everywhere with `gaussianInterpolantVelocity` evaluated at
`interpolantState α σ xStar eps t`. -/
theorem condVelocity_gaussian_ae_eq
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α σ αDot σDot : ℝ → ℝ) {xStar eps : Ω → E} (t : ℝ)
    (hm : interpolantSigma α σ xStar eps t ≤ mΩ)
    (hx : HasLaw xStar (stdGaussian E) P) (he : HasLaw eps (stdGaussian E) P)
    (hindep : IndepFun xStar eps P) (hpos : 0 < α t ^ 2 + σ t ^ 2) :
    condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t =ᵐ[P] fun ω =>
      gaussianInterpolantVelocity α σ αDot σDot t (interpolantState α σ xStar eps t ω) := by
  set m := interpolantSigma α σ xStar eps t
  let _ : MeasurableSpace Ω := mΩ
  set Z := interpolantState α σ xStar eps t
  set W : Ω → E := fun ω => σ t • xStar ω - α t • eps ω
  have hx_int : Integrable xStar P := hx.integrable IsGaussian.integrable_id
  have he_int : Integrable eps P := he.integrable IsGaussian.integrable_id
  have hW_aem : AEMeasurable W P :=
    (hx.aemeasurable.const_smul (σ t)).sub (he.aemeasurable.const_smul (α t))
  set W' := hW_aem.mk W
  have hW_ae : W =ᵐ[P] W' := hW_aem.ae_eq_mk
  have hW'_ce : P[W' | m] =ᵐ[P] fun _ => P[W'] :=
    condExp_indep_eq hW_aem.measurable_mk.comap_le hm (comap_measurable W').stronglyMeasurable
      ((IndepFun_iff_Indep W' Z P).mp
        ((indepFun_orthogonal_stdGaussian hx he hindep (α t) (σ t)).congr hW_ae EventuallyEq.rfl))
  have hW_ce_zero : P[W | m] =ᵐ[P] fun _ => (0 : E) := by
    have hW_int : ∫ ω, W ω ∂P = 0 := by
      have h1 : Integrable (fun ω => σ t • xStar ω) P := hx_int.smul (σ t)
      have h2 : Integrable (fun ω => α t • eps ω) P := he_int.smul (α t)
      rw [show (∫ ω, W ω ∂P) = σ t • ∫ ω, xStar ω ∂P - α t • ∫ ω, eps ω ∂P by
        rw [integral_sub h1 h2, integral_smul, integral_smul],
        hx.integral_eq, he.integral_eq, integral_id_stdGaussian]
      simp
    filter_upwards [condExp_congr_ae hW_ae, hW'_ce] with ω h1 h2
    rw [h1, h2, ← integral_congr_ae hW_ae, hW_int]
  set c : ℝ := (α t * αDot t + σ t * σDot t) / (α t ^ 2 + σ t ^ 2)
  set d : ℝ := (σ t * αDot t - α t * σDot t) / (α t ^ 2 + σ t ^ 2)
  have hG_asm : AEStronglyMeasurable[m] (fun ω => c • Z ω) P :=
    (aestronglyMeasurable_interpolantState_sigma α σ
      hx.aemeasurable.aestronglyMeasurable he.aemeasurable.aestronglyMeasurable t).const_smul c
  have hG_int : Integrable (fun ω => c • Z ω) P :=
    (integrable_interpolantState α σ hx_int he_int t).smul c
  have hW_int : Integrable W P := (hx_int.smul (σ t)).sub (he_int.smul (α t))
  have hV_eq : pathVelocity αDot σDot xStar eps t = (fun ω => c • Z ω) + d • W := by
    funext ω
    have h1 : c * α t + d * σ t = αDot t := by
      simp only [c, d]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
      ring
    have h2 : c * σ t - d * α t = σDot t := by
      simp only [c, d]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hpos.ne']
      ring
    simp only [Pi.add_apply, Pi.smul_apply, pathVelocity_def, Z, interpolantState_def, W,
      ← h1, ← h2]
    module
  rw [condVelocity_def, hV_eq]
  filter_upwards [condExp_add hG_int (hW_int.smul d) m, condExp_smul d W m (μ := P),
    condExp_of_aestronglyMeasurable' hm hG_asm hG_int, hW_ce_zero] with ω hadd hsmul hG hW0
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hG, hW0, smul_zero, add_zero]
  rfl

/-- Unconditional non-degenerate joint-hypothesis witness for `vPredictionLoss_comp_condVelocity_le`
on `EuclideanSpace ℝ (Fin 2)` with independent standard Gaussian endpoints `(xStar, eps)` under
the linear interpolant schedule over `(0, 1]`. -/
theorem vPredictionLoss_linear_stdGaussian_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let P : Measure (E2 × E2) := (stdGaussian E2).prod (stdGaussian E2)
    let xStar : E2 × E2 → E2 := Prod.fst
    let eps : E2 × E2 → E2 := Prod.snd
    let vStar : ℝ → E2 → E2 :=
      gaussianInterpolantVelocity linearAlpha linearSigma linearAlphaDot linearSigmaDot
    let vTheta : ℝ → E2 → E2 := fun _ _ => 0
    HasLaw xStar (stdGaussian E2) P ∧
    HasLaw eps (stdGaussian E2) P ∧
    IndepFun xStar eps P ∧
    vPredictionLoss linearAlpha linearSigma linearAlphaDot linearSigmaDot xStar eps P 1 vStar ≤
      vPredictionLoss linearAlpha linearSigma linearAlphaDot linearSigmaDot xStar eps P 1
        vTheta := by
  intro E2 P xStar eps vStar vTheta
  have hx : HasLaw xStar (stdGaussian E2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, xStar, Measure.map_fst_prod]⟩
  have he : HasLaw eps (stdGaussian E2) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, eps, Measure.map_snd_prod]⟩
  have hindep : IndepFun xStar eps P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable he.aemeasurable,
      hx.map_eq, he.map_eq]
    exact Measure.map_id
  have hm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      interpolantSigma linearAlpha linearSigma xStar eps t ≤
        (inferInstance : MeasurableSpace (E2 × E2)) := fun t _ =>
    interpolantSigma_le linearAlpha linearSigma measurable_fst.stronglyMeasurable
      measurable_snd.stronglyMeasurable t
  have hx_L2 : MemLp xStar 2 P :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E2)).comp_fst (stdGaussian E2)
  have he_L2 : MemLp eps 2 P :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E2)).comp_snd (stdGaussian E2)
  have hV : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      MemLp (pathVelocity linearAlphaDot linearSigmaDot xStar eps t) 2 P := by
    intro t _
    change MemLp (fun ω => linearAlphaDot t • xStar ω + linearSigmaDot t • eps ω) 2 P
    exact (hx_L2.const_smul (linearAlphaDot t)).add (he_L2.const_smul (linearSigmaDot t))
  have hv_meas : ∀ t ∈ Set.Ioc (0 : ℝ) 1, StronglyMeasurable (vTheta t) :=
    fun _ _ => stronglyMeasurable_zero
  have hv_L2 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      MemLp (vTheta t ∘ interpolantState linearAlpha linearSigma xStar eps t) 2 P :=
    fun _ _ => memLp_const (0 : E2)
  have hpos : ∀ t : ℝ, 0 < linearAlpha t ^ 2 + linearSigma t ^ 2 := by
    intro t
    rw [linearAlpha_def, linearSigma_def]
    have hsq : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
    have hnn : 0 ≤ 2 * (t - 1 / 2) ^ 2 := by positivity
    linarith
  have hvStar : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P,
      vStar t (interpolantState linearAlpha linearSigma xStar eps t ω) =
        condVelocity (interpolantSigma linearAlpha linearSigma xStar eps t) P
          linearAlphaDot linearSigmaDot xStar eps t ω := fun t ht =>
    (condVelocity_gaussian_ae_eq linearAlpha linearSigma linearAlphaDot linearSigmaDot
      t (hm t ht) hx he hindep (hpos t)).symm
  have hint_star : IntegrableOn (fun t =>
      ∫ ω, ‖vStar t (interpolantState linearAlpha linearSigma xStar eps t ω) -
        pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω‖ ^ 2 ∂P) (Set.Ioc 0 1) := by
    let den : ℝ → ℝ := fun t => (1 - t) ^ 2 + t ^ 2
    let a : ℝ → ℝ := fun t => t / den t
    let b : ℝ → ℝ := fun t => -(1 - t) / den t
    have hden_ne : ∀ t : ℝ, den t ≠ 0 := fun t => by
      have ht := hpos t
      rw [linearAlpha_def, linearSigma_def] at ht
      exact ht.ne'
    have hdiff_eq : ∀ t ω,
        vStar t (interpolantState linearAlpha linearSigma xStar eps t ω) -
          pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω =
          a t • xStar ω + b t • eps ω := by
      intro t ω
      simp only [vStar, gaussianInterpolantVelocity_def, interpolantState_def, pathVelocity_def,
        linearAlpha_def, linearSigma_def, linearAlphaDot_def, linearSigmaDot_def]
      set c : ℝ := ((1 - t) * (-1) + t * 1) / ((1 - t) ^ 2 + t ^ 2)
      have ha : c * (1 - t) - (-1) = a t := by
        simp only [c, a, den]
        rw [div_mul_eq_mul_div, sub_neg_eq_add, div_add_one (hden_ne t)]
        congr 1; ring
      have hb : c * t - 1 = b t := by
        simp only [c, b, den]
        rw [div_mul_eq_mul_div, div_sub_one (hden_ne t)]
        congr 1; ring
      rw [← ha, ← hb]
      module
    have hx_sq : Integrable (fun ω => ‖xStar ω‖ ^ 2) P := hx_L2.norm.integrable_sq
    have he_sq : Integrable (fun ω => ‖eps ω‖ ^ 2) P := he_L2.norm.integrable_sq
    have hxe : Integrable (fun ω => ⟪xStar ω, eps ω⟫) P := hx_L2.integrable_inner he_L2
    have hint_eq : (fun t => ∫ ω,
      ‖vStar t (interpolantState linearAlpha linearSigma xStar eps t ω) -
        pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω‖ ^ 2 ∂P) =
        fun t => a t ^ 2 * (∫ ω, ‖xStar ω‖ ^ 2 ∂P) +
          (2 * a t * b t) * (∫ ω, ⟪xStar ω, eps ω⟫ ∂P) +
          b t ^ 2 * (∫ ω, ‖eps ω‖ ^ 2 ∂P) := by
      funext t
      have hpt : ∀ ω, ‖a t • xStar ω + b t • eps ω‖ ^ 2 =
          (a t ^ 2 * ‖xStar ω‖ ^ 2 + (2 * a t * b t) * ⟪xStar ω, eps ω⟫) +
            b t ^ 2 * ‖eps ω‖ ^ 2 := fun ω => by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        ring
      have hi1 : Integrable (fun ω => a t ^ 2 * ‖xStar ω‖ ^ 2) P := hx_sq.const_mul _
      have hi2 : Integrable (fun ω => (2 * a t * b t) * ⟪xStar ω, eps ω⟫) P := hxe.const_mul _
      have hi3 : Integrable (fun ω => b t ^ 2 * ‖eps ω‖ ^ 2) P := he_sq.const_mul _
      have hi12 : Integrable
          (fun ω => a t ^ 2 * ‖xStar ω‖ ^ 2 + (2 * a t * b t) * ⟪xStar ω, eps ω⟫) P :=
        hi1.add hi2
      simp_rw [hdiff_eq t, hpt]
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hint_eq]
    have hden_cont : Continuous den := ((continuous_const.sub continuous_id).pow 2).add
      (continuous_id.pow 2)
    have ha_cont : Continuous a := continuous_id.div hden_cont hden_ne
    have hb_cont : Continuous b := (continuous_const.sub continuous_id).neg.div hden_cont hden_ne
    have hcont : Continuous (fun t => a t ^ 2 * (∫ ω, ‖xStar ω‖ ^ 2 ∂P) +
        (2 * a t * b t) * (∫ ω, ⟪xStar ω, eps ω⟫ ∂P) +
        b t ^ 2 * (∫ ω, ‖eps ω‖ ^ 2 ∂P)) :=
      (((ha_cont.pow 2).mul continuous_const).add
        (((continuous_const.mul ha_cont).mul hb_cont).mul continuous_const)).add
        ((hb_cont.pow 2).mul continuous_const)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_theta : IntegrableOn (fun t =>
      ∫ ω, ‖vTheta t (interpolantState linearAlpha linearSigma xStar eps t ω) -
        pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω‖ ^ 2 ∂P) (Set.Ioc 0 1) := by
    have hconst : (fun t : ℝ =>
        ∫ ω, ‖vTheta t (interpolantState linearAlpha linearSigma xStar eps t ω) -
          pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω‖ ^ 2 ∂P) =
        fun _ => ∫ ω, ‖xStar ω - eps ω‖ ^ 2 ∂P := by
      funext t
      congr 1; funext ω
      rw [show vTheta t (interpolantState linearAlpha linearSigma xStar eps t ω) -
          pathVelocity linearAlphaDot linearSigmaDot xStar eps t ω = xStar ω - eps ω by
        simp only [vTheta, pathVelocity_def, linearAlphaDot_def, linearSigmaDot_def]
        module]
    rw [hconst]
    exact integrableOn_const measure_Ioc_lt_top.ne
  exact ⟨hx, he, hindep, vPredictionLoss_comp_condVelocity_le linearAlpha linearSigma
    linearAlphaDot linearSigmaDot 1 hm hV hv_meas hv_L2 hvStar hint_star hint_theta⟩

end VPredictionOptimality

end Papers.arxiv_2512_00684
