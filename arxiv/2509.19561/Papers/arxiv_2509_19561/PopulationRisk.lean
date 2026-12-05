module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561v2, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.AlgorithmDefs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population-Risk Stochastic Optimization Framework and Logistic / Quadratic Examples

Population-risk stochastic optimization model (`eq:minExpecobj`, `eq:poprisk`, `eq:assumpoprisk`,
`eq:assumlil`), differentiation under the integral sign yielding convexity and `L`-smoothness of
the expected objective with `L = ∫ l ∂μ₀ ≤ (∫ l² ∂μ₀)^(1/2)`, `L²` gradient moment propagation,
conditional second-moment bounds on bounded-iterate regimes, and the logistic-loss and
quadratic-loss examples on `EuclideanSpace ℝ (Fin n)` (including both a counterexample showing
that `E[‖φ‖⁴] < ∞` and `E[|y|²] < ∞` alone do not imply `E[‖∇F(0, ζ)‖²] < ∞` for quadratic loss,
and sharp repaired sufficiency theorems under either independence or `E[|y|⁴] < ∞`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».IsPopulationRiskProblem`,
  `Papers.«arxiv-2509.19561».HasPopRiskGradSecondMoment`: population-risk smoothness and second-
  moment predicates.
* `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.integrable_gradF`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.convexOn`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.hasLipschitzGrad`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.toConvexSmoothProblem`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.L_le_sqrt_sq`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.memLp_two_gradF`,
  `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.condExp_norm_sq_gradF_le`.
* `Papers.«arxiv-2509.19561».IsPopulationRiskProblem.condExp_norm_sq_gradF_le_of_stronglyMeasurable`
  (pointwise conditional second-moment bound for `StronglyMeasurable[m]` iterates).
* `Papers.«arxiv-2509.19561».logisticLoss`, `Papers.«arxiv-2509.19561».logisticLossGrad`,
  `Papers.«arxiv-2509.19561».logisticLoss_gradSecondMoment`,
  `Papers.«arxiv-2509.19561».logisticLoss_isPopulationRiskProblem`.
* `Papers.«arxiv-2509.19561».quadLoss`, `Papers.«arxiv-2509.19561».quadLossGrad`,
  `Papers.«arxiv-2509.19561».counterexample_quadLoss_assumlil_without_indep_or_L4`,
  `Papers.«arxiv-2509.19561».quadLoss_isPopulationRiskProblem_of_memLp_four`,
  `Papers.«arxiv-2509.19561».quadLoss_isPopulationRiskProblem_of_indep`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Elementary `L²` Cauchy--Schwarz Helpers -/

section L2Helpers
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

private lemma integrable_sq_of_memLp_two_pr {U : α → ℝ} (hU : MemLp U 2 ν) :
    Integrable (fun a ↦ U a ^ 2) ν := by
  simpa only [Real.norm_eq_abs, sq_abs] using hU.integrable_norm_pow two_ne_zero

private lemma integrable_mul_of_memLp_two_pr {U V : α → ℝ} (hU : MemLp U 2 ν) (hV : MemLp V 2 ν) :
    Integrable (fun a ↦ U a * V a) ν := by
  have hdom : Integrable (fun a ↦ (1 / 2 : ℝ) * (U a ^ 2 + V a ^ 2)) ν :=
    ((integrable_sq_of_memLp_two_pr hU).add (integrable_sq_of_memLp_two_pr hV)).const_mul _
  refine hdom.mono' (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) (ae_of_all ν fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|U a| - |V a|), sq_abs (U a), sq_abs (V a)]

private lemma integral_mul_le_sqrt_mul_sqrt_pr {U V : α → ℝ} (hU : MemLp U 2 ν)
    (hV : MemLp V 2 ν) :
    ∫ a, U a * V a ∂ν ≤ √(∫ a, U a ^ 2 ∂ν) * √(∫ a, V a ^ 2 ∂ν) := by
  have hU2 := integrable_sq_of_memLp_two_pr hU
  have hV2 := integrable_sq_of_memLp_two_pr hV
  have hUV := integrable_mul_of_memLp_two_pr hU hV
  let A : ℝ := √(∫ a, U a ^ 2 ∂ν)
  let B : ℝ := √(∫ a, V a ^ 2 ∂ν)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∫ a, U a ^ 2 ∂ν := Real.sq_sqrt (integral_nonneg fun a ↦ sq_nonneg (U a))
  have hB_sq : B ^ 2 = ∫ a, V a ^ 2 ∂ν := Real.sq_sqrt (integral_nonneg fun a ↦ sq_nonneg (V a))
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have hU0 : (fun a ↦ U a ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun a ↦ sq_nonneg (U a)) hU2).1
        (by linarith [hA_sq, sq_eq_zero_iff.2 hA_eq.symm])
    have hUV0 : (fun a ↦ U a * V a) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU0] with a ha; rw [sq_eq_zero_iff.1 ha, zero_mul]
    rw [integral_congr_ae hUV0, integral_zero]; exact mul_nonneg hA0 hB0
  · rcases hB0.eq_or_lt with hB_eq | hB_pos
    · have hV0 : (fun a ↦ V a ^ 2) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun a ↦ sq_nonneg (V a)) hV2).1
          (by linarith [hB_sq, sq_eq_zero_iff.2 hB_eq.symm])
      have hUV0 : (fun a ↦ U a * V a) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hV0] with a ha; rw [sq_eq_zero_iff.1 ha, mul_zero]
      rw [integral_congr_ae hUV0, integral_zero]; exact mul_nonneg hA0 hB0
    · have hmono : ∫ a, (2 * A * B) * (U a * V a) ∂ν ≤
          ∫ a, (B ^ 2 * U a ^ 2 + A ^ 2 * V a ^ 2) ∂ν :=
        integral_mono (hUV.const_mul (2 * A * B))
          ((hU2.const_mul (B ^ 2)).add (hV2.const_mul (A ^ 2)))
          fun a ↦ by nlinarith [sq_nonneg (B * U a - A * V a)]
      rw [integral_const_mul, integral_add (hU2.const_mul _) (hV2.const_mul _),
        integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hmono
      exact le_of_mul_le_mul_left (by linarith : (2 * A * B) * ∫ a, U a * V a ∂ν ≤
        (2 * A * B) * (A * B)) (by positivity)

private lemma memLp_two_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E] {g : α → E}
    (hmeas : AEStronglyMeasurable g ν) (hint : Integrable (fun a ↦ ‖g a‖ ^ 2) ν) :
    MemLp g 2 ν := by
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 hint

end L2Helpers

/-! ### Population-Risk Stochastic Optimization Framework -/

section PopRiskGradSecondMoment
variable {H Ξ : Type*} [NormedAddCommGroup H] [MeasurableSpace Ξ]

/-- Finite second-moment assumption on the sample gradient at the origin,
`gradF 0 ∈ L²(μ₀; H)`. -/
def HasPopRiskGradSecondMoment (μ₀ : Measure Ξ) (gradF : H → Ξ → H) : Prop :=
  MemLp (fun ξ ↦ gradF 0 ξ) 2 μ₀

/-- Defining formula for `HasPopRiskGradSecondMoment`. -/
theorem hasPopRiskGradSecondMoment_def (μ₀ : Measure Ξ) (gradF : H → Ξ → H) :
    HasPopRiskGradSecondMoment μ₀ gradF = MemLp (fun ξ ↦ gradF 0 ξ) 2 μ₀ := by rfl

/-- Characterization of `HasPopRiskGradSecondMoment`. -/
@[simp, grind =] theorem hasPopRiskGradSecondMoment_iff {μ₀ : Measure Ξ} {gradF : H → Ξ → H} :
    HasPopRiskGradSecondMoment μ₀ gradF ↔ MemLp (fun ξ ↦ gradF 0 ξ) 2 μ₀ := by exact Iff.rfl

end PopRiskGradSecondMoment

section PopulationRiskFramework
variable {H Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ξ]

/-- Population-risk stochastic optimization model: `f(x) = ∫ F(x, ξ) ∂μ₀` and
`gradf(x) = ∫ gradF(x, ξ) ∂μ₀`, where each sample objective `F(·, ξ)` is convex with
`l(ξ)`-Lipschitz gradient `gradF(·, ξ)` and `l ∈ L²(μ₀)`. -/
structure IsPopulationRiskProblem (μ₀ : Measure Ξ) (F : H → Ξ → ℝ) (gradF : H → Ξ → H)
    (f : H → ℝ) (gradf : H → H) (l : Ξ → ℝ) : Prop where
  /-- Expected objective representation `f x = ∫ ξ, F x ξ ∂μ₀`. -/
  f_eq : ∀ x, f x = ∫ ξ, F x ξ ∂μ₀
  /-- Expected gradient representation `gradf x = ∫ ξ, gradF x ξ ∂μ₀`. -/
  gradf_eq : ∀ x, gradf x = ∫ ξ, gradF x ξ ∂μ₀
  /-- Sample objective integrability for every `x : H`. -/
  integrable_F : ∀ x, Integrable (fun ξ ↦ F x ξ) μ₀
  /-- Sample gradient integrability at the origin. -/
  integrable_gradF_zero : Integrable (fun ξ ↦ gradF 0 ξ) μ₀
  /-- Strong measurability of sample gradients for every `x : H`. -/
  aestronglyMeasurable_gradF : ∀ x, AEStronglyMeasurable (fun ξ ↦ gradF x ξ) μ₀
  /-- Pointwise differentiability with gradient `gradF x ξ` for each sample `ξ`. -/
  hasGradientAt : ∀ x ξ, HasGradientAt (fun z ↦ F z ξ) (gradF x ξ) x
  /-- Pointwise convexity of each sample loss `F(·, ξ)`. -/
  convex_F : ∀ ξ, ConvexOn ℝ Set.univ (fun z ↦ F z ξ)
  /-- Nonnegativity of the random Lipschitz modulus `l`. -/
  l_nonneg : ∀ ξ, 0 ≤ l ξ
  /-- Square-integrability `l ∈ L²(μ₀)` of the random Lipschitz modulus. -/
  memLp_l : MemLp l 2 μ₀
  /-- Pointwise `l(ξ)`-Lipschitz continuity of sample gradients `gradF(·, ξ)`. -/
  lip_gradF : ∀ x z ξ, ‖gradF x ξ - gradF z ξ‖ ≤ l ξ * ‖x - z‖

/-- Characterization of `IsPopulationRiskProblem` as a conjunction of its defining properties. -/
@[simp, grind =] theorem isPopulationRiskProblem_iff {μ₀ : Measure Ξ} {F : H → Ξ → ℝ}
    {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ} :
    IsPopulationRiskProblem μ₀ F gradF f gradf l ↔
      (∀ x, f x = ∫ ξ, F x ξ ∂μ₀) ∧
      (∀ x, gradf x = ∫ ξ, gradF x ξ ∂μ₀) ∧
      (∀ x, Integrable (fun ξ ↦ F x ξ) μ₀) ∧
      Integrable (fun ξ ↦ gradF 0 ξ) μ₀ ∧
      (∀ x, AEStronglyMeasurable (fun ξ ↦ gradF x ξ) μ₀) ∧
      (∀ x ξ, HasGradientAt (fun z ↦ F z ξ) (gradF x ξ) x) ∧
      (∀ ξ, ConvexOn ℝ Set.univ (fun z ↦ F z ξ)) ∧
      (∀ ξ, 0 ≤ l ξ) ∧
      MemLp l 2 μ₀ ∧
      (∀ x z ξ, ‖gradF x ξ - gradF z ξ‖ ≤ l ξ * ‖x - z‖) :=
  ⟨fun h ↦ ⟨h.f_eq, h.gradf_eq, h.integrable_F, h.integrable_gradF_zero,
      h.aestronglyMeasurable_gradF, h.hasGradientAt, h.convex_F, h.l_nonneg, h.memLp_l,
      h.lip_gradF⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

namespace IsPopulationRiskProblem
variable {μ₀ : Measure Ξ} {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H}
  {l : Ξ → ℝ}

/-- On a finite measure space, the square-integrable Lipschitz modulus `l` is integrable. -/
theorem integrable_l [IsFiniteMeasure μ₀] (h : IsPopulationRiskProblem μ₀ F gradF f gradf l) :
    Integrable l μ₀ :=
  memLp_one_iff_integrable.1 (h.memLp_l.mono_exponent one_le_two)

/-- On a finite measure space, `gradF x` is Bochner integrable for every `x : H`. -/
theorem integrable_gradF [IsFiniteMeasure μ₀] (h : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (x : H) : Integrable (fun ξ ↦ gradF x ξ) μ₀ := by
  have hdom : Integrable (fun ξ ↦ ‖gradF 0 ξ‖ + l ξ * ‖x‖) μ₀ :=
    h.integrable_gradF_zero.norm.add (h.integrable_l.mul_const ‖x‖)
  refine hdom.mono' (h.aestronglyMeasurable_gradF x) (ae_of_all μ₀ fun ξ ↦ ?_)
  calc ‖gradF x ξ‖ = ‖(gradF x ξ - gradF 0 ξ) + gradF 0 ξ‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradF x ξ - gradF 0 ξ‖ + ‖gradF 0 ξ‖ := norm_add_le _ _
    _ ≤ l ξ * ‖x‖ + ‖gradF 0 ξ‖ := by linarith [by simpa [sub_zero] using h.lip_gradF x 0 ξ]
    _ = ‖gradF 0 ξ‖ + l ξ * ‖x‖ := add_comm _ _

/-- The expected objective `f` is convex on `Set.univ`. -/
theorem convexOn (h : IsPopulationRiskProblem μ₀ F gradF f gradf l) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [h.f_eq, h.f_eq, h.f_eq]
  have hmono : ∫ ξ, F (a • x + b • y) ξ ∂μ₀ ≤ ∫ ξ, (a * F x ξ + b * F y ξ) ∂μ₀ :=
    integral_mono (h.integrable_F _)
      (((h.integrable_F x).const_mul a).add ((h.integrable_F y).const_mul b))
      fun ξ ↦ by simpa [smul_eq_mul] using (h.convex_F ξ).2 trivial trivial ha hb hab
  rw [integral_add ((h.integrable_F x).const_mul a) ((h.integrable_F y).const_mul b),
    integral_const_mul, integral_const_mul] at hmono
  simpa [smul_eq_mul] using hmono

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- On a finite measure space, the expected objective `f` has `L`-Lipschitz gradient `gradf` with
`L = ∫ ξ, l ξ ∂μ₀`, proved via differentiation under the integral sign. -/
theorem hasLipschitzGrad [IsFiniteMeasure μ₀] (h : IsPopulationRiskProblem μ₀ F gradF f gradf l) :
    TauCeti.HasLipschitzGrad (∫ ξ, l ξ ∂μ₀) f gradf := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨integral_nonneg h.l_nonneg, fun x₀ ↦ ?_, fun x z ↦ ?_⟩
  · let F' : H → Ξ → H →L[ℝ] ℝ := fun x ξ ↦ InnerProductSpace.toDual ℝ H (gradF x ξ)
    have hbound_int : Integrable (fun ξ ↦ ‖gradF 0 ξ‖ + l ξ * (‖x₀‖ + 1)) μ₀ :=
      h.integrable_gradF_zero.norm.add (h.integrable_l.mul_const _)
    have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (bound := fun ξ ↦ ‖gradF 0 ξ‖ + l ξ * (‖x₀‖ + 1)) (s := Metric.ball x₀ 1)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (h.integrable_F x).aestronglyMeasurable)
      (h.integrable_F x₀)
      ((InnerProductSpace.toDual ℝ H).continuous.comp_aestronglyMeasurable
        (h.aestronglyMeasurable_gradF x₀))
      (ae_of_all μ₀ fun ξ x hx ↦ ?_)
      hbound_int
      (ae_of_all μ₀ fun ξ x _ ↦ hasGradientAt_iff_hasFDerivAt.1 (h.hasGradientAt x ξ))
    · have hcomm : ∫ ξ, F' x₀ ξ ∂μ₀ = innerSL ℝ (gradf x₀) := by
        calc ∫ ξ, InnerProductSpace.toDual ℝ H (gradF x₀ ξ) ∂μ₀
            = InnerProductSpace.toDual ℝ H (∫ ξ, gradF x₀ ξ ∂μ₀) :=
              (InnerProductSpace.toDual ℝ H).toLinearIsometry.integral_comp_comm _
          _ = innerSL ℝ (gradf x₀) := by rw [← h.gradf_eq x₀, toDual_eq_innerSL]
      have hfeq : (fun x ↦ ∫ ξ, F x ξ ∂μ₀) = f := funext fun x ↦ (h.f_eq x).symm
      rw [hfeq, hcomm] at hfderiv
      exact hfderiv
    · have hxnorm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      calc ‖F' x ξ‖ = ‖gradF x ξ‖ := (InnerProductSpace.toDual ℝ H).norm_map _
        _ = ‖(gradF x ξ - gradF 0 ξ) + gradF 0 ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖gradF x ξ - gradF 0 ξ‖ + ‖gradF 0 ξ‖ := norm_add_le _ _
        _ ≤ l ξ * ‖x‖ + ‖gradF 0 ξ‖ := by
          linarith [by simpa [sub_zero] using h.lip_gradF x 0 ξ]
        _ ≤ ‖gradF 0 ξ‖ + l ξ * (‖x₀‖ + 1) := by
          have := mul_le_mul_of_nonneg_left hxnorm (h.l_nonneg ξ); linarith
  · rw [h.gradf_eq x, h.gradf_eq z, ← integral_sub (h.integrable_gradF x) (h.integrable_gradF z)]
    calc ‖∫ ξ, (gradF x ξ - gradF z ξ) ∂μ₀‖
        ≤ ∫ ξ, ‖gradF x ξ - gradF z ξ‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, l ξ * ‖x - z‖ ∂μ₀ :=
          integral_mono ((h.integrable_gradF x).sub (h.integrable_gradF z)).norm
            (h.integrable_l.mul_const _) fun ξ ↦ h.lip_gradF x z ξ
      _ = (∫ ξ, l ξ ∂μ₀) * ‖x - z‖ := integral_mul_const _ _

/-- Any population-risk problem with a nonempty global minimizer set defines a
`ConvexSmoothProblem` with Lipschitz constant `L = ∫ ξ, l ξ ∂μ₀`. -/
theorem toConvexSmoothProblem [IsFiniteMeasure μ₀]
    (h : IsPopulationRiskProblem μ₀ F gradF f gradf l) (hmin : (argminSet f).Nonempty) :
    ConvexSmoothProblem f gradf (∫ ξ, l ξ ∂μ₀) :=
  convexSmoothProblem_iff.2 ⟨h.convexOn, h.hasLipschitzGrad, hmin⟩

/-- On a probability space, `L = ∫ ξ, l ξ ∂μ₀ ≤ √(∫ ξ, l ξ ^ 2 ∂μ₀)` by Cauchy--Schwarz. -/
theorem L_le_sqrt_sq [IsProbabilityMeasure μ₀]
    (h : IsPopulationRiskProblem μ₀ F gradF f gradf l) :
    ∫ ξ, l ξ ∂μ₀ ≤ √(∫ ξ, l ξ ^ 2 ∂μ₀) := by
  simpa [one_mul, one_pow, integral_const, probReal_univ] using
    integral_mul_le_sqrt_mul_sqrt_pr (memLp_const (1 : ℝ)) h.memLp_l

/-- Under `HasPopRiskGradSecondMoment`, the sample gradient `gradF x` lies in `L²(μ₀; H)` for
every `x : H` and obeys the Minkowski bound
`√(∫ ‖gradF x‖² ∂μ₀) ≤ √(∫ ‖gradF 0‖² ∂μ₀) + ‖x‖ * √(∫ l² ∂μ₀)`. -/
theorem memLp_two_gradF (h : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) (x : H) :
    MemLp (fun ξ ↦ gradF x ξ) 2 μ₀ ∧
      √(∫ ξ, ‖gradF x ξ‖ ^ 2 ∂μ₀) ≤
        √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀) := by
  have h0_lp : MemLp (fun ξ ↦ gradF 0 ξ) 2 μ₀ := h0
  have hpt : ∀ ξ, ‖gradF x ξ‖ ≤ ‖gradF 0 ξ‖ + ‖x‖ * l ξ := fun ξ ↦ by
    calc ‖gradF x ξ‖ = ‖(gradF x ξ - gradF 0 ξ) + gradF 0 ξ‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradF x ξ - gradF 0 ξ‖ + ‖gradF 0 ξ‖ := norm_add_le _ _
      _ ≤ l ξ * ‖x‖ + ‖gradF 0 ξ‖ := by
        linarith [by simpa [sub_zero] using h.lip_gradF x 0 ξ]
      _ = ‖gradF 0 ξ‖ + ‖x‖ * l ξ := by ring
  have hx_lp : MemLp (fun ξ ↦ gradF x ξ) 2 μ₀ :=
    MemLp.mono' (h0_lp.norm.add (h.memLp_l.const_smul ‖x‖))
      (h.aestronglyMeasurable_gradF x) (ae_of_all μ₀ fun ξ ↦ by simpa [smul_eq_mul] using hpt ξ)
  refine ⟨hx_lp, ?_⟩
  let A : ℝ := √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
  let B : ℝ := √(∫ ξ, l ξ ^ 2 ∂μ₀)
  have hA_sq : A ^ 2 = ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ ξ, l ξ ^ 2 ∂μ₀ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have h0_sq : Integrable (fun ξ ↦ ‖gradF 0 ξ‖ ^ 2) μ₀ := h0_lp.integrable_norm_pow two_ne_zero
  have hl_sq : Integrable (fun ξ ↦ l ξ ^ 2) μ₀ := integrable_sq_of_memLp_two_pr h.memLp_l
  have hcross_int : Integrable (fun ξ ↦ ‖gradF 0 ξ‖ * l ξ) μ₀ :=
    integrable_mul_of_memLp_two_pr h0_lp.norm h.memLp_l
  have hcs : ∫ ξ, ‖gradF 0 ξ‖ * l ξ ∂μ₀ ≤ A * B := by
    simpa only [A, B, Real.norm_eq_abs, sq_abs] using
      integral_mul_le_sqrt_mul_sqrt_pr h0_lp.norm h.memLp_l
  have h12 : Integrable (fun ξ ↦ ‖gradF 0 ξ‖ ^ 2 + (2 * ‖x‖) * (‖gradF 0 ξ‖ * l ξ)) μ₀ :=
    h0_sq.add (hcross_int.const_mul (2 * ‖x‖))
  have hsq_le : ∫ ξ, ‖gradF x ξ‖ ^ 2 ∂μ₀ ≤ (A + ‖x‖ * B) ^ 2 := by
    have hmono : ∫ ξ, ‖gradF x ξ‖ ^ 2 ∂μ₀ ≤
        ∫ ξ, ((‖gradF 0 ξ‖ ^ 2 + (2 * ‖x‖) * (‖gradF 0 ξ‖ * l ξ)) + ‖x‖ ^ 2 * l ξ ^ 2) ∂μ₀ :=
      integral_mono (hx_lp.integrable_norm_pow two_ne_zero)
        (h12.add (hl_sq.const_mul (‖x‖ ^ 2)))
        fun ξ ↦ by
          have h1 := hpt ξ
          have h2 : 0 ≤ ‖gradF x ξ‖ := norm_nonneg _
          nlinarith
    rw [integral_add h12 (hl_sq.const_mul (‖x‖ ^ 2)),
      integral_add h0_sq (hcross_int.const_mul (2 * ‖x‖)),
      integral_const_mul, integral_const_mul] at hmono
    have h2x : 0 ≤ 2 * ‖x‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs h2x]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))))

private lemma condExp_mul_left_pr {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (c : ℝ) (g : Ω → ℝ) :
    μ[fun ω ↦ c * g ω | m] =ᵐ[μ] fun ω ↦ c * μ[g | m] ω := by
  have heq : (fun ω ↦ c * g ω) = c • g := funext fun ω ↦ (smul_eq_mul c (g ω)).symm
  rw [heq]; filter_upwards [condExp_smul (m := m) (μ := μ) c g] with ω hω
  simpa [smul_eq_mul] using hω

/-- Conditional second-moment bound for sample gradients at a uniformly bounded iterate `‖z ω‖ ≤ R`:
if `μ[‖gradF 0 (ζ)‖² | m] ≤ ∫ ‖gradF 0‖² ∂μ₀` and `μ[l(ζ)² | m] ≤ ∫ l² ∂μ₀` a.s., then
`μ[‖gradF (z) (ζ)‖² | m] ≤ (√(∫ ‖gradF 0‖² ∂μ₀) + R * √(∫ l² ∂μ₀))²` a.s. -/
theorem condExp_norm_sq_gradF_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (hm : m ≤ mΩ) {z : Ω → H} {ζ : Ω → Ξ} {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ ω, ‖z ω‖ ≤ R)
    (hg_lp : MemLp (fun ω ↦ gradF (z ω) (ζ ω)) 2 μ)
    (h0_int : Integrable (fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2) μ)
    (hl_int : Integrable (fun ω ↦ l (ζ ω) ^ 2) μ)
    (h0_ce : μ[fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce : μ[fun ω ↦ l (ζ ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀) :
    μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun _ ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + R * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 := by
  let A : ℝ := √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
  let B : ℝ := √(∫ ξ, l ξ ^ 2 ∂μ₀)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ ξ, l ξ ^ 2 ∂μ₀ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpt : ∀ ω, ‖gradF (z ω) (ζ ω)‖ ≤ ‖gradF 0 (ζ ω)‖ + R * l (ζ ω) := fun ω ↦ by
    calc ‖gradF (z ω) (ζ ω)‖
        = ‖(gradF (z ω) (ζ ω) - gradF 0 (ζ ω)) + gradF 0 (ζ ω)‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradF (z ω) (ζ ω) - gradF 0 (ζ ω)‖ + ‖gradF 0 (ζ ω)‖ := norm_add_le _ _
      _ ≤ l (ζ ω) * ‖z ω‖ + ‖gradF 0 (ζ ω)‖ := by
        linarith [by simpa [sub_zero] using hpop.lip_gradF (z ω) 0 (ζ ω)]
      _ ≤ ‖gradF 0 (ζ ω)‖ + R * l (ζ ω) := by
        have := mul_le_mul_of_nonneg_left (hz ω) (hpop.l_nonneg (ζ ω)); linarith
  have hg_int : Integrable (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) μ :=
    hg_lp.integrable_norm_pow two_ne_zero
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have h0_int0 : ∫ ω, ‖gradF 0 (ζ ω)‖ ^ 2 ∂μ ≤ 0 := by
      rw [← integral_condExp hm]
      calc ∫ ω, μ[fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2 | m] ω ∂μ
          ≤ ∫ _ : Ω, (∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) ∂μ :=
            integral_mono_ae integrable_condExp (integrable_const _) h0_ce
        _ = 0 := by rw [← hA_sq, ← hA_eq, zero_pow two_ne_zero, integral_zero]
    have h0_ae : (fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ ↦ sq_nonneg _) h0_int).1
        (le_antisymm h0_int0 (integral_nonneg fun _ ↦ sq_nonneg _))
    have hle : (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) ≤ᵐ[μ] fun ω ↦ R ^ 2 * l (ζ ω) ^ 2 := by
      filter_upwards [h0_ae] with ω hω
      have h0ω : ‖gradF 0 (ζ ω)‖ = 0 := sq_eq_zero_iff.1 hω
      have h1 : ‖gradF (z ω) (ζ ω)‖ ≤ R * l (ζ ω) := by linarith [hpt ω]
      have h2 : 0 ≤ ‖gradF (z ω) (ζ ω)‖ := norm_nonneg _
      nlinarith
    filter_upwards [condExp_mono hg_int (hl_int.const_mul (R ^ 2)) hle,
      condExp_mul_left_pr (m := m) (μ := μ) (R ^ 2) (fun ω ↦ l (ζ ω) ^ 2), hl_ce] with ω h1 h2 h3
    calc μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω
        ≤ R ^ 2 * μ[fun ω ↦ l (ζ ω) ^ 2 | m] ω := by linarith
      _ ≤ R ^ 2 * B ^ 2 := by rw [hB_sq]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
      _ = (A + R * B) ^ 2 := by rw [← hA_eq]; ring
  · rcases (mul_nonneg hR hB0).eq_or_lt with hRB_eq | hRB_pos
    · have hle : (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) ≤ᵐ[μ] fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2 := by
        rcases mul_eq_zero.1 hRB_eq.symm with hR0 | hB_eq
        · refine ae_of_all μ fun ω ↦ ?_
          have h1 : ‖gradF (z ω) (ζ ω)‖ ≤ ‖gradF 0 (ζ ω)‖ := by simpa [hR0] using hpt ω
          nlinarith [norm_nonneg (gradF (z ω) (ζ ω))]
        · have hl_int0 : ∫ ω, l (ζ ω) ^ 2 ∂μ ≤ 0 := by
            rw [← integral_condExp hm]
            calc ∫ ω, μ[fun ω ↦ l (ζ ω) ^ 2 | m] ω ∂μ
                ≤ ∫ _ : Ω, (∫ ξ, l ξ ^ 2 ∂μ₀) ∂μ :=
                  integral_mono_ae integrable_condExp (integrable_const _) hl_ce
              _ = 0 := by rw [← hB_sq, hB_eq, zero_pow two_ne_zero, integral_zero]
          have hl_ae : (fun ω ↦ l (ζ ω) ^ 2) =ᵐ[μ] 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ ↦ sq_nonneg _) hl_int).1
              (le_antisymm hl_int0 (integral_nonneg fun _ ↦ sq_nonneg _))
          filter_upwards [hl_ae] with ω hω
          have hl0 : l (ζ ω) = 0 := sq_eq_zero_iff.1 hω
          have h1 : ‖gradF (z ω) (ζ ω)‖ ≤ ‖gradF 0 (ζ ω)‖ := by simpa [hl0] using hpt ω
          nlinarith [norm_nonneg (gradF (z ω) (ζ ω))]
      filter_upwards [condExp_mono hg_int h0_int hle, h0_ce] with ω h1 h2
      calc μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω
          ≤ A ^ 2 := h1.trans (hA_sq ▸ h2)
        _ = (A + R * B) ^ 2 := by rw [← hRB_eq]; ring
    · have hR_ne : R ≠ 0 := left_ne_zero_of_mul hRB_pos.ne'
      have hB_ne : B ≠ 0 := right_ne_zero_of_mul hRB_pos.ne'
      have hA_ne : A ≠ 0 := hA_pos.ne'
      let c₁ : ℝ := 1 + R * B / A
      let c₂ : ℝ := (1 + A / (R * B)) * R ^ 2
      have hc₁ : 0 ≤ c₁ := by positivity
      have hc₂ : 0 ≤ c₂ := by positivity
      have hle : (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) ≤ᵐ[μ]
          fun ω ↦ c₁ * ‖gradF 0 (ζ ω)‖ ^ 2 + c₂ * l (ζ ω) ^ 2 := ae_of_all μ fun ω ↦ by
        have h1 : ‖gradF (z ω) (ζ ω)‖ ^ 2 ≤ (‖gradF 0 (ζ ω)‖ + R * l (ζ ω)) ^ 2 := by
          nlinarith [hpt ω, norm_nonneg (gradF (z ω) (ζ ω))]
        have h2 : (‖gradF 0 (ζ ω)‖ + R * l (ζ ω)) ^ 2 ≤
            c₁ * ‖gradF 0 (ζ ω)‖ ^ 2 + c₂ * l (ζ ω) ^ 2 := by
          have hsq : 0 ≤ (R * B * ‖gradF 0 (ζ ω)‖ - A * (R * l (ζ ω))) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (R * B * ‖gradF 0 (ζ ω)‖ - A * (R * l (ζ ω))) ^ 2 / (A * (R * B)) :=
            div_nonneg hsq (mul_pos hA_pos hRB_pos).le
          have hid : c₁ * ‖gradF 0 (ζ ω)‖ ^ 2 + c₂ * l (ζ ω) ^ 2 -
              (‖gradF 0 (ζ ω)‖ + R * l (ζ ω)) ^ 2 =
              (R * B * ‖gradF 0 (ζ ω)‖ - A * (R * l (ζ ω))) ^ 2 / (A * (R * B)) := by
            simp only [c₁, c₂]; field_simp [hA_ne, hR_ne, hB_ne]; ring
          linarith
        exact h1.trans h2
      have hmono := condExp_mono (m := m) hg_int
        ((h0_int.const_mul c₁).add (hl_int.const_mul c₂)) hle
      have hadd := condExp_add (m := m) (h0_int.const_mul c₁) (hl_int.const_mul c₂)
      have hsm1 := condExp_mul_left_pr (m := m) (μ := μ) c₁ (fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2)
      have hsm2 := condExp_mul_left_pr (m := m) (μ := μ) c₂ (fun ω ↦ l (ζ ω) ^ 2)
      filter_upwards [hmono, hadd, hsm1, hsm2, h0_ce, hl_ce] with ω hm1 ha hs1 hs2 h0w hlw
      have hstep : μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω ≤ c₁ * A ^ 2 + c₂ * B ^ 2 := by
        rw [hA_sq, hB_sq]
        have hle1 := mul_le_mul_of_nonneg_left h0w hc₁
        have hle2 := mul_le_mul_of_nonneg_left hlw hc₂
        have ha' : μ[(fun x ↦ c₁ * ‖gradF 0 (ζ x)‖ ^ 2) + (fun x ↦ c₂ * l (ζ x) ^ 2) | m] ω =
            μ[fun ω ↦ c₁ * ‖gradF 0 (ζ ω)‖ ^ 2 | m] ω + μ[fun ω ↦ c₂ * l (ζ ω) ^ 2 | m] ω := ha
        linarith
      have heq : c₁ * A ^ 2 + c₂ * B ^ 2 = (A + R * B) ^ 2 := by
        simp only [c₁, c₂]; field_simp [hA_ne, hR_ne, hB_ne]; ring
      linarith

/-- Pointwise conditional second-moment bound for sample gradients at an `m`-strongly measurable
iterate `z`: if `μ[‖gradF 0 (ζ)‖² | m] ≤ ∫ ‖gradF 0‖² ∂μ₀` and `μ[l(ζ)² | m] ≤ ∫ l² ∂μ₀` a.s.,
then `μ[‖gradF (z) (ζ)‖² | m] ≤ (√(∫ ‖gradF 0‖² ∂μ₀) + ‖z‖ * √(∫ l² ∂μ₀))²` a.s. -/
theorem condExp_norm_sq_gradF_le_of_stronglyMeasurable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (hm : m ≤ mΩ) {z : Ω → H} {ζ : Ω → Ξ} (hz_sm : StronglyMeasurable[m] z)
    (hg_lp : MemLp (fun ω ↦ gradF (z ω) (ζ ω)) 2 μ)
    (h0_lp : MemLp (fun ω ↦ gradF 0 (ζ ω)) 2 μ)
    (hl_int : Integrable (fun ω ↦ l (ζ ω) ^ 2) μ)
    (h0_ce : μ[fun ω ↦ ‖gradF 0 (ζ ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce : μ[fun ω ↦ l (ζ ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀) :
    μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖z ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 := by
  let A : ℝ := √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
  let B : ℝ := √(∫ ξ, l ξ ^ 2 ∂μ₀)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hq_ae : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂μ,
      ‖z ω‖ ≤ (q.1 : ℝ) →
        μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω ≤ (A + (q.1 : ℝ) * B) ^ 2 := by
    rintro ⟨q, hq⟩
    let S : Set Ω := {ω | ‖z ω‖ ≤ (q : ℝ)}
    have hS_m : MeasurableSet[m] S := hz_sm.norm.measurable measurableSet_Iic
    have hS_mΩ : MeasurableSet S := hm S hS_m
    let zq : Ω → H := fun ω ↦ if ω ∈ S then z ω else 0
    have hzq_le : ∀ ω, ‖zq ω‖ ≤ (q : ℝ) := fun ω ↦ by
      dsimp only [zq]
      split_ifs with hω
      · exact hω
      · rw [norm_zero]; exact Rat.cast_nonneg.2 hq
    have hzq_eq : (fun ω ↦ gradF (zq ω) (ζ ω)) =
        S.indicator (fun ω ↦ gradF (z ω) (ζ ω)) + Sᶜ.indicator (fun ω ↦ gradF 0 (ζ ω)) := by
      ext ω
      by_cases hω : ω ∈ S <;> simp [zq, hω]
    have hzq_lp : MemLp (fun ω ↦ gradF (zq ω) (ζ ω)) 2 μ := by
      rw [hzq_eq]
      exact (hg_lp.indicator hS_mΩ.nullMeasurableSet).add
        (h0_lp.indicator hS_mΩ.compl.nullMeasurableSet)
    have hce_zq := hpop.condExp_norm_sq_gradF_le hm (Rat.cast_nonneg.2 hq) hzq_le hzq_lp
      (h0_lp.integrable_norm_pow two_ne_zero) hl_int h0_ce hl_ce
    have hind_eq : S.indicator (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) =
        S.indicator (fun ω ↦ ‖gradF (zq ω) (ζ ω)‖ ^ 2) := by
      ext ω
      by_cases hω : ω ∈ S <;> simp [zq, hω]
    have hind1 := condExp_indicator (m := m) (hg_lp.integrable_norm_pow two_ne_zero) hS_m
    have hind2 := condExp_indicator (m := m) (hzq_lp.integrable_norm_pow two_ne_zero) hS_m
    filter_upwards [hind1, hind2, hce_zq] with ω h1 h2 h3 hω
    have hωS : ω ∈ S := hω
    have hce_eq : μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω =
        μ[fun ω ↦ ‖gradF (zq ω) (ζ ω)‖ ^ 2 | m] ω := by
      calc μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m] ω
          = S.indicator (μ[fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2 | m]) ω :=
            (indicator_of_mem hωS _).symm
        _ = μ[S.indicator (fun ω ↦ ‖gradF (z ω) (ζ ω)‖ ^ 2) | m] ω := h1.symm
        _ = μ[S.indicator (fun ω ↦ ‖gradF (zq ω) (ζ ω)‖ ^ 2) | m] ω := by rw [hind_eq]
        _ = S.indicator (μ[fun ω ↦ ‖gradF (zq ω) (ζ ω)‖ ^ 2 | m]) ω := h2
        _ = μ[fun ω ↦ ‖gradF (zq ω) (ζ ω)‖ ^ 2 | m] ω := indicator_of_mem hωS _
    exact hce_eq.symm ▸ h3
  filter_upwards [ae_all_iff.2 hq_ae] with ω hω
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := ‖z ω‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set M : ℝ := 2 * (A + r * B) * B + B ^ 2 + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := min 1 (ε / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM).1 (min_le_right _ _)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ_pos)
  have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.1 (hr0.trans hq_gt.le)
  have hq_bound := hω ⟨q, hq0⟩ hq_gt.le
  have hmono : (A + (q : ℝ) * B) ^ 2 ≤ (A + (r + δ) * B) ^ 2 := by
    have h1 : A + (q : ℝ) * B ≤ A + (r + δ) * B := by nlinarith [hq_lt.le, hB0]
    have h2 : 0 ≤ A + (q : ℝ) * B := by
      have : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.2 hq0
      positivity
    nlinarith
  have hdiff : (A + (r + δ) * B) ^ 2 ≤ (A + r * B) ^ 2 + δ * M := by
    have hsub : (A + (r + δ) * B) ^ 2 - (A + r * B) ^ 2 =
        δ * (2 * (A + r * B) * B + δ * B ^ 2) := by ring
    have hle_M : 2 * (A + r * B) * B + δ * B ^ 2 ≤ M := by
      have : δ * B ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg B, hδ_le1]
      dsimp only [M]
      linarith
    have := mul_le_mul_of_nonneg_left hle_M hδ_pos.le
    linarith
  exact hq_bound.trans (hmono.trans (hdiff.trans (by linarith)))

end IsPopulationRiskProblem
end PopulationRiskFramework

/-! ### Logistic Loss Example -/

section LogisticLossExample

/-- Sample logistic loss on `EuclideanSpace ℝ (Fin n)` for label `y : ℝ` and feature vector `φ`:
`F(x, (y, φ)) = y * log(1 + exp(-⟪x, φ⟫)) + (1 - y) * log(1 + exp(⟪x, φ⟫))`. -/
def logisticLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  y * Real.log (1 + Real.exp (-⟪x, φ⟫_ℝ)) + (1 - y) * Real.log (1 + Real.exp ⟪x, φ⟫_ℝ)

/-- Defining formula for `logisticLoss`. -/
theorem logisticLoss_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    logisticLoss x y φ =
      y * Real.log (1 + Real.exp (-⟪x, φ⟫_ℝ)) + (1 - y) * Real.log (1 + Real.exp ⟪x, φ⟫_ℝ) := by
  rfl

/-- Gradient of the sample logistic loss:
`∇F(x, (y, φ)) = ((-y + (1 - y) * exp ⟪x, φ⟫) / (1 + exp ⟪x, φ⟫)) • φ`. -/
def logisticLossGrad {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((-y + (1 - y) * Real.exp ⟪x, φ⟫_ℝ) / (1 + Real.exp ⟪x, φ⟫_ℝ)) • φ

/-- Defining formula for `logisticLossGrad`. -/
theorem logisticLossGrad_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    logisticLossGrad x y φ =
      ((-y + (1 - y) * Real.exp ⟪x, φ⟫_ℝ) / (1 + Real.exp ⟪x, φ⟫_ℝ)) • φ := by rfl

private lemma log_one_add_exp_neg (t : ℝ) :
    Real.log (1 + Real.exp (-t)) = -t + Real.log (1 + Real.exp t) := by
  have hpos1 : 0 < Real.exp (-t) := Real.exp_pos _
  have hpos2 : 0 < 1 + Real.exp t := by positivity
  have heq : 1 + Real.exp (-t) = Real.exp (-t) * (1 + Real.exp t) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
  rw [heq, Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]

/-- Simplified log-sum-exp identity `logisticLoss x y φ = log(1 + exp ⟪x, φ⟫) - y * ⟪x, φ⟫`. -/
theorem logisticLoss_eq_log_one_add_exp_sub {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    logisticLoss x y φ = Real.log (1 + Real.exp ⟪x, φ⟫_ℝ) - y * ⟪x, φ⟫_ℝ := by
  rw [logisticLoss_def, log_one_add_exp_neg]; ring

private lemma logisticScalar_hasDerivAt (y t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u) - y * u)
      ((-y + (1 - y) * Real.exp t) / (1 + Real.exp t)) t := by
  have hpos : (1 + Real.exp t : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t)) t := h1.log hpos
  have h3 : HasDerivAt (fun u : ℝ ↦ y * u) y t := by simpa using (hasDerivAt_id t).const_mul y
  convert h2.sub h3 using 1
  field_simp [hpos]; ring

private lemma logisticScalarDeriv_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have hpos : (1 + Real.exp t : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  convert (Real.hasDerivAt_exp t).div h1 hpos using 1
  field_simp [hpos]; ring

/-- Pointwise gradient of `logisticLoss`. -/
theorem hasGradientAt_logisticLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ logisticLoss z y φ) (logisticLossGrad x y φ) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun z ↦ logisticLoss z y φ) =
      (fun u : ℝ ↦ Real.log (1 + Real.exp u) - y * u) ∘ (fun z ↦ ⟪z, φ⟫_ℝ) :=
    funext fun z ↦ logisticLoss_eq_log_one_add_exp_sub z y φ
  rw [hfun]
  have hlin : HasFDerivAt (fun z ↦ ⟪z, φ⟫_ℝ) (innerSL ℝ φ) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, φ⟫_ℝ) = (innerSL ℝ φ : _ → ℝ) := by
      ext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact (innerSL ℝ φ).hasFDerivAt
  have hcomp := (logisticScalar_hasDerivAt y ⟪x, φ⟫_ℝ).comp_hasFDerivAt x hlin
  have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (logisticLossGrad x y φ) =
      ((-y + (1 - y) * Real.exp ⟪x, φ⟫_ℝ) / (1 + Real.exp ⟪x, φ⟫_ℝ)) • innerSL ℝ φ := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, logisticLossGrad_def, real_inner_smul_left,
      smul_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
  rw [hclm]
  exact hcomp

/-- Global convexity of `logisticLoss` on `EuclideanSpace ℝ (Fin n)` for every `y : ℝ` and `φ`. -/
theorem convexOn_logisticLoss {n : ℕ} (y : ℝ) (φ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun z ↦ logisticLoss z y φ) := by
  have hconv_scalar : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (1 + Real.exp u) - y * u) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t ↦ Real.exp t / (1 + Real.exp t) - y)
      (f'' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2) convex_univ
      (fun t _ ↦ (logisticScalar_hasDerivAt y t).continuousAt.continuousWithinAt)
      (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t _ ↦ by positivity)
    · convert (logisticScalar_hasDerivAt y t).hasDerivWithinAt using 1
      have hpos : (1 + Real.exp t : ℝ) ≠ 0 := by positivity
      rw [div_sub' hpos]; congr 1; ring
    · exact ((logisticScalarDeriv_hasDerivAt t).sub_const y).hasDerivWithinAt
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [logisticLoss_eq_log_one_add_exp_sub, smul_eq_mul]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simpa [smul_eq_mul] using hconv_scalar.2 (mem_univ ⟪x, φ⟫_ℝ) (mem_univ ⟪z, φ⟫_ℝ) ha hb hab

/-- Sharp Lipschitz gradient bound for `logisticLossGrad` with modulus `(1 / 4) * ‖φ‖ ^ 2`. -/
theorem norm_logisticLossGrad_sub_le {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    ‖logisticLossGrad x y φ - logisticLossGrad z y φ‖ ≤ (1 / 4 : ℝ) * ‖φ‖ ^ 2 * ‖x - z‖ := by
  have hlip_sig : LipschitzWith (1 / 4 : NNReal) (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (logisticScalarDeriv_hasDerivAt t).differentiableAt) fun t ↦ ?_
    rw [(logisticScalarDeriv_hasDerivAt t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_of_nonneg (by positivity)]
    push_cast
    have h4 : 4 * Real.exp t ≤ (1 + Real.exp t) ^ 2 := by nlinarith [sq_nonneg (1 - Real.exp t)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcoeff : ∀ t : ℝ,
      (-y + (1 - y) * Real.exp t) / (1 + Real.exp t) = Real.exp t / (1 + Real.exp t) - y := by
    intro t; have hpos : (1 + Real.exp t : ℝ) ≠ 0 := by positivity
    rw [div_sub' hpos]; congr 1; ring
  rw [logisticLossGrad_def, logisticLossGrad_def, ← sub_smul, norm_smul, Real.norm_eq_abs,
    hcoeff ⟪x, φ⟫_ℝ, hcoeff ⟪z, φ⟫_ℝ, sub_sub_sub_cancel_right]
  have h1 : |Real.exp ⟪x, φ⟫_ℝ / (1 + Real.exp ⟪x, φ⟫_ℝ) -
      Real.exp ⟪z, φ⟫_ℝ / (1 + Real.exp ⟪z, φ⟫_ℝ)| ≤ (1 / 4 : ℝ) * |⟪x, φ⟫_ℝ - ⟪z, φ⟫_ℝ| := by
    simpa [Real.dist_eq] using hlip_sig.dist_le_mul ⟪x, φ⟫_ℝ ⟪z, φ⟫_ℝ
  have h2 : |⟪x, φ⟫_ℝ - ⟪z, φ⟫_ℝ| ≤ ‖x - z‖ * ‖φ‖ := by
    rw [← inner_sub_left]; simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (x - z) φ
  have h3 : (1 / 4 : ℝ) * |⟪x, φ⟫_ℝ - ⟪z, φ⟫_ℝ| ≤ (1 / 4 : ℝ) * (‖x - z‖ * ‖φ‖) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  nlinarith [norm_nonneg φ]

/-- Uniform gradient norm bound `‖logisticLossGrad x y φ‖ ≤ ‖φ‖` for binary labels `y ∈ {0, 1}`. -/
theorem norm_logisticLossGrad_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {y : ℝ}
    (hy : y ∈ ({0, 1} : Set ℝ)) (φ : EuclideanSpace ℝ (Fin n)) :
    ‖logisticLossGrad x y φ‖ ≤ ‖φ‖ := by
  rw [logisticLossGrad_def, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < 1 + Real.exp ⟪x, φ⟫_ℝ := by positivity
  have hexp : 0 < Real.exp ⟪x, φ⟫_ℝ := Real.exp_pos _
  have habs : |(-y + (1 - y) * Real.exp ⟪x, φ⟫_ℝ) / (1 + Real.exp ⟪x, φ⟫_ℝ)| ≤ 1 := by
    rcases hy with rfl | rfl
    · rw [abs_of_nonneg (by positivity), div_le_one hpos]; linarith
    · rw [show (-1 + (1 - 1) * Real.exp ⟪x, φ⟫_ℝ) / (1 + Real.exp ⟪x, φ⟫_ℝ) =
        -(1 / (1 + Real.exp ⟪x, φ⟫_ℝ)) by ring, abs_neg, abs_of_nonneg (by positivity),
        div_le_one hpos]
      linarith
  nlinarith [norm_nonneg φ]

/-- Under `MemLp φ 2 μ₀` and `yb ∈ {0, 1}` a.s., the logistic-loss gradient satisfies
`HasPopRiskGradSecondMoment` and the uniform bound `E[‖∇F(x, ζ)‖²] ≤ E[‖φ‖²]` for all `x`. -/
theorem logisticLoss_gradSecondMoment {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {μ₀ : Measure Ξ}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 2 μ₀) (hy_meas : AEStronglyMeasurable yb μ₀)
    (hy_bin : ∀ᵐ ξ ∂μ₀, yb ξ ∈ ({0, 1} : Set ℝ)) :
    HasPopRiskGradSecondMoment μ₀ (fun x ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        MemLp (fun ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) 2 μ₀ ∧
          ∫ ξ, ‖logisticLossGrad x (yb ξ) (φ ξ)‖ ^ 2 ∂μ₀ ≤ ∫ ξ, ‖φ ξ‖ ^ 2 ∂μ₀ := by
  have hmeas_x : ∀ x : EuclideanSpace ℝ (Fin n),
      AEStronglyMeasurable (fun ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) μ₀ := fun x ↦ by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((-p.1 + (1 - p.1) * Real.exp ⟪x, p.2⟫_ℝ) / (1 + Real.exp ⟪x, p.2⟫_ℝ)) • p.2) := by
      have hinner : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪x, p.2⟫_ℝ) :=
        continuous_const.inner continuous_snd
      have hexp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Real.exp ⟪x, p.2⟫_ℝ) :=
        Real.continuous_exp.comp hinner
      have hnum : Continuous
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ -p.1 + (1 - p.1) * Real.exp ⟪x, p.2⟫_ℝ) :=
        continuous_fst.neg.add ((continuous_const.sub continuous_fst).mul hexp)
      have hden : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 1 + Real.exp ⟪x, p.2⟫_ℝ) :=
        continuous_const.add hexp
      exact (hnum.div hden fun p ↦ by positivity).smul continuous_snd
    simpa only [logisticLossGrad_def] using
      hcont.comp_aestronglyMeasurable (hy_meas.prodMk hφ.aestronglyMeasurable)
  have hall : ∀ x : EuclideanSpace ℝ (Fin n),
      MemLp (fun ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) 2 μ₀ ∧
        ∫ ξ, ‖logisticLossGrad x (yb ξ) (φ ξ)‖ ^ 2 ∂μ₀ ≤ ∫ ξ, ‖φ ξ‖ ^ 2 ∂μ₀ := fun x ↦ by
    have hlp : MemLp (fun ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) 2 μ₀ :=
      MemLp.mono' hφ.norm (hmeas_x x) (by
        filter_upwards [hy_bin] with ξ hξ; exact norm_logisticLossGrad_le x hξ (φ ξ))
    refine ⟨hlp, integral_mono_ae (hlp.integrable_norm_pow two_ne_zero)
      (hφ.integrable_norm_pow two_ne_zero) ?_⟩
    filter_upwards [hy_bin] with ξ hξ
    have h1 := norm_logisticLossGrad_le x hξ (φ ξ)
    nlinarith [norm_nonneg (logisticLossGrad x (yb ξ) (φ ξ))]
  exact ⟨(hall 0).1, hall⟩

/-- Under `MemLp φ 4 μ₀` and `yb ∈ {0, 1}` a.s. on a probability space, the logistic-loss model
satisfies both `IsPopulationRiskProblem` (with `l(ξ) = (1 / 4) * ‖φ(ξ)‖²`) and
`HasPopRiskGradSecondMoment`. -/
theorem logisticLoss_isPopulationRiskProblem {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy_meas : AEStronglyMeasurable yb μ₀)
    (hy_bin : ∀ᵐ ξ ∂μ₀, yb ξ ∈ ({0, 1} : Set ℝ)) :
    IsPopulationRiskProblem μ₀
      (fun x ξ ↦ logisticLoss x (yb ξ) (φ ξ))
      (fun x ξ ↦ logisticLossGrad x (yb ξ) (φ ξ))
      (fun x ↦ ∫ ξ, logisticLoss x (yb ξ) (φ ξ) ∂μ₀)
      (fun x ↦ ∫ ξ, logisticLossGrad x (yb ξ) (φ ξ) ∂μ₀)
      (fun ξ ↦ (1 / 4 : ℝ) * ‖φ ξ‖ ^ 2) ∧
      HasPopRiskGradSecondMoment μ₀ (fun x ξ ↦ logisticLossGrad x (yb ξ) (φ ξ)) := by
  have hφ2 : MemLp φ 2 μ₀ := hφ.mono_exponent (by norm_num)
  have hφ1 : Integrable (fun ξ ↦ ‖φ ξ‖) μ₀ :=
    memLp_one_iff_integrable.1 (hφ2.norm.mono_exponent one_le_two)
  obtain ⟨h0_lp, hall⟩ := logisticLoss_gradSecondMoment hφ2 hy_meas hy_bin
  have hl_lp : MemLp (fun ξ ↦ (1 / 4 : ℝ) * ‖φ ξ‖ ^ 2) 2 μ₀ := by
    have h4 : Integrable (fun ξ ↦ ‖φ ξ‖ ^ 4) μ₀ := hφ.integrable_norm_pow (by norm_num)
    refine memLp_two_of_integrable_norm_sq
      (aestronglyMeasurable_const.mul (hφ.aestronglyMeasurable.norm.pow 2)) ?_
    refine (h4.const_mul (1 / 16 : ℝ)).congr (ae_of_all μ₀ fun ξ ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (by positivity)]; ring
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ ?_,
    memLp_one_iff_integrable.1 (h0_lp.mono_exponent one_le_two),
    fun x ↦ (hall x).1.aestronglyMeasurable,
    fun x ξ ↦ hasGradientAt_logisticLoss x (yb ξ) (φ ξ),
    fun ξ ↦ convexOn_logisticLoss (yb ξ) (φ ξ),
    fun ξ ↦ by positivity, hl_lp,
    fun x z ξ ↦ norm_logisticLossGrad_sub_le x z (yb ξ) (φ ξ)⟩, h0_lp⟩
  have hmeasF : AEStronglyMeasurable (fun ξ ↦ logisticLoss x (yb ξ) (φ ξ)) μ₀ := by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Real.log (1 + Real.exp ⟪x, p.2⟫_ℝ) - p.1 * ⟪x, p.2⟫_ℝ) := by
      have hinner : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪x, p.2⟫_ℝ) :=
        continuous_const.inner continuous_snd
      have hlog : Continuous
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + Real.exp ⟪x, p.2⟫_ℝ)) :=
        (continuous_const.add (Real.continuous_exp.comp hinner)).log fun p ↦
          (by positivity : (0 : ℝ) < 1 + Real.exp ⟪x, p.2⟫_ℝ).ne'
      exact hlog.sub (continuous_fst.mul hinner)
    simpa only [logisticLoss_eq_log_one_add_exp_sub] using
      hcont.comp_aestronglyMeasurable (hy_meas.prodMk hφ.aestronglyMeasurable)
  have hdom : Integrable (fun ξ ↦ Real.log 2 + (2 * ‖x‖) * ‖φ ξ‖) μ₀ :=
    (integrable_const (Real.log 2)).add (hφ1.const_mul (2 * ‖x‖))
  refine hdom.mono' hmeasF ?_
  filter_upwards [hy_bin] with ξ hξ
  rw [logisticLoss_eq_log_one_add_exp_sub, Real.norm_eq_abs]
  set t := ⟪x, φ ξ⟫_ℝ
  have ht_le : |t| ≤ ‖x‖ * ‖φ ξ‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x (φ ξ)
  have hlog_nn : 0 ≤ Real.log (1 + Real.exp t) :=
    Real.log_nonneg (by linarith [Real.exp_pos t])
  have hlog_le : Real.log (1 + Real.exp t) ≤ Real.log 2 + |t| := by
    have h1 : 1 + Real.exp t ≤ 2 * Real.exp |t| := by
      have h1a : (1 : ℝ) ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
      have h1b : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self t)
      linarith
    calc Real.log (1 + Real.exp t) ≤ Real.log (2 * Real.exp |t|) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log 2 + |t| := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  have hy_abs : |yb ξ| ≤ 1 := by
    rcases hξ with h0 | h1
    · simp [h0]
    · rw [Set.mem_singleton_iff.1 h1]; norm_num
  have hyt : |yb ξ * t| ≤ ‖x‖ * ‖φ ξ‖ := by
    rw [abs_mul]
    calc |yb ξ| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hy_abs (abs_nonneg t)
      _ = |t| := one_mul _
      _ ≤ ‖x‖ * ‖φ ξ‖ := ht_le
  calc |Real.log (1 + Real.exp t) - yb ξ * t|
      ≤ |Real.log (1 + Real.exp t)| + |yb ξ * t| := abs_sub _ _
    _ = Real.log (1 + Real.exp t) + |yb ξ * t| := by rw [abs_of_nonneg hlog_nn]
    _ ≤ (Real.log 2 + ‖x‖ * ‖φ ξ‖) + ‖x‖ * ‖φ ξ‖ := by linarith
    _ = Real.log 2 + (2 * ‖x‖) * ‖φ ξ‖ := by ring

end LogisticLossExample

/-! ### Quadratic Loss Example, Counterexample, and Repaired Sharp Sufficiency -/

section QuadraticLossExample

/-- Sample quadratic loss on `EuclideanSpace ℝ (Fin n)` for response `y : ℝ` and feature `φ`:
`F(x, (y, φ)) = (1 / 2) * (y - ⟪x, φ⟫)²`. -/
def quadLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (y - ⟪x, φ⟫_ℝ) ^ 2

/-- Defining formula for `quadLoss`. -/
theorem quadLoss_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    quadLoss x y φ = (1 / 2 : ℝ) * (y - ⟪x, φ⟫_ℝ) ^ 2 := by rfl

/-- Gradient of the sample quadratic loss: `∇F(x, (y, φ)) = (⟪x, φ⟫ - y) • φ`. -/
def quadLossGrad {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (⟪x, φ⟫_ℝ - y) • φ

/-- Defining formula for `quadLossGrad`. -/
theorem quadLossGrad_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    quadLossGrad x y φ = (⟪x, φ⟫_ℝ - y) • φ := by rfl

/-- Value of `quadLossGrad` at the origin: `quadLossGrad 0 y φ = (-y) • φ`. -/
@[simp, grind =] theorem quadLossGrad_zero {n : ℕ} (y : ℝ) (φ : EuclideanSpace ℝ (Fin n)) :
    quadLossGrad 0 y φ = (-y) • φ := by simp [quadLossGrad_def]

/-- Pointwise gradient of `quadLoss`. -/
theorem hasGradientAt_quadLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ quadLoss z y φ) (quadLossGrad x y φ) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun z ↦ quadLoss z y φ) =
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (y - u) ^ 2) ∘ (fun z ↦ ⟪z, φ⟫_ℝ) := rfl
  rw [hfun]
  have hscalar : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (y - u) ^ 2) (⟪x, φ⟫_ℝ - y) ⟪x, φ⟫_ℝ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ y - u) (-1 : ℝ) ⟪x, φ⟫_ℝ := by
      simpa using (hasDerivAt_id ⟪x, φ⟫_ℝ).const_sub y
    have h2 : HasDerivAt (fun u : ℝ ↦ (y - u) ^ 2) (2 * (y - ⟪x, φ⟫_ℝ) * (-1)) ⟪x, φ⟫_ℝ := by
      have hpow : HasDerivAt (fun u : ℝ ↦ (y - u) ^ 2)
          (((2 : ℕ) : ℝ) * (y - ⟪x, φ⟫_ℝ) ^ (2 - 1) * (-1)) ⟪x, φ⟫_ℝ := h1.fun_pow 2
      convert hpow using 1; ring
    convert h2.const_mul (1 / 2 : ℝ) using 1; ring
  have hlin : HasFDerivAt (fun z ↦ ⟪z, φ⟫_ℝ) (innerSL ℝ φ) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, φ⟫_ℝ) = (innerSL ℝ φ : _ → ℝ) := by
      ext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact (innerSL ℝ φ).hasFDerivAt
  have hcomp := hscalar.comp_hasFDerivAt x hlin
  have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (quadLossGrad x y φ) =
      (⟪x, φ⟫_ℝ - y) • innerSL ℝ φ := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, quadLossGrad_def, real_inner_smul_left,
      smul_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
  rw [hclm]
  exact hcomp

/-- Global convexity of `quadLoss` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_quadLoss {n : ℕ} (y : ℝ) (φ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun z ↦ quadLoss z y φ) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [quadLoss_def, smul_eq_mul]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hid : y - (a * ⟪x, φ⟫_ℝ + b * ⟪z, φ⟫_ℝ) = a * (y - ⟪x, φ⟫_ℝ) + b * (y - ⟪z, φ⟫_ℝ) := by
    calc y - (a * ⟪x, φ⟫_ℝ + b * ⟪z, φ⟫_ℝ)
        = (a + b) * y - (a * ⟪x, φ⟫_ℝ + b * ⟪z, φ⟫_ℝ) := by rw [hab, one_mul]
      _ = a * (y - ⟪x, φ⟫_ℝ) + b * (y - ⟪z, φ⟫_ℝ) := by ring
  rw [hid]
  nlinarith [mul_nonneg ha hb, sq_nonneg ((y - ⟪x, φ⟫_ℝ) - (y - ⟪z, φ⟫_ℝ))]

/-- Lipschitz gradient bound for `quadLossGrad` with modulus `‖φ‖ ^ 2`. -/
theorem norm_quadLossGrad_sub_le {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (φ : EuclideanSpace ℝ (Fin n)) :
    ‖quadLossGrad x y φ - quadLossGrad z y φ‖ ≤ ‖φ‖ ^ 2 * ‖x - z‖ := by
  rw [quadLossGrad_def, quadLossGrad_def, ← sub_smul, sub_sub_sub_cancel_right, ← inner_sub_left,
    norm_smul, Real.norm_eq_abs]
  have hcs : |⟪x - z, φ⟫_ℝ| ≤ ‖x - z‖ * ‖φ‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (x - z) φ
  nlinarith [norm_nonneg φ]

private lemma quadLoss_isPopulationRiskProblem_of_grad0 {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy2 : MemLp yb 2 μ₀)
    (h0_int : Integrable (fun ξ ↦ quadLossGrad 0 (yb ξ) (φ ξ)) μ₀) :
    IsPopulationRiskProblem μ₀
      (fun x ξ ↦ quadLoss x (yb ξ) (φ ξ))
      (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ))
      (fun x ↦ ∫ ξ, quadLoss x (yb ξ) (φ ξ) ∂μ₀)
      (fun x ↦ ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)
      (fun ξ ↦ ‖φ ξ‖ ^ 2) := by
  have hφ2 : MemLp φ 2 μ₀ := hφ.mono_exponent (by norm_num)
  have hl_lp : MemLp (fun ξ ↦ ‖φ ξ‖ ^ 2) 2 μ₀ := by
    refine memLp_two_of_integrable_norm_sq (hφ.aestronglyMeasurable.norm.pow 2) ?_
    refine (hφ.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (ae_of_all μ₀ fun ξ ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ ?_, h0_int, fun x ↦ ?_,
    fun x ξ ↦ hasGradientAt_quadLoss x (yb ξ) (φ ξ),
    fun ξ ↦ convexOn_quadLoss (yb ξ) (φ ξ),
    fun _ ↦ sq_nonneg _, hl_lp,
    fun x z ξ ↦ norm_quadLossGrad_sub_le x z (yb ξ) (φ ξ)⟩
  · have hmeasF : AEStronglyMeasurable (fun ξ ↦ quadLoss x (yb ξ) (φ ξ)) μ₀ := by
      have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * (p.1 - ⟪x, p.2⟫_ℝ) ^ 2) :=
        continuous_const.mul ((continuous_fst.sub (continuous_const.inner continuous_snd)).pow 2)
      simpa only [quadLoss_def] using
        hcont.comp_aestronglyMeasurable (hy2.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)
    have hdom : Integrable (fun ξ ↦ yb ξ ^ 2 + ‖x‖ ^ 2 * ‖φ ξ‖ ^ 2) μ₀ :=
      (integrable_sq_of_memLp_two_pr hy2).add
        ((hφ2.integrable_norm_pow two_ne_zero).const_mul (‖x‖ ^ 2))
    refine hdom.mono' hmeasF (ae_of_all μ₀ fun ξ ↦ ?_)
    rw [quadLoss_def, Real.norm_of_nonneg (by positivity)]
    have hcs : |⟪x, φ ξ⟫_ℝ| ≤ ‖x‖ * ‖φ ξ‖ := by
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x (φ ξ)
    have hsq : ⟪x, φ ξ⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖φ ξ‖ ^ 2 := by
      nlinarith [sq_abs ⟪x, φ ξ⟫_ℝ, abs_nonneg ⟪x, φ ξ⟫_ℝ]
    nlinarith [sq_nonneg (yb ξ + ⟪x, φ ξ⟫_ℝ)]
  · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (⟪x, p.2⟫_ℝ - p.1) • p.2) :=
      ((continuous_const.inner continuous_snd).sub continuous_fst).smul continuous_snd
    simpa only [quadLossGrad_def] using
      hcont.comp_aestronglyMeasurable (hy2.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)

/-- Repaired sufficiency for quadratic loss under fourth-moment responses:
`MemLp φ 4 μ₀` and `MemLp yb 4 μ₀` imply both `IsPopulationRiskProblem` (with `l(ξ) = ‖φ(ξ)‖²`)
and `HasPopRiskGradSecondMoment`. -/
theorem quadLoss_isPopulationRiskProblem_of_memLp_four {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 4 μ₀) :
    IsPopulationRiskProblem μ₀
      (fun x ξ ↦ quadLoss x (yb ξ) (φ ξ))
      (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ))
      (fun x ↦ ∫ ξ, quadLoss x (yb ξ) (φ ξ) ∂μ₀)
      (fun x ↦ ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)
      (fun ξ ↦ ‖φ ξ‖ ^ 2) ∧
      HasPopRiskGradSecondMoment μ₀ (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ)) := by
  have hy2 : MemLp yb 2 μ₀ := hy.mono_exponent (by norm_num)
  have h0_meas : AEStronglyMeasurable (fun ξ ↦ quadLossGrad 0 (yb ξ) (φ ξ)) μ₀ := by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (-p.1) • p.2) :=
      continuous_fst.neg.smul continuous_snd
    simpa only [quadLossGrad_zero] using
      hcont.comp_aestronglyMeasurable (hy.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)
  have h0_sq_int : Integrable (fun ξ ↦ ‖quadLossGrad 0 (yb ξ) (φ ξ)‖ ^ 2) μ₀ := by
    have hdom : Integrable (fun ξ ↦ (1 / 2 : ℝ) * (‖yb ξ‖ ^ 4 + ‖φ ξ‖ ^ 4)) μ₀ :=
      ((hy.integrable_norm_pow (by norm_num)).add
        (hφ.integrable_norm_pow (by norm_num))).const_mul _
    refine hdom.mono' (h0_meas.norm.pow 2) (ae_of_all μ₀ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), quadLossGrad_zero, norm_smul, norm_neg, mul_pow]
    nlinarith [sq_nonneg (‖yb ξ‖ ^ 2 - ‖φ ξ‖ ^ 2)]
  have h0_lp : MemLp (fun ξ ↦ quadLossGrad 0 (yb ξ) (φ ξ)) 2 μ₀ :=
    memLp_two_of_integrable_norm_sq h0_meas h0_sq_int
  exact ⟨quadLoss_isPopulationRiskProblem_of_grad0 hφ hy2
      (memLp_one_iff_integrable.1 (h0_lp.mono_exponent one_le_two)), h0_lp⟩

/-- Repaired sufficiency for quadratic loss under feature-response independence:
`MemLp φ 4 μ₀`, `MemLp yb 2 μ₀`, and `IndepFun φ yb μ₀` imply both `IsPopulationRiskProblem`
(with `l(ξ) = ‖φ(ξ)‖²`) and `HasPopRiskGradSecondMoment`. -/
theorem quadLoss_isPopulationRiskProblem_of_indep {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 2 μ₀) (hindep : IndepFun φ yb μ₀) :
    IsPopulationRiskProblem μ₀
      (fun x ξ ↦ quadLoss x (yb ξ) (φ ξ))
      (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ))
      (fun x ↦ ∫ ξ, quadLoss x (yb ξ) (φ ξ) ∂μ₀)
      (fun x ↦ ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)
      (fun ξ ↦ ‖φ ξ‖ ^ 2) ∧
      HasPopRiskGradSecondMoment μ₀ (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ)) := by
  have hφ2 : MemLp φ 2 μ₀ := hφ.mono_exponent (by norm_num)
  have h0_meas : AEStronglyMeasurable (fun ξ ↦ quadLossGrad 0 (yb ξ) (φ ξ)) μ₀ := by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (-p.1) • p.2) :=
      continuous_fst.neg.smul continuous_snd
    simpa only [quadLossGrad_zero] using
      hcont.comp_aestronglyMeasurable (hy.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)
  have hindep_sq : IndepFun (fun ξ ↦ ‖φ ξ‖ ^ 2) (fun ξ ↦ ‖yb ξ‖ ^ 2) μ₀ :=
    hindep.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hprod_int : Integrable (fun ξ ↦ ‖φ ξ‖ ^ 2 * ‖yb ξ‖ ^ 2) μ₀ :=
    hindep_sq.integrable_mul (hφ2.integrable_norm_pow two_ne_zero)
      (hy.integrable_norm_pow two_ne_zero)
  have h0_sq_int : Integrable (fun ξ ↦ ‖quadLossGrad 0 (yb ξ) (φ ξ)‖ ^ 2) μ₀ :=
    hprod_int.congr (ae_of_all μ₀ fun ξ ↦ by
      dsimp only; rw [quadLossGrad_zero, norm_smul, norm_neg, mul_pow, mul_comm])
  have h0_lp : MemLp (fun ξ ↦ quadLossGrad 0 (yb ξ) (φ ξ)) 2 μ₀ :=
    memLp_two_of_integrable_norm_sq h0_meas h0_sq_int
  exact ⟨quadLoss_isPopulationRiskProblem_of_grad0 hφ hy
      (memLp_one_iff_integrable.1 (h0_lp.mono_exponent one_le_two)), h0_lp⟩

private def geomProbMeasure : Measure ℕ :=
  Measure.sum (fun k : ℕ ↦ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) • Measure.dirac k)

private lemma geomProbMeasure_isProbability : IsProbabilityMeasure geomProbMeasure := by
  refine ⟨?_⟩
  rw [geomProbMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hsum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h1 := h0.mul_left (1 / 2 : ℝ)
    convert h1 using 1
    · ext k; ring
    · norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma integrable_geomProbMeasure_of_summable {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → E} (hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖g k‖)) :
    Integrable g geomProbMeasure := by
  refine ⟨continuous_of_discreteTopology.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, geomProbMeasure, lintegral_sum_measure]
  have hterm : ∀ k : ℕ, ∫⁻ a, ‖g a‖ₑ ∂(ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac k) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * ‖g k‖) := fun k ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ofReal_norm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
  exact ENNReal.ofReal_lt_top

/-- Counterexample refuting the unqualified sufficiency claim for quadratic loss:
there exist a probability measure `μ₀` on `ℕ`, features `φ : ℕ → EuclideanSpace ℝ (Fin 1)`, and
responses `yb : ℕ → ℝ` that satisfy `IsPopulationRiskProblem` (with `l(ξ) = ‖φ(ξ)‖²`),
`MemLp φ 4 μ₀`, and `MemLp yb 2 μ₀`, yet violate `HasPopRiskGradSecondMoment` (and even
`Integrable (fun ξ ↦ ‖quadLossGrad 0 (yb ξ) (φ ξ)‖ ^ 2) μ₀`). -/
theorem counterexample_quadLoss_assumlil_without_indep_or_L4 :
    ∃ (μ₀ : Measure ℕ) (_ : IsProbabilityMeasure μ₀)
      (φ : ℕ → EuclideanSpace ℝ (Fin 1)) (yb : ℕ → ℝ),
      IsPopulationRiskProblem μ₀
        (fun x ξ ↦ quadLoss x (yb ξ) (φ ξ))
        (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ))
        (fun x ↦ ∫ ξ, quadLoss x (yb ξ) (φ ξ) ∂μ₀)
        (fun x ↦ ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)
        (fun ξ ↦ ‖φ ξ‖ ^ 2) ∧
      MemLp φ 4 μ₀ ∧
      MemLp yb 2 μ₀ ∧
      ¬ HasPopRiskGradSecondMoment μ₀ (fun x ξ ↦ quadLossGrad x (yb ξ) (φ ξ)) ∧
      ¬ Integrable (fun ξ ↦ ‖quadLossGrad 0 (yb ξ) (φ ξ)‖ ^ 2) μ₀ := by
  let _ : IsProbabilityMeasure geomProbMeasure := geomProbMeasure_isProbability
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let φ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((7 / 6 : ℝ) ^ k) • e₀
  let yb : ℕ → ℝ := fun k ↦ (5 / 4 : ℝ) ^ k
  have hφ_norm : ∀ k : ℕ, ‖φ k‖ = (7 / 6 : ℝ) ^ k := fun k ↦ by
    simp [φ, norm_smul, he₀]
  have hφ4 : MemLp φ 4 geomProbMeasure := by
    have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖φ k‖ ^ 4) := by
      have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((2401 / 2592 : ℝ) ^ k)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.congr fun k ↦ ?_
      rw [hφ_norm k, pow_succ', pow_right_comm, mul_assoc, ← mul_pow]; norm_num
    have hlt : ∫⁻ a, ‖φ a‖ₑ ^ (4 : ℝ) ∂geomProbMeasure < ⊤ := by
      rw [geomProbMeasure, lintegral_sum_measure]
      have hterm : ∀ k : ℕ,
          ∫⁻ a, ‖φ a‖ₑ ^ (4 : ℝ) ∂(ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac k) =
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * ‖φ k‖ ^ 4) := fun k ↦ by
        rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ENNReal.rpow_ofNat]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      continuous_of_discreteTopology.aestronglyMeasurable).2
        (by simpa only [ENNReal.toReal_ofNat] using hlt)
  have hy2 : MemLp yb 2 geomProbMeasure := by
    refine memLp_two_of_integrable_norm_sq continuous_of_discreteTopology.aestronglyMeasurable ?_
    refine integrable_geomProbMeasure_of_summable ?_
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((25 / 32 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    change (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) * ((5 / 4 : ℝ) ^ k) ^ 2
    rw [pow_succ', pow_right_comm, mul_assoc, ← mul_pow]; norm_num
  have h0_int : Integrable (fun k ↦ quadLossGrad 0 (yb k) (φ k)) geomProbMeasure := by
    refine integrable_geomProbMeasure_of_summable ?_
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((35 / 48 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun k ↦ ?_
    rw [quadLossGrad_zero, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hφ_norm k]
    change (1 / 2 : ℝ) * (35 / 48 : ℝ) ^ k =
      (1 / 2 : ℝ) ^ (k + 1) * ((5 / 4 : ℝ) ^ k * (7 / 6 : ℝ) ^ k)
    rw [pow_succ', ← mul_pow, mul_assoc, ← mul_pow]; norm_num
  have hnot_int : ¬ Integrable (fun k ↦ ‖quadLossGrad 0 (yb k) (φ k)‖ ^ 2) geomProbMeasure := by
    intro hint
    have hfin := hint.2
    rw [hasFiniteIntegral_iff_eNorm, geomProbMeasure, lintegral_sum_measure] at hfin
    have hlb : ∀ k : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ≤
        ∫⁻ a, ‖‖quadLossGrad 0 (yb a) (φ a)‖ ^ 2‖ₑ ∂
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac k) := fun k ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
        ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), quadLossGrad_zero, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity), hφ_norm k]
      have hge1 : (1 : ℝ) ≤ (1225 / 1152 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have heq : (1 / 2 : ℝ) ^ (k + 1) * ((5 / 4 : ℝ) ^ k * (7 / 6 : ℝ) ^ k) ^ 2 =
          (1 / 2 : ℝ) * (1225 / 1152 : ℝ) ^ k := by
        rw [pow_succ', ← mul_pow, pow_right_comm, mul_assoc, ← mul_pow]
        norm_num
      linarith
    have htop : (⊤ : ℝ≥0∞) ≤ ∑' k : ℕ,
        ∫⁻ a, ‖‖quadLossGrad 0 (yb a) (φ a)‖ ^ 2‖ₑ ∂
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac k) := by
      calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 2 : ℝ) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
        _ ≤ _ := tsum_le_tsum hlb
    exact (not_lt_of_ge htop) hfin
  refine ⟨geomProbMeasure, geomProbMeasure_isProbability, φ, yb,
    quadLoss_isPopulationRiskProblem_of_grad0 hφ4 hy2 h0_int, hφ4, hy2, ?_, hnot_int⟩
  intro hmem
  exact hnot_int (hmem.integrable_norm_pow two_ne_zero)

end QuadraticLossExample

end Papers.arxiv_2509_19561

end
