module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.StochasticRates

import Papers.arxiv_2509_19561.DeterministicVelocity
import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Velocity Bounds, Fast Expectation Rates, and Master S-IGAHD Convergence

Constant-step discrete velocity boundedness in root-mean-square and expectation, weighted
velocity square-summability and almost-sure vanishing, fast $o(1 / k^2)$ objective and $o(1 / k)$
velocity expectation rates, conditional Borel--Cantelli gradient-norm vanishing under
`StochVarSummable`, and master convergence guarantees for the Stochastic Inertial Gradient
Algorithm with Hessian Driven Damping (S-IGAHD) over canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».ae_tendsto_zero_of_ae_summable_condExp`: elementary conditional
  Borel--Cantelli convergence from almost-sure summability of nonnegative conditional expectations.
* `Papers.«arxiv-2509.19561».StochL2RootSummable`,
  `Papers.«arxiv-2509.19561».stochL2RootSummable_iff_summable`,
  `Papers.«arxiv-2509.19561».StochL2RootSummable.toStochL2VarSummable_of_const_step`,
  `Papers.«arxiv-2509.19561».StochL2RootSummable.toStochVarSummable_of_const_step`.
* `Papers.«arxiv-2509.19561».stoch_vel_exp_norm_bdd`,
  `Papers.«arxiv-2509.19561».stoch_vel_sq_exp_summable_and_ae_zero`,
  `Papers.«arxiv-2509.19561».stoch_fast_exp_rates`.
* `Papers.«arxiv-2509.19561».stoch_grad_ae_o_of_varSummable`,
  `Papers.«arxiv-2509.19561».stoch_grad_ae_o_of_step_bddBelow_of_varSummable`: almost-sure
  weighted gradient-norm vanishing and `o(1 / (s_k k²))` decay at `y_k` and `x_k` under
  `StochVarSummable` alone (`thm:conv_sto` (ii), `eq:as_grads_o`).
* `Papers.«arxiv-2509.19561».stoch_igahd_convergence`,
  `Papers.«arxiv-2509.19561».stoch_igahd_const_step_convergence`,
  `Papers.«arxiv-2509.19561».supercriticalQuadStochIGAHD`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace

/-! ### `L²(μ)` Root-Mean-Square Summability Hypothesis and Variance Bridges -/

section RootMeanSquareNoise

/-- Global `L²(μ)` root-mean-square `ℓ¹₊` summability for the stochastic gradient residuals
`(Mx, MxPrev, My)`, requiring `(k ↦ k * √(∫ ‖M k‖² ∂μ)) ∈ ℓ¹₊` for each residual sequence. -/
def StochL2RootSummable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H) : Prop :=
  InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ)) ∧
    InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ)) ∧
    InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ))

/-- Defining formula for `StochL2RootSummable`. -/
theorem stochL2RootSummable_def {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H) :
    StochL2RootSummable μ Mx MxPrev My =
      (InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ)) ∧
        InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ)) ∧
        InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ))) := by rfl

/-- Characterization of `StochL2RootSummable`. -/
@[simp, grind =] theorem stochL2RootSummable_iff {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure[mΩ] Ω} {Mx MxPrev My : ℕ → Ω → H} :
    StochL2RootSummable μ Mx MxPrev My ↔
      InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ)) ∧
        InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ)) ∧
        InDetEllPPlus 1 (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ)) := by exact Iff.rfl

/-- Equivalence of `StochL2RootSummable` with direct `Summable` conditions on the weighted
root-mean-square error sequences `k * √(∫ ‖M k‖² ∂μ)`. -/
theorem stochL2RootSummable_iff_summable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {μ : Measure[mΩ] Ω} {Mx MxPrev My : ℕ → Ω → H} :
    StochL2RootSummable μ Mx MxPrev My ↔
      Summable (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ)) := by
  simp only [stochL2RootSummable_iff, inDetEllPPlus_iff, Real.rpow_one, zero_lt_one, true_and]
  have hnn (M : ℕ → Ω → H) (k : ℕ) : 0 ≤ (k : ℝ) * √(∫ ω, ‖M k ω‖ ^ 2 ∂μ) :=
    mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hnn Mx, h1⟩, ⟨hnn MxPrev, h2⟩, ⟨hnn My, h3⟩⟩⟩

/-- Under a constant step-size schedule `∀ k, s k = s₀`, `StochL2RootSummable` implies
`StochL2VarSummable`. -/
theorem StochL2RootSummable.toStochL2VarSummable_of_const_step {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] {μ : Measure[mΩ] Ω}
    {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} {s₀ : ℝ}
    (hroot : StochL2RootSummable μ Mx MxPrev My) (hs_const : ∀ k, s k = s₀) :
    StochL2VarSummable μ Mx MxPrev My s := by
  rcases stochL2RootSummable_iff_summable.1 hroot with ⟨hMx, hMxPrev, hMy⟩
  have hsq (M : ℕ → Ω → H) (hM : Summable (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖M k ω‖ ^ 2 ∂μ))) :
      Summable (fun k : ℕ ↦ (s₀ * (k : ℝ)) ^ 2 * ∫ ω, ‖M k ω‖ ^ 2 ∂μ) :=
    ((summable_sq_of_nonneg_of_summable
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)) hM).mul_left
      (s₀ ^ 2)).congr fun k ↦ by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg ‖M k ω‖)]; ring
  exact stochL2VarSummable_iff.2 ⟨(hsq Mx hMx).congr fun k ↦ by rw [hs_const k],
    (hsq MxPrev hMxPrev).congr fun k ↦ by rw [hs_const (k - 1)],
    (hsq My hMy).congr fun k ↦ by rw [hs_const k]⟩

/-- Under a nonnegative constant step-size schedule `∀ k, s k = s₀` on a finite measure space,
`StochL2RootSummable` implies adapted conditional-variance summability `StochVarSummable`. -/
theorem StochL2RootSummable.toStochVarSummable_of_const_step {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ] {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} {s₀ : ℝ}
    (hroot : StochL2RootSummable μ Mx MxPrev My) (hs₀ : 0 ≤ s₀) (hs_const : ∀ k, s k = s₀) :
    StochVarSummable ℱ μ Mx MxPrev My s :=
  (hroot.toStochL2VarSummable_of_const_step hs_const).toStochVarSummable fun k ↦ hs_const k ▸ hs₀

end RootMeanSquareNoise

/-! ### Elementary `L²(μ)` Cauchy--Schwarz and Jensen Inequalities -/

section L2CauchySchwarz
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}

private lemma integrable_sq_of_memLp_two {U : Ω → ℝ} (hU : MemLp U 2 μ) :
    Integrable (fun ω ↦ U ω ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hU.integrable_norm_pow two_ne_zero

private lemma integrable_mul_of_memLp_two {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun ω ↦ U ω * V ω) μ := by
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (U ω ^ 2 + V ω ^ 2)) μ :=
    ((integrable_sq_of_memLp_two hU).add (integrable_sq_of_memLp_two hV)).const_mul (1 / 2 : ℝ)
  refine hdom.mono' (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|U ω| - |V ω|), sq_abs (U ω), sq_abs (V ω)]

private lemma integral_mul_le_sqrt_mul_sqrt {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ∫ ω, U ω * V ω ∂μ ≤ √(∫ ω, U ω ^ 2 ∂μ) * √(∫ ω, V ω ^ 2 ∂μ) := by
  have hU2 := integrable_sq_of_memLp_two hU
  have hV2 := integrable_sq_of_memLp_two hV
  have hUV := integrable_mul_of_memLp_two hU hV
  let A : ℝ := √(∫ ω, U ω ^ 2 ∂μ)
  let B : ℝ := √(∫ ω, V ω ^ 2 ∂μ)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∫ ω, U ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (U ω))
  have hB_sq : B ^ 2 = ∫ ω, V ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (V ω))
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have hU_ae0 : (fun ω ↦ U ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg (U ω)) hU2).1
        (by linarith [hA_sq, sq_eq_zero_iff.2 hA_eq.symm])
    have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_ae0] with ω hω; rw [sq_eq_zero_iff.1 hω, zero_mul]
    rw [integral_congr_ae hUV0, integral_zero]; exact mul_nonneg hA0 hB0
  · rcases hB0.eq_or_lt with hB_eq | hB_pos
    · have hV_ae0 : (fun ω ↦ V ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg (V ω)) hV2).1
          (by linarith [hB_sq, sq_eq_zero_iff.2 hB_eq.symm])
      have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hV_ae0] with ω hω; rw [sq_eq_zero_iff.1 hω, mul_zero]
      rw [integral_congr_ae hUV0, integral_zero]; exact mul_nonneg hA0 hB0
    · have hmono : ∫ ω, (2 * A * B) * (U ω * V ω) ∂μ ≤
          ∫ ω, (B ^ 2 * U ω ^ 2 + A ^ 2 * V ω ^ 2) ∂μ :=
        integral_mono (hUV.const_mul (2 * A * B))
          ((hU2.const_mul (B ^ 2)).add (hV2.const_mul (A ^ 2)))
          fun ω ↦ by nlinarith [sq_nonneg (B * U ω - A * V ω)]
      rw [integral_const_mul, integral_add (hU2.const_mul _) (hV2.const_mul _),
        integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hmono
      exact le_of_mul_le_mul_left (by linarith : (2 * A * B) * ∫ ω, U ω * V ω ∂μ ≤
        (2 * A * B) * (A * B)) (by positivity)

private lemma integral_norm_le_sqrt_univ_mul_sqrt [NormedAddCommGroup H] [IsFiniteMeasure μ]
    {Z : Ω → H} (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖Z ω‖ ∂μ ≤ √(μ.real Set.univ) * √(∫ ω, ‖Z ω‖ ^ 2 ∂μ) := by
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] using
    integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hZ.norm

end L2CauchySchwarz

private lemma isLittleO_one_div_of_tendsto_mul {u w : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hw : ∀ k ≥ 1, 0 < w k) (hlim : Tendsto (fun k ↦ w k * u k) atTop (𝓝 0)) :
    u =o[atTop] (fun k ↦ 1 / w k) := by
  rw [isLittleO_iff]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨max N 1, fun k hk ↦ ?_⟩
  have hwk : 0 < w k := hw k ((le_max_right _ _).trans hk)
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (by positivity : 0 ≤ 1 / w k),
    ← div_eq_mul_one_div, le_div_iff₀ hwk]
  linarith [(hN k ((le_max_left _ _).trans hk)).le]

/-! ### Constant-Step Velocity Boundedness and Fast Expectation Rates -/

section ConstantStepVelocityAndFastRates
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L s₀ β₀ : ℝ}

private abbrev velRms (μ : Measure[mΩ] Ω) (x : ℕ → Ω → H) (k : ℕ) : ℝ :=
  √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)

private abbrev velEnergyW (μ : Measure[mΩ] Ω) (f : H → ℝ) (x : ℕ → Ω → H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) ^ 2 *
    (s₀ * (∫ ω, (f (x k ω) - f xStar) ∂μ) + (1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)

private abbrev velQ₁ (μ : Measure[mΩ] Ω) (f : H → ℝ) (x : ℕ → Ω → H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) : ℝ := (2 * (k : ℝ) - 1) * (s₀ * ∫ ω, (f (x k ω) - f xStar) ∂μ)

private abbrev velQ₂ (μ : Measure[mΩ] Ω) (gradf : H → H) (x Mx MxPrev : ℕ → Ω → H) (s₀ β₀ : ℝ)
    (k : ℕ) : ℝ :=
  4 * β₀ ^ 2 * s₀ * ((k : ℝ) + 1) ^ 2 *
    ((∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) + (∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) +
      (∫ ω, ‖gradf (x (k - 1) ω)‖ ^ 2 ∂μ) + (∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ))

private abbrev velM (μ : Measure[mΩ] Ω) (Mx MxPrev : ℕ → Ω → H) (α s₀ β₀ : ℝ) (k : ℕ) : ℝ :=
  β₀ * √s₀ * alphaCoeff α k *
    ((k : ℝ) * √(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) + (k : ℝ) * √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ))

private abbrev velUMy (μ : Measure[mΩ] Ω) (My : ℕ → Ω → H) (s₀ : ℝ) (k : ℕ) : ℝ :=
  s₀ * ((k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ))

omit [CompleteSpace H] in
private lemma memLp_gradf_comp_stoch (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {Z : Ω → H} (hZ : MemLp Z 2 μ) : MemLp (fun ω ↦ gradf (Z ω)) 2 μ := by
  refine MemLp.mono' ((hZ.norm.const_smul L).add (memLp_const ‖gradf 0‖))
    (hsmooth.continuous_grad.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  calc ‖gradf (Z ω)‖ = ‖(gradf (Z ω) - gradf 0) + gradf 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradf (Z ω) - gradf 0‖ + ‖gradf 0‖ := norm_add_le _ _
    _ ≤ L * ‖Z ω‖ + ‖gradf 0‖ := by linarith [by simpa [sub_zero] using hsmooth.lipschitz (Z ω) 0]

omit [CompleteSpace H] in
private lemma integrable_obj_sub_stoch (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (k : ℕ) :
    Integrable (fun ω ↦ f (x k ω) - f xStar) μ := by
  have hx := halg.memLp_x hprob.hasLipschitzGrad k
  refine (((hx.sub (memLp_const xStar)).integrable_norm_pow two_ne_zero).const_mul (L / 2)).mono'
    ((hprob.hasLipschitzGrad.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable).sub
      aestronglyMeasurable_const) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg_of_mem_argminSet hxStar (x k ω))]
  exact hprob.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hxStar (x k ω)

private lemma stoch_const_step_aux_summable (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    Summable (velQ₁ μ f x s₀ xStar) ∧ Summable (velQ₂ μ gradf x Mx MxPrev s₀ β₀) ∧
      Summable (velM μ Mx MxPrev α s₀ β₀) ∧ Summable (velUMy μ My s₀) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hβ₀ : 0 < β₀ := hβ_const 0 ▸ halg.beta_pos 0
  have hL2 := hroot.toStochL2VarSummable_of_const_step hs_const
  rcases stochL2RootSummable_iff_summable.1 hroot with ⟨hMx_rt, hMxPrev_rt, hMy_rt⟩
  have hΘ_sum : Summable (fun k : ℕ ↦ (k : ℝ) * (s₀ * ∫ ω, (f (x k ω) - f xStar) ∂μ)) :=
    (stoch_obj_exp_summable hprob halg hL2 hα3 hxStar).congr fun k ↦ by rw [hs_const k]; ring
  have hq1 : Summable (velQ₁ μ f x s₀ xStar) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (((summable_nat_add_iff 1).2 hΘ_sum).mul_left 2)
    · have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
      exact mul_nonneg (by linarith) (mul_nonneg hs₀.le
        (integral_nonneg (μ := μ) fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x (j + 1) ω)))
    · dsimp only [velQ₁]; linarith [mul_nonneg hs₀.le
        (integral_nonneg (μ := μ) fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x (j + 1) ω))]
  obtain ⟨_, _, hgx_sum, _, _⟩ := stoch_grad_exp_summable_and_ae_o_of_step_bddBelow
    (sMin := s₀) hprob halg hL2 hs₀ (fun k ↦ (hs_const k).symm.le)
  have hMx_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) :=
    (((stochL2VarSummable_iff.1 hL2).1.congr fun k ↦ by rw [hs_const k]).mul_left
      (1 / s₀ ^ 2)).congr fun k ↦ by field_simp [hs₀.ne']
  have hMxPrev_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) :=
    (((stochL2VarSummable_iff.1 hL2).2.1.congr fun k ↦ by rw [hs_const (k - 1)]).mul_left
      (1 / s₀ ^ 2)).congr fun k ↦ by field_simp [hs₀.ne']
  let uCurr : ℕ → ℝ := fun k ↦
    (∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) + (∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) + (∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ)
  have huCurr_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * uCurr k) :=
    ((hgx_sum.add hMx_sq).add hMxPrev_sq).congr fun k ↦ by dsimp only [uCurr]; ring
  have hq2 : Summable (velQ₂ μ gradf x Mx MxPrev s₀ β₀) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (((((summable_nat_add_iff 2).2 huCurr_sum).mul_left 4).add
        (((summable_nat_add_iff 1).2 hgx_sum).mul_left 9)).mul_left (4 * β₀ ^ 2 * s₀))
    · have h1 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x (j + 2) ω)‖
      have h2 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Mx (j + 2) ω‖
      have h3 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x (j + 2 - 1) ω)‖
      have h4 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖MxPrev (j + 2) ω‖
      dsimp only [velQ₂]; positivity
    · let k : ℕ := j + 2
      have hk1_sq : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
        nlinarith [mul_self_le_mul_self (by positivity) (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ))]
      have hk1_sq' : ((k : ℝ) + 1) ^ 2 ≤ 9 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have hk_eq : (k : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by dsimp only [k]; push_cast; ring
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
        nlinarith [mul_self_le_mul_self (by positivity)
          (by linarith : (k : ℝ) + 1 ≤ 3 * ((j + 1 : ℕ) : ℝ))]
      have huC_nn : 0 ≤ uCurr k := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
      have huP_nn : 0 ≤ ∫ ω, ‖gradf (x (j + 1) ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      change velQ₂ μ gradf x Mx MxPrev s₀ β₀ k ≤ 4 * β₀ ^ 2 * s₀ *
        (4 * ((k : ℝ) ^ 2 * uCurr k) +
          9 * (((j + 1 : ℕ) : ℝ) ^ 2 * ∫ ω, ‖gradf (x (j + 1) ω)‖ ^ 2 ∂μ))
      dsimp only [velQ₂]; rw [show k - 1 = j + 1 by dsimp only [k]; omega]
      have hcomb : ((k : ℝ) + 1) ^ 2 * (uCurr k + ∫ ω, ‖gradf (x (j + 1) ω)‖ ^ 2 ∂μ) ≤
          4 * ((k : ℝ) ^ 2 * uCurr k) +
            9 * (((j + 1 : ℕ) : ℝ) ^ 2 * ∫ ω, ‖gradf (x (j + 1) ω)‖ ^ 2 ∂μ) := by
        linarith [mul_le_mul_of_nonneg_right hk1_sq huC_nn,
          mul_le_mul_of_nonneg_right hk1_sq' huP_nn]
      dsimp only [uCurr] at hcomb
      linarith [mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 * β₀ ^ 2 * s₀)]
  have hm : Summable (velM μ Mx MxPrev α s₀ β₀) := by
    let kα : ℕ := Nat.ceil α + 1
    let rt : ℕ → ℝ := fun n ↦
      (n : ℝ) * √(∫ ω, ‖Mx n ω‖ ^ 2 ∂μ) + (n : ℝ) * √(∫ ω, ‖MxPrev n ω‖ ^ 2 ∂μ)
    rw [← summable_nat_add_iff kα]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (((summable_nat_add_iff kα).2 (hMx_rt.add hMxPrev_rt : Summable rt)).mul_left (β₀ * √s₀))
    · have hαc := alphaCoeff_nonneg_of_le
        ((Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ j + kα)))
      dsimp only [velM]; positivity
    · have hαc_le1 : alphaCoeff α (j + kα) ≤ 1 := alphaCoeff_le_one (by linarith) (j + kα)
      have hrt_nn : 0 ≤ rt (j + kα) := by dsimp only [rt]; positivity
      simpa only [velM, rt, one_mul, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hαc_le1 hrt_nn) (by positivity : 0 ≤ β₀ * √s₀)
  exact ⟨hq1, hq2, hm, hMy_rt.mul_left s₀⟩

omit [CompleteSpace H] in
private lemma stoch_const_step_vel_oneStep (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hs_const : ∀ k, s k = s₀)
    (hβ_const : ∀ k, β k = β₀) {k : ℕ} (hk1 : 1 ≤ k) (hαk : α ≤ (k : ℝ)) :
    velEnergyW μ f x s₀ xStar (k + 1) + (2 * (α - 1) * (k : ℝ) - α ^ 2) *
        ((1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ≤
      velEnergyW μ f x s₀ xStar k + velQ₁ μ f x s₀ xStar k + velQ₂ μ gradf x Mx MxPrev s₀ β₀ k +
        velM μ Mx MxPrev α s₀ β₀ k * ((k : ℝ) * velRms μ x k) +
        velUMy μ My s₀ k * ((k : ℝ) * velRms μ x (k + 1)) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hs₀L : s₀ * L ≤ 1 := hs_const 0 ▸ halg.step_mul_L_le_one 0
  have hβ₀_nn : 0 ≤ β₀ := hβ_const 0 ▸ halg.beta_nonneg 0
  have hαc_nn : 0 ≤ alphaCoeff α k := alphaCoeff_nonneg_of_le hαk
  have hx_lp (j : ℕ) : MemLp (x j) 2 μ := halg.memLp_x hprob.hasLipschitzGrad j
  have hv_curr : MemLp (fun ω ↦ x k ω - x (k - 1) ω) 2 μ := (hx_lp k).sub (hx_lp (k - 1))
  have hv_next : MemLp (fun ω ↦ x (k + 1) ω - x k ω) 2 μ := (hx_lp (k + 1)).sub (hx_lp k)
  let L₁ : Ω → ℝ := fun ω ↦ (k : ℝ) ^ 2 * (s₀ * (f (x (k + 1) ω) - f xStar))
  let L₂ : Ω → ℝ := fun ω ↦ (k : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖x (k + 1) ω - x k ω‖ ^ 2)
  let L₃ : Ω → ℝ := fun ω ↦
    (2 * (α - 1) * (k : ℝ) - α ^ 2) * ((1 / 2 : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)
  let R₁ : Ω → ℝ := fun ω ↦ (k : ℝ) ^ 2 * (s₀ * (f (x k ω) - f xStar)) +
    ((k : ℝ) - 1) ^ 2 * ((1 / 2 : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)
  let R₂ : Ω → ℝ := fun ω ↦ (4 * β₀ ^ 2 * s₀ * ((k : ℝ) + 1) ^ 2) *
    ((‖gradf (x k ω)‖ ^ 2 + ‖Mx k ω‖ ^ 2) + (‖gradf (x (k - 1) ω)‖ ^ 2 + ‖MxPrev k ω‖ ^ 2))
  let R₃ : Ω → ℝ := fun ω ↦ (β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2) *
    (‖Mx k ω‖ * ‖x k ω - x (k - 1) ω‖ + ‖MxPrev k ω‖ * ‖x k ω - x (k - 1) ω‖)
  let R₄ : Ω → ℝ := fun ω ↦ (s₀ * (k : ℝ) ^ 2) * (‖My k ω‖ * ‖x (k + 1) ω - x k ω‖)
  have hL₁ : Integrable L₁ μ :=
    ((integrable_obj_sub_stoch hprob halg hxStar (k + 1)).const_mul s₀).const_mul ((k : ℝ) ^ 2)
  have hL₂ : Integrable L₂ μ :=
    ((hv_next.integrable_norm_pow two_ne_zero).const_mul (1 / 2 : ℝ)).const_mul ((k : ℝ) ^ 2)
  have hL₃ : Integrable L₃ μ :=
    ((hv_curr.integrable_norm_pow two_ne_zero).const_mul (1 / 2 : ℝ)).const_mul _
  have hR₁a : Integrable (fun ω ↦ (k : ℝ) ^ 2 * (s₀ * (f (x k ω) - f xStar))) μ :=
    ((integrable_obj_sub_stoch hprob halg hxStar k).const_mul s₀).const_mul ((k : ℝ) ^ 2)
  have hR₁b : Integrable (fun ω ↦ ((k : ℝ) - 1) ^ 2 *
      ((1 / 2 : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) μ :=
    ((hv_curr.integrable_norm_pow two_ne_zero).const_mul (1 / 2 : ℝ)).const_mul
      (((k : ℝ) - 1) ^ 2)
  have hR₁ : Integrable R₁ μ := hR₁a.add hR₁b
  have hgx_k := (memLp_gradf_comp_stoch (f := f) hprob.hasLipschitzGrad
    (hx_lp k)).integrable_norm_pow two_ne_zero
  have hgx_p := (memLp_gradf_comp_stoch (f := f) hprob.hasLipschitzGrad
    (hx_lp (k - 1))).integrable_norm_pow two_ne_zero
  have hmx_int := (halg.memLp_mx k).integrable_norm_pow two_ne_zero
  have hmxp_int := (halg.memLp_mxPrev k).integrable_norm_pow two_ne_zero
  have hR₂ : Integrable R₂ μ :=
    ((hgx_k.add hmx_int).add (hgx_p.add hmxp_int)).const_mul (4 * β₀ ^ 2 * s₀ * ((k : ℝ) + 1) ^ 2)
  have hprod_mx := integrable_mul_of_memLp_two (halg.memLp_mx k).norm hv_curr.norm
  have hprod_mxp := integrable_mul_of_memLp_two (halg.memLp_mxPrev k).norm hv_curr.norm
  have hprod_my := integrable_mul_of_memLp_two (halg.memLp_my k).norm hv_next.norm
  have hR₃ : Integrable R₃ μ :=
    (hprod_mx.add hprod_mxp).const_mul (β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2)
  have hR₄ : Integrable R₄ μ := hprod_my.const_mul (s₀ * (k : ℝ) ^ 2)
  have hpt : ∀ ω, (L₁ ω + L₂ ω) + L₃ ω ≤ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω) := fun ω ↦ by
    have hrec := oneStep_velocity_recursion (xStar := xStar) hprob.convexOn hprob.hasLipschitzGrad
      hs₀ hs₀L hβ₀_nn (by linarith [halg.alpha_gt_one]) hk1 hαk
      (by simpa [hs_const k, hs_const (k - 1), hβ_const k, hβ_const (k - 1)] using
        halg.y_step_grad_add_err hk1 ω)
      (by simpa [hs_const k] using halg.x_step_grad_add_err hk1 ω)
    dsimp only at hrec
    have hg_le : (√s₀ * (‖gradf (x k ω) + Mx k ω‖ + ‖gradf (x (k - 1) ω) + MxPrev k ω‖)) ^ 2 ≤
        4 * s₀ * ((‖gradf (x k ω)‖ ^ 2 + ‖Mx k ω‖ ^ 2) +
          (‖gradf (x (k - 1) ω)‖ ^ 2 + ‖MxPrev k ω‖ ^ 2)) := by
      have hsum_le := mul_self_le_mul_self (by positivity) (add_le_add
        (norm_add_le (gradf (x k ω)) (Mx k ω)) (norm_add_le (gradf (x (k - 1) ω)) (MxPrev k ω)))
      rw [mul_pow, Real.sq_sqrt hs₀.le]
      have h4 : (‖gradf (x k ω) + Mx k ω‖ + ‖gradf (x (k - 1) ω) + MxPrev k ω‖) ^ 2 ≤
          4 * ((‖gradf (x k ω)‖ ^ 2 + ‖Mx k ω‖ ^ 2) +
            (‖gradf (x (k - 1) ω)‖ ^ 2 + ‖MxPrev k ω‖ ^ 2)) := by
        nlinarith [sq_nonneg (‖gradf (x k ω)‖ - ‖Mx k ω‖),
          sq_nonneg (‖gradf (x (k - 1) ω)‖ - ‖MxPrev k ω‖),
          sq_nonneg ((‖gradf (x k ω)‖ + ‖Mx k ω‖) - (‖gradf (x (k - 1) ω)‖ + ‖MxPrev k ω‖))]
      linarith [mul_le_mul_of_nonneg_left h4 hs₀.le]
    have hg_term := mul_le_mul_of_nonneg_left hg_le
      (by positivity : 0 ≤ β₀ ^ 2 * ((k : ℝ) + 1) ^ 2)
    have he_term := mul_le_mul_of_nonneg_left (norm_sub_le (Mx k ω) (MxPrev k ω))
      (by positivity : 0 ≤ β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2 * ‖x k ω - x (k - 1) ω‖)
    dsimp only [L₁, L₂, L₃, R₁, R₂, R₃, R₄]
    linarith [show β₀ ^ 2 * ((k : ℝ) + 1) ^ 2 * (4 * s₀ * ((‖gradf (x k ω)‖ ^ 2 + ‖Mx k ω‖ ^ 2) +
          (‖gradf (x (k - 1) ω)‖ ^ 2 + ‖MxPrev k ω‖ ^ 2))) = R₂ ω by dsimp only [R₂]; ring,
      show (β₀ * alphaCoeff α k * (k : ℝ) * (√s₀ * ‖Mx k ω - MxPrev k ω‖)) *
          ((k : ℝ) * ‖x k ω - x (k - 1) ω‖) =
        (β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2 * ‖x k ω - x (k - 1) ω‖) *
          ‖Mx k ω - MxPrev k ω‖ by ring,
      show (β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2 * ‖x k ω - x (k - 1) ω‖) *
          (‖Mx k ω‖ + ‖MxPrev k ω‖) = R₃ ω by dsimp only [R₃]; ring,
      show (s₀ * (k : ℝ) * ‖My k ω‖) * ((k : ℝ) * ‖x (k + 1) ω - x k ω‖) = R₄ ω by
        dsimp only [R₄]; ring]
  have hL₁₂ : Integrable (fun ω ↦ L₁ ω + L₂ ω) μ := hL₁.add hL₂
  have hR₁₂ : Integrable (fun ω ↦ R₁ ω + R₂ ω) μ := hR₁.add hR₂
  have hR₃₄ : Integrable (fun ω ↦ R₃ ω + R₄ ω) μ := hR₃.add hR₄
  have hint : ∫ ω, ((L₁ ω + L₂ ω) + L₃ ω) ∂μ ≤ ∫ ω, ((R₁ ω + R₂ ω) + (R₃ ω + R₄ ω)) ∂μ :=
    integral_mono (hL₁₂.add hL₃) (hR₁₂.add hR₃₄) hpt
  rw [integral_add hL₁₂ hL₃, integral_add hL₁ hL₂,
    integral_add hR₁₂ hR₃₄, integral_add hR₁ hR₂, integral_add hR₃ hR₄] at hint
  have hL_eq : (∫ ω, L₁ ω ∂μ) + (∫ ω, L₂ ω ∂μ) + (∫ ω, L₃ ω ∂μ) =
      velEnergyW μ f x s₀ xStar (k + 1) + (2 * (α - 1) * (k : ℝ) - α ^ 2) *
        ((1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) := by
    dsimp only [L₁, L₂, L₃, velEnergyW]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, Nat.add_sub_cancel]; push_cast; ring
  have hR₁_eq : ∫ ω, R₁ ω ∂μ = velEnergyW μ f x s₀ xStar k + velQ₁ μ f x s₀ xStar k := by
    dsimp only [R₁, velEnergyW, velQ₁]
    rw [integral_add hR₁a hR₁b, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]; ring
  have hR₂_eq : ∫ ω, R₂ ω ∂μ = velQ₂ μ gradf x Mx MxPrev s₀ β₀ k := by
    have hg1 : Integrable (fun ω ↦ ‖gradf (x k ω)‖ ^ 2 + ‖Mx k ω‖ ^ 2) μ := hgx_k.add hmx_int
    have hg2 : Integrable (fun ω ↦ ‖gradf (x (k - 1) ω)‖ ^ 2 + ‖MxPrev k ω‖ ^ 2) μ :=
      hgx_p.add hmxp_int
    dsimp only [R₂, velQ₂]
    rw [integral_const_mul, integral_add hg1 hg2, integral_add hgx_k hmx_int,
      integral_add hgx_p hmxp_int]; ring
  have hR₃_le : ∫ ω, R₃ ω ∂μ ≤ velM μ Mx MxPrev α s₀ β₀ k * ((k : ℝ) * velRms μ x k) := by
    dsimp only [R₃, velM, velRms]; rw [integral_const_mul, integral_add hprod_mx hprod_mxp]
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add (integral_mul_le_sqrt_mul_sqrt (halg.memLp_mx k).norm hv_curr.norm)
        (integral_mul_le_sqrt_mul_sqrt (halg.memLp_mxPrev k).norm hv_curr.norm))
      (by positivity : 0 ≤ β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2)
    linarith [show (β₀ * √s₀ * alphaCoeff α k * (k : ℝ) ^ 2) *
        (√(∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) * velRms μ x k + √(∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) * velRms μ x k) =
      velM μ Mx MxPrev α s₀ β₀ k * ((k : ℝ) * velRms μ x k) by dsimp only [velM, velRms]; ring]
  have hR₄_le : ∫ ω, R₄ ω ∂μ ≤ velUMy μ My s₀ k * ((k : ℝ) * velRms μ x (k + 1)) := by
    dsimp only [R₄, velUMy, velRms]; rw [integral_const_mul, Nat.add_sub_cancel]
    have hmul := mul_le_mul_of_nonneg_left
      (integral_mul_le_sqrt_mul_sqrt (halg.memLp_my k).norm hv_next.norm)
      (by positivity : 0 ≤ s₀ * (k : ℝ) ^ 2)
    linarith [show (s₀ * (k : ℝ) ^ 2) *
        (√(∫ ω, ‖My k ω‖ ^ 2 ∂μ) * √(∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ)) =
      (s₀ * ((k : ℝ) * √(∫ ω, ‖My k ω‖ ^ 2 ∂μ))) *
        ((k : ℝ) * √(∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ)) by ring]
  linarith

/-- Under constant step-size `s k = s₀`, constant Hessian-driven damping `β k = β₀`, `3 < α`, and
`StochL2RootSummable`, the scaled root-mean-square velocity sequence
`k * √(∫ ‖x k - x (k - 1)‖² ∂μ)` and expectation velocity sequence `k * ∫ ‖x k - x (k - 1)‖ ∂μ`
are uniformly bounded above. -/
theorem stoch_vel_exp_norm_bdd (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) (hα3 : 3 < α)
    (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    (∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ≤ M) ∧
      BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) := by
  obtain ⟨xStar, hxStar⟩ := hprob.nonempty_argminSet
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hβ₀_nn : 0 ≤ β₀ := hβ_const 0 ▸ halg.beta_nonneg 0
  obtain ⟨hq1_sum, hq2_sum, hm_sum, hMy_sum⟩ :=
    stoch_const_step_aux_summable hprob halg hroot hxStar hα3 hs_const hβ_const
  let r := velRms μ x
  let W := velEnergyW μ f x s₀ xStar
  let q : ℕ → ℝ := fun k ↦ velQ₁ μ f x s₀ xStar k + velQ₂ μ gradf x Mx MxPrev s₀ β₀ k
  let m := velM μ Mx MxPrev α s₀ β₀
  let uMy := velUMy μ My s₀
  have hMy_sq := summable_sq_of_nonneg_of_summable
    (fun k ↦ mul_nonneg hs₀.le (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))) hMy_sum
  let k₁ : ℕ := max (Nat.ceil α + 1) (Nat.ceil (α ^ 2 / (2 * (α - 1))) + 1)
  have hk₁_ge1 : 1 ≤ k₁ := (Nat.le_add_left 1 _).trans (le_max_left _ _)
  have hr_nn : ∀ j, 0 ≤ r j := fun _ ↦ Real.sqrt_nonneg _
  have hr_sq : ∀ j, r j ^ 2 = ∫ ω, ‖x j ω - x (j - 1) ω‖ ^ 2 ∂μ :=
    fun _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * r j
  let β_gron : ℕ → ℝ := fun j ↦ 16 * (m j + if j = k₁ then 0 else uMy (j - 1))
  have hq_nn : ∀ k ≥ k₁, 0 ≤ q k := fun k hk ↦ by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁_ge1.trans hk
    have h1 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x k ω)‖
    have h2 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Mx k ω‖
    have h3 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x (k - 1) ω)‖
    have h4 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖MxPrev k ω‖
    dsimp only [q, velQ₁, velQ₂]
    exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg hs₀.le
      (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω)))) (by positivity)
  have hm_nn : ∀ k ≥ k₁, 0 ≤ m k := fun k hk ↦ by
    have := (le_max_left _ _).trans hk
    have hαc := alphaCoeff_nonneg_of_le
      ((Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k)))
    dsimp only [m, velM]; positivity
  have hstep_W : ∀ k ≥ k₁, W (k + 1) - W k ≤
      q k + m k * a k + uMy k * ((k : ℝ) * r (k + 1)) := fun k hk ↦ by
    have h2a := (le_max_left _ _).trans hk
    have h2b := (le_max_right _ _).trans hk
    have hαk : α ≤ (k : ℝ) :=
      (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
    have hd_coeff_nn : 0 ≤ 2 * (α - 1) * (k : ℝ) - α ^ 2 := by
      have hdiv : α ^ 2 / (2 * (α - 1)) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
      linarith [(div_le_iff₀ (by linarith : 0 < 2 * (α - 1))).1 hdiv]
    have hrec := stoch_const_step_vel_oneStep hprob halg hxStar hs_const hβ_const
      (hk₁_ge1.trans hk) hαk
    have hd_nn : 0 ≤ (1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [W, q, m, uMy, a, r]; linarith [mul_nonneg hd_coeff_nn hd_nn]
  have hβ_gron_nn : ∀ j ≥ k₁, 0 ≤ β_gron j := fun j hj ↦ by
    have hmj := hm_nn j hj
    have hu : 0 ≤ (if j = k₁ then 0 else uMy (j - 1)) := by
      split_ifs; · exact le_rfl
      · dsimp only [uMy, velUMy]; positivity
    dsimp only [β_gron]; positivity
  have hβ_gron_sum : Summable (fun j ↦ β_gron (j + k₁)) := by
    have hu_shift : Summable (fun j : ℕ ↦ if j + k₁ = k₁ then 0 else uMy (j + k₁ - 1)) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff k₁).2 hMy_sum).congr fun j ↦ by
        rw [ite_eq_right_iff.2 fun h ↦ by omega, Nat.add_right_comm j 1 k₁, Nat.add_sub_cancel]
    exact (((summable_nat_add_iff k₁).2 hm_sum).add hu_shift).mul_left 16
  let C_init : ℝ := a k₁ ^ 2 + 16 * (W k₁ + ∑' j, q (j + k₁) + ∑' j, uMy j ^ 2)
  have hWk1_nn : 0 ≤ W k₁ := mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg hs₀.le (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k₁ ω)))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hq_tsum_nn : 0 ≤ ∑' j, q (j + k₁) := tsum_nonneg fun j ↦ hq_nn _ (Nat.le_add_left k₁ j)
  have hC_init_nn : 0 ≤ C_init := by
    have : 0 ≤ ∑' j, uMy j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C_init]; positivity
  let c : ℝ := √C_init
  have ha_tail : ∀ n ≥ k₁, a n ≤ c + ∑' j, β_gron (j + k₁) :=
    discrete_gronwall_quadratic_from (a := a) (Real.sqrt_nonneg _)
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (hr_nn j)) hβ_gron_nn hβ_gron_sum fun n hn ↦ by
        rw [show c ^ 2 = C_init from Real.sq_sqrt hC_init_nn]
        rcases hn.eq_or_lt with rfl | hlt
        · have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc k₁ k₁, β_gron j * a j :=
            Finset.sum_nonneg fun j hj ↦ mul_nonneg (hβ_gron_nn j (Finset.mem_Icc.1 hj).1)
              (mul_nonneg (Nat.cast_nonneg j) (hr_nn j))
          have : 0 ≤ ∑' j, uMy j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
          dsimp only [C_init]; linarith
        · let K : ℕ := n - 1
          have hn_eq : K + 1 = n := Nat.sub_add_cancel (hk₁_ge1.trans hlt.le)
          have hK_ge : k₁ ≤ K := by omega
          have htel : W (K + 1) - W k₁ ≤ ∑ k ∈ Finset.Ico k₁ (K + 1),
              (q k + m k * a k + uMy k * ((k : ℝ) * r (k + 1))) := by
            have hsum := Finset.sum_le_sum (s := Finset.Ico k₁ (K + 1))
              fun k hk ↦ hstep_W k (Finset.mem_Ico.1 hk).1
            rwa [show ∑ k ∈ Finset.Ico k₁ (K + 1), (W (k + 1) - W k) = W (K + 1) - W k₁ by
              rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub W (K + 1),
                Finset.sum_range_sub W k₁]; ring] at hsum
          have hq_part : ∑ k ∈ Finset.Ico k₁ (K + 1), q k ≤ ∑' j, q (j + k₁) := by
            rw [Finset.sum_Ico_eq_sum_range, show ∑ i ∈ Finset.range (K + 1 - k₁), q (k₁ + i) =
              ∑ i ∈ Finset.range (K + 1 - k₁), q (i + k₁) from
                Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]]
            exact ((summable_nat_add_iff k₁).2 (hq1_sum.add hq2_sum)).sum_le_tsum
              (Finset.range (K + 1 - k₁)) fun i _ ↦ hq_nn _ (Nat.le_add_left k₁ i)
          have hu_split : ∑ k ∈ Finset.Ico k₁ (K + 1), uMy k * ((k : ℝ) * r (k + 1)) ≤
              (∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1)) +
                uMy K ^ 2 + (1 / 4 : ℝ) * ((K : ℝ) * r (K + 1)) ^ 2 := by
            rw [show Finset.Ico k₁ (K + 1) = insert K (Finset.Ico k₁ K) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
            have hmid : ∑ k ∈ Finset.Ico k₁ K, uMy k * ((k : ℝ) * r (k + 1)) ≤
                ∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (hr_nn (k + 1)))
                (by dsimp only [uMy, velUMy]; positivity)
            nlinarith [sq_nonneg (uMy K - (1 / 2 : ℝ) * ((K : ℝ) * r (K + 1)))]
          have hWK1_ge : (1 / 2 : ℝ) * ((K : ℝ) * r (K + 1)) ^ 2 ≤ W (K + 1) := by
            have hEq : W (K + 1) = (K : ℝ) ^ 2 *
                (s₀ * (∫ ω, (f (x (K + 1) ω) - f xStar) ∂μ) + (1 / 2 : ℝ) * r (K + 1) ^ 2) := by
              dsimp only [W, velEnergyW]; rw [hr_sq (K + 1)]; push_cast; ring
            have hobj_nn : 0 ≤ ∫ ω, (f (x (K + 1) ω) - f xStar) ∂μ :=
              integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x (K + 1) ω)
            rw [hEq]; linarith [mul_nonneg (sq_nonneg (K : ℝ)) (mul_nonneg hs₀.le hobj_nn),
              show (K : ℝ) ^ 2 * ((1 / 2 : ℝ) * r (K + 1) ^ 2) =
                (1 / 2 : ℝ) * ((K : ℝ) * r (K + 1)) ^ 2 by ring]
          have hK_sq : (1 / 4 : ℝ) * ((K : ℝ) * r (K + 1)) ^ 2 ≤ W k₁ + ∑' j, q (j + k₁) +
              ∑' j, uMy j ^ 2 + ∑ k ∈ Finset.Ico k₁ (K + 1), m k * a k +
              ∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1) := by
            simp only [Finset.sum_add_distrib] at htel
            linarith [hMy_sq.le_tsum K fun _ _ ↦ sq_nonneg _]
          have han_le : a n ^ 2 ≤ 4 * ((K : ℝ) * r (K + 1)) ^ 2 := by
            rw [← hn_eq]; dsimp only [a]
            nlinarith [mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) (hr_nn (K + 1)))
              (mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by omega : K + 1 ≤ 2 * K) : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ))
                (hr_nn (K + 1)))]
          have hsum_gron : 16 * (∑ k ∈ Finset.Ico k₁ (K + 1), m k * a k +
              ∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1)) ≤
                ∑ j ∈ Finset.Icc k₁ n, β_gron j * a j := by
            rw [← hn_eq]
            have hsum_m : ∑ k ∈ Finset.Ico k₁ (K + 1), m k * a k ≤
                ∑ j ∈ Finset.Icc k₁ (K + 1), m j * a j :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1,
                  (Finset.mem_Ico.1 hj).2.le⟩)
                (fun j hj _ ↦ mul_nonneg (hm_nn j (Finset.mem_Icc.1 hj).1)
                  (mul_nonneg (Nat.cast_nonneg j) (hr_nn j)))
            let g : ℕ → ℝ := fun j ↦ (if j = k₁ then 0 else uMy (j - 1)) * a j
            have hsum_u : ∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1) ≤
                ∑ j ∈ Finset.Icc k₁ (K + 1), g j := by
              rw [show ∑ k ∈ Finset.Ico k₁ K, uMy k * a (k + 1) =
                  ∑ k ∈ Finset.Ico k₁ K, g (k + 1) from Finset.sum_congr rfl fun k hk ↦ by
                    dsimp only [g]
                    rw [ite_eq_right_iff.2 fun h ↦ by have := (Finset.mem_Ico.1 hk).1; omega,
                      Nat.add_sub_cancel], Finset.sum_Ico_add' g k₁ K 1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Finset.mem_Icc.2 ⟨by have := (Finset.mem_Ico.1 hj).1; omega,
                  (Finset.mem_Ico.1 hj).2.le⟩)
                (fun j _ _ ↦ mul_nonneg (by
                    split_ifs; · exact le_rfl
                    · dsimp only [uMy, velUMy]; positivity)
                  (mul_nonneg (Nat.cast_nonneg j) (hr_nn j)))
            have hrhs : ∑ j ∈ Finset.Icc k₁ (K + 1), β_gron j * a j =
                16 * (∑ j ∈ Finset.Icc k₁ (K + 1), m j * a j +
                  ∑ j ∈ Finset.Icc k₁ (K + 1), g j) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [β_gron, g]; ring
            linarith
          dsimp only [C_init]; linarith [sq_nonneg (a k₁),
            mul_le_mul_of_nonneg_left hK_sq (by norm_num : (0 : ℝ) ≤ 16)]
  let M_all : ℝ := max (c + ∑' j, β_gron (j + k₁)) (∑ j ∈ Finset.range k₁, a j)
  have hM_nn : 0 ≤ M_all := (add_nonneg (Real.sqrt_nonneg _)
    (tsum_nonneg fun j ↦ hβ_gron_nn _ (Nat.le_add_left k₁ j))).trans (le_max_left _ _)
  have ha_bdd : ∀ k : ℕ, a k ≤ M_all := fun k ↦ by
    by_cases hk : k₁ ≤ k
    · exact (ha_tail k hk).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (hr_nn j))
        (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
  refine ⟨⟨M_all, hM_nn, ha_bdd⟩, ⟨√(μ.real Set.univ) * M_all, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  have hjens := integral_norm_le_sqrt_univ_mul_sqrt
    ((halg.memLp_x hprob.hasLipschitzGrad k).sub (halg.memLp_x hprob.hasLipschitzGrad (k - 1)))
  dsimp only [Pi.sub_apply] at hjens
  have hle : (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ ≤ √(μ.real Set.univ) * a k := by
    dsimp only [a, r, velRms]; linarith [mul_le_mul_of_nonneg_left hjens (Nat.cast_nonneg k)]
  exact hle.trans (mul_le_mul_of_nonneg_left (ha_bdd k) (Real.sqrt_nonneg _))

private lemma stoch_const_step_W_summable_and_tendsto (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ∧
      ∃ l : ℝ, Tendsto (velEnergyW μ f x s₀ xStar) atTop (𝓝 l) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hβ₀_nn : 0 ≤ β₀ := hβ_const 0 ▸ halg.beta_nonneg 0
  obtain ⟨⟨M, hM_nn, hvel_bdd⟩, _⟩ :=
    stoch_vel_exp_norm_bdd hprob halg hroot hα3 hs_const hβ_const
  obtain ⟨hq1_sum, hq2_sum, hm_sum, hMy_sum⟩ :=
    stoch_const_step_aux_summable hprob halg hroot hxStar hα3 hs_const hβ_const
  let k₂ : ℕ := max (Nat.ceil α + 1) (Nat.ceil (α ^ 2 / (α - 1)) + 1)
  have hk₂_ge1 : 1 ≤ k₂ := (Nat.le_add_left 1 _).trans (le_max_left _ _)
  let W := velEnergyW μ f x s₀ xStar
  let b : ℕ → ℝ := fun k ↦ ((α - 1) / 2) * ((k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)
  let m := velM μ Mx MxPrev α s₀ β₀
  let uMy := velUMy μ My s₀
  let ξ : ℕ → ℝ := fun k ↦
    velQ₁ μ f x s₀ xStar k + velQ₂ μ gradf x Mx MxPrev s₀ β₀ k + M * m k + M * uMy k
  obtain ⟨hb_shift, hW_lim⟩ := summable_and_tendsto_of_sub_add_le_from (a := W) (b := b) (β := ξ)
    ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg hs₀.le (integral_nonneg fun _ ↦ sub_nonneg_of_mem_argminSet hxStar _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))⟩
    (fun k _ ↦ mul_nonneg (div_nonneg (by linarith) zero_le_two)
      (mul_nonneg (Nat.cast_nonneg k) (integral_nonneg fun _ ↦ sq_nonneg _)))
    (fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₂_ge1.trans hk
      have h2 := (le_max_left _ _).trans hk
      have hαc := alphaCoeff_nonneg_of_le
        ((Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k)))
      have hθ_nn : 0 ≤ velQ₁ μ f x s₀ xStar k := mul_nonneg (by linarith)
        (mul_nonneg hs₀.le (integral_nonneg fun _ ↦ sub_nonneg_of_mem_argminSet hxStar _))
      have h1 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x k ω)‖
      have h2' := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Mx k ω‖
      have h3 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gradf (x (k - 1) ω)‖
      have h4 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖MxPrev k ω‖
      dsimp only [ξ, velQ₂, m, velM, uMy, velUMy]; positivity)
    ((summable_nat_add_iff k₂).2
      (((hq1_sum.add hq2_sum).add (hm_sum.mul_left M)).add (hMy_sum.mul_left M)))
    fun k hk ↦ by
      have h2a := (le_max_left _ _).trans hk
      have h2b := (le_max_right _ _).trans hk
      have hαk : α ≤ (k : ℝ) :=
        (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
      have hrec := stoch_const_step_vel_oneStep hprob halg hxStar hs_const hβ_const
        (hk₂_ge1.trans hk) hαk
      have hd_coeff : (α - 1) * (k : ℝ) ≤ 2 * (α - 1) * (k : ℝ) - α ^ 2 := by
        have hdiv : α ^ 2 / (α - 1) ≤ (k : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
        linarith [(div_le_iff₀ (by linarith : 0 < α - 1)).1 hdiv]
      have hm_nn_k : 0 ≤ m k := by
        have hαc := alphaCoeff_nonneg_of_le hαk; dsimp only [m, velM]; positivity
      have hnext : (k : ℝ) * velRms μ x (k + 1) ≤ M :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
          (Real.sqrt_nonneg _)).trans (hvel_bdd (k + 1))
      have hd_nn : 0 ≤ (1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      dsimp only [W, b, ξ, m, uMy]
      linarith [mul_le_mul_of_nonneg_right hd_coeff hd_nn,
        mul_le_mul_of_nonneg_left (hvel_bdd k) hm_nn_k,
        mul_le_mul_of_nonneg_left hnext (by positivity : 0 ≤ velUMy μ My s₀ k)]
  exact ⟨(((summable_nat_add_iff k₂).1 hb_shift).mul_left (2 / (α - 1))).congr
    fun k ↦ by dsimp only [b]; field_simp [(by linarith : α - 1 ≠ 0)], hW_lim⟩

/-- Under constant step-size `s k = s₀`, constant Hessian-driven damping `β k = β₀`, `3 < α`, and
`StochL2RootSummable`, the expected weighted squared velocity sequence
`k * ∫ ‖x k - x (k - 1)‖² ∂μ` is summable and `k * ‖x k ω - x (k - 1) ω‖² → 0` almost surely. -/
theorem stoch_vel_sq_exp_summable_and_ae_zero (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) (hα3 : 3 < α)
    (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2) atTop (𝓝 0)) := by
  obtain ⟨xStar, hxStar⟩ := hprob.nonempty_argminSet
  obtain ⟨hd_sum, _⟩ :=
    stoch_const_step_W_summable_and_tendsto hprob halg hroot hxStar hα3 hs_const hβ_const
  refine ⟨hd_sum, ae_tendsto_zero_of_summable_integral_abs
    (fun k ↦ (((halg.memLp_x hprob.hasLipschitzGrad k).sub
      (halg.memLp_x hprob.hasLipschitzGrad (k - 1))).integrable_norm_pow two_ne_zero).const_mul
      (k : ℝ))
    (hd_sum.congr fun k ↦ ?_)⟩
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all μ fun _ ↦
    (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))).symm)

/-- Fast expectation convergence rates under constant step-size `s k = s₀`, constant
Hessian-driven damping `β k = β₀`, `3 < α`, and `StochL2RootSummable`:
`k² E[f(x_k) - f(x*)] → 0`, `k √(E[‖x_k - x_{k-1}‖²]) → 0`, `k E[‖x_k - x_{k-1}‖] → 0`,
`E[f(x_k) - f(x*)] = o(1 / k²)`, and `E[‖x_k - x_{k-1}‖] = o(1 / k)`. -/
theorem stoch_fast_exp_rates (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      (fun k : ℕ ↦ ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hL2 := hroot.toStochL2VarSummable_of_const_step hs_const
  obtain ⟨hd_sum, l, hl⟩ :=
    stoch_const_step_W_summable_and_tendsto hprob halg hroot hxStar hα3 hs_const hβ_const
  have hΘ_sum : Summable (fun k : ℕ ↦ (k : ℝ) * (s₀ * ∫ ω, (f (x k ω) - f xStar) ∂μ)) :=
    (stoch_obj_exp_summable hprob halg hL2 hα3 hxStar).congr fun k ↦ by rw [hs_const k]; ring
  let Θ : ℕ → ℝ := fun k ↦ s₀ * ∫ ω, (f (x k ω) - f xStar) ∂μ
  let D : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ
  let W := velEnergyW μ f x s₀ xStar
  have hΘD_nn : ∀ k, 0 ≤ Θ k + D k := fun k ↦ add_nonneg
    (mul_nonneg hs₀.le (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω)))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hW_zero : Tendsto W atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_of_summable_mul
      (c := fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) (d := fun j ↦ W (j + 1)) (fun _ ↦ by positivity)
      (fun j ↦ mul_nonneg (sq_nonneg _) (hΘD_nn (j + 1)))
      (Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hΘD_nn (j + 1))))
        (fun j ↦ by
          dsimp only [W, velEnergyW]
          have hj_pos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
          have hnum_le : (((j + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
            simpa [sq] using mul_self_le_mul_self (by linarith) (by linarith)
          have hdiv_le : (1 / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              ((j + 1 : ℕ) : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hnum_le
              (by positivity : 0 ≤ 1 / ((j + 1 : ℕ) : ℝ))
            rwa [show (1 / ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) by
              field_simp [hj_pos.ne']] at hm
          have hmul := mul_le_mul_of_nonneg_right hdiv_le (hΘD_nn (j + 1))
          dsimp only [Θ, D] at hmul; linarith)
        (((summable_nat_add_iff 1).2 hΘ_sum).add
          (((summable_nat_add_iff 1).2 hd_sum).mul_left (1 / 2 : ℝ))))
      (by simpa using (summable_nat_add_iff 1).not.2 Real.not_summable_one_div_natCast)
      ⟨l, (tendsto_add_atTop_iff_nat 1).2 hl⟩)
  have hsum_scaled : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (Θ k + D k)) atTop (𝓝 0) :=
    squeeze_zero' (g := fun k ↦ 4 * W k)
      (Filter.Eventually.of_forall fun k ↦ mul_nonneg (sq_nonneg _) (hΘD_nn k))
      (eventually_atTop.2 ⟨2, fun k hk ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_sq : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
          nlinarith [mul_self_le_mul_self (by positivity)
            (by linarith : (k : ℝ) ≤ 2 * ((k : ℝ) - 1))]
        have hmul := mul_le_mul_of_nonneg_right hk_sq (hΘD_nn k)
        linarith [show 4 * W k = 4 * ((k : ℝ) - 1) ^ 2 * (Θ k + D k) by
          dsimp only [W, velEnergyW, Θ, D]; ring]⟩)
      (by rw [← mul_zero (4 : ℝ)]; exact hW_zero.const_mul 4)
  have hobj_tendsto :
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω))) (fun k ↦ ?_)
      (by rw [← mul_zero s₀⁻¹]; exact hsum_scaled.const_mul s₀⁻¹)
    have hd_nn : 0 ≤ D k := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (show (k : ℝ) ^ 2 * Θ k ≤ (k : ℝ) ^ 2 * (Θ k + D k) by
      linarith [mul_nonneg (sq_nonneg (k : ℝ)) hd_nn]) (inv_nonneg.2 hs₀.le)
    dsimp only [Θ] at hmul
    rwa [show s₀⁻¹ * ((k : ℝ) ^ 2 * (s₀ * ∫ ω, (f (x k ω) - f xStar) ∂μ)) =
      (k : ℝ) ^ 2 * ∫ ω, (f (x k ω) - f xStar) ∂μ by field_simp [hs₀.ne']] at hmul
  have hvel_sq_tendsto :
      Tendsto (fun k : ℕ ↦ ((k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by rw [← mul_zero (2 : ℝ)]; exact hsum_scaled.const_mul 2)
    have hθ_nn : 0 ≤ Θ k := mul_nonneg hs₀.le
      (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω))
    have hsq : ((k : ℝ) * velRms μ x k) ^ 2 = 2 * ((k : ℝ) ^ 2 * D k) := by
      dsimp only [velRms, D]
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
    dsimp only [velRms] at hsq; linarith [mul_nonneg (sq_nonneg (k : ℝ)) hθ_nn]
  have hvel_rms_tendsto :
      Tendsto (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hvel_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt_lim
    exact hsqrt_lim.congr fun k ↦ Real.sqrt_sq
      (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
  have hvel_exp_tendsto :
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg (Nat.cast_nonneg k)
      (integral_nonneg fun _ ↦ norm_nonneg _)) (fun k ↦ ?_)
      (by rw [← mul_zero (√(μ.real Set.univ))]; exact hvel_rms_tendsto.const_mul _)
    have hjens := integral_norm_le_sqrt_univ_mul_sqrt
      ((halg.memLp_x hprob.hasLipschitzGrad k).sub (halg.memLp_x hprob.hasLipschitzGrad (k - 1)))
    dsimp only [Pi.sub_apply] at hjens
    linarith [mul_le_mul_of_nonneg_left hjens (Nat.cast_nonneg k)]
  exact ⟨hobj_tendsto, hvel_rms_tendsto, hvel_exp_tendsto,
    isLittleO_one_div_of_tendsto_mul
      (fun k ↦ integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω))
      (fun k hk ↦ sq_pos_of_pos (Nat.cast_pos.2 hk)) hobj_tendsto,
    isLittleO_one_div_of_tendsto_mul (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun _ hk ↦ Nat.cast_pos.2 hk) hvel_exp_tendsto⟩

end ConstantStepVelocityAndFastRates

/-! ### Conditional Borel--Cantelli Convergence and Gradient Vanishing under `StochVarSummable` -/

section ConditionalBorelCantelli

/-- Elementary conditional Borel--Cantelli convergence: if `X k ≥ 0` are integrable on a finite
measure space and `∑ k, max 0 (μ[X k | ℱ k] ω) < ∞` almost surely, then `X k ω → 0` almost
surely. -/
theorem ae_tendsto_zero_of_ae_summable_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_int : ∀ k, Integrable (X k) μ) (hX_nn : ∀ k ω, 0 ≤ X k ω)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun k ↦ max 0 (μ[X k | ℱ k] ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 0) := by
  let c : ℕ → Ω → ℝ := fun k ω ↦ max 0 (μ[X k | ℱ k] ω)
  have hc_nn : ∀ k ω, 0 ≤ c k ω := fun k ω ↦ le_max_left 0 _
  have hc_sm : ∀ k, StronglyMeasurable[ℱ k] (c k) := fun k ↦
    @StronglyMeasurable.sup _ _ _ _ (ℱ k) _ _ _
      stronglyMeasurable_const stronglyMeasurable_condExp
  have hc_ae : ∀ k, c k =ᵐ[μ] μ[X k | ℱ k] := fun k ↦ by
    filter_upwards [condExp_nonneg (m := ℱ k) (ae_of_all μ (hX_nn k))] with ω hω
    exact max_eq_right hω
  have hc_int : ∀ k, Integrable (c k) μ := fun k ↦ integrable_condExp.congr (hc_ae k).symm
  have hε_ev : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, X k ω < 1 / ((m : ℝ) + 1) := fun m ↦ by
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let A : ℕ → Set Ω := fun k ↦ {ω | ε ≤ X k ω}
    have hC_ev : ∀ C : ℕ, ∀ᵐ ω ∂μ,
        ∀ᶠ k in atTop, ω ∉ A k ∩ {ω' | ∑ j ∈ Finset.range (k + 1), c j ω' ≤ (C : ℝ)} :=
      fun C ↦ by
        let B : ℕ → Set Ω := fun k ↦ {ω | ∑ j ∈ Finset.range (k + 1), c j ω ≤ (C : ℝ)}
        have hBk_meas : ∀ k, MeasurableSet[ℱ k] (B k) := fun k ↦
          measurableSet_le (Finset.measurable_sum (Finset.range (k + 1)) fun j hj ↦
            (hc_sm j).measurable.mono
              (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) le_rfl)
            measurable_const
        have hBk_amb : ∀ k, MeasurableSet (B k) := fun k ↦ ℱ.le k (B k) (hBk_meas k)
        have hstep : ∀ k, ε * μ.real (A k ∩ B k) ≤ ∫ ω, (B k).indicator (c k) ω ∂μ :=
          fun k ↦ by
            rw [← measureReal_restrict_apply' (hBk_amb k), integral_indicator (hBk_amb k)]
            have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict (B k))
              (ae_restrict_of_ae (ae_of_all μ (hX_nn k))) (hX_int k).integrableOn ε
            have hce := setIntegral_condExp (ℱ.le k) (hX_int k) (hBk_meas k)
            have hce_c : ∫ ω in B k, μ[X k | ℱ k] ω ∂μ = ∫ ω in B k, c k ω ∂μ :=
              integral_congr_ae (ae_restrict_of_ae (hc_ae k).symm)
            exact hmarkov.trans (hce.symm.trans hce_c).le
        have hsum_range : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, ε * μ.real (A k ∩ B k) ≤ (C : ℝ) * μ.real Set.univ :=
          fun N ↦ by
            have hint_sum :
                Integrable (fun ω ↦ ∑ k ∈ Finset.range N, (B k).indicator (c k) ω) μ := by
              rw [show (fun ω ↦ ∑ k ∈ Finset.range N, (B k).indicator (c k) ω) =
                  ∑ k ∈ Finset.range N, (B k).indicator (c k) by ext ω; simp]
              exact integrable_finsetSum' (Finset.range N)
                fun k _ ↦ (hc_int k).indicator (hBk_amb k)
            have h3 : ∫ ω, (∑ k ∈ Finset.range N, (B k).indicator (c k) ω) ∂μ ≤
                ∫ _ : Ω, (C : ℝ) ∂μ := by
              refine integral_mono hint_sum (integrable_const (C : ℝ)) fun ω ↦ ?_
              let S := (Finset.range N).filter fun k ↦ ω ∈ B k
              by_cases hne : S.Nonempty
              · let k₀ := S.max' hne
                have hk₀_mem := Finset.max'_mem S hne
                rw [Finset.mem_filter, Finset.mem_range] at hk₀_mem
                calc ∑ k ∈ Finset.range N, (B k).indicator (c k) ω
                    ≤ ∑ k ∈ Finset.range N, (if k ≤ k₀ then c k ω else 0) :=
                      Finset.sum_le_sum fun k hk ↦ by
                        by_cases hkk0 : k ≤ k₀
                        · rw [ite_eq_left_iff.2 fun h ↦ (h hkk0).elim]
                          exact Set.indicator_le_self' (fun _ _ ↦ hc_nn k ω) ω
                        · rw [ite_eq_right_iff.2 fun h ↦ (hkk0 h).elim,
                            Set.indicator_of_notMem fun hBk ↦
                              hkk0 (Finset.le_max' S k (Finset.mem_filter.2 ⟨hk, hBk⟩))]
                  _ = ∑ k ∈ (Finset.range N).filter (· ≤ k₀), c k ω :=
                      (Finset.sum_filter _ _).symm
                  _ ≤ ∑ k ∈ Finset.range (k₀ + 1), c k ω :=
                      Finset.sum_le_sum_of_subset_of_nonneg
                        (fun k hk ↦ Finset.mem_range.2
                          (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2))
                        (fun k _ _ ↦ hc_nn k ω)
                  _ ≤ (C : ℝ) := hk₀_mem.2
              · rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
                    (fun hBk ↦ hne ⟨k, Finset.mem_filter.2 ⟨hk, hBk⟩⟩) _]
                exact Nat.cast_nonneg C
            rw [integral_const, smul_eq_mul, mul_comm] at h3
            calc ∑ k ∈ Finset.range N, ε * μ.real (A k ∩ B k)
                ≤ ∑ k ∈ Finset.range N, ∫ ω, (B k).indicator (c k) ω ∂μ :=
                  Finset.sum_le_sum fun k _ ↦ hstep k
              _ = ∫ ω, ∑ k ∈ Finset.range N, (B k).indicator (c k) ω ∂μ :=
                  (MeasureTheory.integral_finsetSum (Finset.range N)
                    fun k _ ↦ (hc_int k).indicator (hBk_amb k)).symm
              _ ≤ (C : ℝ) * μ.real Set.univ := h3
        have htsum_ne_top : (∑' k, μ (A k ∩ B k)) ≠ ⊤ := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((C : ℝ) * μ.real Set.univ / ε))
            ENNReal.ofReal_ne_top (iSup_le fun N ↦ ?_)
          have hN_real : ∑ k ∈ Finset.range N, μ.real (A k ∩ B k) ≤
              (C : ℝ) * μ.real Set.univ / ε := by
            rw [le_div_iff₀ hε_pos, mul_comm, Finset.mul_sum]; exact hsum_range N
          calc ∑ k ∈ Finset.range N, μ (A k ∩ B k)
              = ∑ k ∈ Finset.range N, ENNReal.ofReal (μ.real (A k ∩ B k)) :=
                Finset.sum_congr rfl fun k _ ↦
                  (MeasureTheory.ofReal_measureReal (measure_ne_top μ _)).symm
            _ = ENNReal.ofReal (∑ k ∈ Finset.range N, μ.real (A k ∩ B k)) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg).symm
            _ ≤ ENNReal.ofReal ((C : ℝ) * μ.real Set.univ / ε) :=
                ENNReal.ofReal_le_ofReal hN_real
        exact MeasureTheory.ae_eventually_notMem htsum_ne_top
    filter_upwards [hsum, ae_all_iff.2 hC_ev] with ω hω_sum hω_not
    obtain ⟨C, hC⟩ := exists_nat_ge (∑' j, c j ω)
    have hω_B : ∀ k, ω ∈ {ω' | ∑ j ∈ Finset.range (k + 1), c j ω' ≤ (C : ℝ)} := fun k ↦
      (hω_sum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ hc_nn j ω).trans hC
    filter_upwards [hω_not C] with k hk
    by_contra hlt; exact hk ⟨not_lt.1 hlt, hω_B k⟩
  filter_upwards [ae_all_iff.2 hε_ev] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hX_nn k ω)]; exact (hN k hk).trans hm

private lemma ae_tendsto_zero_of_ae_summable_condSqNorm {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → H} {w : ℕ → ℝ} (hw0 : w 0 = 0) (hw_nn : ∀ k, 0 ≤ w k)
    (hZ_mem : ∀ k ≥ 1, MemLp (Z k) 2 μ)
    (hsum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ w k * condSqNorm (ℱ k) μ (Z k) ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ w k * ‖Z k ω‖ ^ 2) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_ae_summable_condExp (ℱ := ℱ) (μ := μ) (fun k ↦ ?_)
    (fun k ω ↦ mul_nonneg (hw_nn k) (sq_nonneg _)) ?_
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hw0]
    · exact ((hZ_mem k hk).integrable_norm_pow two_ne_zero).const_mul (w k)
  · have hsmul : ∀ k : ℕ, μ[fun ω ↦ w k * ‖Z k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ w k * μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ k] ω := fun k ↦
      condExp_smul (w k) (fun ω' ↦ ‖Z k ω'‖ ^ 2) (ℱ k)
    filter_upwards [hsum, ae_all_iff.2 hsmul] with ω hω_sum hω_smul
    refine hω_sum.congr fun k ↦ ?_
    rw [hω_smul k, condSqNorm_apply, mul_max_of_nonneg 0 _ (hw_nn k), mul_zero]

private lemma norm_gradf_x_succ_sq_le_sharp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α L : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ‖gradf (x (k + 1) ω)‖ ^ 2 ≤
      2 * (1 + L * s k) ^ 2 * ‖gradf (y k ω)‖ ^ 2 + 2 * L ^ 2 * s k ^ 2 * ‖My k ω‖ ^ 2 := by
  have hL_nn : 0 ≤ L := hprob.hasLipschitzGrad.nonneg
  have hs_nn : 0 ≤ s k := h.step_nonneg k
  have hdiff : x (k + 1) ω - y k ω = -(s k • (gradf (y k ω) + My k ω)) := by
    rw [h.x_step_grad_add_err hk ω]; abel
  have hlip : ‖gradf (x (k + 1) ω) - gradf (y k ω)‖ ≤
      L * s k * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖ := by
    calc ‖gradf (x (k + 1) ω) - gradf (y k ω)‖
        ≤ L * ‖x (k + 1) ω - y k ω‖ := hprob.hasLipschitzGrad.lipschitz _ _
      _ = L * s k * ‖gradf (y k ω) + My k ω‖ := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hs_nn]; ring
      _ ≤ L * s k * (‖gradf (y k ω)‖ + ‖My k ω‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hL_nn hs_nn)
      _ = L * s k * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖ := by ring
  have hnorm : ‖gradf (x (k + 1) ω)‖ ≤
      (1 + L * s k) * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖ := by
    calc ‖gradf (x (k + 1) ω)‖
        = ‖(gradf (x (k + 1) ω) - gradf (y k ω)) + gradf (y k ω)‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradf (x (k + 1) ω) - gradf (y k ω)‖ + ‖gradf (y k ω)‖ := norm_add_le _ _
      _ ≤ (L * s k * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖) + ‖gradf (y k ω)‖ :=
          add_le_add hlip le_rfl
      _ = (1 + L * s k) * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖ := by ring
  calc ‖gradf (x (k + 1) ω)‖ ^ 2
      ≤ ((1 + L * s k) * ‖gradf (y k ω)‖ + L * s k * ‖My k ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ 2 * (1 + L * s k) ^ 2 * ‖gradf (y k ω)‖ ^ 2 + 2 * L ^ 2 * s k ^ 2 * ‖My k ω‖ ^ 2 := by
        nlinarith [sq_nonneg ((1 + L * s k) * ‖gradf (y k ω)‖ - L * s k * ‖My k ω‖)]

private lemma stoch_my_ae_tendsto_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α L : ℝ}
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖My k ω‖ ^ 2) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_ae_summable_condSqNorm (ℱ := ℱ) (by simp)
    (fun _ ↦ by positivity) (fun k _ ↦ h.memLp_my k) ?_
  filter_upwards [(inEllPPlus_iff.1 (stochVarSummable_iff.1 hvar).2.2).2.2] with ω hω
  refine hω.congr fun k ↦ ?_
  rw [Real.rpow_two, mul_pow, mul_pow, condStd_sq]

private lemma stoch_grad_x_ae_tendsto_of_pow {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α L : ℝ} (p : ℕ) (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s)
    (hy_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ s k ^ p * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ s k ^ p * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2) atTop (𝓝 0) := by
  filter_upwards [hy_lim, stoch_my_ae_tendsto_zero h hvar] with ω hω_y hω_my
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ mul_nonneg (mul_nonneg (pow_nonneg (h.step_nonneg _) p)
      (sq_nonneg _)) (sq_nonneg _))
    (eventually_atTop.2 ⟨1, fun k hk1 ↦ ?_⟩)
    (by simpa using (hω_y.const_mul 32).add (hω_my.const_mul (8 * L ^ 2 * s 0 ^ p)))
  have h1Ls : (1 + L * s k) ^ 2 ≤ 4 := by
    have hsL : L * s k ≤ 1 := by linarith [h.step_mul_L_le_one k]
    nlinarith [mul_nonneg hprob.hasLipschitzGrad.nonneg (h.step_nonneg k)]
  have hgrad_le : ‖gradf (x (k + 1) ω)‖ ^ 2 ≤
      8 * ‖gradf (y k ω)‖ ^ 2 + 2 * L ^ 2 * s k ^ 2 * ‖My k ω‖ ^ 2 := by
    have h2 : 2 * (1 + L * s k) ^ 2 * ‖gradf (y k ω)‖ ^ 2 ≤ 8 * ‖gradf (y k ω)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖gradf (y k ω)‖]
    linarith [norm_gradf_x_succ_sq_le_sharp hprob h hk1 ω]
  have hk_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    push_cast; nlinarith
  have hwy : s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * 8 ≤ 32 * (s k ^ p * (k : ℝ) ^ 2) := by
    calc s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * 8
        ≤ s k ^ p * (4 * (k : ℝ) ^ 2) * 8 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (h.step_nonneg _) (h.step_succ_le k) p)
              hk_sq (sq_nonneg _) (pow_nonneg (h.step_nonneg _) p)) (by norm_num)
      _ = 32 * (s k ^ p * (k : ℝ) ^ 2) := by ring
  have hwmy : s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * L ^ 2 * s k ^ 2) ≤
      (8 * L ^ 2 * s 0 ^ p) * (s k ^ 2 * (k : ℝ) ^ 2) := by
    calc s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * L ^ 2 * s k ^ 2)
        ≤ s 0 ^ p * (4 * (k : ℝ) ^ 2) * (2 * L ^ 2 * s k ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (h.step_nonneg _)
              (h.step_antitone (Nat.zero_le (k + 1))) p)
              hk_sq (sq_nonneg _) (pow_nonneg (h.step_nonneg 0) p)) (by positivity)
      _ = (8 * L ^ 2 * s 0 ^ p) * (s k ^ 2 * (k : ℝ) ^ 2) := by ring
  calc s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradf (x (k + 1) ω)‖ ^ 2
      ≤ s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 *
          (8 * ‖gradf (y k ω)‖ ^ 2 + 2 * L ^ 2 * s k ^ 2 * ‖My k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_le
          (mul_nonneg (pow_nonneg (h.step_nonneg _) p) (sq_nonneg _))
    _ = (s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * 8) * ‖gradf (y k ω)‖ ^ 2 +
          (s (k + 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * L ^ 2 * s k ^ 2)) * ‖My k ω‖ ^ 2 := by
        ring
    _ ≤ (32 * (s k ^ p * (k : ℝ) ^ 2)) * ‖gradf (y k ω)‖ ^ 2 +
          ((8 * L ^ 2 * s 0 ^ p) * (s k ^ 2 * (k : ℝ) ^ 2)) * ‖My k ω‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hwy (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hwmy (sq_nonneg _))
    _ = 32 * (s k ^ p * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2) +
          (8 * L ^ 2 * s 0 ^ p) * (s k ^ 2 * (k : ℝ) ^ 2 * ‖My k ω‖ ^ 2) := by ring

/-- Almost-sure `s_k² k² ‖∇f(y_k)‖² → 0` and `s_k² k² ‖∇f(x_k)‖² → 0` convergence under
adapted conditional-variance summability `StochVarSummable` alone (without requiring `L²(μ)`
summability `StochL2VarSummable` or a step-size lower bound). -/
theorem stoch_grad_ae_o_of_varSummable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α L : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
      atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
        atTop (𝓝 0)) := by
  have hy_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_zero_of_ae_summable_condSqNorm (ℱ := ℱ) (by simp) (fun _ ↦ by positivity)
      (fun k hk ↦ memLp_gradf_comp_stoch hprob.hasLipschitzGrad
        (h.memLp_y hprob.hasLipschitzGrad hk))
      (stoch_condGrad_ae_summable hprob h hvar)
  exact ⟨hy_lim, stoch_grad_x_ae_tendsto_of_pow 2 hprob h hvar hy_lim⟩

/-- Almost-sure `s_k k² ‖∇f(y_k)‖² → 0` and `s_k k² ‖∇f(x_k)‖² → 0` convergence, together with
`‖∇f(y_k)‖² = o(1 / (s_k k²))` and `‖∇f(x_k)‖² = o(1 / (s_k k²))` almost surely, under adapted
conditional-variance summability `StochVarSummable` and a uniform positive step-size lower bound
`0 < sMin ≤ s_k` (`thm:conv_sto` (ii), `eq:as_grads_o`). -/
theorem stoch_grad_ae_o_of_step_bddBelow_of_varSummable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α L sMin : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) (hsMin : 0 < sMin)
    (hs_low : ∀ k, sMin ≤ s k) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
      atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (y k ω)‖ ^ 2) =o[atTop]
        (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (x k ω)‖ ^ 2) =o[atTop]
        (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) := by
  have hy_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_zero_of_ae_summable_condSqNorm (ℱ := ℱ) (by simp)
      (fun k ↦ mul_nonneg (h.step_nonneg k) (sq_nonneg _))
      (fun k hk ↦ memLp_gradf_comp_stoch hprob.hasLipschitzGrad
        (h.memLp_y hprob.hasLipschitzGrad hk))
      (stoch_condGrad_ae_summable_of_step_bddBelow hprob h hvar hsMin hs_low)
  have hx_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [pow_one] using
      stoch_grad_x_ae_tendsto_of_pow 1 hprob h hvar (by simpa only [pow_one] using hy_lim)
  have hw_pos : ∀ k ≥ 1, 0 < s k * (k : ℝ) ^ 2 := fun k hk ↦
    mul_pos (h.step_pos k) (sq_pos_of_pos (Nat.cast_pos.2 hk))
  refine ⟨hy_lim, hx_lim, ?_, ?_⟩
  · filter_upwards [hy_lim] with ω hω
    exact isLittleO_one_div_of_tendsto_mul (fun _ ↦ sq_nonneg _) hw_pos hω
  · filter_upwards [hx_lim] with ω hω
    exact isLittleO_one_div_of_tendsto_mul (fun _ ↦ sq_nonneg _) hw_pos hω

end ConditionalBorelCantelli

/-! ### Master Combined Stochastic Convergence Guarantees and Satisfiability Witness -/

section MasterStochasticConvergence

section Theorems
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

/-- Master convergence guarantees for the Stochastic Inertial Gradient Algorithm with Hessian
Driven Damping (S-IGAHD), combining almost-sure `O(1 / (s_k k²))` and non-asymptotic expectation
objective bounds, unconditional conditional and almost-sure weighted gradient-norm summability and
vanishing under `StochVarSummable` as well as expectation summability and almost-sure vanishing
under `StochL2VarSummable`, supercritical `3 < α` objective-suboptimality summability, and
constant-step velocity boundedness, squared-velocity summability, and fast `o(1 / k²)` objective
and `o(1 / k)` velocity expectation rates under `StochL2RootSummable`. -/
theorem stoch_igahd_convergence (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ((StochVarSummable ℱ μ Mx MxPrev My s →
        ∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
          (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      ∀ k ≥ lyapStartIndex α, ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        ((α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ +
          ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
            ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
              (fun n ↦ condStd (ℱ n) μ (MxPrev n))
              (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ) /
        (s k * ((k : ℝ) - 1) ^ 2)) ∧
    ((StochVarSummable ℱ μ Mx MxPrev My s →
        ((∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 *
          condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω)) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
            atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
            atTop (𝓝 0))) ∧
          (∀ {sMin : ℝ}, 0 < sMin → (∀ k, sMin ≤ s k) →
            (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 *
              condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω)) ∧
              (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
                atTop (𝓝 0)) ∧
              (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
                atTop (𝓝 0)) ∧
              (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (y k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
              (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (x k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))))) ∧
      (StochL2VarSummable μ Mx MxPrev My s →
        (Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) ∧
          Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
            atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
            atTop (𝓝 0))) ∧
          (∀ {sMin : ℝ}, 0 < sMin → (∀ k, sMin ≤ s k) →
            Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) ∧
              Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
              (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (y k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
              (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (x k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)))))) ∧
    (3 < α →
      (StochVarSummable ℱ μ Mx MxPrev My s →
        ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
      (StochL2VarSummable μ Mx MxPrev My s →
        Summable (fun k : ℕ ↦ s k * (k : ℝ) * ∫ ω, (f (x k ω) - f xStar) ∂μ))) ∧
    (∀ {s₀ β₀ : ℝ}, 3 < α → (∀ k, s k = s₀) → (∀ k, β k = β₀) →
      StochL2RootSummable μ Mx MxPrev My →
      ((∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ≤ M) ∧
        BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ)) ∧
      (Summable (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2) atTop (𝓝 0))) ∧
      (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (k : ℝ) * √(∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ)) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) atTop (𝓝 0) ∧
        (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
        (fun k : ℕ ↦ ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)))) := by
  refine ⟨⟨fun hvar ↦ stoch_obj_ae_rate_O hprob halg hvar hxStar,
    fun k hk ↦ stoch_obj_exp_rate hprob halg hxStar hk⟩,
    ⟨fun hvar ↦ ⟨⟨stoch_condGrad_ae_summable hprob halg hvar,
        stoch_grad_ae_o_of_varSummable hprob halg hvar⟩,
        fun hsMin hs_low ↦
          ⟨stoch_condGrad_ae_summable_of_step_bddBelow hprob halg hvar hsMin hs_low,
            stoch_grad_ae_o_of_step_bddBelow_of_varSummable hprob halg hvar hsMin hs_low⟩⟩,
      fun hL2 ↦ ⟨stoch_grad_exp_summable_and_ae_o hprob halg hL2,
        fun hsMin hs_low ↦ by
          obtain ⟨hgy, hgx, _, hay, hax⟩ :=
            stoch_grad_exp_summable_and_ae_o_of_step_bddBelow hprob halg hL2 hsMin hs_low
          exact ⟨hgy, hgx, hay, hax⟩⟩⟩,
    fun hα3 ↦ ⟨fun hvar ↦ stoch_obj_ae_summable hprob halg hvar hα3 hxStar,
      fun hL2 ↦ stoch_obj_exp_summable hprob halg hL2 hα3 hxStar⟩,
    fun hα3 hs_const hβ_const hroot ↦
      ⟨stoch_vel_exp_norm_bdd hprob halg hroot hα3 hs_const hβ_const,
        stoch_vel_sq_exp_summable_and_ae_zero hprob halg hroot hα3 hs_const hβ_const,
        stoch_fast_exp_rates hprob halg hroot hxStar hα3 hs_const hβ_const⟩⟩

/-- Unconditional constant-step S-IGAHD convergence theorem: under `3 < α`, constant step-size
`s k = s₀`, constant Hessian-driven damping `β k = β₀`, and `StochL2RootSummable`, all almost-sure
and expectation objective, gradient, and fast velocity rates hold simultaneously. -/
theorem stoch_igahd_const_step_convergence {s₀ β₀ : ℝ} (hprob : ConvexSmoothProblem f gradf L)
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hroot : StochL2RootSummable μ Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) :
    (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 *
        condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω)) ∧
      Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) ∧
      Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
      BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ∫ ω, ‖x k ω - x (k - 1) ω‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2) atTop (𝓝 0)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
        (fun k : ℕ ↦ ∫ ω, ‖x k ω - x (k - 1) ω‖ ∂μ) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ))) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hL2 := hroot.toStochL2VarSummable_of_const_step hs_const
  have hvar := hroot.toStochVarSummable_of_const_step (ℱ := ℱ) hs₀.le hs_const
  obtain ⟨hgy, hgx, _, _, _⟩ := stoch_grad_exp_summable_and_ae_o_of_step_bddBelow
    hprob halg hL2 hs₀ (fun k ↦ (hs_const k).symm.le)
  obtain ⟨hvel_sum, hvel_ae⟩ :=
    stoch_vel_sq_exp_summable_and_ae_zero hprob halg hroot hα3 hs_const hβ_const
  obtain ⟨_, _, _, hobj_o, hvel_o⟩ :=
    stoch_fast_exp_rates hprob halg hroot hxStar hα3 hs_const hβ_const
  exact ⟨stoch_obj_ae_rate_O hprob halg hvar hxStar,
    stoch_condGrad_ae_summable_of_step_bddBelow hprob halg hvar hs₀
      (fun k ↦ (hs_const k).symm.le),
    hgy, hgx, stoch_obj_ae_summable hprob halg hvar hα3 hxStar,
    (stoch_vel_exp_norm_bdd hprob halg hroot hα3 hs_const hβ_const).2,
    hvel_sum, hvel_ae, hobj_o, hvel_o⟩

end Theorems

section SupercriticalSatisfiability

private def supercritQuadStepY (xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  let c : ℝ := √(1 / 2) / 4 * √(1 / 2)
  xCurr + alphaCoeff 4 k * (xCurr - xPrev) - c * xCurr + (c * (1 - 1 / (k : ℝ))) * xPrev

private def supercritQuadPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 =>
      let p := supercritQuadPair m
      let yVal := supercritQuadStepY p.1 p.2 (m + 1)
      (p.2, yVal - (1 / 2 : ℝ) * yVal)

private def supercritQuadX (k : ℕ) : ℝ := (supercritQuadPair k).1

private def supercritQuadYSeq : ℕ → ℝ
  | 0 => 0
  | m + 1 => supercritQuadStepY (supercritQuadX m) (supercritQuadX (m + 1)) (m + 1)

/-- Supercritical joint satisfiability witness: on `Unit` with `Measure.dirac ()` and constant
filtration, `f z = z ^ 2 / 2` on `ℝ`, `s k = 1 / 2`, `β k = √(1 / 2) / 4`, `α = 4 > 3`, `L = 1`,
and zero stochastic gradient noise jointly satisfy `ConvexSmoothProblem`, `IsStochIGAHD`,
`StochL2RootSummable`, `3 < (4 : ℝ)`, and nontrivial initialization `x 0 () = 1`. -/
theorem supercriticalQuadStochIGAHD :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (𝒢 : ℕ → MeasurableSpace Unit) (x y Gx GxPrev : ℕ → Unit → ℝ),
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
        IsStochIGAHD ℱ 𝒢 (Measure.dirac ()) id x y Gx GxPrev y 0 0 0
          (fun _ ↦ 1 / 2) (fun _ ↦ √(1 / 2) / 4) 4 1 ∧
        StochL2RootSummable (Measure.dirac ()) (0 : ℕ → Unit → ℝ) 0 0 ∧
        (3 : ℝ) < 4 ∧ x 0 () = 1 := by
  obtain ⟨_, _, hprob, _, _, _⟩ := trivialQuadInexactIGAHD
  let mU : MeasurableSpace Unit := inferInstance
  refine ⟨⟨fun _ ↦ mU, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩, fun _ ↦ mU,
    fun k _ ↦ supercritQuadX k, fun k _ ↦ supercritQuadYSeq k, fun k _ ↦ supercritQuadX k,
    fun k _ ↦ supercritQuadX (k - 1), hprob, ?_,
    by rw [stochL2RootSummable_iff_summable]; simp [summable_zero], by norm_num, rfl⟩
  have hβ : ∀ _ : ℕ, 0 < √(1 / 2 : ℝ) / 4 ∧ √(1 / 2 : ℝ) / 4 < √(1 / 2 : ℝ) / 2 := fun _ ↦ by
    have hsqrt : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    exact ⟨by positivity, by linarith⟩
  refine ⟨by norm_num, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl, hβ,
    fun k hk _ ↦ ?_, fun k hk _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_zero,
    fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero,
    memLp_const (supercritQuadX 0), fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun k ↦ by
      rw [show (fun ω : Unit ↦ ⟪(0 : ℕ → Unit → ℝ) k ω, (0 : ℕ → Unit → ℝ) k ω⟫_ℝ) = 0 by
        ext; simp]; simp⟩
  · rcases k with _ | m; · omega
    rw [show supercritQuadYSeq (m + 1) =
      supercritQuadStepY (supercritQuadX m) (supercritQuadX (m + 1)) (m + 1) from rfl,
      Nat.add_sub_cancel]
    change supercritQuadX (m + 1) + alphaCoeff 4 (m + 1) *
        (supercritQuadX (m + 1) - supercritQuadX m) -
      (√(1 / 2) / 4 * √(1 / 2)) * supercritQuadX (m + 1) +
      (√(1 / 2) / 4 * √(1 / 2) * (1 - 1 / ((m + 1 : ℕ) : ℝ))) * supercritQuadX m = _
    simp [smul_eq_mul]
  · rcases k with _ | m; · omega
    change (supercritQuadPair (m + 1)).2 = _
    rw [show (supercritQuadPair (m + 1)).2 =
      supercritQuadYSeq (m + 1) - (1 / 2 : ℝ) * supercritQuadYSeq (m + 1) from rfl]
    simp [smul_eq_mul]

end SupercriticalSatisfiability
end MasterStochasticConvergence

end Papers.arxiv_2509_19561

end
