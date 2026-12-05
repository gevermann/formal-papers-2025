module

/- Source paper attribution (adapted work):
   Adapted from: Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   "Genuine and spurious bistability in a simple epidemic model with waning immunity",
   arXiv:2511.09196 (v1), https://arxiv.org/abs/2511.09196.
   Copyright (c) 2025 Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2511_09196.Hypoexponential
public import Papers.arxiv_2511_09196.StructuredModel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Distributed Delay Differential Equations and Linear-Chain ODE Approximations

This module formalizes the distributed delay differential equation (DDE) formulation and the
Erlang and two-rate hypoexponential linear-chain ordinary differential equation (ODE) systems from
Sections 3, 3.1, and 3.2 of Francesca Scarabel, Harry Coldwell, and Tyler Cassidy, *Genuine and
spurious bistability in a simple epidemic model with waning immunity* (`arXiv:2511.09196v1`):

1. **Past-history representations and initial conditions**: Expressing `totalInfected` and
   `forceOfInfection` along characteristic cohort densities for `s ≤ 0` in terms of the initial
   infection-age profile `ϕ₀ = initialDistOfHistory K bInc` and survival ratios
   `survivalProb K a / survivalProb K (a - s)`, together with the `t = 0` initial conditions.
2. **Distributed DDEs for total infected and force of infection**: Differentiating renewal
   convolutions over `(0, ∞)` via parametric differentiation and improper integration by parts to
   derive the distributed DDE for `I(t)` with general sojourn density `K`, the distributed DDE
   for `Λ(t)` with general differentiable infectivity `β(a)`, and its reduction for exponentially
   waning infectivity `β(a) = β₀ exp(-k_d a)`.
3. **Erlang linear-chain ODE approximations**: Defining `erlangInfectedStage` and
   `erlangForceStage` and proving both the exit-flux linear-chain ODEs and their rate-normalized
   compartment-occupancy corollaries (`b⁻¹ * I_{n,E}` and `b⁻¹ * L_{n,E}`).
4. **Hypoexponential linear-chain ODE approximations**: Defining `hypoInfectedStage` and
   `hypoForceStage`, proving the general `N`-stage linear-chain ODE recurrences for any positive
   rate vector `r : Fin N → ℝ`, and instantiating them on `twoRateFamily j τ` (`1 < j`, `0 < τ`)
   for both `2 < twoRateCount j` and `twoRateCount j = 2`.

## Main declarations

* `Papers.arxiv_2511_09196.totalInfected_characteristicDensity_of_nonpos`
* `Papers.arxiv_2511_09196.forceOfInfection_characteristicDensity_of_nonpos`
* `Papers.arxiv_2511_09196.totalInfected_characteristicDensity_zero`
* `Papers.arxiv_2511_09196.forceOfInfection_characteristicDensity_zero`
* `Papers.arxiv_2511_09196.hasDerivAt_totalInfected_characteristicDensity`
* `Papers.arxiv_2511_09196.hasDerivAt_forceOfInfection_characteristicDensity`
* `Papers.arxiv_2511_09196.hasDerivAt_forceOfInfection_expInfectivity`
* `Papers.arxiv_2511_09196.erlangInfectedStage`, `Papers.arxiv_2511_09196.erlangForceStage`
* `Papers.arxiv_2511_09196.hasDerivAt_erlangInfectedStage_one`
* `Papers.arxiv_2511_09196.hasDerivAt_erlangInfectedStage_succ`
* `Papers.arxiv_2511_09196.hasDerivAt_erlangForceStage_one`
* `Papers.arxiv_2511_09196.hasDerivAt_erlangForceStage_succ`
* `Papers.arxiv_2511_09196.hypoInfectedStage`, `Papers.arxiv_2511_09196.hypoForceStage`
* `Papers.arxiv_2511_09196.hasDerivAt_hypoInfectedStage_one`
* `Papers.arxiv_2511_09196.hasDerivAt_hypoInfectedStage_succ`
* `Papers.arxiv_2511_09196.hasDerivAt_hypoForceStage_one`
* `Papers.arxiv_2511_09196.hasDerivAt_hypoForceStage_succ`
* `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoInfectedStage_one_of_two_lt`
* `Papers.arxiv_2511_09196.hasDerivAt_twoRateHypoInfectedStage_one_of_eq_two`

## Source correspondence

* `main.tex`, Section 3 (`\label{Sec:ODEApproximations}`,
  lines 278–325), `\label{Eq:InfectedDistributeDDE}`, `\label{Eq:LambdaGenericDE-GenericBeta}`,
  `\label{Eq:IHistory}`, `\label{Eq:LambdaHistory}`, `\label{Eq:LambdaGenericDE}`:
  `totalInfected_characteristicDensity_of_nonpos`,
  `forceOfInfection_characteristicDensity_of_nonpos`,
  `hasDerivAt_totalInfected_characteristicDensity`,
  `hasDerivAt_forceOfInfection_characteristicDensity`, `hasDerivAt_forceOfInfection_expInfectivity`.
* `main.tex`, Section 3.1 (lines 342–376),
  `\label{Eq:ErlangApproximationInfectedDistributeDDE}`, `\label{Eq:InE-Erlang}`,
  `\label{Eq:InfectedErlangDE}`, `\label{Eq:LnE-Erlang}`, `\label{Eq:LambdaErlangDE}`:
  `erlangInfectedStage`, `erlangForceStage`, `hasDerivAt_erlangInfectedStage_one`,
  `hasDerivAt_erlangInfectedStage_succ`, `hasDerivAt_erlangForceStage_one`,
  `hasDerivAt_erlangForceStage_succ`.
* `main.tex`, Section 3.2 (lines 398–435),
  `\label{Eq:InE-hypo}`, `\label{Eq:InfectedHypoODE}`, `\label{Eq:LnE-hypo}`,
  `\label{Eq:LambdaHypoODE}`: `hypoInfectedStage`, `hypoForceStage`,
  `hasDerivAt_hypoInfectedStage_one`, `hasDerivAt_hypoInfectedStage_succ`,
  `hasDerivAt_hypoForceStage_one`, `hasDerivAt_hypoForceStage_succ`,
  `hasDerivAt_twoRateHypoInfectedStage_one_of_two_lt`,
  `hasDerivAt_twoRateHypoInfectedStage_one_of_eq_two`, `totalInfected_characteristicDensity_zero`,
  `forceOfInfection_characteristicDensity_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2511_09196

/-! ### 1. History functions and initial conditions -/

/-- Past-history representation of the total infected population `I(s)` for `s ≤ 0` in terms of
the initial infection-age distribution `ϕ₀ = initialDistOfHistory K bInc`. -/
theorem totalInfected_characteristicDensity_of_nonpos {K bInc : ℝ → ℝ}
    (hSpos : ∀ a > 0, 0 < survivalProb K a) {s : ℝ} (hs : s ≤ 0) :
    totalInfected (characteristicDensity K bInc) s =
      ∫ a in Ioi 0, initialDistOfHistory K bInc (a - s) *
        (survivalProb K a / survivalProb K (a - s)) := by
  rw [totalInfected_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
  have has : 0 < a - s := by linarith [mem_Ioi.mp ha]
  have hSnz : survivalProb K (a - s) ≠ 0 := (hSpos (a - s) has).ne'
  have hneg : -(a - s) = s - a := by ring
  rw [characteristicDensity_def, initialDistOfHistory_def, hneg, mul_assoc,
    mul_div_cancel₀ _ hSnz]

/-- Past-history representation of the force of infection `Λ(s)` for `s ≤ 0` in terms of the
initial infection-age distribution `ϕ₀ = initialDistOfHistory K bInc`. -/
theorem forceOfInfection_characteristicDensity_of_nonpos {β K bInc : ℝ → ℝ}
    (hSpos : ∀ a > 0, 0 < survivalProb K a) {s : ℝ} (hs : s ≤ 0) :
    forceOfInfection β (characteristicDensity K bInc) s =
      ∫ a in Ioi 0, initialDistOfHistory K bInc (a - s) * β a *
        (survivalProb K a / survivalProb K (a - s)) := by
  rw [forceOfInfection_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
  have has : 0 < a - s := by linarith [mem_Ioi.mp ha]
  have hSnz : survivalProb K (a - s) ≠ 0 := (hSpos (a - s) has).ne'
  have hneg : -(a - s) = s - a := by ring
  rw [characteristicDensity_def, initialDistOfHistory_def, hneg]
  calc β a * (bInc (s - a) * survivalProb K a)
      = bInc (s - a) * (survivalProb K (a - s) * (survivalProb K a / survivalProb K (a - s))) *
          β a := by rw [mul_div_cancel₀ _ hSnz]; ring
    _ = bInc (s - a) * survivalProb K (a - s) * β a *
          (survivalProb K a / survivalProb K (a - s)) := by ring

/-- At `t = 0`, the total infected fraction equals
`∫ a in Ioi 0, initialDistOfHistory K bInc a`. -/
@[simp, grind =]
theorem totalInfected_characteristicDensity_zero (K bInc : ℝ → ℝ) :
    totalInfected (characteristicDensity K bInc) 0 =
      ∫ a in Ioi 0, initialDistOfHistory K bInc a := by
  rw [totalInfected_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ characteristicDensity_zero_left K bInc a

/-- At `t = 0`, the force of infection equals
`∫ a in Ioi 0, initialDistOfHistory K bInc a * β a`. -/
@[simp, grind =]
theorem forceOfInfection_characteristicDensity_zero (β K bInc : ℝ → ℝ) :
    forceOfInfection β (characteristicDensity K bInc) 0 =
      ∫ a in Ioi 0, initialDistOfHistory K bInc a * β a := by
  rw [forceOfInfection_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [characteristicDensity_zero_left, mul_comm]

/-! ### 2. Differentiation and integration by parts for renewal convolutions -/

private lemma integrableOn_shift_mul {f g : ℝ → ℝ} {M : ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ s, ‖f s‖ ≤ M) (hg_int : IntegrableOn g (Ioi 0)) (t : ℝ) :
    IntegrableOn (fun a ↦ f (t - a) * g a) (Ioi 0) :=
  hg_int.bdd_mul
    ((hf_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).restrict)
    (Filter.Eventually.of_forall fun a ↦ hf_bdd (t - a))

private lemma hasDerivAt_integral_Ioi_sub_mul {bInc bInc' g g' : ℝ → ℝ} {g₀ M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁)
    (hg_int : IntegrableOn g (Ioi 0)) (hg'_int : IntegrableOn g' (Ioi 0))
    (hg_deriv : ∀ a > 0, HasDerivAt g (g' a) a)
    (hg_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 g₀)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * g a)
      (bInc t * g₀ + ∫ a in Ioi 0, bInc (t - a) * g' a) t := by
  have hb_cont : Continuous bInc := Differentiable.continuous fun s ↦ (hb s).differentiableAt
  have hb'_meas : AEStronglyMeasurable bInc' volume :=
    (aestronglyMeasurable_deriv bInc volume).congr
      (Filter.Eventually.of_forall fun s ↦ (hb s).deriv)
  have hdiff_F : ∀ a ∈ Ioi (0 : ℝ), ∀ τ ∈ univ,
      HasDerivAt (fun x ↦ bInc (x - a) * g a) (bInc' (τ - a) * g a) τ := by
    intro a _ τ _
    have hsub : HasDerivAt (fun x : ℝ ↦ x - a) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const a
    have hcomp : HasDerivAt (fun x ↦ bInc (x - a)) (bInc' (τ - a)) τ := by
      simpa only [Function.comp_def, mul_one] using (hb (τ - a)).comp τ hsub
    exact hcomp.mul_const (g a)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun τ a ↦ bInc (τ - a) * g a) (F' := fun τ a ↦ bInc' (τ - a) * g a)
    (bound := fun a ↦ M₁ * ‖g a‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun τ ↦
      (integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hg_int τ).aestronglyMeasurable)
    (integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hg_int t)
    (integrableOn_shift_mul hb'_meas hb'_bdd hg_int t).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun a _ τ _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb'_bdd (τ - a)) (norm_nonneg (g a)))
    (hg_int.norm.const_mul M₁) ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ hdiff_F a ha)
  let u : ℝ → ℝ := fun a ↦ bInc (t - a)
  let u' : ℝ → ℝ := fun a ↦ -bInc' (t - a)
  have hu : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt u (u' a) a := fun a _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) a := by
      simpa using (hasDerivAt_id a).const_sub t
    simpa only [u, u', Function.comp_def, mul_neg, mul_one] using (hb (t - a)).comp a hsub
  have huv_int : IntegrableOn (u * g) (Ioi 0) :=
    integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hg_int t
  have huv'_int : IntegrableOn (u * g') (Ioi 0) :=
    integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hg'_int t
  have hu'v_int : IntegrableOn (u' * g) (Ioi 0) := by
    simpa [u', Pi.mul_def, neg_mul] using (integrableOn_shift_mul hb'_meas hb'_bdd hg_int t).neg
  have h_infty : Filter.Tendsto (u * g) Filter.atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun a ha ↦ (hu a ha).mul (hg_deriv a ha)) (hu'v_int.add huv'_int) huv_int
  have h_zero : Filter.Tendsto (u * g) (𝓝[>] 0) (𝓝 (bInc t * g₀)) := by
    have hc : ContinuousAt u 0 := (hb_cont.comp (continuous_const.sub continuous_id)).continuousAt
    have hu0 : Filter.Tendsto u (𝓝[>] 0) (𝓝 (bInc t)) := by
      simpa [u] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hu0.mul hg_zero
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hg_deriv huv'_int hu'v_int h_zero h_infty
  have hibp' : ∫ a in Ioi 0, bInc' (t - a) * g a =
      bInc t * g₀ + ∫ a in Ioi 0, bInc (t - a) * g' a := by
    have hneg : ∫ a in Ioi 0, u' a * g a = -∫ a in Ioi 0, bInc' (t - a) * g a := by
      simp only [u', neg_mul]
      exact integral_neg fun a ↦ bInc' (t - a) * g a
    dsimp only [u] at hibp
    rw [hneg] at hibp
    linarith
  have hparam_deriv : HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * g a)
      (∫ a in Ioi 0, bInc' (t - a) * g a) t := hparam.2
  rwa [hibp'] at hparam_deriv

private lemma hasDerivAt_Ioi_scale_sub_mul {bInc bInc' g : ℝ → ℝ} {c g₀ M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁)
    (hg_int : IntegrableOn g (Ioi 0))
    (hg_deriv : ∀ a > 0, HasDerivAt g (c * g a) a)
    (hg_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 g₀)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * g a)
      (g₀ * bInc t + c * ∫ a in Ioi 0, bInc (t - a) * g a) t := by
  have hd := hasDerivAt_integral_Ioi_sub_mul hb hb_bdd hb'_bdd hg_int (hg_int.const_mul c)
    hg_deriv hg_zero t
  have hmul : ∫ a in Ioi 0, bInc (t - a) * (c * g a) = c * ∫ a in Ioi 0, bInc (t - a) * g a := by
    rw [show (fun a ↦ bInc (t - a) * (c * g a)) = fun a ↦ c * (bInc (t - a) * g a) by ext a; ring,
      integral_const_mul]
  rwa [hmul, mul_comm (bInc t) g₀] at hd

private lemma hasDerivAt_Ioi_diff_sub_mul {bInc bInc' g gm1 : ℝ → ℝ} {μ k_d M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁)
    (hg_int : IntegrableOn g (Ioi 0)) (hgm1_int : IntegrableOn gm1 (Ioi 0))
    (hg_deriv : ∀ a > 0, HasDerivAt g (μ * (gm1 a - g a) - k_d * g a) a)
    (hg_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 0)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * g a)
      (μ * ((∫ a in Ioi 0, bInc (t - a) * gm1 a) - ∫ a in Ioi 0, bInc (t - a) * g a) -
        k_d * ∫ a in Ioi 0, bInc (t - a) * g a) t := by
  have hd := hasDerivAt_integral_Ioi_sub_mul hb hb_bdd hb'_bdd hg_int
    (((hgm1_int.sub hg_int).const_mul μ).sub (hg_int.const_mul k_d)) hg_deriv hg_zero t
  have hb_cont : Continuous bInc := Differentiable.continuous fun s ↦ (hb s).differentiableAt
  have h1 := integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hgm1_int t
  have h2 := integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hg_int t
  have hc : (fun a ↦ bInc (t - a) * (μ * (gm1 a - g a) - k_d * g a)) =
      fun a ↦ μ * (bInc (t - a) * gm1 a - bInc (t - a) * g a) - k_d * (bInc (t - a) * g a) := by
    ext a; ring
  have hsub1 : IntegrableOn (fun a ↦ μ * (bInc (t - a) * gm1 a - bInc (t - a) * g a)) (Ioi 0) :=
    (h1.sub h2).const_mul μ
  have hsub2 : IntegrableOn (fun a ↦ k_d * (bInc (t - a) * g a)) (Ioi 0) := h2.const_mul k_d
  simp only [Pi.sub_apply] at hd
  rwa [mul_zero, zero_add, hc, integral_sub hsub1 hsub2,
    integral_const_mul, integral_const_mul, integral_sub h1 h2] at hd

/-! ### 3. Distributed DDEs for `I(t)` and `Λ(t)` -/

/-- Distributed delay differential equation (`\label{Eq:InfectedDistributeDDE}`) for the total
infected population `I(t) = totalInfected (characteristicDensity K bInc) t`:
`I'(t) = bInc(t) - ∫₀^∞ bInc(t - a) K(a) da`. -/
theorem hasDerivAt_totalInfected_characteristicDensity
    {K bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hK : IsDurationPDF K) (hKcont : ContinuousOn K (Ioi 0))
    (hSurvInt : IntegrableOn (survivalProb K) (Ioi 0))
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (totalInfected (characteristicDensity K bInc))
      (bInc t - ∫ a in Ioi 0, bInc (t - a) * K a) t := by
  have heq : totalInfected (characteristicDensity K bInc) =
      fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * survivalProb K a := by
    ext τ; rw [totalInfected_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by rw [characteristicDensity_def]
  rw [heq]
  have hS_zero : Filter.Tendsto (survivalProb K) (𝓝[>] 0) (𝓝 1) := by
    have hc := (continuousOn_survivalProb hK 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [survivalProb_zero] at hc
  have hd := hasDerivAt_integral_Ioi_sub_mul hb hb_bdd hb'_bdd hSurvInt hK.integrableOn.neg
    (fun a ha ↦ hasDerivAt_survivalProb hK ha (hKcont.continuousAt (Ioi_mem_nhds ha)))
    hS_zero t
  have hneg : ∫ a in Ioi 0, bInc (t - a) * (-K) a = -∫ a in Ioi 0, bInc (t - a) * K a := by
    simp only [Pi.neg_apply, mul_neg]; exact integral_neg fun a ↦ bInc (t - a) * K a
  rwa [mul_one, hneg, ← sub_eq_add_neg] at hd

/-- Distributed delay differential equation (`\label{Eq:LambdaGenericDE-GenericBeta}`) for the
force of infection `Λ(t) = forceOfInfection β (characteristicDensity K bInc) t` with general
differentiable infectivity `β`:
`Λ'(t) = β(0) bInc(t) + ∫₀^∞ bInc(t - a) [β'(a) ℱ(a) - β(a) K(a)] da`. -/
theorem hasDerivAt_forceOfInfection_characteristicDensity
    {β β' K bInc bInc' : ℝ → ℝ} {M₀ M₁ B₀ B₁ : ℝ}
    (hK : IsDurationPDF K) (hKcont : ContinuousOn K (Ioi 0))
    (hSurvInt : IntegrableOn (survivalProb K) (Ioi 0))
    (hβ_cont0 : ContinuousWithinAt β (Ici 0) 0)
    (hβ_deriv : ∀ a > 0, HasDerivAt β (β' a) a)
    (hβ_bdd : ∀ a ≥ 0, ‖β a‖ ≤ B₀) (hβ'_bdd : ∀ a > 0, ‖β' a‖ ≤ B₁)
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (forceOfInfection β (characteristicDensity K bInc))
      (β 0 * bInc t + ∫ a in Ioi 0, bInc (t - a) * (β' a * survivalProb K a - β a * K a)) t := by
  have heq : forceOfInfection β (characteristicDensity K bInc) =
      fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * (β a * survivalProb K a) := by
    ext τ; rw [forceOfInfection_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    rw [characteristicDensity_def]; ring
  rw [heq]
  have hβ_meas : AEStronglyMeasurable β (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable
      (fun a ha ↦ (hβ_deriv a ha).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hβ'_meas : AEStronglyMeasurable β' (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_deriv β volume).restrict.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ (hβ_deriv a ha).deriv)
  have hβ_ae : ∀ᵐ a ∂volume.restrict (Ioi 0), ‖β a‖ ≤ B₀ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ hβ_bdd a (mem_Ioi.mp ha).le
  have hg_int : IntegrableOn (fun a ↦ β a * survivalProb K a) (Ioi 0) :=
    hSurvInt.bdd_mul hβ_meas hβ_ae
  have hg'_int : IntegrableOn (fun a ↦ β' a * survivalProb K a - β a * K a) (Ioi 0) :=
    (hSurvInt.bdd_mul hβ'_meas
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ hβ'_bdd a ha)).sub
      (hK.integrableOn.bdd_mul hβ_meas hβ_ae)
  have hg_deriv : ∀ a > 0,
      HasDerivAt (fun x ↦ β x * survivalProb K x) (β' a * survivalProb K a - β a * K a) a := by
    intro a ha
    have hprod := (hβ_deriv a ha).fun_mul
      (hasDerivAt_survivalProb hK ha (hKcont.continuousAt (Ioi_mem_nhds ha)))
    simpa only [mul_neg, ← sub_eq_add_neg] using hprod
  have hg_zero : Filter.Tendsto (fun a ↦ β a * survivalProb K a) (𝓝[>] 0) (𝓝 (β 0)) := by
    have hS0 : Filter.Tendsto (survivalProb K) (𝓝[>] 0) (𝓝 1) := by
      have hc := (continuousOn_survivalProb hK 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [survivalProb_zero] at hc
    simpa only [mul_one] using
      (hβ_cont0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).mul hS0
  have hd := hasDerivAt_integral_Ioi_sub_mul hb hb_bdd hb'_bdd hg_int hg'_int hg_deriv hg_zero t
  simpa only [mul_comm (bInc t) (β 0)] using hd

private lemma continuous_expInfectivity (β₀ k_d : ℝ) : Continuous (expInfectivity β₀ k_d) := by
  rw [show expInfectivity β₀ k_d = fun a ↦ β₀ * Real.exp (-(k_d * a)) by
    ext a; rw [expInfectivity_def]]
  fun_prop

private lemma norm_expInfectivity_le {β₀ k_d a : ℝ} (hk : 0 ≤ k_d) (ha : 0 ≤ a) :
    ‖expInfectivity β₀ k_d a‖ ≤ |β₀| := by
  rw [expInfectivity_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg β₀) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Distributed delay differential equation (`\label{Eq:LambdaGenericDE}`) for the force of
infection under exponentially waning infectivity `β(a) = β₀ exp(-k_d a)` (`0 ≤ k_d`):
`Λ'(t) = β₀ bInc(t) - k_d Λ(t) - ∫₀^∞ bInc(t - a) β(a) K(a) da`. -/
theorem hasDerivAt_forceOfInfection_expInfectivity
    {β₀ k_d : ℝ} (hk : 0 ≤ k_d) {K bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hK : IsDurationPDF K) (hKcont : ContinuousOn K (Ioi 0))
    (hSurvInt : IntegrableOn (survivalProb K) (Ioi 0))
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (forceOfInfection (expInfectivity β₀ k_d) (characteristicDensity K bInc))
      (β₀ * bInc t -
        k_d * forceOfInfection (expInfectivity β₀ k_d) (characteristicDensity K bInc) t -
        ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * K a) t := by
  have hβ_cont := continuous_expInfectivity β₀ k_d
  have hβ_ae : ∀ᵐ a ∂volume.restrict (Ioi 0), ‖expInfectivity β₀ k_d a‖ ≤ |β₀| :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ norm_expInfectivity_le hk (mem_Ioi.mp ha).le
  have hd := hasDerivAt_forceOfInfection_characteristicDensity hK hKcont hSurvInt
    hβ_cont.continuousWithinAt (fun a _ ↦ hasDerivAt_expInfectivity β₀ k_d a)
    (fun _ ha ↦ norm_expInfectivity_le hk ha)
    (fun a ha ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (norm_expInfectivity_le hk ha.le) hk)
    hb hb_bdd hb'_bdd t
  rw [expInfectivity_zero] at hd
  have hb_cont : Continuous bInc := Differentiable.continuous fun s ↦ (hb s).differentiableAt
  have hint1 : IntegrableOn
      (fun a ↦ bInc (t - a) * (-k_d * expInfectivity β₀ k_d a * survivalProb K a)) (Ioi 0) := by
    rw [show (fun a ↦ bInc (t - a) * (-k_d * expInfectivity β₀ k_d a * survivalProb K a)) =
        fun a ↦ (-k_d) * (expInfectivity β₀ k_d a * (bInc (t - a) * survivalProb K a)) by
        ext a; ring]
    exact ((integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hSurvInt t).bdd_mul
      hβ_cont.aestronglyMeasurable hβ_ae).const_mul (-k_d)
  have hint2 : IntegrableOn (fun a ↦ bInc (t - a) * (expInfectivity β₀ k_d a * K a)) (Ioi 0) := by
    rw [show (fun a ↦ bInc (t - a) * (expInfectivity β₀ k_d a * K a)) =
        fun a ↦ expInfectivity β₀ k_d a * (bInc (t - a) * K a) by ext a; ring]
    exact (integrableOn_shift_mul hb_cont.aestronglyMeasurable hb_bdd hK.integrableOn t).bdd_mul
      hβ_cont.aestronglyMeasurable hβ_ae
  have hsplit : ∫ a in Ioi 0, bInc (t - a) *
      (-k_d * expInfectivity β₀ k_d a * survivalProb K a - expInfectivity β₀ k_d a * K a) =
      -k_d * forceOfInfection (expInfectivity β₀ k_d) (characteristicDensity K bInc) t -
        ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * K a := by
    rw [show (fun a ↦ bInc (t - a) *
          (-k_d * expInfectivity β₀ k_d a * survivalProb K a - expInfectivity β₀ k_d a * K a)) =
        fun a ↦ bInc (t - a) * (-k_d * expInfectivity β₀ k_d a * survivalProb K a) -
          bInc (t - a) * (expInfectivity β₀ k_d a * K a) by ext a; ring,
      integral_sub hint1 hint2]
    have h1 : ∫ a in Ioi 0, bInc (t - a) * (-k_d * expInfectivity β₀ k_d a * survivalProb K a) =
        -k_d * forceOfInfection (expInfectivity β₀ k_d) (characteristicDensity K bInc) t := by
      rw [show (fun a ↦ bInc (t - a) * (-k_d * expInfectivity β₀ k_d a * survivalProb K a)) =
          fun a ↦ (-k_d) * (expInfectivity β₀ k_d a * characteristicDensity K bInc t a) by
          ext a; rw [characteristicDensity_def]; ring,
        integral_const_mul, forceOfInfection_def]
    have h2 : ∫ a in Ioi 0, bInc (t - a) * (expInfectivity β₀ k_d a * K a) =
        ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * K a :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [h1, h2]
  rw [hsplit] at hd
  have halg : β₀ * bInc t + (-k_d * forceOfInfection (expInfectivity β₀ k_d)
        (characteristicDensity K bInc) t -
      ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * K a) =
      β₀ * bInc t - k_d * forceOfInfection (expInfectivity β₀ k_d)
        (characteristicDensity K bInc) t -
      ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * K a := by ring
  rwa [halg] at hd

/-! ### 4. Erlang linear-chain ODE approximations -/

/-- `n`th Erlang infected-stage exit-flux integral
`I_{n,E}(t) = ∫₀^∞ bInc(t - a) gammaPDFReal n b a da` (`\label{Eq:InE-Erlang}`). -/
def erlangInfectedStage (b : ℝ) (n : ℕ) (bInc : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, bInc (t - a) * gammaPDFReal (n : ℝ) b a

/-- Unfolding identity for `erlangInfectedStage`. -/
theorem erlangInfectedStage_def (b : ℝ) (n : ℕ) (bInc : ℝ → ℝ) (t : ℝ) :
    erlangInfectedStage b n bInc t = ∫ a in Ioi 0, bInc (t - a) * gammaPDFReal (n : ℝ) b a :=
  (rfl)

/-- `n`th Erlang force-of-infection stage integral
`L_{n,E}(t) = ∫₀^∞ bInc(t - a) expInfectivity β₀ k_d a * gammaPDFReal n b a da`
(`\label{Eq:LnE-Erlang}`). -/
def erlangForceStage (β₀ k_d b : ℝ) (n : ℕ) (bInc : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * gammaPDFReal (n : ℝ) b a

/-- Unfolding identity for `erlangForceStage`. -/
theorem erlangForceStage_def (β₀ k_d b : ℝ) (n : ℕ) (bInc : ℝ → ℝ) (t : ℝ) :
    erlangForceStage β₀ k_d b n bInc t =
      ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * gammaPDFReal (n : ℝ) b a :=
  (rfl)

private lemma tendsto_gammaPDFReal_one_zero (b : ℝ) :
    Filter.Tendsto (gammaPDFReal (1 : ℝ) b) (𝓝[>] 0) (𝓝 b) := by
  have heq : (fun a : ℝ ↦ b * Real.exp (-(b * a))) =ᶠ[𝓝[>] 0] gammaPDFReal (1 : ℝ) b := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [gammaPDFReal, ite_eq_left (mem_Ioi.mp ha).le]
    simp [Real.rpow_one, Real.Gamma_one, Real.rpow_zero]
  have ht := (by fun_prop : ContinuousAt (fun a : ℝ ↦ b * Real.exp (-(b * a))) 0).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at ht
  exact ht.congr' heq

private lemma tendsto_gammaPDFReal_nat_zero {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    Filter.Tendsto (gammaPDFReal (n : ℝ) b) (𝓝[>] 0) (𝓝 0) := by
  have hnp : 0 < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heq : (fun a : ℝ ↦ b ^ (n : ℝ) / Real.Gamma (n : ℝ) * a ^ ((n : ℝ) - 1) *
      Real.exp (-(b * a))) =ᶠ[𝓝[>] 0] gammaPDFReal (n : ℝ) b := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [gammaPDFReal, ite_eq_left (mem_Ioi.mp ha).le]
  have hcont : ContinuousAt (fun a : ℝ ↦ b ^ (n : ℝ) / Real.Gamma (n : ℝ) *
      a ^ ((n : ℝ) - 1) * Real.exp (-(b * a))) 0 :=
    ((continuousAt_const.mul (Real.continuous_rpow_const hnp.le).continuousAt).mul (by fun_prop))
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [Real.zero_rpow hnp.ne', mul_zero, zero_mul] at ht
  exact ht.congr' heq

private lemma hasDerivAt_expInfectivity_mul {β₀ k_d : ℝ} {g : ℝ → ℝ} {d a : ℝ}
    (hg : HasDerivAt g d a) :
    HasDerivAt (fun x ↦ expInfectivity β₀ k_d x * g x)
      (expInfectivity β₀ k_d a * d - k_d * (expInfectivity β₀ k_d a * g a)) a := by
  have hprod := (hasDerivAt_expInfectivity β₀ k_d a).mul hg
  have halg : -k_d * expInfectivity β₀ k_d a * g a + expInfectivity β₀ k_d a * d =
      expInfectivity β₀ k_d a * d - k_d * (expInfectivity β₀ k_d a * g a) := by ring
  rwa [halg] at hprod

private lemma tendsto_expInfectivity_zero (β₀ k_d : ℝ) :
    Filter.Tendsto (expInfectivity β₀ k_d) (𝓝[>] 0) (𝓝 β₀) := by
  have ht := (continuous_expInfectivity β₀ k_d).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rwa [expInfectivity_zero] at ht

private lemma integrableOn_expInfectivity_mul {β₀ k_d : ℝ} (hk : 0 ≤ k_d) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun a ↦ expInfectivity β₀ k_d a * g a) (Ioi 0) :=
  hg.bdd_mul (c := |β₀|) (continuous_expInfectivity β₀ k_d).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ha ↦
      norm_expInfectivity_le hk (mem_Ioi.mp ha).le)

private lemma hasDerivAt_Ioi_expInfectivity_scale_sub_mul
    (β₀ : ℝ) {k_d r₀ : ℝ} (hk : 0 ≤ k_d) {g : ℝ → ℝ} {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁)
    (hg_int : IntegrableOn g (Ioi 0))
    (hg_deriv : ∀ a > 0, HasDerivAt g (-r₀ * g a) a)
    (hg_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 r₀)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * expInfectivity β₀ k_d a * g a)
      (r₀ * β₀ * bInc t - (r₀ + k_d) *
        ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * g a) t := by
  have hcongr : (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * (expInfectivity β₀ k_d a * g a)) =
      fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * expInfectivity β₀ k_d a * g a := by
    ext τ; exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
  have hd := hasDerivAt_Ioi_scale_sub_mul hb hb_bdd hb'_bdd
    (integrableOn_expInfectivity_mul hk hg_int)
    (fun a ha ↦ by
      have h1 := hasDerivAt_expInfectivity_mul (β₀ := β₀) (k_d := k_d) (hg_deriv a ha)
      have halg : expInfectivity β₀ k_d a * (-r₀ * g a) - k_d * (expInfectivity β₀ k_d a * g a) =
          -(r₀ + k_d) * (expInfectivity β₀ k_d a * g a) := by ring
      rwa [halg] at h1)
    ((tendsto_expInfectivity_zero β₀ k_d).mul hg_zero) t
  rw [hcongr, congrFun hcongr t] at hd
  have halg : β₀ * r₀ * bInc t + -(r₀ + k_d) *
      ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * g a =
      r₀ * β₀ * bInc t - (r₀ + k_d) *
        ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * g a := by ring
  rwa [halg] at hd

private lemma hasDerivAt_Ioi_expInfectivity_diff_sub_mul
    (β₀ : ℝ) {k_d μ : ℝ} (hk : 0 ≤ k_d) {g gm1 : ℝ → ℝ} {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁)
    (hg_int : IntegrableOn g (Ioi 0)) (hgm1_int : IntegrableOn gm1 (Ioi 0))
    (hg_deriv : ∀ a > 0, HasDerivAt g (μ * (gm1 a - g a)) a)
    (hg_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 0)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * expInfectivity β₀ k_d a * g a)
      (μ * ((∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * gm1 a) -
          ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * g a) -
        k_d * ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * g a) t := by
  have hcongr : ∀ h : ℝ → ℝ,
      (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * (expInfectivity β₀ k_d a * h a)) =
      fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * expInfectivity β₀ k_d a * h a := by
    intro h; ext τ; exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
  have hd := hasDerivAt_Ioi_diff_sub_mul (μ := μ) (k_d := k_d) hb hb_bdd hb'_bdd
    (integrableOn_expInfectivity_mul hk hg_int) (integrableOn_expInfectivity_mul hk hgm1_int)
    (fun a ha ↦ by
      have h1 := hasDerivAt_expInfectivity_mul (β₀ := β₀) (k_d := k_d) (hg_deriv a ha)
      have halg : expInfectivity β₀ k_d a * (μ * (gm1 a - g a)) -
          k_d * (expInfectivity β₀ k_d a * g a) =
          μ * (expInfectivity β₀ k_d a * gm1 a - expInfectivity β₀ k_d a * g a) -
          k_d * (expInfectivity β₀ k_d a * g a) := by ring
      rwa [halg] at h1)
    (by simpa using (tendsto_expInfectivity_zero β₀ k_d).mul hg_zero) t
  rwa [hcongr g, congrFun (hcongr g) t, congrFun (hcongr gm1) t] at hd

/-- First-stage Erlang ODE (`\label{Eq:InfectedErlangDE}`, `n = 1`):
`d/dt I_{1,E}(t) = b bInc(t) - b I_{1,E}(t)`. -/
theorem hasDerivAt_erlangInfectedStage_one {b : ℝ} (hb_pos : 0 < b)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (erlangInfectedStage b 1 bInc)
      (b * bInc t - b * erlangInfectedStage b 1 bInc t) t := by
  have hd := hasDerivAt_Ioi_scale_sub_mul hb hb_bdd hb'_bdd
    (isDurationPDF_gammaPDFReal zero_lt_one hb_pos).integrableOn
    (fun a ha ↦ hasDerivAt_gammaPDFReal_one b ha) (tendsto_gammaPDFReal_one_zero b) t
  have hcongr : (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * gammaPDFReal 1 b a) =
      erlangInfectedStage b 1 bInc := by ext τ; rw [erlangInfectedStage_def, Nat.cast_one]
  rw [hcongr, congrFun hcongr t] at hd
  have halg : b * bInc t + -b * erlangInfectedStage b 1 bInc t =
      b * bInc t - b * erlangInfectedStage b 1 bInc t := by ring
  rwa [halg] at hd

/-- Rate-normalized first-stage Erlang compartment ODE (`\label{Eq:InfectedErlangDE}`, `n = 1`):
`d/dt (b⁻¹ I_{1,E}(t)) = bInc(t) - b (b⁻¹ I_{1,E}(t))`. -/
theorem hasDerivAt_erlangInfectedCompartment_one {b : ℝ} (hb_pos : 0 < b)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (fun τ ↦ b⁻¹ * erlangInfectedStage b 1 bInc τ)
      (bInc t - b * (b⁻¹ * erlangInfectedStage b 1 bInc t)) t := by
  have hd := (hasDerivAt_erlangInfectedStage_one hb_pos hb hb_bdd hb'_bdd t).const_mul b⁻¹
  have hb0 : b ≠ 0 := hb_pos.ne'
  have halg : b⁻¹ * (b * bInc t - b * erlangInfectedStage b 1 bInc t) =
      bInc t - b * (b⁻¹ * erlangInfectedStage b 1 bInc t) := by field_simp
  rwa [halg] at hd

/-- Higher-stage Erlang ODE (`\label{Eq:InfectedErlangDE}`, `2 ≤ i`):
`d/dt I_{i,E}(t) = b (I_{i-1,E}(t) - I_{i,E}(t))`. -/
theorem hasDerivAt_erlangInfectedStage_succ {b : ℝ} (hb_pos : 0 < b) {i : ℕ} (hi : 2 ≤ i)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (erlangInfectedStage b i bInc)
      (b * (erlangInfectedStage b (i - 1) bInc t - erlangInfectedStage b i bInc t)) t := by
  have hi_pos : 0 < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have him1_pos : 0 < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i - 1)
  have hd := hasDerivAt_Ioi_diff_sub_mul (k_d := 0) hb hb_bdd hb'_bdd
    (isDurationPDF_gammaPDFReal hi_pos hb_pos).integrableOn
    (isDurationPDF_gammaPDFReal him1_pos hb_pos).integrableOn
    (fun a ha ↦ by simpa using hasDerivAt_gammaPDFReal_nat hi b ha)
    (tendsto_gammaPDFReal_nat_zero hi b) t
  simpa only [zero_mul, sub_zero, ← erlangInfectedStage_def] using hd

/-- First-stage Erlang force-of-infection ODE (`\label{Eq:LambdaErlangDE}`, `n = 1`):
`d/dt L_{1,E}(t) = b β₀ bInc(t) - (b + k_d) L_{1,E}(t)`. -/
theorem hasDerivAt_erlangForceStage_one {β₀ k_d b : ℝ} (hk : 0 ≤ k_d) (hb_pos : 0 < b)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (erlangForceStage β₀ k_d b 1 bInc)
      (b * β₀ * bInc t - (b + k_d) * erlangForceStage β₀ k_d b 1 bInc t) t := by
  have hd := hasDerivAt_Ioi_expInfectivity_scale_sub_mul β₀ hk hb hb_bdd hb'_bdd
    (isDurationPDF_gammaPDFReal zero_lt_one hb_pos).integrableOn
    (fun a ha ↦ hasDerivAt_gammaPDFReal_one b ha) (tendsto_gammaPDFReal_one_zero b) t
  have hcongr : (fun τ ↦ ∫ a in Ioi 0, bInc (τ - a) * expInfectivity β₀ k_d a *
      gammaPDFReal 1 b a) = erlangForceStage β₀ k_d b 1 bInc := by
    ext τ; rw [erlangForceStage_def, Nat.cast_one]
  rwa [hcongr, congrFun hcongr t] at hd

/-- Higher-stage Erlang force-of-infection ODE (`\label{Eq:LambdaErlangDE}`, `2 ≤ n`):
`d/dt L_{n,E}(t) = b (L_{n-1,E}(t) - L_{n,E}(t)) - k_d L_{n,E}(t)`. -/
theorem hasDerivAt_erlangForceStage_succ {β₀ k_d b : ℝ} (hk : 0 ≤ k_d) (hb_pos : 0 < b)
    {n : ℕ} (hn : 2 ≤ n) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (erlangForceStage β₀ k_d b n bInc)
      (b * (erlangForceStage β₀ k_d b (n - 1) bInc t - erlangForceStage β₀ k_d b n bInc t) -
        k_d * erlangForceStage β₀ k_d b n bInc t) t := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hd := hasDerivAt_Ioi_expInfectivity_diff_sub_mul β₀ hk hb hb_bdd hb'_bdd
    (isDurationPDF_gammaPDFReal hn_pos hb_pos).integrableOn
    (isDurationPDF_gammaPDFReal hnm1_pos hb_pos).integrableOn
    (fun a ha ↦ hasDerivAt_gammaPDFReal_nat hn b ha) (tendsto_gammaPDFReal_nat_zero hn b) t
  simpa only [← erlangForceStage_def] using hd

/-! ### 5. Hypoexponential linear-chain ODE approximations -/

/-- `m`th hypoexponential infected-stage exit-flux integral
`I_{m,H}(t) = ∫₀^∞ bInc(t - a) hypoStagePDF r m hm a da` (`\label{Eq:InE-hypo}`). -/
def hypoInfectedStage {N : ℕ} (r : Fin N → ℝ) (m : ℕ) (hm : m ≤ N) (bInc : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, bInc (t - a) * hypoStagePDF r m hm a

/-- Unfolding identity for `hypoInfectedStage`. -/
theorem hypoInfectedStage_def {N : ℕ} (r : Fin N → ℝ) (m : ℕ) (hm : m ≤ N) (bInc : ℝ → ℝ)
    (t : ℝ) :
    hypoInfectedStage r m hm bInc t = ∫ a in Ioi 0, bInc (t - a) * hypoStagePDF r m hm a :=
  (rfl)

/-- `m`th hypoexponential force-of-infection stage integral
`L_{m,H}(t) = ∫₀^∞ bInc(t - a) expInfectivity β₀ k_d a * hypoStagePDF r m hm a da`
(`\label{Eq:LnE-hypo}`). -/
def hypoForceStage {N : ℕ} (β₀ k_d : ℝ) (r : Fin N → ℝ) (m : ℕ) (hm : m ≤ N) (bInc : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * hypoStagePDF r m hm a

/-- Unfolding identity for `hypoForceStage`. -/
theorem hypoForceStage_def {N : ℕ} (β₀ k_d : ℝ) (r : Fin N → ℝ) (m : ℕ) (hm : m ≤ N)
    (bInc : ℝ → ℝ) (t : ℝ) :
    hypoForceStage β₀ k_d r m hm bInc t =
      ∫ a in Ioi 0, bInc (t - a) * expInfectivity β₀ k_d a * hypoStagePDF r m hm a :=
  (rfl)

/-- First-stage hypoexponential ODE (`\label{Eq:InfectedHypoODE}`, `m = 1`):
`d/dt I_{1,H}(t) = r_0 bInc(t) - r_0 I_{1,H}(t)`. -/
theorem hasDerivAt_hypoInfectedStage_one {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) (hm : 1 ≤ N)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage r 1 hm bInc)
      (r ⟨0, hm⟩ * bInc t - r ⟨0, hm⟩ * hypoInfectedStage r 1 hm bInc t) t := by
  have hd := hasDerivAt_Ioi_scale_sub_mul hb hb_bdd hb'_bdd
    (integrable_hypoStagePDF hr le_rfl hm).integrableOn
    (fun a ha ↦ hasDerivAt_hypoStagePDF_one hr hm ha) (tendsto_hypoStagePDF_one_zero hr hm) t
  rwa [← hypoInfectedStage_def, neg_mul, ← sub_eq_add_neg] at hd

/-- Higher-stage hypoexponential ODE (`\label{Eq:InfectedHypoODE}`, `2 ≤ m ≤ N`):
`d/dt I_{m,H}(t) = r_{m-1} (I_{m-1,H}(t) - I_{m,H}(t))`. -/
theorem hasDerivAt_hypoInfectedStage_succ {N m : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hi : 2 ≤ m) (hm : m ≤ N) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage r m hm bInc)
      (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ *
        (hypoInfectedStage r (m - 1) (by omega) bInc t - hypoInfectedStage r m hm bInc t)) t := by
  have hgm1_int : IntegrableOn (hypoStagePDF r (m - 1) (by omega)) (Ioi 0) :=
    (integrable_hypoStagePDF hr (by omega) (by omega : m - 1 ≤ N)).integrableOn
  have hd := hasDerivAt_Ioi_diff_sub_mul (k_d := 0) hb hb_bdd hb'_bdd
    (integrable_hypoStagePDF hr (by omega) hm).integrableOn hgm1_int
    (fun a ha ↦ by simpa using hasDerivAt_hypoStagePDF_succ hr hi hm ha)
    (tendsto_hypoStagePDF_zero hr hi hm) t
  simpa only [zero_mul, sub_zero, ← hypoInfectedStage_def] using hd

/-- Rate-normalized higher-stage hypoexponential compartment ODE (`\label{Eq:InfectedHypoODE}`,
`2 ≤ m ≤ N`): `d/dt (r_{m-1}⁻¹ I_{m,H}(t)) = I_{m-1,H}(t) - I_{m,H}(t)`. -/
theorem hasDerivAt_hypoInfectedCompartment_succ {N m : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hi : 2 ≤ m) (hm : m ≤ N) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩)⁻¹ *
        hypoInfectedStage r m hm bInc τ)
      (hypoInfectedStage r (m - 1) (by omega) bInc t - hypoInfectedStage r m hm bInc t) t := by
  set μ := r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩
  have hd := (hasDerivAt_hypoInfectedStage_succ hr hi hm hb hb_bdd hb'_bdd t).const_mul μ⁻¹
  have hμ0 : μ ≠ 0 := (hr _).ne'
  have halg : μ⁻¹ * (μ * (hypoInfectedStage r (m - 1) (by omega) bInc t -
      hypoInfectedStage r m hm bInc t)) =
      hypoInfectedStage r (m - 1) (by omega) bInc t - hypoInfectedStage r m hm bInc t := by
    field_simp
  rwa [halg] at hd

/-- First-stage hypoexponential force-of-infection ODE (`\label{Eq:LambdaHypoODE}`, `m = 1`):
`d/dt L_{1,H}(t) = r_0 β₀ bInc(t) - (r_0 + k_d) L_{1,H}(t)`. -/
theorem hasDerivAt_hypoForceStage_one (β₀ k_d : ℝ) (hk : 0 ≤ k_d) {N : ℕ} {r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) (hm : 1 ≤ N) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d r 1 hm bInc)
      (r ⟨0, hm⟩ * β₀ * bInc t - (r ⟨0, hm⟩ + k_d) * hypoForceStage β₀ k_d r 1 hm bInc t) t := by
  have hd := hasDerivAt_Ioi_expInfectivity_scale_sub_mul β₀ hk hb hb_bdd hb'_bdd
    (integrable_hypoStagePDF hr le_rfl hm).integrableOn
    (fun a ha ↦ hasDerivAt_hypoStagePDF_one hr hm ha) (tendsto_hypoStagePDF_one_zero hr hm) t
  simpa only [← hypoForceStage_def] using hd

/-- Higher-stage hypoexponential force-of-infection ODE (`\label{Eq:LambdaHypoODE}`, `2 ≤ m ≤ N`):
`d/dt L_{m,H}(t) = r_{m-1} (L_{m-1,H}(t) - L_{m,H}(t)) - k_d L_{m,H}(t)`. -/
theorem hasDerivAt_hypoForceStage_succ (β₀ k_d : ℝ) (hk : 0 ≤ k_d) {N m : ℕ} {r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) (hi : 2 ≤ m) (hm : m ≤ N) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d r m hm bInc)
      (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ *
        (hypoForceStage β₀ k_d r (m - 1) (by omega) bInc t -
          hypoForceStage β₀ k_d r m hm bInc t) -
        k_d * hypoForceStage β₀ k_d r m hm bInc t) t := by
  have hgm1_int : IntegrableOn (hypoStagePDF r (m - 1) (by omega)) (Ioi 0) :=
    (integrable_hypoStagePDF hr (by omega) (by omega : m - 1 ≤ N)).integrableOn
  have hd := hasDerivAt_Ioi_expInfectivity_diff_sub_mul β₀ hk hb hb_bdd hb'_bdd
    (integrable_hypoStagePDF hr (by omega) hm).integrableOn hgm1_int
    (fun a ha ↦ hasDerivAt_hypoStagePDF_succ hr hi hm ha) (tendsto_hypoStagePDF_zero hr hi hm) t
  simpa only [← hypoForceStage_def] using hd

private lemma hasDerivAt_hypoInfectedStage_one_of_eq {N : ℕ} {r : Fin N → ℝ} {μ : ℝ}
    (hr : ∀ i, 0 < r i) (hm : 1 ≤ N) (hr0 : r ⟨0, hm⟩ = μ) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage r 1 hm bInc)
      (μ * bInc t - μ * hypoInfectedStage r 1 hm bInc t) t :=
  hr0 ▸ hasDerivAt_hypoInfectedStage_one hr hm hb hb_bdd hb'_bdd t

private lemma hasDerivAt_hypoInfectedStage_succ_of_eq {N m : ℕ} {r : Fin N → ℝ} {μ : ℝ}
    (hr : ∀ i, 0 < r i) (hi : 2 ≤ m) (hm : m ≤ N)
    (hrm : r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ = μ)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ} (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage r m hm bInc)
      (μ * (hypoInfectedStage r (m - 1) (by omega) bInc t - hypoInfectedStage r m hm bInc t)) t :=
  hrm ▸ hasDerivAt_hypoInfectedStage_succ hr hi hm hb hb_bdd hb'_bdd t

private lemma hasDerivAt_hypoForceStage_one_of_eq (β₀ k_d : ℝ) (hk : 0 ≤ k_d) {N : ℕ}
    {r : Fin N → ℝ} {μ : ℝ} (hr : ∀ i, 0 < r i) (hm : 1 ≤ N) (hr0 : r ⟨0, hm⟩ = μ)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ} (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d r 1 hm bInc)
      (μ * β₀ * bInc t - (μ + k_d) * hypoForceStage β₀ k_d r 1 hm bInc t) t :=
  hr0 ▸ hasDerivAt_hypoForceStage_one β₀ k_d hk hr hm hb hb_bdd hb'_bdd t

private lemma hasDerivAt_hypoForceStage_succ_of_eq (β₀ k_d : ℝ) (hk : 0 ≤ k_d) {N m : ℕ}
    {r : Fin N → ℝ} {μ : ℝ} (hr : ∀ i, 0 < r i) (hi : 2 ≤ m) (hm : m ≤ N)
    (hrm : r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ = μ)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ} (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d r m hm bInc)
      (μ * (hypoForceStage β₀ k_d r (m - 1) (by omega) bInc t -
          hypoForceStage β₀ k_d r m hm bInc t) -
        k_d * hypoForceStage β₀ k_d r m hm bInc t) t :=
  hrm ▸ hasDerivAt_hypoForceStage_succ β₀ k_d hk hr hi hm hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential first-stage infected ODE when `2 < twoRateCount j` (`r 0 = λ`):
`d/dt I_{1,H}(t) = twoRateCommon j τ * bInc(t) - twoRateCommon j τ * I_{1,H}(t)`. -/
theorem hasDerivAt_twoRateHypoInfectedStage_one_of_two_lt {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ)
    (hcount : 2 < twoRateCount j) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage (twoRateFamily j τ) 1 (by omega) bInc)
      (twoRateCommon j τ * bInc t -
        twoRateCommon j τ * hypoInfectedStage (twoRateFamily j τ) 1 (by omega) bInc t) t :=
  hasDerivAt_hypoInfectedStage_one_of_eq (twoRateFamily_pos hj hτ) (by omega)
    (twoRateFamily_of_lt (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential first-stage infected ODE when `twoRateCount j = 2` (`r 0 = ν`):
`d/dt I_{1,H}(t) = twoRateNu j τ * bInc(t) - twoRateNu j τ * I_{1,H}(t)`. -/
theorem hasDerivAt_twoRateHypoInfectedStage_one_of_eq_two {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ)
    (hcount : twoRateCount j = 2) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage (twoRateFamily j τ) 1 (by omega) bInc)
      (twoRateNu j τ * bInc t -
        twoRateNu j τ * hypoInfectedStage (twoRateFamily j τ) 1 (by omega) bInc t) t :=
  hasDerivAt_hypoInfectedStage_one_of_eq (twoRateFamily_pos hj hτ) (by omega)
    (twoRateFamily_of_eq_sub_two (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential intermediate-stage infected ODE (`2 ≤ m ≤ twoRateCount j - 2`,
where `r_{m-1} = λ = twoRateCommon j τ`). -/
theorem hasDerivAt_twoRateHypoInfectedStage_common {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ)
    {m : ℕ} (hi : 2 ≤ m) (hm : m ≤ twoRateCount j - 2) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage (twoRateFamily j τ) m (by omega) bInc)
      (twoRateCommon j τ *
        (hypoInfectedStage (twoRateFamily j τ) (m - 1) (by omega) bInc t -
          hypoInfectedStage (twoRateFamily j τ) m (by omega) bInc t)) t :=
  hasDerivAt_hypoInfectedStage_succ_of_eq (twoRateFamily_pos hj hτ) hi (by omega)
    (twoRateFamily_of_lt (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential penultimate-stage infected ODE (`m = twoRateCount j - 1` when
`2 < twoRateCount j`, where `r_{n-2} = ν = twoRateNu j τ`). -/
theorem hasDerivAt_twoRateHypoInfectedStage_penultimate {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ)
    (hcount : 2 < twoRateCount j) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc)
      (twoRateNu j τ *
        (hypoInfectedStage (twoRateFamily j τ) (twoRateCount j - 2) (by omega) bInc t -
          hypoInfectedStage (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc t)) t := by
  have hd := hasDerivAt_hypoInfectedStage_succ_of_eq (m := twoRateCount j - 1)
    (twoRateFamily_pos hj hτ) (by omega) (by omega)
    (twoRateFamily_of_eq_sub_two (by dsimp; omega)) hb hb_bdd hb'_bdd t
  have hsub : twoRateCount j - 1 - 1 = twoRateCount j - 2 := by omega
  simpa only [hsub] using hd

/-- Two-rate hypoexponential final-stage infected ODE (`m = twoRateCount j`, where
`r_{n-1} = μ = twoRateMu j τ`). -/
theorem hasDerivAt_twoRateHypoInfectedStage_final {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoInfectedStage (twoRateFamily j τ) (twoRateCount j) le_rfl bInc)
      (twoRateMu j τ *
        (hypoInfectedStage (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc t -
          hypoInfectedStage (twoRateFamily j τ) (twoRateCount j) le_rfl bInc t)) t :=
  hasDerivAt_hypoInfectedStage_succ_of_eq (twoRateFamily_pos hj hτ) (two_le_twoRateCount j) le_rfl
    (twoRateFamily_of_eq_sub_one rfl) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential first-stage force-of-infection ODE when `2 < twoRateCount j`
(`r 0 = λ = twoRateCommon j τ`). -/
theorem hasDerivAt_twoRateHypoForceStage_one_of_two_lt {β₀ k_d j τ : ℝ} (hk : 0 ≤ k_d)
    (hj : 1 < j) (hτ : 0 < τ) (hcount : 2 < twoRateCount j) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d (twoRateFamily j τ) 1 (by omega) bInc)
      (twoRateCommon j τ * β₀ * bInc t -
        (twoRateCommon j τ + k_d) *
          hypoForceStage β₀ k_d (twoRateFamily j τ) 1 (by omega) bInc t) t :=
  hasDerivAt_hypoForceStage_one_of_eq β₀ k_d hk (twoRateFamily_pos hj hτ) (by omega)
    (twoRateFamily_of_lt (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential first-stage force-of-infection ODE when `twoRateCount j = 2`
(`r 0 = ν = twoRateNu j τ`). -/
theorem hasDerivAt_twoRateHypoForceStage_one_of_eq_two {β₀ k_d j τ : ℝ} (hk : 0 ≤ k_d)
    (hj : 1 < j) (hτ : 0 < τ) (hcount : twoRateCount j = 2) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d (twoRateFamily j τ) 1 (by omega) bInc)
      (twoRateNu j τ * β₀ * bInc t -
        (twoRateNu j τ + k_d) *
          hypoForceStage β₀ k_d (twoRateFamily j τ) 1 (by omega) bInc t) t :=
  hasDerivAt_hypoForceStage_one_of_eq β₀ k_d hk (twoRateFamily_pos hj hτ) (by omega)
    (twoRateFamily_of_eq_sub_two (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential intermediate-stage force-of-infection ODE
(`2 ≤ m ≤ twoRateCount j - 2`, where `r_{m-1} = λ = twoRateCommon j τ`). -/
theorem hasDerivAt_twoRateHypoForceStage_common {β₀ k_d j τ : ℝ} (hk : 0 ≤ k_d)
    (hj : 1 < j) (hτ : 0 < τ) {m : ℕ} (hi : 2 ≤ m) (hm : m ≤ twoRateCount j - 2)
    {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d (twoRateFamily j τ) m (by omega) bInc)
      (twoRateCommon j τ *
        (hypoForceStage β₀ k_d (twoRateFamily j τ) (m - 1) (by omega) bInc t -
          hypoForceStage β₀ k_d (twoRateFamily j τ) m (by omega) bInc t) -
        k_d * hypoForceStage β₀ k_d (twoRateFamily j τ) m (by omega) bInc t) t :=
  hasDerivAt_hypoForceStage_succ_of_eq β₀ k_d hk (twoRateFamily_pos hj hτ) hi (by omega)
    (twoRateFamily_of_lt (by dsimp; omega)) hb hb_bdd hb'_bdd t

/-- Two-rate hypoexponential penultimate-stage force-of-infection ODE (`m = twoRateCount j - 1`
when `2 < twoRateCount j`, where `r_{n-2} = ν = twoRateNu j τ`). -/
theorem hasDerivAt_twoRateHypoForceStage_penultimate {β₀ k_d j τ : ℝ} (hk : 0 ≤ k_d)
    (hj : 1 < j) (hτ : 0 < τ) (hcount : 2 < twoRateCount j) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc)
      (twoRateNu j τ *
        (hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j - 2) (by omega) bInc t -
          hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc t) -
        k_d * hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc t)
      t := by
  have hd := hasDerivAt_hypoForceStage_succ_of_eq β₀ k_d hk (m := twoRateCount j - 1)
    (twoRateFamily_pos hj hτ) (by omega) (by omega)
    (twoRateFamily_of_eq_sub_two (by dsimp; omega)) hb hb_bdd hb'_bdd t
  have hsub : twoRateCount j - 1 - 1 = twoRateCount j - 2 := by omega
  simpa only [hsub] using hd

/-- Two-rate hypoexponential final-stage force-of-infection ODE (`m = twoRateCount j`, where
`r_{n-1} = μ = twoRateMu j τ`). -/
theorem hasDerivAt_twoRateHypoForceStage_final {β₀ k_d j τ : ℝ} (hk : 0 ≤ k_d)
    (hj : 1 < j) (hτ : 0 < τ) {bInc bInc' : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hb : ∀ s, HasDerivAt bInc (bInc' s) s)
    (hb_bdd : ∀ s, ‖bInc s‖ ≤ M₀) (hb'_bdd : ∀ s, ‖bInc' s‖ ≤ M₁) (t : ℝ) :
    HasDerivAt (hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j) le_rfl bInc)
      (twoRateMu j τ *
        (hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j - 1) (by omega) bInc t -
          hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j) le_rfl bInc t) -
        k_d * hypoForceStage β₀ k_d (twoRateFamily j τ) (twoRateCount j) le_rfl bInc t) t :=
  hasDerivAt_hypoForceStage_succ_of_eq β₀ k_d hk (twoRateFamily_pos hj hτ)
    (two_le_twoRateCount j) le_rfl (twoRateFamily_of_eq_sub_one rfl) hb hb_bdd hb'_bdd t

end Papers.arxiv_2511_09196
