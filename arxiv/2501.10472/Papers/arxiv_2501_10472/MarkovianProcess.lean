module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Diego Krapf, "Evaluating Gaussianity of heterogeneous fractional
   Brownian motion", arXiv:2501.10472 (v2), https://arxiv.org/abs/2501.10472, DOI:
   https://doi.org/10.1088/1751-8121/adc9e5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_10472.Defs
public import PaperLib.Probability.MarkovProcess.JumpChain
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Pareto

/-!
# Dichotomous Switching Dwell Times and Stationary Markov Process Realization

Formalization of Section 4 (`\label{sec4}`, Equations 14–27) of *Evaluating Gaussianity of
heterogeneous fractional Brownian motion* (`arXiv:2501.10472v2`):

- **Dwell-time moment dichotomy (Eqs. 14–15, 23; `\label{eq:exponential}`, `\label{eq:Pareto}`)**:
  `Papers.«arxiv-2501.10472».integral_exponentialPDFReal_mul_id` proves finite mean dwell time `τ`
  for the exponential density, `Papers.«arxiv-2501.10472».gamma_neg_lt_zero` and
  `Papers.«arxiv-2501.10472».not_integrableOn_asymp_powerLaw_mul_id` cover asymptotic power-law
  tails `ψ_{PL}(t) ~ a / (|Γ(-α)| t^{1+α})`, and
  `Papers.«arxiv-2501.10472».not_integrableOn_paretoPDFReal_mul_id` proves divergence of the first
  moment for the Pareto density with `0 < α < 1`.
- **Stationary parameters and Laplace-domain identities (Eqs. 16–21, `\label{eq:t_c}`)**:
  `Papers.«arxiv-2501.10472».switchingStationaryProb_add_eq_one`,
  `Papers.«arxiv-2501.10472».inv_switchingCorrTime`,
  `Papers.«arxiv-2501.10472».laplace_exponentialPDFReal`,
  `Papers.«arxiv-2501.10472».switchingLaplaceCov_eq`, and
  `Papers.«arxiv-2501.10472».laplace_switchingCovMarkov_eq`.
- **Uniformized pure-jump Markov realization (`\label{eq:cov_D_markovian}`)**:
  `Papers.«arxiv-2501.10472».markovSwitchingInitMeasure`,
  `Papers.«arxiv-2501.10472».markovSwitchingPathMeasure`,
  `Papers.«arxiv-2501.10472».markovSwitchingProcess`,
  `Papers.«arxiv-2501.10472».isMarkovJumpProcess_markovSwitching`,
  `Papers.«arxiv-2501.10472».measurable_uncurry_markovSwitchingProcess`,
  `Papers.«arxiv-2501.10472».integral_markovSwitchingProcess`, and
  `Papers.«arxiv-2501.10472».integral_mul_markovSwitchingProcess` realize the stationary
  two-state continuous-time Markov switching process on `(ℕ → ℝ) × (ℕ → Fin 2)` via
  `ProbabilityTheory.IsMarkovJumpProcess`, establish joint measurability on `ℝ≥0 × Ω_D`, and
  prove the exact stationary mean and autocorrelation function.
-/

public section

namespace Papers.arxiv_2501_10472

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

/-! ### Dwell-Time Distributions: Exponential vs Power-Law / Pareto -/

private lemma exponentialPDFReal_eq_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    exponentialPDFReal r t = r * Real.exp (-(r * t)) := by
  have h : ENNReal.ofReal (exponentialPDFReal r t) = ENNReal.ofReal (r * Real.exp (-(r * t))) := by
    calc ENNReal.ofReal (exponentialPDFReal r t) = exponentialPDF r t := rfl
      _ = ENNReal.ofReal (r * Real.exp (-(r * t))) := exponentialPDF_of_nonneg ht
  exact (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr t) (by positivity)).mp h

private lemma paretoPDFReal_eq_of_le {t₀ α t : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (ht : t₀ ≤ t) :
    paretoPDFReal t₀ α t = α * t₀ ^ α * t ^ (-(α + 1)) := by
  have ht_nn : 0 ≤ t := ht₀.le.trans ht
  have h : ENNReal.ofReal (paretoPDFReal t₀ α t) =
      ENNReal.ofReal (α * t₀ ^ α * t ^ (-(α + 1))) := by
    calc ENNReal.ofReal (paretoPDFReal t₀ α t) = paretoPDF t₀ α t := rfl
      _ = ENNReal.ofReal (α * t₀ ^ α * t ^ (-(α + 1))) := paretoPDF_of_le ht
  exact (ENNReal.ofReal_eq_ofReal_iff (paretoPDFReal_nonneg ht₀.le hα.le t)
    (by positivity)).mp h

/-- The exponential dwell-time density `ψ_exp(t) = τ⁻¹ exp(-t / τ)` has finite mean `τ > 0`
(`\label{eq:exponential}`). -/
theorem integral_exponentialPDFReal_mul_id {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), t * exponentialPDFReal (1 / τ) t = τ := by
  have hr : 0 < 1 / τ := one_div_pos.mpr hτ
  have hcongr : EqOn (fun t : ℝ ↦ t * exponentialPDFReal (1 / τ) t)
      (fun t : ℝ ↦ (1 / τ) * (t ^ ((2 : ℝ) - 1) * Real.exp (-(1 / τ * t)))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [exponentialPDFReal_eq_of_nonneg hr ht.le]
    have hpow : t ^ ((2 : ℝ) - 1) = t := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    rw [hpow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Gamma_one, mul_one]
  rw [hG2]
  have hsq : (1 / (1 / τ)) ^ (2 : ℝ) = τ ^ (2 : ℕ) := by
    rw [one_div_one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hsq]
  field_simp [hτ.ne']

/-- For `0 < α < 1`, `Real.Gamma (-α) < 0` so `|Real.Gamma (-α)| > 0` in the power-law tail
normalization of Eq. 15. -/
theorem gamma_neg_lt_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (-α) < 0 := by
  have hrec : Real.Gamma (-α + 1) = (-α) * Real.Gamma (-α) :=
    Real.Gamma_add_one (neg_ne_zero.mpr hα0.ne')
  have hpos : 0 < Real.Gamma (-α + 1) := Real.Gamma_pos_of_pos (by linarith)
  nlinarith

/-- Any nonnegative dwell-time function `ψ` with an asymptotic power-law lower bound
`c * t^{-(1 + α)} ≤ ψ t` for `t > t₀` with `α < 1` and `c > 0` (covering Eq. 15,
`ψ_{PL}(t) ~ a / (|Γ(-α)| t^{1 + α})` for `0 < α < 1`) has a diverging first moment on `(0, ∞)`. -/
theorem not_integrableOn_asymp_powerLaw_mul_id {ψ : ℝ → ℝ} {α c t₀ : ℝ}
    (hα1 : α < 1) (hc : 0 < c) (ht₀ : 0 < t₀)
    (hψ_asymp : ∀ t > t₀, c * t ^ (-(α + 1)) ≤ ψ t) :
    ¬ IntegrableOn (fun t : ℝ ↦ t * ψ t) (Set.Ioi 0) := by
  intro hint
  have hint' : IntegrableOn (fun t : ℝ ↦ t * ψ t) (Set.Ioi t₀) :=
    hint.mono_set (Set.Ioi_subset_Ioi ht₀.le)
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Set.Ioi t₀) := by
    refine (hint'.const_mul c⁻¹).mono'
      (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ht₀.trans hx).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht₀.trans ht
      have hψt : 0 ≤ ψ t := (mul_nonneg hc.le (rpow_nonneg ht0.le _)).trans (hψ_asymp t ht)
      rw [Real.norm_of_nonneg (rpow_nonneg ht0.le (-α))]
      have hpow : t * t ^ (-(α + 1)) = t ^ (-α) := by
        calc t * t ^ (-(α + 1)) = t ^ (1 : ℝ) * t ^ (-(α + 1)) := by rw [rpow_one]
          _ = t ^ (1 + -(α + 1)) := (rpow_add ht0 1 (-(α + 1))).symm
          _ = t ^ (-α) := by ring_nf
      calc t ^ (-α) = c⁻¹ * c * (t * t ^ (-(α + 1))) := by
            rw [inv_mul_cancel₀ hc.ne', one_mul, hpow]
        _ = c⁻¹ * (t * (c * t ^ (-(α + 1)))) := by ring
        _ ≤ c⁻¹ * (t * ψ t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_asymp t ht) ht0.le)
              (inv_nonneg.mpr hc.le)
  have hlt : -α < -1 := (integrableOn_Ioi_rpow_iff ht₀).mp hrpow
  linarith

/-- The Pareto dwell-time density `ψ_PL(t) = α t₀^α t^{-(1+α)}` with `0 < α < 1` has diverging
first moment on `(0, ∞)` (`\label{eq:Pareto}`). -/
theorem not_integrableOn_paretoPDFReal_mul_id {α t₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht₀ : 0 < t₀) :
    ¬ IntegrableOn (fun t : ℝ ↦ t * paretoPDFReal t₀ α t) (Set.Ioi 0) :=
  not_integrableOn_asymp_powerLaw_mul_id hα1 (mul_pos hα0 (rpow_pos_of_pos ht₀ α)) ht₀
    fun _ ht ↦ (paretoPDFReal_eq_of_le ht₀ hα0 ht.le).ge

/-! ### Markovian Switching Parameters and Laplace-Domain Identities -/

/-- Stationary occupation probabilities satisfy `p_+ + p_- = 1`. -/
theorem switchingStationaryProb_add_eq_one {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    switchingStationaryProbPlus τPlus τMinus + switchingStationaryProbMinus τPlus τMinus = 1 := by
  rw [switchingStationaryProbPlus_def, switchingStationaryProbMinus_def, ← add_div,
    div_self (by linarith)]

/-- Stationary probability `p_+` is strictly positive when `τ_+, τ_- > 0`. -/
theorem switchingStationaryProbPlus_pos {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    0 < switchingStationaryProbPlus τPlus τMinus := by
  rw [switchingStationaryProbPlus_def]
  positivity

/-- Stationary probability `p_-` is strictly positive when `τ_+, τ_- > 0`. -/
theorem switchingStationaryProbMinus_pos {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    0 < switchingStationaryProbMinus τPlus τMinus := by
  rw [switchingStationaryProbMinus_def]
  positivity

/-- Correlation time `t_c = τ_+ τ_- / (τ_+ + τ_-)` is strictly positive when `τ_+, τ_- > 0`. -/
theorem switchingCorrTime_pos {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    0 < switchingCorrTime τPlus τMinus := by
  rw [switchingCorrTime_def]
  positivity

/-- Inverse correlation time identity `1 / t_c = 1 / τ_+ + 1 / τ_-` (`\label{eq:t_c}`). -/
theorem inv_switchingCorrTime {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    1 / switchingCorrTime τPlus τMinus = 1 / τPlus + 1 / τMinus := by
  rw [switchingCorrTime_def]
  field_simp [hτp.ne', hτm.ne', (by linarith : τPlus + τMinus ≠ 0)]
  ring

/-- Laplace transform `ψ̂(s) = 1 / (1 + τ s)` of the exponential dwell-time density. -/
theorem laplace_exponentialPDFReal {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * exponentialPDFReal (1 / τ) t =
      1 / (1 + τ * s) := by
  have hr : 0 < 1 / τ := one_div_pos.mpr hτ
  have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-s * t) * exponentialPDFReal (1 / τ) t)
      (fun t : ℝ ↦ (1 / τ) * Real.exp (-(1 / τ + s) * t)) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [exponentialPDFReal_eq_of_nonneg hr ht.le]
    calc Real.exp (-s * t) * ((1 / τ) * Real.exp (-(1 / τ * t)))
        = (1 / τ) * (Real.exp (-s * t) * Real.exp (-(1 / τ * t))) := by ring
      _ = (1 / τ) * Real.exp (-s * t + -(1 / τ * t)) := by rw [← Real.exp_add]
      _ = (1 / τ) * Real.exp (-(1 / τ + s) * t) := by ring_nf
  have hneg : -(1 / τ + s) < 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi hneg 0]
  simp only [mul_zero, Real.exp_zero]
  have h1 : 1 + τ * s ≠ 0 := by positivity
  have h2 : 1 / τ + s ≠ 0 := by positivity
  field_simp [hτ.ne', h1, h2]

private lemma renewal_laplace_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - 1 / (1 + a)) * (1 - 1 / (1 + b)) / (1 - 1 / (1 + a) * (1 / (1 + b))) =
      a * b / (a + b + a * b) := by
  have h1 : 1 + a ≠ 0 := by positivity
  have h2 : 1 + b ≠ 0 := by positivity
  have hden : a + b + a * b ≠ 0 := by positivity
  have h12 : 1 - 1 / (1 + a) * (1 / (1 + b)) ≠ 0 := by
    intro hzero
    have hmul : (1 + a) * (1 + b) = 1 := by
      have := congrArg (fun z ↦ z * ((1 + a) * (1 + b))) hzero
      field_simp [h1, h2] at this
      linarith
    nlinarith
  rw [div_eq_div_iff h12 hden]
  field_simp [h1, h2]
  ring

/-- Algebraic Laplace-domain simplification of the dichotomous Markovian covariance
`⟨D(s) D(0)⟩` (Section 4.1). -/
theorem switchingLaplaceCov_eq (DPlus DMinus : ℝ) {τPlus τMinus s : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (hs : 0 < s) :
    switchingLaplaceCov DPlus DMinus τPlus τMinus s =
      (switchingStationaryProbPlus τPlus τMinus / s) * DPlus ^ 2 +
        (switchingStationaryProbMinus τPlus τMinus / s) * DMinus ^ 2 -
        (switchingStationaryProbPlus τPlus τMinus *
          switchingStationaryProbMinus τPlus τMinus / s) *
          (DPlus - DMinus) ^ 2 * (1 + switchingCorrTime τPlus τMinus * s)⁻¹ := by
  rw [switchingLaplaceCov_def, switchingLaplaceWDiag_def, switchingLaplaceWDiag_def,
    switchingLaplaceWOffDiag_def, switchingStationaryProbPlus_def,
    switchingStationaryProbMinus_def, switchingCorrTime_def]
  have hp1 : 0 < τPlus * s := mul_pos hτp hs
  have hp2 : 0 < τMinus * s := mul_pos hτm hs
  rw [renewal_laplace_ratio hp1 hp2, renewal_laplace_ratio hp2 hp1]
  have hsum : τPlus + τMinus ≠ 0 := by positivity
  have hden1 : τPlus * s + τMinus * s + τPlus * s * (τMinus * s) ≠ 0 := by positivity
  have hden2 : τMinus * s + τPlus * s + τMinus * s * (τPlus * s) ≠ 0 := by positivity
  have htc : 1 + τPlus * τMinus / (τPlus + τMinus) * s ≠ 0 := by positivity
  field_simp [hsum, hs.ne', hden1, hden2, htc]
  ring

/-- The Laplace transform of the time-domain stationary covariance `switchingCovMarkov` agrees
with `switchingLaplaceCov` (`\label{eq:cov_D_markovian}`). -/
theorem laplace_switchingCovMarkov_eq (DPlus DMinus : ℝ) {τPlus τMinus s : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * switchingCovMarkov DPlus DMinus τPlus τMinus t =
      switchingLaplaceCov DPlus DMinus τPlus τMinus s := by
  rw [switchingLaplaceCov_eq DPlus DMinus hτp hτm hs]
  set pPlus := switchingStationaryProbPlus τPlus τMinus
  set pMinus := switchingStationaryProbMinus τPlus τMinus
  set tc := switchingCorrTime τPlus τMinus
  have htc : 0 < tc := switchingCorrTime_pos hτp hτm
  set A := pPlus * DPlus ^ 2 + pMinus * DMinus ^ 2 - pPlus * pMinus * (DPlus - DMinus) ^ 2
  set B := pPlus * pMinus * (DPlus - DMinus) ^ 2
  have hcongr : EqOn
      (fun t : ℝ ↦ Real.exp (-s * t) * switchingCovMarkov DPlus DMinus τPlus τMinus t)
      (fun t : ℝ ↦ A * Real.exp (-s * t) + B * Real.exp (-(s + 1 / tc) * t)) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [switchingCovMarkov_def, abs_of_pos ht]
    have hexp : Real.exp (-s * t) * Real.exp (-t / tc) = Real.exp (-(s + 1 / tc) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-s * t) * (pPlus * DPlus ^ 2 + pMinus * DMinus ^ 2 -
          pPlus * pMinus * (DPlus - DMinus) ^ 2 * (1 - Real.exp (-t / tc)))
        = A * Real.exp (-s * t) + B * (Real.exp (-s * t) * Real.exp (-t / tc)) := by
          dsimp only [A, B]; ring
      _ = A * Real.exp (-s * t) + B * Real.exp (-(s + 1 / tc) * t) := by rw [hexp]
  have hneg_stc : -(s + 1 / tc) < 0 := neg_neg_of_pos (by positivity)
  have hint1 : IntegrableOn (fun t : ℝ ↦ A * Real.exp (-s * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).const_mul A
  have hint2 : IntegrableOn (fun t : ℝ ↦ B * Real.exp (-(s + 1 / tc) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi hneg_stc 0).const_mul B
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -s < 0) 0,
    integral_exp_mul_Ioi hneg_stc 0]
  simp only [mul_zero, Real.exp_zero]
  dsimp only [A, B]
  have h1tc : 1 + tc * s ≠ 0 := by positivity
  have hs1tc : s + 1 / tc ≠ 0 := by positivity
  field_simp [hs.ne', htc.ne', h1tc, hs1tc]
  ring

/-! ### Stationary Two-State Continuous-Time Markov Process Realization -/

/-- Stationary initial distribution `p_+ δ₀ + p_- δ₁` on `Fin 2` (where `0` represents the `+`
state with diffusivity `D_+` and `1` represents the `-` state with diffusivity `D_-`). -/
noncomputable def markovSwitchingInitMeasure (τPlus τMinus : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (switchingStationaryProbPlus τPlus τMinus) • Measure.dirac 0 +
    ENNReal.ofReal (switchingStationaryProbMinus τPlus τMinus) • Measure.dirac 1

/-- Definitional formula for `markovSwitchingInitMeasure`. -/
theorem markovSwitchingInitMeasure_def (τPlus τMinus : ℝ) :
    markovSwitchingInitMeasure τPlus τMinus =
      ENNReal.ofReal (switchingStationaryProbPlus τPlus τMinus) • Measure.dirac 0 +
        ENNReal.ofReal (switchingStationaryProbMinus τPlus τMinus) • Measure.dirac 1 := by
  dsimp only [markovSwitchingInitMeasure]

/-- For `τ_+, τ_- > 0`, `markovSwitchingInitMeasure τPlus τMinus` is a probability measure on
`Fin 2`. -/
theorem isProbabilityMeasure_markovSwitchingInitMeasure {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    IsProbabilityMeasure (markovSwitchingInitMeasure τPlus τMinus) where
  measure_univ := by
    rw [markovSwitchingInitMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (switchingStationaryProbPlus_pos hτp hτm).le
        (switchingStationaryProbMinus_pos hτp hτm).le,
      switchingStationaryProb_add_eq_one hτp hτm, ENNReal.ofReal_one]

private noncomputable def markovSwitchingRowStochastic {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  Matrix.uniformizedRowStochastic (Q := Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus))
    (Matrix.isMarkovGenerator_twoStateGenerator (by positivity) (by positivity))
    (by positivity : 0 < 1 / τPlus + 1 / τMinus)
    (fun i ↦ by
      rw [Matrix.departureRate_twoStateGenerator]
      fin_cases i
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity))

/-- Stationary probability measure `P_D` on `(ℕ → ℝ) × (ℕ → Fin 2)` realizing the two-state
continuous-time Markov jump process with mean dwell times `τ_+` (state `0`) and `τ_-` (state `1`)
via uniformization at clock rate `Λ = 1 / τ_+ + 1 / τ_-`. -/
noncomputable def markovSwitchingPathMeasure {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) : Measure ((ℕ → ℝ) × (ℕ → Fin 2)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 / τPlus + 1 / τMinus))).prod
    (TauCeti.Probability.markovChainLaw (markovSwitchingInitMeasure τPlus τMinus)
      (Matrix.rowStochastic.toKernel (markovSwitchingRowStochastic hτp hτm)))

/-- `markovSwitchingPathMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMarkovSwitchingPath {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    IsProbabilityMeasure (markovSwitchingPathMeasure hτp hτm) := by
  have : IsProbabilityMeasure (expMeasure (1 / τPlus + 1 / τMinus)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsProbabilityMeasure (markovSwitchingInitMeasure τPlus τMinus) :=
    isProbabilityMeasure_markovSwitchingInitMeasure hτp hτm
  dsimp only [markovSwitchingPathMeasure]
  infer_instance

/-- Dichotomous switching diffusivity process `D(t, ω)` taking values `D_+` in state `0` (`+`)
and `D_-` in state `1` (`-`) along the uniformized two-state jump path `twoStateJumpProcess`
(Section 4). -/
noncomputable def markovSwitchingProcess (DPlus DMinus : ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ) × (ℕ → Fin 2)) : ℝ :=
  if twoStateJumpProcess t ω = 0 then DPlus else DMinus

/-- Definitional formula for `markovSwitchingProcess`. -/
theorem markovSwitchingProcess_def (DPlus DMinus : ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ) × (ℕ → Fin 2)) :
    markovSwitchingProcess DPlus DMinus t ω =
      if twoStateJumpProcess t ω = 0 then DPlus else DMinus := by
  dsimp only [markovSwitchingProcess]

/-- Under `markovSwitchingPathMeasure hτp hτm`, `ProbabilityTheory.twoStateJumpProcess` is a
continuous-time `IsMarkovJumpProcess` with initial law `markovSwitchingInitMeasure τPlus τMinus`
and generator `Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus)`. -/
theorem isMarkovJumpProcess_markovSwitching {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    IsMarkovJumpProcess (markovSwitchingPathMeasure hτp hτm) twoStateJumpProcess
      (markovSwitchingInitMeasure τPlus τMinus)
      (Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus)) := by
  have hΛ : 0 < 1 / τPlus + 1 / τMinus := by positivity
  have : IsProbabilityMeasure (expMeasure (1 / τPlus + 1 / τMinus)) :=
    isProbabilityMeasure_expMeasure hΛ
  have hν : IsProbabilityMeasure (markovSwitchingInitMeasure τPlus τMinus) :=
    isProbabilityMeasure_markovSwitchingInitMeasure hτp hτm
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 / τPlus + 1 / τMinus))
  let μY := TauCeti.Probability.markovChainLaw (markovSwitchingInitMeasure τPlus τMinus)
    (Matrix.rowStochastic.toKernel (markovSwitchingRowStochastic hτp hτm))
  let E : ℕ → ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ≥0 := fun n ω ↦ Real.toNNReal (ω.1 n)
  have hE_indep : iIndepFun E (μE.prod μY) := by
    have hi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (1 / τPlus + 1 / τMinus))
      (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id).comp
      (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hS
    have hpre (n : ℕ) :
        E n ⁻¹' sets n = ((fun w : ℕ → ℝ ↦ Real.toNNReal (w n)) ⁻¹' sets n) ×ˢ Set.univ := by
      ext ω; simp [E]
    have hinter : (⋂ i ∈ S, E i ⁻¹' sets i) =
        (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) ×ˢ Set.univ := by
      ext ω; simp [E]
    rw [hinter, Measure.prod_prod, measure_univ, mul_one]
    have hset : (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) =
        ⋂ i ∈ S, (Real.toNNReal ∘ fun ω : ℕ → ℝ ↦ ω i) ⁻¹' sets i := rfl
    dsimp only [μE]; rw [hset, hi S fun i hiS ↦ hS i hiS]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre i, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure (1 / τPlus + 1 / τMinus))
      (μE.prod μY) := fun n ↦ by
    have hcoord : HasLaw (fun ω : (ℕ → ℝ) × (ℕ → Fin 2) ↦ ω.1 n)
        (expMeasure (1 / τPlus + 1 / τMinus)) (μE.prod μY) :=
      ⟨((measurable_pi_apply n).comp measurable_fst).aemeasurable, by
        rw [← Function.comp_def (fun w : ℕ → ℝ ↦ w n) Prod.fst,
          ← Measure.map_map (measurable_pi_apply n) measurable_fst, measurePreserving_fst.map_eq,
          Measure.infinitePi_map_eval]⟩
    refine hcoord.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hcoord] with ω hω
    simpa [E] using (Real.coe_toNNReal (ω.1 n) hω.le).symm
  change IsMarkovJumpProcess (μE.prod μY) twoStateJumpProcess
    (markovSwitchingInitMeasure τPlus τMinus) (Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus))
  exact isMarkovJumpProcess_uniformized_of_expMeasure
    (Q := Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus))
    (Matrix.isMarkovGenerator_twoStateGenerator (by positivity) (by positivity))
    hν hΛ (fun i ↦ by
      rw [Matrix.departureRate_twoStateGenerator]
      fin_cases i
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity))
    (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
    (by convert (measurePreserving_snd (μ := μE) (ν := μY)).hasLaw; rfl)
    (fun n ↦ measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst))
    hE_indep hE_law (indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
      measurable_id)

private lemma measurable_uncurry_renewalCountNat {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ≥0} (hE : ∀ n, Measurable (E n)) :
    Measurable (Function.uncurry (TauCeti.Probability.renewalCountNat E)) := by
  let S_ne : Set Ω :=
    {ω | Tendsto (fun n ↦ TauCeti.Probability.arrival E n ω) atTop atTop}
  have hS_ne : MeasurableSet S_ne :=
    measurableSet_tendsto atTop (TauCeti.Probability.measurable_arrival hE)
  have hfiber : ∀ k : ℕ, MeasurableSet
      {p : ℝ≥0 × Ω | TauCeti.Probability.renewalCountNat E p.1 p.2 = k} := by
    intro k
    have hle (n : ℕ) : MeasurableSet
        {p : ℝ≥0 × Ω | TauCeti.Probability.arrival E n p.2 ≤ p.1} :=
      measurableSet_le ((TauCeti.Probability.measurable_arrival hE n).comp measurable_snd)
        measurable_fst
    have hlt (n : ℕ) : MeasurableSet
        {p : ℝ≥0 × Ω | p.1 < TauCeti.Probability.arrival E n p.2} :=
      measurableSet_lt measurable_fst
        ((TauCeti.Probability.measurable_arrival hE n).comp measurable_snd)
    rcases k with _ | n
    · have heq :
          {p : ℝ≥0 × Ω | TauCeti.Probability.renewalCountNat E p.1 p.2 = 0} =
            {p : ℝ≥0 × Ω | p.2 ∉ S_ne} ∪
              ({p : ℝ≥0 × Ω | p.2 ∈ S_ne} ∩
                {p : ℝ≥0 × Ω | TauCeti.Probability.arrival E 0 p.2 ≤ p.1} ∩
                {p : ℝ≥0 × Ω | p.1 < TauCeti.Probability.arrival E 1 p.2}) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hω : ω ∈ S_ne
        · have hiff := TauCeti.Probability.renewalCountNat_eq_iff hω (t := t) (n := 0)
          tauto
        · have h0 := TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto E hω t
          tauto
      rw [heq]
      exact (measurable_snd hS_ne).compl.union
        (((measurable_snd hS_ne).inter (hle 0)).inter (hlt 1))
    · have heq :
          {p : ℝ≥0 × Ω | TauCeti.Probability.renewalCountNat E p.1 p.2 = n + 1} =
            {p : ℝ≥0 × Ω | p.2 ∈ S_ne} ∩
              {p : ℝ≥0 × Ω | TauCeti.Probability.arrival E (n + 1) p.2 ≤ p.1} ∩
              {p : ℝ≥0 × Ω | p.1 < TauCeti.Probability.arrival E (n + 2) p.2} := by
        ext ⟨t, ω⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hω : ω ∈ S_ne
        · have hiff := TauCeti.Probability.renewalCountNat_eq_iff hω (t := t) (n := n + 1)
          tauto
        · have h0 := TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto E hω t
          simp [h0, hω]
      rw [heq]
      exact ((measurable_snd hS_ne).inter (hle (n + 1))).inter (hlt (n + 2))
  intro s _
  have hpre : Function.uncurry (TauCeti.Probability.renewalCountNat E) ⁻¹' s =
      ⋃ k ∈ s, {p : ℝ≥0 × Ω | TauCeti.Probability.renewalCountNat E p.1 p.2 = k} := by
    ext ⟨t, ω⟩
    simp [Function.uncurry]
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hfiber k

/-- Joint measurability of `markovSwitchingProcess DPlus DMinus` as a map on
`ℝ≥0 × ((ℕ → ℝ) × (ℕ → Fin 2))` with respect to the product σ-algebra. -/
theorem measurable_uncurry_markovSwitchingProcess (DPlus DMinus : ℝ) :
    Measurable (Function.uncurry (markovSwitchingProcess DPlus DMinus)) := by
  let E : ℕ → ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ≥0 := fun n ω ↦ Real.toNNReal (ω.1 n)
  have hE : ∀ n, Measurable (E n) := fun n ↦
    measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst)
  have hN : Measurable (Function.uncurry (TauCeti.Probability.renewalCountNat E)) :=
    measurable_uncurry_renewalCountNat hE
  have hstate : Measurable (Function.uncurry twoStateJumpProcess) := by
    intro s hs
    have hpre : Function.uncurry twoStateJumpProcess ⁻¹' s =
        ⋃ k : ℕ, {p : ℝ≥0 × ((ℕ → ℝ) × (ℕ → Fin 2)) |
          TauCeti.Probability.renewalCountNat E p.1 p.2 = k} ∩
          {p : ℝ≥0 × ((ℕ → ℝ) × (ℕ → Fin 2)) | p.2.2 k ∈ s} := by
      ext ⟨t, ω⟩
      change (uniformizedJumpProcess (fun n ω ↦ ω.2 n)
        (TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n))) t ω ∈ s) ↔ _
      rw [uniformizedJumpProcess_apply]
      simp [E]
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ ?_
    exact (hN (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) hs)
  have heq : Function.uncurry (markovSwitchingProcess DPlus DMinus) =
      fun p ↦ if Function.uncurry twoStateJumpProcess p = 0 then DPlus else DMinus := by
    ext ⟨t, ω⟩
    exact markovSwitchingProcess_def DPlus DMinus t ω
  rw [heq]
  exact Measurable.ite (hstate (measurableSet_singleton 0)) measurable_const measurable_const

private lemma markovSwitchingInitMeasure_apply_singleton (τPlus τMinus : ℝ) (i : Fin 2) :
    markovSwitchingInitMeasure τPlus τMinus {i} =
      if i = 0 then ENNReal.ofReal (switchingStationaryProbPlus τPlus τMinus)
      else ENNReal.ofReal (switchingStationaryProbMinus τPlus τMinus) := by
  rw [markovSwitchingInitMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  fin_cases i <;> simp

private lemma markovSwitchingInitMeasure_real_apply_singleton {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (i : Fin 2) :
    (markovSwitchingInitMeasure τPlus τMinus).real {i} =
      if i = 0 then switchingStationaryProbPlus τPlus τMinus
      else switchingStationaryProbMinus τPlus τMinus := by
  rw [measureReal_def, markovSwitchingInitMeasure_apply_singleton τPlus τMinus i]
  fin_cases i
  · simp [ENNReal.toReal_ofReal (switchingStationaryProbPlus_pos hτp hτm).le]
  · simp [ENNReal.toReal_ofReal (switchingStationaryProbMinus_pos hτp hτm).le]

/-- Stationary first moment `𝔼[D(t)] = D_+ p_+ + D_- p_-` of the Markovian switching diffusivity
process (Section 4.1). -/
theorem integral_markovSwitchingProcess (DPlus DMinus : ℝ) {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (t : ℝ≥0) :
    ∫ ω, markovSwitchingProcess DPlus DMinus t ω ∂markovSwitchingPathMeasure hτp hτm =
      switchingMeanDiffusivity DPlus DMinus τPlus τMinus := by
  have hJMP := isMarkovJumpProcess_markovSwitching hτp hτm
  have hint :
      (∫ ω, markovSwitchingProcess DPlus DMinus t ω ∂markovSwitchingPathMeasure hτp hτm) =
        ∫ ω, (fun i : Fin 2 ↦ if i = 0 then DPlus else DMinus)
          (twoStateJumpProcess t ω) ∂markovSwitchingPathMeasure hτp hτm := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact markovSwitchingProcess_def DPlus DMinus t ω
  rw [hint, hJMP.integral_eval_eq t (fun i : Fin 2 ↦ if i = 0 then DPlus else DMinus),
    Fin.sum_univ_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    markovSwitchingInitMeasure_real_apply_singleton hτp hτm,
    Matrix.exp_smul_twoStateGenerator_apply (by positivity : (0 : ℝ) < 1 / τPlus + 1 / τMinus),
    Fin.isValue, ↓reduceIte, one_ne_zero, switchingMeanDiffusivity_def,
    switchingStationaryProbPlus_def, switchingStationaryProbMinus_def]
  have hsum : τPlus + τMinus ≠ 0 := by positivity
  have hrate : 1 / τPlus + 1 / τMinus ≠ 0 := by positivity
  field_simp [hτp.ne', hτm.ne', hsum, hrate]
  ring

private lemma integral_mul_markovSwitchingProcess_of_le (DPlus DMinus : ℝ) {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    ∫ ω, markovSwitchingProcess DPlus DMinus t₁ ω * markovSwitchingProcess DPlus DMinus t₂ ω
        ∂markovSwitchingPathMeasure hτp hτm =
      switchingCovMarkov DPlus DMinus τPlus τMinus ((t₁ : ℝ) - (t₂ : ℝ)) := by
  let P := markovSwitchingPathMeasure hτp hτm
  let ν := markovSwitchingInitMeasure τPlus τMinus
  have : IsProbabilityMeasure ν := isProbabilityMeasure_markovSwitchingInitMeasure hτp hτm
  let Q := Matrix.twoStateGenerator (1 / τPlus) (1 / τMinus)
  have hJMP := isMarkovJumpProcess_markovSwitching hτp hτm
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then DPlus else DMinus
  let tg : Fin 2 → ℝ≥0 := ![t₁, t₂]
  have htg : Monotone tg := Fin.monotone_iff_le_succ.mpr fun k ↦ by
    fin_cases k
    exact hle
  let E (p : Fin 2 × Fin 2) : Set ((ℕ → ℝ) × (ℕ → Fin 2)) :=
    {ω | ∀ i : Fin 2, twoStateJumpProcess (tg i) ω = ![p.1, p.2] i}
  have hE_meas (p : Fin 2 × Fin 2) : MeasurableSet (E p) := by
    have heq : E p = ⋂ i : Fin 2, (twoStateJumpProcess (tg i)) ⁻¹' {![p.1, p.2] i} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (hJMP.measurable_eval (tg i)) (measurableSet_singleton _)
  have hdecomp : ∀ ω,
      markovSwitchingProcess DPlus DMinus t₁ ω * markovSwitchingProcess DPlus DMinus t₂ ω =
        ∑ p : Fin 2 × Fin 2, Set.indicator (E p) (fun _ ↦ f p.1 * f p.2) ω := by
    intro ω
    rw [markovSwitchingProcess_def, markovSwitchingProcess_def]
    let p₀ : Fin 2 × Fin 2 := (twoStateJumpProcess t₁ ω, twoStateJumpProcess t₂ ω)
    rw [Finset.sum_eq_single p₀]
    · have hmem : ω ∈ E p₀ := fun i ↦ by fin_cases i <;> rfl
      rw [Set.indicator_of_mem hmem]
    · intro p _ hp
      refine Set.indicator_of_notMem (fun hmem ↦ hp ?_) _
      have h0 := hmem 0
      have h1 := hmem 1
      simp only [tg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      exact Prod.ext h0.symm h1.symm
    · intro h
      exact absurd (Finset.mem_univ p₀) h
  have hint_sum :
      (∫ ω, ∑ p : Fin 2 × Fin 2, Set.indicator (E p) (fun _ ↦ f p.1 * f p.2) ω ∂P) =
        ∑ p : Fin 2 × Fin 2, ∫ ω, Set.indicator (E p) (fun _ ↦ f p.1 * f p.2) ω ∂P :=
    integral_finsetSum Finset.univ fun p _ ↦ (integrable_const _).indicator (hE_meas p)
  rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp), hint_sum]
  have hterm (p : Fin 2 × Fin 2) :
      (∫ ω, Set.indicator (E p) (fun _ ↦ f p.1 * f p.2) ω ∂P) =
        P.real (E p) * (f p.1 * f p.2) := by
    rw [integral_indicator (hE_meas p), setIntegral_const, smul_eq_mul]
  simp_rw [hterm]
  have hP_eval (p : Fin 2 × Fin 2) :
      P.real (E p) =
        (∑ i₀ : Fin 2,
          ν.real {i₀} * NormedSpace.exp ((t₁ : ℝ) • Q) i₀ p.1) *
          NormedSpace.exp (((t₂ : ℝ) - (t₁ : ℝ)) • Q) p.1 p.2 := by
    have hcyl := hJMP.prob_cylinder_eq 1 tg htg ![p.1, p.2]
    change P (E p) = _ at hcyl
    rw [measureReal_def, hcyl, ctmcCylinderMass_def]
    simp only [tg, Fin.prod_univ_one, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hQ : Q.IsMarkovGenerator :=
      Matrix.isMarkovGenerator_twoStateGenerator (by positivity) (by positivity)
    have hnn₁ (i₀ : Fin 2) : 0 ≤ NormedSpace.exp ((t₁ : ℝ) • Q) i₀ p.1 :=
      (Matrix.isStochasticMatrix_exp_smul hQ t₁.coe_nonneg).nonneg i₀ p.1
    have hnn₂ : 0 ≤ NormedSpace.exp (((t₂ : ℝ) - (t₁ : ℝ)) • Q) p.1 p.2 :=
      (Matrix.isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))).nonneg
        p.1 p.2
    have hne (i₀ : Fin 2) : ν {i₀} * ENNReal.ofReal (NormedSpace.exp ((t₁ : ℝ) • Q) i₀ p.1) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top ν {i₀}) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i₀ _ ↦ hne i₀, ENNReal.toReal_ofReal hnn₂]
    congr 1
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn₁ i₀), measureReal_def]
  simp_rw [hP_eval]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, f, ν, Q,
    markovSwitchingInitMeasure_real_apply_singleton hτp hτm,
    Matrix.exp_smul_twoStateGenerator_apply (by positivity : (0 : ℝ) < 1 / τPlus + 1 / τMinus),
    ↓reduceIte, one_ne_zero]
  rw [switchingCovMarkov_def]
  have habs : |(t₁ : ℝ) - (t₂ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle)), neg_sub]
  rw [habs, switchingStationaryProbPlus_def, switchingStationaryProbMinus_def,
    switchingCorrTime_def]
  have hexp_eq :
      Real.exp (-(1 / τPlus + 1 / τMinus) * ((t₂ : ℝ) - (t₁ : ℝ))) =
        Real.exp (-((t₂ : ℝ) - (t₁ : ℝ)) / (τPlus * τMinus / (τPlus + τMinus))) := by
    congr 1
    have hsum : τPlus + τMinus ≠ 0 := by positivity
    field_simp [hτp.ne', hτm.ne', hsum]
    ring
  rw [hexp_eq]
  have hsum : τPlus + τMinus ≠ 0 := by positivity
  have hrate : 1 / τPlus + 1 / τMinus ≠ 0 := by positivity
  field_simp [hτp.ne', hτm.ne', hsum, hrate]
  ring

/-- Stationary autocorrelation function
`𝔼[D(t₁) D(t₂)] = switchingCovMarkov D_+ D_- τ_+ τ_- (t₁ - t₂)`
of the Markovian switching diffusivity process (`\label{eq:cov_D_markovian}`). -/
theorem integral_mul_markovSwitchingProcess (DPlus DMinus : ℝ) {τPlus τMinus : ℝ}
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (t₁ t₂ : ℝ≥0) :
    ∫ ω, markovSwitchingProcess DPlus DMinus t₁ ω * markovSwitchingProcess DPlus DMinus t₂ ω
        ∂markovSwitchingPathMeasure hτp hτm =
      switchingCovMarkov DPlus DMinus τPlus τMinus ((t₁ : ℝ) - (t₂ : ℝ)) := by
  rcases le_total t₁ t₂ with hle | hle
  · exact integral_mul_markovSwitchingProcess_of_le DPlus DMinus hτp hτm hle
  · simp_rw [mul_comm (markovSwitchingProcess DPlus DMinus t₁ _)]
    rw [integral_mul_markovSwitchingProcess_of_le DPlus DMinus hτp hτm hle,
      switchingCovMarkov_def, switchingCovMarkov_def, abs_sub_comm]

end Papers.arxiv_2501_10472
