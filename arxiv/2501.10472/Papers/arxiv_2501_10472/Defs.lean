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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

/-!
# Definitions for Evaluating Gaussianity of Heterogeneous Fractional Brownian Motion

Core definitions and foundational API lemmas for the formalization of
*Evaluating Gaussianity of heterogeneous fractional Brownian motion* (`arXiv:2501.10472v2`).

## Main declarations

- `Papers.«arxiv-2501.10472».kurtosis`: fourth-to-squared-second moment ratio
  `𝔼[X^4] / (𝔼[X^2])^2` of a real-valued random variable (`\label{eq:kurtosis_gen}`).
- `Papers.«arxiv-2501.10472».rlKernel`: Riemann–Liouville fractional kernel
  `√(4 H D) (t - s)^{H - 1/2}` on `0 ≤ s < t` (`\label{eq:levy}`).
- `Papers.«arxiv-2501.10472».heterogeneousRLKernel`: Riemann–Liouville kernel
  `√(4 H d(s)) (t - s)^{H - 1/2}` with time-varying diffusivity `d` (`\label{eq:RL_sFBM}`).
- `Papers.«arxiv-2501.10472».switchingStationaryProbPlus`,
  `Papers.«arxiv-2501.10472».switchingStationaryProbMinus`,
  `Papers.«arxiv-2501.10472».switchingCorrTime`,
  `Papers.«arxiv-2501.10472».switchingMeanDiffusivity`,
  `Papers.«arxiv-2501.10472».switchingCovMarkov`: stationary probabilities, correlation time `t_c`,
  mean diffusivity, and stationary covariance of dichotomous Markovian switching
  (`\label{eq:cov_D_markovian}`, `\label{eq:t_c}`).
- `Papers.«arxiv-2501.10472».switchingLaplaceWDiag`,
  `Papers.«arxiv-2501.10472».switchingLaplaceWOffDiag`,
  `Papers.«arxiv-2501.10472».switchingLaplaceCov`: Laplace-domain transition probabilities and
  autocorrelation function for dichotomous switching.
- `Papers.«arxiv-2501.10472».risingFactorial`,
  `Papers.«arxiv-2501.10472».markovSwitchingKurtosisSeries`: Pochhammer rising factorial `(x)^{(n)}`
  and the exact series formula for Markovian switching FBM kurtosis (`\label{eq:kurtosis}`).
- `Papers.«arxiv-2501.10472».gaussianMixturePDF`,
  `Papers.«arxiv-2501.10472».gaussianMixtureMeasure`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosis`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisMax`: two-component zero-mean Gaussian
  mixture density, probability measure, kurtosis, and extremal bound
  (`\label{appendix:kurtosis_gaussian_mixture}`, `\label{eq:kurtosis_wrt_p}`).
- `Papers.«arxiv-2501.10472».pdfHellingerSq`: squared Hellinger distance
  `1 - ∫ √(p(x) q(x)) dx` between probability density functions on `ℝ` (`\label{hellinger}`).

## Source correspondence

- `Manuscript_after_review_arxiv.tex`: Sections 2–4, 6, and
  Appendices A–B (`\label{sec1}`, `\label{sec3}`, `\label{sec4}`, `\label{Hellinger}`,
  `\label{appendix:kurtosis_gaussian_mixture}`, `\label{sec:AppendixA}`). See
  `README.md#formalization-notes` for the numerical evaluation note in Appendix A
  (`p_max = 10/11` vs `p_max = 1/11` at `c = 10`).
-/

public section

namespace Papers.arxiv_2501_10472

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### Kurtosis and Riemann–Liouville Kernels -/

/-- The kurtosis `K = 𝔼[X^4] / (𝔼[X^2])^2` of a real-valued random variable `X` on `(Ω, P)`
(`\label{eq:kurtosis_gen}`). -/
noncomputable def kurtosis {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, X ω ^ 4 ∂P) / (∫ ω, X ω ^ 2 ∂P) ^ 2

/-- Definitional formula for `kurtosis`. -/
theorem kurtosis_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    kurtosis X P = (∫ ω, X ω ^ 4 ∂P) / (∫ ω, X ω ^ 2 ∂P) ^ 2 := by
  dsimp only [kurtosis]

/-- The Riemann–Liouville fractional kernel `√(4 H D) (t - s)^{H - 1/2}` on `0 ≤ s < t` and `0`
otherwise (`\label{eq:levy}`). -/
noncomputable def rlKernel (H D t s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s < t then Real.sqrt (4 * H * D) * (t - s) ^ (H - 1 / 2) else 0

/-- Evaluation of `rlKernel` inside `[0, t)`. -/
theorem rlKernel_of_mem {H D t s : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    rlKernel H D t s = Real.sqrt (4 * H * D) * (t - s) ^ (H - 1 / 2) := by
  dsimp only [rlKernel]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs0, hst⟩ h

/-- Evaluation of `rlKernel` outside `[0, t)`. -/
theorem rlKernel_of_not_mem {H D t s : ℝ} (h : ¬ (0 ≤ s ∧ s < t)) :
    rlKernel H D t s = 0 := by
  dsimp only [rlKernel]
  exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Nonnegativity of `rlKernel`. -/
theorem rlKernel_nonneg (H D t s : ℝ) : 0 ≤ rlKernel H D t s := by
  dsimp only [rlKernel]
  split_ifs with h
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _)
  · exact le_rfl

/-- The heterogeneous Riemann–Liouville kernel `√(4 H max(d(s), 0)) (t - s)^{H - 1/2}` on
`0 ≤ s < t` for a diffusivity path `d : ℝ≥0 → ℝ` (`\label{eq:RL_sFBM}`). -/
noncomputable def heterogeneousRLKernel (H : ℝ) (d : ℝ≥0 → ℝ) (t s : ℝ≥0) : ℝ :=
  if s < t then
    Real.sqrt (4 * H * max (d s) 0) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2)
  else 0

/-- Evaluation of `heterogeneousRLKernel` for `s < t`. -/
theorem heterogeneousRLKernel_of_lt {H : ℝ} {d : ℝ≥0 → ℝ} {t s : ℝ≥0} (hst : s < t) :
    heterogeneousRLKernel H d t s =
      Real.sqrt (4 * H * max (d s) 0) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2) := by
  dsimp only [heterogeneousRLKernel]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hst h

/-- Evaluation of `heterogeneousRLKernel` for `t ≤ s`. -/
theorem heterogeneousRLKernel_of_le {H : ℝ} {d : ℝ≥0 → ℝ} {t s : ℝ≥0} (hts : t ≤ s) :
    heterogeneousRLKernel H d t s = 0 := by
  dsimp only [heterogeneousRLKernel]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hts)

/-- Nonnegativity of `heterogeneousRLKernel`. -/
theorem heterogeneousRLKernel_nonneg (H : ℝ) (d : ℝ≥0 → ℝ) (t s : ℝ≥0) :
    0 ≤ heterogeneousRLKernel H d t s := by
  dsimp only [heterogeneousRLKernel]
  split_ifs with h
  · refine mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ?_ _)
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le)
  · exact le_rfl

/-! ### Dichotomous Markovian Switching Quantities -/

/-- Stationary probability `p_+ = τ_+ / (τ_+ + τ_-)` of occupying the `+` state. -/
noncomputable def switchingStationaryProbPlus (τPlus τMinus : ℝ) : ℝ :=
  τPlus / (τPlus + τMinus)

/-- Stationary probability `p_- = τ_- / (τ_+ + τ_-)` of occupying the `-` state. -/
noncomputable def switchingStationaryProbMinus (τPlus τMinus : ℝ) : ℝ :=
  τMinus / (τPlus + τMinus)

/-- Correlation time `t_c = τ_+ τ_- / (τ_+ + τ_-)` satisfying `1 / t_c = 1 / τ_+ + 1 / τ_-`
(`\label{eq:t_c}`). -/
noncomputable def switchingCorrTime (τPlus τMinus : ℝ) : ℝ :=
  τPlus * τMinus / (τPlus + τMinus)

/-- Stationary mean diffusivity `D_+ p_+ + D_- p_-`. -/
noncomputable def switchingMeanDiffusivity (DPlus DMinus τPlus τMinus : ℝ) : ℝ :=
  DPlus * switchingStationaryProbPlus τPlus τMinus +
    DMinus * switchingStationaryProbMinus τPlus τMinus

/-- Stationary autocorrelation function `⟨D(t) D(0)⟩` of dichotomous Markovian switching
(`\label{eq:cov_D_markovian}`). -/
noncomputable def switchingCovMarkov (DPlus DMinus τPlus τMinus t : ℝ) : ℝ :=
  let pPlus := switchingStationaryProbPlus τPlus τMinus
  let pMinus := switchingStationaryProbMinus τPlus τMinus
  let tc := switchingCorrTime τPlus τMinus
  pPlus * DPlus ^ 2 + pMinus * DMinus ^ 2 -
    pPlus * pMinus * (DPlus - DMinus) ^ 2 * (1 - Real.exp (-|t| / tc))

/-- Definitional formula for `switchingStationaryProbPlus`. -/
theorem switchingStationaryProbPlus_def (τPlus τMinus : ℝ) :
    switchingStationaryProbPlus τPlus τMinus = τPlus / (τPlus + τMinus) := by
  dsimp only [switchingStationaryProbPlus]

/-- Definitional formula for `switchingStationaryProbMinus`. -/
theorem switchingStationaryProbMinus_def (τPlus τMinus : ℝ) :
    switchingStationaryProbMinus τPlus τMinus = τMinus / (τPlus + τMinus) := by
  dsimp only [switchingStationaryProbMinus]

/-- Definitional formula for `switchingCorrTime`. -/
theorem switchingCorrTime_def (τPlus τMinus : ℝ) :
    switchingCorrTime τPlus τMinus = τPlus * τMinus / (τPlus + τMinus) := by
  dsimp only [switchingCorrTime]

/-- Definitional formula for `switchingMeanDiffusivity`. -/
theorem switchingMeanDiffusivity_def (DPlus DMinus τPlus τMinus : ℝ) :
    switchingMeanDiffusivity DPlus DMinus τPlus τMinus =
      DPlus * switchingStationaryProbPlus τPlus τMinus +
        DMinus * switchingStationaryProbMinus τPlus τMinus := by
  dsimp only [switchingMeanDiffusivity]

/-- Definitional formula for `switchingCovMarkov`. -/
theorem switchingCovMarkov_def (DPlus DMinus τPlus τMinus t : ℝ) :
    switchingCovMarkov DPlus DMinus τPlus τMinus t =
      switchingStationaryProbPlus τPlus τMinus * DPlus ^ 2 +
        switchingStationaryProbMinus τPlus τMinus * DMinus ^ 2 -
        switchingStationaryProbPlus τPlus τMinus * switchingStationaryProbMinus τPlus τMinus *
          (DPlus - DMinus) ^ 2 * (1 - Real.exp (-|t| / switchingCorrTime τPlus τMinus)) := by
  dsimp only [switchingCovMarkov]

/-- Laplace-domain diagonal transition probability `W_{±±}(s)` for dichotomous renewal switching. -/
noncomputable def switchingLaplaceWDiag (τSelf τOther s : ℝ) : ℝ :=
  let τ := τSelf + τOther
  let pSelf := τSelf / τ
  let ψSelf := 1 / (1 + τSelf * s)
  let ψOther := 1 / (1 + τOther * s)
  pSelf / s - (1 / (τ * s ^ 2)) * ((1 - ψSelf) * (1 - ψOther) / (1 - ψSelf * ψOther))

/-- Laplace-domain off-diagonal transition probability `W_{±∓}(s)` for dichotomous renewal
switching. -/
noncomputable def switchingLaplaceWOffDiag (τPlus τMinus s : ℝ) : ℝ :=
  let τ := τPlus + τMinus
  let ψPlus := 1 / (1 + τPlus * s)
  let ψMinus := 1 / (1 + τMinus * s)
  (1 / (τ * s ^ 2)) * ((1 - ψPlus) * (1 - ψMinus) / (1 - ψPlus * ψMinus))

/-- Laplace-domain covariance `∑_{h, h' ∈ {+, -}} D_h D_{h'} W_{hh'}(s)`. -/
noncomputable def switchingLaplaceCov (DPlus DMinus τPlus τMinus s : ℝ) : ℝ :=
  DPlus ^ 2 * switchingLaplaceWDiag τPlus τMinus s +
    DPlus * DMinus * switchingLaplaceWOffDiag τPlus τMinus s +
    DMinus * DPlus * switchingLaplaceWOffDiag τPlus τMinus s +
    DMinus ^ 2 * switchingLaplaceWDiag τMinus τPlus s

/-- Definitional formula for `switchingLaplaceWDiag`. -/
theorem switchingLaplaceWDiag_def (τSelf τOther s : ℝ) :
    switchingLaplaceWDiag τSelf τOther s =
      (τSelf / (τSelf + τOther)) / s -
        (1 / ((τSelf + τOther) * s ^ 2)) *
          ((1 - 1 / (1 + τSelf * s)) * (1 - 1 / (1 + τOther * s)) /
            (1 - (1 / (1 + τSelf * s)) * (1 / (1 + τOther * s)))) := by
  dsimp only [switchingLaplaceWDiag]

/-- Definitional formula for `switchingLaplaceWOffDiag`. -/
theorem switchingLaplaceWOffDiag_def (τPlus τMinus s : ℝ) :
    switchingLaplaceWOffDiag τPlus τMinus s =
      (1 / ((τPlus + τMinus) * s ^ 2)) *
        ((1 - 1 / (1 + τPlus * s)) * (1 - 1 / (1 + τMinus * s)) /
          (1 - (1 / (1 + τPlus * s)) * (1 / (1 + τMinus * s)))) := by
  dsimp only [switchingLaplaceWOffDiag]

/-- Definitional formula for `switchingLaplaceCov`. -/
theorem switchingLaplaceCov_def (DPlus DMinus τPlus τMinus s : ℝ) :
    switchingLaplaceCov DPlus DMinus τPlus τMinus s =
      DPlus ^ 2 * switchingLaplaceWDiag τPlus τMinus s +
        DPlus * DMinus * switchingLaplaceWOffDiag τPlus τMinus s +
        DMinus * DPlus * switchingLaplaceWOffDiag τPlus τMinus s +
        DMinus ^ 2 * switchingLaplaceWDiag τMinus τPlus s := by
  dsimp only [switchingLaplaceCov]

/-! ### Pochhammer Rising Factorial and Markovian Kurtosis Series -/

/-- Rising factorial (Pochhammer symbol) `(x)^{(n)} = x (x + 1) ⋯ (x + n - 1)`. -/
noncomputable def risingFactorial (x : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval x

/-- Definitional formula for `risingFactorial`. -/
theorem risingFactorial_def (x : ℝ) (n : ℕ) :
    risingFactorial x n = (ascPochhammer ℝ n).eval x := by
  dsimp only [risingFactorial]

/-- Rising factorial at `n = 0` equals `1`. -/
@[simp]
theorem risingFactorial_zero (x : ℝ) : risingFactorial x 0 = 1 := by
  simp [risingFactorial]

/-- Rising factorial at `n = 1` equals `x`. -/
@[simp]
theorem risingFactorial_one (x : ℝ) : risingFactorial x 1 = x := by
  simp [risingFactorial]

/-- Right recurrence `(x)^{(n + 1)} = (x)^{(n)} * (x + n)`. -/
theorem risingFactorial_succ_right (x : ℝ) (n : ℕ) :
    risingFactorial x (n + 1) = risingFactorial x n * (x + n) :=
  ascPochhammer_succ_eval n x

/-- Left recurrence `(x)^{(n + 1)} = x * (x + 1)^{(n)}`. -/
theorem risingFactorial_succ_left (x : ℝ) (n : ℕ) :
    risingFactorial x (n + 1) = x * risingFactorial (x + 1) n := by
  simp [risingFactorial, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp]

/-- Positivity of `risingFactorial x n` for `0 < x`. -/
theorem risingFactorial_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < risingFactorial x n :=
  ascPochhammer_pos n x hx

/-- Exact power-series formula for the kurtosis of dichotomous Markovian switching FBM
(`\label{eq:kurtosis}`). -/
noncomputable def markovSwitchingKurtosisSeries (H DPlus DMinus τPlus τMinus t : ℝ) : ℝ :=
  let pPlus := switchingStationaryProbPlus τPlus τMinus
  let pMinus := switchingStationaryProbMinus τPlus τMinus
  let tc := switchingCorrTime τPlus τMinus
  let denom := (DPlus * pPlus + DMinus * pMinus) ^ 2
  3 * ((DPlus ^ 2 * pPlus + DMinus ^ 2 * pMinus) / denom +
    (4 * (DPlus - DMinus) ^ 2 * pPlus * pMinus * H / denom) *
      ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
        ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
        (t / tc) ^ (n + 1))

/-- Definitional formula for `markovSwitchingKurtosisSeries`. -/
theorem markovSwitchingKurtosisSeries_def (H DPlus DMinus τPlus τMinus t : ℝ) :
    markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus t =
      let pPlus := switchingStationaryProbPlus τPlus τMinus
      let pMinus := switchingStationaryProbMinus τPlus τMinus
      let tc := switchingCorrTime τPlus τMinus
      let denom := (DPlus * pPlus + DMinus * pMinus) ^ 2
      3 * ((DPlus ^ 2 * pPlus + DMinus ^ 2 * pMinus) / denom +
        (4 * (DPlus - DMinus) ^ 2 * pPlus * pMinus * H / denom) *
          ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
            ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
            (t / tc) ^ (n + 1)) := by
  dsimp only [markovSwitchingKurtosisSeries]

/-! ### Two-Component Gaussian Mixture and PDF Hellinger Distance -/

/-- Density `p f_1(x) + (1 - p) f_2(x)` of a two-component zero-mean Gaussian mixture with
variances `σ₁Sq` and `σ₂Sq` (`\label{appendix:kurtosis_gaussian_mixture}`). -/
noncomputable def gaussianMixturePDF (p : ℝ) (σ₁Sq σ₂Sq : ℝ≥0) (x : ℝ) : ℝ :=
  p * gaussianPDFReal 0 σ₁Sq x + (1 - p) * gaussianPDFReal 0 σ₂Sq x

/-- Definitional formula for `gaussianMixturePDF`. -/
theorem gaussianMixturePDF_def (p : ℝ) (σ₁Sq σ₂Sq : ℝ≥0) (x : ℝ) :
    gaussianMixturePDF p σ₁Sq σ₂Sq x =
      p * gaussianPDFReal 0 σ₁Sq x + (1 - p) * gaussianPDFReal 0 σ₂Sq x := by
  dsimp only [gaussianMixturePDF]

/-- Probability measure `ENNReal.ofReal p • N(0, σ₁²) + ENNReal.ofReal (1 - p) • N(0, σ₂²)` of a
two-component zero-mean Gaussian mixture. -/
noncomputable def gaussianMixtureMeasure (p : ℝ) (σ₁Sq σ₂Sq : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal p • gaussianReal 0 σ₁Sq + ENNReal.ofReal (1 - p) • gaussianReal 0 σ₂Sq

/-- Definitional formula for `gaussianMixtureMeasure`. -/
theorem gaussianMixtureMeasure_def (p : ℝ) (σ₁Sq σ₂Sq : ℝ≥0) :
    gaussianMixtureMeasure p σ₁Sq σ₂Sq =
      ENNReal.ofReal p • gaussianReal 0 σ₁Sq +
        ENNReal.ofReal (1 - p) • gaussianReal 0 σ₂Sq := by
  dsimp only [gaussianMixtureMeasure]

/-- Closed-form kurtosis `3 (p σ₁⁴ + (1 - p) σ₂⁴) / (p σ₁² + (1 - p) σ₂²)²` of a two-component
zero-mean Gaussian mixture (`\label{appendix:kurtosis_gaussian_mixture}`). -/
noncomputable def gaussianMixtureKurtosis (p σ₁Sq σ₂Sq : ℝ) : ℝ :=
  3 * (p * σ₁Sq ^ 2 + (1 - p) * σ₂Sq ^ 2) / (p * σ₁Sq + (1 - p) * σ₂Sq) ^ 2

/-- Definitional formula for `gaussianMixtureKurtosis`. -/
theorem gaussianMixtureKurtosis_def (p σ₁Sq σ₂Sq : ℝ) :
    gaussianMixtureKurtosis p σ₁Sq σ₂Sq =
      3 * (p * σ₁Sq ^ 2 + (1 - p) * σ₂Sq ^ 2) / (p * σ₁Sq + (1 - p) * σ₂Sq) ^ 2 := by
  dsimp only [gaussianMixtureKurtosis]

/-- Variance-ratio kurtosis `3 (p c² + (1 - p)) / (p c + (1 - p))²` with `c = σ₁² / σ₂²`
(`\label{eq:kurtosis_wrt_p}`). -/
noncomputable def gaussianMixtureKurtosisRatio (p c : ℝ) : ℝ :=
  3 * (p * c ^ 2 + (1 - p)) / (p * c + (1 - p)) ^ 2

/-- Definitional formula for `gaussianMixtureKurtosisRatio`. -/
theorem gaussianMixtureKurtosisRatio_def (p c : ℝ) :
    gaussianMixtureKurtosisRatio p c =
      3 * (p * c ^ 2 + (1 - p)) / (p * c + (1 - p)) ^ 2 := by
  dsimp only [gaussianMixtureKurtosisRatio]

/-- Maximum kurtosis `K_max(c) = 3 (c + 1)² / (4 c)` over `p ∈ [0, 1]` for fixed variance ratio
`c`. -/
noncomputable def gaussianMixtureKurtosisMax (c : ℝ) : ℝ :=
  3 * (c + 1) ^ 2 / (4 * c)

/-- Definitional formula for `gaussianMixtureKurtosisMax`. -/
theorem gaussianMixtureKurtosisMax_def (c : ℝ) :
    gaussianMixtureKurtosisMax c = 3 * (c + 1) ^ 2 / (4 * c) := by
  dsimp only [gaussianMixtureKurtosisMax]

/-- Squared Hellinger distance `H²(p, q) = 1 - ∫_ℝ √(p(x) q(x)) dx` between two real probability
density functions (`\label{hellinger}`). -/
noncomputable def pdfHellingerSq (p q : ℝ → ℝ) : ℝ :=
  1 - ∫ x : ℝ, Real.sqrt (p x * q x)

/-- Definitional formula for `pdfHellingerSq`. -/
theorem pdfHellingerSq_def (p q : ℝ → ℝ) :
    pdfHellingerSq p q = 1 - ∫ x : ℝ, Real.sqrt (p x * q x) := by
  dsimp only [pdfHellingerSq]

end Papers.arxiv_2501_10472
