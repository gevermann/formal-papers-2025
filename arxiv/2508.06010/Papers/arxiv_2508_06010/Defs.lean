module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, Angel Piotrowski, Ian
   Anderson, "Valuation Measure of the Stock Market using Stochastic Volatility and Stock
   Earnings", arXiv:2508.06010 (v2), https://arxiv.org/abs/2508.06010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.Ring

/-!
# Definitions for the Three-Asset Financial Simulator Time Series Model

Core mathematical definitions and model equation predicates from Andrey Sarantsev,
Angel Piotrowski, and Ian Anderson, *Valuation Measure of the Stock Market using Stochastic
Volatility and Stock Earnings* (`arXiv:2508.06010v2`,
`simulator.tex`).

## Main declarations

* `Papers.arxiv_2508_06010.geomReturnOfArith`, `arithReturnOfGeom`: geometric vs. arithmetic
  return conversions (`simulator.tex` Section 2.1).
* `Papers.arxiv_2508_06010.trailingAvgEarnings`, `earningsGrowth`, `avgEarningsGrowth`,
  `wealthProcess`, `valuationMeasure`: $L$-year trailing averaged earnings $\overline{E}(t)$,
  annual and averaged log earnings growth $G(t), \overline{G}(t)$, cumulative geometric wealth
  $W(t)$, and the detrended valuation measure $H(t)$ (`eq:trailing`–`eq:bubble-def`).
* `Papers.arxiv_2508_06010.sampleMean`, `sampleVar`, `empiricalACF`, `acfL1Norm`: sample
  autocorrelation function $\hat{\rho}(k)$ and 5-lag $L_1$ statistic (`simulator.tex` Section 3).
* `Papers.arxiv_2508_06010.silvermanBandwidth`, `multivariateProductGaussianKDE`: modified
  Silverman bandwidth (`eq:sigma-KDE`) and multivariate product Gaussian kernel density estimator
  (`simulator.tex` Section 7.2).
* `Papers.arxiv_2508_06010.linearStockWeight`, `wealthStepWithRuin`,
  `frequentContributionFactor`, `frequentContributionValue`: portfolio glidepath interpolation,
  wealth evolution absorbed at zero, and sub-annual contribution/withdrawal compounding
  (`simulator.tex` Sections 7.1, 7.3, 7.4).
* `Papers.arxiv_2508_06010.SimplifiedDurationEquations`, `BubbleEarningsEquations`,
  `CompleteAssetEquations`: almost-sure recurrence equations for the simplified model with stock
  duration (`eq:duration-system`), the combined S&P returns/earnings model (`eq:bubble-model`),
  and the complete three-asset four-factor model (`eq:complete-returns`, `eq:complete-factors`).

## Source correspondence

* Section 2.1 (`simulator.tex:87-89`): `geomReturnOfArith`, `arithReturnOfGeom`
* Section 3 (`simulator.tex:146-148`): `sampleMean`, `sampleVar`, `empiricalACF`, `acfL1Norm`
* Section 4.5 (`eq:duration-system`, `simulator.tex:275-283`): `SimplifiedDurationEquations`
* Section 5.1 (`eq:trailing`–`eq:bubble-def`, `simulator.tex:327-341`): `trailingAvgEarnings`,
  `earningsGrowth`, `avgEarningsGrowth`, `wealthProcess`, `valuationMeasure`
* Section 5.3 (`eq:bubble-model`, `simulator.tex:422-431`): `BubbleEarningsEquations`
* Section 6.4 (`eq:complete-returns`, `eq:complete-factors`, `simulator.tex:609-627`):
  `CompleteAssetEquations`
* Section 7.1–7.4 (`eq:sigma-KDE`, `simulator.tex:839-901`): `linearStockWeight`,
  `silvermanBandwidth`, `multivariateProductGaussianKDE`, `wealthStepWithRuin`,
  `frequentContributionValue`
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_06010

/-! ### Geometric and arithmetic returns (Section 2.1) -/

/-- Geometric (logarithmic) return $r_g = \ln(1 + r_a)$ corresponding to arithmetic return $r_a$. -/
noncomputable def geomReturnOfArith (rA : ℝ) : ℝ :=
  Real.log (1 + rA)

/-- Definitional unfolding of `geomReturnOfArith`. -/
lemma geomReturnOfArith_def : geomReturnOfArith = fun rA ↦ Real.log (1 + rA) := rfl

/-- Evaluation of `geomReturnOfArith`. -/
@[simp, grind =]
lemma geomReturnOfArith_apply (rA : ℝ) : geomReturnOfArith rA = Real.log (1 + rA) := rfl

/-- Arithmetic return $r_a = \exp(r_g) - 1$ corresponding to geometric return $r_g$. -/
noncomputable def arithReturnOfGeom (rG : ℝ) : ℝ :=
  Real.exp rG - 1

/-- Definitional unfolding of `arithReturnOfGeom`. -/
lemma arithReturnOfGeom_def : arithReturnOfGeom = fun rG ↦ Real.exp rG - 1 := rfl

/-- Evaluation of `arithReturnOfGeom`. -/
@[simp, grind =]
lemma arithReturnOfGeom_apply (rG : ℝ) : arithReturnOfGeom rG = Real.exp rG - 1 := rfl

/-- Converting arithmetic return $r_a > -1$ to geometric and back recovers $r_a$. -/
lemma arithReturnOfGeom_geomReturnOfArith {rA : ℝ} (hrA : -1 < rA) :
    arithReturnOfGeom (geomReturnOfArith rA) = rA := by
  simp only [arithReturnOfGeom_apply, geomReturnOfArith_apply]
  rw [Real.exp_log (by linarith)]
  ring

/-- Converting geometric return $r_g$ to arithmetic and back recovers $r_g$. -/
lemma geomReturnOfArith_arithReturnOfGeom (rG : ℝ) :
    geomReturnOfArith (arithReturnOfGeom rG) = rG := by
  simp only [geomReturnOfArith_apply, arithReturnOfGeom_apply, add_sub_cancel]
  exact Real.log_exp rG

/-! ### Earnings, trailing averages, wealth, and valuation measure (Section 5.1) -/

/-- Trailing $L$-period average earnings $\overline{E}(t) = \frac{1}{L} \sum_{s=0}^{L-1} E(t - s)$
(`eq:trailing`). -/
noncomputable def trailingAvgEarnings (L : ℕ) (E : ℤ → ℝ) (t : ℤ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ s ∈ Finset.range L, E (t - (s : ℤ))

/-- Definitional unfolding of `trailingAvgEarnings`. -/
lemma trailingAvgEarnings_def (L : ℕ) (E : ℤ → ℝ) :
    trailingAvgEarnings L E = fun t ↦ (L : ℝ)⁻¹ * ∑ s ∈ Finset.range L, E (t - (s : ℤ)) := rfl

/-- Evaluation of `trailingAvgEarnings`. -/
@[simp, grind =]
lemma trailingAvgEarnings_apply (L : ℕ) (E : ℤ → ℝ) (t : ℤ) :
    trailingAvgEarnings L E t = (L : ℝ)⁻¹ * ∑ s ∈ Finset.range L, E (t - (s : ℤ)) := rfl

/-- Annual logarithmic earnings growth $G(t) = \ln E(t) - \ln E(t - 1)$. -/
noncomputable def earningsGrowth (E : ℤ → ℝ) (t : ℤ) : ℝ :=
  Real.log (E t) - Real.log (E (t - 1))

/-- Definitional unfolding of `earningsGrowth`. -/
lemma earningsGrowth_def (E : ℤ → ℝ) :
    earningsGrowth E = fun t ↦ Real.log (E t) - Real.log (E (t - 1)) := rfl

/-- Evaluation of `earningsGrowth`. -/
@[simp, grind =]
lemma earningsGrowth_apply (E : ℤ → ℝ) (t : ℤ) :
    earningsGrowth E t = Real.log (E t) - Real.log (E (t - 1)) := rfl

/-- Trailing averaged earnings log-growth
$\overline{G}(t) = \ln \overline{E}(t) - \ln \overline{E}(t - 1)$ (`eq:trailing`). -/
noncomputable def avgEarningsGrowth (L : ℕ) (E : ℤ → ℝ) (t : ℤ) : ℝ :=
  Real.log (trailingAvgEarnings L E t) - Real.log (trailingAvgEarnings L E (t - 1))

/-- Definitional unfolding of `avgEarningsGrowth`. -/
lemma avgEarningsGrowth_def (L : ℕ) (E : ℤ → ℝ) :
    avgEarningsGrowth L E =
      fun t ↦ Real.log (trailingAvgEarnings L E t) - Real.log (trailingAvgEarnings L E (t - 1)) :=
  rfl

/-- Evaluation of `avgEarningsGrowth`. -/
@[simp, grind =]
lemma avgEarningsGrowth_apply (L : ℕ) (E : ℤ → ℝ) (t : ℤ) :
    avgEarningsGrowth L E t =
      Real.log (trailingAvgEarnings L E t) - Real.log (trailingAvgEarnings L E (t - 1)) := rfl

/-- Cumulative geometric wealth process $W(t) = \exp(\sum_{s=1}^t Q(s))$ for $t \in \mathbb{N}$
with $W(0) = 1$ (`simulator.tex` Section 5.1). -/
noncomputable def wealthProcess (Q : ℤ → ℝ) (t : ℕ) : ℝ :=
  Real.exp (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1))

/-- Definitional unfolding of `wealthProcess`. -/
lemma wealthProcess_def (Q : ℤ → ℝ) :
    wealthProcess Q = fun t ↦ Real.exp (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1)) := rfl

/-- Evaluation of `wealthProcess`. -/
@[simp, grind =]
lemma wealthProcess_apply (Q : ℤ → ℝ) (t : ℕ) :
    wealthProcess Q t = Real.exp (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1)) := rfl

/-- Initial wealth $W(0) = 1$. -/
lemma wealthProcess_zero (Q : ℤ → ℝ) : wealthProcess Q 0 = 1 := by
  simp [wealthProcess_apply]

/-- Detrended stock market valuation measure
$H(t) = \ln W(t) - \ln \overline{E}(t) - c t = \sum_{s=1}^t Q(s) - \ln \overline{E}(t) - c t$
(`eq:bubble-def`). -/
noncomputable def valuationMeasure (L : ℕ) (c : ℝ) (Q E : ℤ → ℝ) (t : ℕ) : ℝ :=
  (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1)) - Real.log (trailingAvgEarnings L E (t : ℤ)) -
    c * (t : ℝ)

/-- Definitional unfolding of `valuationMeasure`. -/
lemma valuationMeasure_def (L : ℕ) (c : ℝ) (Q E : ℤ → ℝ) :
    valuationMeasure L c Q E = fun t ↦
      (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1)) - Real.log (trailingAvgEarnings L E (t : ℤ)) -
        c * (t : ℝ) := rfl

/-- Evaluation of `valuationMeasure`. -/
@[simp, grind =]
lemma valuationMeasure_apply (L : ℕ) (c : ℝ) (Q E : ℤ → ℝ) (t : ℕ) :
    valuationMeasure L c Q E t =
      (∑ s ∈ Finset.range t, Q ((s : ℤ) + 1)) - Real.log (trailingAvgEarnings L E (t : ℤ)) -
        c * (t : ℝ) := rfl

/-- Identity $H(t) = \ln W(t) - \ln \overline{E}(t) - c t$ (`eq:bubble-def`). -/
lemma valuationMeasure_eq_log_wealth_sub (L : ℕ) (c : ℝ) (Q E : ℤ → ℝ) (t : ℕ) :
    valuationMeasure L c Q E t =
      Real.log (wealthProcess Q t) - Real.log (trailingAvgEarnings L E (t : ℤ)) - c * (t : ℝ) := by
  simp [valuationMeasure_apply, wealthProcess_apply, Real.log_exp]

/-! ### Empirical autocorrelation statistics (Section 3) -/

/-- Sample mean $\overline{x} = \frac{1}{N} \sum_{j=0}^{N-1} x_j$ of a finite sample. -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, x j

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {N : ℕ} (x : Fin N → ℝ) :
    sampleMean x = (N : ℝ)⁻¹ * ∑ j : Fin N, x j := rfl

/-- Evaluation of `sampleMean`. -/
@[simp, grind =]
lemma sampleMean_apply {N : ℕ} (x : Fin N → ℝ) :
    sampleMean x = (N : ℝ)⁻¹ * ∑ j : Fin N, x j := rfl

/-- Sample variance $s^2 = \frac{1}{N} \sum_{j=0}^{N-1} (x_j - \overline{x})^2$. -/
noncomputable def sampleVar {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (x j - sampleMean x) ^ 2

/-- Definitional unfolding of `sampleVar`. -/
lemma sampleVar_def {N : ℕ} (x : Fin N → ℝ) :
    sampleVar x = (N : ℝ)⁻¹ * ∑ j : Fin N, (x j - sampleMean x) ^ 2 := rfl

/-- Evaluation of `sampleVar`. -/
@[simp, grind =]
lemma sampleVar_apply {N : ℕ} (x : Fin N → ℝ) :
    sampleVar x = (N : ℝ)⁻¹ * ∑ j : Fin N, (x j - sampleMean x) ^ 2 := rfl

/-- Empirical lag-$k$ autocorrelation
$\hat{\rho}(k) = \frac{1}{N s^2} \sum_{j + k < N} (x_j - \overline{x})(x_{j+k} - \overline{x})$
(`simulator.tex` Section 3). -/
noncomputable def empiricalACF {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  ((N : ℝ) * sampleVar x)⁻¹ *
    ∑ j ∈ Finset.range N,
      if h : j + k < N then
        (x ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j k) h⟩ - sampleMean x) *
          (x ⟨j + k, h⟩ - sampleMean x)
      else 0

/-- Evaluation of `empiricalACF`. -/
@[simp, grind =]
lemma empiricalACF_apply {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    empiricalACF x k =
      ((N : ℝ) * sampleVar x)⁻¹ *
        ∑ j ∈ Finset.range N,
          if h : j + k < N then
            (x ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j k) h⟩ - sampleMean x) *
              (x ⟨j + k, h⟩ - sampleMean x)
          else 0 := rfl

/-- Five-lag $L_1$ autocorrelation statistic $L_1 = \sum_{k=1}^5 |\hat{\rho}(k)|$
(`simulator.tex` Section 3). -/
noncomputable def acfL1Norm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 5, |empiricalACF x k|

/-- Evaluation of `acfL1Norm`. -/
@[simp, grind =]
lemma acfL1Norm_apply {N : ℕ} (x : Fin N → ℝ) :
    acfL1Norm x = ∑ k ∈ Finset.Icc 1 5, |empiricalACF x k| := rfl

/-! ### Multivariate product Gaussian KDE and simulator formulas (Section 7) -/

/-- Modified Silverman rule-of-thumb bandwidth (`eq:sigma-KDE`)
$\sigma = \left(\frac{4}{d+2}\right)^{1/(d+4)} N^{-1/(d+4)} \min\left(s, \frac{r}{1.34}\right)$. -/
noncomputable def silvermanBandwidth (d N : ℕ) (s r : ℝ) : ℝ :=
  ((4 : ℝ) / ((d : ℝ) + 2)) ^ ((1 : ℝ) / ((d : ℝ) + 4)) *
    (N : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 4)) * min s (r / 1.34)

/-- Evaluation of `silvermanBandwidth`. -/
@[simp, grind =]
lemma silvermanBandwidth_apply (d N : ℕ) (s r : ℝ) :
    silvermanBandwidth d N s r =
      ((4 : ℝ) / ((d : ℝ) + 2)) ^ ((1 : ℝ) / ((d : ℝ) + 4)) *
        (N : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 4)) * min s (r / 1.34) := rfl

/-- Multivariate diagonal-covariance product Gaussian kernel density estimator
$F(\mathbf{x}) = \frac{1}{N} \sum_{k=1}^N \prod_{i=1}^d \varphi(x_i, z_i(k), \sigma_i)$
(`simulator.tex` Section 7.2). -/
noncomputable def multivariateProductGaussianKDE {N d : ℕ}
    (z : Fin N → Fin d → ℝ) (σ : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, ∏ i : Fin d,
    ProbabilityTheory.gaussianPDFReal (z k i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ (x i)

/-- Evaluation of `multivariateProductGaussianKDE`. -/
@[simp, grind =]
lemma multivariateProductGaussianKDE_apply {N d : ℕ}
    (z : Fin N → Fin d → ℝ) (σ : Fin d → ℝ) (x : Fin d → ℝ) :
    multivariateProductGaussianKDE z σ x =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ∏ i : Fin d,
        ProbabilityTheory.gaussianPDFReal (z k i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ (x i) := rfl

/-- Linearly interpolated stock allocation $w(t) = w_0 + \frac{t}{T}(w_T - w_0)$
(`simulator.tex` Section 7.1). -/
noncomputable def linearStockWeight (w0 wT : ℝ) (T t : ℕ) : ℝ :=
  w0 + ((t : ℝ) / (T : ℝ)) * (wT - w0)

/-- Evaluation of `linearStockWeight`. -/
@[simp, grind =]
lemma linearStockWeight_apply (w0 wT : ℝ) (T t : ℕ) :
    linearStockWeight w0 wT T t = w0 + ((t : ℝ) / (T : ℝ)) * (wT - w0) := rfl

/-- One-year wealth step absorbed at zero upon ruin (`simulator.tex` Section 7.3). -/
noncomputable def wealthStepWithRuin (W r c : ℝ) : ℝ :=
  if W ≤ 0 then 0 else max 0 (W * (1 + r) + c)

/-- Evaluation of `wealthStepWithRuin`. -/
@[simp, grind =]
lemma wealthStepWithRuin_apply (W r c : ℝ) :
    wealthStepWithRuin W r c = if W ≤ 0 then 0 else max 0 (W * (1 + r) + c) := rfl

/-- Sub-annual contribution/withdrawal compounding sum
$\frac{w}{T} \sum_{t=1}^T (1 + r)^{1 - t/T}$ (`simulator.tex` Section 7.4). -/
noncomputable def frequentContributionValue (w r : ℝ) (T : ℕ) : ℝ :=
  (w / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (1 + r) ^ ((1 : ℝ) - (t : ℝ) / (T : ℝ))

/-- Evaluation of `frequentContributionValue`. -/
@[simp, grind =]
lemma frequentContributionValue_apply (w r : ℝ) (T : ℕ) :
    frequentContributionValue w r T =
      (w / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (1 + r) ^ ((1 : ℝ) - (t : ℝ) / (T : ℝ)) := rfl

/-! ### System equation predicates for Sections 4, 5, and 6 -/

/-- Almost-sure dynamics of the simplified three-asset model with stock duration
(`eq:duration-system`, `simulator.tex:275-283`). -/
def SimplifiedDurationEquations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (aQ dQ cQ aI dI cI αV βV αR βR aB dB : ℝ)
    (ZQ ZI ZB ZV ZR V R Q I B : ℤ → Ω → ℝ) : Prop :=
  (∀ t, ∀ᵐ ω ∂μ, 0 < V t ω ∧ 0 < R t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, Real.log (V t ω) = αV + βV * Real.log (V (t - 1) ω) + ZV t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, Real.log (R t ω) = αR + βR * Real.log (R (t - 1) ω) + ZR t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, Q t ω = aQ * V t ω - dQ * (R t ω - R (t - 1) ω) + cQ + V t ω * ZQ t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, I t ω = aI * V t ω - dI * (R t ω - R (t - 1) ω) + cI + V t ω * ZI t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, B t ω = 0.01 * R (t - 1) ω - aB - dB * (R t ω - R (t - 1) ω) + ZB t ω)

/-- Almost-sure dynamics of the combined S&P returns and earnings model (`eq:bubble-model` and
`eq:earnings-vol`, `simulator.tex:417-431`). -/
def BubbleEarningsEquations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℕ) (g cG c h b αV βV : ℝ)
    (ZG ZV U E EBar G GBar H Q V : ℤ → Ω → ℝ) : Prop :=
  (∀ t, ∀ᵐ ω ∂μ, 0 < E t ω ∧ 0 < V t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, EBar t ω = trailingAvgEarnings L (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, G t ω = earningsGrowth (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, GBar t ω = avgEarningsGrowth L (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, G t ω = g * V t ω + cG + V t ω * ZG t ω) ∧
  (∀ t : ℕ, ∀ᵐ ω ∂μ, H (t : ℤ) ω = valuationMeasure L c (fun s ↦ Q s ω) (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, H t ω - H (t - 1) ω = Q t ω - GBar t ω - c) ∧
  (∀ t, ∀ᵐ ω ∂μ, H t ω - h = b * (H (t - 1) ω - h) + U t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, Real.log (V t ω) = αV + βV * Real.log (V (t - 1) ω) + ZV t ω)

/-- Almost-sure dynamics of the complete three-asset four-factor model (`eq:complete-returns` and
`eq:complete-factors`, `simulator.tex:609-631`). -/
def CompleteAssetEquations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℕ) (aQ bQ cQ dQ kQ aI bI cI dI kI aB dB aV βV aR βR aS βS aG bG cG dG c : ℝ)
    (ZQ ZI ZB ZG ZR ZS ZV V R S E EBar G GBar H Q I B : ℤ → Ω → ℝ) : Prop :=
  (∀ t, ∀ᵐ ω ∂μ, 0 < V t ω ∧ 0 < R t ω ∧ 0 < E t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, EBar t ω = trailingAvgEarnings L (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, G t ω = earningsGrowth (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, GBar t ω = avgEarningsGrowth L (fun s ↦ E s ω) t) ∧
  (∀ t, ∀ᵐ ω ∂μ, Real.log (V t ω) = aV + βV * Real.log (V (t - 1) ω) + ZV t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, Real.log (R t ω) = aR + βR * Real.log (R (t - 1) ω) + ZR t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, S t ω = aS + βS * S (t - 1) ω + ZS t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ,
    G t ω = aG + bG * V t ω - cG * S (t - 1) ω - dG * (R t ω - R (t - 1) ω) + V t ω * ZG t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ,
    Q t ω = aQ + bQ * V t ω - cQ * S (t - 1) ω - dQ * (R t ω - R (t - 1) ω) -
      kQ * H (t - 1) ω + V t ω * ZQ t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ,
    I t ω = aI + bI * V t ω - cI * S (t - 1) ω - dI * (R t ω - R (t - 1) ω) -
      kI * H (t - 1) ω + V t ω * ZI t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, B t ω = 0.01 * R (t - 1) ω - aB - dB * (R t ω - R (t - 1) ω) + ZB t ω) ∧
  (∀ t, ∀ᵐ ω ∂μ, H t ω = Q t ω - GBar t ω + c + H (t - 1) ω)

end Papers.arxiv_2508_06010
