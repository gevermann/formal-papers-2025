module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18663/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Performance Analysis: Outage Probability, Nakagami-m Mixture, and EM Clustering

This module formalizes Section 4 (Performance Analysis) of
J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and
F. J. López-Martínez, *"Understanding the Role of Phase and Position Design in Fluid
Reconfigurable Intelligent Surfaces"* (`arXiv:2511.18663v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.18663».outageThreshold`, `Papers.«arxiv-2511.18663».outageProb`,
  `Papers.«arxiv-2511.18663».logb_one_add_mul_sq_lt_iff`,
  `Papers.«arxiv-2511.18663».outageProb_eq_cdf`,
  `Papers.«arxiv-2511.18663».outageProb_eq_cdf_of_map_eq_withDensity`:
  outage probability for a nonnegative channel magnitude random variable and its reduction to
  the cumulative distribution function at the SNR threshold.
* `Papers.«arxiv-2511.18663».nakagamiMixturePDF`,
  `Papers.«arxiv-2511.18663».nakagamiMixtureMeasure`,
  `Papers.«arxiv-2511.18663».nakagamiMixturePDF_of_pos`,
  `Papers.«arxiv-2511.18663».nakagamiMixtureMeasure_eq_withDensity`,
  `Papers.«arxiv-2511.18663».cdf_nakagamiMixtureMeasure`,
  `Papers.«arxiv-2511.18663».cdf_nakagamiMixtureMeasure_eq_one_sub`,
  `Papers.«arxiv-2511.18663».integral_pow_nakagamiMixtureMeasure`,
  `Papers.«arxiv-2511.18663».integral_sq_nakagamiMixtureMeasure`:
  finite Nakagami-$m$ mixture density, measure, cumulative distribution function, and moments.
* `Papers.«arxiv-2511.18663».paperEq11Expr`,
  `Papers.«arxiv-2511.18663».repairedOutageProbExpr`,
  `Papers.«arxiv-2511.18663».proposition1_repaired`,
  `Papers.«arxiv-2511.18663».paperEq11Expr_eq_repaired_of_one`,
  `Papers.«arxiv-2511.18663».paperEq11Expr_counterexample`:
  repaired closed-form outage probability under a Nakagami-$m$ mixture and an explicit
  two-component counterexample to the unweighted sum formula.
* `Papers.«arxiv-2511.18663».emEStep`,
  `Papers.«arxiv-2511.18663».emMStepAlpha`,
  `Papers.«arxiv-2511.18663».emMStepOmega`,
  `Papers.«arxiv-2511.18663».emMStepDelta`,
  `Papers.«arxiv-2511.18663».emMStepDeltaUpdated`,
  `Papers.«arxiv-2511.18663».emMStepShape`,
  `Papers.«arxiv-2511.18663».emEStep_pos`,
  `Papers.«arxiv-2511.18663».sum_emEStep_eq_one`,
  `Papers.«arxiv-2511.18663».emMStepAlpha_global_max`,
  `Papers.«arxiv-2511.18663».emMStepOmega_global_max`,
  `Papers.«arxiv-2511.18663».emMStepDelta_neg_counterexample`,
  `Papers.«arxiv-2511.18663».emMStepDelta_updated_nonneg`,
  `Papers.«arxiv-2511.18663».emMStepDeltaUpdated_pos_of_exists_ne`,
  `Papers.«arxiv-2511.18663».emMStepShape_pos`,
  `Papers.«arxiv-2511.18663».emMStepShape_quadratic`,
  `Papers.«arxiv-2511.18663».emMStepShape_updated_pos_and_quadratic`:
  Expectation–Maximization (EM) unsupervised clustering updates, simplex normalization, global
  M-step optimality for mixture weights and mean powers, a counterexample showing that evaluating
  $\Delta_i^{(k)}$ at the prior mean power $\Omega_i^{(k)}$ can yield a negative radicand and
  negative shape parameter, nonnegativity and strict positivity of the updated log-moment gap,
  and the Greenwood–Durand quadratic identity for the shape parameter update.

## Source correspondence

* Section IV-A (Section 4.1), Eq. (10) (`\label{eqOP}`): `outageThreshold`, `outageProb`,
  `logb_one_add_mul_sq_lt_iff`, `outageProb_eq_cdf`, `outageProb_eq_cdf_of_map_eq_withDensity`.
* Section IV-B (Section 4.2), Eq. (11) (`\label{eq7}`): `nakagamiMixturePDF`,
  `nakagamiMixturePDF_of_pos`, `nakagamiMixtureMeasure`, `nakagamiMixtureMeasure_eq_withDensity`,
  `cdf_nakagamiMixtureMeasure`, `cdf_nakagamiMixtureMeasure_eq_one_sub`,
  `integral_pow_nakagamiMixtureMeasure`, `integral_sq_nakagamiMixtureMeasure`.
* Section IV-B (Section 4.2), Algorithm 3 (`\label{algoritmo}`): `emEStep`, `emMStepAlpha`,
  `emMStepOmega`, `emMStepDelta`, `emMStepDeltaUpdated`, `emMStepShape`,
  `emMStepDelta_neg_counterexample`, `emMStepDeltaUpdated_pos_of_exists_ne`,
  `emMStepShape_updated_pos_and_quadratic`, and their normalization and optimality properties.
* Section IV-B (Section 4.2), Proposition 1 & Eq. (12) (`\label{Propo1}`, `\label{eq11}`):
  `paperEq11Expr`, `repairedOutageProbExpr`, `proposition1_repaired`,
  `paperEq11Expr_eq_repaired_of_one`, `paperEq11Expr_counterexample`.

## Formalization notes

* In `\label{Propo1}` (`\eqref{eq11}` of `arXiv:2511.18663v1`), the outage probability of the
  $\mathcal{Q}$-component Nakagami-$m$ mixture is stated as
  $1 - \sum_{i=1}^{\mathcal{Q}} \Gamma(m_i, m_i(2^{R_{\mathrm{th}}} - 1) /
  (\Omega_i \overline{\gamma})) / \Gamma(m_i)$ without the mixture weights $\alpha_i$
  from `\eqref{eq7}`. For $\mathcal{Q} = 1$ (where
  $\alpha_1 = 1$), both expressions agree (`paperEq11Expr_eq_repaired_of_one`), whereas for
  $\mathcal{Q} \ge 2$ the unweighted sum can even be negative: for $\mathcal{Q} = 2$,
  $\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, and
  $\overline{\gamma} = 10$, `\eqref{eq11}` equals $1 - 2 e^{-1/10} < 0$, while the true outage
  probability is $1 - e^{-1/10} > 0$ (`paperEq11Expr_counterexample`).
* In `\eqref{eq7}`, the intermediate component notation $\varphi_i(r; m_i, \alpha_i)$ writes
  $\alpha_i$ in place of $\Omega_i$ (as written in Algorithm `\ref{algoritmo}`), while the
  explicit formula on the right-hand side of `\eqref{eq7}` uses $\Omega_i$.
* In Algorithm `\ref{algoritmo}` (`\Delta_i^{(k)}`), the summation upper limit is written $t$
  rather than the sample count $t_{\mathrm{sp}}$, and the log-moment difference uses the prior
  iterate $\Omega_i^{(k)}$ rather than the updated $\Omega_i^{(k+1)}$; using the prior iterate
  can make $\Delta_i^{(k)} < -3/4 < 0$ so that both the Greenwood–Durand radicand
  $1 + 4\Delta_i^{(k)}/3$ and the shape update $m_i^{(k+1)}$ become strictly negative
  (`emMStepDelta_neg_counterexample`). Nonnegativity (`emMStepDelta_updated_nonneg`) and,
  whenever two samples have distinct squares, strict positivity
  (`emMStepDeltaUpdated_pos_of_exists_ne`) and positive quadratic shape updates
  (`emMStepShape_updated_pos_and_quadratic`) hold when evaluated at the updated mean power
  `emMStepOmega`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Outage Probability -/

/-- The channel magnitude outage threshold $\sqrt{(2^R - 1) / \overline{\gamma}}$ corresponding to
target rate $R$ and average transmit SNR $\overline{\gamma}$. -/
def outageThreshold (R γBar : ℝ) : ℝ :=
  Real.sqrt ((2 ^ R - 1) / γBar)

/-- Unfolding lemma for `outageThreshold`. -/
theorem outageThreshold_def (R γBar : ℝ) :
    outageThreshold R γBar = Real.sqrt ((2 ^ R - 1) / γBar) := by rfl

/-- The outage threshold is always nonnegative. -/
theorem outageThreshold_nonneg (R γBar : ℝ) : 0 ≤ outageThreshold R γBar :=
  Real.sqrt_nonneg _

/-- Squaring the outage threshold recovers $(2^R - 1) / \overline{\gamma}$ whenever $R \ge 0$
and $\overline{\gamma} > 0$. -/
theorem outageThreshold_sq {R γBar : ℝ} (hR : 0 ≤ R) (hγ : 0 < γBar) :
    (outageThreshold R γBar) ^ 2 = (2 ^ R - 1) / γBar := by
  rw [outageThreshold_def]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hpow) hγ.le)

/-- The outage threshold is strictly positive whenever $R > 0$ and $\overline{\gamma} > 0$. -/
theorem outageThreshold_pos {R γBar : ℝ} (hR : 0 < R) (hγ : 0 < γBar) :
    0 < outageThreshold R γBar := by
  rw [outageThreshold_def]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ R := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hpow) hγ)

/-- Outage probability $\Pr\{\log_2(1 + \overline{\gamma} Z^2) < R\}$ of a system with
equivalent channel magnitude random variable $Z$, average transmit SNR $\overline{\gamma}$, and
target rate $R$. -/
def outageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) : ℝ :=
  P.real {ω | Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R}

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) :
    outageProb P Z γBar R = P.real {ω | Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R} := by rfl

/-- Outage probability is always nonnegative. -/
theorem outageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) : 0 ≤ outageProb P Z γBar R :=
  measureReal_nonneg

/-- On a probability space, outage probability is at most $1$. -/
theorem outageProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (γBar R : ℝ) :
    outageProb P Z γBar R ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For $\overline{\gamma} > 0$ and $z \ge 0$, the rate outage inequality
$\log_2(1 + \overline{\gamma} z^2) < R$ holds if and only if
$z < \sqrt{(2^R - 1)/\overline{\gamma}}$. -/
theorem logb_one_add_mul_sq_lt_iff {γBar R z : ℝ} (hγ : 0 < γBar) (hz : 0 ≤ z) :
    Real.logb 2 (1 + γBar * z ^ 2) < R ↔ z < outageThreshold R γBar := by
  have hpos : 0 < 1 + γBar * z ^ 2 := by positivity
  rw [outageThreshold_def, Real.logb_lt_iff_lt_rpow one_lt_two hpos,
    add_comm 1 (γBar * z ^ 2), ← lt_sub_iff_add_lt, ← lt_div_iff₀' hγ, ← Real.lt_sqrt hz]

/-- Under $\overline{\gamma} > 0$ and $Z \ge 0$ almost surely, the outage probability equals the
probability of the sublevel event $\{Z < \mathrm{outageThreshold}\; R\; \overline{\gamma}\}$. -/
theorem outageProb_eq_measureReal_Iio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar) :
    outageProb P Z γBar R = P.real {ω | Z ω < outageThreshold R γBar} := by
  rw [outageProb_def]
  refine measureReal_congr ?_
  filter_upwards [hZ_nonneg] with ω hω
  exact logb_one_add_mul_sq_lt_iff hγ hω

/-- If $Z$ is nonnegative almost surely, a.e. measurable, and puts zero probability mass on the
threshold point, then the outage probability equals the cumulative distribution function of the
law of $Z$ evaluated at `outageThreshold R γBar`. -/
theorem outageProb_eq_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar)
    (hatom : P {ω | Z ω = outageThreshold R γBar} = 0) :
    outageProb P Z γBar R = cdf (P.map Z) (outageThreshold R γBar) := by
  rw [outageProb_eq_measureReal_Iio P hZ_nonneg hγ, Measure.cdf_map P Z hZ]
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
  · exact measure_mono fun ω (hω : Z ω < outageThreshold R γBar) ↦ hω.le
  · calc
      P (Z ⁻¹' Iic (outageThreshold R γBar))
          ≤ P ({ω | Z ω < outageThreshold R γBar} ∪ {ω | Z ω = outageThreshold R γBar}) := by
            refine measure_mono fun ω (hω : Z ω ≤ outageThreshold R γBar) ↦ ?_
            rcases lt_or_eq_of_le hω with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr heq
      _ ≤ P {ω | Z ω < outageThreshold R γBar} + P {ω | Z ω = outageThreshold R γBar} :=
            measure_union_le _ _
      _ = P {ω | Z ω < outageThreshold R γBar} := by rw [hatom, add_zero]

/-- Whenever the law of $Z$ is absolutely continuous with respect to Lebesgue measure (presented
as `volume.withDensity f`), singletons carry zero mass and the outage probability equals the
CDF of $P.\mathrm{map}\; Z$ at `outageThreshold R γBar`. -/
theorem outageProb_eq_cdf_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar)
    {f : ℝ → ℝ≥0∞} (hf : P.map Z = volume.withDensity f) :
    outageProb P Z γBar R = cdf (P.map Z) (outageThreshold R γBar) := by
  refine outageProb_eq_cdf P hZ hZ_nonneg hγ ?_
  have hpre : {ω | Z ω = outageThreshold R γBar} = Z ⁻¹' {outageThreshold R γBar} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton _), hf]
  exact withDensity_absolutelyContinuous volume f (measure_singleton _)

/-- Outage probability is monotone increasing in the target rate $R$. -/
theorem outageProb_mono_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (γBar : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    outageProb P Z γBar R₁ ≤ outageProb P Z γBar R₂ := by
  simp only [outageProb_def]
  exact measureReal_mono (fun ω (hω : Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R₁) ↦ hω.trans_le hR)

/-- For nonnegative SNR parameters $\gamma_1 \le \gamma_2$, outage probability is antitone in
$\overline{\gamma}$. -/
theorem outageProb_anti_snr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (R : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    outageProb P Z γ₂ R ≤ outageProb P Z γ₁ R := by
  simp only [outageProb_def]
  refine measureReal_mono fun ω (hω : Real.logb 2 (1 + γ₂ * (Z ω) ^ 2) < R) ↦ ?_
  have hpos : 0 < 1 + γ₁ * (Z ω) ^ 2 := by positivity
  have hle : 1 + γ₁ * (Z ω) ^ 2 ≤ 1 + γ₂ * (Z ω) ^ 2 := by
    gcongr
  exact (Real.logb_le_logb_of_le one_lt_two hpos hle).trans_lt hω

/-! ### Nakagami-m Mixture Distribution -/

/-- Probability density function of a $Q$-component Nakagami-$m$ mixture with weights $\alpha$,
shape parameters $m$, and mean powers $\Omega$. -/
def nakagamiMixturePDF (Q : ℕ) (α m Ω : Fin Q → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin Q, α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r

/-- Unfolding lemma for `nakagamiMixturePDF`. -/
theorem nakagamiMixturePDF_def (Q : ℕ) (α m Ω : Fin Q → ℝ) (r : ℝ) :
    nakagamiMixturePDF Q α m Ω r =
      ∑ i : Fin Q, α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r := by rfl

/-- The Nakagami-$m$ mixture PDF is nonnegative whenever all mixture weights are nonnegative. -/
theorem nakagamiMixturePDF_nonneg {Q : ℕ} {α : Fin Q → ℝ} (hα : ∀ i, 0 ≤ α i)
    (m Ω : Fin Q → ℝ) (r : ℝ) : 0 ≤ nakagamiMixturePDF Q α m Ω r :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hα i) (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i) r)

/-- The Nakagami-$m$ mixture PDF vanishes on the nonpositive half-line. -/
theorem nakagamiMixturePDF_of_nonpos (Q : ℕ) (α m Ω : Fin Q → ℝ) {r : ℝ} (hr : r ≤ 0) :
    nakagamiMixturePDF Q α m Ω r = 0 := by
  simp [nakagamiMixturePDF_def, TauCeti.Probability.nakagamiPDFReal_of_nonpos hr]

/-- The Nakagami-$m$ mixture PDF is Borel measurable in its real argument. -/
@[fun_prop]
theorem measurable_nakagamiMixturePDF (Q : ℕ) (α m Ω : Fin Q → ℝ) :
    Measurable (nakagamiMixturePDF Q α m Ω) := by
  unfold nakagamiMixturePDF
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (TauCeti.Probability.measurable_nakagamiPDFReal (m i) (Ω i))

/-- Explicit closed-form expression for the Nakagami-$m$ mixture PDF at $r > 0$ and positive
parameters $m_i > 0$, $\Omega_i > 0$. -/
theorem nakagamiMixturePDF_of_pos {Q : ℕ} (α : Fin Q → ℝ) {m Ω : Fin Q → ℝ}
    (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {r : ℝ} (hr : 0 < r) :
    nakagamiMixturePDF Q α m Ω r =
      ∑ i : Fin Q, α i * ((m i) ^ (m i) * r ^ (2 * m i) *
        Real.exp (-(m i * r ^ 2 / Ω i)) /
        ((2 : ℝ)⁻¹ * Real.Gamma (m i) * (Ω i) ^ (m i) * r)) := by
  rw [nakagamiMixturePDF_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hm, hΩ⟩ := hmΩ i
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hr]
  congr 1
  have hΓ : Real.Gamma (m i) ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hΩpow : (Ω i) ^ (m i) ≠ 0 := (Real.rpow_pos_of_pos hΩ (m i)).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hrpow : r ^ (2 * m i - 1) = r ^ (2 * m i) / r := by
    rw [Real.rpow_sub hr (2 * m i) 1, Real.rpow_one]
  have hexp : -(m i / Ω i * r ^ 2) = -(m i * r ^ 2 / Ω i) := by ring
  rw [Real.div_rpow hm.le hΩ.le, hrpow, hexp]
  field_simp

/-- The Nakagami-$m$ mixture PDF integrates to $1$ on $\mathbb{R}$ when the weights sum to $1$
and all component parameters are positive. -/
theorem integral_nakagamiMixturePDF {Q : ℕ} {α m Ω : Fin Q → ℝ}
    (hα : ∑ i : Fin Q, α i = 1) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    ∫ r, nakagamiMixturePDF Q α m Ω r = 1 := by
  unfold nakagamiMixturePDF
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin Q)),
      Integrable (fun r ↦ α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r) volume := by
    intro i _
    obtain ⟨hm, hΩ⟩ := hmΩ i
    let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
    have hdens : TauCeti.Probability.nakagamiMeasure (m i) (Ω i) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) x)) := by
      rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity]
      congr 1
      ext x
      exact TauCeti.Probability.nakagamiPDF_eq_ofReal (m i) (Ω i) x
    have hi : Integrable (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i)) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity hdens
        (TauCeti.Probability.measurable_nakagamiPDFReal (m i) (Ω i)).aemeasurable
        (Filter.Eventually.of_forall (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i)))
    exact hi.const_mul (α i)
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul,
    fun i ↦ TauCeti.Probability.integral_nakagamiPDFReal (hmΩ i).1 (hmΩ i).2, mul_one]
  exact hα

/-- Probability measure of a $Q$-component Nakagami-$m$ mixture with simplex weights $\alpha$,
shape parameters $m$, and mean powers $\Omega$. -/
def nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) : Measure ℝ :=
  TauCeti.Probability.finiteMixtureMeasure α
    (fun i ↦ TauCeti.Probability.nakagamiMeasure (m i) (Ω i))

/-- Unfolding lemma for `nakagamiMixtureMeasure`. -/
theorem nakagamiMixtureMeasure_def (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    nakagamiMixtureMeasure Q α m Ω =
      TauCeti.Probability.finiteMixtureMeasure α
        (fun i ↦ TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) := by rfl

/-- When all component shapes and mean powers are positive, the Nakagami-$m$ mixture measure is a
probability measure. -/
theorem isProbabilityMeasure_nakagamiMixtureMeasure (Q : ℕ)
    (α : StdSimplex NNReal (Fin Q)) (m Ω : Fin Q → ℝ)
    (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    IsProbabilityMeasure (nakagamiMixtureMeasure Q α m Ω) := by
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure

/-- The Nakagami-$m$ mixture measure has Lebesgue density `nakagamiMixturePDF`. -/
theorem nakagamiMixtureMeasure_eq_withDensity (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    nakagamiMixtureMeasure Q α m Ω =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (nakagamiMixturePDF Q (fun i ↦ (α.weights i : ℝ)) m Ω r)) := by
  ext s hs
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
    _root_.sum_apply, withDensity_apply _ hs]
  simp_rw [_root_.smul_apply, smul_eq_mul,
    TauCeti.Probability.nakagamiMeasure_eq_withDensity, withDensity_apply _ hs,
    ← lintegral_const_mul _ (TauCeti.Probability.measurable_nakagamiPDF _ _)]
  rw [← lintegral_finsetSum _ fun i _ ↦
    (TauCeti.Probability.measurable_nakagamiPDF (m i) (Ω i)).const_mul _]
  refine setLIntegral_congr_fun hs fun r _ ↦ ?_
  rw [nakagamiMixturePDF_def,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i) r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.nakagamiPDF_eq_ofReal,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- A random variable distributed according to a Nakagami-$m$ mixture is strictly positive
almost surely. -/
theorem ae_pos_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    ∀ᵐ r ∂nakagamiMixtureMeasure Q α m Ω, 0 < r := by
  rw [ae_iff, nakagamiMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
    _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]
  have hzero : TauCeti.Probability.nakagamiMeasure (m i) (Ω i) {r | ¬ 0 < r} = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_pos_nakagamiMeasure (m i) (Ω i))
  rw [hzero, mul_zero]

/-- Cumulative distribution function of a Nakagami-$m$ mixture on $x \ge 0$ in terms of the
regularized lower incomplete Gamma function. -/
theorem cdf_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : 0 ≤ x) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x =
      ∑ i : Fin Q, (α.weights i : ℝ) * TauCeti.regularizedGamma (m i) (m i / Ω i * x ^ 2) := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  rw [cdf_eq_real, measureReal_def, nakagamiMixtureMeasure_def,
    TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply]
  simp_rw [_root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hm, hΩ⟩ := hmΩ i
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_nakagamiMeasure_eq hm hΩ x, ite_eq_right (not_lt.mpr hx)]

/-- Cumulative distribution function of a Nakagami-$m$ mixture on $x \ge 0$ in complementary
upper incomplete Gamma form. -/
theorem cdf_nakagamiMixtureMeasure_eq_one_sub (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : 0 ≤ x) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x =
      1 - ∑ i : Fin Q, (α.weights i : ℝ) *
        (Real.upperIncompleteGamma (m i) (m i / Ω i * x ^ 2) / Real.Gamma (m i)) := by
  rw [cdf_nakagamiMixtureMeasure Q α m Ω hmΩ hx]
  have hsum : ∑ i : Fin Q, (α.weights i : ℝ) = 1 := by
    exact_mod_cast α.total_of_fintype
  have hcomp : ∀ i : Fin Q,
      TauCeti.regularizedGamma (m i) (m i / Ω i * x ^ 2) =
        1 - Real.upperIncompleteGamma (m i) (m i / Ω i * x ^ 2) / Real.Gamma (m i) := by
    intro i
    have hm := (hmΩ i).1
    rw [← Real.regularizedUpperGamma_of_pos_left hm,
      Real.regularizedUpperGamma_eq_one_sub hm]
    ring
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

/-- The cumulative distribution function of a Nakagami-$m$ mixture vanishes for $x < 0$. -/
theorem cdf_nakagamiMixtureMeasure_of_neg (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : x < 0) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x = 0 := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  rw [cdf_eq_real, measureReal_def, nakagamiMixtureMeasure_def,
    TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply]
  simp_rw [_root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨hm, hΩ⟩ := hmΩ i
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_nakagamiMeasure_eq hm hΩ x, ite_eq_left hx, mul_zero]

/-- Natural-power moments of a Nakagami-$m$ mixture with positive parameters. -/
theorem integral_pow_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) (n : ℕ) :
    ∫ x, x ^ n ∂nakagamiMixtureMeasure Q α m Ω =
      ∑ i : Fin Q, (α.weights i : ℝ) *
        ((Ω i / m i) ^ ((n : ℝ) / 2) * Real.Gamma (m i + (n : ℝ) / 2) / Real.Gamma (m i)) := by
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul,
      TauCeti.Probability.integral_pow_nakagamiMeasure (hmΩ i).1 (hmΩ i).2 n]
  · rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    intro i _
    exact TauCeti.Probability.integrable_pow_nakagamiMeasure (m i) (Ω i) n

/-- The second moment of a Nakagami-$m$ mixture is the weight-averaged mean power
$\sum_i \alpha_i \Omega_i$. -/
theorem integral_sq_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    ∫ x, x ^ 2 ∂nakagamiMixtureMeasure Q α m Ω =
      ∑ i : Fin Q, (α.weights i : ℝ) * Ω i := by
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, TauCeti.Probability.integral_sq_nakagamiMeasure (hmΩ i).1 (hmΩ i).2]
  · rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    intro i _
    exact TauCeti.Probability.integrable_pow_nakagamiMeasure (m i) (Ω i) 2

/-! ### Outage Probability under Nakagami-m Mixture & Disproof of Unweighted Formula -/

/-- The unweighted sum expression
$1 - \sum_{i=1}^Q \Gamma(m_i, m_i(2^{R_{\mathrm{th}}}-1)/(\Omega_i \overline{\gamma}))/\Gamma(m_i)$
written in the source paper's outage probability formula. -/
def paperEq11Expr (Q : ℕ) (m Ω : Fin Q → ℝ) (R_th γBar : ℝ) : ℝ :=
  1 - ∑ i : Fin Q,
    Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) / Real.Gamma (m i)

/-- Unfolding lemma for `paperEq11Expr`. -/
theorem paperEq11Expr_def (Q : ℕ) (m Ω : Fin Q → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr Q m Ω R_th γBar =
      1 - ∑ i : Fin Q,
        Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
          Real.Gamma (m i) := by rfl

/-- The repaired mixture-weighted outage probability expression
$1 - \sum_{i=1}^Q \alpha_i \Gamma(m_i, m_i(2^{R_{\mathrm{th}}}-1)/(\Omega_i \overline{\gamma})) /
\Gamma(m_i)$. -/
def repairedOutageProbExpr (Q : ℕ) (α m Ω : Fin Q → ℝ) (R_th γBar : ℝ) : ℝ :=
  1 - ∑ i : Fin Q,
    α i * (Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
      Real.Gamma (m i))

/-- Unfolding lemma for `repairedOutageProbExpr`. -/
theorem repairedOutageProbExpr_def (Q : ℕ) (α m Ω : Fin Q → ℝ) (R_th γBar : ℝ) :
    repairedOutageProbExpr Q α m Ω R_th γBar =
      1 - ∑ i : Fin Q,
        α i * (Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
          Real.Gamma (m i)) := by rfl

/-- Repaired outage probability formula: if $Z$ has a $Q$-component Nakagami-$m$ mixture law
with positive parameters $m_i > 0, \Omega_i > 0$, and $R_{\mathrm{th}} \ge 0$,
$\overline{\gamma} > 0$, then the outage probability equals `repairedOutageProbExpr`. -/
theorem proposition1_repaired {Ω_space : Type*} [MeasurableSpace Ω_space]
    {P : Measure Ω_space} {Z : Ω_space → ℝ} {Q : ℕ}
    {α : StdSimplex NNReal (Fin Q)} {m Ω : Fin Q → ℝ} {R_th γBar : ℝ}
    (hR : 0 ≤ R_th) (hγ : 0 < γBar) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i)
    (hZ : HasLaw Z (nakagamiMixtureMeasure Q α m Ω) P) :
    outageProb P Z γBar R_th =
      repairedOutageProbExpr Q (fun i ↦ (α.weights i : ℝ)) m Ω R_th γBar := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ := hZ.isProbabilityMeasure
  have hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
    have hpos : ∀ᵐ ω ∂P, 0 < Z ω := by
      rw [ae_iff]
      have hpre : {ω | ¬ 0 < Z ω} = Z ⁻¹' (Ioi (0 : ℝ))ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi.compl,
        hZ.map_eq]
      exact ae_iff.mp (ae_pos_nakagamiMixtureMeasure Q α m Ω)
    exact hpos.mono fun _ h ↦ h.le
  have hdens : P.map Z =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (nakagamiMixturePDF Q (fun i ↦ (α.weights i : ℝ)) m Ω r)) :=
    hZ.map_eq.trans (nakagamiMixtureMeasure_eq_withDensity Q α m Ω)
  rw [outageProb_eq_cdf_of_map_eq_withDensity P hZ.aemeasurable hZ_nonneg hγ hdens,
    hZ.map_eq,
    cdf_nakagamiMixtureMeasure_eq_one_sub Q α m Ω hmΩ (outageThreshold_nonneg R_th γBar),
    repairedOutageProbExpr_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outageThreshold_sq hR hγ, div_mul_div_comm]

/-- For a single-component mixture ($Q = 1$, $\alpha = 1$), the unweighted expression
`paperEq11Expr` coincides with `repairedOutageProbExpr`. -/
theorem paperEq11Expr_eq_repaired_of_one (m Ω : Fin 1 → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr 1 m Ω R_th γBar =
      repairedOutageProbExpr 1 (fun _ ↦ 1) m Ω R_th γBar := by
  simp [paperEq11Expr_def, repairedOutageProbExpr_def]

/-- For any simplex weight vector on `Fin 1`, `paperEq11Expr` coincides with
`repairedOutageProbExpr`. -/
theorem paperEq11Expr_eq_repaired_of_simplex_one (α : StdSimplex NNReal (Fin 1))
    (m Ω : Fin 1 → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr 1 m Ω R_th γBar =
      repairedOutageProbExpr 1 (fun i ↦ (α.weights i : ℝ)) m Ω R_th γBar := by
  have h0 : (α.weights 0 : ℝ) = 1 := by
    simp [StdSimplex.weights_apply_eq_one α 0]
  rw [paperEq11Expr_def, repairedOutageProbExpr_def, Fin.sum_univ_one, Fin.sum_univ_one,
    h0, one_mul]

/-- Uniform two-component probability vector $(1/2, 1/2)$ on `Fin 2`. -/
def uniformSimplexTwo : StdSimplex NNReal (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : NNReal))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]
    ext
    norm_num

/-- Each coordinate of `uniformSimplexTwo` has real value $1 / 2$. -/
@[simp]
theorem uniformSimplexTwo_apply (i : Fin 2) :
    (uniformSimplexTwo.weights i : ℝ) = 1 / 2 := by
  unfold uniformSimplexTwo
  simp

/-- Evaluation of the unweighted expression `paperEq11Expr` at $Q = 2$, $m = (1, 1)$,
$\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, $\overline{\gamma} = 10$. -/
theorem paperEq11Expr_counterexample_eval :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 = 1 - 2 * Real.exp (-(1 / 10)) := by
  rw [paperEq11Expr_def, Fin.sum_univ_two]
  have harg : (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) / (1 * 10) = 1 / 10 := by
    rw [Real.rpow_one]
    norm_num
  rw [harg, Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one]
  ring

/-- The unweighted expression `paperEq11Expr` is strictly negative at $Q = 2$, $m = (1, 1)$,
$\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, $\overline{\gamma} = 10$. -/
theorem paperEq11Expr_counterexample_neg :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 < 0 := by
  rw [paperEq11Expr_counterexample_eval]
  have hexp : -(1 / 10 : ℝ) + 1 < Real.exp (-(1 / 10)) :=
    Real.add_one_lt_exp (by norm_num)
  linarith

/-- Evaluation of the repaired weighted expression `repairedOutageProbExpr` at $Q = 2$,
$\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$,
$\overline{\gamma} = 10$. -/
theorem repairedOutageProbExpr_counterexample_eval :
    repairedOutageProbExpr 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 10 =
      1 - Real.exp (-(1 / 10)) := by
  rw [repairedOutageProbExpr_def, Fin.sum_univ_two]
  have harg : (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) / (1 * 10) = 1 / 10 := by
    rw [Real.rpow_one]
    norm_num
  rw [harg, Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one]
  ring

/-- The repaired weighted expression `repairedOutageProbExpr` is strictly positive at $Q = 2$,
$\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$,
$\overline{\gamma} = 10$. -/
theorem repairedOutageProbExpr_counterexample_pos :
    0 < repairedOutageProbExpr 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 10 := by
  rw [repairedOutageProbExpr_counterexample_eval]
  have hexp : Real.exp (-(1 / 10 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Disproof of the unweighted outage probability expression for $Q \ge 2$: for a balanced
two-component Rayleigh ($m = (1, 1)$) mixture with unit mean powers $\Omega = (1, 1)$, rate
$R_{\mathrm{th}} = 1$, and average SNR $\overline{\gamma} = 10$, the unweighted sum is negative
while the true outage probability is strictly positive. -/
theorem paperEq11Expr_counterexample :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 ≠
      outageProb (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1)) id 10 1 := by
  have hmΩ : ∀ i : Fin 2, (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  have hlaw : HasLaw id
      (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1))
      (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [proposition1_repaired zero_le_one (by norm_num) hmΩ hlaw]
  have hwt : (fun i : Fin 2 ↦ (uniformSimplexTwo.weights i : ℝ)) = fun _ ↦ 1 / 2 :=
    funext uniformSimplexTwo_apply
  rw [hwt]
  linarith [paperEq11Expr_counterexample_neg, repairedOutageProbExpr_counterexample_pos]

/-! ### EM-Based Unsupervised Clustering -/

/-- Expectation step (E-step) membership coefficient $\tau_{ij}$ for component
$i \in \mathrm{Fin}\; Q$ and training sample $j \in \mathrm{Fin}\; T_{\mathrm{sp}}$ under a
$Q$-component Nakagami-$m$ mixture model. -/
def emEStep (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ)
    (i : Fin Q) (j : Fin T_sp) : ℝ :=
  (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j)) /
    ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) (samples j)

/-- Unfolding lemma for `emEStep`. -/
theorem emEStep_def (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ)
    (i : Fin Q) (j : Fin T_sp) :
    emEStep Q T_sp α m Ω samples i j =
      (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j)) /
        ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) (samples j) := by rfl

private lemma emEStep_denom_pos {Q : ℕ} {α m Ω : Fin Q → ℝ} {x : ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hx : 0 < x) :
    0 < ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) x := by
  have hne : (Finset.univ : Finset (Fin Q)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra hemp
    have : IsEmpty (Fin Q) := not_nonempty_iff.mp hemp
    simp at hα_sum
  refine Finset.sum_pos (fun l _ ↦ ?_) hne
  exact mul_pos (hα_pos l)
    ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ l).1 (hmΩ l).2).mpr hx)

/-- E-step memberships are strictly positive when all weights, shape/spread parameters, and
samples are positive and the weights sum to $1$. -/
theorem emEStep_pos {Q T_sp : ℕ} {α m Ω : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hsamples : ∀ j, 0 < samples j)
    (i : Fin Q) (j : Fin T_sp) :
    0 < emEStep Q T_sp α m Ω samples i j := by
  rw [emEStep_def]
  exact div_pos
    (mul_pos (hα_pos i)
      ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hmΩ i).2).mpr (hsamples j)))
    (emEStep_denom_pos hα_pos hα_sum hmΩ (hsamples j))

/-- For each sample $j$, the E-step memberships sum to $1$ across the $Q$ components. -/
theorem sum_emEStep_eq_one {Q T_sp : ℕ} {α m Ω : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hsamples : ∀ j, 0 < samples j)
    (j : Fin T_sp) :
    ∑ i : Fin Q, emEStep Q T_sp α m Ω samples i j = 1 := by
  simp only [emEStep_def]
  rw [← Finset.sum_div]
  exact div_self (emEStep_denom_pos hα_pos hα_sum hmΩ (hsamples j)).ne'

/-- Maximization step (M-step) update for the mixture weight $\alpha_i$. -/
def emMStepAlpha (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j) / (T_sp : ℝ)

/-- Unfolding lemma for `emMStepAlpha`. -/
theorem emMStepAlpha_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ) (i : Fin Q) :
    emMStepAlpha Q T_sp τ i = (∑ j : Fin T_sp, τ i j) / (T_sp : ℝ) := by rfl

/-- The updated mixture weight is strictly positive when $T_{\mathrm{sp}} > 0$ and the
component memberships are strictly positive. -/
theorem emMStepAlpha_pos {Q T_sp : ℕ} (hT : 0 < T_sp) {τ : Fin Q → Fin T_sp → ℝ}
    {i : Fin Q} (hτ_pos : ∀ j, 0 < τ i j) :
    0 < emMStepAlpha Q T_sp τ i := by
  rw [emMStepAlpha_def]
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  exact div_pos (Finset.sum_pos (fun j _ ↦ hτ_pos j) hne) (Nat.cast_pos.mpr hT)

/-- When $T_{\mathrm{sp}} > 0$ and each sample's memberships sum to $1$, the updated mixture
weights sum to $1$. -/
theorem sum_emMStepAlpha_eq_one {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) :
    ∑ i : Fin Q, emMStepAlpha Q T_sp τ i = 1 := by
  simp only [emMStepAlpha_def]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hT.ne')

private lemma emMStepAlpha_term_le {Q T_sp : ℕ} {i : Fin Q} (hT_pos : (0 : ℝ) < (T_sp : ℝ))
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_nonneg : ∀ j, 0 ≤ τ i j)
    {q_i : ℝ} (hq_pos : 0 < q_i) :
    (∑ j : Fin T_sp, τ i j) * (Real.log q_i - Real.log (emMStepAlpha Q T_sp τ i)) ≤
      (T_sp : ℝ) * q_i - ∑ j : Fin T_sp, τ i j := by
  set N_i : ℝ := ∑ j : Fin T_sp, τ i j
  have hN_nonneg : 0 ≤ N_i := Finset.sum_nonneg fun j _ ↦ hτ_nonneg j
  rcases hN_nonneg.eq_or_lt with hN0 | hN_pos
  · rw [← hN0, zero_mul, sub_zero]
    exact mul_nonneg hT_pos.le hq_pos.le
  · have hα_pos : 0 < emMStepAlpha Q T_sp τ i := div_pos hN_pos hT_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hα_pos)
    rw [Real.log_div hq_pos.ne' hα_pos.ne'] at hlog
    refine (mul_le_mul_of_nonneg_left hlog hN_pos.le).trans_eq ?_
    rw [emMStepAlpha_def]
    change N_i * (q_i / (N_i / (T_sp : ℝ)) - 1) = (T_sp : ℝ) * q_i - N_i
    have hN_ne : N_i ≠ 0 := hN_pos.ne'
    have hT_ne : (T_sp : ℝ) ≠ 0 := hT_pos.ne'
    field_simp

/-- Global M-step optimality for mixture weights: `emMStepAlpha` globally maximizes the expected
complete-data log-weight objective $\sum_i N_i \log q_i$ over all positive simplex vectors $q$,
where $N_i = \sum_j \tau_{ij}$. -/
theorem emMStepAlpha_global_max {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_nonneg : ∀ i j, 0 ≤ τ i j)
    (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) {q : Fin Q → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin Q, q i = 1) :
    ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (q i) ≤
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (emMStepAlpha Q T_sp τ i) := by
  have hT_pos : (0 : ℝ) < (T_sp : ℝ) := Nat.cast_pos.mpr hT
  have hN_sum : ∑ i : Fin Q, ∑ j : Fin T_sp, τ i j = (T_sp : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  suffices hdiff :
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) *
        (Real.log (q i) - Real.log (emMStepAlpha Q T_sp τ i)) ≤ 0 by
    have hsub :
        (∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (q i)) -
          (∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (emMStepAlpha Q T_sp τ i)) ≤ 0 := by
      simpa only [← Finset.sum_sub_distrib, mul_sub] using hdiff
    exact sub_nonpos.mp hsub
  calc
    ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) *
        (Real.log (q i) - Real.log (emMStepAlpha Q T_sp τ i))
        ≤ ∑ i : Fin Q, ((T_sp : ℝ) * q i - ∑ j : Fin T_sp, τ i j) :=
          Finset.sum_le_sum fun i _ ↦ emMStepAlpha_term_le hT_pos (hτ_nonneg i) (hq_pos i)
    _ = (T_sp : ℝ) * (∑ i : Fin Q, q i) - ∑ i : Fin Q, ∑ j : Fin T_sp, τ i j := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 0 := by rw [hq_sum, hN_sum, mul_one, sub_self]

/-- Uniqueness of the M-step mixture-weight maximizer when all memberships are strictly positive:
equality holds in `emMStepAlpha_global_max` if and only if
$q = \mathrm{emMStepAlpha}\; Q\; T_{\mathrm{sp}}\; \tau$. -/
theorem emMStepAlpha_global_max_iff {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_pos : ∀ i j, 0 < τ i j)
    (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) {q : Fin Q → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin Q, q i = 1) :
    (∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (q i) =
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (emMStepAlpha Q T_sp τ i)) ↔
      q = emMStepAlpha Q T_sp τ := by
  refine ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq]⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin Q, q i ≠ emMStepAlpha Q T_sp τ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hT_pos : (0 : ℝ) < (T_sp : ℝ) := Nat.cast_pos.mpr hT
  have hN_sum : ∑ i : Fin Q, ∑ j : Fin T_sp, τ i j = (T_sp : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hlt :
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) *
        (Real.log (q i) - Real.log (emMStepAlpha Q T_sp τ i)) <
        ∑ i : Fin Q, ((T_sp : ℝ) * q i - ∑ j : Fin T_sp, τ i j) := by
    refine Finset.sum_lt_sum
      (fun i _ ↦ emMStepAlpha_term_le hT_pos (fun j ↦ (hτ_pos i j).le) (hq_pos i))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hfin : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
    have hN_pos : 0 < ∑ j : Fin T_sp, τ i₀ j := Finset.sum_pos (fun j _ ↦ hτ_pos i₀ j) hfin
    have hα_pos : 0 < emMStepAlpha Q T_sp τ i₀ := emMStepAlpha_pos hT (hτ_pos i₀)
    have hdiv_ne : q i₀ / emMStepAlpha Q T_sp τ i₀ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hα_pos.ne']
      exact hi₀
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq_pos i₀) hα_pos) hdiv_ne
    rw [Real.log_div (hq_pos i₀).ne' hα_pos.ne'] at hlog
    refine (mul_lt_mul_of_pos_left hlog hN_pos).trans_eq ?_
    rw [emMStepAlpha_def]
    set N₀ : ℝ := ∑ j : Fin T_sp, τ i₀ j
    have hN₀_ne : N₀ ≠ 0 := hN_pos.ne'
    have hT_ne : (T_sp : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  have hrhs : ∑ i : Fin Q, ((T_sp : ℝ) * q i - ∑ j : Fin T_sp, τ i j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, hN_sum, mul_one, sub_self]
  have hlhs : ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) *
      (Real.log (q i) - Real.log (emMStepAlpha Q T_sp τ i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  linarith

/-- Maximization step (M-step) update for the component mean power $\Omega_i$. -/
def emMStepOmega (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j * (samples j) ^ 2) / (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepOmega`. -/
theorem emMStepOmega_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepOmega Q T_sp τ samples i =
      (∑ j : Fin T_sp, τ i j * (samples j) ^ 2) / (∑ j : Fin T_sp, τ i j) := by rfl

/-- The updated mean power is strictly positive when $T_{\mathrm{sp}} > 0$ and all memberships
and sample magnitudes are positive. -/
theorem emMStepOmega_pos {Q T_sp : ℕ} (hT : 0 < T_sp) {τ : Fin Q → Fin T_sp → ℝ}
    {samples : Fin T_sp → ℝ} {i : Fin Q} (hτ_pos : ∀ j, 0 < τ i j)
    (hsamples : ∀ j, 0 < samples j) :
    0 < emMStepOmega Q T_sp τ samples i := by
  rw [emMStepOmega_def]
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  exact div_pos
    (Finset.sum_pos (fun j _ ↦ mul_pos (hτ_pos j) (sq_pos_of_pos (hsamples j))) hne)
    (Finset.sum_pos (fun j _ ↦ hτ_pos j) hne)

private lemma emMStepOmega_obj_sub {Q T_sp : ℕ} {τ : Fin Q → Fin T_sp → ℝ}
    {samples : Fin T_sp → ℝ} {i : Fin Q} (hW : 0 < ∑ j : Fin T_sp, τ i j)
    (hΩ_new : 0 < emMStepOmega Q T_sp τ samples i) {m_i Ω_cand : ℝ} (hΩ : 0 < Ω_cand) :
    (∑ j : Fin T_sp, τ i j *
      (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
        m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i)) -
      (∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand)) =
      m_i * (∑ j : Fin T_sp, τ i j) *
        (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
          Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) := by
  set W : ℝ := ∑ j : Fin T_sp, τ i j
  set S : ℝ := ∑ j : Fin T_sp, τ i j * (samples j) ^ 2
  set Ω_new : ℝ := emMStepOmega Q T_sp τ samples i
  have hW_ne : W ≠ 0 := hW.ne'
  have hΩ_new_ne : Ω_new ≠ 0 := hΩ_new.ne'
  have hΩ_ne : Ω_cand ≠ 0 := hΩ.ne'
  have hS : S = W * Ω_new := by
    dsimp only [Ω_new, S, W]
    rw [emMStepOmega_def, mul_div_cancel₀ _ hW_ne]
  have heval : ∀ x : ℝ,
      (∑ j : Fin T_sp, τ i j * (-m_i * Real.log x - m_i * (samples j) ^ 2 / x)) =
        (-m_i * Real.log x) * W - (m_i / x) * S := by
    intro x
    have hterm : ∀ j : Fin T_sp,
        τ i j * (-m_i * Real.log x - m_i * (samples j) ^ 2 / x) =
          (-m_i * Real.log x) * τ i j - (m_i / x) * (τ i j * (samples j) ^ 2) := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [heval Ω_new, heval Ω_cand, hS, Real.log_div hΩ_new_ne hΩ_ne]
  field_simp
  ring

/-- Global M-step optimality for component mean power: for any $m_i > 0$ and
$\Omega_{\mathrm{cand}} > 0$, `emMStepOmega` globally maximizes the component scale
log-likelihood $\sum_j \tau_{ij}(-m_i \log \Omega - m_i (h^\star_j)^2 / \Omega)$. -/
theorem emMStepOmega_global_max {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    {m_i Ω_cand : ℝ} (hm : 0 < m_i) (hΩ : 0 < Ω_cand) :
    ∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand) ≤
      ∑ j : Fin T_sp, τ i j *
        (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
          m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) := by
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j) hne
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  have hlog := Real.log_le_sub_one_of_pos (div_pos hΩ_new hΩ)
  have hnonneg :
      0 ≤ m_i * (∑ j : Fin T_sp, τ i j) *
        (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
          Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) :=
    mul_nonneg (mul_nonneg hm.le hW.le) (sub_nonneg.mpr hlog)
  rw [← emMStepOmega_obj_sub hW hΩ_new hΩ] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Uniqueness of the M-step mean-power maximizer: equality holds in `emMStepOmega_global_max`
if and only if $\Omega_{\mathrm{cand}}$ equals the M-step update `emMStepOmega`. -/
theorem emMStepOmega_global_max_iff {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    {m_i Ω_cand : ℝ} (hm : 0 < m_i) (hΩ : 0 < Ω_cand) :
    (∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand) =
      ∑ j : Fin T_sp, τ i j *
        (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
          m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i)) ↔
      Ω_cand = emMStepOmega Q T_sp τ samples i := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hfin : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j) hfin
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  have hdiv_ne : emMStepOmega Q T_sp τ samples i / Ω_cand ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hΩ.ne']
    exact Ne.symm hne
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hΩ_new hΩ) hdiv_ne
  have hpos :
      0 < m_i * (∑ j : Fin T_sp, τ i j) *
        (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
          Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) :=
    mul_pos (mul_pos hm hW) (sub_pos.mpr hlog)
  rw [← emMStepOmega_obj_sub hW hΩ_new hΩ, heq, sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- Auxiliary log-moment statistic $\Delta_i^{(k)}$ as written in the M-step of the source
algorithm, evaluated using the prior mean power $\Omega_i$. -/
def emMStepDelta (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j * (Real.log (Ω i) - Real.log ((samples j) ^ 2))) /
    (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepDelta`. -/
theorem emMStepDelta_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDelta Q T_sp τ Ω samples i =
      (∑ j : Fin T_sp, τ i j * (Real.log (Ω i) - Real.log ((samples j) ^ 2))) /
        (∑ j : Fin T_sp, τ i j) := by rfl

/-- Updated auxiliary log-moment statistic $\Delta_i$ evaluated at the updated mean power
`emMStepOmega Q T_sp τ samples i`. -/
def emMStepDeltaUpdated (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp,
    τ i j * (Real.log (emMStepOmega Q T_sp τ samples i) - Real.log ((samples j) ^ 2))) /
    (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepDeltaUpdated`. -/
theorem emMStepDeltaUpdated_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDeltaUpdated Q T_sp τ samples i =
      (∑ j : Fin T_sp,
        τ i j * (Real.log (emMStepOmega Q T_sp τ samples i) - Real.log ((samples j) ^ 2))) /
        (∑ j : Fin T_sp, τ i j) := by rfl

/-- `emMStepDeltaUpdated` agrees with `emMStepDelta` evaluated at `emMStepOmega`. -/
theorem emMStepDeltaUpdated_eq_emMStepDelta (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDeltaUpdated Q T_sp τ samples i =
      emMStepDelta Q T_sp τ (emMStepOmega Q T_sp τ samples) samples i := by rfl

private lemma emMStepDeltaUpdated_sum_zero {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j) :
    ∑ j : Fin T_sp, τ i j * (1 - (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) = 0 := by
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  set W : ℝ := ∑ j : Fin T_sp, τ i j
  set S : ℝ := ∑ j : Fin T_sp, τ i j * (samples j) ^ 2
  have hS : 0 < S :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hτ_pos j) (sq_pos_of_pos (hsamples j))) hne
  have hterm : ∀ j : Fin T_sp,
      τ i j * (1 - (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) =
        τ i j - (τ i j * (samples j) ^ 2) / emMStepOmega Q T_sp τ samples i := by
    intro j
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  change W - S / emMStepOmega Q T_sp τ samples i = 0
  rw [emMStepOmega_def]
  change W - S / (S / W) = 0
  rw [div_div_cancel₀ hS.ne', sub_self]

/-- By concavity of the logarithm (applied via $\log u \le u - 1$), the updated log-moment
statistic `emMStepDeltaUpdated` is always nonnegative. -/
theorem emMStepDelta_updated_nonneg {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j) :
    0 ≤ emMStepDeltaUpdated Q T_sp τ samples i := by
  rw [emMStepDeltaUpdated_def]
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j) hne
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  refine div_nonneg ?_ hW.le
  rw [← emMStepDeltaUpdated_sum_zero hT hτ_pos hsamples]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hτ_pos j).le
  have hsq_pos : 0 < (samples j) ^ 2 := sq_pos_of_pos (hsamples j)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsq_pos hΩ_new)
  rw [Real.log_div hsq_pos.ne' hΩ_new.ne'] at hlog
  linarith

/-- Whenever two training samples have distinct squares, the updated log-moment statistic
`emMStepDeltaUpdated` is strictly positive. -/
theorem emMStepDeltaUpdated_pos_of_exists_ne {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2) :
    0 < emMStepDeltaUpdated Q T_sp τ samples i := by
  rw [emMStepDeltaUpdated_def]
  have hfin : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j) hfin
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  refine div_pos ?_ hW
  rw [← emMStepDeltaUpdated_sum_zero hT hτ_pos hsamples]
  obtain ⟨j₁, j₂, hj₁₂⟩ := hne
  have hex : ∃ j₀ : Fin T_sp, (samples j₀) ^ 2 ≠ emMStepOmega Q T_sp τ samples i := by
    by_cases h1 : (samples j₁) ^ 2 = emMStepOmega Q T_sp τ samples i
    · exact ⟨j₂, fun h2 ↦ hj₁₂ (h1.trans h2.symm)⟩
    · exact ⟨j₁, h1⟩
  obtain ⟨j₀, hj₀⟩ := hex
  refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hτ_pos j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left ?_ (hτ_pos j₀)⟩
  · have hsq_pos : 0 < (samples j) ^ 2 := sq_pos_of_pos (hsamples j)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsq_pos hΩ_new)
    rw [Real.log_div hsq_pos.ne' hΩ_new.ne'] at hlog
    linarith
  · have hsq_pos : 0 < (samples j₀) ^ 2 := sq_pos_of_pos (hsamples j₀)
    have hdiv_ne : (samples j₀) ^ 2 / emMStepOmega Q T_sp τ samples i ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hΩ_new.ne']
      exact hj₀
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hsq_pos hΩ_new) hdiv_ne
    rw [Real.log_div hsq_pos.ne' hΩ_new.ne'] at hlog
    linarith

/-- Greenwood–Durand closed-form M-step update for the Nakagami fading shape parameter $m_i$
from the log-moment gap $\Delta$. -/
def emMStepShape (Δ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ)

/-- Unfolding lemma for `emMStepShape`. -/
theorem emMStepShape_def (Δ : ℝ) :
    emMStepShape Δ = (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ) := by rfl

/-- The updated Nakagami shape parameter `emMStepShape Δ` is strictly positive for $\Delta > 0$. -/
theorem emMStepShape_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < emMStepShape Δ := by
  rw [emMStepShape_def]
  have hnum : 0 < 1 + Real.sqrt (1 + 4 * Δ / 3) := by
    linarith [Real.sqrt_nonneg (1 + 4 * Δ / 3)]
  exact div_pos hnum (by positivity)

/-- For $\Delta > 0$, `emMStepShape Δ` is a root of the Greenwood–Durand quadratic equation
$12 \Delta m^2 - 6 m - 1 = 0$. -/
theorem emMStepShape_quadratic {Δ : ℝ} (hΔ : 0 < Δ) :
    12 * Δ * (emMStepShape Δ) ^ 2 - 6 * (emMStepShape Δ) - 1 = 0 := by
  have hnonneg : 0 ≤ 1 + 4 * Δ / 3 := by positivity
  set s : ℝ := Real.sqrt (1 + 4 * Δ / 3)
  have hsq : s ^ 2 = 1 + 4 * Δ / 3 := Real.sq_sqrt hnonneg
  have hne : Δ ≠ 0 := hΔ.ne'
  rw [emMStepShape_def]
  change 12 * Δ * ((1 + s) / (4 * Δ)) ^ 2 - 6 * ((1 + s) / (4 * Δ)) - 1 = 0
  field_simp
  ring_nf
  rw [hsq]
  ring

/-- Under positive memberships, positive samples, and two samples with distinct squares, the
Greenwood–Durand shape update evaluated at the repaired log-moment statistic
`emMStepDeltaUpdated` is strictly positive and solves $12 \Delta m^2 - 6 m - 1 = 0$. -/
theorem emMStepShape_updated_pos_and_quadratic {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2) :
    0 < emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i) ∧
      12 * emMStepDeltaUpdated Q T_sp τ samples i *
          (emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i)) ^ 2 -
        6 * emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i) - 1 = 0 := by
  have hΔ : 0 < emMStepDeltaUpdated Q T_sp τ samples i :=
    emMStepDeltaUpdated_pos_of_exists_ne hT hτ_pos hsamples hne
  exact ⟨emMStepShape_pos hΔ, emMStepShape_quadratic hΔ⟩

/-- Explicit counterexample showing that evaluating the M-step log-moment statistic
`emMStepDelta` at the prior mean power $\Omega_i^{(k)}$ (rather than the updated
`emMStepOmega`) can make $\Delta_i^{(k)} < -3/4 < 0$, causing both the Greenwood–Durand
radicand $1 + 4 \Delta_i^{(k)} / 3$ and the shape update `emMStepShape` to be strictly
negative. -/
theorem emMStepDelta_neg_counterexample :
    let τ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let samples : Fin 1 → ℝ := fun _ ↦ 2
    ((∀ i j, 0 < τ i j) ∧ (∀ j, ∑ i : Fin 2, τ i j = 1) ∧ (∀ i, 0 < Ω i) ∧
        (∀ j, 0 < samples j)) ∧
      emMStepDelta 2 1 τ Ω samples 0 = -Real.log 4 ∧
      emMStepDelta 2 1 τ Ω samples 0 < -3 / 4 ∧
      1 + 4 * emMStepDelta 2 1 τ Ω samples 0 / 3 < 0 ∧
      emMStepShape (emMStepDelta 2 1 τ Ω samples 0) < 0 := by
  dsimp only
  have hΔ_eq : emMStepDelta 2 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2) 0 = -Real.log 4 := by
    rw [emMStepDelta_def, Fin.sum_univ_one, Fin.sum_univ_one, Real.log_one, zero_sub]
    have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [hsq]
    ring
  have hexp_neg : (1 / 4 : ℝ) < Real.exp (-(3 / 4 : ℝ)) := by
    have h := Real.add_one_lt_exp (by norm_num : -(3 / 4 : ℝ) ≠ 0)
    linarith
  have hexp : Real.exp (3 / 4 : ℝ) < 4 := by
    rw [Real.exp_neg] at hexp_neg
    have hpos : 0 < Real.exp (3 / 4 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_neg hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlog4 : (3 / 4 : ℝ) < Real.log 4 := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hΔ_lt : emMStepDelta 2 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2) 0 < -3 / 4 := by
    rw [hΔ_eq]
    linarith
  have hrad : 1 + 4 * emMStepDelta 2 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2) 0 / 3 < 0 := by
    linarith
  have hshape :
      emMStepShape (emMStepDelta 2 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 2) 0) < 0 := by
    rw [emMStepShape_def, Real.sqrt_eq_zero_of_nonpos hrad.le, add_zero]
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
  refine ⟨⟨fun _ _ ↦ by norm_num, fun _ ↦ by rw [Fin.sum_univ_two]; norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, hΔ_eq, hΔ_lt, hrad, hshape⟩

end Papers.arxiv_2511_18663
