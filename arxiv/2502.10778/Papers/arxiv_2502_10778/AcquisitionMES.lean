module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Papers.arxiv_2502_10778.KrigingSampling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# MSP and MES Acquisition Functions, Truncated Gaussian Entropy, and Adaptive Switch Strategy

This module formalizes under standard Lean axioms Sections 2.3.1–2.3.3 of Wang, Tu, Zhang,
Zhou, and Bilgen, `arXiv:2502.10778v1`:

1. **Maximum Surrogate Prediction (`mspAcquisition`)**: constant-trend Kriging surrogate
   predictor $\hat{f}_n(x)$, exact interpolation of training responses, and constant invariance.
2. **Mutual-information formulation of MES (`densityDiffEntropy`, `marginalY`, `marginalYStar`,
   `expectedPostEntropyYStar`, `expectedPostEntropyY`, `jointMutualInfo`,
   `mes_mutual_info_symmetry`)**: Lebesgue density differential entropy, expected posterior
   conditional entropies, Fubini proof that $H(p(y^*)) - \mathbb{E}_y[H(p(y^* \mid y))] =
   H(p(y)) - \mathbb{E}_{y^*}[H(p(y \mid y^*))]$, and a correlated bivariate Gaussian witness with
   strictly positive mutual information $\frac{1}{2}\ln 2$.
3. **Gaussian and upper-truncated Gaussian differential entropy (`gaussianEntropyClosed`,
   `upperTruncGaussianDensity`, `upperTruncGaussianMeasure`, `diffEntropy_gaussianReal_eq_closed`,
   `diffEntropy_upperTruncGaussianMeasure`)**: exact evaluation of `InformationTheory.diffEntropy`
   on $\mathcal{N}(\mu, \sigma^2)$ and on the upper-truncated Gaussian measure supported on
   $(-\infty, y^*]$, proving the closed-form truncated entropy formula with exact equality.
4. **Max-value Entropy Search (`unitMES`, `mesSingleInfoGain`, `mesAcquisition`, `krigingMES`)**:
   $\sigma > 0$-guarded Monte Carlo MES acquisition, vanishing at $\sigma \le 0$ and on training
   sites, exact cancellation of $\frac{1+\ln(2\pi)}{2} + \ln \sigma$, representation as average
   differential entropy reduction off the training set, exact derivative, global `StrictAnti` and
   positivity ($0 < \mathrm{mes}(\gamma)$), monotonicity, and affine invariance.
5. **Adaptive switch and DE hybrid initialization (`l1Dist`, `mspSwitchTriggered`,
   `switch_justification`, `hybridInitialPopulation`)**: $\ell_1$ MSP-to-MES switch criterion,
   equivalence at $\epsilon = 0$ with $x^* \in \mathrm{range}(X)$, impossibility of universal
   $\forall i$ indexing on distinct samples, stagnation-escape theorem, and DE hybrid population
   concatenation properties.

## Main declarations

* `Papers.arxiv_2502_10778.mspAcquisition`,
  `Papers.arxiv_2502_10778.mspAcquisition_apply_sample`,
  `Papers.arxiv_2502_10778.mspAcquisition_const_obs`: MSP acquisition and interpolation.
* `Papers.arxiv_2502_10778.densityDiffEntropy`,
  `Papers.arxiv_2502_10778.expectedPostEntropyYStar`,
  `Papers.arxiv_2502_10778.expectedPostEntropyY`,
  `Papers.arxiv_2502_10778.jointMutualInfo`,
  `Papers.arxiv_2502_10778.mes_mutual_info_symmetry`,
  `Papers.arxiv_2502_10778.exists_correlated_gaussian_mes_mutual_info`: mutual-information
  symmetry of MES and correlated Gaussian witness.
* `Papers.arxiv_2502_10778.gaussianEntropyClosed`,
  `Papers.arxiv_2502_10778.diffEntropy_gaussianReal_eq_closed`,
  `Papers.arxiv_2502_10778.upperTruncGaussianDensity`,
  `Papers.arxiv_2502_10778.upperTruncGaussianMeasure`,
  `Papers.arxiv_2502_10778.isProbabilityMeasure_upperTruncGaussianMeasure`,
  `Papers.arxiv_2502_10778.diffEntropy_upperTruncGaussianMeasure`: Gaussian and upper-truncated
  Gaussian measures and their exact Lebesgue differential entropies.
* `Papers.arxiv_2502_10778.unitMES`, `Papers.arxiv_2502_10778.mesSingleInfoGain`,
  `Papers.arxiv_2502_10778.mesAcquisition`, `Papers.arxiv_2502_10778.krigingMES`,
  `Papers.arxiv_2502_10778.krigingMES_apply_sample`,
  `Papers.arxiv_2502_10778.mesSingleInfoGain_eq_unitMES`,
  `Papers.arxiv_2502_10778.strictAnti_unitMES`, `Papers.arxiv_2502_10778.unitMES_pos`,
  `Papers.arxiv_2502_10778.mesAcquisition_pos`, `Papers.arxiv_2502_10778.krigingMES_pos`: MES
  acquisition and analytical properties.
* `Papers.arxiv_2502_10778.l1Dist`, `Papers.arxiv_2502_10778.mspSwitchTriggered`,
  `Papers.arxiv_2502_10778.mspSwitchTriggered_zero_iff_mem_range`,
  `Papers.arxiv_2502_10778.not_forall_l1Dist_le_zero`,
  `Papers.arxiv_2502_10778.switch_justification`,
  `Papers.arxiv_2502_10778.hybridInitialPopulation`,
  `Papers.arxiv_2502_10778.exists_nontrivial_switch_and_mes_witness`: adaptive switch,
  stagnation-escape theorem, DE hybrid initialization, and concrete 2D witness.

## Source correspondence

* `\label{sec:af}`, `\label{sec:MSP}` (`main.tex` lines 221–240): `mspAcquisition`.
* `\label{sec:MES}`, `\label{equ:mes_af_approx}` (`main.tex` lines
  241–289): `densityDiffEntropy`, `marginalY`, `marginalYStar`, `expectedPostEntropyYStar`,
  `expectedPostEntropyY`, `jointMutualInfo`, `mes_mutual_info_symmetry`, `gaussianEntropyClosed`,
  `diffEntropy_gaussianReal_eq_closed`, `upperTruncGaussianDensity`, `upperTruncGaussianMeasure`,
  `diffEntropy_upperTruncGaussianMeasure`, `unitMES`, `mesSingleInfoGain`, `mesAcquisition`,
  `krigingMES`, `krigingMES_apply_sample`, `strictAnti_unitMES`, `unitMES_pos`.
* `\label{equ:msp_convergence}` and DE initialization (`main.tex` lines 294–328): `l1Dist`,
  `mspSwitchTriggered`, `mspSwitchTriggered_zero_iff_mem_range`, `not_forall_l1Dist_le_zero`,
  `switch_justification`, `hybridInitialPopulation`, `exists_nontrivial_switch_and_mes_witness`.

## Formalization Notes

1. **Standard deviation vs variance prose wording (`\label{sec:MES}`, `main.tex` line 269)**:
   The prose calls $\sigma(\boldsymbol{x})$ "the Kriging's predicted variances", whereas Eq. (9),
   Eq. (11), and $\gamma_{y^*,i} = (y^*_i - \mu)/\sigma$ use $\sigma$ as standard deviation;
   evaluating `gaussianEntropyClosed` at a variance $v \ne 1$ disagrees with `diffEntropy`
   (`diffEntropy_gaussianReal_ne_gaussianEntropyClosed`).
2. **Existential sample index (`\label{equ:msp_convergence}`, `main.tex` line 314)**: Eq. (13)
   writes $i = 1, \dots, M$ without a quantifier; at $\epsilon = 0$, universal $\forall i$ fails on
   distinct training samples (`not_forall_l1Dist_le_zero`), while existential
   `mspSwitchTriggered` holds iff $x^* \in \mathrm{range}(X)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_10778

/-! ### Maximum Surrogate Prediction (MSP) acquisition function -/

section MSPAcquisition

/-- Maximum Surrogate Prediction (MSP) acquisition function $\mathrm{AF}_{\mathrm{MSP},n}(x) =
\hat{f}_n(x)$, equal to the constant-trend power-exponential Kriging surrogate predictor. -/
noncomputable def mspAcquisition {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) : ℝ :=
  krigingEmulator θ p X Y x

lemma mspAcquisition_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) :
    mspAcquisition θ p X Y x = krigingEmulator θ p X Y x := rfl

@[simp, grind =] theorem mspAcquisition_zero_obs {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    mspAcquisition θ p X 0 x = 0 := by simp [mspAcquisition_def]

/-- Exact equivalence of `mspAcquisition` with simple Kriging centered at the ordinary Kriging
constant-trend GLS estimator. -/
theorem mspAcquisition_eq_simpleKrigingMean {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) :
    mspAcquisition θ p X Y x =
      ProbabilityTheory.simpleKrigingMean (powerExpGram θ p X) (powerExpCrossVec θ p X x) Y
        (ProbabilityTheory.ordinaryKrigingMean (powerExpGram θ p X) Y) :=
  krigingEmulator_eq_simpleKrigingMean θ p X Y x

/-- Exact training-site interpolation of `mspAcquisition`: when $0 < p \le 2$, $\theta_k > 0$, and
$X$ is injective, $\mathrm{AF}_{\mathrm{MSP}}(X_i) = Y_i$ for every training site $X_i$. -/
theorem mspAcquisition_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ) (i : n) :
    mspAcquisition θ p X Y (X i) = Y i :=
  krigingEmulator_apply_sample hp₀ hp₂ hθ hX Y i

/-- Constant-response invariance of `mspAcquisition`: when all training observations equal $c$ on a
nonempty injective training set with $0 < p \le 2$ and $\theta_k > 0$, $\mathrm{AF}_{\mathrm{MSP}}$
identically equals $c$. -/
theorem mspAcquisition_const_obs {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (c : ℝ) (x : Fin m → ℝ) :
    mspAcquisition θ p X (fun _ ↦ c) x = c := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hΨ := posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX
  have hones_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  have hden_pos : 0 < dotProduct (fun _ : n ↦ (1 : ℝ))
      ((powerExpGram θ p X)⁻¹ *ᵥ (fun _ : n ↦ (1 : ℝ))) := by
    simpa using hΨ.inv.dotProduct_mulVec_pos hones_ne
  have hconst : (fun _ : n ↦ c) = c • (fun _ : n ↦ (1 : ℝ)) := by ext; simp
  have hmean : ProbabilityTheory.ordinaryKrigingMean (powerExpGram θ p X) (fun _ ↦ c) = c := by
    rw [ProbabilityTheory.ordinaryKrigingMean_def, hconst, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, mul_div_cancel_right₀ _ hden_pos.ne']
  rw [mspAcquisition_eq_simpleKrigingMean, hmean, hconst,
    ProbabilityTheory.simpleKrigingMean_const_obs]

end MSPAcquisition

/-! ### Gaussian and upper-truncated Gaussian differential entropy -/

section GaussianTruncatedEntropy

/-- Closed-form univariate Gaussian differential entropy $\frac{1 + \ln(2\pi)}{2} + \ln \sigma$
as a function of the predictive standard deviation $\sigma > 0$. -/
noncomputable def gaussianEntropyClosed (σ : ℝ) : ℝ :=
  (1 + Real.log (2 * Real.pi)) / 2 + Real.log σ

lemma gaussianEntropyClosed_def (σ : ℝ) :
    gaussianEntropyClosed σ = (1 + Real.log (2 * Real.pi)) / 2 + Real.log σ := rfl

@[simp, grind =] lemma gaussianEntropyClosed_one :
    gaussianEntropyClosed 1 = (1 + Real.log (2 * Real.pi)) / 2 := by
  simp [gaussianEntropyClosed_def]

/-- Exact closed form for the Lebesgue differential entropy of $\mathcal{N}(\mu, \sigma^2)$ when
$\sigma > 0$: `InformationTheory.diffEntropy` equals `gaussianEntropyClosed σ`. -/
theorem diffEntropy_gaussianReal_eq_closed (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) =
      (gaussianEntropyClosed σ : EReal) := by
  have hv_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hv_ne : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [InformationTheory.diffEntropy_gaussianReal μ hv_ne, Real.coe_toNNReal _ hv_pos.le]
  congr 1
  have hmul : 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * Real.exp 1) * σ ^ 2 := by ring
  rw [hmul, Real.log_mul (by positivity) hv_pos.ne',
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow,
    gaussianEntropyClosed_def]
  push_cast; ring

/-- Counterexample clarifying standard deviation vs variance terminology: evaluating
`gaussianEntropyClosed` at a variance $v > 0$ with $v \ne 1$ disagrees with the differential
entropy of $\mathcal{N}(\mu, v)$. -/
theorem diffEntropy_gaussianReal_ne_gaussianEntropyClosed (μ : ℝ) {v : ℝ} (hv : 0 < v)
    (hv1 : v ≠ 1) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal μ (Real.toNNReal v)) ≠
      (gaussianEntropyClosed v : EReal) := by
  have hv_ne : Real.toNNReal v ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [InformationTheory.diffEntropy_gaussianReal μ hv_ne, Real.coe_toNNReal _ hv.le,
    gaussianEntropyClosed_def, ne_eq, EReal.coe_eq_coe_iff]
  have hmul : 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * Real.exp 1) * v := by ring
  rw [hmul, Real.log_mul (by positivity) hv.ne',
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  intro heq
  have hlog0 : Real.log v = 0 := by linarith
  rcases Real.log_eq_zero.mp hlog0 with rfl | rfl | rfl
  · exact lt_irrefl 0 hv
  · exact hv1 rfl
  · linarith

/-- Probability density function on $\mathbb{R}$ of the normal distribution $\mathcal{N}(\mu,
\sigma^2)$ upper-truncated at $y_{\max}$, normalized by $\Phi((y_{\max} - \mu) / \sigma)$. -/
noncomputable def upperTruncGaussianDensity (μ σ yMax x : ℝ) : ℝ :=
  if x ≤ yMax then
    ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) x /
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ)
  else 0

lemma upperTruncGaussianDensity_def (μ σ yMax x : ℝ) :
    upperTruncGaussianDensity μ σ yMax x =
      if x ≤ yMax then
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) x /
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ)
      else 0 := rfl

lemma upperTruncGaussianDensity_of_le {μ σ yMax x : ℝ} (hx : x ≤ yMax) :
    upperTruncGaussianDensity μ σ yMax x =
      ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) x /
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ) := by
  simp [upperTruncGaussianDensity_def, hx]

lemma upperTruncGaussianDensity_of_gt {μ σ yMax x : ℝ} (hx : yMax < x) :
    upperTruncGaussianDensity μ σ yMax x = 0 := by
  simp [upperTruncGaussianDensity_def, not_le.mpr hx]

/-- Nonnegativity of `upperTruncGaussianDensity` everywhere on $\mathbb{R}$. -/
theorem upperTruncGaussianDensity_nonneg (μ σ yMax x : ℝ) :
    0 ≤ upperTruncGaussianDensity μ σ yMax x := by
  rw [upperTruncGaussianDensity_def]
  split_ifs
  · exact div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
  · exact le_rfl

/-- Upper-truncated Gaussian probability measure on $\mathbb{R}$ obtained by reweighting Lebesgue
measure by `upperTruncGaussianDensity μ σ yMax`. -/
noncomputable def upperTruncGaussianMeasure (μ σ yMax : ℝ) : Measure ℝ :=
  Measure.withDensity volume (fun x ↦ ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax x))

lemma upperTruncGaussianMeasure_def (μ σ yMax : ℝ) :
    upperTruncGaussianMeasure μ σ yMax =
      Measure.withDensity volume
        (fun x ↦ ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax x)) := rfl

private lemma measurable_upperTruncGaussianDensity (μ σ yMax : ℝ) :
    Measurable (upperTruncGaussianDensity μ σ yMax) :=
  Measurable.ite measurableSet_Iic
    ((ProbabilityTheory.measurable_gaussianPDFReal μ (Real.toNNReal (σ ^ 2))).div_const _)
    measurable_const

private lemma integral_Iic_gaussianPDFReal_eq_cdf_std (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) t =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ) := by
  have hv_ne : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hsqrt : Real.sqrt ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ := by
    rw [Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal μ hv_ne x,
    ← TauCeti.Probability.cdf_gaussianReal_eq μ hv_ne x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv_ne x, hsqrt]

private lemma upperTruncGaussianDensity_eq_indicator (μ σ yMax : ℝ) :
    upperTruncGaussianDensity μ σ yMax =
      (Set.Iic yMax).indicator (fun x ↦
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) x /
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ)) := by
  ext x; simp [upperTruncGaussianDensity_def, Set.indicator_apply]

private lemma integrable_upperTruncGaussianDensity (μ σ yMax : ℝ) :
    Integrable (upperTruncGaussianDensity μ σ yMax) := by
  rw [upperTruncGaussianDensity_eq_indicator]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal μ
    (Real.toNNReal (σ ^ 2))).div_const _).indicator measurableSet_Iic

/-- For $\sigma > 0$, `upperTruncGaussianMeasure μ σ yMax` is a genuine probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_upperTruncGaussianMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (yMax : ℝ) : IsProbabilityMeasure (upperTruncGaussianMeasure μ σ yMax) := by
  refine ⟨?_⟩
  rw [upperTruncGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_upperTruncGaussianDensity μ σ yMax)
      (ae_of_all _ (upperTruncGaussianDensity_nonneg μ σ yMax)),
    upperTruncGaussianDensity_eq_indicator, integral_indicator measurableSet_Iic, integral_div,
    integral_Iic_gaussianPDFReal_eq_cdf_std μ hσ yMax,
    div_self (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne', ENNReal.ofReal_one]

/-- Every upper-truncated Gaussian measure is supported entirely on $(-\infty, y_{\max}]$. -/
theorem upperTruncGaussianMeasure_Iic_top (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (yMax : ℝ) :
    upperTruncGaussianMeasure μ σ yMax (Set.Iic yMax) = 1 := by
  have := isProbabilityMeasure_upperTruncGaussianMeasure μ hσ yMax
  refine (prob_compl_eq_zero_iff measurableSet_Iic).mp ?_
  rw [upperTruncGaussianMeasure_def, withDensity_apply _ measurableSet_Iic.compl,
    ← lintegral_indicator measurableSet_Iic.compl,
    lintegral_eq_zero_iff ((measurable_upperTruncGaussianDensity μ σ yMax).ennreal_ofReal.indicator
      measurableSet_Iic.compl)]
  refine ae_of_all _ fun x ↦ ?_
  change ((Set.Iic yMax)ᶜ.indicator
    (fun y ↦ ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax y))) x = 0
  by_cases hx : x ∈ (Set.Iic yMax)ᶜ
  · rw [Set.indicator_of_mem hx,
      upperTruncGaussianDensity_of_gt (not_le.mp fun h ↦ hx h), ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem hx]

/-- Exact closed-form cumulative probability of `upperTruncGaussianMeasure μ σ yMax` on
$(-\infty, x]$ for $x \le y_{\max}$ and $\sigma > 0$. -/
theorem upperTruncGaussianMeasure_Iic (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {yMax x : ℝ}
    (hx : x ≤ yMax) :
    (upperTruncGaussianMeasure μ σ yMax).real (Set.Iic x) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ) /
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ) := by
  rw [measureReal_def, upperTruncGaussianMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_upperTruncGaussianDensity μ σ yMax).integrableOn
      (ae_of_all _ (upperTruncGaussianDensity_nonneg μ σ yMax)), ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun t _ ↦ upperTruncGaussianDensity_nonneg μ σ yMax t)]
  have hcongr : Set.EqOn (upperTruncGaussianDensity μ σ yMax) (fun t ↦
      ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) t /
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ))
      (Set.Iic x) := fun t ht ↦ upperTruncGaussianDensity_of_le (ht.trans hx)
  rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_div,
    integral_Iic_gaussianPDFReal_eq_cdf_std μ hσ x]

/-- Standardization pushforward identity: for $\sigma > 0$ and $\gamma = (y_{\max} - \mu) / \sigma$,
`upperTruncGaussianMeasure μ σ yMax` is the affine pushforward of `upperTruncGaussianMeasure 0 1 γ`
along $z \mapsto \sigma z + \mu$. -/
theorem upperTruncGaussianMeasure_map_affine (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (yMax : ℝ) :
    upperTruncGaussianMeasure μ σ yMax =
      (upperTruncGaussianMeasure 0 1 ((yMax - μ) / σ)).map (fun z ↦ σ * z + μ) := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ σ hσ.ne').trans (MeasurableEquiv.addRight μ)
  have he : (e : ℝ → ℝ) = fun z ↦ σ * z + μ := funext fun _ ↦ rfl
  have hvol : (volume : Measure ℝ) = σ.toNNReal • (volume : Measure ℝ).map e := by
    rw [show (e : ℝ → ℝ) = (· + μ) ∘ (σ * ·) from funext fun _ ↦ rfl,
      ← Measure.map_map (measurable_add_const μ) (measurable_const_mul σ),
      Real.map_volume_mul_left hσ.ne', Measure.map_smul _ (measurable_add_const μ).aemeasurable,
      map_add_right_eq_self, ← Measure.coe_nnreal_smul, smul_smul, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal σ hσ.le, abs_of_pos (inv_pos.mpr hσ), ← ENNReal.ofReal_mul hσ.le,
      mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_smul]
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hlhs : ∫⁻ x, φ x ∂(upperTruncGaussianMeasure μ σ yMax) =
      ∫⁻ x, ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax x) * φ x ∂volume := by
    rw [upperTruncGaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_upperTruncGaussianDensity μ σ yMax).ennreal_ofReal.aemeasurable
      hφ.aemeasurable]
    rfl
  have hφ' : Measurable (fun z : ℝ ↦ φ (σ * z + μ)) := hφ.comp (by fun_prop)
  have hrhs : ∫⁻ x, φ x ∂((upperTruncGaussianMeasure 0 1 ((yMax - μ) / σ)).map
        (fun z ↦ σ * z + μ)) =
      ∫⁻ z, ENNReal.ofReal (upperTruncGaussianDensity 0 1 ((yMax - μ) / σ) z) *
        φ (σ * z + μ) ∂volume := by
    rw [lintegral_map hφ (by fun_prop), upperTruncGaussianMeasure_def]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (measurable_upperTruncGaussianDensity 0 1 ((yMax - μ) / σ)).ennreal_ofReal.aemeasurable
      hφ'.aemeasurable
  have heφ : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax x) * φ x) :=
    (measurable_upperTruncGaussianDensity μ σ yMax).ennreal_ofReal.mul hφ
  rw [hlhs, hrhs]
  conv_lhs => rw [hvol]
  have heφ' : Measurable (fun z : ℝ ↦
      ENNReal.ofReal (upperTruncGaussianDensity μ σ yMax (e z)) * φ (e z)) :=
    heφ.comp e.measurable
  rw [lintegral_smul_measure, lintegral_map heφ e.measurable, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal σ hσ.le, ← lintegral_const_mul _ heφ']
  refine lintegral_congr fun z ↦ ?_
  rw [he, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le]
  congr 2
  have hle_iff : σ * z + μ ≤ yMax ↔ z ≤ (yMax - μ) / σ := by
    rw [le_div_iff₀ hσ]; constructor <;> intro h <;> linarith
  by_cases hz : z ≤ (yMax - μ) / σ
  · rw [upperTruncGaussianDensity_of_le (hle_iff.mpr hz), upperTruncGaussianDensity_of_le hz,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ (Real.toNNReal (σ ^ 2)),
      Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le, add_sub_cancel_right,
      mul_div_cancel_left₀ z hσ.ne']
    simp only [sub_zero, div_one, one_pow, Real.toNNReal_one]
    field_simp [hσ.ne']
  · have hxz : yMax < σ * z + μ := not_le.mp (fun h ↦ hz (hle_iff.mp h))
    rw [upperTruncGaussianDensity_of_gt hxz, upperTruncGaussianDensity_of_gt (not_le.mp hz),
      mul_zero]

private lemma integrable_pow_mul_gaussianPDFReal_zero_one (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
  have hnorm : Integrable (fun z : ℝ ↦ ‖z‖ ^ k) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) k
      (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  have hpow : Integrable (fun z : ℝ ↦ z ^ k) (ProbabilityTheory.gaussianReal 0 1) :=
    hnorm.mono' (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun z ↦ by rw [norm_pow])
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun z ↦ z ^ k)).mp hpow
  exact hsmul.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_Iic_sq_mul_gaussianPDFReal_zero_one (γ : ℝ) :
    ∫ z in Set.Iic γ, z ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ -
        γ * ProbabilityTheory.gaussianPDFReal 0 1 γ := by
  have hderiv : ∀ z ∈ Set.Iic γ,
      HasDerivAt (fun t : ℝ ↦ -t * ProbabilityTheory.gaussianPDFReal 0 1 t)
        ((z ^ 2 - 1) * ProbabilityTheory.gaussianPDFReal 0 1 z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
        (-z * ProbabilityTheory.gaussianPDFReal 0 1 z) z := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
    convert h1.mul h2 using 1; ring
  have hfun : (fun z : ℝ ↦ (z ^ 2 - 1) * ProbabilityTheory.gaussianPDFReal 0 1 z) =
      fun z ↦ z ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z -
        ProbabilityTheory.gaussianPDFReal 0 1 z := funext fun _ ↦ by ring
  have hint : Integrable (fun z : ℝ ↦ (z ^ 2 - 1) * ProbabilityTheory.gaussianPDFReal 0 1 z) :=
    hfun ▸ (integrable_pow_mul_gaussianPDFReal_zero_one 2).sub
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
  have hbot : Tendsto (fun t : ℝ ↦ -t * ProbabilityTheory.gaussianPDFReal 0 1 t) atBot (𝓝 0) := by
    have h := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atBot_le_cocompact).neg
    rw [neg_zero] at h; exact h.congr fun _ ↦ by ring
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn hbot
  have hsplit : ∫ z in Set.Iic γ, (z ^ 2 - 1) * ProbabilityTheory.gaussianPDFReal 0 1 z =
      (∫ z in Set.Iic γ, z ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z) -
        ∫ z in Set.Iic γ, ProbabilityTheory.gaussianPDFReal 0 1 z := by
    rw [hfun, integral_sub (integrable_pow_mul_gaussianPDFReal_zero_one 2).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
  have hcdf : ∫ z in Set.Iic γ, ProbabilityTheory.gaussianPDFReal 0 1 z =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ := by
    simpa using integral_Iic_gaussianPDFReal_eq_cdf_std 0 zero_lt_one γ
  rw [hftc, sub_zero, hcdf] at hsplit; linarith

/-- Exact differential entropy of the standardized upper-truncated Gaussian distribution
`upperTruncGaussianMeasure 0 1 γ`. -/
theorem diffEntropy_upperTruncGaussianMeasure_std (γ : ℝ) :
    InformationTheory.diffEntropy (upperTruncGaussianMeasure 0 1 γ) =
      ((gaussianEntropyClosed 1 +
          Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) -
          γ * ProbabilityTheory.gaussianPDFReal 0 1 γ /
            (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) : ℝ) : EReal) := by
  let Φγ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ
  have hΦ_pos : 0 < Φγ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero γ
  let c : ℝ := -2⁻¹ * Real.log (2 * Real.pi) - Real.log Φγ
  let g : ℝ → ℝ := fun z ↦
    c * (ProbabilityTheory.gaussianPDFReal 0 1 z / Φγ) -
      (2 * Φγ)⁻¹ * (z ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z)
  have hlog_pdf : ∀ z : ℝ,
      Real.log (ProbabilityTheory.gaussianPDFReal 0 1 z) =
        -2⁻¹ * Real.log (2 * Real.pi) - z ^ 2 / 2 := fun z ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hdens_mul_log : ∀ z : ℝ,
      upperTruncGaussianDensity 0 1 γ z * Real.log (upperTruncGaussianDensity 0 1 γ z) =
        (Set.Iic γ).indicator g z := by
    intro z
    by_cases hz : z ≤ γ
    · rw [upperTruncGaussianDensity_of_le hz, Set.indicator_of_mem (Set.mem_Iic.mpr hz)]
      simp only [sub_zero, div_one, one_pow, Real.toNNReal_one]
      rw [Real.log_div (ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero).ne' hΦ_pos.ne',
        hlog_pdf z]
      dsimp only [g, c, Φγ]
      field_simp [hΦ_pos.ne']; ring
    · rw [upperTruncGaussianDensity_of_gt (not_le.mp hz), zero_mul,
        Set.indicator_of_notMem (by simpa [Set.mem_Iic] using hz)]
  have hg_int : Integrable g :=
    (((ProbabilityTheory.integrable_gaussianPDFReal 0 1).div_const Φγ).const_mul c).sub
      ((integrable_pow_mul_gaussianPDFReal_zero_one 2).const_mul (2 * Φγ)⁻¹)
  have hboltz_int : Integrable (fun z ↦
      upperTruncGaussianDensity 0 1 γ z * Real.log (upperTruncGaussianDensity 0 1 γ z)) := by
    simpa only [hdens_mul_log] using hg_int.indicator measurableSet_Iic
  have hint_val : ∫ z, upperTruncGaussianDensity 0 1 γ z *
      Real.log (upperTruncGaussianDensity 0 1 γ z) =
      -(gaussianEntropyClosed 1 + Real.log Φγ -
        γ * ProbabilityTheory.gaussianPDFReal 0 1 γ / (2 * Φγ)) := by
    simp_rw [hdens_mul_log]
    rw [integral_indicator measurableSet_Iic]
    dsimp [g]
    rw [integral_sub
        (((ProbabilityTheory.integrable_gaussianPDFReal 0 1).div_const Φγ).const_mul
          c).integrableOn
        ((integrable_pow_mul_gaussianPDFReal_zero_one 2).const_mul (2 * Φγ)⁻¹).integrableOn,
      integral_const_mul, integral_div, integral_const_mul,
      show ∫ z in Set.Iic γ, ProbabilityTheory.gaussianPDFReal 0 1 z = Φγ by
        simpa [Φγ] using integral_Iic_gaussianPDFReal_eq_cdf_std 0 zero_lt_one γ,
      integral_Iic_sq_mul_gaussianPDFReal_zero_one γ, div_self hΦ_pos.ne', mul_one]
    dsimp [c]; rw [gaussianEntropyClosed_one]; field_simp [hΦ_pos.ne']; ring
  let qnn : ℝ → ℝ≥0 := fun z ↦ (upperTruncGaussianDensity 0 1 γ z).toNNReal
  have hwd : upperTruncGaussianMeasure 0 1 γ =
      (volume : Measure ℝ).withDensity (fun z ↦ (qnn z : ℝ≥0∞)) := by
    rw [upperTruncGaussianMeasure_def]
    exact withDensity_congr_ae (ae_of_all _ fun z ↦ by dsimp only [qnn]; rw [ENNReal.ofReal])
  have hqnn_meas : AEMeasurable qnn volume :=
    (measurable_upperTruncGaussianDensity 0 1 γ).real_toNNReal.aemeasurable
  have hlog_eq : (fun z : ℝ ↦ (qnn z : ℝ) * Real.log (qnn z)) =
      fun z ↦ upperTruncGaussianDensity 0 1 γ z * Real.log (upperTruncGaussianDensity 0 1 γ z) :=
    funext fun z ↦ by simp [qnn, upperTruncGaussianDensity_nonneg 0 1 γ z]
  rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def, hwd,
    TauCeti.boltzmannEntropy_withDensity hqnn_meas, hlog_eq,
    TauCeti.potentialEnergy_of_integrable hboltz_int, hint_val, EReal.coe_neg, neg_neg]

/-- Exact closed-form Lebesgue differential entropy of `upperTruncGaussianMeasure μ σ yMax` for
$\sigma > 0$:
$$h\bigl(\mathcal{N}_{\le y_{\max}}(\mu, \sigma^2)\bigr) = \frac{1 + \ln(2\pi)}{2} + \ln \sigma
+ \ln \Phi(\gamma) - \frac{\gamma \phi(\gamma)}{2 \Phi(\gamma)}, \quad \gamma = \frac{y_{\max} -
\mu}{\sigma}.$$ -/
theorem diffEntropy_upperTruncGaussianMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (yMax : ℝ) :
    InformationTheory.diffEntropy (upperTruncGaussianMeasure μ σ yMax) =
      ((gaussianEntropyClosed σ +
          Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            ((yMax - μ) / σ)) -
          ((yMax - μ) / σ) * ProbabilityTheory.gaussianPDFReal 0 1 ((yMax - μ) / σ) /
            (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
              ((yMax - μ) / σ)) : ℝ) : EReal) := by
  have : IsProbabilityMeasure (upperTruncGaussianMeasure 0 1 ((yMax - μ) / σ)) :=
    isProbabilityMeasure_upperTruncGaussianMeasure 0 zero_lt_one ((yMax - μ) / σ)
  rw [upperTruncGaussianMeasure_map_affine μ hσ yMax,
    InformationTheory.diffEntropy_map_affine hσ.ne' μ,
    diffEntropy_upperTruncGaussianMeasure_std, abs_of_pos hσ, ← EReal.coe_add]
  congr 1
  rw [gaussianEntropyClosed_def, gaussianEntropyClosed_def, Real.log_one]
  ring

end GaussianTruncatedEntropy

/-! ### Mutual-information formulation and symmetry of MES -/

section MESMutualInformation

/-- Lebesgue differential entropy $H(q) = -\int_{\mathbb{R}} q(u)\ln q(u)\,\mathrm{d}u$ of a scalar
density $q : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def densityDiffEntropy (q : ℝ → ℝ) : ℝ :=
  -∫ u : ℝ, q u * Real.log (q u)

lemma densityDiffEntropy_def (q : ℝ → ℝ) :
    densityDiffEntropy q = -∫ u : ℝ, q u * Real.log (q u) := rfl

@[simp, grind =] lemma densityDiffEntropy_zero : densityDiffEntropy 0 = 0 := by
  simp [densityDiffEntropy_def]

/-- Bridge between `densityDiffEntropy` and `InformationTheory.diffEntropy` for any nonnegative
measurable Lebesgue density with integrable $q \ln q$. -/
theorem diffEntropy_withDensity_eq_densityDiffEntropy {q : ℝ → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ u, 0 ≤ q u) (hq_int : Integrable (fun u ↦ q u * Real.log (q u))) :
    InformationTheory.diffEntropy (volume.withDensity fun u ↦ ENNReal.ofReal (q u)) =
      (densityDiffEntropy q : EReal) := by
  let qnn : ℝ → ℝ≥0 := fun u ↦ (q u).toNNReal
  have hwd : (volume : Measure ℝ).withDensity (fun u ↦ ENNReal.ofReal (q u)) =
      (volume : Measure ℝ).withDensity (fun u ↦ (qnn u : ℝ≥0∞)) :=
    withDensity_congr_ae (ae_of_all _ fun u ↦ by dsimp only [qnn]; rw [ENNReal.ofReal])
  have hlog_eq : (fun u : ℝ ↦ (qnn u : ℝ) * Real.log (qnn u)) =
      fun u ↦ q u * Real.log (q u) := funext fun u ↦ by simp [qnn, hq_nn u]
  rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def, hwd,
    TauCeti.boltzmannEntropy_withDensity hq_meas.real_toNNReal.aemeasurable, hlog_eq,
    TauCeti.potentialEnergy_of_integrable hq_int, densityDiffEntropy_def, EReal.coe_neg]

/-- Marginal predictive density $p(y \mid D_n, x) = \int_{\mathbb{R}} p(y, y^*)\,\mathrm{d}y^*$
of a joint density $p : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ on $(y, y^*)$. -/
noncomputable def marginalY (p : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ yStar : ℝ, p (y, yStar)

lemma marginalY_def (p : ℝ × ℝ → ℝ) (y : ℝ) :
    marginalY p y = ∫ yStar : ℝ, p (y, yStar) := rfl

/-- Marginal optimum density $p(y^* \mid D_n) = \int_{\mathbb{R}} p(y, y^*)\,\mathrm{d}y$ of a
joint density $p : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ on $(y, y^*)$. -/
noncomputable def marginalYStar (p : ℝ × ℝ → ℝ) (yStar : ℝ) : ℝ :=
  ∫ y : ℝ, p (y, yStar)

lemma marginalYStar_def (p : ℝ × ℝ → ℝ) (yStar : ℝ) :
    marginalYStar p yStar = ∫ y : ℝ, p (y, yStar) := rfl

/-- Posterior conditional density $p(y^* \mid D_n, x, y) = p(y, y^*) / p(y \mid D_n, x)$. -/
noncomputable def condDensityYStarGivenY (p : ℝ × ℝ → ℝ) (y yStar : ℝ) : ℝ :=
  p (y, yStar) / marginalY p y

lemma condDensityYStarGivenY_def (p : ℝ × ℝ → ℝ) (y yStar : ℝ) :
    condDensityYStarGivenY p y yStar = p (y, yStar) / marginalY p y := rfl

/-- Posterior conditional density $p(y \mid D_n, x, y^*) = p(y, y^*) / p(y^* \mid D_n)$. -/
noncomputable def condDensityYGivenYStar (p : ℝ × ℝ → ℝ) (yStar y : ℝ) : ℝ :=
  p (y, yStar) / marginalYStar p yStar

lemma condDensityYGivenYStar_def (p : ℝ × ℝ → ℝ) (yStar y : ℝ) :
    condDensityYGivenYStar p yStar y = p (y, yStar) / marginalYStar p yStar := rfl

/-- Expected posterior entropy $\mathbb{E}_y[H(p(y^* \mid D_n, x, y))] =
\int_{\mathbb{R}} p(y \mid D_n, x)\, H(p(y^* \mid D_n, x, y))\,\mathrm{d}y$. -/
noncomputable def expectedPostEntropyYStar (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, marginalY p y * densityDiffEntropy (condDensityYStarGivenY p y)

lemma expectedPostEntropyYStar_def (p : ℝ × ℝ → ℝ) :
    expectedPostEntropyYStar p =
      ∫ y : ℝ, marginalY p y * densityDiffEntropy (condDensityYStarGivenY p y) := rfl

/-- Symmetric expected posterior entropy $\mathbb{E}_{y^*}[H(p(y \mid D_n, x, y^*))] =
\int_{\mathbb{R}} p(y^* \mid D_n)\, H(p(y \mid D_n, x, y^*))\,\mathrm{d}y^*$. -/
noncomputable def expectedPostEntropyY (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ yStar : ℝ, marginalYStar p yStar * densityDiffEntropy (condDensityYGivenYStar p yStar)

lemma expectedPostEntropyY_def (p : ℝ × ℝ → ℝ) :
    expectedPostEntropyY p =
      ∫ yStar : ℝ,
        marginalYStar p yStar * densityDiffEntropy (condDensityYGivenYStar p yStar) := rfl

/-- Joint mutual information $I(Y; Y^*) = \int_{\mathbb{R}^2} p(y, y^*)
\ln \frac{p(y, y^*)}{p(y)\,p(y^*)}\,\mathrm{d}(y, y^*)$. -/
noncomputable def jointMutualInfo (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, p z * Real.log (p z / (marginalY p z.1 * marginalYStar p z.2))

lemma jointMutualInfo_def (p : ℝ × ℝ → ℝ) :
    jointMutualInfo p =
      ∫ z : ℝ × ℝ, p z * Real.log (p z / (marginalY p z.1 * marginalYStar p z.2)) := rfl

/-- **MES Mutual-Information Symmetry Theorem**: for any joint density
$p : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ whose marginals are nonzero on the support of
$p$ and whose joint and marginal log-weighted integrands are Lebesgue-integrable on
$\mathbb{R}^2$, both entropy-reduction forms equal `jointMutualInfo p`:
$$H(p(y^*)) - \mathbb{E}_y[H(p(y^* \mid y))] = H(p(y)) - \mathbb{E}_{y^*}[H(p(y \mid y^*))] =
I(Y; Y^*).$$ -/
theorem mes_mutual_info_symmetry {p : ℝ × ℝ → ℝ}
    (hp_supp : ∀ y yStar, p (y, yStar) ≠ 0 → marginalY p y ≠ 0 ∧ marginalYStar p yStar ≠ 0)
    (hlog_p : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (p z)))
    (hlog_y : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (marginalY p z.1)))
    (hlog_yStar : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (marginalYStar p z.2))) :
    densityDiffEntropy (marginalYStar p) - expectedPostEntropyYStar p = jointMutualInfo p ∧
      densityDiffEntropy (marginalY p) - expectedPostEntropyY p = jointMutualInfo p := by
  have hyStar_ent : densityDiffEntropy (marginalYStar p) =
      -∫ z : ℝ × ℝ, p z * Real.log (marginalYStar p z.2) := by
    rw [densityDiffEntropy_def]
    congr 1
    have h1 : ∀ yStar : ℝ, marginalYStar p yStar * Real.log (marginalYStar p yStar) =
        ∫ y : ℝ, p (y, yStar) * Real.log (marginalYStar p yStar) :=
      fun yStar ↦ by rw [marginalYStar_def, ← integral_mul_const]
    simp_rw [h1]
    exact (integral_prod_symm (fun z : ℝ × ℝ ↦ p z * Real.log (marginalYStar p z.2))
      hlog_yStar).symm
  have hy_ent : densityDiffEntropy (marginalY p) =
      -∫ z : ℝ × ℝ, p z * Real.log (marginalY p z.1) := by
    rw [densityDiffEntropy_def]
    congr 1
    have h1 : ∀ y : ℝ, marginalY p y * Real.log (marginalY p y) =
        ∫ yStar : ℝ, p (y, yStar) * Real.log (marginalY p y) :=
      fun y ↦ by rw [marginalY_def, ← integral_mul_const]
    simp_rw [h1]
    exact (integral_prod (fun z : ℝ × ℝ ↦ p z * Real.log (marginalY p z.1)) hlog_y).symm
  have hcond_yStar : expectedPostEntropyYStar p =
      -((∫ z : ℝ × ℝ, p z * Real.log (p z)) -
          ∫ z : ℝ × ℝ, p z * Real.log (marginalY p z.1)) := by
    rw [expectedPostEntropyYStar_def]
    have hpt : ∀ y yStar : ℝ,
        marginalY p y * (condDensityYStarGivenY p y yStar *
          Real.log (condDensityYStarGivenY p y yStar)) =
        p (y, yStar) * Real.log (p (y, yStar)) - p (y, yStar) * Real.log (marginalY p y) := by
      intro y yStar; rw [condDensityYStarGivenY_def]
      by_cases hp0 : p (y, yStar) = 0
      · simp [hp0]
      · have hmy := (hp_supp y yStar hp0).1
        rw [← mul_assoc, mul_div_cancel₀ _ hmy, Real.log_div hp0 hmy, mul_sub]
    have hrow : ∀ y : ℝ, marginalY p y * densityDiffEntropy (condDensityYStarGivenY p y) =
        -∫ yStar : ℝ, (p (y, yStar) * Real.log (p (y, yStar)) -
          p (y, yStar) * Real.log (marginalY p y)) := fun y ↦ by
      rw [densityDiffEntropy_def, mul_neg, ← integral_const_mul]; simp_rw [hpt y]
    simp_rw [hrow]; rw [integral_neg]
    congr 1
    exact (integral_prod (fun z : ℝ × ℝ ↦ p z * Real.log (p z) - p z * Real.log (marginalY p z.1))
      (hlog_p.sub hlog_y)).symm.trans (integral_sub hlog_p hlog_y)
  have hcond_y : expectedPostEntropyY p =
      -((∫ z : ℝ × ℝ, p z * Real.log (p z)) -
          ∫ z : ℝ × ℝ, p z * Real.log (marginalYStar p z.2)) := by
    rw [expectedPostEntropyY_def]
    have hpt : ∀ yStar y : ℝ,
        marginalYStar p yStar * (condDensityYGivenYStar p yStar y *
          Real.log (condDensityYGivenYStar p yStar y)) =
        p (y, yStar) * Real.log (p (y, yStar)) -
          p (y, yStar) * Real.log (marginalYStar p yStar) := by
      intro yStar y; rw [condDensityYGivenYStar_def]
      by_cases hp0 : p (y, yStar) = 0
      · simp [hp0]
      · have hms := (hp_supp y yStar hp0).2
        rw [← mul_assoc, mul_div_cancel₀ _ hms, Real.log_div hp0 hms, mul_sub]
    have hrow : ∀ yStar : ℝ,
        marginalYStar p yStar * densityDiffEntropy (condDensityYGivenYStar p yStar) =
        -∫ y : ℝ, (p (y, yStar) * Real.log (p (y, yStar)) -
          p (y, yStar) * Real.log (marginalYStar p yStar)) := fun yStar ↦ by
      rw [densityDiffEntropy_def, mul_neg, ← integral_const_mul]; simp_rw [hpt yStar]
    simp_rw [hrow]; rw [integral_neg]
    congr 1
    exact (integral_prod_symm
      (fun z : ℝ × ℝ ↦ p z * Real.log (p z) - p z * Real.log (marginalYStar p z.2))
      (hlog_p.sub hlog_yStar)).symm.trans (integral_sub hlog_p hlog_yStar)
  have hmi : jointMutualInfo p =
      (∫ z : ℝ × ℝ, p z * Real.log (p z)) -
        (∫ z : ℝ × ℝ, p z * Real.log (marginalY p z.1)) -
        ∫ z : ℝ × ℝ, p z * Real.log (marginalYStar p z.2) := by
    have hsub1 := (integral_sub (hlog_p.sub hlog_y) hlog_yStar).symm
    have hsub2 := (integral_sub hlog_p hlog_y).symm
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [jointMutualInfo_def, hsub2, hsub1]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hp0 : p z = 0
    · simp [hp0]
    · obtain ⟨hmy, hms⟩ := hp_supp z.1 z.2 hp0
      rw [Real.log_div hp0 (mul_ne_zero hmy hms), Real.log_mul hmy hms]; ring
  exact ⟨by linarith, by linarith⟩

private lemma correlatedGaussian_pointwise_swap (y z : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 y * ProbabilityTheory.gaussianPDFReal y 1 z =
      ProbabilityTheory.gaussianPDFReal 0 2 z *
        ProbabilityTheory.gaussianPDFReal (z / 2) (2⁻¹ : ℝ≥0) y := by
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_inv,
    mul_one, sub_zero]
  have hrad : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ =
      (√(2 * Real.pi * 2))⁻¹ * (√(2 * Real.pi * 2⁻¹))⁻¹ := by
    rw [← mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; rw [show 2 * Real.pi * 2 * (2 * Real.pi * 2⁻¹) = (2 * Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (-y ^ 2 / 2) * Real.exp (-(z - y) ^ 2 / 2) =
      Real.exp (-z ^ 2 / (2 * 2)) * Real.exp (-(y - z / 2) ^ 2 / (2 * 2⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(z - y) ^ 2 / 2))
      = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          (Real.exp (-y ^ 2 / 2) * Real.exp (-(z - y) ^ 2 / 2)) := by ring
    _ = ((√(2 * Real.pi * 2))⁻¹ * (√(2 * Real.pi * 2⁻¹))⁻¹) *
          (Real.exp (-z ^ 2 / (2 * 2)) * Real.exp (-(y - z / 2) ^ 2 / (2 * 2⁻¹))) := by
          rw [hrad, hexp]
    _ = (√(2 * Real.pi * 2))⁻¹ * Real.exp (-z ^ 2 / (2 * 2)) *
          ((√(2 * Real.pi * 2⁻¹))⁻¹ * Real.exp (-(y - z / 2) ^ 2 / (2 * 2⁻¹))) := by ring

private lemma integral_mul_gaussianPDFReal_zero_one_eq_zero :
    ∫ t : ℝ, t * ProbabilityTheory.gaussianPDFReal 0 1 t = 0 := by
  have hsym : (volume : Measure ℝ).map (fun x : ℝ ↦ -x) = volume := Measure.map_neg_eq_self volume
  have hneg : ∫ t : ℝ, t * ProbabilityTheory.gaussianPDFReal 0 1 t =
      -∫ t : ℝ, t * ProbabilityTheory.gaussianPDFReal 0 1 t := calc
    _ = ∫ t : ℝ, t * ProbabilityTheory.gaussianPDFReal 0 1 t
        ∂(volume : Measure ℝ).map (fun x : ℝ ↦ -x) := by rw [hsym]
    _ = ∫ t : ℝ, (-t) * ProbabilityTheory.gaussianPDFReal 0 1 (-t) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ t : ℝ, -(t * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
        congr with t; simp [TauCeti.Probability.gaussianPDFReal_zero_one]
    _ = -∫ t : ℝ, t * ProbabilityTheory.gaussianPDFReal 0 1 t := integral_neg _
  linarith

/-- Non-vacuity witness for `mes_mutual_info_symmetry` on the correlated bivariate Gaussian model
$Y \sim \mathcal{N}(0, 1)$, $Y^* \mid Y = y \sim \mathcal{N}(y, 1)$, proving that all hypotheses
hold jointly and both MES mutual-information expressions equal $\frac{1}{2}\ln 2 > 0$. -/
theorem exists_correlated_gaussian_mes_mutual_info :
    ∃ p : ℝ × ℝ → ℝ, (∀ z, 0 < p z) ∧ (∫ z, p z = 1) ∧
      densityDiffEntropy (marginalYStar p) - expectedPostEntropyYStar p = Real.log 2 / 2 ∧
      densityDiffEntropy (marginalY p) - expectedPostEntropyY p = Real.log 2 / 2 ∧
      jointMutualInfo p = Real.log 2 / 2 ∧ 0 < jointMutualInfo p := by
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  let p : ℝ × ℝ → ℝ := fun z ↦ φ z.1 * ProbabilityTheory.gaussianPDFReal z.1 1 z.2
  have hmY : ∀ y, marginalY p y = φ y := fun y ↦ by
    rw [marginalY_def]; change ∫ z : ℝ, φ y * ProbabilityTheory.gaussianPDFReal y 1 z = φ y
    rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one y one_ne_zero,
      mul_one]
  have hmYStar : ∀ z, marginalYStar p z = ProbabilityTheory.gaussianPDFReal 0 2 z := fun z ↦ by
    rw [marginalYStar_def]
    simp_rw [show ∀ y : ℝ, p (y, z) = ProbabilityTheory.gaussianPDFReal 0 2 z *
        ProbabilityTheory.gaussianPDFReal (z / 2) (2⁻¹ : ℝ≥0) y from
      fun y ↦ correlatedGaussian_pointwise_swap y z]
    rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (z / 2) (by norm_num),
      mul_one]
  have hp_pos : ∀ z : ℝ × ℝ, 0 < p z := fun z ↦
    mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 z.1 one_ne_zero)
      (ProbabilityTheory.gaussianPDFReal_pos z.1 1 z.2 one_ne_zero)
  have hp_supp : ∀ y yStar, p (y, yStar) ≠ 0 → marginalY p y ≠ 0 ∧ marginalYStar p yStar ≠ 0 :=
    fun y yStar _ ↦ ⟨by rw [hmY]; exact (ProbabilityTheory.gaussianPDFReal_pos 0 1 y
      one_ne_zero).ne', by rw [hmYStar]; exact (ProbabilityTheory.gaussianPDFReal_pos 0 2 yStar
      (by norm_num)).ne'⟩
  have hmp := measurePreserving_prod_add (volume : Measure ℝ) volume
  have hemb := (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  have hp_shear : ∀ w : ℝ × ℝ, p (w.1, w.1 + w.2) = φ w.1 * φ w.2 := fun w ↦ by
    dsimp [p, φ]; simp [ProbabilityTheory.gaussianPDFReal]
  have hlog_φ : ∀ t : ℝ, Real.log (φ t) = -2⁻¹ * Real.log (2 * Real.pi) - t ^ 2 / 2 := fun t ↦ by
    dsimp [φ]; rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hlog_g2 : ∀ t : ℝ, Real.log (ProbabilityTheory.gaussianPDFReal 0 2 t) =
      -2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * Real.log 2 - t ^ 2 / 4 := fun t ↦ by
    rw [ProbabilityTheory.gaussianPDFReal]; simp only [NNReal.coe_ofNat, sub_zero]
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul (by positivity) two_ne_zero,
      Real.log_exp]; ring
  have hφ0 : Integrable φ := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hφ1 : Integrable (fun t : ℝ ↦ t * φ t) := by
    simpa using integrable_pow_mul_gaussianPDFReal_zero_one 1
  have hφ2 : Integrable (fun t : ℝ ↦ t ^ 2 * φ t) := integrable_pow_mul_gaussianPDFReal_zero_one 2
  have hlog_p : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (p z)) := by
    change Integrable _ ((volume : Measure ℝ).prod volume); rw [← hmp.integrable_comp_emb hemb]
    have heq : ((fun z : ℝ × ℝ ↦ p z * Real.log (p z)) ∘ fun w : ℝ × ℝ ↦ (w.1, w.1 + w.2)) =
        fun w : ℝ × ℝ ↦ (-Real.log (2 * Real.pi) * φ w.1) * φ w.2 -
          (2⁻¹ * (w.1 ^ 2 * φ w.1)) * φ w.2 - φ w.1 * (2⁻¹ * (w.2 ^ 2 * φ w.2)) := by
      ext w; dsimp only [Function.comp_def]; rw [hp_shear w,
        Real.log_mul (ProbabilityTheory.gaussianPDFReal_pos 0 1 w.1 one_ne_zero).ne'
          (ProbabilityTheory.gaussianPDFReal_pos 0 1 w.2 one_ne_zero).ne',
        hlog_φ w.1, hlog_φ w.2]; ring
    rw [heq]; exact (((hφ0.const_mul _).mul_prod hφ0).sub ((hφ2.const_mul _).mul_prod hφ0)).sub
      (hφ0.mul_prod (hφ2.const_mul _))
  have hlog_y : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (marginalY p z.1)) := by
    change Integrable _ ((volume : Measure ℝ).prod volume); rw [← hmp.integrable_comp_emb hemb]
    have heq : ((fun z : ℝ × ℝ ↦ p z * Real.log (marginalY p z.1)) ∘
        fun w : ℝ × ℝ ↦ (w.1, w.1 + w.2)) =
        fun w : ℝ × ℝ ↦ (-2⁻¹ * Real.log (2 * Real.pi) * φ w.1) * φ w.2 -
          (2⁻¹ * (w.1 ^ 2 * φ w.1)) * φ w.2 := by
      ext w; dsimp only [Function.comp_def]; rw [hp_shear w, hmY w.1, hlog_φ w.1]; ring
    rw [heq]; exact ((hφ0.const_mul _).mul_prod hφ0).sub ((hφ2.const_mul _).mul_prod hφ0)
  have hlog_yStar : Integrable (fun z : ℝ × ℝ ↦ p z * Real.log (marginalYStar p z.2)) := by
    change Integrable _ ((volume : Measure ℝ).prod volume); rw [← hmp.integrable_comp_emb hemb]
    have heq : ((fun z : ℝ × ℝ ↦ p z * Real.log (marginalYStar p z.2)) ∘
        fun w : ℝ × ℝ ↦ (w.1, w.1 + w.2)) = fun w : ℝ × ℝ ↦
          ((-2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * Real.log 2) * φ w.1) * φ w.2 -
            (4⁻¹ * (w.1 ^ 2 * φ w.1)) * φ w.2 - (2⁻¹ * (w.1 * φ w.1)) * (w.2 * φ w.2) -
            φ w.1 * (4⁻¹ * (w.2 ^ 2 * φ w.2)) := by
      ext w; dsimp only [Function.comp_def]
      rw [hp_shear w, hmYStar (w.1 + w.2), hlog_g2 (w.1 + w.2)]; ring
    rw [heq]; exact ((((hφ0.const_mul _).mul_prod hφ0).sub ((hφ2.const_mul _).mul_prod hφ0)).sub
      ((hφ1.const_mul _).mul_prod hφ1)).sub (hφ0.mul_prod (hφ2.const_mul _))
  obtain ⟨h8a, h8b⟩ := mes_mutual_info_symmetry hp_supp hlog_p hlog_y hlog_yStar
  have hp_int_one : ∫ z : ℝ × ℝ, p z = 1 := by
    change ∫ z : ℝ × ℝ, p z ∂((volume : Measure ℝ).prod volume) = 1
    rw [← hmp.integral_comp hemb]; simp_rw [hp_shear]
    rw [integral_prod_mul φ φ, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      mul_one]
  have hmi_val : jointMutualInfo p = Real.log 2 / 2 := by
    rw [jointMutualInfo_def]; change ∫ z : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod volume) = _
    rw [← hmp.integral_comp hemb]
    have heq : (fun w : ℝ × ℝ ↦ p (w.1, w.1 + w.2) *
        Real.log (p (w.1, w.1 + w.2) / (marginalY p w.1 * marginalYStar p (w.1 + w.2)))) =
        fun w : ℝ × ℝ ↦ ((Real.log 2 / 2) * φ w.1) * φ w.2 +
          ((4⁻¹ * (w.1 ^ 2 * φ w.1)) * φ w.2 - φ w.1 * (4⁻¹ * (w.2 ^ 2 * φ w.2))) +
          (2⁻¹ * (w.1 * φ w.1)) * (w.2 * φ w.2) := by
      ext w
      rw [hp_shear w, hmY w.1, hmYStar (w.1 + w.2),
        mul_div_mul_left _ _ (ProbabilityTheory.gaussianPDFReal_pos 0 1 w.1 one_ne_zero).ne',
        Real.log_div (ProbabilityTheory.gaussianPDFReal_pos 0 1 w.2 one_ne_zero).ne'
          (ProbabilityTheory.gaussianPDFReal_pos 0 2 (w.1 + w.2) (by norm_num)).ne',
        hlog_φ w.2, hlog_g2 (w.1 + w.2)]; ring
    simp_rw [heq]
    have hi1 := (hφ0.const_mul (Real.log 2 / 2)).mul_prod hφ0
    have hi2a := (hφ2.const_mul (4⁻¹ : ℝ)).mul_prod hφ0
    have hi2b := hφ0.mul_prod (hφ2.const_mul (4⁻¹ : ℝ))
    have hi3 := (hφ1.const_mul (2⁻¹ : ℝ)).mul_prod hφ1
    have hsplit1 := integral_add (hi1.add (hi2a.sub hi2b)) hi3
    have hsplit2 := integral_add hi1 (hi2a.sub hi2b)
    have hsplit3 := integral_sub hi2a hi2b
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsplit1 hsplit2 hsplit3
    rw [hsplit1, hsplit2, hsplit3,
      integral_prod_mul (fun t ↦ (Real.log 2 / 2) * φ t) φ,
      integral_prod_mul (fun t ↦ 4⁻¹ * (t ^ 2 * φ t)) φ,
      integral_prod_mul φ (fun t ↦ 4⁻¹ * (t ^ 2 * φ t)),
      integral_prod_mul (fun t ↦ 2⁻¹ * (t * φ t)) (fun t ↦ t * φ t),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      integral_mul_gaussianPDFReal_zero_one_eq_zero]
    ring
  exact ⟨p, hp_pos, hp_int_one, h8a.trans hmi_val, h8b.trans hmi_val, hmi_val,
    hmi_val ▸ div_pos (Real.log_pos one_lt_two) two_pos⟩

end MESMutualInformation

/-! ### Max-value Entropy Search (MES) acquisition function and analytical properties -/

section MESAcquisition

/-- Standardized scalar Max-value Entropy Search (MES) acquisition profile
$\mathrm{mes}(\gamma) = \frac{\gamma \phi(\gamma)}{2 \Phi(\gamma)} - \ln \Phi(\gamma)$ for
$\gamma \in \mathbb{R}$. -/
noncomputable def unitMES (γ : ℝ) : ℝ :=
  γ * ProbabilityTheory.gaussianPDFReal 0 1 γ /
      (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) -
    Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ)

lemma unitMES_def (γ : ℝ) :
    unitMES γ =
      γ * ProbabilityTheory.gaussianPDFReal 0 1 γ /
          (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) -
        Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) := rfl

@[simp, grind =] lemma unitMES_zero : unitMES 0 = Real.log 2 := by
  rw [unitMES_def, zero_mul, zero_div, zero_sub, TauCeti.Probability.cdf_gaussianReal_self 0
    one_ne_zero, one_div, Real.log_inv, neg_neg]

/-- Single-sample MES information gain written directly as the difference between the predictive
Gaussian entropy and the upper-truncated Gaussian entropy. -/
noncomputable def mesSingleInfoGain (μ σ yMax : ℝ) : ℝ :=
  gaussianEntropyClosed σ -
    (gaussianEntropyClosed σ +
        Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ)) -
      ((yMax - μ) / σ) * ProbabilityTheory.gaussianPDFReal 0 1 ((yMax - μ) / σ) /
        (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((yMax - μ) / σ)))

lemma mesSingleInfoGain_def (μ σ yMax : ℝ) :
    mesSingleInfoGain μ σ yMax =
      gaussianEntropyClosed σ -
        (gaussianEntropyClosed σ +
            Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
              ((yMax - μ) / σ)) -
          ((yMax - μ) / σ) * ProbabilityTheory.gaussianPDFReal 0 1 ((yMax - μ) / σ) /
            (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
              ((yMax - μ) / σ))) := rfl

/-- Exact cancellation of the Gaussian base entropy term $\frac{1 + \ln(2\pi)}{2} + \ln \sigma$ in
the MES single-sample information gain. -/
theorem mesSingleInfoGain_eq_unitMES (μ σ yMax : ℝ) :
    mesSingleInfoGain μ σ yMax = unitMES ((yMax - μ) / σ) := by
  rw [mesSingleInfoGain_def, unitMES_def]; ring

/-- Measure-theoretic entropy-reduction identity: for $\sigma > 0$, the difference between the
differential entropy of $\mathcal{N}(\mu, \sigma^2)$ and `upperTruncGaussianMeasure μ σ yMax`
equals `unitMES ((yMax - μ) / σ)`. -/
theorem diffEntropy_sub_diffEntropy_upperTruncGaussian (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (yMax : ℝ) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) -
        InformationTheory.diffEntropy (upperTruncGaussianMeasure μ σ yMax) =
      (unitMES ((yMax - μ) / σ) : EReal) := by
  rw [diffEntropy_gaussianReal_eq_closed μ hσ, diffEntropy_upperTruncGaussianMeasure μ hσ yMax,
    ← EReal.coe_sub, ← mesSingleInfoGain_def, mesSingleInfoGain_eq_unitMES]

/-- Monte Carlo Max-value Entropy Search (MES) acquisition function over $K$ sampled maxima
$y^*_1, \dots, y^*_K$, guarded to vanish when predictive uncertainty $\sigma \le 0$ (matching the
degenerate zero-information-gain regime at interpolated training sites):
$$\mathrm{AF}_{\mathrm{MES}}(\mu, \sigma, y^*) = \begin{cases}
\frac{1}{K} \sum_{i=1}^K \mathrm{mes}\bigl((y^*_i - \mu) / \sigma\bigr) & \text{if } \sigma > 0, \\
0 & \text{if } \sigma \le 0.
\end{cases}$$ -/
noncomputable def mesAcquisition {K : ℕ} (μ σ : ℝ) (yStars : Fin K → ℝ) : ℝ :=
  if 0 < σ then (K : ℝ)⁻¹ * ∑ i : Fin K, unitMES ((yStars i - μ) / σ) else 0

lemma mesAcquisition_def {K : ℕ} (μ σ : ℝ) (yStars : Fin K → ℝ) :
    mesAcquisition μ σ yStars =
      if 0 < σ then (K : ℝ)⁻¹ * ∑ i : Fin K, unitMES ((yStars i - μ) / σ) else 0 := rfl

lemma mesAcquisition_of_pos {K : ℕ} (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (yStars : Fin K → ℝ) :
    mesAcquisition μ σ yStars = (K : ℝ)⁻¹ * ∑ i : Fin K, unitMES ((yStars i - μ) / σ) := by
  simp [mesAcquisition_def, hσ]

lemma mesAcquisition_of_nonpos {K : ℕ} (μ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) (yStars : Fin K → ℝ) :
    mesAcquisition μ σ yStars = 0 := by
  simp [mesAcquisition_def, not_lt.mpr hσ]

@[simp, grind =] lemma mesAcquisition_zero_stdDev {K : ℕ} (μ : ℝ) (yStars : Fin K → ℝ) :
    mesAcquisition μ 0 yStars = 0 :=
  mesAcquisition_of_nonpos μ le_rfl yStars

@[simp, grind =] lemma mesAcquisition_zero (μ σ : ℝ) (yStars : Fin 0 → ℝ) :
    mesAcquisition μ σ yStars = 0 := by simp [mesAcquisition_def]

lemma mesAcquisition_one_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (yStars : Fin 1 → ℝ) :
    mesAcquisition μ σ yStars = unitMES ((yStars 0 - μ) / σ) := by
  simp [mesAcquisition_of_pos μ hσ]

/-- Expression of `mesAcquisition` in terms of `ProbabilityTheory.standardizedImprovement` for
$\sigma > 0$. -/
theorem mesAcquisition_eq_standardizedImprovement {K : ℕ} (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (yStars : Fin K → ℝ) :
    mesAcquisition μ σ yStars =
      (K : ℝ)⁻¹ * ∑ i : Fin K,
        unitMES (ProbabilityTheory.standardizedImprovement (yStars i) μ σ) := by
  simp [mesAcquisition_of_pos μ hσ, ProbabilityTheory.standardizedImprovement_def]

/-- Kriging Max-value Entropy Search (MES) acquisition function $\mathrm{AF}_{\mathrm{MES},n}(x)$
evaluated at the Kriging predictive mean $\mu(x) = \hat{f}_n(x)$ and Kriging predictive standard
deviation $\sigma(x) = s_n(x)$. -/
noncomputable def krigingMES {n : Type*} [Fintype n] [DecidableEq n] {m K : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ)
    (yStars : Fin K → ℝ) (x : Fin m → ℝ) : ℝ :=
  mesAcquisition (krigingEmulator θ p X Y x) (krigingPredStd σ θ p X x) yStars

lemma krigingMES_def {n : Type*} [Fintype n] [DecidableEq n] {m K : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ)
    (yStars : Fin K → ℝ) (x : Fin m → ℝ) :
    krigingMES σ θ p X Y yStars x =
      mesAcquisition (krigingEmulator θ p X Y x) (krigingPredStd σ θ p X x) yStars := rfl

/-- At every training site $X_i$ of an injective power-exponential Kriging surrogate ($0 < p \le 2$,
$\theta_k > 0$), `krigingMES` vanishes because the predictive standard deviation vanishes. -/
theorem krigingMES_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m K : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ) (yStars : Fin K → ℝ) (i : n) :
    krigingMES σ θ p X Y yStars (X i) = 0 := by
  rw [krigingMES_def, krigingPredStd_apply_sample σ hp₀ hp₂ hθ hX i, mesAcquisition_zero_stdDev]

/-- At any off-sample point $x$ where Kriging predictive standard deviation $s(x) > 0$, `krigingMES`
equals the Monte Carlo average of exact differential entropy reductions from the predictive Gaussian
$\mathcal{N}(\hat{f}(x), s(x)^2)$ to the upper-truncated Gaussian measures. -/
theorem krigingMES_eq_avg_entropyReduction {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {m K : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ)
    (yStars : Fin K → ℝ) {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    (krigingMES σ θ p X Y yStars x : EReal) =
      (((K : ℝ)⁻¹ : ℝ) : EReal) * ∑ i : Fin K,
        (InformationTheory.diffEntropy
            (ProbabilityTheory.gaussianReal (krigingEmulator θ p X Y x)
              (Real.toNNReal ((krigingPredStd σ θ p X x) ^ 2))) -
          InformationTheory.diffEntropy
            (upperTruncGaussianMeasure (krigingEmulator θ p X Y x)
              (krigingPredStd σ θ p X x) (yStars i))) := by
  have hs : 0 < krigingPredStd σ θ p X x := krigingPredStd_pos_of_forall_ne hσ hp₀ hp₂ hθ hX hx
  have hterm (i : Fin K) :
      InformationTheory.diffEntropy
          (ProbabilityTheory.gaussianReal (krigingEmulator θ p X Y x)
            (Real.toNNReal ((krigingPredStd σ θ p X x) ^ 2))) -
        InformationTheory.diffEntropy
          (upperTruncGaussianMeasure (krigingEmulator θ p X Y x)
            (krigingPredStd σ θ p X x) (yStars i)) =
      (unitMES ((yStars i - krigingEmulator θ p X Y x) / krigingPredStd σ θ p X x) : EReal) :=
    diffEntropy_sub_diffEntropy_upperTruncGaussian _ hs _
  simp_rw [hterm]
  have hsum : (∑ i : Fin K,
      (unitMES ((yStars i - krigingEmulator θ p X Y x) / krigingPredStd σ θ p X x) : EReal)) =
      ((∑ i : Fin K,
        unitMES ((yStars i - krigingEmulator θ p X Y x) / krigingPredStd σ θ p X x) : ℝ) :
        EReal) := by
    classical
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, ← EReal.coe_mul, ← mesAcquisition_of_pos _ hs, ← krigingMES_def]

private lemma cdf_gaussianReal_zero_one_le_exp {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x ≤ Real.exp (-x ^ 2 / 2) := by
  have hsg : ProbabilityTheory.HasSubgaussianMGF (fun t : ℝ ↦ -t) 1
      (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.HasSubgaussianMGF.mk ProbabilityTheory.integrable_exp_mul_gaussianReal
      fun t ↦ by simp [ProbabilityTheory.mgf_fun_id_gaussianReal]).neg
  have hle := hsg.measure_ge_le (ε := -x) (neg_nonneg.mpr hx)
  have hset : {t : ℝ | -x ≤ -t} = Set.Iic x := by ext t; simp [neg_le_neg_iff]
  rw [hset, ← ProbabilityTheory.cdf_eq_real] at hle
  simpa using hle

private lemma tendsto_one_add_sq_mul_cdf_atBot :
    Tendsto (fun γ : ℝ ↦ (1 + γ ^ 2) *
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ) atBot (𝓝 0) := by
  have hexp0 : Tendsto (fun γ : ℝ ↦ Real.exp (-γ ^ 2 / 2)) atBot (𝓝 0) :=
    ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) one_half_pos 0).mono_left
      atBot_le_cocompact).congr fun γ ↦ by simp only [rpow_zero, one_mul]; ring_nf
  have hexp2 : Tendsto (fun γ : ℝ ↦ γ ^ 2 * Real.exp (-γ ^ 2 / 2)) atBot (𝓝 0) :=
    ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) one_half_pos 2).mono_left
      atBot_le_cocompact).congr fun γ ↦ by
        rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]; ring_nf
  have hdom : Tendsto (fun γ : ℝ ↦ (1 + γ ^ 2) * Real.exp (-γ ^ 2 / 2)) atBot (𝓝 0) := by
    have hadd := hexp0.add hexp2; rw [add_zero] at hadd; exact hadd.congr fun _ ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun γ ↦ mul_nonneg (by positivity)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero γ).le) ?_ hdom
  filter_upwards [eventually_le_atBot (0 : ℝ)] with γ hγ
  exact mul_le_mul_of_nonneg_left (cdf_gaussianReal_zero_one_le_exp hγ) (by positivity)

/-- Auxiliary Mills-type strict positivity for the standard normal law:
$(1 + \gamma^2)\Phi(\gamma) + \gamma \phi(\gamma) > 0$ for every $\gamma \in \mathbb{R}$. -/
theorem one_add_sq_mul_cdf_add_mul_pdf_pos (γ : ℝ) :
    0 < (1 + γ ^ 2) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ +
      γ * ProbabilityTheory.gaussianPDFReal 0 1 γ := by
  let g : ℝ → ℝ := fun t ↦
    (1 + t ^ 2) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t +
      t * ProbabilityTheory.gaussianPDFReal 0 1 t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * ProbabilityTheory.unitExpectedImprovement t) t := by
    intro t
    have hpoly : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
    have hpdf : HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
        (-t * ProbabilityTheory.gaussianPDFReal 0 1 t) t := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    refine ((hpoly.mul hcdf).add ((hasDerivAt_id t).mul hpdf)).congr_deriv ?_
    simp [ProbabilityTheory.unitExpectedImprovement_def]; ring
  have hg_mono : StrictMono g := strictMono_of_deriv_pos fun t ↦ by
    rw [(hg_deriv t).deriv]; exact mul_pos two_pos (ProbabilityTheory.unitExpectedImprovement_pos t)
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    simpa [g] using tendsto_one_add_sq_mul_cdf_atBot.add
      (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atBot_le_cocompact)
  have hnonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ le_of_tendsto hg_bot <| by
    filter_upwards [eventually_le_atBot u] with t ht; exact hg_mono.monotone ht
  exact (hnonneg (γ - 1)).trans_lt (hg_mono (by linarith))

/-- Exact derivative (`HasDerivAt`) of `unitMES` everywhere on $\mathbb{R}$:
$$\mathrm{mes}'(\gamma) = -\frac{\phi(\gamma) \bigl((1 + \gamma^2)\Phi(\gamma) +
\gamma\phi(\gamma)\bigr)}{2\Phi(\gamma)^2} < 0.$$ -/
theorem hasDerivAt_unitMES (γ : ℝ) :
    HasDerivAt unitMES
      (-(ProbabilityTheory.gaussianPDFReal 0 1 γ *
          ((1 + γ ^ 2) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ +
            γ * ProbabilityTheory.gaussianPDFReal 0 1 γ)) /
        (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ ^ 2)) γ := by
  have hΦ_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero γ
  have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero γ
  have hpdf : HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
      (-γ * ProbabilityTheory.gaussianPDFReal 0 1 γ) γ := by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 γ
  refine ((((hasDerivAt_id γ).mul hpdf).div (hcdf.const_mul 2)
    (mul_pos two_pos hΦ_pos).ne').sub (hcdf.log hΦ_pos.ne')).congr_deriv ?_
  simp only [id_eq, Pi.mul_apply]; field_simp [hΦ_pos.ne']; ring

/-- Strict negativity of `deriv unitMES γ` across all $\gamma \in \mathbb{R}$. -/
theorem deriv_unitMES_neg (γ : ℝ) : deriv unitMES γ < 0 := by
  rw [(hasDerivAt_unitMES γ).deriv]
  have hΦ_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero γ
  have hnum_pos := mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 γ one_ne_zero)
    (one_add_sq_mul_cdf_add_mul_pdf_pos γ)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (by positivity)

/-- Global strict antitonicity of `unitMES`: $\gamma_1 < \gamma_2 \implies \mathrm{mes}(\gamma_2)
< \mathrm{mes}(\gamma_1)$. -/
theorem strictAnti_unitMES : StrictAnti unitMES := strictAnti_of_deriv_neg deriv_unitMES_neg

/-- Global antitonicity of `unitMES`. -/
theorem antitone_unitMES : Antitone unitMES := strictAnti_unitMES.antitone

/-- Asymptotic vanishing $\lim_{\gamma \to +\infty} \mathrm{mes}(\gamma) = 0$. -/
theorem tendsto_unitMES_atTop : Tendsto unitMES atTop (𝓝 0) := by
  have hnum := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atTop_le_cocompact
  have hcdf : Tendsto (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) atTop (𝓝 1) :=
    ProbabilityTheory.tendsto_cdf_atTop _
  have hlog : Tendsto
      (fun γ : ℝ ↦ Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) γ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hcdf
  have hsub := (hnum.div (by simpa using hcdf.const_mul 2) two_ne_zero).sub hlog
  rw [zero_div, sub_zero] at hsub
  exact hsub.congr fun γ ↦ (unitMES_def γ).symm

/-- Global strict positivity of `unitMES`: $0 < \mathrm{mes}(\gamma)$ for every $\gamma \in
\mathbb{R}$. -/
theorem unitMES_pos (γ : ℝ) : 0 < unitMES γ := by
  have hnonneg : ∀ u : ℝ, 0 ≤ unitMES u := fun u ↦ le_of_tendsto tendsto_unitMES_atTop <| by
    filter_upwards [eventually_ge_atTop u] with t ht; exact antitone_unitMES ht
  exact (hnonneg (γ + 1)).trans_lt (strictAnti_unitMES (by linarith))

/-- Unconditional nonnegativity of `mesAcquisition` for all $K$, $\mu$, $\sigma$, and $y^*$. -/
theorem mesAcquisition_nonneg {K : ℕ} (μ σ : ℝ) (yStars : Fin K → ℝ) :
    0 ≤ mesAcquisition μ σ yStars := by
  rw [mesAcquisition_def]; split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (unitMES_pos _).le)
  · exact le_rfl

/-- Strict positivity of `mesAcquisition` when $K > 0$ and $\sigma > 0$. -/
theorem mesAcquisition_pos {K : ℕ} (hK : 0 < K) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (yStars : Fin K → ℝ) : 0 < mesAcquisition μ σ yStars := by
  rw [mesAcquisition_of_pos μ hσ]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK))
    (Finset.sum_pos (fun _ _ ↦ unitMES_pos _) Finset.univ_nonempty)

/-- Exact affine location-scale invariance of `mesAcquisition` for $a > 0$ and $b \in \mathbb{R}$.
-/
theorem mesAcquisition_affine {K : ℕ} (μ σ : ℝ) (yStars : Fin K → ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    mesAcquisition (a * μ + b) (a * σ) (fun i ↦ a * yStars i + b) = mesAcquisition μ σ yStars := by
  by_cases hσ : 0 < σ
  · rw [mesAcquisition_of_pos _ (mul_pos ha hσ), mesAcquisition_of_pos _ hσ]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show a * yStars i + b - (a * μ + b) = a * (yStars i - μ) by ring,
      mul_div_mul_left _ _ ha.ne']
  · have haσ : a * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hσ)
    rw [mesAcquisition_of_nonpos _ haσ, mesAcquisition_of_nonpos _ (not_lt.mp hσ)]

/-- For $K > 0$ and $\sigma > 0$, `mesAcquisition` is strictly increasing in the predictive mean
$\mu$ (higher predicted reward yields larger MES acquisition value). -/
theorem mesAcquisition_strictMono_mean {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    (yStars : Fin K → ℝ) : StrictMono (fun μ ↦ mesAcquisition μ σ yStars) := by
  intro μ₁ μ₂ hμ; dsimp only
  rw [mesAcquisition_of_pos _ hσ, mesAcquisition_of_pos _ hσ]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_)
    (inv_pos.mpr (Nat.cast_pos.mpr hK))
  exact strictAnti_unitMES (div_lt_div_of_pos_right (by linarith) hσ)

/-- For $K > 0$ and sampled maxima strictly exceeding the predictive mean ($\mu < y^*_i$ for all
$i$), `mesAcquisition` is strictly increasing in the predictive standard deviation $\sigma > 0$
(higher uncertainty boosts exploration). -/
theorem mesAcquisition_strictMonoOn_stdDev {K : ℕ} (hK : 0 < K) (μ : ℝ) {yStars : Fin K → ℝ}
    (hy : ∀ i, μ < yStars i) :
    StrictMonoOn (fun σ ↦ mesAcquisition μ σ yStars) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt; dsimp only
  rw [mesAcquisition_of_pos _ hσ₁, mesAcquisition_of_pos _ hσ₂]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_)
    (inv_pos.mpr (Nat.cast_pos.mpr hK))
  exact strictAnti_unitMES (div_lt_div_of_pos_left (sub_pos.mpr (hy i)) hσ₁ hlt)

/-- Antitonicity of `mesAcquisition` in the sampled maxima $y^*$ when $\sigma > 0$. -/
theorem mesAcquisition_anti_yStar {K : ℕ} (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {yStars₁ yStars₂ : Fin K → ℝ} (hle : ∀ i, yStars₁ i ≤ yStars₂ i) :
    mesAcquisition μ σ yStars₂ ≤ mesAcquisition μ σ yStars₁ := by
  rw [mesAcquisition_of_pos _ hσ, mesAcquisition_of_pos _ hσ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact antitone_unitMES (div_le_div_of_nonneg_right (sub_le_sub_right (hle i) μ) hσ.le)

/-- Unconditional nonnegativity of `krigingMES` everywhere on $\mathbb{R}^m$. -/
theorem krigingMES_nonneg {n : Type*} [Fintype n] [DecidableEq n] {m K : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ)
    (yStars : Fin K → ℝ) (x : Fin m → ℝ) : 0 ≤ krigingMES σ θ p X Y yStars x :=
  mesAcquisition_nonneg _ _ _

end MESAcquisition

/-! ### Adaptive switch criterion and DE hybrid initialization -/

section AdaptiveSwitchAndDEInit

/-- Coordinatewise $\ell_1$ distance $\sum_{j=1}^d |x_j - y_j|$ on $\mathbb{R}^d$. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |x j - y j|

lemma l1Dist_def {d : ℕ} (x y : Fin d → ℝ) :
    l1Dist x y = ∑ j : Fin d, |x j - y j| := rfl

@[simp, grind =] theorem l1Dist_self {d : ℕ} (x : Fin d → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist_def]

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_comm {d : ℕ} (x y : Fin d → ℝ) : l1Dist x y = l1Dist y x := by
  simp_rw [l1Dist_def, abs_sub_comm]

/-- Nonnegativity of `l1Dist`. -/
theorem l1Dist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Separation of `l1Dist`: `l1Dist x y = 0` iff `x = y`. -/
theorem l1Dist_eq_zero_iff {d : ℕ} (x y : Fin d → ℝ) : l1Dist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact l1Dist_self x⟩
  rw [l1Dist_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h0
  ext j; exact sub_eq_zero.mp (abs_eq_zero.mp (h0 j (Finset.mem_univ j)))

/-- Nonpositivity equivalence for `l1Dist`: `l1Dist x y ≤ 0` iff `x = y`. -/
theorem l1Dist_le_zero_iff {d : ℕ} (x y : Fin d → ℝ) : l1Dist x y ≤ 0 ↔ x = y :=
  ⟨fun hle ↦ (l1Dist_eq_zero_iff x y).mp (le_antisymm hle (l1Dist_nonneg x y)),
    fun heq ↦ heq ▸ (l1Dist_self x).le⟩

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  simp only [l1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_sub_le (x j) (y j) (z j)

/-- Adaptive MSP-to-MES switch criterion: triggered when the MSP candidate $x^*$ lies within
$\ell_1$ tolerance $\epsilon$ of some existing training sample $X_i$, i.e., $\exists i \in
\mathrm{Fin}\, M,\ \sum_{j=1}^d |x^*_j - X_{i,j}| \le \epsilon$. -/
def mspSwitchTriggered {d M : ℕ} (xStar : Fin d → ℝ) (X : Fin M → Fin d → ℝ) (eps : ℝ) : Prop :=
  ∃ i : Fin M, l1Dist xStar (X i) ≤ eps

lemma mspSwitchTriggered_def {d M : ℕ} (xStar : Fin d → ℝ) (X : Fin M → Fin d → ℝ) (eps : ℝ) :
    mspSwitchTriggered xStar X eps = ∃ i : Fin M, l1Dist xStar (X i) ≤ eps := rfl

@[grind =] theorem mspSwitchTriggered_iff {d M : ℕ} (xStar : Fin d → ℝ) (X : Fin M → Fin d → ℝ)
    (eps : ℝ) : mspSwitchTriggered xStar X eps ↔ ∃ i : Fin M, l1Dist xStar (X i) ≤ eps :=
  Iff.rfl

/-- Tolerance monotonicity of `mspSwitchTriggered`. -/
theorem mspSwitchTriggered_mono {d M : ℕ} {xStar : Fin d → ℝ} {X : Fin M → Fin d → ℝ}
    {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂) (h : mspSwitchTriggered xStar X eps₁) :
    mspSwitchTriggered xStar X eps₂ :=
  h.imp fun _ hi ↦ hi.trans heps

/-- Any sample already in `Set.range X` triggers `mspSwitchTriggered` for all $\epsilon \ge 0$. -/
theorem mspSwitchTriggered_of_mem_range {d M : ℕ} {xStar : Fin d → ℝ} {X : Fin M → Fin d → ℝ}
    {eps : ℝ} (heps : 0 ≤ eps) (hx : xStar ∈ Set.range X) :
    mspSwitchTriggered xStar X eps := by
  obtain ⟨i, rfl⟩ := hx; exact ⟨i, (l1Dist_self (X i)).trans_le heps⟩

/-- Exact discrete switch characterization at $\epsilon = 0$: `mspSwitchTriggered xStar X 0` holds
if and only if $x^* \in \mathrm{range}(X)$. -/
theorem mspSwitchTriggered_zero_iff_mem_range {d M : ℕ} (xStar : Fin d → ℝ)
    (X : Fin M → Fin d → ℝ) : mspSwitchTriggered xStar X 0 ↔ xStar ∈ Set.range X := by
  simp [mspSwitchTriggered_iff, l1Dist_le_zero_iff, Set.mem_range, eq_comm]

/-- Impossibility of a universal ($\forall i$) $\ell_1$ convergence condition at $\epsilon = 0$
whenever two distinct training points exist, confirming why the sample index in the switch
criterion is existential (`∃ i`). -/
theorem not_forall_l1Dist_le_zero {d M : ℕ} (xStar : Fin d → ℝ) {X : Fin M → Fin d → ℝ}
    (hdistinct : ∃ i₁ i₂ : Fin M, X i₁ ≠ X i₂) :
    ¬ ∀ i : Fin M, l1Dist xStar (X i) ≤ 0 := by
  intro hall; obtain ⟨i₁, i₂, hne⟩ := hdistinct
  exact hne (((l1Dist_le_zero_iff xStar (X i₁)).mp (hall i₁)).symm.trans
    ((l1Dist_le_zero_iff xStar (X i₂)).mp (hall i₂)))

/-- Specialization of `not_forall_l1Dist_le_zero` to any injective training set of size $M \ge 2$.
-/
theorem not_forall_l1Dist_le_zero_of_injective {d M : ℕ} (hM : 2 ≤ M) (xStar : Fin d → ℝ)
    {X : Fin M → Fin d → ℝ} (hX : Function.Injective X) :
    ¬ ∀ i : Fin M, l1Dist xStar (X i) ≤ 0 :=
  not_forall_l1Dist_le_zero xStar ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun h ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val (hX h); omega⟩

/-- Consequences of triggering the $\epsilon = 0$ switch criterion: $x^*$ coincides with some
training sample $X_i$, where MSP stagnates at observed value $Y_i$ with zero Kriging predictive
standard deviation and zero `krigingMES`. -/
theorem mspAcquisition_and_predStd_of_switchTriggered_zero {d M K : ℕ} {σ p : ℝ} {θ : Fin d → ℝ}
    {X : Fin M → Fin d → ℝ} {Y : Fin M → ℝ} {yStars : Fin K → ℝ} {xStar : Fin d → ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k) (hX : Function.Injective X)
    (hTrig : mspSwitchTriggered xStar X 0) :
    ∃ i : Fin M, xStar = X i ∧ mspAcquisition θ p X Y xStar = Y i ∧
      krigingPredStd σ θ p X xStar = 0 ∧ krigingMES σ θ p X Y yStars xStar = 0 := by
  obtain ⟨i, hi⟩ := (mspSwitchTriggered_zero_iff_mem_range xStar X).mp hTrig
  exact ⟨i, hi.symm, hi ▸ mspAcquisition_apply_sample hp₀ hp₂ hθ hX Y i,
    hi ▸ krigingPredStd_apply_sample σ hp₀ hp₂ hθ hX i,
    hi ▸ krigingMES_apply_sample σ hp₀ hp₂ hθ hX Y yStars i⟩

/-- Off-sample strict positivity of `krigingMES` ($K > 0$, $\sigma \ne 0$, $0 < p \le 2$,
$\theta_k > 0$) on any nonempty injective training set at any point $x \notin \mathrm{range}(X)$.
-/
theorem krigingMES_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {m K : ℕ}
    (hK : 0 < K) {σ : ℝ} (hσ : σ ≠ 0) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ)
    (yStars : Fin K → ℝ) {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    0 < krigingMES σ θ p X Y yStars x :=
  mesAcquisition_pos hK _ (krigingPredStd_pos_of_forall_ne hσ hp₀ hp₂ hθ hX hx) yStars

/-- **Switch Justification Theorem**: when the MSP switch criterion triggers at $\epsilon = 0$ on
an injective power-exponential Kriging surrogate ($0 < p \le 2$, $\theta_k > 0$, $\sigma > 0$), MSP
has hit a training site $X_i$ where $\mathrm{AF}_{\mathrm{MSP}}(x^*) = Y_i$ and both the predictive
uncertainty $s(x^*)$ and `krigingMES` vanish, whereas at any unexplored candidate $x_{\mathrm{off}}$
outside the training set both $s(x_{\mathrm{off}})$ and `krigingMES` ($K > 0$) are strictly
positive. -/
theorem switch_justification {d M K : ℕ} {σ p : ℝ} {θ : Fin d → ℝ} {X : Fin M → Fin d → ℝ}
    {Y : Fin M → ℝ} {yStars : Fin K → ℝ} {xStar xOff : Fin d → ℝ}
    (hσ : 0 < σ) (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k) (hX : Function.Injective X)
    (hK : 0 < K) (hTrig : mspSwitchTriggered xStar X 0) (hxOff : ∀ i : Fin M, xOff ≠ X i) :
    (∃ i : Fin M, xStar = X i ∧ mspAcquisition θ p X Y xStar = Y i) ∧
      krigingPredStd σ θ p X xStar = 0 ∧
      krigingMES σ θ p X Y yStars xStar = 0 ∧
      0 < krigingPredStd σ θ p X xOff ∧
      0 < krigingMES σ θ p X Y yStars xOff := by
  obtain ⟨i, hxi, hmsp, hstd, hmes0⟩ :=
    mspAcquisition_and_predStd_of_switchTriggered_zero (σ := σ) (yStars := yStars) hp₀ hp₂ hθ hX
      hTrig
  have : Nonempty (Fin M) := ⟨i⟩
  exact ⟨⟨i, hxi, hmsp⟩, hstd, hmes0, krigingPredStd_pos_of_forall_ne hσ.ne' hp₀ hp₂ hθ hX hxOff,
    krigingMES_pos hK hσ.ne' hp₀ hp₂ hθ hX Y yStars hxOff⟩

/-- Hybrid initial population for Differential Evolution (DE) combining constrained random samples
`xRandom` and mutations `xMutate` around the best-performing training sample. -/
def hybridInitialPopulation {α : Type*} (xRandom xMutate : List α) : List α :=
  xRandom ++ xMutate

lemma hybridInitialPopulation_def {α : Type*} (xRandom xMutate : List α) :
    hybridInitialPopulation xRandom xMutate = xRandom ++ xMutate := rfl

@[simp, grind =] theorem mem_hybridInitialPopulation {α : Type*} {xRandom xMutate : List α}
    {x : α} : x ∈ hybridInitialPopulation xRandom xMutate ↔ x ∈ xRandom ∨ x ∈ xMutate :=
  List.mem_append

@[simp, grind =] theorem length_hybridInitialPopulation {α : Type*} (xRandom xMutate : List α) :
    (hybridInitialPopulation xRandom xMutate).length = xRandom.length + xMutate.length :=
  List.length_append

/-- Every element of `xRandom` belongs to `hybridInitialPopulation xRandom xMutate`. -/
theorem mem_hybridInitialPopulation_left {α : Type*} {xRandom : List α} (xMutate : List α)
    {x : α} (hx : x ∈ xRandom) : x ∈ hybridInitialPopulation xRandom xMutate :=
  mem_hybridInitialPopulation.mpr (Or.inl hx)

/-- Every element of `xMutate` belongs to `hybridInitialPopulation xRandom xMutate`. -/
theorem mem_hybridInitialPopulation_right {α : Type*} (xRandom : List α) {xMutate : List α}
    {x : α} (hx : x ∈ xMutate) : x ∈ hybridInitialPopulation xRandom xMutate :=
  mem_hybridInitialPopulation.mpr (Or.inr hx)

/-- Deduplication preservation for `hybridInitialPopulation` when `xRandom` and `xMutate` are
disjoint and each is deduplicated. -/
theorem nodup_hybridInitialPopulation {α : Type*} {xRandom xMutate : List α}
    (hr : xRandom.Nodup) (hm : xMutate.Nodup) (hd : List.Disjoint xRandom xMutate) :
    (hybridInitialPopulation xRandom xMutate).Nodup :=
  hr.append hm hd

/-- Feasibility preservation: if both `xRandom` and `xMutate` lie in `constrainedDomain lo hi F`,
then every member of `hybridInitialPopulation xRandom xMutate` lies in `constrainedDomain lo hi F`.
-/
theorem mem_constrainedDomain_of_mem_hybridInitialPopulation {d : ℕ} {lo hi : Fin d → ℝ}
    {F : Set (Fin d → ℝ)} {xRandom xMutate : List (Fin d → ℝ)}
    (hr : ∀ x ∈ xRandom, x ∈ constrainedDomain lo hi F)
    (hm : ∀ x ∈ xMutate, x ∈ constrainedDomain lo hi F)
    {x : Fin d → ℝ} (hx : x ∈ hybridInitialPopulation xRandom xMutate) :
    x ∈ constrainedDomain lo hi F := by
  rcases mem_hybridInitialPopulation.mp hx with h | h
  · exact hr x h
  · exact hm x h

/-- Best-sample retention: if the mutated subpopulation `xMutate` contains an individual attaining
score at least `score xBest`, then `hybridInitialPopulation xRandom xMutate` retains an individual
attaining score at least `score xBest`. -/
theorem exists_score_ge_of_mem_hybridInitialPopulation {α : Type*} (score : α → ℝ)
    (xRandom : List α) {xMutate : List α} {xBest : α}
    (hretain : ∃ x ∈ xMutate, score xBest ≤ score x) :
    ∃ x ∈ hybridInitialPopulation xRandom xMutate, score xBest ≤ score x :=
  let ⟨x, hx, hle⟩ := hretain
  ⟨x, mem_hybridInitialPopulation_right xRandom hx, hle⟩

/-! ### Non-vacuous 2D Kriging, MSP switch, MES, and hybrid-population witness -/

/-- Joint intended-domain non-vacuity witness on a two-dimensional squared-exponential Kriging
surrogate ($p = 2$, $\theta = (1, 1)$, $\sigma = 1$) with two distinct training samples
$X_0 = (0, 0)$ and $X_1 = (2, 0)$:
* `mspSwitchTriggered X₁ X 0` holds while $\forall i, \ell_1(X_1, X_i) \le 0$ fails;
* MSP at $X_1$ returns observation $Y_1 = 3$ with zero Kriging predictive standard deviation and
  zero `krigingMES`;
* at the unexplored candidate $x_{\mathrm{off}} = (1, 1)$, both `krigingPredStd` and `krigingMES`
  are strictly positive and `krigingMES` equals the exact `EReal` entropy reduction from
  $\mathcal{N}(\hat{f}(x_{\mathrm{off}}), s(x_{\mathrm{off}})^2)$ to `upperTruncGaussianMeasure`;
* `hybridInitialPopulation` combines feasible random and mutated samples of total size $3$. -/
theorem exists_nontrivial_switch_and_mes_witness :
    ∃ (X : Fin 2 → Fin 2 → ℝ) (Y : Fin 2 → ℝ) (yStars : Fin 1 → ℝ) (xStar xOff : Fin 2 → ℝ),
      let θ : Fin 2 → ℝ := fun _ ↦ 1
      let pop := hybridInitialPopulation [X 0, X 1] [xOff]
      Function.Injective X ∧
      mspSwitchTriggered xStar X 0 ∧
      (¬ ∀ i : Fin 2, l1Dist xStar (X i) ≤ 0) ∧
      mspAcquisition θ 2 X Y xStar = 3 ∧
      krigingPredStd 1 θ 2 X xStar = 0 ∧
      krigingMES 1 θ 2 X Y yStars xStar = 0 ∧
      0 < krigingPredStd 1 θ 2 X xOff ∧
      0 < krigingMES 1 θ 2 X Y yStars xOff ∧
      ((krigingMES 1 θ 2 X Y yStars xOff : ℝ) : EReal) =
        InformationTheory.diffEntropy
            (ProbabilityTheory.gaussianReal (krigingEmulator θ 2 X Y xOff)
              (Real.toNNReal ((krigingPredStd 1 θ 2 X xOff) ^ 2))) -
          InformationTheory.diffEntropy
            (upperTruncGaussianMeasure (krigingEmulator θ 2 X Y xOff)
              (krigingPredStd 1 θ 2 X xOff) (yStars 0)) ∧
      pop.length = 3 ∧
      xStar ∈ pop ∧
      xOff ∈ pop := by
  let X : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![2, 0]]
  let Y : Fin 2 → ℝ := ![1, 3]
  let yStars : Fin 1 → ℝ := ![4]
  let xStar : Fin 2 → ℝ := ![2, 0]
  let xOff : Fin 2 → ℝ := ![1, 1]
  let θ : Fin 2 → ℝ := fun _ ↦ 1
  have hX : Function.Injective X := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals have h0 := congrFun hij 0; norm_num [X] at h0
  have hp₀ : (0 : ℝ) < 2 := by norm_num
  have hp₂ : (2 : ℝ) ≤ 2 := le_rfl
  have hθ : ∀ k : Fin 2, (0 : ℝ) < θ k := fun _ ↦ zero_lt_one
  have hxStar : xStar = X 1 := rfl
  have hTrig : mspSwitchTriggered xStar X 0 :=
    (mspSwitchTriggered_zero_iff_mem_range xStar X).mpr ⟨1, hxStar.symm⟩
  have hNotForall : ¬ ∀ i : Fin 2, l1Dist xStar (X i) ≤ 0 :=
    not_forall_l1Dist_le_zero_of_injective le_rfl xStar hX
  have hxOff : ∀ i : Fin 2, xOff ≠ X i := fun i h ↦ by
    fin_cases i <;> exact absurd (congrFun h 0) (by norm_num [xOff, X])
  obtain ⟨⟨i, hxi, hmsp⟩, hstd, hmes0, hstd_off, hmes_off⟩ :=
    switch_justification (yStars := yStars) one_pos hp₀ hp₂ hθ hX one_pos hTrig hxOff
  have hmsp_val : mspAcquisition θ 2 X Y xStar = 3 := by
    rw [hmsp, hX (hxi.symm.trans hxStar)]; norm_num [Y]
  have : Nonempty (Fin 2) := ⟨0⟩
  have hentropy := krigingMES_eq_avg_entropyReduction one_ne_zero hp₀ hp₂ hθ hX Y yStars hxOff
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
    inv_one, EReal.coe_one, one_mul] at hentropy
  exact ⟨X, Y, yStars, xStar, xOff, hX, hTrig, hNotForall, hmsp_val, hstd, hmes0, hstd_off,
    hmes_off, hentropy, rfl, by simp [hybridInitialPopulation, hxStar],
    by simp [hybridInitialPopulation]⟩

end AdaptiveSwitchAndDEInit

end Papers.arxiv_2502_10778
