module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.ProcessCondDensity
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Disintegration.CondCDF
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Functional Kernel Estimators, Small-Ball Probabilities, and Moment Constants

This module formalizes the nonparametric functional data setup of Birke and Greger
(`arXiv:2511.16389v1`), small-ball probabilities and ratios on normed spaces, conditional mean,
radial-difference, and conditional-variance predicates with canonical bridges to additive
regression, `ProbabilityTheory.condCDF`, and `ProbabilityTheory.IsCondDensity`, one-sided and
symmetric second-order smoothing kernels, and the limiting small-ball kernel moment constants in
Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».functionalKernelEst`, `Papers.«arxiv-2511.16389».regKernelEst`,
  `Papers.«arxiv-2511.16389».cdfKernelEst`, `Papers.«arxiv-2511.16389».densKernelEst`: general
  functional Nadaraya--Watson estimator and regression, conditional CDF, and conditional density
  specializations.
- `Papers.«arxiv-2511.16389».smallBallProb`, `Papers.«arxiv-2511.16389».smallBallRatio`,
  `Papers.«arxiv-2511.16389».IsCondMeanVersion`, `Papers.«arxiv-2511.16389».IsCondRadialDiff`,
  `Papers.«arxiv-2511.16389».IsCondVarVersion`: small-ball probabilities, ratios, and conditional
  version interfaces with bridges to additive regression, `condCDF`, and `IsCondDensity`.
- `Papers.«arxiv-2511.16389».IsOneSidedKernel`,
  `Papers.«arxiv-2511.16389».IsSecondOrderSymmKernel`,
  `Papers.«arxiv-2511.16389».BandwidthSmallBallCond`,
  `Papers.«arxiv-2511.16389».kernelMomentZero`, `Papers.«arxiv-2511.16389».kernelMomentOne`,
  `Papers.«arxiv-2511.16389».kernelMomentThree`,
  `Papers.«arxiv-2511.16389».kernelCrossMomentTwo`: kernel regularity conditions, bandwidth
  small-ball growth condition, fundamental-theorem-of-calculus identities, and limiting small-ball
  kernel moment constants.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Section 3 setup (lines 260--338): `functionalKernelEst`, `regKernelEst`, `cdfKernelEst`,
  `densKernelEst`, `smallBallProb`, `smallBallRatio`, `IsCondMeanVersion`, `IsCondRadialDiff`,
  `IsCondVarVersion`, `IsOneSidedKernel`, `IsSecondOrderSymmKernel`, `BandwidthSmallBallCond`,
  `kernelMomentZero`, `kernelMomentOne`.
- Section 3.1 moment constants and Appendix small-ball moment definitions (lines 397, 461,
  741--744, 832--850): `kernelMomentThree`, `kernelCrossMomentTwo`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Banach-Space Functional Kernel Estimators -/

section Estimators

/-- General functional kernel estimator $\widehat{m}_\Phi(\chi)$ at target point $\chi \in E$,
defined via `ProbabilityTheory.nadarayaWatsonEstimator` over sample size $n$ with zero-denominator
guard $0$. -/
noncomputable def functionalKernelEst {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) : ℝ :=
  ProbabilityTheory.nadarayaWatsonEstimator K h (fun k : Fin n ↦ X k ω)
    (fun k : Fin n ↦ Φ (Y k ω)) χ
/-- Unfolding lemma for `functionalKernelEst`. -/
lemma functionalKernelEst_def {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) :
    functionalKernelEst K h Φ n X Y χ = fun ω ↦
      ProbabilityTheory.nadarayaWatsonEstimator K h (fun k : Fin n ↦ X k ω)
        (fun k : Fin n ↦ Φ (Y k ω)) χ := rfl
/-- Pointwise evaluation of `functionalKernelEst`. -/
@[simp, grind =] lemma functionalKernelEst_apply {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    functionalKernelEst K h Φ n X Y χ ω =
      ProbabilityTheory.nadarayaWatsonEstimator K h (fun k : Fin n ↦ X k ω)
        (fun k : Fin n ↦ Φ (Y k ω)) χ := rfl

private lemma nwDenom_eq_sum_norm {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (χ : E) (ω : Ω) :
    ProbabilityTheory.nadarayaWatsonDenom K h (fun k : Fin n ↦ X k ω) χ =
      ∑ k : Fin n, K (‖X k ω - χ‖ / h) := by
  rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dist_comm, dist_eq_norm]

/-- Normalized ratio form of `functionalKernelEst` when
$\sum_{k < n} K(\|X_k - \chi\| / h) \ne 0$. -/
theorem functionalKernelEst_eq_div_of_ne_zero {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} {h : ℝ} (Φ : ℝ → ℝ) {n : ℕ} {X : ℕ → Ω → E} (Y : ℕ → Ω → ℝ)
    {χ : E} {ω : Ω} (hne : ∑ k : Fin n, K (‖X k ω - χ‖ / h) ≠ 0) :
    functionalKernelEst K h Φ n X Y χ ω =
      (∑ k : Fin n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)) / ∑ k : Fin n, K (‖X k ω - χ‖ / h) := by
  have hne' : ProbabilityTheory.nadarayaWatsonDenom K h (fun k : Fin n ↦ X k ω) χ ≠ 0 := by
    rwa [nwDenom_eq_sum_norm]
  rw [functionalKernelEst_apply,
    ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero _ hne', nwDenom_eq_sum_norm]
  exact congrArg (· / _) (Finset.sum_congr rfl fun k _ ↦ by rw [dist_comm, dist_eq_norm, mul_comm])

/-- Zero-denominator evaluation of `functionalKernelEst`. -/
theorem functionalKernelEst_of_denom_eq_zero {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} {h : ℝ} (Φ : ℝ → ℝ) {n : ℕ} {X : ℕ → Ω → E} (Y : ℕ → Ω → ℝ)
    {χ : E} {ω : Ω} (h0 : ∑ k : Fin n, K (‖X k ω - χ‖ / h) = 0) :
    functionalKernelEst K h Φ n X Y χ ω = 0 := by
  have h0' : ProbabilityTheory.nadarayaWatsonDenom K h (fun k : Fin n ↦ X k ω) χ = 0 := by
    rwa [nwDenom_eq_sum_norm]
  exact ProbabilityTheory.nadarayaWatsonEstimator_of_denom_eq_zero _ h0'

/-- Conditional quotient representation of `functionalKernelEst` on normed spaces. -/
theorem functionalKernelEst_eq_ite {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (h : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    functionalKernelEst K h Φ n X Y χ ω =
      if ∑ k : Fin n, K (‖X k ω - χ‖ / h) = 0 then 0
      else (∑ k : Fin n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)) /
        ∑ k : Fin n, K (‖X k ω - χ‖ / h) := by
  split_ifs with h0
  · exact functionalKernelEst_of_denom_eq_zero Φ Y h0
  · exact functionalKernelEst_eq_div_of_ne_zero Φ Y h0

/-- Borel measurability of `functionalKernelEst` in $\omega$. -/
theorem measurable_functionalKernelEst {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {K Φ : ℝ → ℝ} (hK : Measurable K) (hΦ : Measurable Φ) (h : ℝ) (n : ℕ)
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ} (hX : ∀ k < n, Measurable (X k))
    (hY : ∀ k < n, Measurable (Y k)) (χ : E) :
    Measurable (functionalKernelEst K h Φ n X Y χ) := by
  have hK_k : ∀ k : Fin n, Measurable (fun ω ↦ K (‖X k ω - χ‖ / h)) := fun k ↦
    hK.comp ((((continuous_sub_right χ).norm.measurable).comp (hX k k.2)).div_const h)
  have hden : Measurable (fun ω ↦ ∑ k : Fin n, K (‖X k ω - χ‖ / h)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ hK_k k
  have hnum : Measurable (fun ω ↦ ∑ k : Fin n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (hΦ.comp (hY k k.2)).mul (hK_k k)
  rw [funext (functionalKernelEst_eq_ite K h Φ n X Y χ)]
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
    (hnum.div hden)

/-- Functional Nadaraya--Watson regression estimator $\widehat{r}(\chi)$ ($\Phi = \mathrm{id}$). -/
noncomputable def regKernelEst {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) : ℝ :=
  functionalKernelEst K h id n X Y χ ω
/-- Unfolding lemma for `regKernelEst`. -/
lemma regKernelEst_def {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) :
    regKernelEst K h n X Y χ = functionalKernelEst K h id n X Y χ := rfl
/-- Pointwise evaluation of `regKernelEst`. -/
@[simp, grind =] lemma regKernelEst_apply {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    regKernelEst K h n X Y χ ω = functionalKernelEst K h id n X Y χ ω := rfl

/-- Functional conditional CDF estimator $\widehat{F}_Y^{\mathcal{X}}(\chi, y)$
($\Phi = \mathbf{1}_{(-\infty, y]}$). -/
noncomputable def cdfKernelEst {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) : ℝ :=
  functionalKernelEst K h ((Set.Iic y).indicator 1) n X Y χ ω
/-- Unfolding lemma for `cdfKernelEst`. -/
lemma cdfKernelEst_def {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) :
    cdfKernelEst K h n X Y χ y = functionalKernelEst K h ((Set.Iic y).indicator 1) n X Y χ := rfl
/-- Pointwise evaluation of `cdfKernelEst`. -/
@[simp, grind =] lemma cdfKernelEst_apply {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (h : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) :
    cdfKernelEst K h n X Y χ y ω =
      functionalKernelEst K h ((Set.Iic y).indicator 1) n X Y χ ω := rfl

/-- Functional double-kernel conditional density estimator $\widehat{f}_Y^{\mathcal{X}}(\chi, y)$
($\Phi(u) = b^{-1} K_0((y - u) / b)$). -/
noncomputable def densKernelEst {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (h b : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) : ℝ :=
  functionalKernelEst K h (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ ω
/-- Unfolding lemma for `densKernelEst`. -/
lemma densKernelEst_def {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (h b : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) :
    densKernelEst K K₀ h b n X Y χ y =
      functionalKernelEst K h (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ := rfl
/-- Pointwise evaluation of `densKernelEst`. -/
@[simp, grind =] lemma densKernelEst_apply {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (h b : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) :
    densKernelEst K K₀ h b n X Y χ y ω =
      functionalKernelEst K h (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ ω := rfl

end Estimators

/-! ### 2. Small-Ball Probabilities, Conditional Versions, and Kernel Moments -/

section SmallBall

/-- Small-ball probability $L_\chi(t) = P(\|X_0 - \chi\| \le t)$ around $\chi \in E$. -/
noncomputable def smallBallProb {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (t : ℝ) : ℝ :=
  P.real {ω | ‖X₀ ω - χ‖ ≤ t}
/-- Unfolding lemma for `smallBallProb`. -/
lemma smallBallProb_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) :
    smallBallProb P X₀ χ = fun t ↦ P.real {ω | ‖X₀ ω - χ‖ ≤ t} := rfl
/-- Pointwise evaluation of `smallBallProb`. -/
@[simp, grind =] lemma smallBallProb_apply {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (t : ℝ) :
    smallBallProb P X₀ χ t = P.real {ω | ‖X₀ ω - χ‖ ≤ t} := rfl

/-- `smallBallProb` is everywhere nonnegative. -/
theorem smallBallProb_nonneg {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (t : ℝ) :
    0 ≤ smallBallProb P X₀ χ t := measureReal_nonneg

/-- Under a probability measure, `smallBallProb` is at most $1$. -/
theorem smallBallProb_le_one {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Ω → E) (χ : E) (t : ℝ) :
    smallBallProb P X₀ χ t ≤ 1 := measureReal_le_one

/-- For $t < 0$, `smallBallProb P X₀ χ t = 0`. -/
theorem smallBallProb_of_neg {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) {t : ℝ} (ht : t < 0) :
    smallBallProb P X₀ χ t = 0 := by
  have hemp : {ω : Ω | ‖X₀ ω - χ‖ ≤ t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ (norm_nonneg (X₀ ω - χ)).not_gt (hω.trans_lt ht)
  simp [smallBallProb_apply, hemp]

/-- On a finite measure space, `smallBallProb P X₀ χ` is monotone in the radius $t$. -/
theorem smallBallProb_mono {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → E) (χ : E) :
    Monotone (smallBallProb P X₀ χ) :=
  fun _ _ h₁₂ ↦ measureReal_mono (fun _ hω ↦ hω.trans h₁₂)

/-- On a finite measure space, `smallBallProb P X₀ χ` is Borel measurable. -/
theorem measurable_smallBallProb {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → E) (χ : E) :
    Measurable (smallBallProb P X₀ χ) :=
  (smallBallProb_mono P X₀ χ).measurable

/-- Identically distributed random elements have identical `smallBallProb`. -/
theorem IdentDistrib.smallBallProb_eq {E Ω₁ Ω₂ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → E} {X₂ : Ω₂ → E}
    (hid : IdentDistrib X₁ X₂ P₁ P₂) (χ : E) (t : ℝ) :
    smallBallProb P₁ X₁ χ t = smallBallProb P₂ X₂ χ t := by
  have hclosed : MeasurableSet {x : E | ‖x - χ‖ ≤ t} :=
    isClosed_le (continuous_sub_right χ).norm continuous_const |>.measurableSet
  change P₁.real (X₁ ⁻¹' {x : E | ‖x - χ‖ ≤ t}) = P₂.real (X₂ ⁻¹' {x : E | ‖x - χ‖ ≤ t})
  simp only [measureReal_def, hid.measure_mem_eq hclosed]

/-- Normalized small-ball ratio $\tau_{h,\chi}(s) = L_\chi(h s) / L_\chi(h)$ (guarded to $0$ when
$L_\chi(h) = 0$). -/
noncomputable def smallBallRatio {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h s : ℝ) : ℝ :=
  smallBallProb P X₀ χ (h * s) / smallBallProb P X₀ χ h
/-- Unfolding lemma for `smallBallRatio`. -/
lemma smallBallRatio_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h : ℝ) :
    smallBallRatio P X₀ χ h = fun s ↦ smallBallProb P X₀ χ (h * s) / smallBallProb P X₀ χ h := rfl
/-- Pointwise evaluation of `smallBallRatio`. -/
@[simp, grind =] lemma smallBallRatio_apply {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h s : ℝ) :
    smallBallRatio P X₀ χ h s = smallBallProb P X₀ χ (h * s) / smallBallProb P X₀ χ h := rfl

/-- `smallBallRatio` is everywhere nonnegative. -/
theorem smallBallRatio_nonneg {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h s : ℝ) :
    0 ≤ smallBallRatio P X₀ χ h s :=
  div_nonneg (smallBallProb_nonneg P X₀ χ (h * s)) (smallBallProb_nonneg P X₀ χ h)

/-- When $h \ge 0$ on a finite measure space, `smallBallRatio P X₀ χ h` is monotone in $s$. -/
theorem smallBallRatio_mono {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → E) (χ : E) {h : ℝ} (hh : 0 ≤ h) :
    Monotone (smallBallRatio P X₀ χ h) := fun _ _ h₁₂ ↦
  div_le_div_of_nonneg_right
    (smallBallProb_mono P X₀ χ (mul_le_mul_of_nonneg_left h₁₂ hh)) (smallBallProb_nonneg P X₀ χ h)

/-- For $h \ge 0$ and $s \le 1$ on a finite measure space, `smallBallRatio P X₀ χ h s ≤ 1`. -/
theorem smallBallRatio_le_one {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → E) (χ : E) {h s : ℝ} (hh : 0 ≤ h) (hs : s ≤ 1) :
    smallBallRatio P X₀ χ h s ≤ 1 := by
  rw [smallBallRatio_apply]
  rcases (smallBallProb_nonneg P X₀ χ h).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; exact smallBallProb_mono P X₀ χ (by nlinarith)

/-- At $s = 1$, `smallBallRatio P X₀ χ h 1 = 1` whenever `0 < smallBallProb P X₀ χ h`. -/
theorem smallBallRatio_one {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {χ : E} {h : ℝ} (hpos : 0 < smallBallProb P X₀ χ h) :
    smallBallRatio P X₀ χ h 1 = 1 := by
  rw [smallBallRatio_apply, mul_one, div_self hpos.ne']

/-- For $h \ge 0$ on a finite measure space, `smallBallRatio P X₀ χ h` is Borel measurable. -/
theorem measurable_smallBallRatio {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → E) (χ : E) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (smallBallRatio P X₀ χ h) :=
  (smallBallRatio_mono P X₀ χ hh).measurable

end SmallBall

section ConditionalVersions

/-- `IsCondMeanVersion P X₀ Z g` asserts that $Z \in L^1(P)$, $g : E \to \mathbb{R}$ is Borel
measurable, and $g \circ X_0$ is a version of $\mathbb{E}[Z \mid \sigma(X_0)]$ under $P$. -/
def IsCondMeanVersion {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (Z : Ω → ℝ) (g : E → ℝ) : Prop :=
  Integrable Z P ∧ Measurable g ∧ P[Z | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] (g ∘ X₀)
/-- Unfolding lemma for `IsCondMeanVersion`. -/
lemma isCondMeanVersion_def {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (Z : Ω → ℝ) (g : E → ℝ) :
    IsCondMeanVersion P X₀ Z g = (Integrable Z P ∧ Measurable g ∧
      P[Z | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] (g ∘ X₀)) := rfl
/-- Characterization of `IsCondMeanVersion`. -/
@[simp, grind =] lemma isCondMeanVersion_iff {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {Z : Ω → ℝ} {g : E → ℝ} :
    IsCondMeanVersion P X₀ Z g ↔ Integrable Z P ∧ Measurable g ∧
      P[Z | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] (g ∘ X₀) := Iff.rfl

/-- Under `IsCondMeanVersion P X₀ Z g`, `g ∘ X₀` is integrable. -/
theorem IsCondMeanVersion.integrable_comp {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {Z : Ω → ℝ} {g : E → ℝ}
    (h : IsCondMeanVersion P X₀ Z g) : Integrable (g ∘ X₀) P :=
  integrable_condExp.congr h.2.2

/-- Integrability of `ω ↦ Z ω * w (X₀ ω)` and `ω ↦ g (X₀ ω) * w (X₀ ω)` for bounded measurable
$w : E \to \mathbb{R}$. -/
theorem IsCondMeanVersion.integrable_mul_comp {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → E} {Z : Ω → ℝ}
    {g w : E → ℝ} (h : IsCondMeanVersion P X₀ Z g) (hX₀ : Measurable X₀) (hw : Measurable w)
    (hbdd : ∃ M, ∀ x, |w x| ≤ M) :
    Integrable (fun ω ↦ Z ω * w (X₀ ω)) P ∧ Integrable (fun ω ↦ g (X₀ ω) * w (X₀ ω)) P := by
  obtain ⟨M, hM⟩ := hbdd
  have hwX : AEStronglyMeasurable (fun ω ↦ w (X₀ ω)) P := (hw.comp hX₀).aestronglyMeasurable
  have hb : ∀ ω, |w (X₀ ω)| ≤ |M| := fun ω ↦ (hM (X₀ ω)).trans (le_abs_self M)
  refine ⟨(h.1.norm.mul_const |M|).mono' (h.1.aestronglyMeasurable.mul hwX) (.of_forall fun ω ↦ ?_),
    (h.integrable_comp.norm.mul_const |M|).mono'
      (h.integrable_comp.aestronglyMeasurable.mul hwX) (.of_forall fun ω ↦ ?_)⟩ <;>
    simp only [Real.norm_eq_abs, abs_mul, Function.comp_apply] <;>
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

/-- Tower pull-out identity for `IsCondMeanVersion`: for bounded measurable $w : E \to \mathbb{R}$,
$\int Z(\omega) w(X_0(\omega))\,\mathrm{d}P = \int g(X_0(\omega)) w(X_0(\omega))\,\mathrm{d}P$. -/
theorem IsCondMeanVersion.integral_mul_comp {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X₀ : Ω → E} {Z : Ω → ℝ}
    {g w : E → ℝ} (h : IsCondMeanVersion P X₀ Z g) (hX₀ : Measurable X₀) (hw : Measurable w)
    (hbdd : ∃ M, ∀ x, |w x| ≤ M) :
    ∫ ω, Z ω * w (X₀ ω) ∂P = ∫ ω, g (X₀ ω) * w (X₀ ω) ∂P := by
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have h_int := (h.integrable_mul_comp hX₀ hw hbdd).1
  have hw_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] (fun ω ↦ w (X₀ ω)) :=
    hw.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  rw [← integral_condExp hm (f := fun ω ↦ Z ω * w (X₀ ω))]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_aestronglyMeasurable_right hw_sm.aestronglyMeasurable h_int h.1,
    h.2.2] with ω h1 h2
  dsimp only [Pi.mul_apply, Function.comp_apply] at h1 h2 ⊢
  exact h1.trans (by rw [h2])

/-- Bridge from an additive regression model $Y_0 = r(X_0) + \varepsilon_0$ with
$\mathbb{E}[\varepsilon_0 \mid \sigma(X_0)] = 0$ a.e. to `IsCondMeanVersion P X₀ Y₀ r`. -/
theorem isCondMeanVersion_of_add_condExp_eq_zero {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X₀ : Ω → E} {Y₀ ε₀ : Ω → ℝ}
    {r : E → ℝ} (hX₀ : Measurable X₀) (hr : Measurable r) (hY₀_int : Integrable Y₀ P)
    (hε₀_int : Integrable ε₀ P) (hY₀ : ∀ ω, Y₀ ω = r (X₀ ω) + ε₀ ω)
    (hε₀_ce : P[ε₀ | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] 0) :
    IsCondMeanVersion P X₀ Y₀ r := by
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have hr_int : Integrable (r ∘ X₀) P :=
    (hY₀_int.sub hε₀_int).congr (.of_forall fun ω ↦ by simp [hY₀ ω])
  have hr_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] (r ∘ X₀) :=
    hr.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨hY₀_int, hr, ?_⟩
  rw [show Y₀ = (r ∘ X₀) + ε₀ from funext hY₀]
  have hr_ce : P[r ∘ X₀ | MeasurableSpace.comap X₀ inferInstance] = r ∘ X₀ :=
    condExp_of_stronglyMeasurable hm hr_sm hr_int
  filter_upwards [condExp_add hr_int hε₀_int (MeasurableSpace.comap X₀ inferInstance), hε₀_ce]
    with ω hadd h0
  simp only [Pi.add_apply, Pi.zero_apply] at hadd h0
  rw [hadd, hr_ce, h0, add_zero]

/-- Bridge from `ProbabilityTheory.condCDF` to `IsCondMeanVersion` for the indicator response
$\mathbf{1}_{(-\infty, y]} \circ Y_0$. -/
theorem isCondMeanVersion_condCDF {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (y : ℝ) :
    IsCondMeanVersion P X₀ ((Set.Iic y).indicator 1 ∘ Y₀)
      (fun x ↦ ProbabilityTheory.condCDF (P.map fun ω ↦ (X₀ ω, Y₀ ω)) x y) := by
  let ρ : Measure (E × ℝ) := P.map fun ω ↦ (X₀ ω, Y₀ ω)
  have hXY : Measurable fun ω ↦ (X₀ ω, Y₀ ω) := hX₀.prodMk hY₀
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map P (fun ω ↦ (X₀ ω, Y₀ ω))
  let F : E → ℝ := fun x ↦ ProbabilityTheory.condCDF ρ x y
  have hF_meas : Measurable F := ProbabilityTheory.measurable_condCDF ρ y
  let Z : Ω → ℝ := (Set.Iic y).indicator 1 ∘ Y₀
  have hZ_meas : Measurable Z := (measurable_const.indicator measurableSet_Iic).comp hY₀
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      simp only [Z, Function.comp_apply]; by_cases hy : Y₀ ω ∈ Set.Iic y <;> simp [hy])
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have hFX_int : Integrable (F ∘ X₀) P :=
    Integrable.of_bound (hF_meas.comp hX₀).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      change ‖ProbabilityTheory.condCDF ρ (X₀ ω) y‖ ≤ 1
      rw [Real.norm_of_nonneg (ProbabilityTheory.condCDF_nonneg ρ (X₀ ω) y)]
      exact ProbabilityTheory.condCDF_le_one ρ (X₀ ω) y)
  have hFX_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] (F ∘ X₀) :=
    hF_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hce : F ∘ X₀ =ᵐ[P] P[Z | MeasurableSpace.comap X₀ inferInstance] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int (fun s _ _ ↦ hFX_int.integrableOn)
      (fun s hs _ ↦ by
        rcases hs with ⟨A, hA, rfl⟩
        have hfst : ρ.fst = P.map X₀ := by rw [Measure.fst, Measure.map_map measurable_fst hXY]; rfl
        have h1 : ∫ ω in X₀ ⁻¹' A, (F ∘ X₀) ω ∂P = ρ.real (A ×ˢ Set.Iic y) := by
          change ∫ ω in X₀ ⁻¹' A, F (X₀ ω) ∂P = ρ.real (A ×ˢ Set.Iic y)
          rw [← setIntegral_map hA hF_meas.aestronglyMeasurable hX₀.aemeasurable, ← hfst]
          exact ProbabilityTheory.setIntegral_condCDF ρ y hA
        have h2 : ∫ ω in X₀ ⁻¹' A, Z ω ∂P = ρ.real (A ×ˢ Set.Iic y) := by
          have hpre : (fun ω ↦ (X₀ ω, Y₀ ω)) ⁻¹' (A ×ˢ Set.Iic y) =
              X₀ ⁻¹' A ∩ Y₀ ⁻¹' Set.Iic y := rfl
          rw [map_measureReal_apply hXY (hA.prod measurableSet_Iic), hpre]
          have hind : ∀ ω, (X₀ ⁻¹' A).indicator Z ω =
              (X₀ ⁻¹' A ∩ Y₀ ⁻¹' Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
            by_cases hωA : ω ∈ X₀ ⁻¹' A <;> by_cases hωY : Y₀ ω ∈ Set.Iic y <;>
              simp [Z, Set.mem_inter_iff, hωA, hωY]
          rw [← integral_indicator (hA.preimage hX₀), integral_congr_ae (.of_forall hind),
            integral_indicator ((hA.preimage hX₀).inter (measurableSet_Iic.preimage hY₀)),
            setIntegral_const, smul_eq_mul, mul_one]
        exact h1.trans h2.symm) hFX_sm.aestronglyMeasurable
  exact ⟨hZ_int, hF_meas, hce.symm⟩

/-- Bridge from `ProbabilityTheory.IsCondDensity` to `IsCondMeanVersion` for any Borel response
transform $\Phi \circ Y_0 \in L^1(P)$. -/
theorem isCondMeanVersion_of_isCondDensity {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {Y₀ : Ω → ℝ} {f : E → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hΦ : Measurable Φ)
    (hΦ_int : Integrable (Φ ∘ Y₀) P)
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u)) :
    IsCondMeanVersion P X₀ (Φ ∘ Y₀) (fun x ↦ ∫ u, Φ u * f x u) :=
  ⟨hΦ_int,
    (((hΦ.comp measurable_snd).mul hf_meas).stronglyMeasurable.integral_prod_right').measurable,
    hcd.condExp_comp_ae_eq hΦ hΦ_int⟩

/-- `IsCondRadialDiff P X₀ m χ φ` expresses the conditional radial difference relation
$\varphi(0) = 0$ and $\int (m(X_0) - m(\chi)) w(\|X_0 - \chi\| / h)\,\mathrm{d}P =
\int \varphi(\|X_0 - \chi\|) w(\|X_0 - \chi\| / h)\,\mathrm{d}P$ for all bounded Borel weights $w$
supported on $(-\infty, 1]$ and bandwidths $h > 0$. -/
def IsCondRadialDiff {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (m : E → ℝ) (χ : E) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ Measurable φ ∧
    ∀ w : ℝ → ℝ, Measurable w → (∃ M, ∀ t, |w t| ≤ M) → (∀ t, 1 < t → w t = 0) →
      ∀ h > 0, Integrable (fun ω ↦ (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h)) P ∧
        ∫ ω, (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h) ∂P =
          ∫ ω, φ (‖X₀ ω - χ‖) * w (‖X₀ ω - χ‖ / h) ∂P
/-- Unfolding lemma for `IsCondRadialDiff`. -/
lemma isCondRadialDiff_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (m : E → ℝ) (χ : E) (φ : ℝ → ℝ) :
    IsCondRadialDiff P X₀ m χ φ = (φ 0 = 0 ∧ Measurable φ ∧
      ∀ w : ℝ → ℝ, Measurable w → (∃ M, ∀ t, |w t| ≤ M) → (∀ t, 1 < t → w t = 0) →
        ∀ h > 0, Integrable (fun ω ↦ (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h)) P ∧
          ∫ ω, (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h) ∂P =
            ∫ ω, φ (‖X₀ ω - χ‖) * w (‖X₀ ω - χ‖ / h) ∂P) := rfl
/-- Characterization of `IsCondRadialDiff`. -/
@[simp, grind =] lemma isCondRadialDiff_iff {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {m : E → ℝ} {χ : E} {φ : ℝ → ℝ} :
    IsCondRadialDiff P X₀ m χ φ ↔ φ 0 = 0 ∧ Measurable φ ∧
      ∀ w : ℝ → ℝ, Measurable w → (∃ M, ∀ t, |w t| ≤ M) → (∀ t, 1 < t → w t = 0) →
        ∀ h > 0, Integrable (fun ω ↦ (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h)) P ∧
          ∫ ω, (m (X₀ ω) - m χ) * w (‖X₀ ω - χ‖ / h) ∂P =
            ∫ ω, φ (‖X₀ ω - χ‖) * w (‖X₀ ω - χ‖ / h) ∂P := Iff.rfl

/-- Any conditional expectation version $\mathbb{E}[m(X_0) - m(\chi) \mid \sigma(\|X_0 - \chi\|)]
=^{\mathrm{a.e.}} \varphi(\|X_0 - \chi\|)$ with $\varphi(0) = 0$ and measurable $\varphi$ satisfies
`IsCondRadialDiff` whenever $m(X_0) - m(\chi) \in L^1(P)$. -/
theorem isCondRadialDiff_of_condExp {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X₀ : Ω → E} {m : E → ℝ} {χ : E} {φ : ℝ → ℝ}
    (hX₀ : Measurable X₀) (hint : Integrable (fun ω ↦ m (X₀ ω) - m χ) P)
    (hφ0 : φ 0 = 0) (hφ_meas : Measurable φ)
    (hce : P[fun ω ↦ m (X₀ ω) - m χ |
      MeasurableSpace.comap (fun ω ↦ ‖X₀ ω - χ‖) inferInstance] =ᵐ[P] fun ω ↦ φ ‖X₀ ω - χ‖) :
    IsCondRadialDiff P X₀ m χ φ := by
  have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖) := (continuous_sub_right χ).norm.measurable.comp hX₀
  have hcm : IsCondMeanVersion P (fun ω ↦ ‖X₀ ω - χ‖) (fun ω ↦ m (X₀ ω) - m χ) φ :=
    ⟨hint, hφ_meas, hce⟩
  refine ⟨hφ0, hφ_meas, fun w hw ⟨M, hM⟩ _ h _ ↦ ?_⟩
  have hw_h : Measurable (fun t ↦ w (t / h)) := hw.comp (measurable_id.div_const h)
  have hb_h : ∃ M', ∀ t, |w (t / h)| ≤ M' := ⟨M, fun t ↦ hM (t / h)⟩
  exact ⟨(hcm.integrable_mul_comp hN hw_h hb_h).1, hcm.integral_mul_comp hN hw_h hb_h⟩

/-- `IsCondVarVersion P X₀ Z g D` bundles conditional mean version $g$, second-moment membership
$Z \in L^2(P)$, and conditional variance version $D(X_0) =^{\mathrm{a.e.}}
\mathbb{E}[(Z - g(X_0))^2 \mid \sigma(X_0)]$. -/
def IsCondVarVersion {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (Z : Ω → ℝ) (g D : E → ℝ) : Prop :=
  IsCondMeanVersion P X₀ Z g ∧ MemLp Z 2 P ∧
    IsCondMeanVersion P X₀ (fun ω ↦ (Z ω - g (X₀ ω)) ^ 2) D
/-- Unfolding lemma for `IsCondVarVersion`. -/
lemma isCondVarVersion_def {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (Z : Ω → ℝ) (g D : E → ℝ) :
    IsCondVarVersion P X₀ Z g D = (IsCondMeanVersion P X₀ Z g ∧ MemLp Z 2 P ∧
      IsCondMeanVersion P X₀ (fun ω ↦ (Z ω - g (X₀ ω)) ^ 2) D) := rfl
/-- Characterization of `IsCondVarVersion`. -/
@[simp, grind =] lemma isCondVarVersion_iff {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {Z : Ω → ℝ} {g D : E → ℝ} :
    IsCondVarVersion P X₀ Z g D ↔ IsCondMeanVersion P X₀ Z g ∧ MemLp Z 2 P ∧
      IsCondMeanVersion P X₀ (fun ω ↦ (Z ω - g (X₀ ω)) ^ 2) D := Iff.rfl

/-- Conditional variance pull-out identity under `IsCondVarVersion`. -/
theorem IsCondVarVersion.integral_sub_sq_mul_comp {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → E} {Z : Ω → ℝ}
    {g D w : E → ℝ} (h : IsCondVarVersion P X₀ Z g D) (hX₀ : Measurable X₀)
    (hw : Measurable w) (hbdd : ∃ M, ∀ x, |w x| ≤ M) :
    ∫ ω, (Z ω - g (X₀ ω)) ^ 2 * w (X₀ ω) ∂P = ∫ ω, D (X₀ ω) * w (X₀ ω) ∂P :=
  h.2.2.integral_mul_comp hX₀ hw hbdd

end ConditionalVersions

/-! ### 3. Kernels, Bandwidth Small-Ball Condition, and Moment Constants -/

section KernelsAndMoments

/-- One-sided decreasing smoothing kernel on $[0, 1]$ with $K(1) > 0$, continuity on $[0, 1]$, and
right/interior derivative on $[0, 1)$ bounded strictly away from $0$ and $-\infty$. -/
def IsOneSidedKernel (K : ℝ → ℝ) : Prop :=
  (∀ t, t ∉ Set.Icc (0 : ℝ) 1 → K t = 0) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K t) ∧
    0 < K 1 ∧ ContinuousOn K (Set.Icc 0 1) ∧
    ∃ C₁ C₂ : ℝ, C₂ < 0 ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt K (derivWithin K (Set.Ico 0 1) t) (Set.Ico 0 1) t ∧
        C₁ < derivWithin K (Set.Ico 0 1) t ∧ derivWithin K (Set.Ico 0 1) t < C₂
/-- Unfolding lemma for `IsOneSidedKernel`. -/
lemma isOneSidedKernel_def (K : ℝ → ℝ) :
    IsOneSidedKernel K = ((∀ t, t ∉ Set.Icc (0 : ℝ) 1 → K t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K t) ∧ 0 < K 1 ∧ ContinuousOn K (Set.Icc 0 1) ∧
      ∃ C₁ C₂ : ℝ, C₂ < 0 ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt K (derivWithin K (Set.Ico 0 1) t) (Set.Ico 0 1) t ∧
          C₁ < derivWithin K (Set.Ico 0 1) t ∧ derivWithin K (Set.Ico 0 1) t < C₂) := rfl
/-- Characterization of `IsOneSidedKernel`. -/
@[simp, grind =] lemma isOneSidedKernel_iff {K : ℝ → ℝ} :
    IsOneSidedKernel K ↔ (∀ t, t ∉ Set.Icc (0 : ℝ) 1 → K t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K t) ∧ 0 < K 1 ∧ ContinuousOn K (Set.Icc 0 1) ∧
      ∃ C₁ C₂ : ℝ, C₂ < 0 ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt K (derivWithin K (Set.Ico 0 1) t) (Set.Ico 0 1) t ∧
          C₁ < derivWithin K (Set.Ico 0 1) t ∧ derivWithin K (Set.Ico 0 1) t < C₂ := Iff.rfl

/-- Every `IsOneSidedKernel` is globally nonnegative on $\mathbb{R}$. -/
theorem IsOneSidedKernel.nonneg {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (t : ℝ) : 0 ≤ K t := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact hK.2.1 t ht
  · rw [hK.1 t ht]

/-- On $(0, 1)$, `IsOneSidedKernel K` is differentiable with `HasDerivAt K (deriv K t) t`. -/
theorem IsOneSidedKernel.hasDerivAt_Ioo {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt K (deriv K t) t := by
  obtain ⟨_, _, _, hd⟩ := hK.2.2.2.2
  have h1 := (hd t ⟨ht.1.le, ht.2⟩).1.hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  rwa [h1.deriv]

private lemma IsOneSidedKernel.deriv_eq_derivWithin_Ioo {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv K t = derivWithin K (Set.Ico 0 1) t := by
  obtain ⟨_, _, _, hd⟩ := hK.2.2.2.2
  exact ((hd t ⟨ht.1.le, ht.2⟩).1.hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv

/-- Any `IsOneSidedKernel` is antitone on $[0, 1]$. -/
theorem IsOneSidedKernel.antitoneOn_Icc {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    AntitoneOn K (Set.Icc 0 1) := by
  obtain ⟨_, C₂, hC₂, hd⟩ := hK.2.2.2.2
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hK.2.2.2.1 ?_ fun t ht ↦ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hK.hasDerivAt_Ioo ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht; rw [hK.deriv_eq_derivWithin_Ioo ht]
    exact ((hd t ⟨ht.1.le, ht.2⟩).2.2.trans hC₂).le

/-- Any `IsOneSidedKernel` is antitone on $[0, \infty)$. -/
theorem IsOneSidedKernel.antitoneOn_Ici {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    AntitoneOn K (Set.Ici 0) := by
  intro a ha b hb hab
  by_cases hb1 : b ≤ 1
  · exact hK.antitoneOn_Icc ⟨ha, hab.trans hb1⟩ ⟨hb, hb1⟩ hab
  · rw [hK.1 b fun h ↦ hb1 h.2]; exact hK.nonneg a

/-- On $[0, 1]$, any `IsOneSidedKernel` satisfies $K(1) \le K(t) \le K(0)$. -/
theorem IsOneSidedKernel.bounds_on_Icc {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : K 1 ≤ K t ∧ K t ≤ K 0 :=
  ⟨hK.antitoneOn_Icc ht ⟨zero_le_one, le_rfl⟩ ht.2,
    hK.antitoneOn_Icc ⟨le_rfl, zero_le_one⟩ ht ht.1⟩

/-- For any `IsOneSidedKernel`, $0 < K(0)$. -/
theorem IsOneSidedKernel.pos_zero {K : ℝ → ℝ} (hK : IsOneSidedKernel K) : 0 < K 0 :=
  hK.2.2.1.trans_le (hK.bounds_on_Icc ⟨le_rfl, zero_le_one⟩).1

/-- Global upper bound $K(t) \le K(0)$ for any `IsOneSidedKernel`. -/
theorem IsOneSidedKernel.le_zero {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (t : ℝ) : K t ≤ K 0 := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (hK.bounds_on_Icc ht).2
  · rw [hK.1 t ht]; exact hK.pos_zero.le

/-- Every `IsOneSidedKernel` is Borel measurable on $\mathbb{R}$. -/
theorem IsOneSidedKernel.measurable {K : ℝ → ℝ} (hK : IsOneSidedKernel K) : Measurable K := by
  have hclamp : Continuous (fun s : ℝ ↦ max (0 : ℝ) (min 1 s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcont : Continuous (fun s : ℝ ↦ K (max 0 (min 1 s))) :=
    hK.2.2.2.1.comp_continuous hclamp
      fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : K = (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ K (max 0 (min 1 s))) := by
    ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, min_eq_right ht.2, max_eq_right ht.1]
    · rw [Set.indicator_of_notMem ht, hK.1 t ht]
  rw [heq]; exact hcont.measurable.indicator measurableSet_Icc

/-- On $(0, 1)$, the derivative of `IsOneSidedKernel K` is uniformly bounded in absolute value. -/
theorem IsOneSidedKernel.deriv_bdd_Ioo {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    ∃ B ≥ 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv K t| ≤ B := by
  obtain ⟨C₁, C₂, _, hd⟩ := hK.2.2.2.2
  refine ⟨max |C₁| |C₂|, (abs_nonneg C₁).trans (le_max_left _ _), fun t ht ↦ ?_⟩
  rw [hK.deriv_eq_derivWithin_Ioo ht, abs_le]
  have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  exact ⟨(neg_le_neg (le_max_left |C₁| |C₂|)).trans ((neg_abs_le C₁).trans (hd t ht').2.1.le),
    (hd t ht').2.2.le.trans ((le_abs_self C₂).trans (le_max_right |C₁| |C₂|))⟩

/-- Every `IsOneSidedKernel` is Lipschitz on $[0, 1]$. -/
theorem IsOneSidedKernel.lipschitzOnWith {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    ∃ L : ℝ≥0, LipschitzOnWith L K (Set.Icc 0 1) := by
  obtain ⟨M, hM, hB⟩ := hK.deriv_bdd_Ioo
  refine ⟨⟨M, hM⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm (K x), dist_comm x]; exact this y hy x hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope K (deriv K) hlt
    (hK.2.2.2.1.mono (Set.Icc_subset_Icc hx.1 hy.2))
    (fun t ht ↦ hK.hasDerivAt_Ioo ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
  have hbd : |deriv K c| ≤ M := hB c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
  have hsub : 0 < y - x := sub_pos.mpr hlt
  have heq : K y - K x = deriv K c * (y - x) := (eq_div_iff hsub.ne').mp hslope |>.symm
  simp only [Real.dist_eq]; change |K x - K y| ≤ M * |x - y|
  rw [show |K x - K y| = |K y - K x| from abs_sub_comm _ _,
    show |x - y| = y - x by rw [abs_sub_comm, abs_of_pos hsub], heq, abs_mul, abs_of_pos hsub]
  exact mul_le_mul_of_nonneg_right hbd hsub.le

/-- `deriv K` is Lebesgue integrable on $[0, 1]$ for any `IsOneSidedKernel K`. -/
theorem IsOneSidedKernel.integrableOn_deriv_Icc {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    IntegrableOn (deriv K) (Set.Icc 0 1) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  obtain ⟨B, _, hB⟩ := hK.deriv_bdd_Ioo
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B))
    (measurable_deriv K).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa [Real.norm_eq_abs] using hB t ht

/-- Fundamental theorem of calculus for `IsOneSidedKernel` on $[u, 1]$:
$K(u) = K(1) - \int_u^1 K'(s)\,\mathrm{d}s$. -/
theorem IsOneSidedKernel.eq_sub_intervalIntegral_deriv {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    K u = K 1 - ∫ s in u..1, deriv K s := by
  have hint : IntervalIntegrable (deriv K) volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).mpr
      (hK.integrableOn_deriv_Icc.mono_set (Set.Icc_subset_Icc hu.1 le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    (hK.2.2.2.1.mono (Set.Icc_subset_Icc hu.1 le_rfl))
    (fun s hs ↦ hK.hasDerivAt_Ioo ⟨hu.1.trans_lt hs.1, hs.2⟩) hint
  linarith

/-- Fundamental theorem of calculus for $s \mapsto s K(s)$ on $[u, 1]$:
$u K(u) = K(1) - \int_u^1 (K(s) + s K'(s))\,\mathrm{d}s$. -/
theorem IsOneSidedKernel.mul_eq_sub_intervalIntegral {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u * K u = K 1 - ∫ s in u..1, (K s + s * deriv K s) := by
  have hsderiv : IntegrableOn (fun s ↦ s * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      (measurable_id.mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) hs.2
  have hint : IntervalIntegrable (fun s ↦ K s + s * deriv K s) volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).mpr
      ((hK.2.2.2.1.integrableOn_Icc.add hsderiv).mono_set (Set.Icc_subset_Icc hu.1 le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ s * K s) hu.2
    (continuousOn_id.mul (hK.2.2.2.1.mono (Set.Icc_subset_Icc hu.1 le_rfl)))
    (fun s hs ↦ ((hasDerivAt_id s).mul
      (hK.hasDerivAt_Ioo ⟨hu.1.trans_lt hs.1, hs.2⟩)).congr_deriv (by simp [one_mul])) hint
  linarith

/-- Fundamental theorem of calculus for $s \mapsto s^2 K(s)$ on $[u, 1]$:
$u^2 K(u) = K(1) - \int_u^1 (s^2 K'(s) + 2 s K(s))\,\mathrm{d}s$. -/
theorem IsOneSidedKernel.sq_mul_eq_sub_intervalIntegral {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 2 * K u = K 1 - ∫ s in u..1, (s ^ 2 * deriv K s + 2 * s * K s) := by
  have h1 : IntegrableOn (fun s ↦ s ^ 2 * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      ((measurable_id.pow_const 2).mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) (by nlinarith [hs.1, hs.2])
  have h2 : IntegrableOn (fun s ↦ 2 * s * K s) (Set.Icc 0 1) volume :=
    ((continuousOn_const.mul continuousOn_id).mul hK.2.2.2.1).integrableOn_Icc
  have hint : IntervalIntegrable (fun s ↦ s ^ 2 * deriv K s + 2 * s * K s) volume u 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).mpr
      ((h1.add h2).mono_set (Set.Icc_subset_Icc hu.1 le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s ↦ s ^ 2 * K s) hu.2
    ((continuousOn_id.pow 2).mul (hK.2.2.2.1.mono (Set.Icc_subset_Icc hu.1 le_rfl)))
    (fun s hs ↦ by
      have hd : HasDerivAt (fun x ↦ x ^ 2 * K x)
          ((2 * s ^ 1 * 1) * K s + s ^ 2 * deriv K s) s :=
        ((hasDerivAt_id s).pow 2).mul (hK.hasDerivAt_Ioo ⟨hu.1.trans_lt hs.1, hs.2⟩)
      exact hd.congr_deriv (by ring)) hint
  linarith

/-- Product-rule FTC identity for $s \mapsto K(s) K(s r)$ on $[t, u]$ when $r > 0$, $u \le 1$,
and $u r \le 1$. -/
theorem IsOneSidedKernel.mul_comp_eq_sub_intervalIntegral {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {r u t : ℝ} (hr : 0 < r) (hu1 : u ≤ 1) (hur : u * r ≤ 1) (ht : t ∈ Set.Icc 0 u) :
    K t * K (t * r) =
      K u * K (u * r) - ∫ s in t..u, (deriv K s * K (s * r) + r * K s * deriv K (s * r)) := by
  obtain ⟨B, hB0, hB⟩ := hK.deriv_bdd_Ioo
  have h_int : IntegrableOn (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r))
      (Set.Icc 0 u) volume := by
    by_cases hu0 : u < 0
    · simp [Set.Icc_eq_empty_of_lt hu0]
    have hmeas : Measurable (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r)) :=
      ((measurable_deriv K).mul (hK.measurable.comp (measurable_id.mul_const r))).add
        ((measurable_const.mul hK.measurable).mul
          ((measurable_deriv K).comp (measurable_id.mul_const r)))
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 + r) * K 0 * B))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hu1⟩
    have hsr_Ioo : s * r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hs.1 hr, (mul_lt_mul_of_pos_right hs.2 hr).trans_le hur⟩
    rw [Real.norm_eq_abs]
    calc |deriv K s * K (s * r) + r * K s * deriv K (s * r)|
        ≤ |deriv K s| * K (s * r) + r * K s * |deriv K (s * r)| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          · rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (hK.nonneg _)]
      _ ≤ B * K 0 + r * K 0 * B := add_le_add
          (mul_le_mul (hB s hs_Ioo) (hK.le_zero _) (hK.nonneg _) hB0)
          (mul_le_mul (mul_le_mul_of_nonneg_left (hK.le_zero _) hr.le) (hB _ hsr_Ioo)
            (abs_nonneg _) (mul_nonneg hr.le hK.pos_zero.le))
      _ = (1 + r) * K 0 * B := by ring
  have hint : IntervalIntegrable (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r))
      volume t u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (h_int.mono_set (Set.Icc_subset_Icc ht.1 le_rfl))
  have hcont : ContinuousOn (fun s ↦ K s * K (s * r)) (Set.Icc t u) :=
    (hK.2.2.2.1.mono (Set.Icc_subset_Icc ht.1 hu1)).mul
      (hK.2.2.2.1.comp (continuousOn_id.mul continuousOn_const) fun s hs ↦
        ⟨mul_nonneg (ht.1.trans hs.1) hr.le, (mul_le_mul_of_nonneg_right hs.2 hr.le).trans hur⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s ↦ K s * K (s * r)) ht.2 hcont
    (fun s hs ↦ by
      have hd1 := hK.hasDerivAt_Ioo ⟨ht.1.trans_lt hs.1, hs.2.trans_le hu1⟩
      have hd_lin : HasDerivAt (fun x ↦ x * r) r s := by
        simpa [one_mul] using (hasDerivAt_id s).mul_const r
      have hd2 : HasDerivAt (fun x ↦ K (x * r)) (deriv K (s * r) * r) s :=
        HasDerivAt.comp s (hK.hasDerivAt_Ioo ⟨mul_pos (ht.1.trans_lt hs.1) hr,
          (mul_lt_mul_of_pos_right hs.2 hr).trans_le hur⟩) hd_lin
      exact (hd1.mul hd2).congr_deriv (by ring)) hint
  linarith

/-- Non-vacuity witness for `IsOneSidedKernel`: $K(t) = (2 - t) \mathbf{1}_{[0, 1]}(t)$. -/
theorem exists_isOneSidedKernel : ∃ K : ℝ → ℝ, IsOneSidedKernel K := by
  let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 2 - t else 0
  refine ⟨K, fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    fun t ht ↦ by dsimp [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; linarith [ht.2],
    by norm_num [K], (continuousOn_const.sub continuousOn_id).congr
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    -2, -1 / 2, by norm_num, fun t ht ↦ ?_⟩
  have h_eq : Set.EqOn K (fun s ↦ 2 - s) (Set.Ico 0 1) :=
    fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1, hs.2.le⟩ h
  have hd : HasDerivWithinAt K (-1) (Set.Ico 0 1) t := by
    simpa using (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt
      (s := Set.Ico 0 1)).congr h_eq (h_eq ht)
  rw [hd.derivWithin (uniqueDiffOn_Ico 0 1 t ht)]
  exact ⟨hd, by norm_num, by norm_num⟩

/-- Symmetric, nonnegative, unit-mass, Lipschitz smoothing kernel supported on $[-1, 1]$. -/
def IsSecondOrderSymmKernel (K₀ : ℝ → ℝ) : Prop :=
  (∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → K₀ t = 0) ∧ (∀ t, 0 ≤ K₀ t) ∧ (∀ t, K₀ (-t) = K₀ t) ∧
    ∫ t in Set.Icc (-1 : ℝ) 1, K₀ t = 1 ∧ ∃ L : ℝ≥0, LipschitzOnWith L K₀ (Set.Icc (-1) 1)
/-- Unfolding lemma for `IsSecondOrderSymmKernel`. -/
lemma isSecondOrderSymmKernel_def (K₀ : ℝ → ℝ) :
    IsSecondOrderSymmKernel K₀ = ((∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → K₀ t = 0) ∧
      (∀ t, 0 ≤ K₀ t) ∧ (∀ t, K₀ (-t) = K₀ t) ∧
      ∫ t in Set.Icc (-1 : ℝ) 1, K₀ t = 1 ∧
      ∃ L : ℝ≥0, LipschitzOnWith L K₀ (Set.Icc (-1) 1)) := rfl
/-- Characterization of `IsSecondOrderSymmKernel`. -/
@[simp, grind =] lemma isSecondOrderSymmKernel_iff {K₀ : ℝ → ℝ} :
    IsSecondOrderSymmKernel K₀ ↔ (∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → K₀ t = 0) ∧
      (∀ t, 0 ≤ K₀ t) ∧ (∀ t, K₀ (-t) = K₀ t) ∧
      ∫ t in Set.Icc (-1 : ℝ) 1, K₀ t = 1 ∧
      ∃ L : ℝ≥0, LipschitzOnWith L K₀ (Set.Icc (-1) 1) := Iff.rfl

/-- Every `IsSecondOrderSymmKernel` is Borel measurable on $\mathbb{R}$. -/
theorem IsSecondOrderSymmKernel.measurable {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀) :
    Measurable K₀ := by
  obtain ⟨L, hL⟩ := hK₀.2.2.2.2
  have hclamp : Continuous (fun s : ℝ ↦ max (-1 : ℝ) (min 1 s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcont : Continuous (fun s : ℝ ↦ K₀ (max (-1) (min 1 s))) :=
    hL.continuousOn.comp_continuous hclamp
      fun s ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have heq : K₀ = (Set.Icc (-1 : ℝ) 1).indicator (fun s ↦ K₀ (max (-1) (min 1 s))) := by
    ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, min_eq_right ht.2, max_eq_right ht.1]
    · rw [Set.indicator_of_notMem ht, hK₀.1 t ht]
  rw [heq]; exact hcont.measurable.indicator measurableSet_Icc

/-- Every `IsSecondOrderSymmKernel` is globally bounded on $\mathbb{R}$. -/
theorem IsSecondOrderSymmKernel.exists_le {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀) :
    ∃ M ≥ 0, ∀ t, K₀ t ≤ M := by
  obtain ⟨L, hL⟩ := hK₀.2.2.2.2
  refine ⟨K₀ 0 + L, add_nonneg (hK₀.2.1 0) L.2, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · have hd := hL.dist_le_mul t ht 0 ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 : K₀ t - K₀ 0 ≤ L * 1 := (le_abs_self _).trans
      (hd.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) L.2))
    linarith
  · rw [hK₀.1 t ht]; exact add_nonneg (hK₀.2.1 0) L.2

/-- Every `IsSecondOrderSymmKernel` is Lebesgue integrable on $\mathbb{R}$. -/
theorem IsSecondOrderSymmKernel.integrable {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀) :
    Integrable K₀ volume := by
  obtain ⟨M, _, hM⟩ := hK₀.exists_le
  have heq : K₀ = (Set.Icc (-1 : ℝ) 1).indicator K₀ := by
    ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht, hK₀.1 t]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M))
    hK₀.measurable.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (hK₀.2.1 t)]; exact hM t

/-- For any `IsSecondOrderSymmKernel`, $\int_{\mathbb{R}} K_0(t)\,\mathrm{d}t = 1$. -/
theorem IsSecondOrderSymmKernel.integral_eq_one {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀) :
    ∫ t, K₀ t = 1 := by
  have heq : K₀ = (Set.Icc (-1 : ℝ) 1).indicator K₀ := by
    ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht, hK₀.1 t]
  nth_rw 1 [heq]; rw [integral_indicator measurableSet_Icc]; exact hK₀.2.2.2.1

/-- Every polynomial moment $t \mapsto t^k K_0(t)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem IsSecondOrderSymmKernel.integrable_pow_mul {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) (k : ℕ) :
    Integrable (fun t ↦ t ^ k * K₀ t) volume := by
  refine hK₀.integrable.mono' ((measurable_id.pow_const k).mul hK₀.measurable).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hK₀.2.1 t)]
    exact mul_le_of_le_one_left (hK₀.2.1 t) (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  · simp [hK₀.1 t ht]

/-- Set integral on $[-1, 1]$ equals full integral on $\mathbb{R}$ for $t^k K_0(t)$. -/
theorem IsSecondOrderSymmKernel.setIntegral_pow_mul_eq {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) (k : ℕ) :
    ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k * K₀ t = ∫ t, t ^ k * K₀ t := by
  rw [← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (.of_forall fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht, hK₀.1 t])

/-- Vanishing first moment $\int_{\mathbb{R}} t K_0(t)\,\mathrm{d}t = 0$. -/
theorem IsSecondOrderSymmKernel.integral_mul_eq_zero {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) : ∫ t, t * K₀ t = 0 := by
  have hneg : ∫ t, t * K₀ t = -(∫ t, t * K₀ t) := by
    nth_rw 1 [← integral_neg_eq_self (fun t ↦ t * K₀ t) volume]; rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hK₀.2.2.1 t]; ring)
  linarith

/-- Vanishing first moment on $[-1, 1]$: $\int_{-1}^1 t K_0(t)\,\mathrm{d}t = 0$. -/
theorem IsSecondOrderSymmKernel.setIntegral_mul_eq_zero {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) : ∫ t in Set.Icc (-1 : ℝ) 1, t * K₀ t = 0 := by
  have h1 := hK₀.setIntegral_pow_mul_eq 1; simp only [pow_one] at h1
  exact h1.trans hK₀.integral_mul_eq_zero

/-- Vanishing third moment $\int_{\mathbb{R}} t^3 K_0(t)\,\mathrm{d}t = 0$. -/
theorem IsSecondOrderSymmKernel.integral_cube_mul_eq_zero {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) : ∫ t, t ^ 3 * K₀ t = 0 := by
  have hneg : ∫ t, t ^ 3 * K₀ t = -(∫ t, t ^ 3 * K₀ t) := by
    nth_rw 1 [← integral_neg_eq_self (fun t ↦ t ^ 3 * K₀ t) volume]; rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hK₀.2.2.1 t]; ring)
  linarith

/-- Vanishing third moment on $[-1, 1]$: $\int_{-1}^1 t^3 K_0(t)\,\mathrm{d}t = 0$. -/
theorem IsSecondOrderSymmKernel.setIntegral_cube_mul_eq_zero {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) : ∫ t in Set.Icc (-1 : ℝ) 1, t ^ 3 * K₀ t = 0 :=
  (hK₀.setIntegral_pow_mul_eq 3).trans hK₀.integral_cube_mul_eq_zero

/-- Square-integrability $\int_{\mathbb{R}} K_0(t)^2\,\mathrm{d}t < \infty$. -/
theorem IsSecondOrderSymmKernel.integrable_sq {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀) :
    Integrable (fun t ↦ K₀ t ^ 2) volume := by
  obtain ⟨M, _, hM⟩ := hK₀.exists_le
  refine (hK₀.integrable.const_mul M).mono'
    (hK₀.measurable.pow_const 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM t) (hK₀.2.1 t)

/-- Non-vacuity witness for `IsSecondOrderSymmKernel`: uniform kernel
$K_0(t) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(t)$. -/
theorem exists_isSecondOrderSymmKernel : ∃ K₀ : ℝ → ℝ, IsSecondOrderSymmKernel K₀ := by
  let K₀ : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0
  refine ⟨K₀, fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    fun t ↦ by dsimp [K₀]; split_ifs <;> norm_num,
    fun t ↦ ?_, ?_, 0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · have hiff : -t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · dsimp [K₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ht) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · dsimp [K₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) ht,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  · have heq : Set.EqOn K₀ (fun _ ↦ (1 / 2 : ℝ)) (Set.Icc (-1) 1) :=
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, Real.volume_real_Icc_of_le
      (by norm_num)]; norm_num
  · dsimp [K₀]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; simp

/-- Bandwidth and small-ball sample growth condition: $h_n > 0$, $h_n \to 0$, $L_\chi(0) = 0$,
and $n L_\chi(h_n) \to \infty$. -/
def BandwidthSmallBallCond {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h : ℕ → ℝ) : Prop :=
  (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ smallBallProb P X₀ χ 0 = 0 ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * smallBallProb P X₀ χ (h n)) atTop atTop
/-- Unfolding lemma for `BandwidthSmallBallCond`. -/
lemma bandwidthSmallBallCond_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (χ : E) (h : ℕ → ℝ) :
    BandwidthSmallBallCond P X₀ χ h = ((∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      smallBallProb P X₀ χ 0 = 0 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * smallBallProb P X₀ χ (h n)) atTop atTop) := rfl
/-- Characterization of `BandwidthSmallBallCond`. -/
@[simp, grind =] lemma bandwidthSmallBallCond_iff {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → E} {χ : E} {h : ℕ → ℝ} :
    BandwidthSmallBallCond P X₀ χ h ↔ (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      smallBallProb P X₀ χ 0 = 0 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * smallBallProb P X₀ χ (h n)) atTop atTop := Iff.rfl

/-- Under `BandwidthSmallBallCond`, eventually $0 < L_\chi(h_n)$ and $1 \le n$. -/
theorem BandwidthSmallBallCond.eventually_smallBallProb_pos {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → E} {χ : E} {h : ℕ → ℝ}
    (hb : BandwidthSmallBallCond P X₀ χ h) :
    ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < smallBallProb P X₀ χ (h n) := by
  filter_upwards [tendsto_atTop.mp hb.2.2.2 1] with n hn
  have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hn; linarith
  have hp : 0 < smallBallProb P X₀ χ (h n) := by
    rcases (smallBallProb_nonneg P X₀ χ (h n)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hn; norm_num at hn
    · exact hpos
  exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, hp⟩

/-- Limiting first-order small-ball kernel moment
$M_{0,\chi} = K(1) - \int_0^1 (K(s) + s K'(s)) \tau_0(s)\,\mathrm{d}s$. -/
noncomputable def kernelMomentZero (K τ₀ : ℝ → ℝ) : ℝ :=
  K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (K s + s * deriv K s) * τ₀ s
/-- Unfolding lemma for `kernelMomentZero`. -/
lemma kernelMomentZero_def (K : ℝ → ℝ) :
    kernelMomentZero K = fun τ₀ ↦ K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (K s + s * deriv K s) * τ₀ s :=
  rfl
/-- Pointwise evaluation of `kernelMomentZero`. -/
@[simp, grind =] lemma kernelMomentZero_apply (K τ₀ : ℝ → ℝ) :
    kernelMomentZero K τ₀ = K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (K s + s * deriv K s) * τ₀ s := rfl

/-- Limiting zeroth-order small-ball kernel moment
$M_{1,\chi} = K(1) - \int_0^1 K'(s) \tau_0(s)\,\mathrm{d}s$. -/
noncomputable def kernelMomentOne (K τ₀ : ℝ → ℝ) : ℝ :=
  K 1 - ∫ s in Set.Icc (0 : ℝ) 1, deriv K s * τ₀ s
/-- Unfolding lemma for `kernelMomentOne`. -/
lemma kernelMomentOne_def (K : ℝ → ℝ) :
    kernelMomentOne K = fun τ₀ ↦ K 1 - ∫ s in Set.Icc (0 : ℝ) 1, deriv K s * τ₀ s := rfl
/-- Pointwise evaluation of `kernelMomentOne`. -/
@[simp, grind =] lemma kernelMomentOne_apply (K τ₀ : ℝ → ℝ) :
    kernelMomentOne K τ₀ = K 1 - ∫ s in Set.Icc (0 : ℝ) 1, deriv K s * τ₀ s := rfl

/-- When `IsOneSidedKernel K` and $\tau_0 \ge 0$ on $[0, 1]$, $K(1) \le M_{1,\chi}$. -/
theorem le_kernelMomentOne {K τ₀ : ℝ → ℝ} (hK : IsOneSidedKernel K)
    (hτ₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s) :
    K 1 ≤ kernelMomentOne K τ₀ := by
  rw [kernelMomentOne_apply]
  suffices hle : ∫ s in Set.Icc (0 : ℝ) 1, deriv K s * τ₀ s ≤ 0 by linarith
  by_cases hint : IntegrableOn (fun s ↦ deriv K s * τ₀ s) (Set.Icc 0 1) volume
  · obtain ⟨_, C₂, hC₂, hd⟩ := hK.2.2.2.2
    have hnull : volume ({0, 1} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton 0) (measure_singleton 1)
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ -(deriv K s * τ₀ s) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs01 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (fun h ↦ hs01 (by simp [← h])),
          lt_of_le_of_ne hs.2 (fun h ↦ hs01 (by simp [h]))⟩
      rw [hK.deriv_eq_derivWithin_Ioo hs_Ioo]
      have hneg : derivWithin K (Set.Ico 0 1) s ≤ 0 :=
        ((hd s ⟨hs_Ioo.1.le, hs_Ioo.2⟩).2.2.trans hC₂).le
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg (hτ₀ s hs)]
    have hnn := integral_nonneg_of_ae hae; rw [integral_neg] at hnn; linarith
  · rw [IntegrableOn] at hint; rw [integral_undef hint]

/-- Strict positivity $0 < M_{1,\chi}$ when `IsOneSidedKernel K` and $\tau_0 \ge 0$ on $[0, 1]$. -/
theorem kernelMomentOne_pos {K τ₀ : ℝ → ℝ} (hK : IsOneSidedKernel K)
    (hτ₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s) : 0 < kernelMomentOne K τ₀ :=
  hK.2.2.1.trans_le (le_kernelMomentOne hK hτ₀)

/-- Limiting second-order small-ball kernel moment
$M_{3,\chi}^{\mathrm{corr}} = K(1) - \int_0^1 (s^2 K'(s) + 2 s K(s)) \tau_0(s)\,\mathrm{d}s$. -/
noncomputable def kernelMomentThree (K τ₀ : ℝ → ℝ) : ℝ :=
  K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv K s + 2 * s * K s) * τ₀ s
/-- Unfolding lemma for `kernelMomentThree`. -/
lemma kernelMomentThree_def (K : ℝ → ℝ) :
    kernelMomentThree K =
      fun τ₀ ↦ K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv K s + 2 * s * K s) * τ₀ s := rfl
/-- Pointwise evaluation of `kernelMomentThree`. -/
@[simp, grind =] lemma kernelMomentThree_apply (K τ₀ : ℝ → ℝ) :
    kernelMomentThree K τ₀ =
      K 1 - ∫ s in Set.Icc (0 : ℝ) 1, (s ^ 2 * deriv K s + 2 * s * K s) * τ₀ s := rfl

/-- Limiting cross-bandwidth small-ball kernel moment $M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$ for
bandwidth multipliers $c_1, c_2$. -/
noncomputable def kernelCrossMomentTwo (K τ₀ : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  let r := c₂ / c₁
  let u := min 1 (c₁ / c₂)
  K u * K (u * r) * τ₀ u -
    ∫ s in Set.Icc (0 : ℝ) u, (deriv K s * K (s * r) + r * K s * deriv K (s * r)) * τ₀ s
/-- Unfolding lemma for `kernelCrossMomentTwo`. -/
lemma kernelCrossMomentTwo_def (K τ₀ : ℝ → ℝ) :
    kernelCrossMomentTwo K τ₀ = fun c₁ c₂ ↦
      let r := c₂ / c₁
      let u := min 1 (c₁ / c₂)
      K u * K (u * r) * τ₀ u -
        ∫ s in Set.Icc (0 : ℝ) u,
          (deriv K s * K (s * r) + r * K s * deriv K (s * r)) * τ₀ s := rfl
/-- Pointwise evaluation of `kernelCrossMomentTwo`. -/
@[simp, grind =] lemma kernelCrossMomentTwo_apply (K τ₀ : ℝ → ℝ) (c₁ c₂ : ℝ) :
    kernelCrossMomentTwo K τ₀ c₁ c₂ =
      let r := c₂ / c₁
      let u := min 1 (c₁ / c₂)
      K u * K (u * r) * τ₀ u -
        ∫ s in Set.Icc (0 : ℝ) u,
          (deriv K s * K (s * r) + r * K s * deriv K (s * r)) * τ₀ s := rfl

end KernelsAndMoments

end Papers.arxiv_2511_16389
