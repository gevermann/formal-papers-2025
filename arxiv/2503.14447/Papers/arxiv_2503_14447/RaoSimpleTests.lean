module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2503_14447.ScoreAsymptotics
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Log-Logistic MDPDE Rao-Type Tests for Simple Null Hypotheses

This module formalizes Section 4.1 (`\label{sec:4.1}`, lines 742–819) of
`TestWaldLL.tex`:
1. Simple-null univariate (`raoSimpleAlphaStat`, `raoSimpleBetaStat`) and bivariate
   (`raoSimpleJointStat`) Rao-type test statistics, classical $\tau = 0$ Fisher reduction,
   unconditional $\chi^2_1$ / $\chi^2_2$ weak limits, and level-$\alpha$ rejection calibration.
2. Statement-discrepancy counterexamples refuting the literal printed statistics
   `raoSimpleAlphaPaper`, `raoSimpleBetaPaper` (missing the square on $U_\tau$) and
   `raoSimpleJointPaper` (missing the matrix inverse on $K_\tau$).

## Main declarations

- **Simple-null Rao statistics & asymptotics**: `raoSimpleAlphaStat`, `raoSimpleBetaStat`,
  `raoSimpleJointStat`, `raoSimpleJointStat_eq_raoScoreStat`,
  `raoSimpleJointStat_zero_eq_classical`,
  `tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one`,
  `tendstoInDistribution_raoSimpleBetaStat_chiSquared_one`,
  `tendstoInDistribution_raoSimpleJointStat_chiSquared_two`,
  `tendsto_measureReal_raoSimpleAlphaStat_gt_quantile`,
  `tendsto_measureReal_raoSimpleBetaStat_gt_quantile`,
  `tendsto_measureReal_raoSimpleJointStat_gt_quantile`.
- **Section 4.1 counterexamples**: `raoSimpleAlphaPaper`, `raoSimpleBetaPaper`,
  `raoSimpleJointPaper`, `not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one`,
  `not_tendstoInDistribution_raoSimpleBetaPaper_chiSquared_one`,
  `not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.1,
  lines 742–819, eqs. `\label{W1.11}`–`\label{W1.12}`): simple-null Rao statistics, $\chi^2$
  limits, and level-$\alpha$ rejection regions.

## Formalization Notes

* In `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.1,
  lines 748–749, 761, 765), the displayed definitions of $R_\tau(\alpha_0)$ and $R_\tau(\beta_0)$
  omit the square on $U_\tau$ (restored in the rejection displays on lines 808 and 812); refuted by
  `not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one` and
  `not_tendstoInDistribution_raoSimpleBetaPaper_chiSquared_one`.
* In Section 4.1 (lines 793, 802, 817), the bivariate Rao display prints
  $n U_\tau K_\tau U_\tau^T$
  instead of $n U_\tau^T K_\tau^{-1} U_\tau$; refuted at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ by
  `not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Simple-Null Rao-Type Test Statistics -/

/-- Simple-null Rao-type test statistic $R_\tau(\alpha_0) = n U_\tau(\alpha_0)^2 / K_\tau^{11}$
for testing the scale parameter $\alpha = \alpha_0$ with known shape $\beta_0$. -/
def raoSimpleAlphaStat (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (dpdScoreAvgAlpha τ α₀ β₀ X) ^ 2 / K11 τ α₀ β₀

/-- Definitional unfolding of `raoSimpleAlphaStat`. -/
theorem raoSimpleAlphaStat_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleAlphaStat τ α₀ β₀ X =
      (n : ℝ) * (dpdScoreAvgAlpha τ α₀ β₀ X) ^ 2 / K11 τ α₀ β₀ := by rfl

/-- Simple-null Rao-type test statistic $R_\tau(\beta_0) = n U_\tau(\beta_0)^2 / K_\tau^{22}$
for testing the shape parameter $\beta = \beta_0$ with known scale $\alpha_0$. -/
def raoSimpleBetaStat (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (dpdScoreAvgBeta τ α₀ β₀ X) ^ 2 / K22 τ α₀ β₀

/-- Definitional unfolding of `raoSimpleBetaStat`. -/
theorem raoSimpleBetaStat_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleBetaStat τ α₀ β₀ X =
      (n : ℝ) * (dpdScoreAvgBeta τ α₀ β₀ X) ^ 2 / K22 τ α₀ β₀ := by rfl

/-- Simple-null joint Rao-type test statistic
$R_\tau(\alpha_0, \beta_0) = n U_\tau(\alpha_0, \beta_0)^T K_\tau(\alpha_0, \beta_0)^{-1}
U_\tau(\alpha_0, \beta_0)$ for testing $(\alpha, \beta) = (\alpha_0, \beta_0)$. -/
def raoSimpleJointStat (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm (KMat τ α₀ β₀) (dpdScoreAvgVec τ α₀ β₀ X)

/-- Definitional unfolding of `raoSimpleJointStat`. -/
theorem raoSimpleJointStat_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleJointStat τ α₀ β₀ X =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm (KMat τ α₀ β₀)
        (dpdScoreAvgVec τ α₀ β₀ X) := by rfl

/-- `raoSimpleJointStat` matches `ProbabilityTheory.raoScoreStat` evaluated on the scaled score
vector `√n • dpdScoreAvgVec` and covariance matrix `KMat τ α₀ β₀`. -/
theorem raoSimpleJointStat_eq_raoScoreStat {Ω : Type*} (τ α₀ β₀ : ℝ) {n : ℕ}
    (X : Ω → Fin n → ℝ) (ω : Ω) :
    raoSimpleJointStat τ α₀ β₀ (X ω) =
      ProbabilityTheory.raoScoreStat
        (fun ω' ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (X ω')) (fun _ ↦ KMat τ α₀ β₀) ω := by
  rw [raoSimpleJointStat_def, ProbabilityTheory.raoScoreStat_eq_mahalanobisForm,
    ProbabilityTheory.mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- At `τ = 0`, `raoSimpleJointStat` reduces to the classical Fisher-information Rao score test
with covariance matrix `JMat 0 α₀ β₀`. -/
theorem raoSimpleJointStat_zero_eq_classical (α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleJointStat 0 α₀ β₀ X =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm (JMat 0 α₀ β₀) (dpdScoreAvgVec 0 α₀ β₀ X) := by
  rw [raoSimpleJointStat_def, KMat_zero]

/-! ### 2. Simple-Null Asymptotic $\chi^2$ Limits and Level-$\alpha$ Calibration -/

private lemma hasLaw_sq_div_gaussianReal {v : ℝ} (hv : 0 < v) :
    HasLaw (fun x : ℝ ↦ x ^ 2 / v) (TauCeti.Probability.chiSquaredMeasure 1)
      (gaussianReal 0 (NNReal.mk v hv.le)) := by
  have hstd : (gaussianReal 0 (NNReal.mk v hv.le)).map (fun x : ℝ ↦ (√v)⁻¹ * x) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    have hv_ne : v ≠ 0 := hv.ne'
    simp [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv_ne]
  have hcomp : (fun x : ℝ ↦ x ^ 2 / v) = (fun y : ℝ ↦ y ^ 2) ∘ (fun x : ℝ ↦ (√v)⁻¹ * x) := by
    funext x
    simp only [Function.comp_apply, mul_pow, inv_pow, Real.sq_sqrt hv.le, div_eq_inv_mul]
  refine ⟨by fun_prop, ?_⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstd,
    TauCeti.Probability.gaussianReal_map_sq]

private lemma tendstoInDistribution_sq_div_of_gaussian {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {v : ℝ} (hv : 0 < v) {Y : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk v hv.le)))
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun n ω ↦ (Y n ω) ^ 2 / v) atTop W (fun _ ↦ P) P' := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / v) := by fun_prop
  have hcomp := hY.continuous_comp hcont
  have hlaw := hasLaw_sq_div_gaussianReal hv
  exact (tendstoInDistribution_congr_target_law hlaw.aemeasurable hW.aemeasurable
    (hlaw.map_eq.trans hW.map_eq.symm)).mp hcomp

/-- Unconditional asymptotic $\chi^2_1$ distribution of the simple-null scale Rao-type statistic
`raoSimpleAlphaStat τ α₀ β₀` for an i.i.d. sample from `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleAlphaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hv := K11_pos hα₀ hβ₀ hτ hmom
  have hclt := tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha hα₀ hβ₀ hτ hmom hindep hX
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk (K11 τ α₀ β₀) hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  have hres := tendstoInDistribution_sq_div_of_gaussian hv hclt hW
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ) * dpdScoreAvgAlpha τ α₀ β₀
        (fun i : Fin n ↦ X (i : ℕ) ω)) ^ 2 / K11 τ α₀ β₀) =
      fun (n : ℕ) ω ↦ raoSimpleAlphaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω
    rw [raoSimpleAlphaStat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [hpt] using hres

/-- Unconditional asymptotic $\chi^2_1$ distribution of the simple-null shape Rao-type statistic
`raoSimpleBetaStat τ α₀ β₀` for an i.i.d. sample from `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_raoSimpleBetaStat_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleBetaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hv := K22_pos hα₀ hβ₀ hτ hmom
  have hclt := tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta hα₀ hβ₀ hτ hmom hindep hX
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk (K22 τ α₀ β₀) hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  have hres := tendstoInDistribution_sq_div_of_gaussian hv hclt hW
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ) * dpdScoreAvgBeta τ α₀ β₀
        (fun i : Fin n ↦ X (i : ℕ) ω)) ^ 2 / K22 τ α₀ β₀) =
      fun (n : ℕ) ω ↦ raoSimpleBetaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω
    rw [raoSimpleBetaStat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [hpt] using hres

/-- Unconditional asymptotic $\chi^2_2$ distribution of the simple-null joint Rao-type statistic
`raoSimpleJointStat τ α₀ β₀` for an i.i.d. sample from `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_raoSimpleJointStat_chiSquared_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 2) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleJointStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hK := posDef_KMat hα₀ hβ₀ hτ hmom
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZ
  have hcont : Continuous (ProbabilityTheory.mahalanobisForm (KMat τ α₀ β₀)) := by
    rw [funext (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hK)]; fun_prop
  have hlim := hclt.continuous_comp hcont
  have hlaw : HasLaw (ProbabilityTheory.mahalanobisForm (KMat τ α₀ β₀))
      (TauCeti.Probability.chiSquaredMeasure 2) (multivariateGaussian 0 (KMat τ α₀ β₀)) := by
    simpa [Fintype.card_fin] using
      ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero hK hZ
  have hres := (tendstoInDistribution_congr_target_law hlaw.aemeasurable hW.aemeasurable
    (hlaw.map_eq.trans hW.map_eq.symm)).mp hlim
  have hpt : (fun (n : ℕ) ↦ ProbabilityTheory.mahalanobisForm (KMat τ α₀ β₀) ∘
        fun ω ↦ √(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)) =
      fun (n : ℕ) ω ↦ raoSimpleJointStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω
    simp only [Function.comp_apply]
    rw [raoSimpleJointStat_def, ProbabilityTheory.mahalanobisForm_smul,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [hpt] using hres

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null scale Rao-type
test `raoSimpleAlphaStat`. -/
theorem tendsto_measureReal_raoSimpleAlphaStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α_sig) <
        raoSimpleAlphaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)})
      Filter.atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1)
      (TauCeti.Probability.chiSquaredMeasure 1) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα_sig.1 hα_sig.2
    (tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one hα₀ hβ₀ hτ hmom hindep hX hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null shape Rao-type
test `raoSimpleBetaStat`. -/
theorem tendsto_measureReal_raoSimpleBetaStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α_sig) <
        raoSimpleBetaStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)})
      Filter.atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1)
      (TauCeti.Probability.chiSquaredMeasure 1) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα_sig.1 hα_sig.2
    (tendstoInDistribution_raoSimpleBetaStat_chiSquared_one hα₀ hβ₀ hτ hmom hindep hX hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null joint Rao-type
test `raoSimpleJointStat`. -/
theorem tendsto_measureReal_raoSimpleJointStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α_sig) <
        raoSimpleJointStat τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)})
      Filter.atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_two
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 2)
      (TauCeti.Probability.chiSquaredMeasure 2) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile two_pos hα_sig.1 hα_sig.2
    (tendstoInDistribution_raoSimpleJointStat_chiSquared_two hα₀ hβ₀ hτ hmom hindep hX hW) hW

/-! ### 3. Section 4.1 Statement-Discrepancy Counterexamples -/

/-- Literal displayed formula for $R_\tau(\alpha_0)$ in Section 4.1 (lines 748 and 761) of
`TestWaldLL.tex`, omitting the square on `dpdScoreAvgAlpha`. -/
def raoSimpleAlphaPaper (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * dpdScoreAvgAlpha τ α₀ β₀ X * (K11 τ α₀ β₀)⁻¹

/-- Definitional unfolding of `raoSimpleAlphaPaper`. -/
theorem raoSimpleAlphaPaper_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleAlphaPaper τ α₀ β₀ X =
      (n : ℝ) * dpdScoreAvgAlpha τ α₀ β₀ X * (K11 τ α₀ β₀)⁻¹ := by rfl

/-- Literal displayed formula for $R_\tau(\beta_0)$ in Section 4.1 (lines 749 and 765) of
`TestWaldLL.tex`, omitting the square on `dpdScoreAvgBeta`. -/
def raoSimpleBetaPaper (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * dpdScoreAvgBeta τ α₀ β₀ X * (K22 τ α₀ β₀)⁻¹

/-- Definitional unfolding of `raoSimpleBetaPaper`. -/
theorem raoSimpleBetaPaper_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleBetaPaper τ α₀ β₀ X =
      (n : ℝ) * dpdScoreAvgBeta τ α₀ β₀ X * (K22 τ α₀ β₀)⁻¹ := by rfl

/-- Literal displayed formula for $R_\tau(\alpha_0, \beta_0)$ in Section 4.1 (lines 793, 802, 817)
of `TestWaldLL.tex`, omitting the inverse on `KMat`. -/
def raoSimpleJointPaper (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ) * ProbabilityTheory.matrixQuadForm (KMat τ α₀ β₀) (dpdScoreAvgVec τ α₀ β₀ X)

/-- Definitional unfolding of `raoSimpleJointPaper`. -/
theorem raoSimpleJointPaper_def (τ α₀ β₀ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    raoSimpleJointPaper τ α₀ β₀ X =
      (n : ℝ) * ProbabilityTheory.matrixQuadForm (KMat τ α₀ β₀) (dpdScoreAvgVec τ α₀ β₀ X) := by rfl

private lemma not_tendstoInDistribution_univariate_paper_of_clt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {v : ℝ} (hv : 0 < v)
    {U : ℕ → Ω → ℝ}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * U n ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv.le)))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) * U n ω * v⁻¹) atTop W (fun _ ↦ P) P' := by
  intro hconv
  have hv_ne : NNReal.mk v hv.le ≠ 0 := by
    intro h; exact hv.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)
  let _ : NullSingletonClass (gaussianReal 0 (NNReal.mk v hv.le)) :=
    nullSingletonClass_gaussianReal hv_ne
  let _ : NullSingletonClass (P'.map W) :=
    hW.map_eq.symm ▸ TauCeti.Probability.nullSingletonClass_chiSquaredMeasure zero_lt_one
  have hcdf_clt : Tendsto (fun n : ℕ ↦ P.real {ω | √(n : ℝ) * U n ω ≤ 0}) atTop (𝓝 (1 / 2)) := by
    have hcont0 :
        ContinuousAt (cdf ((gaussianReal 0 (NNReal.mk v hv.le)).map (id : ℝ → ℝ))) 0 := by
      rw [Measure.map_id]
      exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 (NNReal.mk v hv.le))).continuousAt
    have h := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hclt.tendsto hcont0
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id,
      TauCeti.Probability.cdf_gaussianReal_self 0 hv_ne] at h
    exact h.congr fun n ↦ Measure.cdf_map P (fun ω ↦ √(n : ℝ) * U n ω)
      (hclt.forall_aemeasurable n) 0
  have hcdf_chi : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * U n ω * v⁻¹ ≤ 0}) atTop (𝓝 0) := by
    have h := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hconv.tendsto
      (Measure.continuous_cdf_of_noAtoms (P'.map W)).continuousAt (x := 0)
    have h0 : cdf (P'.map W) 0 = 0 := by
      rw [hW.map_eq, TauCeti.Probability.cdf_chiSquaredMeasure_eq zero_lt_one]
      simp [TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
    simp only [ProbabilityMeasure.coe_mk, h0] at h
    exact h.congr fun n ↦ Measure.cdf_map P (fun ω ↦ (n : ℝ) * U n ω * v⁻¹)
      (hconv.forall_aemeasurable n) 0
  have hev : (fun n : ℕ ↦ P.real {ω | √(n : ℝ) * U n ω ≤ 0}) =ᶠ[atTop]
      fun n : ℕ ↦ P.real {ω | (n : ℝ) * U n ω * v⁻¹ ≤ 0} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hset : {ω | √(n : ℝ) * U n ω ≤ 0} = {ω | (n : ℝ) * U n ω * v⁻¹ ≤ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h
      · have hu : U n ω ≤ 0 := nonpos_of_mul_nonpos_right h hsn_pos
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hu)
          (inv_nonneg.mpr hv.le)
      · have hnu : (n : ℝ) * U n ω ≤ 0 := nonpos_of_mul_nonpos_left h (inv_pos.mpr hv)
        have hu : U n ω ≤ 0 := nonpos_of_mul_nonpos_right hnu hn_pos
        exact mul_nonpos_of_nonneg_of_nonpos hsn_pos.le hu
    rw [hset]
  have h12 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique (hcdf_clt.congr' hev) hcdf_chi
  norm_num at h12

/-- For every valid parameter triple `(α₀, β₀, τ)` and i.i.d. log-logistic sample, the literal
printed scale statistic `raoSimpleAlphaPaper` does not converge in distribution to
`chiSquaredMeasure 1`. -/
theorem not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    ¬ MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleAlphaPaper τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hv := K11_pos hα₀ hβ₀ hτ hmom
  have hclt := tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha hα₀ hβ₀ hτ hmom hindep hX
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk (K11 τ α₀ β₀) hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [raoSimpleAlphaPaper_def] using
    not_tendstoInDistribution_univariate_paper_of_clt hv hclt hW

/-- For every valid parameter triple `(α₀, β₀, τ)` and i.i.d. log-logistic sample, the literal
printed shape statistic `raoSimpleBetaPaper` does not converge in distribution to
`chiSquaredMeasure 1`. -/
theorem not_tendstoInDistribution_raoSimpleBetaPaper_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    ¬ MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleBetaPaper τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hv := K22_pos hα₀ hβ₀ hτ hmom
  have hclt := tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta hα₀ hβ₀ hτ hmom hindep hX
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk (K22 τ α₀ β₀) hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [raoSimpleBetaPaper_def] using
    not_tendstoInDistribution_univariate_paper_of_clt hv hclt hW

private lemma map_matrixQuadForm_KMat_zero_1_5_ne_chiSquared_two :
    (multivariateGaussian 0 (KMat 0 1 5)).map (ProbabilityTheory.matrixQuadForm (KMat 0 1 5)) ≠
      TauCeti.Probability.chiSquaredMeasure 2 := by
  intro heq
  have h1pos : (0 : ℝ) < 1 := one_pos
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hmom0 : dpdMomentCondition 5 (2 * 0) := by rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hK := posDef_KMat h1pos h5pos le_rfl hmom0
  have hK11 : K11 0 1 5 = 25 / 3 := by
    rw [K11_def, mul_zero, J11_zero h1pos h5pos, xiAlpha_zero]; norm_num
  have hK12 : K12 0 1 5 = 0 := by
    rw [K12_def, mul_zero, J12_zero h1pos h5pos, xiAlpha_zero, xiBeta_zero]; norm_num
  have hK22 : K22 0 1 5 = (3 + Real.pi ^ 2) / 225 := by
    rw [K22_def, mul_zero, J22_zero 1 h5pos, xiBeta_zero]; norm_num
  have hKdiag : KMat 0 1 5 = Matrix.diagonal ![25 / 3, (3 + Real.pi ^ 2) / 225] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KMat_zero_zero, KMat_zero_one, KMat_one_zero,
      KMat_one_one, hK11, hK12, hK22]
  let t : ℝ := -1
  have ht_chi : t < 2⁻¹ := by dsimp [t]; norm_num
  have hS_psd : (KMat 0 1 5).PosSemidef := hK.posSemidef
  have hB_psd : (CFC.sqrt (KMat 0 1 5) * KMat 0 1 5 * CFC.sqrt (KMat 0 1 5)).PosSemidef := by
    have hsqrt_symm : (CFC.sqrt (KMat 0 1 5))ᴴ = CFC.sqrt (KMat 0 1 5) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (KMat 0 1 5))).isHermitian.eq
    have hraw := hS_psd.conjTranspose_mul_mul_same (CFC.sqrt (KMat 0 1 5))
    rwa [hsqrt_symm] at hraw
  have hpencil : (1 - (2 * t) • (CFC.sqrt (KMat 0 1 5) * KMat 0 1 5 *
      CFC.sqrt (KMat 0 1 5))).PosDef := by
    have hrew : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * t) • (CFC.sqrt (KMat 0 1 5) * KMat 0 1 5 * CFC.sqrt (KMat 0 1 5)) =
        1 + (2 : ℝ) • (CFC.sqrt (KMat 0 1 5) * KMat 0 1 5 * CFC.sqrt (KMat 0 1 5)) := by
      dsimp [t]; ext i j; simp [sub_eq_add_neg]
    rw [hrew]
    exact Matrix.PosDef.one.add_posSemidef (hB_psd.smul (by norm_num : (0 : ℝ) ≤ 2))
  have hmgf_lhs : ProbabilityTheory.mgf (ProbabilityTheory.matrixQuadForm (KMat 0 1 5))
      (multivariateGaussian 0 (KMat 0 1 5)) t =
      (1 - (2 * t) • (KMat 0 1 5 * KMat 0 1 5)).det ^ (-1 / 2 : ℝ) := by
    have heq_f : ProbabilityTheory.matrixQuadForm (KMat 0 1 5) =
        fun x ↦ ⟪x, (KMat 0 1 5).toEuclideanLin x⟫ :=
      funext (ProbabilityTheory.matrixQuadForm_def _)
    rw [heq_f]
    exact TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian hS_psd hK.isHermitian
      hpencil
  have hmgf_map : ProbabilityTheory.mgf id ((multivariateGaussian 0 (KMat 0 1 5)).map
        (ProbabilityTheory.matrixQuadForm (KMat 0 1 5))) t =
      ProbabilityTheory.mgf (ProbabilityTheory.matrixQuadForm (KMat 0 1 5))
        (multivariateGaussian 0 (KMat 0 1 5)) t := by
    have hmeas : Measurable (ProbabilityTheory.matrixQuadForm (KMat 0 1 5)) := by
      have h1 : ProbabilityTheory.matrixQuadForm (KMat 0 1 5) =
          fun x ↦ ⟪x, (KMat 0 1 5).toEuclideanLin x⟫ :=
        funext (ProbabilityTheory.matrixQuadForm_def _)
      rw [h1]; fun_prop
    exact congrFun (ProbabilityTheory.mgf_id_map hmeas.aemeasurable) t
  have hmgf_rhs : ProbabilityTheory.mgf id (TauCeti.Probability.chiSquaredMeasure 2) t = 3⁻¹ := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure zero_le_two ht_chi]
    dsimp [t]; norm_num
  have hdet_val : (1 - (2 * t) • (KMat 0 1 5 * KMat 0 1 5)).det =
      (1 + 2 * (25 / 3 : ℝ) ^ 2) * (1 + 2 * ((3 + Real.pi ^ 2) / 225) ^ 2) := by
    rw [hKdiag, Matrix.diagonal_mul_diagonal]
    have hM : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * t) • Matrix.diagonal (fun i ↦ ![25 / 3, (3 + Real.pi ^ 2) / 225] i *
          ![25 / 3, (3 + Real.pi ^ 2) / 225] i) =
        Matrix.diagonal ![1 + 2 * (25 / 3 : ℝ) ^ 2,
          1 + 2 * ((3 + Real.pi ^ 2) / 225) ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [t] <;> simp <;> ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hdet_gt : (9 : ℝ) < (1 - (2 * t) • (KMat 0 1 5 * KMat 0 1 5)).det := by
    rw [hdet_val]
    have h2 : (1 : ℝ) < 1 + 2 * ((3 + Real.pi ^ 2) / 225) ^ 2 := by
      linarith [sq_pos_of_pos (by positivity : 0 < (3 + Real.pi ^ 2) / 225)]
    nlinarith
  have hmgf_eq : ((1 - (2 * t) • (KMat 0 1 5 * KMat 0 1 5)).det) ^ (-1 / 2 : ℝ) = 3⁻¹ := by
    rw [← hmgf_lhs, ← hmgf_map, heq, hmgf_rhs]
  set D : ℝ := (1 - (2 * t) • (KMat 0 1 5 * KMat 0 1 5)).det
  have hD_pos : 0 < D := by linarith
  have hdet_eq : D = 9 := by
    have h2 : (D ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = (3⁻¹ : ℝ) ^ (2 : ℕ) :=
      congrArg (fun x : ℝ ↦ x ^ (2 : ℕ)) hmgf_eq
    rw [← Real.rpow_natCast (D ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hD_pos.le] at h2
    have hexp : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    have hrhs : (3⁻¹ : ℝ) ^ (2 : ℕ) = 9⁻¹ := by norm_num
    rw [hexp, Real.rpow_neg_one, hrhs] at h2
    exact inv_inj.mp h2
  linarith

/-- At the simulation parameters `(α₀, β₀, τ) = (1, 5, 0)`, the literal printed bivariate Rao
statistic `raoSimpleJointPaper 0 1 5` (omitting `⁻¹` on `KMat`) does not converge in distribution
to `chiSquaredMeasure 2`. -/
theorem not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 2) P') :
    ¬ MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoSimpleJointPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω))
      Filter.atTop W (fun _ ↦ P) P' := by
  intro hconv
  have h1pos : (0 : ℝ) < 1 := one_pos
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hmom0 : dpdMomentCondition 5 (2 * 0) := by rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat 0 1 5)) (multivariateGaussian 0 (KMat 0 1 5)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec h1pos h5pos le_rfl hmom0 hindep hX hZ
  have hcont : Continuous (ProbabilityTheory.matrixQuadForm (KMat 0 1 5)) := by
    rw [funext (ProbabilityTheory.matrixQuadForm_def (KMat 0 1 5))]; fun_prop
  have hlim := hclt.continuous_comp hcont
  have hpt : (fun (n : ℕ) ↦ ProbabilityTheory.matrixQuadForm (KMat 0 1 5) ∘
        fun ω ↦ √(n : ℝ) • dpdScoreAvgVec 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)) =
      fun (n : ℕ) ω ↦ raoSimpleJointPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω
    simp only [Function.comp_apply]
    rw [raoSimpleJointPaper_def, ProbabilityTheory.matrixQuadForm_smul,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hpt] at hlim
  have huniq := tendsto_nhds_unique hlim.tendsto hconv.tendsto
  have hmeas_eq := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) huniq
  simp only [ProbabilityMeasure.coe_mk] at hmeas_eq
  rw [hW.map_eq] at hmeas_eq
  exact map_matrixQuadForm_KMat_zero_1_5_ne_chiSquared_two hmeas_eq


end Papers.arxiv_2503_14447

end
