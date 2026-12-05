module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krukowski, "ROC curves for LDA
   classifiers", arXiv:2507.18307, https://arxiv.org/abs/2507.18307. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Binary Classifiers, LDA Half-Spaces, and the Gaussian Half-Space Integral

This module formalizes the binary classification framework, linear discriminant analysis (LDA)
classifier geometry, spectral norm identities, Gaussian half-space integral formula, and resulting
confusion-scenario probabilities and error rates from Mateusz Krukowski, *ROC curves for LDA
classifiers* (`arXiv:2507.18307`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18307.thresholdClassifier`: threshold classifier family
  $C_\theta(x) = \mathbf{1}_{\{f > \theta\}}(x)$ taking values in `Fin 2`.
* `Papers.arxiv_2507_18307.logisticScore` and
  `Papers.arxiv_2507_18307.logisticThresholdSpace`: logistic regression score function and
  threshold interval $[0, 1]$.
* `Papers.arxiv_2507_18307.ConfusionOutcome` and
  `Papers.arxiv_2507_18307.confusionOutcome`: the four binary classification outcomes
  ($\mathrm{TN}, \mathrm{FP}, \mathrm{FN}, \mathrm{TP}$) and outcome random variable $M_\theta$.
* `Papers.arxiv_2507_18307.binaryClassLaw`: joint feature-label distribution induced by prior
  weights $p_0, p_1$ and class-conditional laws $P_0, P_1$.
* `Papers.arxiv_2507_18307.fpr`, `Papers.arxiv_2507_18307.tpr`, and
  `Papers.arxiv_2507_18307.rocCurveSet`: false positive rate, true positive rate, and ROC set.
* `Papers.arxiv_2507_18307.ldaScore`, `Papers.arxiv_2507_18307.ldaAlpha`,
  `Papers.arxiv_2507_18307.ldaBeta`, `Papers.arxiv_2507_18307.ldaPosHalfspace`,
  `Papers.arxiv_2507_18307.ldaNegHalfspace`, and `Papers.arxiv_2507_18307.ldaLaw`: LDA
  log-density ratio, affine normal and intercept parameters, decision half-spaces, and Gaussian
  mixture law.
* `Papers.arxiv_2507_18307.IsSpectralDecomp`: orthogonal spectral decomposition predicate
  $\Sigma = Q \Lambda Q^T$ and associated norm identities for $\|\sqrt{\Lambda} Q^T \alpha\|$.
* `Papers.arxiv_2507_18307.integral_halfspace_multivariateGaussianPDFReal`: closed-form formula
  for the integral of a positive-definite multivariate Gaussian density over an open half-space in
  terms of the standard normal cumulative distribution function $\Phi$.
* `Papers.arxiv_2507_18307.confusionOutcome_distribution_ldaLaw`,
  `Papers.arxiv_2507_18307.fpr_ldaLaw`, and `Papers.arxiv_2507_18307.tpr_ldaLaw`: closed-form
  probabilities of $\mathrm{TN}, \mathrm{FP}, \mathrm{FN}, \mathrm{TP}$ and expressions for
  $\mathrm{FPR}(\theta)$ and $\mathrm{TPR}(\theta)$ under the LDA model.

## Source correspondence

* Section 1, classifier family $C_\theta$ and logistic regression example:
  `thresholdClassifier`, `coe_thresholdClassifier_eq_indicator`, `logisticScore`,
  `logisticThresholdSpace`.
* Section 1, confusion scenarios $M_\theta$, Equation (1), zero-error remark,
  and ROC curve set: `ConfusionOutcome`, `confusionOutcome`, `binaryClassLaw`, `fpr`, `tpr`,
  `fpr_binaryClassLaw`, `tpr_binaryClassLaw`, `fpr_eq_zero_and_tpr_eq_one_iff`,
  `fpr_eq_zero_and_tpr_eq_one_iff_binaryClassLaw`, `rocCurveSet`.
* Section 2, LDA log-likelihood ratio, Equation (2), half-spaces
  $H_0(\theta), H_1(\theta)$, and integral formulas for $\mathbb{P}(M_\theta = \cdot)$:
  `ldaScore`, `ldaThresholdSpace`, `ldaAlpha`, `ldaBeta`, `ldaScore_eq_quad`,
  `ldaScore_eq_inner_ldaAlpha_add_ldaBeta`, `ldaPosHalfspace`, `ldaNegHalfspace`, `ldaLaw`,
  `measureReal_tn_ldaLaw_eq_integral`, `measureReal_fp_ldaLaw_eq_integral`,
  `measureReal_fn_ldaLaw_eq_integral`, `measureReal_tp_ldaLaw_eq_integral`.
* Section 2, Theorem 1: `IsSpectralDecomp`,
  `isSpectralDecomp_eigenvectorUnitary`, `IsSpectralDecomp.cfc_sqrt_eq_diagonal`,
  `norm_sqrt_mul_transpose_toEuclideanLin_sq`,
  `integrableOn_multivariateGaussianPDFReal`,
  `integral_halfspace_multivariateGaussianPDFReal`,
  `integral_halfspace_pdf_of_hasLaw_multivariateGaussian`,
  `prob_halfspace_of_hasLaw_multivariateGaussian` (making explicit the standard geometric
  nondegeneracy condition $\alpha \neq 0$ for a half-space normal vector).
* Section 2, Corollary 2 and rate formulas of Corollary 3: `measureReal_tn_ldaLaw`,
  `measureReal_fp_ldaLaw`, `measureReal_fn_ldaLaw`, `measureReal_tp_ldaLaw`,
  `confusionOutcome_distribution_ldaLaw`, `fpr_ldaLaw`, `tpr_ldaLaw` (making explicit
  $\mu_1 \neq \mu_0$ so $\alpha = \Sigma^{-1}(\mu_1 - \mu_0) \neq 0$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2507_18307

/-! ### Binary threshold classifiers and logistic regression scores -/

/-- Binary threshold classifier $C_\theta(x) = \mathbf{1}_{\{f > \theta\}}(x)$ assigning label `1`
(positive class) when $f(x) > \theta$ and `0` (negative class) otherwise. -/
def thresholdClassifier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 :=
  if θ < f x then 1 else 0

/-- Defining equation for `thresholdClassifier`. -/
theorem thresholdClassifier_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    thresholdClassifier f θ x = if θ < f x then 1 else 0 := by
  rfl

/-- `thresholdClassifier` predicts positive class `1` when the score strictly exceeds $\theta$. -/
@[simp, grind =]
theorem thresholdClassifier_of_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : θ < f x) :
    thresholdClassifier f θ x = 1 := by
  rw [thresholdClassifier, ite_eq_left h]

/-- `thresholdClassifier` predicts negative class `0` when the score is at most $\theta$. -/
@[simp, grind =]
theorem thresholdClassifier_of_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : f x ≤ θ) :
    thresholdClassifier f θ x = 0 := by
  rw [thresholdClassifier, ite_eq_right (not_lt.mpr h)]

/-- Characterization of positive prediction `thresholdClassifier f θ x = 1`. -/
theorem thresholdClassifier_eq_one_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    thresholdClassifier f θ x = 1 ↔ θ < f x := by
  rw [thresholdClassifier]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Characterization of negative prediction `thresholdClassifier f θ x = 0`. -/
theorem thresholdClassifier_eq_zero_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    thresholdClassifier f θ x = 0 ↔ f x ≤ θ := by
  rw [thresholdClassifier]
  split_ifs with h
  · exact iff_of_false (by decide) (not_le_of_gt h)
  · exact iff_of_true rfl (le_of_not_gt h)

/-- Real-valued cast of `thresholdClassifier` equals the indicator $\mathbf{1}_{\{f > \theta\}}$. -/
theorem coe_thresholdClassifier_eq_indicator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((thresholdClassifier f θ x : ℕ) : ℝ) = ({y | θ < f y} : Set _).indicator 1 x := by
  by_cases h : θ < f x <;> simp [thresholdClassifier, h]

/-- Measurability of `thresholdClassifier` for a measurable score function. -/
@[fun_prop]
theorem measurable_thresholdClassifier {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (θ : ℝ) :
    Measurable (thresholdClassifier f θ) :=
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

/-- Logistic regression score function $f_{\mathrm{logistic}}(x; a, b) = (1 + e^{-(a + \langle b, x
\rangle)})^{-1}$. -/
def logisticScore {n : ℕ} (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / (1 + Real.exp (-(a + ⟪b, x⟫)))

/-- Threshold space $[0, 1]$ for the family of logistic regression classifiers. -/
def logisticThresholdSpace : Set ℝ :=
  Set.Icc 0 1

/-- Defining formula for `logisticScore`. -/
theorem logisticScore_def {n : ℕ} (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    logisticScore a b x = 1 / (1 + Real.exp (-(a + ⟪b, x⟫))) := by
  rfl

/-- Defining formula for `logisticThresholdSpace`. -/
theorem logisticThresholdSpace_def : logisticThresholdSpace = Set.Icc 0 1 := by
  rfl

/-- The logistic score is strictly positive everywhere. -/
theorem logisticScore_pos {n : ℕ} (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    0 < logisticScore a b x := by
  rw [logisticScore]
  positivity

/-- The logistic score is strictly less than $1$ everywhere. -/
theorem logisticScore_lt_one {n : ℕ} (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    logisticScore a b x < 1 := by
  rw [logisticScore, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(a + ⟪b, x⟫))]

/-- The logistic score takes values in the open unit interval $(0, 1)$. -/
theorem logisticScore_mem_Ioo {n : ℕ} (a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    logisticScore a b x ∈ Set.Ioo 0 1 :=
  ⟨logisticScore_pos a b x, logisticScore_lt_one a b x⟩

/-- The logistic score function is Borel measurable. -/
@[fun_prop]
theorem measurable_logisticScore {n : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Measurable (logisticScore a b) := by
  unfold logisticScore
  fun_prop

/-! ### Confusion scenarios, binary class mixture law, FPR, TPR, and ROC set -/

/-- The four confusion scenarios of binary classification: true negative (`tn`), false positive
(`fp`), false negative (`fn`), and true positive (`tp`). -/
inductive ConfusionOutcome : Type
  | tn
  | fp
  | fn
  | tp
  deriving DecidableEq

instance instFintypeConfusionOutcome : Fintype ConfusionOutcome where
  elems := {.tn, .fp, .fn, .tp}
  complete x := by cases x <;> simp

instance instMeasurableSpaceConfusionOutcome : MeasurableSpace ConfusionOutcome := ⊤

instance instDiscreteMeasurableSpaceConfusionOutcome :
    DiscreteMeasurableSpace ConfusionOutcome :=
  ⟨fun _ ↦ trivial⟩

/-- Confusion-scenario random variable $M_\theta$ mapping a labeled feature pair `(x, y)` to its
classification outcome under threshold $\theta$. -/
def confusionOutcome {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) : ConfusionOutcome :=
  if ω.2 = 0 then (if θ < f ω.1 then .fp else .tn)
  else (if θ < f ω.1 then .tp else .fn)

/-- Defining formula for `confusionOutcome`. -/
theorem confusionOutcome_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) :
    confusionOutcome f θ ω =
      if ω.2 = 0 then (if θ < f ω.1 then .fp else .tn)
      else (if θ < f ω.1 then .tp else .fn) := by
  rfl

private theorem fin_two_ne_zero_iff (y : Fin 2) : y ≠ 0 ↔ y = 1 := by
  fin_cases y <;> decide

/-- Characterization of a true negative outcome `confusionOutcome f θ ω = .tn`. -/
@[simp, grind =]
theorem confusionOutcome_eq_tn_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) :
    confusionOutcome f θ ω = .tn ↔ ω.2 = 0 ∧ f ω.1 ≤ θ := by
  by_cases h₁ : ω.2 = 0 <;> by_cases h₂ : θ < f ω.1 <;>
    simp [confusionOutcome, h₁, h₂, le_of_not_gt, not_le_of_gt]

/-- Characterization of a false positive outcome `confusionOutcome f θ ω = .fp`. -/
@[simp, grind =]
theorem confusionOutcome_eq_fp_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) :
    confusionOutcome f θ ω = .fp ↔ ω.2 = 0 ∧ θ < f ω.1 := by
  by_cases h₁ : ω.2 = 0 <;> by_cases h₂ : θ < f ω.1 <;> simp [confusionOutcome, h₁, h₂]

/-- Characterization of a false negative outcome `confusionOutcome f θ ω = .fn`. -/
@[simp, grind =]
theorem confusionOutcome_eq_fn_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) :
    confusionOutcome f θ ω = .fn ↔ ω.2 = 1 ∧ f ω.1 ≤ θ := by
  by_cases h₁ : ω.2 = 0
  · by_cases h₂ : θ < f ω.1 <;> simp [confusionOutcome, h₁, h₂]
  · have h₁' : ω.2 = 1 := (fin_two_ne_zero_iff ω.2).mp h₁
    by_cases h₂ : θ < f ω.1 <;> simp [confusionOutcome, h₁', h₂, le_of_not_gt, not_le_of_gt]

/-- Characterization of a true positive outcome `confusionOutcome f θ ω = .tp`. -/
@[simp, grind =]
theorem confusionOutcome_eq_tp_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × Fin 2) :
    confusionOutcome f θ ω = .tp ↔ ω.2 = 1 ∧ θ < f ω.1 := by
  by_cases h₁ : ω.2 = 0
  · by_cases h₂ : θ < f ω.1 <;> simp [confusionOutcome, h₁, h₂]
  · have h₁' : ω.2 = 1 := (fin_two_ne_zero_iff ω.2).mp h₁
    by_cases h₂ : θ < f ω.1 <;> simp [confusionOutcome, h₁', h₂]

/-- Measurability of `confusionOutcome` for a measurable score function. -/
@[fun_prop]
theorem measurable_confusionOutcome {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (θ : ℝ) :
    Measurable (confusionOutcome f θ) := by
  have h0 : MeasurableSet {ω : EuclideanSpace ℝ (Fin n) × Fin 2 | ω.2 = 0} :=
    measurable_snd (measurableSet_singleton 0)
  have hlt : MeasurableSet {ω : EuclideanSpace ℝ (Fin n) × Fin 2 | θ < f ω.1} :=
    measurableSet_lt measurable_const (hf.comp measurable_fst)
  exact Measurable.ite h0 (Measurable.ite hlt measurable_const measurable_const)
    (Measurable.ite hlt measurable_const measurable_const)

/-- Joint feature-label measure $p_0 (P_0 \otimes \delta_0) + p_1 (P_1 \otimes \delta_1)$ on
$\mathbb{R}^n \times \{0, 1\}$ with class prior probabilities $p_0, p_1$ and class-conditional
feature laws $P_0, P_1$. -/
def binaryClassLaw {n : ℕ} (p₀ p₁ : ℝ)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n) × Fin 2) :=
  ENNReal.ofReal p₀ • (P₀.prod (Measure.dirac 0)) +
    ENNReal.ofReal p₁ • (P₁.prod (Measure.dirac 1))

/-- Defining formula for `binaryClassLaw`. -/
theorem binaryClassLaw_def {n : ℕ} (p₀ p₁ : ℝ)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))) :
    binaryClassLaw p₀ p₁ P₀ P₁ =
      ENNReal.ofReal p₀ • (P₀.prod (Measure.dirac 0)) +
        ENNReal.ofReal p₁ • (P₁.prod (Measure.dirac 1)) := by
  rfl

/-- When $p_0, p_1 \ge 0$ with $p_0 + p_1 = 1$ and $P_0, P_1$ are probability measures,
`binaryClassLaw p₀ p₁ P₀ P₁` is a probability measure. -/
theorem isProbabilityMeasure_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp : p₀ + p₁ = 1) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsProbabilityMeasure (binaryClassLaw p₀ p₁ P₀ P₁) := by
  refine ⟨?_⟩
  rw [binaryClassLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
    measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hp₀ hp₁, hp, ENNReal.ofReal_one]

private theorem measureReal_prod_zero_binaryClassLaw {n : ℕ} {p₀ : ℝ} (p₁ : ℝ) (hp₀ : 0 ≤ p₀)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))) (s : Set (EuclideanSpace ℝ (Fin n))) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real (s ×ˢ ({0} : Set (Fin 2))) = p₀ * P₀.real s := by
  have hd0 : (Measure.dirac (0 : Fin 2)) ({0} : Set (Fin 2)) = 1 := by simp
  have hd1 : (Measure.dirac (1 : Fin 2)) ({0} : Set (Fin 2)) = 0 := by simp
  rw [measureReal_def, binaryClassLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.prod_prod, Measure.prod_prod, hd0, hd1, mul_one, mul_zero, mul_zero, add_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₀, ← measureReal_def]

private theorem measureReal_prod_one_binaryClassLaw {n : ℕ} (p₀ : ℝ) {p₁ : ℝ} (hp₁ : 0 ≤ p₁)
    (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))) (s : Set (EuclideanSpace ℝ (Fin n))) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real (s ×ˢ ({1} : Set (Fin 2))) = p₁ * P₁.real s := by
  have hd0 : (Measure.dirac (0 : Fin 2)) ({1} : Set (Fin 2)) = 0 := by simp
  have hd1 : (Measure.dirac (1 : Fin 2)) ({1} : Set (Fin 2)) = 1 := by simp
  rw [measureReal_def, binaryClassLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.prod_prod, Measure.prod_prod, hd0, hd1, mul_zero, mul_zero, zero_add, mul_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₁, ← measureReal_def]

/-- Probability of a true negative under `binaryClassLaw`. -/
theorem measureReal_confusionOutcome_tn_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} (hp₀ : 0 ≤ p₀)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .tn} =
      p₀ * P₀.real {x | f x ≤ θ} := by
  have hset : {ω | confusionOutcome f θ ω = .tn} = {x | f x ≤ θ} ×ˢ ({0} : Set (Fin 2)) := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [hset, measureReal_prod_zero_binaryClassLaw p₁ hp₀ P₀ P₁]

/-- Probability of a false positive under `binaryClassLaw`. -/
theorem measureReal_confusionOutcome_fp_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} (hp₀ : 0 ≤ p₀)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fp} =
      p₀ * P₀.real {x | θ < f x} := by
  have hset : {ω | confusionOutcome f θ ω = .fp} = {x | θ < f x} ×ˢ ({0} : Set (Fin 2)) := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [hset, measureReal_prod_zero_binaryClassLaw p₁ hp₀ P₀ P₁]

/-- Probability of a false negative under `binaryClassLaw`. -/
theorem measureReal_confusionOutcome_fn_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} (hp₁ : 0 ≤ p₁)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fn} =
      p₁ * P₁.real {x | f x ≤ θ} := by
  have hset : {ω | confusionOutcome f θ ω = .fn} = {x | f x ≤ θ} ×ˢ ({1} : Set (Fin 2)) := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [hset, measureReal_prod_one_binaryClassLaw p₀ hp₁ P₀ P₁]

/-- Probability of a true positive under `binaryClassLaw`. -/
theorem measureReal_confusionOutcome_tp_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} (hp₁ : 0 ≤ p₁)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .tp} =
      p₁ * P₁.real {x | θ < f x} := by
  have hset : {ω | confusionOutcome f θ ω = .tp} = {x | θ < f x} ×ˢ ({1} : Set (Fin 2)) := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [hset, measureReal_prod_one_binaryClassLaw p₀ hp₁ P₀ P₁]

/-- The false positive and true negative probabilities under `binaryClassLaw` sum to $p_0$. -/
theorem measureReal_fp_add_tn_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₀] (hp₀ : 0 ≤ p₀)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fp} +
        (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .tn} = p₀ := by
  have hcompl : ({x : EuclideanSpace ℝ (Fin n) | f x ≤ θ} : Set _) = {x | θ < f x}ᶜ := by
    ext x
    simp [not_lt]
  rw [measureReal_confusionOutcome_fp_binaryClassLaw hp₀,
    measureReal_confusionOutcome_tn_binaryClassLaw hp₀, ← mul_add, hcompl,
    probReal_add_probReal_compl (measurableSet_lt measurable_const hf), mul_one]

/-- The true positive and false negative probabilities under `binaryClassLaw` sum to $p_1$. -/
theorem measureReal_tp_add_fn_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁] (hp₁ : 0 ≤ p₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (θ : ℝ) :
    (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .tp} +
        (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fn} = p₁ := by
  have hcompl : ({x : EuclideanSpace ℝ (Fin n) | f x ≤ θ} : Set _) = {x | θ < f x}ᶜ := by
    ext x
    simp [not_lt]
  rw [measureReal_confusionOutcome_tp_binaryClassLaw hp₁,
    measureReal_confusionOutcome_fn_binaryClassLaw hp₁, ← mul_add, hcompl,
    probReal_add_probReal_compl (measurableSet_lt measurable_const hf), mul_one]

/-- False positive rate $\mathrm{FPR}(\theta) = \mathbb{P}(M_\theta = \mathrm{FP}) /
(\mathbb{P}(M_\theta = \mathrm{FP}) + \mathbb{P}(M_\theta = \mathrm{TN}))$. -/
def fpr {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) : ℝ :=
  P.real {ω | confusionOutcome f θ ω = .fp} /
    (P.real {ω | confusionOutcome f θ ω = .fp} + P.real {ω | confusionOutcome f θ ω = .tn})

/-- True positive rate $\mathrm{TPR}(\theta) = \mathbb{P}(M_\theta = \mathrm{TP}) /
(\mathbb{P}(M_\theta = \mathrm{TP}) + \mathbb{P}(M_\theta = \mathrm{FN}))$. -/
def tpr {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) : ℝ :=
  P.real {ω | confusionOutcome f θ ω = .tp} /
    (P.real {ω | confusionOutcome f θ ω = .tp} + P.real {ω | confusionOutcome f θ ω = .fn})

/-- Defining formula for `fpr`. -/
theorem fpr_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    fpr P f θ = P.real {ω | confusionOutcome f θ ω = .fp} /
      (P.real {ω | confusionOutcome f θ ω = .fp} + P.real {ω | confusionOutcome f θ ω = .tn}) := by
  rfl

/-- Defining formula for `tpr`. -/
theorem tpr_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    tpr P f θ = P.real {ω | confusionOutcome f θ ω = .tp} /
      (P.real {ω | confusionOutcome f θ ω = .tp} + P.real {ω | confusionOutcome f θ ω = .fn}) := by
  rfl

/-- The false positive rate is always nonnegative. -/
theorem fpr_nonneg {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    0 ≤ fpr P f θ :=
  div_nonneg measureReal_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)

/-- The false positive rate never exceeds $1$. -/
theorem fpr_le_one {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    fpr P f θ ≤ 1 := by
  rw [fpr]
  rcases eq_or_lt_of_le (add_nonneg (measureReal_nonneg (μ := P))
      (measureReal_nonneg (μ := P))) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right measureReal_nonneg)

/-- The true positive rate is always nonnegative. -/
theorem tpr_nonneg {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    0 ≤ tpr P f θ :=
  div_nonneg measureReal_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)

/-- The true positive rate never exceeds $1$. -/
theorem tpr_le_one {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    tpr P f θ ≤ 1 := by
  rw [tpr]
  rcases eq_or_lt_of_le (add_nonneg (measureReal_nonneg (μ := P))
      (measureReal_nonneg (μ := P))) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right measureReal_nonneg)

/-- Under `binaryClassLaw` with $p_0 > 0$,
$\mathrm{FPR}(\theta) = P_0(\{x \mid f(x) > \theta\})$. -/
theorem fpr_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₀] (hp₀ : 0 < p₀)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (θ : ℝ) :
    fpr (binaryClassLaw p₀ p₁ P₀ P₁) f θ = P₀.real {x | θ < f x} := by
  rw [fpr, measureReal_fp_add_tn_binaryClassLaw hp₀.le hf,
    measureReal_confusionOutcome_fp_binaryClassLaw hp₀.le, mul_div_cancel_left₀ _ hp₀.ne']

/-- Under `binaryClassLaw` with $p_1 > 0$,
$\mathrm{TPR}(\theta) = P_1(\{x \mid f(x) > \theta\})$. -/
theorem tpr_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁] (hp₁ : 0 < p₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (θ : ℝ) :
    tpr (binaryClassLaw p₀ p₁ P₀ P₁) f θ = P₁.real {x | θ < f x} := by
  rw [tpr, measureReal_tp_add_fn_binaryClassLaw hp₁.le hf,
    measureReal_confusionOutcome_tp_binaryClassLaw hp₁.le, mul_div_cancel_left₀ _ hp₁.ne']

/-- $\mathrm{FPR}(\theta)$ is antitone in the threshold $\theta$. -/
theorem antitone_fpr_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₀] (hp₀ : 0 < p₀)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Antitone (fpr (binaryClassLaw p₀ p₁ P₀ P₁) f) := by
  intro θ₁ θ₂ hθ
  rw [fpr_binaryClassLaw hp₀ hf, fpr_binaryClassLaw hp₀ hf]
  exact measureReal_mono fun x (hx : θ₂ < f x) ↦ lt_of_le_of_lt hθ hx

/-- $\mathrm{TPR}(\theta)$ is antitone in the threshold $\theta$. -/
theorem antitone_tpr_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁] (hp₁ : 0 < p₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Antitone (tpr (binaryClassLaw p₀ p₁ P₀ P₁) f) := by
  intro θ₁ θ₂ hθ
  rw [tpr_binaryClassLaw hp₁ hf, tpr_binaryClassLaw hp₁ hf]
  exact measureReal_mono fun x (hx : θ₂ < f x) ↦ lt_of_le_of_lt hθ hx

/-- Ideal reference-point equivalence for any joint feature-label measure $P$ with positive class
masses: $\mathrm{FPR}(\theta) = 0$ and $\mathrm{TPR}(\theta) = 1$ simultaneously if and only if
both error probabilities $\mathbb{P}(M_\theta = \mathrm{FP})$ and
$\mathbb{P}(M_\theta = \mathrm{FN})$ vanish. -/
theorem fpr_eq_zero_and_tpr_eq_one_iff {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (hneg : 0 < P.real {ω | confusionOutcome f θ ω = .fp} +
      P.real {ω | confusionOutcome f θ ω = .tn})
    (hpos : 0 < P.real {ω | confusionOutcome f θ ω = .tp} +
      P.real {ω | confusionOutcome f θ ω = .fn}) :
    fpr P f θ = 0 ∧ tpr P f θ = 1 ↔
      P.real {ω | confusionOutcome f θ ω = .fp} = 0 ∧
        P.real {ω | confusionOutcome f θ ω = .fn} = 0 := by
  rw [fpr, tpr, div_eq_zero_iff, div_eq_one_iff_eq hpos.ne']
  constructor
  · rintro ⟨hfp | hden0, htp⟩
    · exact ⟨hfp, by linarith⟩
    · exact absurd hden0 hneg.ne'
  · rintro ⟨hfp, hfn⟩
    exact ⟨Or.inl hfp, by linarith⟩

/-- Ideal reference-point equivalence under `binaryClassLaw`: for $p_0, p_1 > 0$,
$\mathrm{FPR}(\theta) = 0$ and $\mathrm{TPR}(\theta) = 1$ simultaneously if and only if both error
probabilities $\mathbb{P}(M_\theta = \mathrm{FP})$ and $\mathbb{P}(M_\theta = \mathrm{FN})$
vanish. -/
theorem fpr_eq_zero_and_tpr_eq_one_iff_binaryClassLaw {n : ℕ} {p₀ p₁ : ℝ}
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (θ : ℝ) :
    fpr (binaryClassLaw p₀ p₁ P₀ P₁) f θ = 0 ∧
        tpr (binaryClassLaw p₀ p₁ P₀ P₁) f θ = 1 ↔
      (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fp} = 0 ∧
        (binaryClassLaw p₀ p₁ P₀ P₁).real {ω | confusionOutcome f θ ω = .fn} = 0 := by
  have hsum₀ := measureReal_fp_add_tn_binaryClassLaw (p₁ := p₁) (P₀ := P₀) (P₁ := P₁)
    hp₀.le hf θ
  have hsum₁ := measureReal_tp_add_fn_binaryClassLaw (p₀ := p₀) (P₀ := P₀) (P₁ := P₁)
    hp₁.le hf θ
  exact fpr_eq_zero_and_tpr_eq_one_iff (binaryClassLaw p₀ p₁ P₀ P₁) f θ
    (hsum₀.symm ▸ hp₀) (hsum₁.symm ▸ hp₁)

/-- Receiver operating characteristic (ROC) curve set $\{(\mathrm{FPR}(\theta),
\mathrm{TPR}(\theta)) \mid \theta \in \Theta\} \subseteq \mathbb{R}^2$. -/
def rocCurveSet {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ θ ∈ Θ, q = (fpr P f θ, tpr P f θ)}

/-- Defining formula for `rocCurveSet`. -/
theorem rocCurveSet_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) :
    rocCurveSet P f Θ = {q | ∃ θ ∈ Θ, q = (fpr P f θ, tpr P f θ)} := by
  rfl

/-- Membership characterization for `rocCurveSet`. -/
@[simp, grind =]
theorem mem_rocCurveSet_iff {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) (q : ℝ × ℝ) :
    q ∈ rocCurveSet P f Θ ↔ ∃ θ ∈ Θ, q = (fpr P f θ, tpr P f θ) := by
  rfl

/-- `rocCurveSet` is the image of $\Theta$ under $\theta \mapsto (\mathrm{FPR}(\theta),
\mathrm{TPR}(\theta))$. -/
theorem rocCurveSet_eq_image {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) :
    rocCurveSet P f Θ = (fun θ ↦ (fpr P f θ, tpr P f θ)) '' Θ := by
  ext q
  simp [rocCurveSet, eq_comm]

/-! ### LDA classifier score, affine parameters, half-spaces, and mixture law -/

/-- LDA log-density ratio score $f_{\mathrm{LDA}}(x) = \log (\phi_1(x) / \phi_0(x))$ for common
covariance matrix $S$ and class means $\mu_0, \mu_1$. -/
def ldaScore {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ S x /
    TauCeti.Probability.multivariateGaussianPDFReal μ₀ S x)

/-- Threshold space $\Theta_{\mathrm{LDA}} = \mathbb{R}$ for the LDA classifier family. -/
def ldaThresholdSpace : Set ℝ :=
  Set.univ

/-- Defining formula for `ldaScore`. -/
theorem ldaScore_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ldaScore μ₀ μ₁ S x =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ S x /
        TauCeti.Probability.multivariateGaussianPDFReal μ₀ S x) := by
  rfl

/-- Defining formula for `ldaThresholdSpace`. -/
theorem ldaThresholdSpace_def : ldaThresholdSpace = Set.univ := by
  rfl

/-- Every real threshold belongs to `ldaThresholdSpace`. -/
@[simp]
theorem mem_ldaThresholdSpace (θ : ℝ) : θ ∈ ldaThresholdSpace :=
  trivial

/-- Measurability of `ldaScore` for all parameters $\mu_0, \mu_1, S$. -/
@[fun_prop]
theorem measurable_ldaScore {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (ldaScore μ₀ μ₁ S) := by
  unfold ldaScore
  fun_prop

/-- Normal vector parameter $\alpha = S^{-1}(\mu_1 - \mu_0)$ of the LDA decision boundary. -/
def ldaAlpha {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  S⁻¹.toEuclideanLin (μ₁ - μ₀)

/-- Intercept parameter $\beta = \frac{1}{2}(\langle \mu_0, S^{-1}\mu_0 \rangle -
\langle \mu_1, S^{-1}\mu_1 \rangle)$ of the LDA decision boundary. -/
def ldaBeta {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2) * (⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫ - ⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫)

/-- Defining formula for `ldaAlpha`. -/
theorem ldaAlpha_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ldaAlpha μ₀ μ₁ S = S⁻¹.toEuclideanLin (μ₁ - μ₀) := by
  rfl

/-- Defining formula for `ldaBeta`. -/
theorem ldaBeta_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ldaBeta μ₀ μ₁ S = (1 / 2) * (⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫ - ⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫) := by
  rfl

private theorem inv_toEuclideanLin_symm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪S⁻¹.toEuclideanLin u, v⟫ = ⟪u, S⁻¹.toEuclideanLin v⟫ := by
  have hadj : (S⁻¹.toEuclideanLin).adjoint = S⁻¹.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.inv.eq]
  rw [← LinearMap.adjoint_inner_right, hadj]

/-- When $S$ is positive definite, $\alpha = S^{-1}(\mu_1 - \mu_0)$ vanishes if and only if the
two class means coincide. -/
theorem ldaAlpha_eq_zero_iff {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ldaAlpha μ₀ μ₁ S = 0 ↔ μ₁ = μ₀ := by
  have hmul : S * S⁻¹ = 1 := S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [ldaAlpha]
  constructor
  · intro h
    have hsub : μ₁ - μ₀ = 0 := by
      calc μ₁ - μ₀ = (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (μ₁ - μ₀) := by simp
        _ = (S * S⁻¹).toEuclideanLin (μ₁ - μ₀) := by rw [hmul]
        _ = S.toEuclideanLin (S⁻¹.toEuclideanLin (μ₁ - μ₀)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = 0 := by rw [h, map_zero]
    exact sub_eq_zero.mp hsub
  · rintro rfl
    simp

/-- For positive-definite $S$ and distinct class means $\mu_1 \neq \mu_0$, the LDA normal vector
$\alpha$ is nonzero. -/
theorem ldaAlpha_ne_zero {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hμ : μ₁ ≠ μ₀) :
    ldaAlpha μ₀ μ₁ S ≠ 0 :=
  mt (ldaAlpha_eq_zero_iff hS).mp hμ

/-- Quadratic-linear expansion of the LDA log-density ratio for positive-definite covariance
$S$. -/
theorem ldaScore_eq_quad {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ldaScore μ₀ μ₁ S x =
      ⟪μ₁ - μ₀, S⁻¹.toEuclideanLin x⟫ +
        (1 / 2) * (⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫ - ⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫) := by
  have hdet : 0 < S.det := hS.det_pos
  set c : ℝ := (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc : c ≠ 0 := by positivity
  rw [ldaScore, TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change Real.log (c * Real.exp (-⟪x - μ₁, S⁻¹.toEuclideanLin (x - μ₁)⟫ / 2) /
    (c * Real.exp (-⟪x - μ₀, S⁻¹.toEuclideanLin (x - μ₀)⟫ / 2))) = _
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, Real.log_exp]
  have expand (μ : EuclideanSpace ℝ (Fin n)) :
      ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
        ⟪x, S⁻¹.toEuclideanLin x⟫ - 2 * ⟪μ, S⁻¹.toEuclideanLin x⟫ +
          ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    have hsymm : ⟪x, S⁻¹.toEuclideanLin μ⟫ = ⟪μ, S⁻¹.toEuclideanLin x⟫ := by
      rw [← inv_toEuclideanLin_symm hS.isHermitian, real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]
    ring
  rw [expand μ₁, expand μ₀, inner_sub_left]
  ring

/-- Affine representation $f_{\mathrm{LDA}}(x) = \langle \alpha, x \rangle + \beta$ for
positive-definite covariance $S$. -/
theorem ldaScore_eq_inner_ldaAlpha_add_ldaBeta {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ldaScore μ₀ μ₁ S x = ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S := by
  rw [ldaScore_eq_quad μ₀ μ₁ hS x, ldaAlpha, ldaBeta, inv_toEuclideanLin_symm hS.isHermitian]

/-- Evaluation of $\langle \alpha, \mu_0 \rangle + \beta$ in terms of the Mahalanobis separation
$\langle \alpha, \mu_1 - \mu_0 \rangle$. -/
theorem inner_ldaAlpha_left_add_ldaBeta {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S =
      -(1 / 2) * ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ := by
  have hsymm : ⟪μ₁, S⁻¹.toEuclideanLin μ₀⟫ = ⟪μ₀, S⁻¹.toEuclideanLin μ₁⟫ := by
    rw [← inv_toEuclideanLin_symm hS.isHermitian, real_inner_comm]
  rw [ldaAlpha, ldaBeta, inv_toEuclideanLin_symm hS.isHermitian,
    inv_toEuclideanLin_symm hS.isHermitian (μ₁ - μ₀), map_sub, inner_sub_left, inner_sub_left,
    inner_sub_right, inner_sub_right, hsymm]
  ring

/-- Evaluation of $\langle \alpha, \mu_1 \rangle + \beta$ in terms of the Mahalanobis separation
$\langle \alpha, \mu_1 - \mu_0 \rangle$. -/
theorem inner_ldaAlpha_right_add_ldaBeta {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S =
      (1 / 2) * ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ := by
  have hsymm : ⟪μ₁, S⁻¹.toEuclideanLin μ₀⟫ = ⟪μ₀, S⁻¹.toEuclideanLin μ₁⟫ := by
    rw [← inv_toEuclideanLin_symm hS.isHermitian, real_inner_comm]
  rw [ldaAlpha, ldaBeta, inv_toEuclideanLin_symm hS.isHermitian,
    inv_toEuclideanLin_symm hS.isHermitian (μ₁ - μ₀), map_sub, inner_sub_left, inner_sub_left,
    inner_sub_right, inner_sub_right, hsymm]
  ring

/-- Positive LDA decision half-space $H_1(\theta) = \{x \in \mathbb{R}^n \mid
\langle \alpha, x \rangle + \beta > \theta\}$. -/
def ldaPosHalfspace {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | θ < ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S}

/-- Negative LDA decision half-space $H_0(\theta) = \{x \in \mathbb{R}^n \mid
\langle \alpha, x \rangle + \beta < \theta\}$. -/
def ldaNegHalfspace {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S < θ}

/-- Defining formula for `ldaPosHalfspace`. -/
theorem ldaPosHalfspace_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    ldaPosHalfspace μ₀ μ₁ S θ = {x | θ < ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S} := by
  rfl

/-- Defining formula for `ldaNegHalfspace`. -/
theorem ldaNegHalfspace_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    ldaNegHalfspace μ₀ μ₁ S θ = {x | ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S < θ} := by
  rfl

/-- Membership characterization for `ldaPosHalfspace`. -/
@[simp, grind =]
theorem mem_ldaPosHalfspace_iff {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ldaPosHalfspace μ₀ μ₁ S θ ↔ θ < ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S := by
  rfl

/-- Membership characterization for `ldaNegHalfspace`. -/
@[simp, grind =]
theorem mem_ldaNegHalfspace_iff {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ldaNegHalfspace μ₀ μ₁ S θ ↔ ⟪ldaAlpha μ₀ μ₁ S, x⟫ + ldaBeta μ₀ μ₁ S < θ := by
  rfl

/-- Joint feature-label law under the LDA assumption $P_0 = \mathcal{N}(\mu_0, S)$ and
$P_1 = \mathcal{N}(\mu_1, S)$. -/
def ldaLaw {n : ℕ} (p₀ p₁ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : Measure (EuclideanSpace ℝ (Fin n) × Fin 2) :=
  binaryClassLaw p₀ p₁ (multivariateGaussian μ₀ S) (multivariateGaussian μ₁ S)

/-- Defining formula for `ldaLaw`. -/
theorem ldaLaw_def {n : ℕ} (p₀ p₁ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ldaLaw p₀ p₁ μ₀ μ₁ S =
      binaryClassLaw p₀ p₁ (multivariateGaussian μ₀ S) (multivariateGaussian μ₁ S) := by
  rfl

/-- When $p_0, p_1 \ge 0$ with $p_0 + p_1 = 1$, `ldaLaw` is a probability measure. -/
theorem isProbabilityMeasure_ldaLaw {n : ℕ} {p₀ p₁ : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp : p₀ + p₁ = 1) :
    IsProbabilityMeasure (ldaLaw p₀ p₁ μ₀ μ₁ S) :=
  isProbabilityMeasure_binaryClassLaw hp₀ hp₁ hp

/-- The multivariate Gaussian density is integrable over $\mathbb{R}^n$ when $S$ is positive
definite. -/
theorem integrable_multivariateGaussianPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume := by
  refine TauCeti.Probability.integrable_of_eq_withDensity (ν := multivariateGaussian μ S) ?_
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- The multivariate Gaussian density is integrable on every subset of $\mathbb{R}^n$ when $S$ is
positive definite. -/
theorem integrableOn_multivariateGaussianPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (s : Set (EuclideanSpace ℝ (Fin n))) :
    IntegrableOn (TauCeti.Probability.multivariateGaussianPDFReal μ S) s volume :=
  (integrable_multivariateGaussianPDFReal μ hS).integrableOn

private theorem inner_pos_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    0 < ⟪α, S.toEuclideanLin α⟫ := by
  have hα' : α.ofLp ≠ 0 := fun h ↦ hα (PiLp.ext (congrFun h))
  have hpos := hS.re_dotProduct_pos hα'
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm] using hpos

private theorem measureReal_multivariateGaussian_eq_setIntegral {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    (multivariateGaussian μ S).real s =
      ∫ x in s, TauCeti.Probability.multivariateGaussianPDFReal μ S x := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    TauCeti.Probability.multivariateGaussianPDF_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S)) hs
    (integrableOn_multivariateGaussianPDFReal μ hS s).aemeasurable

private theorem measure_hyperplane_multivariateGaussian_eq_zero {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) (c : ℝ) :
    multivariateGaussian μ S {x | ⟪α, x⟫ = c} = 0 := by
  have hpre : ({x : EuclideanSpace ℝ (Fin n) | ⟪α, x⟫ = c} : Set _) =
      (fun x ↦ ⟪α, x⟫) ⁻¹' ({c} : Set ℝ) := rfl
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪α, x⟫) := by fun_prop
  have hv : (⟪α, S.toEuclideanLin α⟫).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (inner_pos_of_posDef hS hα)).ne'
  have : NullSingletonClass (gaussianReal ⟪α, μ⟫ (⟪α, S.toEuclideanLin α⟫).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  rw [hpre, ← Measure.map_apply hm (measurableSet_singleton c),
    TauCeti.Probability.map_inner_multivariateGaussian μ α hS.posSemidef, measure_singleton]

private theorem measureReal_closedHalfspace_eq_openHalfspace {n : ℕ}
    (μ μ₀ μ₁ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (multivariateGaussian μ S).real {x | ldaScore μ₀ μ₁ S x ≤ θ} =
      (multivariateGaussian μ S).real (ldaNegHalfspace μ₀ μ₁ S θ) := by
  apply measureReal_congr
  have hsub : {x | ldaScore μ₀ μ₁ S x ≤ θ} \ ldaNegHalfspace μ₀ μ₁ S θ ⊆
      {x | ⟪ldaAlpha μ₀ μ₁ S, x⟫ = θ - ldaBeta μ₀ μ₁ S} := by
    intro x ⟨hx₁, hx₂⟩
    rw [Set.mem_ofPred_eq, ldaScore_eq_inner_ldaAlpha_add_ldaBeta μ₀ μ₁ hS x] at hx₁
    rw [mem_ldaNegHalfspace_iff, not_lt] at hx₂
    rw [Set.mem_ofPred_eq]
    linarith
  have hnull : multivariateGaussian μ S
      ({x | ldaScore μ₀ μ₁ S x ≤ θ} \ ldaNegHalfspace μ₀ μ₁ S θ) = 0 :=
    measure_mono_null hsub (measure_hyperplane_multivariateGaussian_eq_zero μ hS
      (ldaAlpha_ne_zero hS hμ) _)
  have hsub' : ldaNegHalfspace μ₀ μ₁ S θ ⊆ {x | ldaScore μ₀ μ₁ S x ≤ θ} := by
    intro x hx
    rw [Set.mem_ofPred_eq, ldaScore_eq_inner_ldaAlpha_add_ldaBeta μ₀ μ₁ hS x]
    exact (mem_ldaNegHalfspace_iff μ₀ μ₁ S θ x).mp hx |>.le
  exact (ae_subset.mpr hnull).antisymm hsub'.eventuallySubset

/-- Integral representation $\mathbb{P}(M_\theta = \mathrm{TN}) = p_0 \int_{H_0(\theta)} \phi_0(x)
\,dx$ under the LDA model. -/
theorem measureReal_tn_ldaLaw_eq_integral {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 ≤ p₀) (hS : S.PosDef) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tn} =
      p₀ * ∫ x in ldaNegHalfspace μ₀ μ₁ S θ,
        TauCeti.Probability.multivariateGaussianPDFReal μ₀ S x := by
  have hm : MeasurableSet (ldaNegHalfspace μ₀ μ₁ S θ) :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [ldaLaw, measureReal_confusionOutcome_tn_binaryClassLaw hp₀,
    measureReal_closedHalfspace_eq_openHalfspace μ₀ μ₀ μ₁ hS hμ θ,
    measureReal_multivariateGaussian_eq_setIntegral μ₀ hS hm]

/-- Integral representation $\mathbb{P}(M_\theta = \mathrm{FP}) = p_0 \int_{H_1(\theta)} \phi_0(x)
\,dx$ under the LDA model. -/
theorem measureReal_fp_ldaLaw_eq_integral {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 ≤ p₀) (hS : S.PosDef) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fp} =
      p₀ * ∫ x in ldaPosHalfspace μ₀ μ₁ S θ,
        TauCeti.Probability.multivariateGaussianPDFReal μ₀ S x := by
  have hset : {x | θ < ldaScore μ₀ μ₁ S x} = ldaPosHalfspace μ₀ μ₁ S θ := by
    ext x
    simp [ldaPosHalfspace, ldaScore_eq_inner_ldaAlpha_add_ldaBeta μ₀ μ₁ hS x]
  have hm : MeasurableSet (ldaPosHalfspace μ₀ μ₁ S θ) :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [ldaLaw, measureReal_confusionOutcome_fp_binaryClassLaw hp₀, hset,
    measureReal_multivariateGaussian_eq_setIntegral μ₀ hS hm]

/-- Integral representation $\mathbb{P}(M_\theta = \mathrm{FN}) = p_1 \int_{H_0(\theta)} \phi_1(x)
\,dx$ under the LDA model. -/
theorem measureReal_fn_ldaLaw_eq_integral {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hp₁ : 0 ≤ p₁) (hS : S.PosDef) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fn} =
      p₁ * ∫ x in ldaNegHalfspace μ₀ μ₁ S θ,
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S x := by
  have hm : MeasurableSet (ldaNegHalfspace μ₀ μ₁ S θ) :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [ldaLaw, measureReal_confusionOutcome_fn_binaryClassLaw hp₁,
    measureReal_closedHalfspace_eq_openHalfspace μ₁ μ₀ μ₁ hS hμ θ,
    measureReal_multivariateGaussian_eq_setIntegral μ₁ hS hm]

/-- Integral representation $\mathbb{P}(M_\theta = \mathrm{TP}) = p_1 \int_{H_1(\theta)} \phi_1(x)
\,dx$ under the LDA model. -/
theorem measureReal_tp_ldaLaw_eq_integral {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hp₁ : 0 ≤ p₁) (hS : S.PosDef) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tp} =
      p₁ * ∫ x in ldaPosHalfspace μ₀ μ₁ S θ,
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S x := by
  have hset : {x | θ < ldaScore μ₀ μ₁ S x} = ldaPosHalfspace μ₀ μ₁ S θ := by
    ext x
    simp [ldaPosHalfspace, ldaScore_eq_inner_ldaAlpha_add_ldaBeta μ₀ μ₁ hS x]
  have hm : MeasurableSet (ldaPosHalfspace μ₀ μ₁ S θ) :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [ldaLaw, measureReal_confusionOutcome_tp_binaryClassLaw hp₁, hset,
    measureReal_multivariateGaussian_eq_setIntegral μ₁ hS hm]

/-! ### Orthogonal spectral decomposition and quadratic-norm identities -/

/-- Orthogonal spectral decomposition $S = Q \Lambda Q^T$, where $Q$ is an orthogonal matrix whose
columns are eigenvectors of $S$ and $\Lambda$ is diagonal with the corresponding eigenvalues. -/
def IsSpectralDecomp {n : ℕ} (S Q Λ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Λ.IsDiag ∧
    (∀ j : Fin n, S *ᵥ Q.col j = Λ j j • Q.col j) ∧ S = Q * Λ * Qᵀ

/-- Defining formula for `IsSpectralDecomp`. -/
theorem isSpectralDecomp_def {n : ℕ} (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    IsSpectralDecomp S Q Λ =
      (Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Λ.IsDiag ∧
        (∀ j : Fin n, S *ᵥ Q.col j = Λ j j • Q.col j) ∧ S = Q * Λ * Qᵀ) := by
  rfl

/-- Logical characterization of `IsSpectralDecomp`. -/
@[simp, grind =]
theorem isSpectralDecomp_iff {n : ℕ} (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    IsSpectralDecomp S Q Λ ↔
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Λ.IsDiag ∧
        (∀ j : Fin n, S *ᵥ Q.col j = Λ j j • Q.col j) ∧ S = Q * Λ * Qᵀ := by
  rfl

/-- Orthogonality of $Q$ in a spectral decomposition. -/
theorem IsSpectralDecomp.orthogonal {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectralDecomp S Q Λ) : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  h.1

/-- Diagonality of $\Lambda$ in a spectral decomposition. -/
theorem IsSpectralDecomp.isDiag {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectralDecomp S Q Λ) : Λ.IsDiag :=
  h.2.1

/-- Column-eigenvector equation $S Q_{\cdot j} = \Lambda_{jj} Q_{\cdot j}$ of a spectral
decomposition. -/
theorem IsSpectralDecomp.mulVec_col {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectralDecomp S Q Λ) (j : Fin n) : S *ᵥ Q.col j = Λ j j • Q.col j :=
  h.2.2.1 j

/-- Matrix factorization $S = Q \Lambda Q^T$ of a spectral decomposition. -/
theorem IsSpectralDecomp.eq_mul {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSpectralDecomp S Q Λ) : S = Q * Λ * Qᵀ :=
  h.2.2.2

private theorem transpose_mul_self_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ

/-- Any factorization $S = Q \Lambda Q^T$ with $Q$ orthogonal and $\Lambda$ diagonal automatically
satisfies the column-eigenvector equations and defines an `IsSpectralDecomp`. -/
theorem isSpectralDecomp_of_orthogonal_isDiag_eq {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hΛ : Λ.IsDiag) (hS : S = Q * Λ * Qᵀ) :
    IsSpectralDecomp S Q Λ := by
  refine ⟨hQ, hΛ, fun j ↦ ?_, hS⟩
  have hQmul : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hQ
  have hcol : Q.col j = Q *ᵥ Pi.single j 1 := (Matrix.mulVec_single_one Q j).symm
  have hdiag : Λ *ᵥ Pi.single j 1 = Λ j j • Pi.single j 1 := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, hΛ hij]
  calc S *ᵥ Q.col j
      = (Q * Λ * Qᵀ) *ᵥ (Q *ᵥ Pi.single j 1) := by rw [hS, hcol]
    _ = (Q * Λ * (Qᵀ * Q)) *ᵥ Pi.single j 1 := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Q *ᵥ (Λ *ᵥ Pi.single j 1) := by
      rw [hQmul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    _ = Λ j j • Q.col j := by rw [hdiag, Matrix.mulVec_smul, ← hcol]

/-- Canonical spectral decomposition of any real symmetric (`IsHermitian`) matrix via
`Matrix.IsHermitian.eigenvectorUnitary` and `Matrix.IsHermitian.eigenvalues`. -/
theorem isSpectralDecomp_eigenvectorUnitary {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    IsSpectralDecomp S (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.diagonal hS.eigenvalues) := by
  refine isSpectralDecomp_of_orthogonal_isDiag_eq hS.eigenvectorUnitary.prop
    (Matrix.isDiag_diagonal _) ?_
  have hspec := hS.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec

/-- If $S$ is positive semidefinite and $S = Q \Lambda Q^T$ is a spectral decomposition, then
$\Lambda$ is positive semidefinite. -/
theorem IsSpectralDecomp.posSemidef_diag {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hspec : IsSpectralDecomp S Q Λ) :
    Λ.PosSemidef := by
  have hQ₁ : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hspec.orthogonal
  have hΛeq : Λ = Qᴴ * S * Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hspec.eq_mul]
    exact (calc Qᵀ * (Q * Λ * Qᵀ) * Q
        = (Qᵀ * Q) * Λ * (Qᵀ * Q) := by simp [Matrix.mul_assoc]
      _ = Λ := by rw [hQ₁, Matrix.one_mul, Matrix.mul_one]).symm
  rw [hΛeq]
  exact hS.conjTranspose_mul_mul_same Q

/-- If $S$ is positive definite and $S = Q \Lambda Q^T$ is a spectral decomposition, then every
diagonal eigenvalue $\Lambda_{ii}$ is strictly positive. -/
theorem IsSpectralDecomp.diag_pos {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) (i : Fin n) :
    0 < Λ i i := by
  have hQ₁ : Qᵀ * Q = 1 := transpose_mul_self_of_mem_orthogonalGroup hspec.orthogonal
  have hne : Q *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by
    intro h0
    have h : (Qᵀ *ᵥ (Q *ᵥ Pi.single i (1 : ℝ))) i = (Qᵀ *ᵥ 0) i :=
      congrFun (congrArg (Qᵀ *ᵥ ·) h0) i
    rw [Matrix.mulVec_mulVec, hQ₁, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    simp at h
  have hpos := hS.re_dotProduct_pos hne
  have hcol : Q *ᵥ Pi.single i (1 : ℝ) = Q.col i := Matrix.mulVec_single_one Q i
  have hnorm : Q.col i ⬝ᵥ Q.col i = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using
      congrFun (congrFun hQ₁ i) i
  rw [hcol, hspec.mulVec_col i, dotProduct_smul, smul_eq_mul, star_trivial, hnorm, mul_one] at hpos
  simpa using hpos

/-- For a spectral decomposition $S = Q \Lambda Q^T$ of a positive-semidefinite matrix $S$, the
continuous functional calculus square root `CFC.sqrt Λ` coincides with the entrywise diagonal
square-root matrix $\mathrm{diag}(\sqrt{\Lambda_{ii}})$. -/
theorem IsSpectralDecomp.cfc_sqrt_eq_diagonal {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hspec : IsSpectralDecomp S Q Λ) :
    CFC.sqrt Λ = Matrix.diagonal (fun i ↦ √(Λ i i)) := by
  have hΛ : Λ.PosSemidef := hspec.posSemidef_diag hS
  have hdiag_nn : ∀ i : Fin n, 0 ≤ Λ i i := fun _ ↦ hΛ.diag_nonneg
  have hD : (Matrix.diagonal (fun i ↦ √(Λ i i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (Λ i i)
  refine (CFC.sqrt_eq_iff Λ (Matrix.diagonal (fun i ↦ √(Λ i i))) hΛ.nonneg hD.nonneg).mpr ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hdiag_nn i)]
  · simp [hij, hspec.isDiag hij]

/-- Fundamental spectral norm-squared identity $\|\sqrt{\Lambda} Q^T \alpha\|^2 =
\langle \alpha, S \alpha \rangle$ for any positive-semidefinite matrix $S$. -/
theorem norm_sqrt_mul_transpose_toEuclideanLin_sq {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hspec : IsSpectralDecomp S Q Λ) (α : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖ ^ 2 = ⟪α, S.toEuclideanLin α⟫ := by
  have hΛ : Λ.PosSemidef := hspec.posSemidef_diag hS
  have hsqrtH : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Λ)).isHermitian.eq
  have hsq : CFC.sqrt Λ * CFC.sqrt Λ = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hprod : (CFC.sqrt Λ * Qᵀ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * (CFC.sqrt Λ * Qᵀ) = S := by
    rw [mul_one, Matrix.conjTranspose_mul, hsqrtH, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
    calc (Q * CFC.sqrt Λ) * (CFC.sqrt Λ * Qᵀ)
        = Q * (CFC.sqrt Λ * CFC.sqrt Λ) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * Λ * Qᵀ := by rw [hsq]
      _ = S := hspec.eq_mul.symm
  calc ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖ ^ 2
      = ⟪(CFC.sqrt Λ * Qᵀ).toEuclideanLin α,
          (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
            ((CFC.sqrt Λ * Qᵀ).toEuclideanLin α)⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp
    _ = ⟪α, ((CFC.sqrt Λ * Qᵀ)ᴴ * 1 * (CFC.sqrt Λ * Qᵀ)).toEuclideanLin α⟫ :=
        Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Λ * Qᵀ) 1 α
    _ = ⟪α, S.toEuclideanLin α⟫ := by rw [hprod]

/-- Spectral norm identity $\|\sqrt{\Lambda} Q^T \alpha\| = \sqrt{\langle \alpha, S \alpha
\rangle}$. -/
theorem norm_sqrt_mul_transpose_toEuclideanLin_eq {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hspec : IsSpectralDecomp S Q Λ) (α : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖ = √⟪α, S.toEuclideanLin α⟫ := by
  rw [← norm_sqrt_mul_transpose_toEuclideanLin_sq hS hspec α, Real.sqrt_sq (norm_nonneg _)]

/-- When $S$ is positive definite and $\alpha \neq 0$, $\|\sqrt{\Lambda} Q^T \alpha\| > 0$. -/
theorem norm_sqrt_mul_transpose_toEuclideanLin_pos {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) :
    0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖ := by
  rw [norm_sqrt_mul_transpose_toEuclideanLin_eq hS.posSemidef hspec α]
  exact Real.sqrt_pos.mpr (inner_pos_of_posDef hS hα)

/-- Mahalanobis separation identity $\langle \alpha, \mu_1 - \mu_0 \rangle =
\|\sqrt{\Lambda} Q^T \alpha\|^2$ for $\alpha = S^{-1}(\mu_1 - \mu_0)$. -/
theorem inner_ldaAlpha_sub_eq_norm_sq {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin n)) :
    ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ =
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ ^ 2 := by
  have hmul : S * S⁻¹ = 1 := S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [norm_sqrt_mul_transpose_toEuclideanLin_sq hS.posSemidef hspec (ldaAlpha μ₀ μ₁ S)]
  congr 1
  calc μ₁ - μ₀ = (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (μ₁ - μ₀) := by simp
    _ = (S * S⁻¹).toEuclideanLin (μ₁ - μ₀) := by rw [hmul]
    _ = S.toEuclideanLin (ldaAlpha μ₀ μ₁ S) := by
      simp [ldaAlpha, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Positivity of $\|\sqrt{\Lambda} Q^T \alpha\|$ for positive-definite $S$ and distinct class
means $\mu_1 \neq \mu_0$. -/
theorem norm_sqrt_ldaAlpha_pos {n : ℕ} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ₁ ≠ μ₀) :
    0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
  norm_sqrt_mul_transpose_toEuclideanLin_pos hS hspec (ldaAlpha_ne_zero hS hμ)

/-! ### Gaussian half-space integral, confusion distribution, and LDA error rates -/

/-- Closed-form integral of a positive-definite multivariate Gaussian density over an open
half-space $\{x \in \mathbb{R}^n \mid \langle \alpha, x \rangle + \beta < 0\}$ in terms of the
standard univariate normal cumulative distribution function $\Phi$. -/
theorem integral_halfspace_multivariateGaussianPDFReal {n : ℕ}
    (μ α : EuclideanSpace ℝ (Fin n)) (β : ℝ) {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) (hα : α ≠ 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | ⟪α, x⟫ + β < 0},
        TauCeti.Probability.multivariateGaussianPDFReal μ S x =
      cdf (gaussianReal 0 1) (-(⟪α, μ⟫ + β) / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖) := by
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪α, x⟫ + β < 0}
  have hHmeas : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hHpre : H = (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪α, x⟫) ⁻¹' Set.Iio (-β) := by
    ext x
    simp only [H, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  set v : ℝ≥0 := (⟪α, S.toEuclideanLin α⟫).toNNReal
  have hvpos : 0 < ⟪α, S.toEuclideanLin α⟫ := inner_pos_of_posDef hS hα
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hvpos).ne'
  have : NullSingletonClass (gaussianReal ⟪α, μ⟫ v) := nullSingletonClass_gaussianReal hv
  have hsqrt : √(v : ℝ) = ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖ := by
    rw [Real.coe_toNNReal _ hvpos.le,
      ← norm_sqrt_mul_transpose_toEuclideanLin_eq hS.posSemidef hspec α]
  rw [← measureReal_multivariateGaussian_eq_setIntegral μ hS hHmeas, hHpre,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    TauCeti.Probability.map_inner_multivariateGaussian μ α hS.posSemidef,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ⟪α, μ⟫ hv (-β), hsqrt]
  congr 2
  ring

/-- Random-variable density form of the Gaussian half-space integral for a random vector $X$ having
multivariate normal law $\mathcal{N}(\mu, S)$. -/
theorem integral_halfspace_pdf_of_hasLaw_multivariateGaussian {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (μ α : EuclideanSpace ℝ (Fin n)) (β : ℝ) {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) (hα : α ≠ 0)
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | ⟪α, x⟫ + β < 0}, (pdf X P volume x).toReal =
      cdf (gaussianReal 0 1) (-(⟪α, μ⟫ + β) / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖) := by
  have hae : (fun x ↦ (pdf X P volume x).toReal) =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDFReal μ S := by
    have hpdf :=
      TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hS hX
    filter_upwards [hpdf] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
  rw [setIntegral_congr_ae (measurableSet_lt (by fun_prop) measurable_const)
    (hae.mono fun _ hx _ ↦ hx)]
  exact integral_halfspace_multivariateGaussianPDFReal μ α β hS hspec hα

/-- Probability that a multivariate normal random vector $X \sim \mathcal{N}(\mu, S)$ lies in the
open half-space $\{x \in \mathbb{R}^n \mid \langle \alpha, x \rangle + \beta < 0\}$. -/
theorem prob_halfspace_of_hasLaw_multivariateGaussian {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (μ α : EuclideanSpace ℝ (Fin n)) (β : ℝ) {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ) (hα : α ≠ 0)
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    P.real {ω | ⟪α, X ω⟫ + β < 0} =
      cdf (gaussianReal 0 1) (-(⟪α, μ⟫ + β) / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖) := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪α, x⟫ + β < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [hX.measureReal_eq (p := fun x ↦ ⟪α, x⟫ + β < 0) hmeas,
    measureReal_multivariateGaussian_eq_setIntegral μ hS hmeas,
    integral_halfspace_multivariateGaussianPDFReal μ α β hS hspec hα]

/-- Closed-form probability $\mathbb{P}(M_\theta = \mathrm{TN})$ under the LDA model. -/
theorem measureReal_tn_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 ≤ p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tn} =
      p₀ * cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  have hset : ldaNegHalfspace μ₀ μ₁ S θ =
      {x | ⟪ldaAlpha μ₀ μ₁ S, x⟫ + (ldaBeta μ₀ μ₁ S - θ) < 0} := by
    ext x
    simp only [ldaNegHalfspace, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [measureReal_tn_ldaLaw_eq_integral hp₀ hS hμ θ, hset,
    integral_halfspace_multivariateGaussianPDFReal μ₀ (ldaAlpha μ₀ μ₁ S) (ldaBeta μ₀ μ₁ S - θ)
      hS hspec (ldaAlpha_ne_zero hS hμ), add_sub_assoc]

/-- Closed-form probability $\mathbb{P}(M_\theta = \mathrm{FP})$ under the LDA model. -/
theorem measureReal_fp_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 ≤ p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fp} =
      p₀ * (1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) := by
  have hsum := measureReal_fp_add_tn_binaryClassLaw (p₁ := p₁)
    (P₀ := multivariateGaussian μ₀ S) (P₁ := multivariateGaussian μ₁ S) hp₀
    (measurable_ldaScore μ₀ μ₁ S) θ
  rw [← ldaLaw_def, measureReal_tn_ldaLaw hp₀ hS hspec hμ θ] at hsum
  linarith

/-- Closed-form probability $\mathbb{P}(M_\theta = \mathrm{FN})$ under the LDA model. -/
theorem measureReal_fn_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 ≤ p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fn} =
      p₁ * cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  have hset : ldaNegHalfspace μ₀ μ₁ S θ =
      {x | ⟪ldaAlpha μ₀ μ₁ S, x⟫ + (ldaBeta μ₀ μ₁ S - θ) < 0} := by
    ext x
    simp only [ldaNegHalfspace, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [measureReal_fn_ldaLaw_eq_integral hp₁ hS hμ θ, hset,
    integral_halfspace_multivariateGaussianPDFReal μ₁ (ldaAlpha μ₀ μ₁ S) (ldaBeta μ₀ μ₁ S - θ)
      hS hspec (ldaAlpha_ne_zero hS hμ), add_sub_assoc]

/-- Closed-form probability $\mathbb{P}(M_\theta = \mathrm{TP})$ under the LDA model. -/
theorem measureReal_tp_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 ≤ p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tp} =
      p₁ * (1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) := by
  have hsum := measureReal_tp_add_fn_binaryClassLaw (p₀ := p₀)
    (P₀ := multivariateGaussian μ₀ S) (P₁ := multivariateGaussian μ₁ S) hp₁
    (measurable_ldaScore μ₀ μ₁ S) θ
  rw [← ldaLaw_def, measureReal_fn_ldaLaw hp₁ hS hspec hμ θ] at hsum
  linarith

/-- Complete distribution of the confusion-scenario random variable $M_\theta$ across
$\mathrm{TN}, \mathrm{FP}, \mathrm{FN}, \mathrm{TP}$ under the LDA model. -/
theorem confusionOutcome_distribution_ldaLaw {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tn} =
        p₀ * cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) ∧
      (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fp} =
        p₀ * (1 - cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) ∧
      (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .fn} =
        p₁ * cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) ∧
      (ldaLaw p₀ p₁ μ₀ μ₁ S).real {ω | confusionOutcome (ldaScore μ₀ μ₁ S) θ ω = .tp} =
        p₁ * (1 - cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) :=
  ⟨measureReal_tn_ldaLaw hp₀ hS hspec hμ θ,
    measureReal_fp_ldaLaw hp₀ hS hspec hμ θ,
    measureReal_fn_ldaLaw hp₁ hS hspec hμ θ,
    measureReal_tp_ldaLaw hp₁ hS hspec hμ θ⟩

/-- Closed-form false positive rate $\mathrm{FPR}(\theta)$ of the LDA classifier. -/
theorem fpr_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ =
      1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  rw [fpr, ldaLaw_def, measureReal_fp_add_tn_binaryClassLaw hp₀.le (measurable_ldaScore μ₀ μ₁ S),
    ← ldaLaw_def, measureReal_fp_ldaLaw hp₀.le hS hspec hμ θ, mul_div_cancel_left₀ _ hp₀.ne']

/-- Closed-form true positive rate $\mathrm{TPR}(\theta)$ of the LDA classifier. -/
theorem tpr_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ =
      1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  rw [tpr, ldaLaw_def, measureReal_tp_add_fn_binaryClassLaw hp₁.le (measurable_ldaScore μ₀ μ₁ S),
    ← ldaLaw_def, measureReal_tp_ldaLaw hp₁.le hS hspec hμ θ, mul_div_cancel_left₀ _ hp₁.ne']

end Papers.arxiv_2507_18307
