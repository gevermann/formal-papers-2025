module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Motivating Gaussian Example and General Testing Framework (`arXiv:2512.19843v1`, Sections 2–3.2)

This module formalizes Section 2 (the two-sided Gaussian $t$-test motivating example and two-point
likelihood-ratio equivalence) and Sections 3.1–3.2 (the general hypothesis testing problem, space
$\Phi$ of randomized tests bridged to `ProbabilityTheory.IsRandomizedTest`, level-$\alpha$ test set
$\Phi_\alpha$, rejection probability bridged to `ProbabilityTheory.testPower`, power difference,
weighted average power $\mathrm{WAP}$, Neyman–Pearson tests, mixture densities, and
least-favorable distributions) of Ketz, McCloskey, and Scherer (2025),
*"Numerical Analysis of Test Optimality"*.

## Main declarations

- `Papers.arxiv_2512_19843.gaussianDensity`: unit-variance Gaussian density bridged to
  `ProbabilityTheory.gaussianPDFReal`.
- `Papers.arxiv_2512_19843.twoPointGaussianLR`: two-point Gaussian likelihood ratio
  `((1 - ω₁) f(y; -1) + ω₁ f(y; 1)) / f(y; 0)` and equal-weight identity
  `twoPointGaussianLR_half_eq_exp_mul_cosh`.
- `Papers.arxiv_2512_19843.twoSidedGaussianTest`: indicator `1{|y| > z}` and equivalence
  `twoPointGaussianLRTest_half_eq_twoSidedGaussianTest`, plus positivity of the normal quantile
  `ProbabilityTheory.stdNormalUpperQuantile (α / 2)`.
- `Papers.arxiv_2512_19843.testSet`, `Papers.arxiv_2512_19843.rejectionProb`,
  `Papers.arxiv_2512_19843.levelTestSet`, `Papers.arxiv_2512_19843.powerDiff`,
  `Papers.arxiv_2512_19843.wap`: testing framework bridged to `ProbabilityTheory.IsRandomizedTest`
  and `ProbabilityTheory.testPower`.
- `Papers.arxiv_2512_19843.npDensityTest`, `Papers.arxiv_2512_19843.npDensityTestFn`,
  `Papers.arxiv_2512_19843.mixDensity`, `Papers.arxiv_2512_19843.IsLeastFavorableMix`,
  `Papers.arxiv_2512_19843.IsLeastFavorableDist`: Neyman–Pearson mixture tests and
  least-favorable null distributions.

## Source correspondence

- Section 2 (`\label{sec:intuition}`, lines 259–281): `gaussianDensity`,
  `gaussianDensity_eq_gaussianPDFReal`, `twoPointGaussianLR`,
  `twoPointGaussianLR_half_eq_exp_mul_cosh`, `twoPointGaussianLR_half_lt_iff_lt_abs`,
  `twoSidedGaussianTest`, `twoPointGaussianLRTest_half_eq_twoSidedGaussianTest`.
- Section 3.1 (`\label{sec: testing problem}`, lines 326–335): `testSet`, `rejectionProb`,
  `levelTestSet`, `powerDiff`.
- Section 3.2 (`\label{sec: WAP optimality}`, `\eqref{WAP criterion}`, `\eqref{eq:NP test}`,
  lines 336–359): `wap`, `npDensityTest`, `npDensityTestFn`, `mixDensity`, `IsLeastFavorableMix`,
  `IsLeastFavorableDist`, `IsLeastFavorableMix.maximizes_wap_diff`.

## Formalization Notes

None.
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_19843

/-! ### Section 2: Two-Sided Gaussian $t$-Test Motivating Example -/

/-- The probability density function $f(y; \mu) = (2\pi)^{-1/2} \exp(-(y - \mu)^2 / 2)$ of a
univariate Gaussian $\mathcal{N}(\mu, 1)$ distribution with mean $\mu$ and unit variance. -/
def gaussianDensity (μ y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - μ) ^ 2 / 2)

theorem gaussianDensity_def (μ y : ℝ) :
    gaussianDensity μ y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - μ) ^ 2 / 2) := by rfl

/-- `gaussianDensity μ y` agrees everywhere with Mathlib's canonical Gaussian density
`ProbabilityTheory.gaussianPDFReal μ 1 y`. -/
@[simp, grind =]
theorem gaussianDensity_eq_gaussianPDFReal (μ y : ℝ) :
    gaussianDensity μ y = ProbabilityTheory.gaussianPDFReal μ 1 y := by
  simp [gaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def]

/-- The Gaussian density $f(y; \mu)$ is strictly positive for all $\mu, y \in \mathbb{R}$. -/
theorem gaussianDensity_pos (μ y : ℝ) : 0 < gaussianDensity μ y := by
  rw [gaussianDensity_def]
  positivity

/-- The Gaussian density $f(\cdot; \mu)$ is Borel measurable. -/
theorem measurable_gaussianDensity (μ : ℝ) : Measurable (gaussianDensity μ) := by
  simpa only [funext (gaussianDensity_eq_gaussianPDFReal μ)] using
    ProbabilityTheory.measurable_gaussianPDFReal μ 1

/-- The Gaussian density $f(\cdot; \mu)$ is integrable against Lebesgue measure. -/
theorem integrable_gaussianDensity (μ : ℝ) : Integrable (gaussianDensity μ) volume := by
  simpa only [funext (gaussianDensity_eq_gaussianPDFReal μ)] using
    ProbabilityTheory.integrable_gaussianPDFReal μ 1

/-- The Gaussian density $f(\cdot; \mu)$ integrates to $1$ over $\mathbb{R}$. -/
theorem integral_gaussianDensity (μ : ℝ) : ∫ y, gaussianDensity μ y ∂volume = 1 := by
  simpa only [gaussianDensity_eq_gaussianPDFReal] using
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ one_ne_zero

/-- Reflection symmetry $f(-y; \mu) = f(y; -\mu)$ of the unit-variance Gaussian density. -/
theorem gaussianDensity_neg_eq (μ y : ℝ) :
    gaussianDensity μ (-y) = gaussianDensity (-μ) y := by
  simp only [gaussianDensity_def]
  congr 2
  ring

/-- The likelihood ratio
$\mathrm{LR}(y) = ((1 - \omega_1) f(y; -1) + \omega_1 f(y; 1)) / f(y; 0)$
for testing $H_0 : \beta = 0$ against the two-point Gaussian mixture alternative
$(1 - \omega_1)\mathcal{N}(-1, 1) + \omega_1 \mathcal{N}(1, 1)$ in Section 2. -/
def twoPointGaussianLR (ω₁ y : ℝ) : ℝ :=
  ((1 - ω₁) * gaussianDensity (-1) y + ω₁ * gaussianDensity 1 y) / gaussianDensity 0 y

theorem twoPointGaussianLR_def (ω₁ y : ℝ) :
    twoPointGaussianLR ω₁ y =
      ((1 - ω₁) * gaussianDensity (-1) y + ω₁ * gaussianDensity 1 y) / gaussianDensity 0 y := by
  rfl

/-- Explicit exponential representation of the two-point Gaussian likelihood ratio:
$\mathrm{LR}(y) = e^{-1/2} ((1 - \omega_1) e^{-y} + \omega_1 e^{y})$. -/
theorem twoPointGaussianLR_eq_exp_mul (ω₁ y : ℝ) :
    twoPointGaussianLR ω₁ y =
      Real.exp (-1 / 2) * ((1 - ω₁) * Real.exp (-y) + ω₁ * Real.exp y) := by
  rw [twoPointGaussianLR_def, gaussianDensity_def, gaussianDensity_def, gaussianDensity_def]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  have hexp0 : Real.exp (-(y - 0) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  have h1 : (-(y - -1) ^ 2 / 2) = (-1 / 2) + (-y) + (-(y - 0) ^ 2 / 2) := by ring
  have h2 : (-(y - 1) ^ 2 / 2) = (-1 / 2) + y + (-(y - 0) ^ 2 / 2) := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  field_simp

/-- At equal weights $\omega_1 = 1/2$, the two-point Gaussian likelihood ratio simplifies to
$\mathrm{LR}(y) = e^{-1/2} \cosh(y)$. -/
theorem twoPointGaussianLR_half_eq_exp_mul_cosh (y : ℝ) :
    twoPointGaussianLR (1 / 2) y = Real.exp (-1 / 2) * Real.cosh y := by
  rw [twoPointGaussianLR_eq_exp_mul, Real.cosh_eq]
  ring

/-- The equal-weight two-point Gaussian likelihood ratio is an even function of $y$. -/
theorem twoPointGaussianLR_half_even (y : ℝ) :
    twoPointGaussianLR (1 / 2) (-y) = twoPointGaussianLR (1 / 2) y := by
  rw [twoPointGaussianLR_half_eq_exp_mul_cosh, twoPointGaussianLR_half_eq_exp_mul_cosh,
    Real.cosh_neg]

private lemma cosh_lt_cosh_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a < Real.cosh b ↔ a < b := by
  have hdiff : Real.cosh b - Real.cosh a =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add]
    have ha_exp : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hb_exp : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (Real.exp b + Real.exp (-b)) / 2 - (Real.exp a + Real.exp (-a)) / 2
          = (Real.exp b + 1 * Real.exp (-b) - (Real.exp a + 1 * Real.exp (-a))) / 2 := by ring
      _ = (Real.exp b + (Real.exp a * Real.exp (-a)) * Real.exp (-b) -
            (Real.exp a + (Real.exp b * Real.exp (-b)) * Real.exp (-a))) / 2 := by
          rw [ha_exp, hb_exp]
      _ = (Real.exp b - Real.exp a) * (1 - Real.exp (-a) * Real.exp (-b)) / 2 := by ring
  constructor
  · intro hlt
    by_contra! hle
    have hexp_le : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr hle
    have hsum_nonneg : -(a + b) ≤ 0 := by linarith
    have hexp_sum_le : Real.exp (-(a + b)) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr hsum_nonneg
    have hsub_nonpos : Real.cosh b - Real.cosh a ≤ 0 := by
      rw [hdiff]
      have h1 : Real.exp b - Real.exp a ≤ 0 := sub_nonpos.mpr hexp_le
      have h2 : 0 ≤ 1 - Real.exp (-(a + b)) := sub_nonneg.mpr hexp_sum_le
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) (by positivity)
    linarith
  · intro hlt
    have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hlt
    have hsum_neg : -(a + b) < 0 := by linarith
    have hexp_sum_lt : Real.exp (-(a + b)) < 1 := by
      simpa using Real.exp_lt_exp.mpr hsum_neg
    have hsub_pos : 0 < Real.cosh b - Real.cosh a := by
      rw [hdiff]
      have h1 : 0 < Real.exp b - Real.exp a := sub_pos.mpr hexp_lt
      have h2 : 0 < 1 - Real.exp (-(a + b)) := sub_pos.mpr hexp_sum_lt
      positivity
    linarith

/-- For a nonnegative threshold $z \ge 0$, the equal-weight two-point Gaussian likelihood ratio
at $y$ exceeds its value at $z$ if and only if $z < |y|$. -/
theorem twoPointGaussianLR_half_lt_iff_lt_abs {z y : ℝ} (hz : 0 ≤ z) :
    twoPointGaussianLR (1 / 2) z < twoPointGaussianLR (1 / 2) y ↔ z < |y| := by
  rw [twoPointGaussianLR_half_eq_exp_mul_cosh, twoPointGaussianLR_half_eq_exp_mul_cosh,
    ← Real.cosh_abs y, mul_lt_mul_iff_right₀ (Real.exp_pos _)]
  exact cosh_lt_cosh_iff_of_nonneg hz (abs_nonneg y)

/-- The standard two-sided Gaussian $t$-test indicator $\varphi(y) = \mathbf{1}\{|y| > z\}$
with critical value $z$. -/
def twoSidedGaussianTest (z y : ℝ) : ℝ :=
  if z < |y| then 1 else 0

theorem twoSidedGaussianTest_def (z y : ℝ) :
    twoSidedGaussianTest z y = if z < |y| then 1 else 0 := by rfl

@[simp, grind =]
theorem twoSidedGaussianTest_apply (z y : ℝ) :
    twoSidedGaussianTest z y = if z < |y| then 1 else 0 := by rfl

/-- The two-sided Gaussian $t$-test is a randomized test (`ProbabilityTheory.IsRandomizedTest`). -/
theorem isRandomizedTest_twoSidedGaussianTest (z : ℝ) :
    ProbabilityTheory.IsRandomizedTest (twoSidedGaussianTest z) := by
  rw [ProbabilityTheory.isRandomizedTest_iff]
  refine ⟨?_, fun y ↦ ?_⟩
  · have hm : MeasurableSet {y : ℝ | z < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    simpa only [funext (twoSidedGaussianTest_apply z)] using
      Measurable.ite hm measurable_const measurable_const
  · simp only [twoSidedGaussianTest_apply]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- The two-sided Gaussian $t$-test is symmetric in the observation $y$. -/
theorem twoSidedGaussianTest_even (z y : ℝ) :
    twoSidedGaussianTest z (-y) = twoSidedGaussianTest z y := by
  simp [twoSidedGaussianTest_apply]

/-- For $z \ge 0$, the equal-weight ($\omega_1 = 1/2$) two-point Gaussian likelihood-ratio test
with critical value $\mathrm{cv} = \mathrm{LR}_{1/2}(z)$ coincides identically with the two-sided
Gaussian $t$-test $\mathbf{1}\{|y| > z\}$. -/
theorem twoPointGaussianLRTest_half_eq_twoSidedGaussianTest {z : ℝ} (hz : 0 ≤ z) (y : ℝ) :
    (if twoPointGaussianLR (1 / 2) z < twoPointGaussianLR (1 / 2) y then (1 : ℝ) else 0) =
      twoSidedGaussianTest z y := by
  rw [twoSidedGaussianTest_apply]
  exact if_congr (twoPointGaussianLR_half_lt_iff_lt_abs hz) rfl rfl

/-- For $\alpha \in (0, 1)$, the two-sided critical value $z_{1 - \alpha/2}$ is
strictly positive. -/
theorem stdNormalUpperQuantile_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < ProbabilityTheory.stdNormalUpperQuantile (α / 2) := by
  rw [ProbabilityTheory.stdNormalUpperQuantile_apply,
    ← ProbabilityTheory.stdNormalQuantile_one_half]
  exact ProbabilityTheory.strictMonoOn_stdNormalQuantile
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-! ### Section 3.1: General Hypothesis Testing Problem -/

/-- The set $\Phi$ of measurable randomized hypothesis tests $\varphi : \mathcal{Y} \to [0, 1]$ on
a measurable sample space $\mathcal{Y}$, identified with `ProbabilityTheory.IsRandomizedTest`. -/
def testSet (Y : Type*) [MeasurableSpace Y] : Set (Y → ℝ) :=
  {φ | ProbabilityTheory.IsRandomizedTest φ}

theorem testSet_def (Y : Type*) [MeasurableSpace Y] :
    testSet Y = {φ | ProbabilityTheory.IsRandomizedTest φ} := by rfl

@[simp, grind =]
theorem mem_testSet_iff {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ} :
    φ ∈ testSet Y ↔ Measurable φ ∧ ∀ y, φ y ∈ Set.Icc 0 1 := by
  change ProbabilityTheory.IsRandomizedTest φ ↔ _
  exact ProbabilityTheory.isRandomizedTest_iff

theorem isRandomizedTest_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) : ProbabilityTheory.IsRandomizedTest φ :=
  (ProbabilityTheory.isRandomizedTest_iff).mpr ((mem_testSet_iff).mp hφ)

theorem measurable_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) : Measurable φ :=
  (isRandomizedTest_of_mem_testSet hφ).measurable

theorem mem_Icc_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) (y : Y) : φ y ∈ Set.Icc 0 1 :=
  (isRandomizedTest_of_mem_testSet hφ).mem_Icc y

theorem nonneg_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) (y : Y) : 0 ≤ φ y :=
  (isRandomizedTest_of_mem_testSet hφ).nonneg y

theorem le_one_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) (y : Y) : φ y ≤ 1 :=
  (isRandomizedTest_of_mem_testSet hφ).le_one y

theorem norm_le_one_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) (y : Y) : ‖φ y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_testSet hφ y)]
  exact le_one_of_mem_testSet hφ y

/-- Every constant test taking values in $[0, 1]$ belongs to $\Phi$. -/
theorem const_mem_testSet (Y : Type*) [MeasurableSpace Y] {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    (fun _ ↦ c) ∈ testSet Y :=
  (mem_testSet_iff).mpr ⟨measurable_const, fun _ ↦ hc⟩

/-- The identically zero test belongs to $\Phi$. -/
theorem zero_mem_testSet (Y : Type*) [MeasurableSpace Y] : (0 : Y → ℝ) ∈ testSet Y :=
  const_mem_testSet Y ⟨le_rfl, zero_le_one⟩

/-- The identically one test belongs to $\Phi$. -/
theorem one_mem_testSet (Y : Type*) [MeasurableSpace Y] : (1 : Y → ℝ) ∈ testSet Y :=
  const_mem_testSet Y ⟨zero_le_one, le_rfl⟩

/-- The space $\Phi$ of measurable tests is nonempty. -/
theorem nonempty_testSet (Y : Type*) [MeasurableSpace Y] : (testSet Y).Nonempty :=
  ⟨0, zero_mem_testSet Y⟩

/-- The space $\Phi$ of measurable tests is convex. -/
theorem convex_testSet (Y : Type*) [MeasurableSpace Y] : Convex ℝ (testSet Y) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [mem_testSet_iff] at hφ₁ hφ₂ ⊢
  refine ⟨(hφ₁.1.const_mul a).add (hφ₂.1.const_mul b), fun y ↦ ?_⟩
  exact convex_Icc (0 : ℝ) 1 (hφ₁.2 y) (hφ₂.2 y) ha hb hab

/-- The product of any test $\varphi \in \Phi$ with a $\nu$-integrable function $g$ is
$\nu$-integrable. -/
theorem integrable_mul_of_mem_testSet {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {φ g : Y → ℝ} (hφ : φ ∈ testSet Y) (hg : Integrable g ν) :
    Integrable (fun y ↦ φ y * g y) ν :=
  hg.bdd_mul (measurable_of_mem_testSet hφ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_le_one_of_mem_testSet hφ))

/-- The rejection probability $\beta_\varphi(\theta) = \int \varphi(y) f_\theta(y) \, d\nu(y)$ of a
test $\varphi$ under the parameter value $\theta \in \Theta$ with density $f_\theta$ relative to
$\nu$. -/
def rejectionProb {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ : Y → ℝ) (θ : Θ) : ℝ :=
  ∫ y, φ y * f θ y ∂ν

theorem rejectionProb_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ : Y → ℝ) (θ : Θ) :
    rejectionProb ν f φ θ = ∫ y, φ y * f θ y ∂ν := by rfl

/-- Bridge to `ProbabilityTheory.testPower`: for any measurable nonnegative density $f_\theta$,
the rejection probability equals `ProbabilityTheory.testPower φ (ν.withDensity ...)`. -/
theorem rejectionProb_eq_testPower_withDensity {Y Θ : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ : Θ} (hf_meas : Measurable (f θ))
    (hf_nonneg : ∀ y, 0 ≤ f θ y) (φ : Y → ℝ) :
    rejectionProb ν f φ θ =
      ProbabilityTheory.testPower φ (ν.withDensity fun y ↦ ENNReal.ofReal (f θ y)) :=
  (ProbabilityTheory.testPower_withDensity_ofReal ν hf_meas hf_nonneg φ).symm

@[simp, grind =]
theorem rejectionProb_zero {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ : Θ) : rejectionProb ν f 0 θ = 0 := by
  simp [rejectionProb_def]

theorem rejectionProb_one {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ : Θ) : rejectionProb ν f 1 θ = ∫ y, f θ y ∂ν := by
  simp [rejectionProb_def]

theorem rejectionProb_const {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (c : ℝ) (θ : Θ) :
    rejectionProb ν f (fun _ ↦ c) θ = c * ∫ y, f θ y ∂ν := by
  rw [rejectionProb_def, ← integral_const_mul]

/-- The rejection probability of any test $\varphi \in \Phi$ against an almost-everywhere
nonnegative density $f_\theta$ is nonnegative. -/
theorem rejectionProb_nonneg {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ : Y → ℝ} {θ : Θ} (hφ : φ ∈ testSet Y)
    (hf : ∀ᵐ y ∂ν, 0 ≤ f θ y) : 0 ≤ rejectionProb ν f φ θ := by
  rw [rejectionProb_def]
  exact integral_nonneg_of_ae (hf.mono fun y hy ↦ mul_nonneg (nonneg_of_mem_testSet hφ y) hy)

/-- The rejection probability of any test $\varphi \in \Phi$ against an integrable,
almost-everywhere nonnegative density $f_\theta$ is bounded above by $\int f_\theta \, d\nu$. -/
theorem rejectionProb_le_integral {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ : Y → ℝ} {θ : Θ} (hφ : φ ∈ testSet Y)
    (hf_nonneg : ∀ᵐ y ∂ν, 0 ≤ f θ y) (hf_int : Integrable (f θ) ν) :
    rejectionProb ν f φ θ ≤ ∫ y, f θ y ∂ν := by
  rw [rejectionProb_def]
  refine integral_mono_ae (integrable_mul_of_mem_testSet hφ hf_int) hf_int ?_
  exact hf_nonneg.mono fun y hy ↦ mul_le_of_le_one_left hy (le_one_of_mem_testSet hφ y)

/-- When $f_\theta$ is a probability density relative to $\nu$, the rejection probability of any
test $\varphi \in \Phi$ lies in $[0, 1]$. -/
theorem rejectionProb_mem_Icc {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ : Y → ℝ} {θ : Θ} (hφ : φ ∈ testSet Y)
    (hf_nonneg : ∀ᵐ y ∂ν, 0 ≤ f θ y) (hf_int : Integrable (f θ) ν)
    (hf_one : ∫ y, f θ y ∂ν = 1) : rejectionProb ν f φ θ ∈ Set.Icc 0 1 := by
  refine ⟨rejectionProb_nonneg hφ hf_nonneg, ?_⟩
  simpa [hf_one] using rejectionProb_le_integral hφ hf_nonneg hf_int

/-- The set $\Phi_\alpha$ of level-$\alpha$ tests: measurable functions
$\varphi : \mathcal{Y} \to [0, 1]$ satisfying the uniform size constraint
$\int \varphi f_\theta \, d\nu \le \alpha$ for all $\theta \in \Theta_0$. -/
def levelTestSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ)
    (Θ₀ : Set Θ) (α : ℝ) : Set (Y → ℝ) :=
  {φ ∈ testSet Y | ∀ θ ∈ Θ₀, rejectionProb ν f φ θ ≤ α}

theorem levelTestSet_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ)
    (Θ₀ : Set Θ) (α : ℝ) :
    levelTestSet ν f Θ₀ α = {φ ∈ testSet Y | ∀ θ ∈ Θ₀, rejectionProb ν f φ θ ≤ α} := by rfl

@[simp, grind =]
theorem mem_levelTestSet_iff {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ : Y → ℝ} :
    φ ∈ levelTestSet ν f Θ₀ α ↔ φ ∈ testSet Y ∧ ∀ θ ∈ Θ₀, rejectionProb ν f φ θ ≤ α := by
  rfl

theorem levelTestSet_subset_testSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) :
    levelTestSet ν f Θ₀ α ⊆ testSet Y :=
  fun _ hφ ↦ hφ.1

/-- For $\alpha \ge 0$, the identically zero test belongs to $\Phi_\alpha$. -/
theorem zero_mem_levelTestSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) {α : ℝ} (hα : 0 ≤ α) :
    (0 : Y → ℝ) ∈ levelTestSet ν f Θ₀ α :=
  ⟨zero_mem_testSet Y, fun θ _ ↦ by simpa using hα⟩

/-- A constant test $c \in [0, 1]$ with $c \le \alpha$ belongs to $\Phi_\alpha$ whenever every
null density $f_\theta$ ($\theta \in \Theta_0$) integrates to $1$. -/
theorem const_mem_levelTestSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) {c α : ℝ} (hc : c ∈ Set.Icc 0 1) (hcα : c ≤ α)
    (hf : ∀ θ ∈ Θ₀, ∫ y, f θ y ∂ν = 1) :
    (fun _ ↦ c) ∈ levelTestSet ν f Θ₀ α := by
  refine ⟨const_mem_testSet Y hc, fun θ hθ ↦ ?_⟩
  rw [rejectionProb_const, hf θ hθ, mul_one]
  exact hcα

/-- For $\alpha \ge 0$, the level-$\alpha$ test set $\Phi_\alpha$ is nonempty. -/
theorem nonempty_levelTestSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) {α : ℝ} (hα : 0 ≤ α) :
    (levelTestSet ν f Θ₀ α).Nonempty :=
  ⟨0, zero_mem_levelTestSet ν f Θ₀ hα⟩

/-- When each null density $f_\theta$ ($\theta \in \Theta_0$) is $\nu$-integrable, the
level-$\alpha$ test set $\Phi_\alpha$ is convex. -/
theorem convex_levelTestSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (hf : ∀ θ ∈ Θ₀, Integrable (f θ) ν) :
    Convex ℝ (levelTestSet ν f Θ₀ α) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine ⟨convex_testSet Y hφ₁.1 hφ₂.1 ha hb hab, fun θ hθ ↦ ?_⟩
  have hint₁ : Integrable (fun y ↦ φ₁ y * f θ y) ν :=
    integrable_mul_of_mem_testSet hφ₁.1 (hf θ hθ)
  have hint₂ : Integrable (fun y ↦ φ₂ y * f θ y) ν :=
    integrable_mul_of_mem_testSet hφ₂.1 (hf θ hθ)
  have hlin : rejectionProb ν f (a • φ₁ + b • φ₂) θ =
      a * rejectionProb ν f φ₁ θ + b * rejectionProb ν f φ₂ θ := by
    simp only [rejectionProb_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hfun : (fun y ↦ (a * φ₁ y + b * φ₂ y) * f θ y) =
        (fun y ↦ a * (φ₁ y * f θ y) + b * (φ₂ y * f θ y)) := by
      ext y; ring
    rw [hfun, integral_add (hint₁.const_mul a) (hint₂.const_mul b),
      integral_const_mul, integral_const_mul]
  rw [hlin]
  calc
    a * rejectionProb ν f φ₁ θ + b * rejectionProb ν f φ₂ θ
        ≤ a * α + b * α :=
      add_le_add (mul_le_mul_of_nonneg_left (hφ₁.2 θ hθ) ha)
        (mul_le_mul_of_nonneg_left (hφ₂.2 θ hθ) hb)
    _ = (a + b) * α := by ring
    _ = α := by rw [hab, one_mul]

/-- Intersection decomposition $\Phi_\alpha = \Phi \cap \bigcap_{\theta \in \Theta_0}
\{\varphi : \beta_\varphi(\theta) \le \alpha\}$ from Appendix A.2 (line 1207). -/
theorem levelTestSet_eq_biInter {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) :
    levelTestSet ν f Θ₀ α = testSet Y ∩ ⋂ θ ∈ Θ₀, {φ | rejectionProb ν f φ θ ≤ α} := by
  ext φ
  simp [levelTestSet_def]

/-- The power difference $\int (\varphi(y) - \varphi_{ah}(y)) f_\theta(y) \, d\nu(y)$ between a
candidate test $\varphi$ and a reference ad hoc test $\varphi_{ah}$ at parameter $\theta$. -/
def powerDiff {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_ah φ : Y → ℝ) (θ : Θ) : ℝ :=
  ∫ y, (φ y - φ_ah y) * f θ y ∂ν

theorem powerDiff_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_ah φ : Y → ℝ) (θ : Θ) :
    powerDiff ν f φ_ah φ θ = ∫ y, (φ y - φ_ah y) * f θ y ∂ν := by rfl

@[simp, grind =]
theorem powerDiff_self {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_ah : Y → ℝ) (θ : Θ) :
    powerDiff ν f φ_ah φ_ah θ = 0 := by
  simp [powerDiff_def]

/-- For tests $\varphi_{ah}, \varphi \in \Phi$ and a $\nu$-integrable density $f_\theta$, the power
difference equals the difference of rejection probabilities
$\beta_\varphi(\theta) - \beta_{\varphi_{ah}}(\theta)$. -/
theorem powerDiff_eq_rejectionProb_sub {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ_ah φ : Y → ℝ} {θ : Θ} (hφ_ah : φ_ah ∈ testSet Y)
    (hφ : φ ∈ testSet Y) (hf : Integrable (f θ) ν) :
    powerDiff ν f φ_ah φ θ = rejectionProb ν f φ θ - rejectionProb ν f φ_ah θ := by
  simp only [powerDiff_def, rejectionProb_def, sub_mul]
  exact integral_sub (integrable_mul_of_mem_testSet hφ hf)
    (integrable_mul_of_mem_testSet hφ_ah hf)

/-- The absolute power difference between two tests in $\Phi$ against an integrable,
almost-everywhere nonnegative density $f_\theta$ is bounded by $\int f_\theta \, d\nu$. -/
theorem abs_powerDiff_le_integral {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ_ah φ : Y → ℝ} {θ : Θ} (hφ_ah : φ_ah ∈ testSet Y)
    (hφ : φ ∈ testSet Y) (hf_nonneg : ∀ᵐ y ∂ν, 0 ≤ f θ y)
    (hf_int : Integrable (f θ) ν) :
    |powerDiff ν f φ_ah φ θ| ≤ ∫ y, f θ y ∂ν := by
  rw [powerDiff_eq_rejectionProb_sub hφ_ah hφ hf_int]
  have h1 := rejectionProb_nonneg hφ hf_nonneg
  have h2 := rejectionProb_le_integral hφ hf_nonneg hf_int
  have h3 := rejectionProb_nonneg hφ_ah hf_nonneg
  have h4 := rejectionProb_le_integral hφ_ah hf_nonneg hf_int
  rw [abs_le]
  constructor <;> linarith

/-- When $f_\theta$ is a probability density relative to $\nu$, the power difference between any two
tests in $\Phi$ takes values in $[-1, 1]$. -/
theorem abs_powerDiff_le_one {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {φ_ah φ : Y → ℝ} {θ : Θ} (hφ_ah : φ_ah ∈ testSet Y)
    (hφ : φ ∈ testSet Y) (hf_nonneg : ∀ᵐ y ∂ν, 0 ≤ f θ y)
    (hf_int : Integrable (f θ) ν) (hf_one : ∫ y, f θ y ∂ν = 1) :
    |powerDiff ν f φ_ah φ θ| ≤ 1 := by
  simpa [hf_one] using abs_powerDiff_le_integral hφ_ah hφ hf_nonneg hf_int

/-! ### Section 3.2: Weighted Average Power, Neyman–Pearson Form, and LFD -/

/-- The weighted average power (WAP) criterion
$\mathrm{WAP}(\varphi) = \int \left(\int \varphi f_\theta \, d\nu\right) d\Omega(\theta)$
with respect to a weight measure $\Omega$ on the parameter space $\Theta$. -/
def wap {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Ω : Measure Θ) (φ : Y → ℝ) : ℝ :=
  ∫ θ, rejectionProb ν f φ θ ∂Ω

theorem wap_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Ω : Measure Θ) (φ : Y → ℝ) :
    wap ν f Ω φ = ∫ θ, rejectionProb ν f φ θ ∂Ω := by rfl

@[simp, grind =]
theorem wap_zero {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Ω : Measure Θ) : wap ν f Ω 0 = 0 := by
  simp [wap_def]

/-- The Neyman–Pearson test $\varphi_{\Lambda_\Omega, \Omega}$ with measurable tie-breaking
function $\varkappa : \mathcal{Y} \to [0, 1]$ on $\{y : g(y) = \mathrm{cv} \cdot h(y)\}$ (Lemma
3(2)). -/
def npDensityTestFn {Y : Type*} (g h : Y → ℝ) (cv : ℝ) (κ : Y → ℝ) (y : Y) : ℝ :=
  if cv * h y < g y then 1 else if g y = cv * h y then κ y else 0

theorem npDensityTestFn_def {Y : Type*} (g h : Y → ℝ) (cv : ℝ) (κ : Y → ℝ) (y : Y) :
    npDensityTestFn g h cv κ y =
      if cv * h y < g y then 1 else if g y = cv * h y then κ y else 0 := by rfl

@[simp, grind =]
theorem npDensityTestFn_apply {Y : Type*} (g h : Y → ℝ) (cv : ℝ) (κ : Y → ℝ) (y : Y) :
    npDensityTestFn g h cv κ y =
      if cv * h y < g y then 1 else if g y = cv * h y then κ y else 0 := by rfl

/-- The Neyman–Pearson test $\varphi_{\Lambda_\Omega, \Omega}$ with constant scalar tie-breaking
probability $\varkappa \in [0, 1]$ (equation `(4)`). -/
def npDensityTest {Y : Type*} (g h : Y → ℝ) (cv κ : ℝ) (y : Y) : ℝ :=
  npDensityTestFn g h cv (fun _ ↦ κ) y

theorem npDensityTest_def {Y : Type*} (g h : Y → ℝ) (cv κ : ℝ) (y : Y) :
    npDensityTest g h cv κ y =
      if cv * h y < g y then 1 else if g y = cv * h y then κ else 0 := by
  simp only [npDensityTest, npDensityTestFn_def]

@[simp, grind =]
theorem npDensityTest_apply {Y : Type*} (g h : Y → ℝ) (cv κ : ℝ) (y : Y) :
    npDensityTest g h cv κ y =
      if cv * h y < g y then 1 else if g y = cv * h y then κ else 0 := by
  exact npDensityTest_def g h cv κ y

/-- When $g, h$ are measurable and $\varkappa \in \Phi$, `npDensityTestFn g h cv κ ∈ Φ`. -/
theorem npDensityTestFn_mem_testSet {Y : Type*} [MeasurableSpace Y] {g h κ : Y → ℝ} {cv : ℝ}
    (hg : Measurable g) (hh : Measurable h) (hκ : κ ∈ testSet Y) :
    npDensityTestFn g h cv κ ∈ testSet Y := by
  rw [mem_testSet_iff]
  refine ⟨?_, fun y ↦ ?_⟩
  · have hlt : MeasurableSet {y | cv * h y < g y} :=
      measurableSet_lt (hh.const_mul cv) hg
    have heq : MeasurableSet {y | g y = cv * h y} :=
      measurableSet_eq_fun hg (hh.const_mul cv)
    simpa only [funext (npDensityTestFn_apply g h cv κ)] using
      Measurable.ite hlt measurable_const
        (Measurable.ite heq (measurable_of_mem_testSet hκ) measurable_const)
  · simp only [npDensityTestFn_apply]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact mem_Icc_of_mem_testSet hκ y
    · exact ⟨le_rfl, zero_le_one⟩

/-- When $g, h$ are measurable and $\varkappa \in [0, 1]$, `npDensityTest g h cv κ ∈ Φ`. -/
theorem npDensityTest_mem_testSet {Y : Type*} [MeasurableSpace Y] {g h : Y → ℝ} {cv κ : ℝ}
    (hg : Measurable g) (hh : Measurable h) (hκ : κ ∈ Set.Icc 0 1) :
    npDensityTest g h cv κ ∈ testSet Y := by
  change npDensityTestFn g h cv (fun _ ↦ κ) ∈ testSet Y
  exact npDensityTestFn_mem_testSet hg hh (const_mem_testSet Y hκ)

/-- Pointwise Neyman–Pearson inequality for `npDensityTestFn`: for any value
$\varphi(y) \in [0, 1]$, $(\varphi_{\mathrm{NP}}(y) - \varphi(y))(g(y) - \mathrm{cv} \cdot h(y))
\ge 0$. -/
theorem npDensityTestFn_pointwise_nonneg {Y : Type*} {g h κ φ : Y → ℝ} {cv : ℝ}
    (y : Y) (hφ : φ y ∈ Set.Icc 0 1) :
    0 ≤ (npDensityTestFn g h cv κ y - φ y) * (g y - cv * h y) := by
  simp only [npDensityTestFn_apply]
  split_ifs with hlt heq
  · exact mul_nonneg (sub_nonneg.mpr hφ.2) (sub_nonneg.mpr (le_of_lt hlt))
  · rw [heq, sub_self, mul_zero]
  · have hle : g y ≤ cv * h y := le_of_not_gt hlt
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hφ.1]) (sub_nonpos.mpr hle)

/-- Pointwise Neyman–Pearson inequality for scalar tie-breaking `npDensityTest`. -/
theorem npDensityTest_pointwise_nonneg {Y : Type*} {g h φ : Y → ℝ} {cv κ : ℝ}
    (y : Y) (hφ : φ y ∈ Set.Icc 0 1) :
    0 ≤ (npDensityTest g h cv κ y - φ y) * (g y - cv * h y) := by
  simpa only [npDensityTest_apply, npDensityTestFn_apply] using
    npDensityTestFn_pointwise_nonneg (g := g) (h := h) (κ := fun _ ↦ κ) (cv := cv) y hφ

/-- Integral Neyman–Pearson excess-power inequality for `npDensityTestFn`. -/
theorem npDensityTestFn_excess_power_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g h κ φ : Y → ℝ} (cv : ℝ) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g ν) (hh_int : Integrable h ν) (hκ : κ ∈ testSet Y)
    (hφ : φ ∈ testSet Y) :
    cv * (∫ y, npDensityTestFn g h cv κ y * h y ∂ν - ∫ y, φ y * h y ∂ν) ≤
      ∫ y, npDensityTestFn g h cv κ y * g y ∂ν - ∫ y, φ y * g y ∂ν := by
  have hnp : npDensityTestFn g h cv κ ∈ testSet Y := npDensityTestFn_mem_testSet hg_meas hh_meas hκ
  have hint_np_g := integrable_mul_of_mem_testSet hnp hg_int
  have hint_φ_g := integrable_mul_of_mem_testSet hφ hg_int
  have hint_np_h := integrable_mul_of_mem_testSet hnp hh_int
  have hint_φ_h := integrable_mul_of_mem_testSet hφ hh_int
  have hint_g : Integrable (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * g y) ν := by
    have hfun : (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * g y) =
        (fun y ↦ npDensityTestFn g h cv κ y * g y - φ y * g y) := by ext y; ring
    exact hfun ▸ hint_np_g.sub hint_φ_g
  have hint_h : Integrable (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * (cv * h y)) ν := by
    have hfun : (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * (cv * h y)) =
        (fun y ↦ cv * (npDensityTestFn g h cv κ y * h y - φ y * h y)) := by ext y; ring
    exact hfun ▸ (hint_np_h.sub hint_φ_h).const_mul cv
  have hnonneg : 0 ≤ ∫ y, (npDensityTestFn g h cv κ y - φ y) * (g y - cv * h y) ∂ν :=
    integral_nonneg fun y ↦ npDensityTestFn_pointwise_nonneg y (mem_Icc_of_mem_testSet hφ y)
  have hsplit : (∫ y, (npDensityTestFn g h cv κ y - φ y) * (g y - cv * h y) ∂ν) =
      (∫ y, npDensityTestFn g h cv κ y * g y ∂ν - ∫ y, φ y * g y ∂ν) -
        cv * (∫ y, npDensityTestFn g h cv κ y * h y ∂ν - ∫ y, φ y * h y ∂ν) := by
    have hfun : (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * (g y - cv * h y)) =
        (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * g y -
          (npDensityTestFn g h cv κ y - φ y) * (cv * h y)) := by ext y; ring
    rw [hfun, integral_sub hint_g hint_h]
    have hg_eq : (∫ y, (npDensityTestFn g h cv κ y - φ y) * g y ∂ν) =
        ∫ y, npDensityTestFn g h cv κ y * g y ∂ν - ∫ y, φ y * g y ∂ν := by
      have hfun1 : (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * g y) =
          (fun y ↦ npDensityTestFn g h cv κ y * g y - φ y * g y) := by ext y; ring
      rw [hfun1, integral_sub hint_np_g hint_φ_g]
    have hh_eq : (∫ y, (npDensityTestFn g h cv κ y - φ y) * (cv * h y) ∂ν) =
        cv * (∫ y, npDensityTestFn g h cv κ y * h y ∂ν - ∫ y, φ y * h y ∂ν) := by
      have hfun2 : (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * (cv * h y)) =
          (fun y ↦ cv * (npDensityTestFn g h cv κ y * h y - φ y * h y)) := by ext y; ring
      rw [hfun2, integral_const_mul, integral_sub hint_np_h hint_φ_h]
    rw [hg_eq, hh_eq]
  linarith

/-- Integral Neyman–Pearson excess-power inequality for scalar tie-breaking `npDensityTest`. -/
theorem npDensityTest_excess_power_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g h φ : Y → ℝ} (cv : ℝ) {κ : ℝ} (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g ν) (hh_int : Integrable h ν) (hκ : κ ∈ Set.Icc 0 1)
    (hφ : φ ∈ testSet Y) :
    cv * (∫ y, npDensityTest g h cv κ y * h y ∂ν - ∫ y, φ y * h y ∂ν) ≤
      ∫ y, npDensityTest g h cv κ y * g y ∂ν - ∫ y, φ y * g y ∂ν := by
  simpa only [npDensityTest_apply, npDensityTestFn_apply] using
    npDensityTestFn_excess_power_le cv hg_meas hh_meas hg_int hh_int (const_mem_testSet Y hκ) hφ

/-- Neyman–Pearson optimality for `npDensityTestFn` against mixture density $h$. -/
theorem npDensityTestFn_maximizes_of_size_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g h κ φ : Y → ℝ} {cv α : ℝ} (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g ν) (hh_int : Integrable h ν) (hcv : 0 ≤ cv)
    (hκ : κ ∈ testSet Y) (hφ : φ ∈ testSet Y)
    (hsize_eq : ∫ y, npDensityTestFn g h cv κ y * h y ∂ν = α)
    (hsize_le : ∫ y, φ y * h y ∂ν ≤ α) :
    ∫ y, φ y * g y ∂ν ≤ ∫ y, npDensityTestFn g h cv κ y * g y ∂ν := by
  have hexcess := npDensityTestFn_excess_power_le cv hg_meas hh_meas hg_int hh_int hκ hφ
  have h0 : 0 ≤ cv * (∫ y, npDensityTestFn g h cv κ y * h y ∂ν - ∫ y, φ y * h y ∂ν) := by
    rw [hsize_eq]
    exact mul_nonneg hcv (sub_nonneg.mpr hsize_le)
  linarith

/-- Neyman–Pearson optimality for scalar `npDensityTest`. -/
theorem npDensityTest_maximizes_of_size_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g h φ : Y → ℝ} {cv κ α : ℝ} (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g ν) (hh_int : Integrable h ν) (hcv : 0 ≤ cv)
    (hκ : κ ∈ Set.Icc 0 1) (hφ : φ ∈ testSet Y)
    (hsize_eq : ∫ y, npDensityTest g h cv κ y * h y ∂ν = α)
    (hsize_le : ∫ y, φ y * h y ∂ν ≤ α) :
    ∫ y, φ y * g y ∂ν ≤ ∫ y, npDensityTest g h cv κ y * g y ∂ν := by
  simpa only [npDensityTest_apply, npDensityTestFn_apply] using
    npDensityTestFn_maximizes_of_size_eq hg_meas hh_meas hg_int hh_int hcv (const_mem_testSet Y hκ)
      hφ (by simpa only [npDensityTest] using hsize_eq) hsize_le

/-- The mixture density $y \mapsto \int_\Theta f_\theta(y) \, d\Lambda(\theta)$ associated with a
measure $\Lambda$ on parameter space $\Theta$. -/
def mixDensity {Y Θ : Type*} [MeasurableSpace Θ] (f : Θ → Y → ℝ) (Λ : Measure Θ) (y : Y) : ℝ :=
  ∫ θ, f θ y ∂Λ

theorem mixDensity_def {Y Θ : Type*} [MeasurableSpace Θ] (f : Θ → Y → ℝ)
    (Λ : Measure Θ) (y : Y) :
    mixDensity f Λ y = ∫ θ, f θ y ∂Λ := by rfl

@[simp, grind =]
theorem mixDensity_zero {Y Θ : Type*} [MeasurableSpace Θ] (f : Θ → Y → ℝ) (y : Y) :
    mixDensity f (0 : Measure Θ) y = 0 := by
  simp [mixDensity_def]

/-- Predicate expressing that $h$ is a least-favorable null mixture density (with critical value
$\mathrm{cv} \ge 0$ and measurable tie-breaking $\varkappa \in \Phi$) for testing
$H_0 : \theta \in \Theta_0$ at level $\alpha$ against alternative mixture density $g$. -/
def IsLeastFavorableMix {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (g h : Y → ℝ) (cv : ℝ) (κ : Y → ℝ) : Prop :=
  Measurable h ∧ Integrable h ν ∧ 0 ≤ cv ∧ κ ∈ testSet Y ∧
    npDensityTestFn g h cv κ ∈ levelTestSet ν f Θ₀ α ∧
    (∫ y, npDensityTestFn g h cv κ y * h y ∂ν = α) ∧
    ∀ φ ∈ levelTestSet ν f Θ₀ α, ∫ y, φ y * h y ∂ν ≤ α

theorem IsLeastFavorableMix_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (g h : Y → ℝ) (cv : ℝ) (κ : Y → ℝ) :
    IsLeastFavorableMix ν f Θ₀ α g h cv κ =
      (Measurable h ∧ Integrable h ν ∧ 0 ≤ cv ∧ κ ∈ testSet Y ∧
        npDensityTestFn g h cv κ ∈ levelTestSet ν f Θ₀ α ∧
        (∫ y, npDensityTestFn g h cv κ y * h y ∂ν = α) ∧
        ∀ φ ∈ levelTestSet ν f Θ₀ α, ∫ y, φ y * h y ∂ν ≤ α) := by rfl

@[simp, grind =]
theorem isLeastFavorableMix_iff {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {g h : Y → ℝ} {cv : ℝ} {κ : Y → ℝ} :
    IsLeastFavorableMix ν f Θ₀ α g h cv κ ↔
      Measurable h ∧ Integrable h ν ∧ 0 ≤ cv ∧ κ ∈ testSet Y ∧
        npDensityTestFn g h cv κ ∈ levelTestSet ν f Θ₀ α ∧
        (∫ y, npDensityTestFn g h cv κ y * h y ∂ν = α) ∧
        ∀ φ ∈ levelTestSet ν f Θ₀ α, ∫ y, φ y * h y ∂ν ≤ α := by rfl

/-- Measure-level predicate expressing that a probability distribution $\Lambda$ supported on
$\Theta_0$ is least-favorable for testing $H_0 : \theta \in \Theta_0$ at level $\alpha$ against
alternative mixture density $g$ (`mixDensity f Λ` satisfies `IsLeastFavorableMix`). -/
def IsLeastFavorableDist {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (g : Y → ℝ)
    (Λ : Measure Θ) (cv : ℝ) (κ : Y → ℝ) : Prop :=
  IsProbabilityMeasure Λ ∧ Λ Θ₀ᶜ = 0 ∧ IsLeastFavorableMix ν f Θ₀ α g (mixDensity f Λ) cv κ

theorem isLeastFavorableDist_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (g : Y → ℝ)
    (Λ : Measure Θ) (cv : ℝ) (κ : Y → ℝ) :
    IsLeastFavorableDist ν f Θ₀ α g Λ cv κ =
      (IsProbabilityMeasure Λ ∧ Λ Θ₀ᶜ = 0 ∧
        IsLeastFavorableMix ν f Θ₀ α g (mixDensity f Λ) cv κ) := by rfl

@[simp, grind =]
theorem isLeastFavorableDist_iff {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {g : Y → ℝ}
    {Λ : Measure Θ} {cv : ℝ} {κ : Y → ℝ} :
    IsLeastFavorableDist ν f Θ₀ α g Λ cv κ ↔
      IsProbabilityMeasure Λ ∧ Λ Θ₀ᶜ = 0 ∧
        IsLeastFavorableMix ν f Θ₀ α g (mixDensity f Λ) cv κ := by rfl

/-- Under a least-favorable null mixture density $h$, the Neyman–Pearson test
$\varphi_{\Lambda_\Omega, \Omega}$ maximizes the weighted average power difference
$\int (\varphi - \varphi_{ah}) g \, d\nu$ over all level-$\alpha$ tests
$\varphi \in \Phi_\alpha$. -/
theorem IsLeastFavorableMix.maximizes_wap_diff {Y Θ : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {g h φ_ah φ κ : Y → ℝ} {cv : ℝ}
    (hlf : IsLeastFavorableMix ν f Θ₀ α g h cv κ) (hg_meas : Measurable g)
    (hg_int : Integrable g ν) (hφ_ah : φ_ah ∈ testSet Y) (hφ : φ ∈ levelTestSet ν f Θ₀ α) :
    ∫ y, (φ y - φ_ah y) * g y ∂ν ≤ ∫ y, (npDensityTestFn g h cv κ y - φ_ah y) * g y ∂ν := by
  rcases (isLeastFavorableMix_iff).mp hlf with
    ⟨hh_meas, hh_int, hcv, hκ, hnp_level, hsize_eq, hsize_le⟩
  have hmax := npDensityTestFn_maximizes_of_size_eq hg_meas hh_meas hg_int hh_int hcv hκ hφ.1
    hsize_eq (hsize_le φ hφ)
  have hint_np := integrable_mul_of_mem_testSet hnp_level.1 hg_int
  have hint_φ := integrable_mul_of_mem_testSet hφ.1 hg_int
  have hint_ah := integrable_mul_of_mem_testSet hφ_ah hg_int
  simp only [sub_mul]
  rw [integral_sub hint_φ hint_ah, integral_sub hint_np hint_ah]
  linarith

end Papers.arxiv_2512_19843
