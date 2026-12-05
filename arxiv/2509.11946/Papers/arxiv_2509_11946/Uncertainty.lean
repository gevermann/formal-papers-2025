module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Monte Carlo Uncertainty Quantification, Relative Error Metrics, and Spectral Convergence

This module formalizes the two-level Monte Carlo uncertainty quantification protocol, normalized
frequency error metrics, experimental error budget, and exponential spectral convergence envelope
from Maryam Jalili and Samad Noeiaghdam, *A Chebyshev--Ritz Spectral Framework for Nonlinear
Vibration of CNT-Reinforced Composite Beams* (`arXiv:2509.11946v1`).

## Main declarations

- **Two-level Monte Carlo protocol**:
  - `mcRunMean`, `mcGrandMean`: per-run sample mean $\bar{X}_r$ over $n_{\mathrm{MC}}$ samples and
    grand mean $\bar{X}$ across $R$ independent runs, built on `ProbabilityTheory.sampleMean`.
  - `mcUnbiasedVariance`, `mcUnbiasedStd`: Bessel-corrected inter-run sample variance $s^2$ and
    standard deviation $s = \sqrt{s^2}$.
  - `mcUnbiasedVariance_eq_mul_sampleVariance`: exact Bessel correction identity
    $s^2 = \frac{R}{R - 1}\,\mathrm{sampleVariance}(\bar{X})$ for $2 \le R$.
  - `mcUnbiasedVariance_nonneg`, `mcUnbiasedStd_nonneg`, `mcUnbiasedVariance_eq_zero_iff`,
    `mcUnbiasedStd_eq_zero_iff`, `mcUnbiasedVariance_add_const`, `mcUnbiasedStd_add_const`,
    `mcUnbiasedVariance_const_mul`, `mcUnbiasedStd_const_mul`: nonnegativity, zero-spread
    characterization, translation invariance, and positive homogeneity.
  - `paperMCRuns`, `paperMCSamplesPerRun`, `mcUnbiasedVariance_paperMCRuns`: concrete paper
    protocol settings ($R = 5$, $n_{\mathrm{MC}} = 1000$,
    $s^2 = \frac{5}{4}\,\mathrm{sampleVariance}$).
- **Relative percentage error and MAPE**:
  - `normalizedFrequency`, `relativePercentError`, `meanAbsPercentError`: normalized frequency
    $\hat{f} = f_{\mathrm{nl}} / f_{\mathrm{lin}}(V_{\mathrm{CNT}}=0, \mathrm{BC})$, relative
    error $\varepsilon = |f_{\mathrm{num}} - f_{\mathrm{ref}}| / f_{\mathrm{ref}} \times 100$,
    and mean absolute percentage error ($\mathrm{MAPE}$).
  - `relativePercentError_nonneg`, `relativePercentError_eq_zero_iff`,
    `relativePercentError_normalizedFrequency`, `meanAbsPercentError_nonneg`,
    `meanAbsPercentError_eq_zero_iff`: nonnegativity, exact-match characterization, and invariance
    under positive frequency normalization.
- **Exponential spectral convergence envelope**:
  - `spectralConvergenceEnvelope`, `spectralConvergenceEnvelope_pos`,
    `strictAnti_spectralConvergenceEnvelope`, `log_spectralConvergenceEnvelope`: fitted exponential
    error decay $\varepsilon_f(N) = \exp(-0.82 N + 1.74)$, positivity, strict antitonicity in basis
    size $N$, and logarithmic form $\ln \varepsilon_f(N) = -0.82 N + 1.74$.

## Source correspondence

- `\label{sec:convergence}` (Section 3.9, Fig. 1): `spectralConvergenceEnvelope`,
  `spectralConvergenceEnvelope_pos`, `strictAnti_spectralConvergenceEnvelope`,
  `log_spectralConvergenceEnvelope`.
- `\label{sec:MC}` and `\label{tab:MCsettings}` (Section 3.13, Table 3): `mcRunMean`,
  `mcGrandMean`, `mcUnbiasedVariance`, `mcUnbiasedStd`,
  `mcUnbiasedVariance_eq_mul_sampleVariance`, `paperMCRuns`, `paperMCSamplesPerRun`,
  `mcUnbiasedVariance_paperMCRuns`.
- `\label{eq:normalization}` and `\label{sec:comparison}` (Section 5.1, Section 5.2.2):
  `normalizedFrequency`, `relativePercentError_normalizedFrequency`, `meanAbsPercentError`,
  `meanAbsPercentError_nonneg`, `meanAbsPercentError_eq_zero_iff`.
- `\label{eq:error_decomposition}` and `\label{eq:relative_error}` (Sections 6.2–6.3):
  `experimentalErrorBudgetSum`, `relativePercentError`, `relativePercentError_nonneg`,
  `relativePercentError_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2509_11946

/-! ### 1. Two-Level Monte Carlo Protocol -/

section MonteCarloProtocol

variable {α : Type*}

/-- Per-run Monte Carlo sample mean
$\bar{X}_r = \frac{1}{n_{\mathrm{MC}}} \sum_{i=1}^{n_{\mathrm{MC}}} g(X_{r,i})$
over $n_{\mathrm{MC}}$ independent draws in run $r$. -/
@[expose]
noncomputable def mcRunMean {nMC : ℕ} (g : α → ℝ) (X : Fin nMC → α) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ g (X i))

/-- Unfolding lemma for `mcRunMean`. -/
lemma mcRunMean_def {nMC : ℕ} (g : α → ℝ) :
    (mcRunMean g : (Fin nMC → α) → ℝ) = fun X ↦ ProbabilityTheory.sampleMean (fun i ↦ g (X i)) :=
  rfl

/-- Pointwise evaluation of `mcRunMean`. -/
@[simp, grind =]
lemma mcRunMean_apply {nMC : ℕ} (g : α → ℝ) (X : Fin nMC → α) :
    mcRunMean g X = ProbabilityTheory.sampleMean (fun i ↦ g (X i)) := rfl

/-- Constant observables have per-run sample mean equal to $c$ when $1 \le n_{\mathrm{MC}}$. -/
lemma mcRunMean_const {nMC : ℕ} (hn : 1 ≤ nMC) (c : ℝ) (X : Fin nMC → α) :
    mcRunMean (fun _ : α ↦ c) X = c := by
  have : Nonempty (Fin nMC) := Fin.pos_iff_nonempty.mp (Nat.succ_le_iff.mp hn)
  exact ProbabilityTheory.sampleMean_const c

/-- Shifting the observable by $c$ shifts `mcRunMean` by $c$ when $1 \le n_{\mathrm{MC}}$. -/
lemma mcRunMean_add_const {nMC : ℕ} (hn : 1 ≤ nMC) (g : α → ℝ) (c : ℝ) (X : Fin nMC → α) :
    mcRunMean (fun x ↦ g x + c) X = mcRunMean g X + c := by
  have : Nonempty (Fin nMC) := Fin.pos_iff_nonempty.mp (Nat.succ_le_iff.mp hn)
  exact ProbabilityTheory.sampleMean_add_const (fun i ↦ g (X i)) c

/-- Scaling the observable by $c$ scales `mcRunMean` by $c$. -/
lemma mcRunMean_const_mul {nMC : ℕ} (c : ℝ) (g : α → ℝ) (X : Fin nMC → α) :
    mcRunMean (fun x ↦ c * g x) X = c * mcRunMean g X :=
  ProbabilityTheory.sampleMean_const_mul c (fun i ↦ g (X i))

/-- Two-level Monte Carlo grand mean $\bar{X} = \frac{1}{R} \sum_{r=1}^{R} \bar{X}_r$ across $R$
independent runs of $n_{\mathrm{MC}}$ samples each. -/
@[expose]
noncomputable def mcGrandMean {R nMC : ℕ} (g : α → ℝ) (X : Fin R → Fin nMC → α) : ℝ :=
  ProbabilityTheory.sampleMean (fun r ↦ mcRunMean g (X r))

/-- Unfolding lemma for `mcGrandMean`. -/
lemma mcGrandMean_def {R nMC : ℕ} (g : α → ℝ) :
    (mcGrandMean g : (Fin R → Fin nMC → α) → ℝ) =
      fun X ↦ ProbabilityTheory.sampleMean (fun r ↦ mcRunMean g (X r)) := rfl

/-- Pointwise evaluation of `mcGrandMean`. -/
@[simp, grind =]
lemma mcGrandMean_apply {R nMC : ℕ} (g : α → ℝ) (X : Fin R → Fin nMC → α) :
    mcGrandMean g X = ProbabilityTheory.sampleMean (fun r ↦ mcRunMean g (X r)) := rfl

/-- Double-sum formula
$\bar{X} = \frac{1}{R \, n_{\mathrm{MC}}} \sum_{r=1}^R \sum_{i=1}^{n_{\mathrm{MC}}} g(X_{r,i})$
for the two-level Monte Carlo grand mean. -/
theorem mcGrandMean_eq_double_sum {R nMC : ℕ} (g : α → ℝ) (X : Fin R → Fin nMC → α) :
    mcGrandMean g X =
      (∑ r : Fin R, ∑ i : Fin nMC, g (X r i)) / ((R : ℝ) * (nMC : ℝ)) := by
  simp only [mcGrandMean_apply, mcRunMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin, ← Finset.sum_div, div_div, mul_comm (nMC : ℝ) (R : ℝ)]

/-- Constant observables have grand mean equal to $c$ when $1 \le R$ and $1 \le n_{\mathrm{MC}}$. -/
lemma mcGrandMean_const {R nMC : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ nMC) (c : ℝ)
    (X : Fin R → Fin nMC → α) :
    mcGrandMean (fun _ : α ↦ c) X = c := by
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (Nat.succ_le_iff.mp hR)
  simp only [mcGrandMean_apply, mcRunMean_const hn c]
  exact ProbabilityTheory.sampleMean_const c

/-- Scaling the observable by $c$ scales `mcGrandMean` by $c$. -/
lemma mcGrandMean_const_mul {R nMC : ℕ} (c : ℝ) (g : α → ℝ) (X : Fin R → Fin nMC → α) :
    mcGrandMean (fun x ↦ c * g x) X = c * mcGrandMean g X := by
  simp only [mcGrandMean_apply, mcRunMean_const_mul]
  exact ProbabilityTheory.sampleMean_const_mul c (fun r ↦ mcRunMean g (X r))

/-- Bessel-corrected inter-run sample variance
$s^2 = \frac{1}{R - 1} \sum_{r=1}^{R} (\bar{X}_r - \bar{X})^2$ across $R$ Monte Carlo runs. -/
@[expose]
noncomputable def mcUnbiasedVariance {R : ℕ} (xBar : Fin R → ℝ) : ℝ :=
  (1 / ((R : ℝ) - 1)) * ∑ r : Fin R, (xBar r - ProbabilityTheory.sampleMean xBar) ^ 2

/-- Unfolding lemma for `mcUnbiasedVariance`. -/
lemma mcUnbiasedVariance_def {R : ℕ} :
    (mcUnbiasedVariance : (Fin R → ℝ) → ℝ) = fun xBar ↦
      (1 / ((R : ℝ) - 1)) * ∑ r : Fin R, (xBar r - ProbabilityTheory.sampleMean xBar) ^ 2 := rfl

/-- Pointwise evaluation of `mcUnbiasedVariance`. -/
@[simp, grind =]
lemma mcUnbiasedVariance_apply {R : ℕ} (xBar : Fin R → ℝ) :
    mcUnbiasedVariance xBar =
      (1 / ((R : ℝ) - 1)) * ∑ r : Fin R, (xBar r - ProbabilityTheory.sampleMean xBar) ^ 2 := rfl

/-- Bessel-corrected inter-run sample standard deviation
$s = \sqrt{\frac{1}{R - 1} \sum_{r=1}^{R} (\bar{X}_r - \bar{X})^2}$ in error bars
$\bar{X} \pm s$. -/
@[expose]
noncomputable def mcUnbiasedStd {R : ℕ} (xBar : Fin R → ℝ) : ℝ :=
  Real.sqrt (mcUnbiasedVariance xBar)

/-- Unfolding lemma for `mcUnbiasedStd`. -/
lemma mcUnbiasedStd_def {R : ℕ} :
    (mcUnbiasedStd : (Fin R → ℝ) → ℝ) = fun xBar ↦ Real.sqrt (mcUnbiasedVariance xBar) := rfl

/-- Pointwise evaluation of `mcUnbiasedStd`. -/
@[simp, grind =]
lemma mcUnbiasedStd_apply {R : ℕ} (xBar : Fin R → ℝ) :
    mcUnbiasedStd xBar = Real.sqrt (mcUnbiasedVariance xBar) := rfl

/-- Bessel's correction identity relating `mcUnbiasedVariance` (denominator $R - 1$) to
`ProbabilityTheory.sampleVariance` (denominator $R$) for $2 \le R$. -/
theorem mcUnbiasedVariance_eq_mul_sampleVariance {R : ℕ} (hR : 2 ≤ R) (xBar : Fin R → ℝ) :
    mcUnbiasedVariance xBar =
      ((R : ℝ) / ((R : ℝ) - 1)) * ProbabilityTheory.sampleVariance xBar := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
  rw [mcUnbiasedVariance_apply, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin]
  field_simp [hRne]

/-- The inter-run sample variance $s^2$ is always nonnegative. -/
theorem mcUnbiasedVariance_nonneg {R : ℕ} (xBar : Fin R → ℝ) :
    0 ≤ mcUnbiasedVariance xBar := by
  rcases Nat.lt_or_ge R 2 with hR | hR
  · interval_cases R
    · simp [mcUnbiasedVariance_apply]
    · simp [mcUnbiasedVariance_apply]
  · rw [mcUnbiasedVariance_eq_mul_sampleVariance hR]
    have hR1 : (0 : ℝ) < (R : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg R) (le_of_lt hR1))
      (ProbabilityTheory.sampleVariance_nonneg xBar)

/-- The inter-run sample standard deviation $s = \sqrt{s^2}$ is always nonnegative. -/
theorem mcUnbiasedStd_nonneg {R : ℕ} (xBar : Fin R → ℝ) :
    0 ≤ mcUnbiasedStd xBar :=
  Real.sqrt_nonneg _

/-- Squaring `mcUnbiasedStd` recovers `mcUnbiasedVariance`. -/
theorem mcUnbiasedStd_sq {R : ℕ} (xBar : Fin R → ℝ) :
    mcUnbiasedStd xBar ^ 2 = mcUnbiasedVariance xBar :=
  Real.sq_sqrt (mcUnbiasedVariance_nonneg xBar)

/-- For $2 \le R$, `mcUnbiasedVariance xBar = 0` holds if and only if all run means coincide. -/
theorem mcUnbiasedVariance_eq_zero_iff {R : ℕ} (hR : 2 ≤ R) (xBar : Fin R → ℝ) :
    mcUnbiasedVariance xBar = 0 ↔ ∀ r₁ r₂ : Fin R, xBar r₁ = xBar r₂ := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRsub : (0 : ℝ) < (R : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hfactor : ((R : ℝ) / ((R : ℝ) - 1)) ≠ 0 :=
    div_ne_zero (ne_of_gt hRpos) (ne_of_gt hRsub)
  rw [mcUnbiasedVariance_eq_mul_sampleVariance hR, mul_eq_zero, or_iff_right hfactor,
    ProbabilityTheory.sampleVariance_eq_zero_iff]

/-- For $2 \le R$, `mcUnbiasedStd xBar = 0` holds if and only if all run means coincide. -/
theorem mcUnbiasedStd_eq_zero_iff {R : ℕ} (hR : 2 ≤ R) (xBar : Fin R → ℝ) :
    mcUnbiasedStd xBar = 0 ↔ ∀ r₁ r₂ : Fin R, xBar r₁ = xBar r₂ := by
  rw [mcUnbiasedStd_apply, Real.sqrt_eq_zero (mcUnbiasedVariance_nonneg xBar),
    mcUnbiasedVariance_eq_zero_iff hR]

/-- Adding a constant $c$ to every run mean leaves `mcUnbiasedVariance` invariant. -/
theorem mcUnbiasedVariance_add_const {R : ℕ} (xBar : Fin R → ℝ) (c : ℝ) :
    mcUnbiasedVariance (fun r ↦ xBar r + c) = mcUnbiasedVariance xBar := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [mcUnbiasedVariance_apply]
  · have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp hR
    simp only [mcUnbiasedVariance_apply, ProbabilityTheory.sampleMean_add_const,
      add_sub_add_right_eq_sub]

/-- Adding a constant $c$ to every run mean leaves `mcUnbiasedStd` invariant. -/
theorem mcUnbiasedStd_add_const {R : ℕ} (xBar : Fin R → ℝ) (c : ℝ) :
    mcUnbiasedStd (fun r ↦ xBar r + c) = mcUnbiasedStd xBar := by
  rw [mcUnbiasedStd_apply, mcUnbiasedVariance_add_const, mcUnbiasedStd_apply]

/-- Scaling every run mean by $c$ scales `mcUnbiasedVariance` by $c^2$. -/
theorem mcUnbiasedVariance_const_mul {R : ℕ} (c : ℝ) (xBar : Fin R → ℝ) :
    mcUnbiasedVariance (fun r ↦ c * xBar r) = c ^ 2 * mcUnbiasedVariance xBar := by
  simp only [mcUnbiasedVariance_apply, ProbabilityTheory.sampleMean_const_mul, ← mul_sub,
    mul_pow, ← Finset.mul_sum]
  ring

/-- Scaling every run mean by $c$ scales `mcUnbiasedStd` by $|c|$. -/
theorem mcUnbiasedStd_const_mul {R : ℕ} (c : ℝ) (xBar : Fin R → ℝ) :
    mcUnbiasedStd (fun r ↦ c * xBar r) = |c| * mcUnbiasedStd xBar := by
  rw [mcUnbiasedStd_apply, mcUnbiasedVariance_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, mcUnbiasedStd_apply]

/-- A constant sequence of run means has zero unbiased variance. -/
theorem mcUnbiasedVariance_const {R : ℕ} (c : ℝ) :
    mcUnbiasedVariance (fun _ : Fin R ↦ c) = 0 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [mcUnbiasedVariance_apply]
  · have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp hR
    rw [mcUnbiasedVariance_apply, ProbabilityTheory.sampleMean_const]
    simp

/-- A constant sequence of run means has zero unbiased standard deviation. -/
theorem mcUnbiasedStd_const {R : ℕ} (c : ℝ) :
    mcUnbiasedStd (fun _ : Fin R ↦ c) = 0 := by
  rw [mcUnbiasedStd_apply, mcUnbiasedVariance_const, Real.sqrt_zero]

/-- Number of independent Monte Carlo runs $R = 5$ in Section 3.13 and
Table 3. -/
@[expose]
def paperMCRuns : ℕ := 5

/-- Number of Monte Carlo samples per run $n_{\mathrm{MC}} = 1000$ in Section 3.13 and Table 3. -/
@[expose]
def paperMCSamplesPerRun : ℕ := 1000

/-- The paper's $R = 5$ runs satisfy the $2 \le R$ condition required for Bessel's correction. -/
theorem two_le_paperMCRuns : 2 ≤ paperMCRuns := by decide

/-- Total Monte Carlo sample evaluations $R \cdot n_{\mathrm{MC}} = 5000$ per case. -/
theorem paperMCTotalSamples_eq : paperMCRuns * paperMCSamplesPerRun = 5000 := rfl

/-- For the paper's $R = 5$ runs, Bessel's correction gives
$s^2 = \frac{5}{4}\,\mathrm{sampleVariance}(\bar{X})$. -/
theorem mcUnbiasedVariance_paperMCRuns (xBar : Fin paperMCRuns → ℝ) :
    mcUnbiasedVariance xBar = (5 / 4 : ℝ) * ProbabilityTheory.sampleVariance xBar := by
  rw [mcUnbiasedVariance_eq_mul_sampleVariance two_le_paperMCRuns]
  norm_num [paperMCRuns]

end MonteCarloProtocol

/-! ### 2. Normalized Frequency, Relative Percentage Error, and MAPE -/

section ErrorMetrics

/-- Normalized nonlinear frequency
$\hat{f} = f_{\mathrm{nl}} / f_{\mathrm{lin}}(V_{\mathrm{CNT}}=0, \mathrm{BC})$
defined in Sections 5.1 and 6.1. -/
@[expose]
noncomputable def normalizedFrequency (fNl fLin0 : ℝ) : ℝ :=
  fNl / fLin0

/-- Unfolding lemma for `normalizedFrequency`. -/
lemma normalizedFrequency_def :
    normalizedFrequency = fun fNl fLin0 ↦ fNl / fLin0 := rfl

/-- Pointwise evaluation of `normalizedFrequency`. -/
@[simp, grind =]
lemma normalizedFrequency_apply (fNl fLin0 : ℝ) :
    normalizedFrequency fNl fLin0 = fNl / fLin0 := rfl

/-- Relative percentage error
$\varepsilon = \frac{|f_{\mathrm{num}} - f_{\mathrm{ref}}|}{f_{\mathrm{ref}}} \times 100\%$
defined in Section 6.3. -/
@[expose]
noncomputable def relativePercentError (fNum fRef : ℝ) : ℝ :=
  |fNum - fRef| / fRef * 100

/-- Unfolding lemma for `relativePercentError`. -/
lemma relativePercentError_def :
    relativePercentError = fun fNum fRef ↦ |fNum - fRef| / fRef * 100 := rfl

/-- Pointwise evaluation of `relativePercentError`. -/
@[simp, grind =]
lemma relativePercentError_apply (fNum fRef : ℝ) :
    relativePercentError fNum fRef = |fNum - fRef| / fRef * 100 := rfl

/-- Relative percentage error is nonnegative whenever $0 \le f_{\mathrm{ref}}$. -/
theorem relativePercentError_nonneg {fNum fRef : ℝ} (hfRef : 0 ≤ fRef) :
    0 ≤ relativePercentError fNum fRef :=
  mul_nonneg (div_nonneg (abs_nonneg _) hfRef) (by norm_num)

/-- Zero relative percentage error against itself. -/
theorem relativePercentError_self (f : ℝ) :
    relativePercentError f f = 0 := by
  simp [relativePercentError_apply]

/-- For nonzero reference values $f_{\mathrm{ref}} \ne 0$, `relativePercentError fNum fRef = 0`
if and only if $f_{\mathrm{num}} = f_{\mathrm{ref}}$. -/
theorem relativePercentError_eq_zero_iff {fNum fRef : ℝ} (hfRef : fRef ≠ 0) :
    relativePercentError fNum fRef = 0 ↔ fNum = fRef := by
  rw [relativePercentError_apply, mul_eq_zero, or_iff_left (by norm_num),
    div_eq_zero_iff, or_iff_left hfRef, abs_eq_zero, sub_eq_zero]

/-- Positive rescaling leaves `relativePercentError` invariant. -/
theorem relativePercentError_const_mul {c : ℝ} (hc : 0 < c) (fNum fRef : ℝ) :
    relativePercentError (c * fNum) (c * fRef) = relativePercentError fNum fRef := by
  have hcne : c ≠ 0 := ne_of_gt hc
  simp only [relativePercentError_apply, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [mul_div_mul_left _ _ hcne]

/-- Normalizing dimensional frequencies by a positive baseline $f_{\mathrm{lin},0} > 0$ preserves
`relativePercentError`. -/
theorem relativePercentError_normalizedFrequency {fNum fRef fLin0 : ℝ} (hfLin0 : 0 < fLin0) :
    relativePercentError (normalizedFrequency fNum fLin0) (normalizedFrequency fRef fLin0) =
      relativePercentError fNum fRef := by
  have hinv : 0 < fLin0⁻¹ := inv_pos.mpr hfLin0
  simpa only [normalizedFrequency_apply, div_eq_mul_inv, mul_comm _ fLin0⁻¹] using
    relativePercentError_const_mul hinv fNum fRef

/-- Mean absolute percentage error
$\mathrm{MAPE} = \frac{1}{n} \sum_{i=1}^{n}
\frac{|\hat{f}_{\mathrm{present},i} - \hat{f}_{\mathrm{ref},i}|}{\hat{f}_{\mathrm{ref},i}}
\times 100\%$ defined in Section 5.2.2. -/
@[expose]
noncomputable def meanAbsPercentError {n : ℕ} (fPresent fRef : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ relativePercentError (fPresent i) (fRef i))

/-- Unfolding lemma for `meanAbsPercentError`. -/
lemma meanAbsPercentError_def {n : ℕ} :
    (meanAbsPercentError : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) = fun fPresent fRef ↦
      ProbabilityTheory.sampleMean (fun i ↦ relativePercentError (fPresent i) (fRef i)) := rfl

/-- Pointwise evaluation of `meanAbsPercentError`. -/
@[simp, grind =]
lemma meanAbsPercentError_apply {n : ℕ} (fPresent fRef : Fin n → ℝ) :
    meanAbsPercentError fPresent fRef =
      ProbabilityTheory.sampleMean (fun i ↦ relativePercentError (fPresent i) (fRef i)) := rfl

/-- `meanAbsPercentError` is nonnegative whenever all reference frequencies are positive. -/
theorem meanAbsPercentError_nonneg {n : ℕ} {fPresent fRef : Fin n → ℝ}
    (hfRef : ∀ i : Fin n, 0 < fRef i) :
    0 ≤ meanAbsPercentError fPresent fRef := by
  rw [meanAbsPercentError_apply, ProbabilityTheory.sampleMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ relativePercentError_nonneg (le_of_lt (hfRef i)))
    (Nat.cast_nonneg _)

/-- Zero MAPE when predictions match references identically. -/
theorem meanAbsPercentError_self {n : ℕ} (f : Fin n → ℝ) :
    meanAbsPercentError f f = 0 := by
  simp [meanAbsPercentError_apply]

/-- For strictly positive reference frequencies $f_{\mathrm{ref}, i} > 0$, `meanAbsPercentError`
vanishes if and only if $f_{\mathrm{present}} = f_{\mathrm{ref}}$. -/
theorem meanAbsPercentError_eq_zero_iff {n : ℕ} {fPresent fRef : Fin n → ℝ}
    (hfRef : ∀ i : Fin n, 0 < fRef i) :
    meanAbsPercentError fPresent fRef = 0 ↔ fPresent = fRef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim fPresent fRef]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ relativePercentError (fPresent i) (fRef i) :=
      fun i _ ↦ relativePercentError_nonneg (le_of_lt (hfRef i))
    rw [meanAbsPercentError_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
      div_eq_zero_iff, or_iff_left (ne_of_gt hnpos), Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    simp only [Finset.mem_univ, forall_true_left]
    refine ⟨fun h ↦ funext fun i ↦ (relativePercentError_eq_zero_iff (ne_of_gt (hfRef i))).mp (h i),
      fun h i ↦ by rw [h, relativePercentError_self]⟩

/-- Sum of the three experimental discrepancy components ($3.1\%$ viscoelastic damping, $1.9\%$
boundary-condition imperfection, $0.6\%$ material uncertainty) in Section 6.2, totaling $5.6\%$
(cf. $5.5\%$ in Table 7). -/
theorem experimentalErrorBudgetSum :
    (3.1 : ℝ) + 1.9 + 0.6 = 5.6 := by
  norm_num

end ErrorMetrics

/-! ### 3. Exponential Spectral Convergence Envelope -/

section SpectralConvergence

/-- Regression envelope $\varepsilon_f(N) = \exp(-0.82\,N + 1.74)$ for the fundamental frequency
relative error as a function of Chebyshev--Ritz basis size $N$ (Sections 3.9 and 6.3). -/
@[expose]
noncomputable def spectralConvergenceEnvelope (N : ℕ) : ℝ :=
  Real.exp (-0.82 * (N : ℝ) + 1.74)

/-- Unfolding lemma for `spectralConvergenceEnvelope`. -/
lemma spectralConvergenceEnvelope_def :
    spectralConvergenceEnvelope = fun N : ℕ ↦ Real.exp (-0.82 * (N : ℝ) + 1.74) := rfl

/-- Pointwise evaluation of `spectralConvergenceEnvelope`. -/
@[simp, grind =]
lemma spectralConvergenceEnvelope_apply (N : ℕ) :
    spectralConvergenceEnvelope N = Real.exp (-0.82 * (N : ℝ) + 1.74) := rfl

/-- The spectral convergence envelope is strictly positive for every basis size $N$. -/
theorem spectralConvergenceEnvelope_pos (N : ℕ) :
    0 < spectralConvergenceEnvelope N :=
  Real.exp_pos _

/-- Logarithmic form $\ln \varepsilon_f(N) = -0.82\,N + 1.74$ reported in Sections 3.9 and 6.3. -/
theorem log_spectralConvergenceEnvelope (N : ℕ) :
    Real.log (spectralConvergenceEnvelope N) = -0.82 * (N : ℝ) + 1.74 :=
  Real.log_exp _

/-- Adding one Chebyshev--Ritz basis function multiplies `spectralConvergenceEnvelope` by
$\exp(-0.82)$. -/
theorem spectralConvergenceEnvelope_succ (N : ℕ) :
    spectralConvergenceEnvelope (N + 1) = Real.exp (-0.82) * spectralConvergenceEnvelope N := by
  simp only [spectralConvergenceEnvelope_apply, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
  congr 1
  ring

/-- `spectralConvergenceEnvelope` is strictly antitone in the spectral basis size $N$. -/
theorem strictAnti_spectralConvergenceEnvelope :
    StrictAnti spectralConvergenceEnvelope := by
  intro m n hmn
  rw [spectralConvergenceEnvelope_apply, spectralConvergenceEnvelope_apply, Real.exp_lt_exp]
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  linarith

/-- For $12 \le N$, the convergence envelope is bounded above by its value at the paper's target
threshold $N = 12$. -/
theorem spectralConvergenceEnvelope_le_twelve {N : ℕ} (hN : 12 ≤ N) :
    spectralConvergenceEnvelope N ≤ spectralConvergenceEnvelope 12 :=
  strictAnti_spectralConvergenceEnvelope.antitone hN

end SpectralConvergence

end Papers.arxiv_2509_11946
