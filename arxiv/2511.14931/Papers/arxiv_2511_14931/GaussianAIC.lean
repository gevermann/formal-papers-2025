module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Utkarsh, Daniel M. Abrams,
   "Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence",
   arXiv:2511.14931 (v1), https://arxiv.org/abs/2511.14931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite-Sample Empirical Variance, Gaussian AIC, and Stochastic Residual Expectations

Foundational definitions and theorems for likelihood-based model selection under additive Gaussian
observation noise, formalized under standard Lean axioms for `arXiv:2511.14931v1`.

We develop:
1. Finite-sample empirical variance `empiricalVariance` over arbitrary `[Fintype ι]`, built on
   `Statistics.totalSumSquares` and `Statistics.sampleMean`, together with shift invariance,
   quadratic scaling homogeneity, bijection invariance, and the second-moment Koenig-Huygens
   identity.
2. Independent-sample Gaussian joint log-likelihood `gaussianLogLikelihood`, negative
   log-likelihood `gaussianNLL`, Akaike Information Criterion `akaikeInfoCriterion` and
   `gaussianAIC`, exact equivalence with the joint log-density of
   `ProbabilityTheory.gaussianPDFReal`, and strict global optimality of the concentrated
   maximum-likelihood noise standard deviation `mleNoiseStd`.
3. First-order exponential decay trajectories `decayTrajectory` solving the initial-value problem
   $\dot{x} = -\lambda x$, uniform-rate discrete sampling `sampledDecay`, explicit decay versus
   pure-noise AIC formulas `aicDecay` and `aicNoise`, noiseless residual-sum-of-squares reduction,
   and the $N$-dimensional profile AIC difference `dimDeltaAIC`.
4. Measure-theoretic expectations under `ProbabilityTheory.gaussianReal` noise laws via
   `ProbabilityTheory.HasLaw`, proving exact expected residual sums of squares for true-signal and
   constant-mean predictors and connecting their ratio directly to `dimDeltaAIC`, together with a
   product-measure Gaussian realization witness.

## Main declarations

- `Papers.arxiv_2511_14931.empiricalVariance`,
  `Papers.arxiv_2511_14931.empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean`: finite-sample
  empirical variance and second-moment decomposition.
- `Papers.arxiv_2511_14931.gaussianLogLikelihood`,
  `Papers.arxiv_2511_14931.log_prod_gaussianPDFReal_eq_gaussianLogLikelihood`,
  `Papers.arxiv_2511_14931.gaussianNLL`, `Papers.arxiv_2511_14931.akaikeInfoCriterion`,
  `Papers.arxiv_2511_14931.gaussianAIC`: Gaussian log-likelihood, NLL, and AIC connected to
  `ProbabilityTheory.gaussianPDFReal`.
- `Papers.arxiv_2511_14931.mleNoiseStd`,
  `Papers.arxiv_2511_14931.gaussianNLL_mleNoiseStd_le`,
  `Papers.arxiv_2511_14931.gaussianNLL_mleNoiseStd_lt_of_ne`,
  `Papers.arxiv_2511_14931.gaussianAIC_mleNoiseStd_sub`: concentrated MLE noise standard
  deviation, strict NLL optimality, and profile AIC difference.
- `Papers.arxiv_2511_14931.decayTrajectory`,
  `Papers.arxiv_2511_14931.hasDerivAt_decayTrajectory`,
  `Papers.arxiv_2511_14931.eq_decayTrajectory_of_hasDerivAt`,
  `Papers.arxiv_2511_14931.sampledDecay`: exponential decay ODE solution, IVP uniqueness, and
  discrete uniform sampling.
- `Papers.arxiv_2511_14931.aicDecay`, `Papers.arxiv_2511_14931.aicNoise`,
  `Papers.arxiv_2511_14931.deltaRSS_noiseless_sampledDecay`,
  `Papers.arxiv_2511_14931.dimDeltaAIC`: decay versus pure-noise AIC formulas and $N$-dimensional
  $\Delta\mathrm{AIC}$ formula.
- `Papers.arxiv_2511_14931.integral_residualSumSquares_trueSignal_gaussianReal`,
  `Papers.arxiv_2511_14931.integral_residualSumSquares_constMean_gaussianReal`,
  `Papers.arxiv_2511_14931.integral_deltaRSS_gaussianReal`,
  `Papers.arxiv_2511_14931.expected_profileAIC_diff_eq_dimDeltaAIC`: stochastic expectation
  bridge for Gaussian observation noise.

## Source correspondence

From `Utkarsh.tex` (`arXiv:2511.14931v1`):

- Section II, Eq. `\label{eq:decay}` (lines 73--82): `decayTrajectory`,
  `hasDerivAt_decayTrajectory`, `eq_decayTrajectory_of_hasDerivAt`, `sampledDecay`.
- Section III, unnumbered $S_i$ definition and Eq. `\label{eq:dAIC_general}` (lines 178--186):
  `empiricalVariance`, `dimDeltaAIC`, `expected_profileAIC_diff_eq_dimDeltaAIC`.
- Appendix A.1, unnumbered Gaussian log-likelihood and Eqs. `\label{aicdecay}`--`\label{aicnoise}`
  plus lines 240--255 (lines 221--255): `gaussianLogLikelihood`,
  `log_prod_gaussianPDFReal_eq_gaussianLogLikelihood`, `gaussianNLL`, `akaikeInfoCriterion`,
  `gaussianAIC`, `mleNoiseStd`, `aicDecay`, `aicNoise`, `aicDecay_eq_explicit`,
  `aicNoise_eq_explicit`, `aicDecay_sub_aicNoise_eq_nll`, `aicDecay_sub_aicNoise_same_sigma`,
  `deltaRSS_noiseless_sampledDecay`, `integral_deltaRSS_gaussianReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14931

/-! ### Finite-Sample Empirical Variance -/

section EmpiricalVariance

variable {ι : Type*} [Fintype ι]

/-- Finite-sample empirical variance $|\iota|^{-1} \sum_{t \in \iota} (y_t - \bar{y})^2$ of a
real-valued trajectory $y : \iota \to \mathbb{R}$, evaluating to $0$ when $\iota$ is empty via
totalized division. -/
noncomputable def empiricalVariance (y : ι → ℝ) : ℝ :=
  Statistics.totalSumSquares y / (Fintype.card ι : ℝ)

/-- Unfolding identity for `empiricalVariance`. -/
lemma empiricalVariance_def (y : ι → ℝ) :
    empiricalVariance y = Statistics.totalSumSquares y / (Fintype.card ι : ℝ) := by
  rfl

/-- The empirical variance of the identically zero trajectory is zero. -/
@[simp, grind =]
lemma empiricalVariance_zero : empiricalVariance (0 : ι → ℝ) = 0 := by
  rw [empiricalVariance_def, show (0 : ι → ℝ) = fun _ ↦ 0 from rfl,
    Statistics.totalSumSquares_const, zero_div]

/-- Every constant trajectory has zero empirical variance. -/
@[simp]
lemma empiricalVariance_const (c : ℝ) : empiricalVariance (fun _ : ι ↦ c) = 0 := by
  rw [empiricalVariance_def, Statistics.totalSumSquares_const, zero_div]

/-- Nonnegativity of `empiricalVariance`. -/
lemma empiricalVariance_nonneg (y : ι → ℝ) : 0 ≤ empiricalVariance y := by
  rw [empiricalVariance_def]
  exact div_nonneg (Statistics.totalSumSquares_nonneg y) (Nat.cast_nonneg _)

/-- `empiricalVariance y = 0` holds if and only if all sample values of `y` are pairwise equal. -/
theorem empiricalVariance_eq_zero_iff (y : ι → ℝ) :
    empiricalVariance y = 0 ↔ ∀ s t : ι, y s = y t := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [empiricalVariance_def]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [empiricalVariance_def, div_eq_zero_iff, or_iff_left hcard,
      Statistics.totalSumSquares_eq_zero_iff]

/-- `0 < empiricalVariance y` holds if and only if `y` takes at least two distinct values. -/
theorem empiricalVariance_pos_iff (y : ι → ℝ) :
    0 < empiricalVariance y ↔ ∃ s t : ι, y s ≠ y t := by
  have hne : empiricalVariance y ≠ 0 ↔ ∃ s t : ι, y s ≠ y t := by
    have hnot := not_congr (empiricalVariance_eq_zero_iff y)
    push Not at hnot
    exact hnot
  rw [← hne]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (empiricalVariance_nonneg y) h.symm⟩

/-- Shift invariance of `empiricalVariance` under adding a constant offset. -/
lemma empiricalVariance_add_const (y : ι → ℝ) (c : ℝ) :
    empiricalVariance (fun t ↦ y t + c) = empiricalVariance y := by
  rw [empiricalVariance_def, empiricalVariance_def, Statistics.totalSumSquares_add_const]

/-- Quadratic homogeneity of `empiricalVariance` under scalar multiplication. -/
@[simp, grind =]
lemma empiricalVariance_smul (c : ℝ) (y : ι → ℝ) :
    empiricalVariance (c • y) = c ^ 2 * empiricalVariance y := by
  rw [empiricalVariance_def, empiricalVariance_def, Statistics.totalSumSquares_smul, mul_div_assoc]

/-- Quadratic homogeneity of `empiricalVariance` under pointwise left multiplication. -/
lemma empiricalVariance_mul_left (c : ℝ) (y : ι → ℝ) :
    empiricalVariance (fun t ↦ c * y t) = c ^ 2 * empiricalVariance y :=
  empiricalVariance_smul c y

/-- Reindexing along a bijection preserves `empiricalVariance`. -/
lemma empiricalVariance_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (y : ι → ℝ) :
    empiricalVariance (y ∘ e) = empiricalVariance y := by
  rw [empiricalVariance_def, empiricalVariance_def, Statistics.totalSumSquares_comp_equiv,
    Fintype.card_congr e]

/-- Multiplying `empiricalVariance y` by the sample count recovers `Statistics.totalSumSquares y`
on any nonempty finite index type. -/
lemma card_mul_empiricalVariance_eq_totalSumSquares [Nonempty ι] (y : ι → ℝ) :
    (Fintype.card ι : ℝ) * empiricalVariance y = Statistics.totalSumSquares y := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empiricalVariance_def, mul_div_cancel₀ _ hcard]

/-- Koenig-Huygens identity: `empiricalVariance y` equals the sample mean of $y^2$ minus the
squared sample mean of $y$. -/
theorem empiricalVariance_eq_sampleMean_sq_sub_sq_sampleMean [Nonempty ι] (y : ι → ℝ) :
    empiricalVariance y =
      Statistics.sampleMean (fun t ↦ (y t) ^ 2) - (Statistics.sampleMean y) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsteiner := Statistics.residualSumSquares_const_eq_totalSumSquares_add y 0
  rw [Statistics.residualSumSquares_def] at hsteiner
  have hsum : ∑ t : ι, (y t) ^ 2 =
      Statistics.totalSumSquares y + (Fintype.card ι : ℝ) * (Statistics.sampleMean y) ^ 2 := by
    calc
      ∑ t : ι, (y t) ^ 2 = ∑ t : ι, (0 - y t) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      _ = Statistics.totalSumSquares y +
            (Fintype.card ι : ℝ) * (0 - Statistics.sampleMean y) ^ 2 := hsteiner
      _ = Statistics.totalSumSquares y +
            (Fintype.card ι : ℝ) * (Statistics.sampleMean y) ^ 2 := by ring
  rw [empiricalVariance_def, Statistics.sampleMean_def, hsum, add_div,
    mul_div_cancel_left₀ _ hcard, add_sub_cancel_right]

end EmpiricalVariance

/-! ### Gaussian Log-Likelihood, Negative Log-Likelihood, AIC, and Concentrated MLE Variance -/

section GaussianAIC

variable {ι : Type*} [Fintype ι]

/-- Joint Gaussian log-likelihood
$-\frac{|\iota|}{2}\ln(2\pi\sigma^2) - \frac{1}{2\sigma^2}\sum_{j \in \iota}(x_j - \hat{x}_j)^2$
for observations `x`, predicted means `xHat`, and noise standard deviation parameter `σ`. -/
noncomputable def gaussianLogLikelihood (x xHat : ι → ℝ) (σ : ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) -
    Statistics.residualSumSquares x xHat / (2 * σ ^ 2)

/-- Unfolding identity for `gaussianLogLikelihood`. -/
lemma gaussianLogLikelihood_def (x xHat : ι → ℝ) (σ : ℝ) :
    gaussianLogLikelihood x xHat σ =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) -
        Statistics.residualSumSquares x xHat / (2 * σ ^ 2) := by
  rfl

/-- For $\sigma > 0$, the logarithm of the joint product of independent one-dimensional Gaussian
densities `ProbabilityTheory.gaussianPDFReal` with means `xHat j` and variance $\sigma^2$ equals
`gaussianLogLikelihood x xHat σ`. -/
theorem log_prod_gaussianPDFReal_eq_gaussianLogLikelihood (x xHat : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (∏ j : ι, ProbabilityTheory.gaussianPDFReal (xHat j) ⟨σ ^ 2, sq_nonneg σ⟩ (x j)) =
      gaussianLogLikelihood x xHat σ := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro hzero
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal hzero
    exact (pow_ne_zero 2 hσ.ne') hsq
  have hpos : ∀ j : ι, 0 < ProbabilityTheory.gaussianPDFReal (xHat j) v (x j) :=
    fun j ↦ ProbabilityTheory.gaussianPDFReal_pos (xHat j) v (x j) hv
  change Real.log (∏ j : ι, ProbabilityTheory.gaussianPDFReal (xHat j) v (x j)) = _
  rw [Real.log_prod fun j _ ↦ (hpos j).ne']
  have h2pi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hsqrt_ne : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr h2pi).ne'
  have hterm : ∀ j : ι,
      Real.log (ProbabilityTheory.gaussianPDFReal (xHat j) v (x j)) =
        -(Real.log (2 * Real.pi * σ ^ 2) / 2) - (x j - xHat j) ^ 2 / (2 * σ ^ 2) := by
    intro j
    have hpdf : ProbabilityTheory.gaussianPDFReal (xHat j) v (x j) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x j - xHat j) ^ 2 / (2 * σ ^ 2)) :=
      congrFun (ProbabilityTheory.gaussianPDFReal_def (xHat j) v) (x j)
    rw [hpdf, Real.log_mul hsqrt_ne (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt h2pi.le,
      Real.log_exp]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div,
    gaussianLogLikelihood_def, Statistics.residualSumSquares_def]
  ring

/-- Gaussian negative log-likelihood $-\ln L(x \mid \hat{x}, \sigma)$. -/
noncomputable def gaussianNLL (x xHat : ι → ℝ) (σ : ℝ) : ℝ :=
  -gaussianLogLikelihood x xHat σ

/-- Unfolding identity for `gaussianNLL`. -/
lemma gaussianNLL_def (x xHat : ι → ℝ) (σ : ℝ) :
    gaussianNLL x xHat σ = -gaussianLogLikelihood x xHat σ := by
  rfl

/-- Explicit expansion of `gaussianNLL` in terms of `Real.log` and
`Statistics.residualSumSquares`. -/
lemma gaussianNLL_eq (x xHat : ι → ℝ) (σ : ℝ) :
    gaussianNLL x xHat σ =
      (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) +
        Statistics.residualSumSquares x xHat / (2 * σ ^ 2) := by
  rw [gaussianNLL_def, gaussianLogLikelihood_def]
  ring

/-- Akaike Information Criterion $\mathrm{AIC} = 2k - 2\ln L$ for parameter count $k$ and
log-likelihood `logLik`. -/
noncomputable def akaikeInfoCriterion (k : ℕ) (logLik : ℝ) : ℝ :=
  2 * (k : ℝ) - 2 * logLik

/-- Unfolding identity for `akaikeInfoCriterion`. -/
lemma akaikeInfoCriterion_def (k : ℕ) (logLik : ℝ) :
    akaikeInfoCriterion k logLik = 2 * (k : ℝ) - 2 * logLik := by
  rfl

/-- Expressing `akaikeInfoCriterion` in terms of negative log-likelihood `nll`. -/
lemma akaikeInfoCriterion_neg_eq (k : ℕ) (nll : ℝ) :
    akaikeInfoCriterion k (-nll) = 2 * (k : ℝ) + 2 * nll := by
  rw [akaikeInfoCriterion_def]
  ring

/-- Akaike Information Criterion evaluated at the Gaussian joint log-likelihood
`gaussianLogLikelihood x xHat σ`. -/
noncomputable def gaussianAIC (k : ℕ) (x xHat : ι → ℝ) (σ : ℝ) : ℝ :=
  akaikeInfoCriterion k (gaussianLogLikelihood x xHat σ)

/-- Unfolding identity for `gaussianAIC`. -/
lemma gaussianAIC_def (k : ℕ) (x xHat : ι → ℝ) (σ : ℝ) :
    gaussianAIC k x xHat σ = akaikeInfoCriterion k (gaussianLogLikelihood x xHat σ) := by
  rfl

/-- Explicit sum-of-squares expansion of `gaussianAIC`:
$2k + \mathrm{RSS}(x, \hat{x}) / \sigma^2 + |\iota| \ln(2\pi\sigma^2)$. -/
theorem gaussianAIC_eq (k : ℕ) (x xHat : ι → ℝ) (σ : ℝ) :
    gaussianAIC k x xHat σ =
      2 * (k : ℝ) + Statistics.residualSumSquares x xHat / σ ^ 2 +
        (Fintype.card ι : ℝ) * Real.log (2 * Real.pi * σ ^ 2) := by
  rw [gaussianAIC_def, akaikeInfoCriterion_def, gaussianLogLikelihood_def,
    mul_comm (2 : ℝ) (σ ^ 2), ← div_div]
  ring

/-- Difference of two `gaussianAIC` values expressed via parameter-count difference and negative
log-likelihood difference. -/
theorem gaussianAIC_sub_eq_nll (k₁ k₂ : ℕ) (x xHat₁ xHat₂ : ι → ℝ) (σ₁ σ₂ : ℝ) :
    gaussianAIC k₁ x xHat₁ σ₁ - gaussianAIC k₂ x xHat₂ σ₂ =
      2 * ((k₁ : ℝ) - (k₂ : ℝ)) + 2 * (gaussianNLL x xHat₁ σ₁ - gaussianNLL x xHat₂ σ₂) := by
  rw [gaussianAIC_def, gaussianAIC_def, akaikeInfoCriterion_def, akaikeInfoCriterion_def,
    gaussianNLL_def, gaussianNLL_def]
  ring

/-- When two candidate models share a common noise standard deviation parameter `σ`, the
`gaussianAIC` difference reduces to $2(k_1 - k_2) - (\mathrm{RSS}_2 - \mathrm{RSS}_1) / \sigma^2$
with exact cancellation of the logarithmic normalization term. -/
theorem gaussianAIC_sub_same_sigma (k₁ k₂ : ℕ) (x xHat₁ xHat₂ : ι → ℝ) (σ : ℝ) :
    gaussianAIC k₁ x xHat₁ σ - gaussianAIC k₂ x xHat₂ σ =
      2 * ((k₁ : ℝ) - (k₂ : ℝ)) -
        (Statistics.residualSumSquares x xHat₂ -
          Statistics.residualSumSquares x xHat₁) / σ ^ 2 := by
  rw [gaussianAIC_eq, gaussianAIC_eq, sub_div]
  ring

/-- Concentrated maximum-likelihood noise standard deviation estimator
$\hat{\sigma} = \sqrt{\mathrm{RSS}(x, \hat{x}) / |\iota|}$. -/
noncomputable def mleNoiseStd (x xHat : ι → ℝ) : ℝ :=
  Real.sqrt (Statistics.residualSumSquares x xHat / (Fintype.card ι : ℝ))

/-- Unfolding identity for `mleNoiseStd`. -/
lemma mleNoiseStd_def (x xHat : ι → ℝ) :
    mleNoiseStd x xHat =
      Real.sqrt (Statistics.residualSumSquares x xHat / (Fintype.card ι : ℝ)) := by
  rfl

/-- Nonnegativity of `mleNoiseStd`. -/
lemma mleNoiseStd_nonneg (x xHat : ι → ℝ) : 0 ≤ mleNoiseStd x xHat := by
  rw [mleNoiseStd_def]
  exact Real.sqrt_nonneg _

/-- Squaring `mleNoiseStd x xHat` recovers $\mathrm{RSS}(x, \hat{x}) / |\iota|$. -/
lemma mleNoiseStd_sq (x xHat : ι → ℝ) :
    (mleNoiseStd x xHat) ^ 2 = Statistics.residualSumSquares x xHat / (Fintype.card ι : ℝ) := by
  rw [mleNoiseStd_def]
  exact Real.sq_sqrt (div_nonneg (Statistics.residualSumSquares_nonneg x xHat) (Nat.cast_nonneg _))

/-- Strict positivity of `mleNoiseStd` whenever the residual sum of squares is strictly positive on
a nonempty finite index type. -/
lemma mleNoiseStd_pos [Nonempty ι] {x xHat : ι → ℝ}
    (hrss : 0 < Statistics.residualSumSquares x xHat) :
    0 < mleNoiseStd x xHat := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mleNoiseStd_def]
  exact Real.sqrt_pos.mpr (div_pos hrss hcard)

private lemma gaussianNLL_sub_mleNoiseStd_eq [Nonempty ι] {x xHat : ι → ℝ}
    (hrss : 0 < Statistics.residualSumSquares x xHat) {σ : ℝ} (hσ : 0 < σ) :
    gaussianNLL x xHat σ - gaussianNLL x xHat (mleNoiseStd x xHat) =
      (Fintype.card ι : ℝ) / 2 *
        ((mleNoiseStd x xHat) ^ 2 / σ ^ 2 - 1 -
          Real.log ((mleNoiseStd x xHat) ^ 2 / σ ^ 2)) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmle : 0 < mleNoiseStd x xHat := mleNoiseStd_pos hrss
  have hsq_mle : (mleNoiseStd x xHat) ^ 2 =
      Statistics.residualSumSquares x xHat / (Fintype.card ι : ℝ) :=
    mleNoiseStd_sq x xHat
  have hrss_eq : Statistics.residualSumSquares x xHat =
      (Fintype.card ι : ℝ) * (mleNoiseStd x xHat) ^ 2 := by
    rw [hsq_mle, mul_div_cancel₀ _ hcard.ne']
  have h2pi_mle : 0 < 2 * Real.pi * (mleNoiseStd x xHat) ^ 2 := by positivity
  have h2pi_sig : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hlog :
      Real.log (2 * Real.pi * (mleNoiseStd x xHat) ^ 2) - Real.log (2 * Real.pi * σ ^ 2) =
        Real.log ((mleNoiseStd x xHat) ^ 2 / σ ^ 2) := by
    rw [← Real.log_div h2pi_mle.ne' h2pi_sig.ne',
      mul_div_mul_left _ _ (by positivity : (2 * Real.pi) ≠ 0)]
  rw [gaussianNLL_eq, gaussianNLL_eq, hrss_eq]
  have hdiv1 : (Fintype.card ι : ℝ) * (mleNoiseStd x xHat) ^ 2 / (2 * σ ^ 2) =
      (Fintype.card ι : ℝ) / 2 * ((mleNoiseStd x xHat) ^ 2 / σ ^ 2) := by
    field_simp [hσ.ne']
  have hdiv2 : (Fintype.card ι : ℝ) * (mleNoiseStd x xHat) ^ 2 / (2 * (mleNoiseStd x xHat) ^ 2) =
      (Fintype.card ι : ℝ) / 2 := by
    field_simp [hmle.ne']
  rw [hdiv1, hdiv2]
  linarith [congrArg ((Fintype.card ι : ℝ) / 2 * ·) hlog]

/-- Strict global optimality of `mleNoiseStd`: for any positive noise standard deviation
$\sigma \neq \hat{\sigma}$, the negative log-likelihood at `mleNoiseStd x xHat` is strictly smaller
than at `σ`. -/
theorem gaussianNLL_mleNoiseStd_lt_of_ne [Nonempty ι] {x xHat : ι → ℝ}
    (hrss : 0 < Statistics.residualSumSquares x xHat) {σ : ℝ} (hσ : 0 < σ)
    (hne : σ ≠ mleNoiseStd x xHat) :
    gaussianNLL x xHat (mleNoiseStd x xHat) < gaussianNLL x xHat σ := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmle : 0 < mleNoiseStd x xHat := mleNoiseStd_pos hrss
  have hratio_pos : 0 < (mleNoiseStd x xHat) ^ 2 / σ ^ 2 := by positivity
  have hratio_ne : (mleNoiseStd x xHat) ^ 2 / σ ^ 2 ≠ 1 := by
    intro heq
    have hsq : (mleNoiseStd x xHat) ^ 2 = σ ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 hσ.ne')).mp heq
    have habs : |mleNoiseStd x xHat| = |σ| := by
      simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq
    rw [abs_of_pos hmle, abs_of_pos hσ] at habs
    exact hne habs.symm
  have hlog_lt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  have hpos_diff : 0 < gaussianNLL x xHat σ - gaussianNLL x xHat (mleNoiseStd x xHat) := by
    rw [gaussianNLL_sub_mleNoiseStd_eq hrss hσ]
    exact mul_pos (by positivity) (by linarith)
  linarith

/-- Global optimality of `mleNoiseStd`: for every $\sigma > 0$, `mleNoiseStd x xHat` minimizes
`gaussianNLL x xHat`. -/
theorem gaussianNLL_mleNoiseStd_le [Nonempty ι] {x xHat : ι → ℝ}
    (hrss : 0 < Statistics.residualSumSquares x xHat) {σ : ℝ} (hσ : 0 < σ) :
    gaussianNLL x xHat (mleNoiseStd x xHat) ≤ gaussianNLL x xHat σ := by
  rcases eq_or_ne σ (mleNoiseStd x xHat) with rfl | hne
  · exact le_rfl
  · exact (gaussianNLL_mleNoiseStd_lt_of_ne hrss hσ hne).le

/-- Concentrated (profile) Gaussian AIC difference evaluated at each model's maximum-likelihood
noise standard deviation `mleNoiseStd`:
$2(k_1 - k_2) - |\iota|\ln(\mathrm{RSS}_2 / \mathrm{RSS}_1)$. -/
theorem gaussianAIC_mleNoiseStd_sub [Nonempty ι] (k₁ k₂ : ℕ) {x xHat₁ xHat₂ : ι → ℝ}
    (h₁ : 0 < Statistics.residualSumSquares x xHat₁)
    (h₂ : 0 < Statistics.residualSumSquares x xHat₂) :
    gaussianAIC k₁ x xHat₁ (mleNoiseStd x xHat₁) -
        gaussianAIC k₂ x xHat₂ (mleNoiseStd x xHat₂) =
      2 * ((k₁ : ℝ) - (k₂ : ℝ)) -
        (Fintype.card ι : ℝ) *
          Real.log (Statistics.residualSumSquares x xHat₂ /
            Statistics.residualSumSquares x xHat₁) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [gaussianAIC_eq, gaussianAIC_eq, mleNoiseStd_sq, mleNoiseStd_sq]
  have hdiv₁ : Statistics.residualSumSquares x xHat₁ /
      (Statistics.residualSumSquares x xHat₁ / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) := by
    field_simp [h₁.ne', hcard.ne']
  have hdiv₂ : Statistics.residualSumSquares x xHat₂ /
      (Statistics.residualSumSquares x xHat₂ / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) := by
    field_simp [h₂.ne', hcard.ne']
  have hc₁ : 0 < 2 * Real.pi *
      (Statistics.residualSumSquares x xHat₁ / (Fintype.card ι : ℝ)) := by positivity
  have hc₂ : 0 < 2 * Real.pi *
      (Statistics.residualSumSquares x xHat₂ / (Fintype.card ι : ℝ)) := by positivity
  have hlog :
      Real.log (2 * Real.pi * (Statistics.residualSumSquares x xHat₂ / (Fintype.card ι : ℝ))) -
          Real.log (2 * Real.pi * (Statistics.residualSumSquares x xHat₁ / (Fintype.card ι : ℝ))) =
        Real.log (Statistics.residualSumSquares x xHat₂ /
          Statistics.residualSumSquares x xHat₁) := by
    rw [← Real.log_div hc₂.ne' hc₁.ne']
    congr 1
    field_simp [h₁.ne', h₂.ne', hcard.ne', Real.pi_ne_zero]
  rw [hdiv₁, hdiv₂]
  linarith [congrArg ((Fintype.card ι : ℝ) * ·) hlog]

end GaussianAIC

/-! ### Exponential Decay ODE, Uniform Discrete Sampling, and Decay vs. Noise AIC -/

section ExponentialDecay

/-- Exact deterministic exponential-decay trajectory $x(t) = x_0 e^{-\lambda t}$. -/
noncomputable def decayTrajectory (x₀ lam t : ℝ) : ℝ :=
  x₀ * Real.exp (-lam * t)

/-- Unfolding identity for `decayTrajectory`. -/
lemma decayTrajectory_def (x₀ lam t : ℝ) :
    decayTrajectory x₀ lam t = x₀ * Real.exp (-lam * t) := by
  rfl

/-- At $t = 0$, `decayTrajectory x₀ lam 0` evaluates to the initial state `x₀`. -/
@[simp]
lemma decayTrajectory_zero (x₀ lam : ℝ) : decayTrajectory x₀ lam 0 = x₀ := by
  simp [decayTrajectory_def]

/-- `decayTrajectory x₀ lam` satisfies the linear relaxation ODE $\dot{x}(t) = -\lambda x(t)$ for
every $t \in \mathbb{R}$. -/
theorem hasDerivAt_decayTrajectory (x₀ lam t : ℝ) :
    HasDerivAt (decayTrajectory x₀ lam) (-lam * decayTrajectory x₀ lam t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) t :=
    (hasDerivAt_id t).const_mul (-lam)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
      (Real.exp (-lam * t) * (-lam * 1)) t :=
    (Real.hasDerivAt_exp (-lam * t)).comp t hlin
  exact (hexp.const_mul x₀).congr_deriv (by rw [decayTrajectory_def]; ring)

/-- Global uniqueness for the initial-value problem $\dot{x}(t) = -\lambda x(t)$, $x(0) = x_0$ on
$\mathbb{R}$: any everywhere-differentiable solution equals `decayTrajectory x₀ lam`. -/
theorem eq_decayTrajectory_of_hasDerivAt {x : ℝ → ℝ} {x₀ lam : ℝ}
    (hderiv : ∀ t, HasDerivAt x (-lam * x t) t) (h0 : x 0 = x₀) :
    x = decayTrajectory x₀ lam := by
  let g : ℝ → ℝ := fun t ↦ x t * Real.exp (lam * t)
  have hg_deriv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s))
        (Real.exp (lam * t) * (lam * 1)) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t ((hasDerivAt_id t).const_mul lam)
    exact ((hderiv t).mul hexp).congr_deriv (by ring)
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  have hg_zero : ∀ t, deriv g t = 0 := fun t ↦ (hg_deriv t).deriv
  ext t
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  have hg0 : g 0 = x₀ := by simp [g, h0]
  have hxt : x t * Real.exp (lam * t) = x₀ := hconst.trans hg0
  calc
    x t = x t * Real.exp (lam * t) * Real.exp (-lam * t) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ = decayTrajectory x₀ lam t := by
      rw [hxt, decayTrajectory_def]

/-- Discrete trajectory of $M$ uniform-rate samples $x_0 e^{-\lambda j / f}$ at times
$t_j = j / f$ for $j \in \{0, \dots, M - 1\}$. -/
noncomputable def sampledDecay (M : ℕ) (x₀ lam f : ℝ) : Fin M → ℝ :=
  fun j ↦ decayTrajectory x₀ lam ((j : ℝ) / f)

/-- Unfolding identity for `sampledDecay`. -/
lemma sampledDecay_def (M : ℕ) (x₀ lam f : ℝ) :
    sampledDecay M x₀ lam f = fun j : Fin M ↦ decayTrajectory x₀ lam ((j : ℝ) / f) := by
  rfl

/-- Pointwise evaluation of `sampledDecay`. -/
@[simp]
lemma sampledDecay_apply (M : ℕ) (x₀ lam f : ℝ) (j : Fin M) :
    sampledDecay M x₀ lam f j = x₀ * Real.exp (-lam * (j : ℝ) / f) := by
  simp only [sampledDecay_def, decayTrajectory_def, mul_div_assoc]

/-- Amplitude factorization of `sampledDecay` as scalar multiplication of the unit-amplitude decay
trajectory. -/
lemma sampledDecay_eq_smul (M : ℕ) (x₀ lam f : ℝ) :
    sampledDecay M x₀ lam f = x₀ • sampledDecay M 1 lam f := by
  ext j
  simp

/-- Amplitude scaling of `empiricalVariance` for `sampledDecay`:
$\mathrm{Var}[x_0 e^{-\lambda j / f}] = x_0^2 \mathrm{Var}[e^{-\lambda j / f}]$. -/
lemma empiricalVariance_sampledDecay (M : ℕ) (x₀ lam f : ℝ) :
    empiricalVariance (sampledDecay M x₀ lam f) =
      x₀ ^ 2 * empiricalVariance (sampledDecay M 1 lam f) := by
  rw [sampledDecay_eq_smul, empiricalVariance_smul]

/-- Gaussian AIC for the four-parameter exponential-decay model
$\{\hat{x}_0, \hat{\lambda}, \hat{\mu}, \hat{\sigma}\}$ on $M$ uniformly sampled observations. -/
noncomputable def aicDecay (M : ℕ) (x : Fin M → ℝ) (x₀Hat lamHat μHat σHat f : ℝ) : ℝ :=
  gaussianAIC 4 x (fun j ↦ decayTrajectory x₀Hat lamHat ((j : ℝ) / f) + μHat) σHat

/-- Unfolding identity for `aicDecay`. -/
lemma aicDecay_def (M : ℕ) (x : Fin M → ℝ) (x₀Hat lamHat μHat σHat f : ℝ) :
    aicDecay M x x₀Hat lamHat μHat σHat f =
      gaussianAIC 4 x (fun j ↦ decayTrajectory x₀Hat lamHat ((j : ℝ) / f) + μHat) σHat := by
  rfl

/-- Gaussian AIC for the two-parameter pure-noise null model $\{\hat{\mu}, \hat{\sigma}\}$ on $M$
observations. -/
noncomputable def aicNoise (M : ℕ) (x : Fin M → ℝ) (μHat σHat : ℝ) : ℝ :=
  gaussianAIC 2 x (fun _ ↦ μHat) σHat

/-- Unfolding identity for `aicNoise`. -/
lemma aicNoise_def (M : ℕ) (x : Fin M → ℝ) (μHat σHat : ℝ) :
    aicNoise M x μHat σHat = gaussianAIC 2 x (fun _ ↦ μHat) σHat := by
  rfl

/-- Explicit expansion of `aicDecay`:
$8 + \hat{\sigma}^{-2} \sum_{j=0}^{M-1} (x_j - \hat{x}_0 e^{-\hat{\lambda} j / f} - \hat{\mu})^2 +
M \ln(2\pi\hat{\sigma}^2)$. -/
theorem aicDecay_eq_explicit (M : ℕ) (x : Fin M → ℝ) (x₀Hat lamHat μHat σHat f : ℝ) :
    aicDecay M x x₀Hat lamHat μHat σHat f =
      8 + (∑ j : Fin M, (x j - x₀Hat * Real.exp (-lamHat * (j : ℝ) / f) - μHat) ^ 2) / σHat ^ 2 +
        (M : ℝ) * Real.log (2 * Real.pi * σHat ^ 2) := by
  rw [aicDecay_def, gaussianAIC_eq, Statistics.residualSumSquares_def, Fintype.card_fin]
  have hsum :
      (∑ j : Fin M, (x j - (decayTrajectory x₀Hat lamHat ((j : ℝ) / f) + μHat)) ^ 2) =
        ∑ j : Fin M, (x j - x₀Hat * Real.exp (-lamHat * (j : ℝ) / f) - μHat) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [decayTrajectory_def, mul_div_assoc]
    ring
  rw [hsum]
  norm_num

/-- Explicit expansion of `aicNoise`:
$4 + \hat{\sigma}^{-2} \sum_{j=0}^{M-1} (x_j - \hat{\mu})^2 + M \ln(2\pi\hat{\sigma}^2)$. -/
theorem aicNoise_eq_explicit (M : ℕ) (x : Fin M → ℝ) (μHat σHat : ℝ) :
    aicNoise M x μHat σHat =
      4 + (∑ j : Fin M, (x j - μHat) ^ 2) / σHat ^ 2 +
        (M : ℝ) * Real.log (2 * Real.pi * σHat ^ 2) := by
  rw [aicNoise_def, gaussianAIC_eq, Statistics.residualSumSquares_def, Fintype.card_fin]
  norm_num

/-- Exact AIC difference $\mathrm{AIC}_{\mathrm{decay}} - \mathrm{AIC}_{\mathrm{noise}}$ in terms
of negative log-likelihoods: $4 + 2(\mathrm{NLL}_{\mathrm{decay}} - \mathrm{NLL}_{\mathrm{noise}})$.
-/
theorem aicDecay_sub_aicNoise_eq_nll (M : ℕ) (x : Fin M → ℝ)
    (x₀Hat lamHat μHat σDecay f μNoise σNoise : ℝ) :
    aicDecay M x x₀Hat lamHat μHat σDecay f - aicNoise M x μNoise σNoise =
      4 + 2 * (gaussianNLL x (fun j ↦ decayTrajectory x₀Hat lamHat ((j : ℝ) / f) + μHat) σDecay -
        gaussianNLL x (fun _ ↦ μNoise) σNoise) := by
  rw [aicDecay_def, aicNoise_def, gaussianAIC_sub_eq_nll]
  norm_num

/-- When the decay and pure-noise models share a common noise scale `σ`,
$\mathrm{AIC}_{\mathrm{decay}} - \mathrm{AIC}_{\mathrm{noise}} =
4 - (\mathrm{RSS}_{\mathrm{noise}} - \mathrm{RSS}_{\mathrm{decay}}) / \sigma^2$. -/
theorem aicDecay_sub_aicNoise_same_sigma (M : ℕ) (x : Fin M → ℝ)
    (x₀Hat lamHat μHat μNoise σ f : ℝ) :
    aicDecay M x x₀Hat lamHat μHat σ f - aicNoise M x μNoise σ =
      4 - (Statistics.residualSumSquares x (fun _ ↦ μNoise) -
        Statistics.residualSumSquares x
          (fun j ↦ decayTrajectory x₀Hat lamHat ((j : ℝ) / f) + μHat)) / σ ^ 2 := by
  rw [aicDecay_def, aicNoise_def, gaussianAIC_sub_same_sigma]
  norm_num

/-- For noiseless shifted decay observations $x_j = x_0 e^{-\lambda j / f} + \mu$ ($M > 0$), the
residual-sum-of-squares reduction $\mathrm{RSS}_{\mathrm{noise}} - \mathrm{RSS}_{\mathrm{decay}}$
equals $M x_0^2 \mathrm{Var}[e^{-\lambda j / f}]$. -/
theorem deltaRSS_noiseless_sampledDecay {M : ℕ} (hM : 0 < M) (x₀ lam μ f : ℝ) :
    let x : Fin M → ℝ := fun j ↦ sampledDecay M x₀ lam f j + μ
    Statistics.residualSumSquares x (fun _ ↦ Statistics.sampleMean x) -
        Statistics.residualSumSquares x (fun j ↦ decayTrajectory x₀ lam ((j : ℝ) / f) + μ) =
      (M : ℝ) * x₀ ^ 2 * empiricalVariance (sampledDecay M 1 lam f) := by
  have hne : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  intro x
  have hx_eq : (fun j : Fin M ↦ decayTrajectory x₀ lam ((j : ℝ) / f) + μ) = x := rfl
  rw [hx_eq, Statistics.residualSumSquares_self, sub_zero,
    ← Statistics.totalSumSquares_eq_residualSumSquares]
  change Statistics.totalSumSquares (fun j ↦ sampledDecay M x₀ lam f j + μ) = _
  rw [Statistics.totalSumSquares_add_const, ← card_mul_empiricalVariance_eq_totalSumSquares,
    Fintype.card_fin, empiricalVariance_sampledDecay, mul_assoc]

/-- $N$-dimensional profile AIC difference
$\Delta\mathrm{AIC} = 2 - N M \ln(1 + S / \sigma^2)$ comparing a shared-rate relaxation model
against pure Gaussian noise across $N$ dimensions with $M$ samples per dimension and signal
variance $S$. -/
noncomputable def dimDeltaAIC (N M S σ : ℝ) : ℝ :=
  2 - N * M * Real.log (1 + S / σ ^ 2)

/-- Unfolding identity for `dimDeltaAIC`. -/
lemma dimDeltaAIC_def (N M S σ : ℝ) :
    dimDeltaAIC N M S σ = 2 - N * M * Real.log (1 + S / σ ^ 2) := by
  rfl

end ExponentialDecay

/-! ### Stochastic `ProbabilityTheory.gaussianReal` Residual Expectations -/

section StochasticGaussianExpectations

open MeasureTheory ProbabilityTheory

private lemma memLp_two_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    MemLp X 2 P :=
  hX.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma integrable_add_sub_sq_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ σ : ℝ} (d : ℝ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ (d + (X ω - μ)) ^ 2) P := by
  have hlp : MemLp (fun ω ↦ d + (X ω - μ)) 2 P :=
    (memLp_const d).add ((memLp_two_of_hasLaw_gaussianReal hX).sub (memLp_const μ))
  exact hlp.integrable_sq

private lemma integral_add_sub_sq_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ σ : ℝ} (d : ℝ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, (d + (X ω - μ)) ^ 2 ∂P = d ^ 2 + σ ^ 2 := by
  have hlp : MemLp X 2 P := memLp_two_of_hasLaw_gaussianReal hX
  have hint_X : Integrable X P := hlp.integrable one_le_two
  have hint_Z : Integrable (fun ω ↦ X ω - μ) P := hint_X.sub (integrable_const μ)
  have hint_Z2 : Integrable (fun ω ↦ (X ω - μ) ^ 2) P :=
    (hlp.sub (memLp_const μ)).integrable_sq
  have hmean : ∫ ω, X ω ∂P = μ := hX.integral_eq.trans integral_id_gaussianReal
  have hvar : Var[X; P] = σ ^ 2 := hX.variance_eq.trans variance_id_gaussianReal
  have hZ_int : ∫ ω, (X ω - μ) ∂P = 0 := by
    rw [integral_sub hint_X (integrable_const μ), hmean, integral_const, probReal_univ, one_smul,
      sub_self]
  have hZ2_int : ∫ ω, (X ω - μ) ^ 2 ∂P = σ ^ 2 := by
    have hveq := variance_eq_integral hX.aemeasurable
    rw [hmean] at hveq
    exact hveq.symm.trans hvar
  have hexpand : (fun ω ↦ (d + (X ω - μ)) ^ 2) =
      fun ω ↦ (d ^ 2 + 2 * d * (X ω - μ)) + (X ω - μ) ^ 2 := by
    ext ω
    ring
  have hint_lin : Integrable (fun ω ↦ d ^ 2 + 2 * d * (X ω - μ)) P :=
    (integrable_const (d ^ 2)).fun_add (hint_Z.const_mul (2 * d))
  rw [hexpand, integral_add hint_lin hint_Z2,
    integral_add (integrable_const (d ^ 2)) (hint_Z.const_mul (2 * d)), integral_const,
    probReal_univ, one_smul, integral_const_mul, hZ_int, mul_zero, add_zero, hZ2_int]

private lemma integrable_residualSumSquares_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (s pred : ι → ℝ) {η : ι → Ω → ℝ} {μ σ : ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ Statistics.residualSumSquares (fun j ↦ s j + η j ω) pred) P := by
  simp_rw [Statistics.residualSumSquares_def]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hrew : (fun ω ↦ (s j + η j ω - pred j) ^ 2) =
      fun ω ↦ ((s j + μ - pred j) + (η j ω - μ)) ^ 2 := by
    ext ω
    ring
  rw [hrew]
  exact integrable_add_sub_sq_of_hasLaw_gaussianReal (s j + μ - pred j) (hη j)

/-- Expected residual sum of squares of noisy observations $x_j(\omega) = s_j + \eta_j(\omega)$
against the true mean trajectory $s_j + \mu$ under marginal Gaussian noise laws
$\eta_j \sim \mathcal{N}(\mu, \sigma^2)$ equals $|\iota| \sigma^2$. -/
theorem integral_residualSumSquares_trueSignal_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (s : ι → ℝ) {η : ι → Ω → ℝ} {μ σ : ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, Statistics.residualSumSquares (fun j ↦ s j + η j ω) (fun j ↦ s j + μ) ∂P =
      (Fintype.card ι : ℝ) * σ ^ 2 := by
  simp_rw [Statistics.residualSumSquares_def]
  have hrew : ∀ (ω : Ω) (j : ι),
      (s j + η j ω - (s j + μ)) ^ 2 = (0 + (η j ω - μ)) ^ 2 := fun _ _ ↦ by ring
  simp_rw [hrew]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_add_sub_sq_of_hasLaw_gaussianReal 0 (hη j)]
  have hsum : (∑ j : ι, ∫ ω, (0 + (η j ω - μ)) ^ 2 ∂P) = ∑ _j : ι, σ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using integral_add_sub_sq_of_hasLaw_gaussianReal 0 (hη j)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Expected residual sum of squares of noisy observations $x_j(\omega) = s_j + \eta_j(\omega)$
against the constant mean predictor $\bar{s} + \mu$ under marginal Gaussian noise laws
$\eta_j \sim \mathcal{N}(\mu, \sigma^2)$ equals $|\iota| (\mathrm{Var}[s] + \sigma^2)$. -/
theorem integral_residualSumSquares_constMean_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) {η : ι → Ω → ℝ} {μ σ : ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, Statistics.residualSumSquares (fun j ↦ s j + η j ω)
        (fun _ ↦ Statistics.sampleMean s + μ) ∂P =
      (Fintype.card ι : ℝ) * (empiricalVariance s + σ ^ 2) := by
  simp_rw [Statistics.residualSumSquares_def]
  have hrew : ∀ (ω : Ω) (j : ι),
      (s j + η j ω - (Statistics.sampleMean s + μ)) ^ 2 =
        ((s j - Statistics.sampleMean s) + (η j ω - μ)) ^ 2 := fun _ _ ↦ by ring
  simp_rw [hrew]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_add_sub_sq_of_hasLaw_gaussianReal (s j - Statistics.sampleMean s) (hη j)]
  have hsum :
      (∑ j : ι, ∫ ω, ((s j - Statistics.sampleMean s) + (η j ω - μ)) ^ 2 ∂P) =
        ∑ j : ι, ((s j - Statistics.sampleMean s) ^ 2 + σ ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦
      integral_add_sub_sq_of_hasLaw_gaussianReal (s j - Statistics.sampleMean s) (hη j)
  rw [hsum, Finset.sum_add_distrib, ← Statistics.totalSumSquares_def,
    ← card_mul_empiricalVariance_eq_totalSumSquares, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Expected residual-sum-of-squares reduction
$\mathbb{E}[\mathrm{RSS}_{\mathrm{noise}} - \mathrm{RSS}_{\mathrm{signal}}]$ under marginal
Gaussian noise laws $\eta_j \sim \mathcal{N}(\mu, \sigma^2)$ equals $|\iota| \mathrm{Var}[s]$,
canceling the additive noise variance $\sigma^2$. -/
theorem integral_deltaRSS_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) {η : ι → Ω → ℝ} {μ σ : ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, (Statistics.residualSumSquares (fun j ↦ s j + η j ω)
          (fun _ ↦ Statistics.sampleMean s + μ) -
        Statistics.residualSumSquares (fun j ↦ s j + η j ω) (fun j ↦ s j + μ)) ∂P =
      (Fintype.card ι : ℝ) * empiricalVariance s := by
  rw [integral_sub
      (integrable_residualSumSquares_gaussianReal s (fun _ ↦ Statistics.sampleMean s + μ) hη)
      (integrable_residualSumSquares_gaussianReal s (fun j ↦ s j + μ) hη),
    integral_residualSumSquares_constMean_gaussianReal s hη,
    integral_residualSumSquares_trueSignal_gaussianReal s hη]
  ring

private lemma sampleMean_prod_snd {N M : ℕ} (hN : 0 < N) (s₀ : Fin M → ℝ) :
    Statistics.sampleMean (fun p : Fin N × Fin M ↦ s₀ p.2) = Statistics.sampleMean s₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Statistics.sampleMean_def, Statistics.sampleMean_def, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_left _ _ hN_ne

private lemma empiricalVariance_prod_snd {N M : ℕ} (hN : 0 < N) (s₀ : Fin M → ℝ) :
    empiricalVariance (fun p : Fin N × Fin M ↦ s₀ p.2) = empiricalVariance s₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalVariance_def, empiricalVariance_def, Statistics.totalSumSquares_def,
    Statistics.totalSumSquares_def, sampleMean_prod_snd hN s₀, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_left _ _ hN_ne

/-- Across $N > 0$ identical signal channels of length $M > 0$ with common signal trajectory
`s₀ : Fin M → ℝ` and Gaussian observation noise $\eta_{i,j} \sim \mathcal{N}(\mu, \sigma^2)$
($\sigma > 0$), substituting expected residual sums of squares into the three-parameter versus
two-parameter profile AIC difference yields `dimDeltaAIC N M (empiricalVariance s₀) σ`. -/
theorem expected_profileAIC_diff_eq_dimDeltaAIC
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (s₀ : Fin M → ℝ)
    {η : Fin N × Fin M → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hη : ∀ p, HasLaw (η p) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let s : Fin N × Fin M → ℝ := fun p ↦ s₀ p.2
    2 * ((3 : ℝ) - 2) -
        (N * M : ℝ) *
          Real.log
            ((∫ ω, Statistics.residualSumSquares (fun p ↦ s p + η p ω)
                (fun _ ↦ Statistics.sampleMean s + μ) ∂P) /
              (∫ ω, Statistics.residualSumSquares (fun p ↦ s p + η p ω)
                (fun p ↦ s p + μ) ∂P)) =
      dimDeltaAIC (N : ℝ) (M : ℝ) (empiricalVariance s₀) σ := by
  have hneN : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hneM : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  intro s
  rw [integral_residualSumSquares_constMean_gaussianReal s hη,
    integral_residualSumSquares_trueSignal_gaussianReal s hη,
    empiricalVariance_prod_snd hN s₀]
  have hcard_ne : (Fintype.card (Fin N × Fin M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hratio :
      (Fintype.card (Fin N × Fin M) : ℝ) * (empiricalVariance s₀ + σ ^ 2) /
          ((Fintype.card (Fin N × Fin M) : ℝ) * σ ^ 2) =
        1 + empiricalVariance s₀ / σ ^ 2 := by
    rw [mul_div_mul_left _ _ hcard_ne, add_div, div_self (pow_ne_zero 2 hσ.ne'), add_comm]
  rw [hratio, dimDeltaAIC_def]
  ring

/-- Canonical product-measure realization of independent Gaussian observation noise: on
$\Omega = \iota \to \mathbb{R}$ equipped with the product probability measure
$\bigotimes_{j \in \iota} \mathcal{N}(\mu, \sigma^2)$, the coordinate projections are mutually
independent and each coordinate has law `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem hasLaw_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (μ σ : ℝ) :
    let P : Measure (ι → ℝ) :=
      Measure.pi (fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)
    iIndepFun (fun (j : ι) (ω : ι → ℝ) ↦ ω j) P ∧
      ∀ j : ι, HasLaw (fun ω : ι → ℝ ↦ ω j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  let ν : ι → Measure ℝ := fun _ ↦ gaussianReal μ v
  intro P
  change iIndepFun (fun (j : ι) (ω : ι → ℝ) ↦ ω j) (Measure.pi ν) ∧
    ∀ j : ι, HasLaw (fun ω : ι → ℝ ↦ ω j) (ν j) (Measure.pi ν)
  exact ⟨iIndepFun_pi fun _ ↦ aemeasurable_id, fun j ↦ (measurePreserving_eval ν j).hasLaw⟩

end StochasticGaussianExpectations

end Papers.arxiv_2511_14931
