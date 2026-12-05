module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Probability.MonteCarlo.ImportanceSampling
public import Papers.arxiv_2512_01761.TangentBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2512_01761.GaussianMoments

/-!
# Importance Sampling Estimators, Variance Bounds, and Bayesian Logistic Regression

Formalization of Section 5 and Section 6.1 (plus the mean-squared-error identity of Section 6.3) of
Solal Martin, Emilie Chouzenoux, and Víctor Elvira, *A novel sequential method for building upper
and lower bounds of moments of distributions* (`arXiv:2512.01761v2`), under standard Lean axioms.

## Main declarations

- **Proposal measures, importance weights, and estimators**: `IsProposalDensity`,
  `isProposalDensity_gaussDensity`, `proposalMeasure`,
  `isProbabilityMeasure_proposalMeasure`, `integral_proposalMeasure`, `isSampleMeasure`,
  `isProbabilityMeasure_isSampleMeasure`, `normalizedDensity`, `isNormEst`,
  `isNormEst_eq_isSampleMean`, `isUnbiasedEst`, `isUnbiasedEst_eq_isSampleMean_div`,
  `isSelfNormEst`, `isEmpiricalMeasure`, `integral_isEmpiricalMeasure` (reusing canonical
  `ProbabilityTheory.isWeight` and `ProbabilityTheory.isSampleMean`).
- **Unbiasedness, strong consistency (SLLN), exact variance, and MSE = variance identity**:
  `integral_isNormEst`, `integral_isUnbiasedEst`, `integral_isUnbiasedEst_eq_normalizedDensity`,
  `tendsto_isNormEst_ae`, `tendsto_isUnbiasedEst_ae`, `tendsto_isSelfNormEst_ae`,
  `memLp_isWeight_mul`, `integrable_mul_of_integrable_sq_div`, `variance_isUnbiasedEst`,
  `mse_isUnbiasedEst_eq_variance`, `variance_isUnbiasedEst_normalizedDensity`.
- **Printed vs. repaired variance bounds**: `isVarLowerPrinted`, `isVarUpperPrinted`,
  `variance_lt_isVarLowerPrinted_of_lt_one`, `isVarUpperPrinted_lt_variance_of_one_lt`,
  `exists_unnormalized_scale_not_isVarLowerPrinted_le`,
  `exists_unnormalized_scale_not_le_isVarUpperPrinted`,
  `exists_odd_moment_not_le_isVarUpperPrinted`, `isVarLowerBound`, `isVarUpperBound`,
  `isVarBounds_of_nonneg`, `isVarLowerBound_le_variance_and_variance_le_isVarUpperBound`.
- **Bayesian logistic target and ratio potentials**: `bayesianLogisticDensity`,
  `bayesianLogisticPotential`, `bayesianLogisticBeta`, `bayesianLogisticNu`,
  `bayesianLogisticBeta_le`, `unnormLogDensity_bayesianLogisticPotential`,
  `hasMajorantCurvature_bayesianLogisticPotential`,
  `hasMinorantCurvature_bayesianLogisticPotential`, `continuous_bayesianLogisticBeta`,
  `bayesianLogisticRatioNu`, `normConst_bayesianLogisticPotential_pos`,
  `bayesianLogisticRatioPotential`, `bayesianLogisticRatioBeta`,
  `unnormLogDensity_bayesianLogisticRatioPotential`,
  `hasMajorantCurvature_bayesianLogisticRatioPotential`,
  `hasMinorantCurvature_bayesianLogisticRatioPotential`,
  `continuous_bayesianLogisticRatioBeta`, `bayesianLogisticRatioBeta_le`,
  `integrable_monomialFun_sq_bayesianLogisticDensity_div_gaussDensity`,
  `not_isVarLowerPrinted_le_bayesianLogistic_experiment`.

## Source correspondence

- Section 5 (`05a_IS_numapp.tex`): `\eqref{is_weights_static}`, `\eqref{approx_pi}`,
  `\eqref{eq_IS_estimator_unnorm}`, `\eqref{eq_IS_estimator_norm}`, `\eqref{var_IS_unnorm}`,
  `\eqref{eq:bndI1}`, `\eqref{eq:bndZ}`, `\eqref{eq:bndI2}`, strong consistency (lines 26–31),
  and line 137 variance bounds.
- Section 6 (`06a_experimental_numapp.tex`, `06b_description_experiments.tex` lines 629–634):
  `\eqref{eq:pi}`, `\eqref{eq:phi_experiment}`, `\eqref{eq:beta_nu_pi}`, `\eqref{eq:psi_def}`,
  `\eqref{eq:variancebounds}`, and MSE = variance identity.

## Formalization notes

In Section 5.2 (`05a_IS_numapp.tex`, line 137) and Section 6.1 (`06a_experimental_numapp.tex`,
`\eqref{eq:variancebounds}`, line 54) of `arXiv:2512.01761v2`, `\mathcal{I}` is redefined in
`\eqref{eq:bndI1}` as `\int m(x) p(x) \, dx`, whereas the displayed variance bounds subtract
`\overline{\mathcal{I}}^2 / N` and `\underline{\mathcal{I}}^2 / N` without dividing by
`\underline{\mathcal{Z}}^2` and `\overline{\mathcal{Z}}^2` (or accounting for sign reversal when
`\underline{\mathcal{I}} < 0`). See `exists_unnormalized_scale_not_isVarLowerPrinted_le`,
`exists_unnormalized_scale_not_le_isVarUpperPrinted`,
`exists_odd_moment_not_le_isVarUpperPrinted`, and
`not_isVarLowerPrinted_le_bayesianLogistic_experiment` for counterexamples, and
`isVarLowerBound_le_variance_and_variance_le_isVarUpperBound` / `isVarBounds_of_nonneg` for the
repaired variance bounds.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2512_01761
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

/-! ### Section 1: Importance Sampling Estimators, Unbiasedness, Variance, and MSE -/
section ImportanceSampling
/-- A function `q : ℝ → ℝ` is a strictly positive Lebesgue proposal density if `q` is measurable,
strictly positive everywhere on `ℝ`, and integrates to `1` with respect to Lebesgue measure. -/
def IsProposalDensity (q : ℝ → ℝ) : Prop := Measurable q ∧ (∀ x : ℝ, 0 < q x) ∧ ∫ x : ℝ, q x = 1
theorem isProposalDensity_def (q : ℝ → ℝ) :
    IsProposalDensity q = (Measurable q ∧ (∀ x : ℝ, 0 < q x) ∧ ∫ x : ℝ, q x = 1) := rfl
@[simp, grind =] theorem isProposalDensity_iff (q : ℝ → ℝ) :
    IsProposalDensity q ↔ Measurable q ∧ (∀ x : ℝ, 0 < q x) ∧ ∫ x : ℝ, q x = 1 := Iff.rfl
/-- Measurability of a proposal density `q`. -/
theorem IsProposalDensity.measurable {q : ℝ → ℝ} (hq : IsProposalDensity q) : Measurable q := hq.1
/-- Strict positivity of a proposal density `q` at every point `x : ℝ`. -/
theorem IsProposalDensity.pos {q : ℝ → ℝ} (hq : IsProposalDensity q) (x : ℝ) : 0 < q x := hq.2.1 x
/-- Nonnegativity of a proposal density `q` at every point `x : ℝ`. -/
theorem IsProposalDensity.nonneg {q : ℝ → ℝ} (hq : IsProposalDensity q) (x : ℝ) : 0 ≤ q x :=
  (hq.pos x).le
/-- Nonvanishing of a proposal density `q` at every point `x : ℝ`. -/
theorem IsProposalDensity.ne_zero {q : ℝ → ℝ} (hq : IsProposalDensity q) (x : ℝ) : q x ≠ 0 :=
  (hq.pos x).ne'
/-- Normalization `∫ x, q x = 1` of a proposal density `q`. -/
theorem IsProposalDensity.integral_eq_one {q : ℝ → ℝ} (hq : IsProposalDensity q) :
    ∫ x : ℝ, q x = 1 := hq.2.2
/-- Lebesgue integrability of any proposal density `q` (automatic from `∫ x, q x = 1 ≠ 0`). -/
theorem IsProposalDensity.integrable {q : ℝ → ℝ} (hq : IsProposalDensity q) : Integrable q := by
  by_contra hni; linarith [integral_undef hni, hq.2.2]
/-- Every Gaussian density `gaussDensity μ σ` with `0 < σ` is a valid proposal density. -/
theorem isProposalDensity_gaussDensity {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    IsProposalDensity (gaussDensity μ σ) :=
  ⟨(continuous_gaussDensity μ σ).measurable, gaussDensity_pos hσ μ,
    integral_gaussDensity_eq_one hσ μ⟩
/-- Proposal measure on `ℝ` with Lebesgue density `q`, defined via `volume.withDensity`. -/
def proposalMeasure (q : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
theorem proposalMeasure_def (q : ℝ → ℝ) :
    proposalMeasure q = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) := rfl
/-- When `IsProposalDensity q`, `proposalMeasure q` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_proposalMeasure {q : ℝ → ℝ} (hq : IsProposalDensity q) :
    IsProbabilityMeasure (proposalMeasure q) := by
  constructor
  rw [proposalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hq.integrable (ae_of_all _ hq.nonneg),
    hq.integral_eq_one, ENNReal.ofReal_one]
/-- Expectation of `g : ℝ → ℝ` under `proposalMeasure q` equals `∫ x, g x * q x`. -/
theorem integral_proposalMeasure {q : ℝ → ℝ} (hq : IsProposalDensity q) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂proposalMeasure q = ∫ x : ℝ, g x * q x := by
  rw [proposalMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hq.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hq.nonneg x), smul_eq_mul, mul_comm])
/-- Integrability under `proposalMeasure q` is equivalent to Lebesgue integrability of `g * q`. -/
theorem integrable_proposalMeasure_iff {q : ℝ → ℝ} (hq : IsProposalDensity q) (g : ℝ → ℝ) :
    Integrable g (proposalMeasure q) ↔ Integrable (fun x : ℝ ↦ g x * q x) := by
  rw [proposalMeasure_def, integrable_withDensity_iff hq.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hq.nonneg x)])
/-- Joint product law `\bigotimes_{i=1}^N q(x_i) \, dx_i` of `N` independent proposal samples. -/
def isSampleMeasure (q : ℝ → ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ proposalMeasure q)
theorem isSampleMeasure_def (q : ℝ → ℝ) (N : ℕ) :
    isSampleMeasure q N = Measure.pi (fun _ : Fin N ↦ proposalMeasure q) := rfl
/-- When `IsProposalDensity q`, `isSampleMeasure q N` is a probability measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_isSampleMeasure {q : ℝ → ℝ} (hq : IsProposalDensity q) (N : ℕ) :
    IsProbabilityMeasure (isSampleMeasure q N) := by
  have : IsProbabilityMeasure (proposalMeasure q) := isProbabilityMeasure_proposalMeasure hq
  rw [isSampleMeasure_def]; infer_instance
/-- Normalized target density `\tilde{p}(x) = p(x) / \int_{\mathbb{R}} p(u) \, du`. -/
def normalizedDensity (p : ℝ → ℝ) (x : ℝ) : ℝ := p x / ∫ u : ℝ, p u
theorem normalizedDensity_def (p : ℝ → ℝ) :
    normalizedDensity p = fun x ↦ p x / ∫ u : ℝ, p u := rfl
@[simp, grind =] theorem normalizedDensity_apply (p : ℝ → ℝ) (x : ℝ) :
    normalizedDensity p x = p x / ∫ u : ℝ, p u := rfl
/-- Importance sampling normalizing-constant estimator `\widehat{Z} = N^{-1} \sum_i w_i`. -/
def isNormEst (p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, isWeight p q (x i)
theorem isNormEst_def (p q : ℝ → ℝ) (N : ℕ) :
    isNormEst p q N = fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, isWeight p q (x i) := rfl
@[simp, grind =] theorem isNormEst_apply (p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isNormEst p q N x = (N : ℝ)⁻¹ * ∑ i : Fin N, isWeight p q (x i) := rfl
/-- `isNormEst` coincides with the canonical importance sampling sample mean
`ProbabilityTheory.isSampleMean` for the constant test function `1`. -/
theorem isNormEst_eq_isSampleMean (p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isNormEst p q N x = isSampleMean (fun _ ↦ 1) p q x := by
  simp only [isNormEst_apply, isSampleMean_apply, isEstimator_apply, one_mul]
/-- Unbiased importance sampling estimator `\widehat{\mathcal{I}} = (N Z)^{-1} \sum_i w_i m_i`. -/
def isUnbiasedEst (m p q : ℝ → ℝ) (Z : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ) * Z)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i)
theorem isUnbiasedEst_def (m p q : ℝ → ℝ) (Z : ℝ) (N : ℕ) : isUnbiasedEst m p q Z N =
    fun x ↦ ((N : ℝ) * Z)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i) := rfl
@[simp, grind =] theorem isUnbiasedEst_apply (m p q : ℝ → ℝ) (Z : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isUnbiasedEst m p q Z N x = ((N : ℝ) * Z)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i) := rfl
/-- `isUnbiasedEst` equals the canonical importance sampling sample mean
`ProbabilityTheory.isSampleMean` divided by `Z`. -/
theorem isUnbiasedEst_eq_isSampleMean_div (m p q : ℝ → ℝ) (Z : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isUnbiasedEst m p q Z N x = isSampleMean m p q x / Z := by
  rw [isUnbiasedEst_apply, isSampleMean_apply, div_eq_mul_inv, mul_inv]
  have hsum : (∑ i : Fin N, isWeight p q (x i) * m (x i)) =
      ∑ i : Fin N, isEstimator m p q (x i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [isEstimator_apply, mul_comm]
  rw [hsum]; ring
/-- Self-normalized importance sampling estimator `\widetilde{\mathcal{I}} = (N \widehat{Z})^{-1}
\sum_i w_i m_i`. -/
def isSelfNormEst (m p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ) * isNormEst p q N x)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i)
theorem isSelfNormEst_def (m p q : ℝ → ℝ) (N : ℕ) : isSelfNormEst m p q N =
    fun x ↦ ((N : ℝ) * isNormEst p q N x)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i) := rfl
@[simp, grind =] theorem isSelfNormEst_apply (m p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isSelfNormEst m p q N x =
      ((N : ℝ) * isNormEst p q N x)⁻¹ * ∑ i : Fin N, isWeight p q (x i) * m (x i) := rfl
/-- Relation `isSelfNormEst m p q N x = isUnbiasedEst m p q (isNormEst p q N x) N x`. -/
theorem isSelfNormEst_eq_isUnbiasedEst (m p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isSelfNormEst m p q N x = isUnbiasedEst m p q (isNormEst p q N x) N x := rfl
/-- Importance sampling empirical measure
`\widehat{p}_{\mathrm{IS}} = \sum_{i=1}^N (N \widehat{\mathcal{Z}})^{-1} w(x_i) \delta_{x_i}`. -/
def isEmpiricalMeasure (p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) : Measure ℝ :=
  ∑ i : Fin N,
    ENNReal.ofReal (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) • Measure.dirac (x i)
theorem isEmpiricalMeasure_def (p q : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    isEmpiricalMeasure p q N x = ∑ i : Fin N,
      ENNReal.ofReal (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) •
        Measure.dirac (x i) := rfl
private lemma nonneg_normWeight {p q : ℝ → ℝ} {N : ℕ} {x : Fin N → ℝ}
    (hq : IsProposalDensity q) (hp : ∀ i : Fin N, 0 ≤ p (x i)) (hZ : 0 < isNormEst p q N x)
    (i : Fin N) : 0 ≤ ((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i) :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) hZ.le))
    (div_nonneg (hp i) (hq.nonneg (x i)))
/-- Integrating any test function `m : ℝ → ℝ` against `isEmpiricalMeasure p q N x` yields
`isSelfNormEst m p q N x` when `IsProposalDensity q`, `∀ i, 0 ≤ p (x i)`, and
`0 < isNormEst p q N x`. -/
theorem integral_isEmpiricalMeasure (m : ℝ → ℝ) {p q : ℝ → ℝ} {N : ℕ} {x : Fin N → ℝ}
    (hq : IsProposalDensity q) (hp : ∀ i : Fin N, 0 ≤ p (x i)) (hZ : 0 < isNormEst p q N x) :
    ∫ u : ℝ, m u ∂isEmpiricalMeasure p q N x = isSelfNormEst m p q N x := by
  rw [isEmpiricalMeasure_def, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne]
  calc ∑ i : Fin N,
        ∫ u : ℝ, m u ∂(ENNReal.ofReal (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) •
          Measure.dirac (x i))
      = ∑ i : Fin N, (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) * m (x i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (nonneg_normWeight hq hp hZ i), smul_eq_mul]
    _ = isSelfNormEst m p q N x := by
        rw [isSelfNormEst_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- When `IsProposalDensity q`, `∀ i, 0 ≤ p (x i)`, and `0 < isNormEst p q N x`, the empirical
measure `isEmpiricalMeasure p q N x` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_isEmpiricalMeasure {p q : ℝ → ℝ} {N : ℕ} {x : Fin N → ℝ}
    (hq : IsProposalDensity q) (hp : ∀ i : Fin N, 0 ≤ p (x i)) (hZ : 0 < isNormEst p q N x) :
    IsProbabilityMeasure (isEmpiricalMeasure p q N x) := by
  constructor
  have hN_ne : (N : ℝ) ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by
    rwa [isNormEst_apply, h0, inv_zero, zero_mul] at hZ)
  rw [← lintegral_one, isEmpiricalMeasure_def, lintegral_finsetSum_measure]
  have hterm : ∀ i : Fin N,
      (∫⁻ _ : ℝ, 1 ∂(ENNReal.ofReal (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) •
        Measure.dirac (x i))) =
      ENNReal.ofReal (((N : ℝ) * isNormEst p q N x)⁻¹ * isWeight p q (x i)) := fun i ↦ by
    rw [lintegral_smul_measure, lintegral_one, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ nonneg_normWeight hq hp hZ i, ← Finset.mul_sum]
  have hsum : ∑ i : Fin N, isWeight p q (x i) = (N : ℝ) * isNormEst p q N x := by
    rw [isNormEst_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  rw [hsum, inv_mul_cancel₀ (mul_ne_zero hN_ne hZ.ne'), ENNReal.ofReal_one]
private lemma integral_sum_comp_isSampleMeasure {q g : ℝ → ℝ} {N : ℕ}
    (hq : IsProposalDensity q) (hg : Integrable g (proposalMeasure q)) :
    ∫ x : Fin N → ℝ, (∑ i : Fin N, g (x i)) ∂isSampleMeasure q N =
      (N : ℝ) * ∫ u : ℝ, g u ∂proposalMeasure q := by
  have : IsProbabilityMeasure (proposalMeasure q) := isProbabilityMeasure_proposalMeasure hq
  rw [isSampleMeasure_def, integral_finsetSum _ fun i _ ↦ integrable_comp_eval hg]
  have hcoord : ∀ i : Fin N,
      (∫ x : Fin N → ℝ, g (x i) ∂Measure.pi (fun _ : Fin N ↦ proposalMeasure q)) =
        ∫ u : ℝ, g u ∂proposalMeasure q := fun _ ↦ integral_comp_eval hg.aestronglyMeasurable
  simp_rw [hcoord]; simp
private lemma isWeight_mul_q {m p q : ℝ → ℝ} (hq : IsProposalDensity q) (u : ℝ) :
    isWeight p q u * m u * q u = m u * p u := by
  rw [isWeight_apply]; have hqu := hq.ne_zero u; field_simp [hqu]
private lemma isWeight_sq_mul_q {m p q : ℝ → ℝ} (hq : IsProposalDensity q) (u : ℝ) :
    (isWeight p q u * m u) ^ 2 * q u = m u ^ 2 * p u ^ 2 / q u := by
  rw [isWeight_apply]; have hqu := hq.ne_zero u; field_simp [hqu]
/-- Unbiasedness of `isUnbiasedEst`: for `0 < N`, `IsProposalDensity q`, `0 < Z`, and integrable
`u ↦ m u * p u`, its expectation under `isSampleMeasure q N` equals `(∫ u, m u * p u) / Z`. -/
theorem integral_isUnbiasedEst {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsProposalDensity q) (hZ : 0 < Z) (hmp : Integrable (fun u : ℝ ↦ m u * p u)) :
    ∫ x, isUnbiasedEst m p q Z N x ∂isSampleMeasure q N = (∫ u : ℝ, m u * p u) / Z := by
  have hwm_int : Integrable (fun u : ℝ ↦ isWeight p q u * m u) (proposalMeasure q) :=
    (integrable_proposalMeasure_iff hq _).mpr
      (hmp.congr (ae_of_all _ fun u ↦ (isWeight_mul_q hq u).symm))
  have hwm_eq : ∫ u : ℝ, isWeight p q u * m u ∂proposalMeasure q = ∫ u : ℝ, m u * p u := by
    rw [integral_proposalMeasure hq]
    exact integral_congr_ae (ae_of_all _ fun u ↦ isWeight_mul_q hq u)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [isUnbiasedEst_apply]
  rw [integral_const_mul,
    integral_sum_comp_isSampleMeasure (g := fun u ↦ isWeight p q u * m u) hq hwm_int,
    hwm_eq, eq_div_iff hZ.ne']
  calc (((N : ℝ) * Z)⁻¹ * ((N : ℝ) * ∫ u : ℝ, m u * p u)) * Z
      = (((N : ℝ) * Z) * ((N : ℝ) * Z)⁻¹) * ∫ u : ℝ, m u * p u := by ring
    _ = ∫ u : ℝ, m u * p u := by rw [mul_inv_cancel₀ (mul_ne_zero hN_ne hZ.ne'), one_mul]
/-- Unbiasedness of `isNormEst`: for `0 < N`, `IsProposalDensity q`, and Lebesgue-integrable `p`,
its expectation under `isSampleMeasure q N` equals `∫ u, p u`. -/
theorem integral_isNormEst {p q : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsProposalDensity q) (hp : Integrable p) :
    ∫ x, isNormEst p q N x ∂isSampleMeasure q N = ∫ u : ℝ, p u := by
  have h := integral_isUnbiasedEst (m := fun _ ↦ 1) hN hq one_pos (by simpa only [one_mul] using hp)
  simpa only [isUnbiasedEst_def, mul_one, one_mul, div_one, ← isNormEst_def] using h
/-- Normalized-density form of unbiasedness: when `Z = ∫ u, p u` and `0 < Z`, the expectation of
`isUnbiasedEst m p q Z N` equals `∫ u, m u * normalizedDensity p u`. -/
theorem integral_isUnbiasedEst_eq_normalizedDensity {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ}
    (hN : 0 < N) (hq : IsProposalDensity q) (hZ_eq : Z = ∫ u : ℝ, p u) (hZ : 0 < Z)
    (hmp : Integrable (fun u : ℝ ↦ m u * p u)) :
    ∫ x, isUnbiasedEst m p q Z N x ∂isSampleMeasure q N =
      ∫ u : ℝ, m u * normalizedDensity p u := by
  rw [integral_isUnbiasedEst hN hq hZ hmp, hZ_eq]
  simp only [normalizedDensity_apply, ← mul_div_assoc, integral_div]
/-- Lebesgue integrability of `u ↦ m u ^ 2 * p u ^ 2 / q u` under `IsProposalDensity q` and
`AEStronglyMeasurable` assumptions on `m` and `p` implies `MemLp ... 2 (proposalMeasure q)`. -/
theorem memLp_isWeight_mul {m p q : ℝ → ℝ} (hq : IsProposalDensity q)
    (hm : AEStronglyMeasurable m volume) (hp : AEStronglyMeasurable p volume)
    (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) :
    MemLp (fun u : ℝ ↦ isWeight p q u * m u) 2 (proposalMeasure q) := by
  have hasm_vol : AEStronglyMeasurable (fun u : ℝ ↦ isWeight p q u * m u) volume := by
    rw [show (fun u : ℝ ↦ isWeight p q u * m u) = fun u ↦ (p u * (q u)⁻¹) * m u by
      ext u; simp [isWeight_apply, div_eq_mul_inv]]
    exact (hp.mul hq.measurable.inv.aestronglyMeasurable).mul hm
  have hasm_prop : AEStronglyMeasurable (fun u : ℝ ↦ isWeight p q u * m u) (proposalMeasure q) := by
    rw [proposalMeasure_def]; exact hasm_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq hasm_prop, integrable_proposalMeasure_iff hq]
  exact hint.congr (ae_of_all _ fun u ↦ (isWeight_sq_mul_q hq u).symm)
/-- Lebesgue integrability of `u ↦ m u ^ 2 * p u ^ 2 / q u` under `IsProposalDensity q` and
`AEStronglyMeasurable` assumptions on `m` and `p` implies integrability of `u ↦ m u * p u`. -/
theorem integrable_mul_of_integrable_sq_div {m p q : ℝ → ℝ} (hq : IsProposalDensity q)
    (hm : AEStronglyMeasurable m volume) (hp : AEStronglyMeasurable p volume)
    (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) :
    Integrable (fun u : ℝ ↦ m u * p u) := by
  have : IsProbabilityMeasure (proposalMeasure q) := isProbabilityMeasure_proposalMeasure hq
  have hL1 := (integrable_proposalMeasure_iff hq _).mp
    ((memLp_isWeight_mul hq hm hp hint).integrable one_le_two)
  exact hL1.congr (ae_of_all _ fun u ↦ isWeight_mul_q hq u)
/-- Exact variance formula for the unbiased importance sampling estimator `isUnbiasedEst`:
`\mathrm{Var}_q(\widehat{\mathcal{I}}) = (N Z^2)^{-1} \int m(u)^2 p(u)^2 / q(u) \, du -
N^{-1} ((\int m(u) p(u) \, du) / Z)^2`. -/
theorem variance_isUnbiasedEst {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsProposalDensity q) (hZ : 0 < Z) (hm : AEStronglyMeasurable m volume)
    (hp : AEStronglyMeasurable p volume) (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) :
    variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) =
      ((N : ℝ) * Z ^ 2)⁻¹ * (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) -
        (N : ℝ)⁻¹ * ((∫ u : ℝ, m u * p u) / Z) ^ 2 := by
  have : IsProbabilityMeasure (proposalMeasure q) := isProbabilityMeasure_proposalMeasure hq
  let Y : ℝ → ℝ := fun u ↦ isWeight p q u * m u
  have hY : MemLp Y 2 (proposalMeasure q) := memLp_isWeight_mul hq hm hp hint
  have hvar_sum : variance (fun x : Fin N → ℝ ↦ ∑ i : Fin N, Y (x i)) (isSampleMeasure q N) =
      (N : ℝ) * variance Y (proposalMeasure q) := by
    have hpi := variance_sum_pi (μ := fun _ : Fin N ↦ proposalMeasure q)
      (X := fun _ : Fin N ↦ Y) (fun _ ↦ hY)
    rw [show (∑ i : Fin N, fun ω : Fin N → ℝ ↦ Y (ω i)) = fun x ↦ ∑ i, Y (x i) by ext x; simp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
    rwa [isSampleMeasure_def]
  have hY_sq : (proposalMeasure q)[Y ^ 2] = ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u := by
    change (∫ u : ℝ, Y u ^ 2 ∂proposalMeasure q) = _; rw [integral_proposalMeasure hq]
    exact integral_congr_ae (ae_of_all _ fun u ↦ isWeight_sq_mul_q hq u)
  have hY_mean : (proposalMeasure q)[Y] = ∫ u : ℝ, m u * p u := by
    change (∫ u : ℝ, Y u ∂proposalMeasure q) = _; rw [integral_proposalMeasure hq]
    exact integral_congr_ae (ae_of_all _ fun u ↦ isWeight_mul_q hq u)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; have hZ_ne : Z ≠ 0 := hZ.ne'
  rw [isUnbiasedEst_def, variance_const_mul, hvar_sum, variance_eq_sub hY, hY_sq, hY_mean]
  set J := ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u; set I := ∫ u : ℝ, m u * p u
  rw [show ((N : ℝ) * Z ^ 2)⁻¹ * J - (N : ℝ)⁻¹ * (I / Z) ^ 2 = (J - I ^ 2) / ((N : ℝ) * Z ^ 2) by
    field_simp [hN_ne, hZ_ne], eq_div_iff (mul_ne_zero hN_ne (pow_ne_zero 2 hZ_ne))]
  calc (((N : ℝ) * Z)⁻¹) ^ 2 * ((N : ℝ) * (J - I ^ 2)) * ((N : ℝ) * Z ^ 2)
      = ((((N : ℝ) * Z) * ((N : ℝ) * Z)⁻¹) ^ 2) * (J - I ^ 2) := by ring
    _ = J - I ^ 2 := by rw [mul_inv_cancel₀ (mul_ne_zero hN_ne hZ_ne), one_pow, one_mul]
/-- Normalized-moment form of the importance sampling variance formula when `Z = ∫ u, p u`. -/
theorem variance_isUnbiasedEst_normalizedDensity {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ}
    (hN : 0 < N) (hq : IsProposalDensity q) (hZ_eq : Z = ∫ u : ℝ, p u) (hZ : 0 < Z)
    (hm : AEStronglyMeasurable m volume) (hp : AEStronglyMeasurable p volume)
    (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) :
    variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) =
      ((N : ℝ) * Z ^ 2)⁻¹ * (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) -
        (N : ℝ)⁻¹ * (∫ u : ℝ, m u * normalizedDensity p u) ^ 2 := by
  rw [variance_isUnbiasedEst hN hq hZ hm hp hint, hZ_eq]
  simp only [normalizedDensity_apply, ← mul_div_assoc, integral_div]
/-- Population identity equating the mean squared error of `isUnbiasedEst m p q Z N` around
`(∫ u, m u * p u) / Z` to its variance under `isSampleMeasure q N`. -/
theorem mse_isUnbiasedEst_eq_variance {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsProposalDensity q) (hZ : 0 < Z) (hm : AEStronglyMeasurable m volume)
    (hp : AEStronglyMeasurable p volume) (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) :
    ∫ x, ((∫ u : ℝ, m u * p u) / Z - isUnbiasedEst m p q Z N x) ^ 2 ∂isSampleMeasure q N =
      variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) := by
  have : IsProbabilityMeasure (proposalMeasure q) := isProbabilityMeasure_proposalMeasure hq
  have hY := memLp_isWeight_mul hq hm hp hint
  have hsum : MemLp (fun x : Fin N → ℝ ↦ ∑ i : Fin N, isWeight p q (x i) * m (x i)) 2
      (isSampleMeasure q N) := by
    rw [isSampleMeasure_def]
    exact (memLp_congr_ae (ae_of_all _ fun x ↦ by simp)).mp
      (memLp_finsetSum' (Finset.univ : Finset (Fin N))
        (μ := Measure.pi (fun _ : Fin N ↦ proposalMeasure q))
        (f := fun i (x : Fin N → ℝ) ↦ isWeight p q (x i) * m (x i))
        (fun i _ ↦ hY.comp_measurePreserving (measurePreserving_eval _ i)))
  have hest : MemLp (isUnbiasedEst m p q Z N) 2 (isSampleMeasure q N) := by
    rw [isUnbiasedEst_def]; exact hsum.const_mul _
  have hmean := integral_isUnbiasedEst hN hq hZ (integrable_mul_of_integrable_sq_div hq hm hp hint)
  rw [variance_eq_integral hest.aemeasurable]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hmean]; ring)
private lemma tendsto_isSampleMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p q : ℝ → ℝ} {X : ℕ → Ω → ℝ} (hq : IsProposalDensity q)
    (hmp : Integrable (fun u : ℝ ↦ m u * p u))
    (hX : ∀ i : ℕ, HasLaw (X i) (proposalMeasure q) P)
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ isSampleMean m p q (fun i : Fin N ↦ X i ω)) atTop
      (𝓝 (∫ u : ℝ, m u * p u)) := by
  let g : ℝ → ℝ := isEstimator m p q
  have hg_int : Integrable g (proposalMeasure q) :=
    (integrable_proposalMeasure_iff hq g).mpr
      (hmp.congr (ae_of_all _ fun u ↦ by
        simp only [g, isEstimator_apply, isWeight_apply]
        have hq0 : q u ≠ 0 := hq.ne_zero u
        field_simp [hq0]))
  have hg_mean : ∫ u : ℝ, g u ∂proposalMeasure q = ∫ u : ℝ, m u * p u := by
    rw [integral_proposalMeasure hq]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      simp only [g, isEstimator_apply, isWeight_apply]
      have hq0 : q u ≠ 0 := hq.ne_zero u
      field_simp [hq0])
  have hg_law : HasLaw g ((proposalMeasure q).map g) (proposalMeasure q) :=
    hasLaw_map hg_int.aemeasurable
  have hY_law : ∀ i : ℕ, HasLaw (g ∘ X i) ((proposalMeasure q).map g) P :=
    fun i ↦ hg_law.comp (hX i)
  have hY_int : Integrable (g ∘ X 0) P := (hX 0).integrable_fun_comp hg_int
  have hY_indep : Pairwise (fun i j ↦ IndepFun (g ∘ X i) (g ∘ X j) P) := fun i j hij ↦
    (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable
      ((hX i).map_eq ▸ hg_int.aemeasurable) ((hX j).map_eq ▸ hg_int.aemeasurable)
  have hY_ident : ∀ i : ℕ, IdentDistrib (g ∘ X i) (g ∘ X 0) P P :=
    fun i ↦ (hY_law i).identDistrib (hY_law 0)
  have hY_exp : P[g ∘ X 0] = ∫ u : ℝ, m u * p u := by
    rw [(hX 0).integral_comp hg_int.aestronglyMeasurable, hg_mean]
  have hslln := ProbabilityTheory.strong_law_ae (fun i ↦ g ∘ X i) hY_int hY_indep hY_ident
  rw [hY_exp] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [smul_eq_mul, isSampleMean_apply, Function.comp_apply, g]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ isEstimator m p q (X i ω))]
/-- Strong consistency (SLLN) of the normalizing-constant estimator `isNormEst`: for any i.i.d.
proposal sequence `X : ℕ → Ω → ℝ` with law `proposalMeasure q` under `P`, `IsProposalDensity q`,
and `Integrable p`, `isNormEst p q N (X 0 ω, ..., X (N-1) ω) → ∫ u, p u` almost surely as
`N → ∞`. (Note `IsProbabilityMeasure P` holds automatically from `hX 0` and `hq`.) -/
theorem tendsto_isNormEst_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℝ → ℝ} {X : ℕ → Ω → ℝ} (hq : IsProposalDensity q) (hp : Integrable p)
    (hX : ∀ i : ℕ, HasLaw (X i) (proposalMeasure q) P)
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ isNormEst p q N (fun i : Fin N ↦ X i ω)) atTop
      (𝓝 (∫ u : ℝ, p u)) := by
  have h := tendsto_isSampleMean_ae (m := fun _ ↦ 1) hq (by simpa only [one_mul] using hp) hX hindep
  simpa only [one_mul, ← isNormEst_eq_isSampleMean] using h
/-- Strong consistency (SLLN) of the unbiased importance sampling estimator `isUnbiasedEst`: for any
i.i.d. proposal sequence `X : ℕ → Ω → ℝ` with law `proposalMeasure q` under `P`,
`IsProposalDensity q`, `0 < Z`, and `Integrable (fun u ↦ m u * p u)`,
`isUnbiasedEst m p q Z N (X 0 ω, ..., X (N-1) ω) → (∫ u, m u * p u) / Z` almost surely as
`N → ∞`. -/
theorem tendsto_isUnbiasedEst_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p q : ℝ → ℝ} {Z : ℝ} {X : ℕ → Ω → ℝ} (hq : IsProposalDensity q) (hZ : 0 < Z)
    (hmp : Integrable (fun u : ℝ ↦ m u * p u))
    (hX : ∀ i : ℕ, HasLaw (X i) (proposalMeasure q) P)
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ isUnbiasedEst m p q Z N (fun i : Fin N ↦ X i ω)) atTop
      (𝓝 ((∫ u : ℝ, m u * p u) / Z)) := by
  filter_upwards [tendsto_isSampleMean_ae hq hmp hX hindep] with ω hω
  simp_rw [isUnbiasedEst_eq_isSampleMean_div]
  exact hω.div tendsto_const_nhds hZ.ne'
/-- Strong consistency (SLLN) of the self-normalized importance sampling estimator `isSelfNormEst`:
for any i.i.d. proposal sequence `X : ℕ → Ω → ℝ` with law `proposalMeasure q` under `P`,
`IsProposalDensity q`, `0 < ∫ u, p u`, `Integrable p`, and `Integrable (fun u ↦ m u * p u)`,
`isSelfNormEst m p q N (X 0 ω, ..., X (N-1) ω) → (∫ u, m u * p u) / ∫ u, p u` almost surely as
`N → ∞`. -/
theorem tendsto_isSelfNormEst_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p q : ℝ → ℝ} {X : ℕ → Ω → ℝ} (hq : IsProposalDensity q) (hp_pos : 0 < ∫ u : ℝ, p u)
    (hp : Integrable p) (hmp : Integrable (fun u : ℝ ↦ m u * p u))
    (hX : ∀ i : ℕ, HasLaw (X i) (proposalMeasure q) P)
    (hindep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ isSelfNormEst m p q N (fun i : Fin N ↦ X i ω)) atTop
      (𝓝 ((∫ u : ℝ, m u * p u) / ∫ u : ℝ, p u)) := by
  filter_upwards [tendsto_isSampleMean_ae hq hmp hX hindep,
    tendsto_isNormEst_ae hq hp hX hindep] with ω hnum hden
  simp_rw [isSelfNormEst_eq_isUnbiasedEst, isUnbiasedEst_eq_isSampleMean_div]
  exact hnum.div hden hp_pos.ne'
end ImportanceSampling

/-! ### Section 2: Printed vs. Repaired Importance Sampling Variance Bounds -/
section VarianceBounds
/-- Printed importance sampling variance lower-bound expression `(N Z_hi^2)⁻¹ J_lo - I_hi^2 / N`. -/
def isVarLowerPrinted (N : ℕ) (Z_hi I_hi J_lo : ℝ) : ℝ :=
  ((N : ℝ) * Z_hi ^ 2)⁻¹ * J_lo - I_hi ^ 2 / (N : ℝ)
theorem isVarLowerPrinted_def (N : ℕ) : isVarLowerPrinted N =
    fun Z_hi I_hi J_lo ↦ ((N : ℝ) * Z_hi ^ 2)⁻¹ * J_lo - I_hi ^ 2 / (N : ℝ) := rfl
@[simp, grind =] theorem isVarLowerPrinted_apply (N : ℕ) (Z_hi I_hi J_lo : ℝ) :
    isVarLowerPrinted N Z_hi I_hi J_lo = ((N : ℝ) * Z_hi ^ 2)⁻¹ * J_lo - I_hi ^ 2 / (N : ℝ) := rfl
/-- Printed importance sampling variance upper-bound expression `(N Z_lo^2)⁻¹ J_hi - I_lo^2 / N`. -/
def isVarUpperPrinted (N : ℕ) (Z_lo I_lo J_hi : ℝ) : ℝ :=
  ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - I_lo ^ 2 / (N : ℝ)
theorem isVarUpperPrinted_def (N : ℕ) : isVarUpperPrinted N =
    fun Z_lo I_lo J_hi ↦ ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - I_lo ^ 2 / (N : ℝ) := rfl
@[simp, grind =] theorem isVarUpperPrinted_apply (N : ℕ) (Z_lo I_lo J_hi : ℝ) :
    isVarUpperPrinted N Z_lo I_lo J_hi = ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - I_lo ^ 2 / (N : ℝ) := rfl
/-- Whenever `0 < Z < 1` and `∫ u, m u * p u ≠ 0`, even with exact intermediate bounds
`(Z_hi, I_hi, J_lo) = (Z, I, J)`, `isVarLowerPrinted` strictly exceeds the true variance. -/
theorem variance_lt_isVarLowerPrinted_of_lt_one {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ}
    (hN : 0 < N) (hq : IsProposalDensity q) (hZ : 0 < Z) (hZ1 : Z < 1)
    (hm : AEStronglyMeasurable m volume) (hp : AEStronglyMeasurable p volume)
    (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) (hI : ∫ u : ℝ, m u * p u ≠ 0) :
    variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) <
      isVarLowerPrinted N Z (∫ u : ℝ, m u * p u) (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) := by
  rw [variance_isUnbiasedEst hN hq hZ hm hp hint, isVarLowerPrinted_apply]
  set I := ∫ u : ℝ, m u * p u
  have hlt : I ^ 2 < (I / Z) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hZ)]
    exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero hI) (by nlinarith)
  have hdiv : I ^ 2 / (N : ℝ) < (N : ℝ)⁻¹ * (I / Z) ^ 2 := by
    rw [show I ^ 2 / (N : ℝ) = (N : ℝ)⁻¹ * I ^ 2 by ring]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr (Nat.cast_pos.mpr hN))
  linarith
/-- Whenever `1 < Z` and `∫ u, m u * p u ≠ 0`, even with exact intermediate bounds
`(Z_lo, I_lo, J_hi) = (Z, I, J)`, `isVarUpperPrinted` is strictly smaller than the true variance. -/
theorem isVarUpperPrinted_lt_variance_of_one_lt {m p q : ℝ → ℝ} {Z : ℝ} {N : ℕ}
    (hN : 0 < N) (hq : IsProposalDensity q) (hZ1 : 1 < Z)
    (hm : AEStronglyMeasurable m volume) (hp : AEStronglyMeasurable p volume)
    (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u)) (hI : ∫ u : ℝ, m u * p u ≠ 0) :
    isVarUpperPrinted N Z (∫ u : ℝ, m u * p u) (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) <
      variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) := by
  have hZ : 0 < Z := zero_lt_one.trans hZ1
  rw [variance_isUnbiasedEst hN hq hZ hm hp hint, isVarUpperPrinted_apply]
  set I := ∫ u : ℝ, m u * p u
  have hlt : (I / Z) ^ 2 < I ^ 2 := by
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hZ)]
    exact lt_mul_of_one_lt_right (sq_pos_of_ne_zero hI) (by nlinarith)
  have hdiv : (N : ℝ)⁻¹ * (I / Z) ^ 2 < I ^ 2 / (N : ℝ) := by
    rw [show I ^ 2 / (N : ℝ) = (N : ℝ)⁻¹ * I ^ 2 by ring]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr (Nat.cast_pos.mpr hN))
  linarith
private def scaledGaussPotential (A x : ℝ) : ℝ :=
  quadPotential x + (-Real.log (A * (Real.sqrt (2 * Real.pi))⁻¹))
private lemma hasMajorantCurvature_scaledGaussPotential (A : ℝ) :
    HasMajorantCurvature (scaledGaussPotential A) (fun _ ↦ 1) :=
  hasMajorantCurvature_quadPotential.add_const (-Real.log (A * (Real.sqrt (2 * Real.pi))⁻¹))
private lemma hasMinorantCurvature_scaledGaussPotential (A : ℝ) :
    HasMinorantCurvature (scaledGaussPotential A) (fun _ ↦ 1) :=
  hasMinorantCurvature_quadPotential.add_convex
    (differentiable_const (-Real.log (A * (Real.sqrt (2 * Real.pi))⁻¹)))
    (convexOn_const _ convex_univ)
private lemma unnormLogDensity_scaledGaussPotential {A : ℝ} (hA : 0 < A) :
    unnormLogDensity (scaledGaussPotential A) = fun x ↦ A * gaussDensity 0 1 x := by
  ext x
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
  rw [unnormLogDensity_apply, scaledGaussPotential, quadPotential_apply, gaussDensity_apply]
  have hneg : -(x ^ 2 / 2 + -Real.log (A * (Real.sqrt (2 * Real.pi))⁻¹)) =
      Real.log (A * (Real.sqrt (2 * Real.pi))⁻¹) + (-x ^ 2 / 2) := by ring
  rw [hneg, Real.exp_add, Real.exp_log (mul_pos hA (inv_pos.mpr hpi))]
  simp only [one_pow, mul_one, sub_zero]; ring
private lemma integral_sq_mul_gaussDensity_zero {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * gaussDensity 0 σ x = σ ^ 2 := by
  have h := integral_pow_two_mul_mul_gaussianPDFReal_zero hσ 1
  have hdf : (Nat.doubleFactorial (2 * 1 - 1) : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
  rw [show 2 * 1 = 2 by rfl, hdf, mul_one] at h
  exact h
private lemma integral_mul_gaussDensity_zero_one : ∫ x : ℝ, x * gaussDensity 0 1 x = 0 := by
  have h := integral_pow_two_mul_add_one_mul_gaussianPDFReal_zero 1 0
  simp only [Nat.mul_zero, zero_add, pow_one] at h
  exact h
private lemma scaledGaussPotential_normConst_and_moment2 {A : ℝ} (hA : 0 < A) :
    normConst (scaledGaussPotential A) = A ∧
      momentIntegral (monomialFun 2) (scaledGaussPotential A) = A ∧
      Integrable (fun u : ℝ ↦ (monomialFun 2 u) ^ 2 *
        (unnormLogDensity (scaledGaussPotential A) u) ^ 2 / gaussDensity 0 1 u) := by
  have hφ := unnormLogDensity_scaledGaussPotential hA
  refine ⟨?_, ?_, ?_⟩
  · rw [normConst_def, hφ, integral_const_mul, integral_gaussDensity_eq_one one_pos 0, mul_one]
  · rw [momentIntegral_def, hφ]
    have hfn : (fun x : ℝ ↦ monomialFun 2 x * (A * gaussDensity 0 1 x)) =
        fun x ↦ A * (x ^ 2 * gaussDensity 0 1 x) := by ext x; simp only [monomialFun_apply]; ring
    rw [hfn, integral_const_mul, integral_sq_mul_gaussDensity_zero one_pos, one_pow, mul_one]
  · refine (integrable_abs_pow_mul_gaussDensity one_pos 0 4 |>.const_mul (A ^ 2)).congr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have habs : |u| ^ 4 = u ^ 4 := by
      calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
        _ = (u ^ 2) ^ 2 := by rw [sq_abs]
        _ = u ^ 4 := by ring
    have hqu : gaussDensity 0 1 u ≠ 0 := (gaussDensity_pos one_pos 0 u).ne'
    rw [habs, hφ, monomialFun_apply]; field_simp [hqu]
private lemma aestronglyMeasurable_monomialFun (k : ℕ) :
    AEStronglyMeasurable (monomialFun k) volume := by
  rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable
/-- Counterexample on a scaled Gaussian potential (`p = (1 / 10) * gaussDensity 0 1`,
`q = gaussDensity 0 1`, `m = monomialFun 2`, `N = 20`, `Z = I = 1 / 10`, `J = 3 / 100`) satisfying
all standing assumptions while refuting `isVarLowerPrinted ≤ variance`. -/
theorem exists_unnormalized_scale_not_isVarLowerPrinted_le :
    ∃ (φ β ν q : ℝ → ℝ) (k N : ℕ) (Z Z_lo Z_hi I_lo I_hi J_lo J_hi : ℝ),
      0 < N ∧ HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧ IsProposalDensity q ∧
      Z = normConst φ ∧ 0 < Z_lo ∧ Z_lo ≤ Z ∧ Z ≤ Z_hi ∧
      I_lo ≤ momentIntegral (monomialFun k) φ ∧ momentIntegral (monomialFun k) φ ≤ I_hi ∧
      Integrable (fun u : ℝ ↦ (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      J_lo ≤ (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ≤ J_hi ∧
      ¬ (isVarLowerPrinted N Z_hi I_hi J_lo ≤ variance
          (isUnbiasedEst (monomialFun k) (unnormLogDensity φ) q Z N) (isSampleMeasure q N)) := by
  let A : ℝ := 1 / 10; have hA : 0 < A := by norm_num [A]
  obtain ⟨hZ, hI, hJ_int⟩ := scaledGaussPotential_normConst_and_moment2 hA
  have hq : IsProposalDensity (gaussDensity 0 1) := isProposalDensity_gaussDensity one_pos 0
  let φ := scaledGaussPotential A
  let J := ∫ u : ℝ, (monomialFun 2 u) ^ 2 * (unnormLogDensity φ u) ^ 2 / gaussDensity 0 1 u
  refine ⟨φ, fun _ ↦ 1, fun _ ↦ 1, gaussDensity 0 1, 2, 20, A, A, A, A, A, J, J,
    by decide, hasMajorantCurvature_scaledGaussPotential A,
    hasMinorantCurvature_scaledGaussPotential A, hq, hZ.symm, hA, le_rfl, le_rfl,
    hI.ge, hI.le, hJ_int, le_rfl, le_rfl, not_le.mpr ?_⟩
  have hmp : ∫ u : ℝ, monomialFun 2 u * unnormLogDensity φ u = A := by rwa [← momentIntegral_def]
  have hp_m : AEStronglyMeasurable (unnormLogDensity φ) volume := by
    rw [unnormLogDensity_scaledGaussPotential hA]
    exact ((continuous_gaussDensity 0 1).const_mul A).aestronglyMeasurable
  have hlt := variance_lt_isVarLowerPrinted_of_lt_one (N := 20) (Z := A) (by decide) hq hA
    (by norm_num [A]) (aestronglyMeasurable_monomialFun 2) hp_m hJ_int (hmp ▸ hA.ne')
  rwa [hmp] at hlt
/-- Counterexample on a scaled Gaussian potential (`p = 10 * gaussDensity 0 1`,
`q = gaussDensity 0 1`, `m = monomialFun 2`, `N = 20`, `Z = I = 10`, `J = 300`) satisfying all
standing assumptions while refuting `variance ≤ isVarUpperPrinted`. -/
theorem exists_unnormalized_scale_not_le_isVarUpperPrinted :
    ∃ (φ β ν q : ℝ → ℝ) (k N : ℕ) (Z Z_lo Z_hi I_lo I_hi J_lo J_hi : ℝ),
      0 < N ∧ HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧ IsProposalDensity q ∧
      Z = normConst φ ∧ 0 < Z_lo ∧ Z_lo ≤ Z ∧ Z ≤ Z_hi ∧
      I_lo ≤ momentIntegral (monomialFun k) φ ∧ momentIntegral (monomialFun k) φ ≤ I_hi ∧
      Integrable (fun u : ℝ ↦ (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      J_lo ≤ (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ≤ J_hi ∧
      ¬ (variance (isUnbiasedEst (monomialFun k) (unnormLogDensity φ) q Z N)
          (isSampleMeasure q N) ≤ isVarUpperPrinted N Z_lo I_lo J_hi) := by
  let A : ℝ := 10; have hA : 0 < A := by norm_num [A]
  obtain ⟨hZ, hI, hJ_int⟩ := scaledGaussPotential_normConst_and_moment2 hA
  have hq : IsProposalDensity (gaussDensity 0 1) := isProposalDensity_gaussDensity one_pos 0
  let φ := scaledGaussPotential A
  let J := ∫ u : ℝ, (monomialFun 2 u) ^ 2 * (unnormLogDensity φ u) ^ 2 / gaussDensity 0 1 u
  refine ⟨φ, fun _ ↦ 1, fun _ ↦ 1, gaussDensity 0 1, 2, 20, A, A, A, A, A, J, J,
    by decide, hasMajorantCurvature_scaledGaussPotential A,
    hasMinorantCurvature_scaledGaussPotential A, hq, hZ.symm, hA, le_rfl, le_rfl,
    hI.ge, hI.le, hJ_int, le_rfl, le_rfl, not_le.mpr ?_⟩
  have hmp : ∫ u : ℝ, monomialFun 2 u * unnormLogDensity φ u = A := by rwa [← momentIntegral_def]
  have hp_m : AEStronglyMeasurable (unnormLogDensity φ) volume := by
    rw [unnormLogDensity_scaledGaussPotential hA]
    exact ((continuous_gaussDensity 0 1).const_mul A).aestronglyMeasurable
  have hlt := isVarUpperPrinted_lt_variance_of_one_lt (N := 20) (Z := A) (by decide) hq
    (by norm_num [A]) (aestronglyMeasurable_monomialFun 2) hp_m hJ_int (hmp ▸ hA.ne')
  rwa [hmp] at hlt
/-- Even for a normalized target density (`Z = Z_lo = Z_hi = 1`, `p = q = gaussDensity 0 1`), taking
`m = monomialFun 1` (`\mathcal{I} = 0`) and valid bounds `I_lo = -2 ≤ 0 ≤ 1 = I_hi` refutes
`variance ≤ isVarUpperPrinted` due to the sign reversal of `t ↦ -t^2` on `(-\infty, 0)`. -/
theorem exists_odd_moment_not_le_isVarUpperPrinted :
    ∃ (φ β ν q : ℝ → ℝ) (k N : ℕ) (Z Z_lo Z_hi I_lo I_hi J_lo J_hi : ℝ),
      0 < N ∧ HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧ IsProposalDensity q ∧
      Z = normConst φ ∧ Z = 1 ∧ Z_lo = 1 ∧ Z_hi = 1 ∧
      I_lo ≤ momentIntegral (monomialFun k) φ ∧ momentIntegral (monomialFun k) φ ≤ I_hi ∧
      Integrable (fun u : ℝ ↦ (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      J_lo ≤ (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ∧
      (∫ u : ℝ, (monomialFun k u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) ≤ J_hi ∧
      ¬ (variance (isUnbiasedEst (monomialFun k) (unnormLogDensity φ) q Z N)
          (isSampleMeasure q N) ≤ isVarUpperPrinted N Z_lo I_lo J_hi) := by
  let φ := scaledGaussPotential 1; let q := gaussDensity 0 1
  have hφ_eq : unnormLogDensity φ = q := by
    ext x; simpa [φ, q] using congrFun (unnormLogDensity_scaledGaussPotential one_pos) x
  have hq : IsProposalDensity q := isProposalDensity_gaussDensity one_pos 0
  have hZ : normConst φ = 1 := (scaledGaussPotential_normConst_and_moment2 one_pos).1
  have hI : momentIntegral (monomialFun 1) φ = 0 := by
    rw [momentIntegral_def, hφ_eq]
    simpa [monomialFun_apply, q] using integral_mul_gaussDensity_zero_one
  have hJ_fn : (fun u : ℝ ↦ (monomialFun 1 u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) =
      fun u : ℝ ↦ u ^ 2 * gaussDensity 0 1 u := by
    ext u; rw [hφ_eq, monomialFun_apply, pow_one]
    have hqu := hq.ne_zero u; dsimp only [q] at hqu ⊢; field_simp [hqu]
  have hJ_int :
      Integrable (fun u : ℝ ↦ (monomialFun 1 u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) := by
    rw [hJ_fn]; exact (integrable_abs_pow_mul_gaussDensity one_pos 0 2).congr
      (ae_of_all _ fun u ↦ by dsimp only; rw [sq_abs])
  have hJ_val : (∫ u : ℝ, (monomialFun 1 u) ^ 2 * (unnormLogDensity φ u) ^ 2 / q u) = 1 := by
    rw [hJ_fn, integral_sq_mul_gaussDensity_zero one_pos, one_pow]
  refine ⟨φ, fun _ ↦ 1, fun _ ↦ 1, q, 1, 1, 1, 1, 1, -2, 1, 1, 1, one_pos,
    hasMajorantCurvature_scaledGaussPotential 1, hasMinorantCurvature_scaledGaussPotential 1,
    hq, hZ.symm, rfl, rfl, rfl, by linarith, by linarith, hJ_int, hJ_val.ge, hJ_val.le,
    not_le.mpr ?_⟩
  have hp_m : AEStronglyMeasurable (unnormLogDensity φ) volume := by
    rw [hφ_eq]; exact (continuous_gaussDensity 0 1).aestronglyMeasurable
  have hvar : variance (isUnbiasedEst (monomialFun 1) (unnormLogDensity φ) q 1 1)
      (isSampleMeasure q 1) = 1 := by
    rw [variance_isUnbiasedEst one_pos hq one_pos (aestronglyMeasurable_monomialFun 1) hp_m hJ_int,
      hJ_val, show (∫ u : ℝ, monomialFun 1 u * unnormLogDensity φ u) = 0 by
        rwa [← momentIntegral_def]]
    norm_num
  rw [hvar, isVarUpperPrinted_apply]; norm_num
/-- Sign-safe and scale-normalized lower bound on `\mathrm{Var}_q(\widehat{\mathcal{I}})`. -/
def isVarLowerBound (N : ℕ) (Z_lo Z_hi I_lo I_hi J_lo : ℝ) : ℝ :=
  ((N : ℝ) * Z_hi ^ 2)⁻¹ * max J_lo 0 - max (|I_lo|) (|I_hi|) ^ 2 / ((N : ℝ) * Z_lo ^ 2)
theorem isVarLowerBound_def (N : ℕ) : isVarLowerBound N = fun Z_lo Z_hi I_lo I_hi J_lo ↦
    ((N : ℝ) * Z_hi ^ 2)⁻¹ * max J_lo 0 - max (|I_lo|) (|I_hi|) ^ 2 / ((N : ℝ) * Z_lo ^ 2) := rfl
@[simp, grind =] theorem isVarLowerBound_apply (N : ℕ) (Z_lo Z_hi I_lo I_hi J_lo : ℝ) :
    isVarLowerBound N Z_lo Z_hi I_lo I_hi J_lo =
      ((N : ℝ) * Z_hi ^ 2)⁻¹ * max J_lo 0 - max (|I_lo|) (|I_hi|) ^ 2 / ((N : ℝ) * Z_lo ^ 2) := rfl
/-- Sign-safe and scale-normalized upper bound on `\mathrm{Var}_q(\widehat{\mathcal{I}})`. -/
def isVarUpperBound (N : ℕ) (Z_lo Z_hi I_lo I_hi J_hi : ℝ) : ℝ :=
  ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - max 0 (max I_lo (-I_hi)) ^ 2 / ((N : ℝ) * Z_hi ^ 2)
theorem isVarUpperBound_def (N : ℕ) : isVarUpperBound N = fun Z_lo Z_hi I_lo I_hi J_hi ↦
    ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - max 0 (max I_lo (-I_hi)) ^ 2 / ((N : ℝ) * Z_hi ^ 2) := rfl
@[simp, grind =] theorem isVarUpperBound_apply (N : ℕ) (Z_lo Z_hi I_lo I_hi J_hi : ℝ) :
    isVarUpperBound N Z_lo Z_hi I_lo I_hi J_hi =
      ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - max 0 (max I_lo (-I_hi)) ^ 2 / ((N : ℝ) * Z_hi ^ 2) := rfl
/-- Sharp repaired importance sampling variance sandwich for `0 < Z_lo ≤ Z ≤ Z_hi`,
`I_lo ≤ ∫ u, m u * p u ≤ I_hi`, and `J_lo ≤ ∫ u, m u ^ 2 * p u ^ 2 / q u ≤ J_hi`. -/
theorem isVarLowerBound_le_variance_and_variance_le_isVarUpperBound
    {m p q : ℝ → ℝ} {Z Z_lo Z_hi I_lo I_hi J_lo J_hi : ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsProposalDensity q) (hm : AEStronglyMeasurable m volume)
    (hp : AEStronglyMeasurable p volume) (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u))
    (hZ_lo_pos : 0 < Z_lo) (hZ_lo : Z_lo ≤ Z) (hZ_hi : Z ≤ Z_hi)
    (hI_lo : I_lo ≤ ∫ u : ℝ, m u * p u) (hI_hi : (∫ u : ℝ, m u * p u) ≤ I_hi)
    (hJ_lo : J_lo ≤ ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u)
    (hJ_hi : (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) ≤ J_hi) :
    isVarLowerBound N Z_lo Z_hi I_lo I_hi J_lo ≤
        variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ∧
      variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ≤
        isVarUpperBound N Z_lo Z_hi I_lo I_hi J_hi := by
  have hZ : 0 < Z := hZ_lo_pos.trans_le hZ_lo; have hZ_hi_pos : 0 < Z_hi := hZ.trans_le hZ_hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [variance_isUnbiasedEst hN hq hZ hm hp hint, isVarLowerBound_apply, isVarUpperBound_apply]
  set J := ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u; set I := ∫ u : ℝ, m u * p u
  have hJ_nonneg : 0 ≤ J :=
    integral_nonneg fun u ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hq.nonneg u)
  have hNZ_lo : 0 < (N : ℝ) * Z_lo ^ 2 := mul_pos hN_pos (sq_pos_of_pos hZ_lo_pos)
  have hNZ : 0 < (N : ℝ) * Z ^ 2 := mul_pos hN_pos (sq_pos_of_pos hZ)
  have hNZ_hi : 0 < (N : ℝ) * Z_hi ^ 2 := mul_pos hN_pos (sq_pos_of_pos hZ_hi_pos)
  have hNZ_lo_le : (N : ℝ) * Z_lo ^ 2 ≤ (N : ℝ) * Z ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ_lo_pos.le hZ_lo 2) hN_pos.le
  have hNZ_hi_le : (N : ℝ) * Z ^ 2 ≤ (N : ℝ) * Z_hi ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ.le hZ_hi 2) hN_pos.le
  rw [show (N : ℝ)⁻¹ * (I / Z) ^ 2 = I ^ 2 / ((N : ℝ) * Z ^ 2) by field_simp [hN_pos.ne', hZ.ne']]
  constructor
  · have hJ1 : ((N : ℝ) * Z_hi ^ 2)⁻¹ * max J_lo 0 ≤ ((N : ℝ) * Z ^ 2)⁻¹ * J :=
      mul_le_mul (inv_anti₀ hNZ hNZ_hi_le) (max_le hJ_lo hJ_nonneg)
        (le_max_right _ _) (inv_nonneg.mpr hNZ.le)
    have habs_le : |I| ≤ max (|I_lo|) (|I_hi|) := by
      rcases le_or_gt 0 I with hI0 | hI0
      · rw [abs_of_nonneg hI0]; exact (hI_hi.trans (le_abs_self I_hi)).trans (le_max_right _ _)
      · rw [abs_of_neg hI0]
        exact ((neg_le_neg hI_lo).trans (neg_le_abs I_lo)).trans (le_max_left _ _)
    have hI2 : I ^ 2 / ((N : ℝ) * Z ^ 2) ≤ max (|I_lo|) (|I_hi|) ^ 2 / ((N : ℝ) * Z_lo ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← sq_abs I]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg I) habs_le 2)
        (inv_anti₀ hNZ_lo hNZ_lo_le) (inv_nonneg.mpr hNZ.le) (sq_nonneg _)
    linarith
  · have hJ2 : ((N : ℝ) * Z ^ 2)⁻¹ * J ≤ ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi :=
      mul_le_mul (inv_anti₀ hNZ_lo hNZ_lo_le) hJ_hi hJ_nonneg (inv_nonneg.mpr hNZ_lo.le)
    have hmin_abs : max 0 (max I_lo (-I_hi)) ≤ |I| :=
      max_le (abs_nonneg I) (max_le (hI_lo.trans (le_abs_self I))
        ((neg_le_neg hI_hi).trans (neg_le_abs I)))
    have hI1 : max 0 (max I_lo (-I_hi)) ^ 2 / ((N : ℝ) * Z_hi ^ 2) ≤
        I ^ 2 / ((N : ℝ) * Z ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← sq_abs I]
      exact mul_le_mul (pow_le_pow_left₀ (le_max_left 0 _) hmin_abs 2)
        (inv_anti₀ hNZ hNZ_hi_le) (inv_nonneg.mpr hNZ_hi.le) (sq_nonneg _)
    linarith
/-- Nonnegative specialization of the repaired variance bounds when `0 ≤ I_lo` and `0 ≤ J_lo`. -/
theorem isVarBounds_of_nonneg {m p q : ℝ → ℝ} {Z Z_lo Z_hi I_lo I_hi J_lo J_hi : ℝ} {N : ℕ}
    (hN : 0 < N) (hq : IsProposalDensity q) (hm : AEStronglyMeasurable m volume)
    (hp : AEStronglyMeasurable p volume) (hint : Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u))
    (hZ_lo_pos : 0 < Z_lo) (hZ_lo : Z_lo ≤ Z) (hZ_hi : Z ≤ Z_hi)
    (hI_nonneg : 0 ≤ I_lo) (hI_lo : I_lo ≤ ∫ u : ℝ, m u * p u)
    (hI_hi : (∫ u : ℝ, m u * p u) ≤ I_hi) (hJ_nonneg : 0 ≤ J_lo)
    (hJ_lo : J_lo ≤ ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u)
    (hJ_hi : (∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u) ≤ J_hi) :
    ((N : ℝ) * Z_hi ^ 2)⁻¹ * J_lo - I_hi ^ 2 / ((N : ℝ) * Z_lo ^ 2) ≤
        variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ∧
      variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ≤
        ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - I_lo ^ 2 / ((N : ℝ) * Z_hi ^ 2) := by
  have hmain := isVarLowerBound_le_variance_and_variance_le_isVarUpperBound
    hN hq hm hp hint hZ_lo_pos hZ_lo hZ_hi hI_lo hI_hi hJ_lo hJ_hi
  have hI_le : I_lo ≤ I_hi := hI_lo.trans hI_hi
  have hlo_eq : isVarLowerBound N Z_lo Z_hi I_lo I_hi J_lo =
      ((N : ℝ) * Z_hi ^ 2)⁻¹ * J_lo - I_hi ^ 2 / ((N : ℝ) * Z_lo ^ 2) := by
    rw [isVarLowerBound_apply, max_eq_left hJ_nonneg, abs_of_nonneg hI_nonneg,
      abs_of_nonneg (hI_nonneg.trans hI_le), max_eq_right hI_le]
  have hhi_eq : isVarUpperBound N Z_lo Z_hi I_lo I_hi J_hi =
      ((N : ℝ) * Z_lo ^ 2)⁻¹ * J_hi - I_lo ^ 2 / ((N : ℝ) * Z_hi ^ 2) := by
    rw [isVarUpperBound_apply, max_eq_left (by linarith : -I_hi ≤ I_lo), max_eq_right hI_nonneg]
  rwa [← hlo_eq, ← hhi_eq]
end VarianceBounds

/-! ### Section 3: Bayesian Logistic Regression Target and Proposal Ratio Potentials -/
section BayesianLogistic
/-- Unnormalized Bayesian logistic regression posterior density
`p(x) = A \exp(-x^2 / (2 s^2)) \prod_{j=1}^J \exp(-\log(1 + \exp(y_j (w_j x))))`. -/
def bayesianLogisticDensity (A s : ℝ) {J : ℕ} (y w : Fin J → ℝ) (x : ℝ) : ℝ :=
  A * Real.exp (-x ^ 2 / (2 * s ^ 2)) *
    ∏ j : Fin J, Real.exp (-Real.log (1 + Real.exp (y j * (w j * x))))
theorem bayesianLogisticDensity_def (A s : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    bayesianLogisticDensity A s y w = fun x ↦ A * Real.exp (-x ^ 2 / (2 * s ^ 2)) *
      ∏ j : Fin J, Real.exp (-Real.log (1 + Real.exp (y j * (w j * x)))) := rfl
@[simp, grind =] theorem bayesianLogisticDensity_apply (A s : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) (x : ℝ) : bayesianLogisticDensity A s y w x =
      A * Real.exp (-x ^ 2 / (2 * s ^ 2)) *
        ∏ j : Fin J, Real.exp (-Real.log (1 + Real.exp (y j * (w j * x)))) := rfl
/-- Negative log-density potential of the Bayesian logistic regression target:
`\phi(x) = x^2 / (2 s^2) + \sum_{j=1}^J \log(1 + \exp(y_j w_j x)) - \log A`. -/
def bayesianLogisticPotential (A s : ℝ) {J : ℕ} (y w : Fin J → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 / (2 * s ^ 2) + (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) - Real.log A
theorem bayesianLogisticPotential_def (A s : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    bayesianLogisticPotential A s y w = fun x ↦ x ^ 2 / (2 * s ^ 2) +
      (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) - Real.log A := rfl
@[simp, grind =] theorem bayesianLogisticPotential_apply (A s : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) (x : ℝ) : bayesianLogisticPotential A s y w x = x ^ 2 / (2 * s ^ 2) +
      (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) - Real.log A := rfl
/-- Majorant curvature `\beta(t) = \sum_{j=1}^J (y_j w_j)^2 \psi(y_j w_j t) + 1 / s^2` for
`bayesianLogisticPotential`. -/
def bayesianLogisticBeta (s : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) : ℝ :=
  (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + 1 / s ^ 2
theorem bayesianLogisticBeta_def (s : ℝ) {J : ℕ} (y w : Fin J → ℝ) : bayesianLogisticBeta s y w =
    fun t ↦ (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + 1 / s ^ 2 := rfl
@[simp, grind =] theorem bayesianLogisticBeta_apply (s : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) :
    bayesianLogisticBeta s y w t =
      (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + 1 / s ^ 2 := rfl
/-- Constant minorant curvature `\nu(t) = 1 / s^2` for `bayesianLogisticPotential`. -/
def bayesianLogisticNu (s : ℝ) : ℝ → ℝ := fun _ ↦ 1 / s ^ 2
theorem bayesianLogisticNu_def (s : ℝ) : bayesianLogisticNu s = fun _ ↦ 1 / s ^ 2 := rfl
@[simp, grind =] theorem bayesianLogisticNu_apply (s t : ℝ) :
    bayesianLogisticNu s t = 1 / s ^ 2 := rfl
/-- Identification `\exp(-\phi(x)) = p(x)` between `unnormLogDensity` of
`bayesianLogisticPotential A s y w` and `bayesianLogisticDensity A s y w` when `0 < A`. -/
theorem unnormLogDensity_bayesianLogisticPotential {A : ℝ} (hA : 0 < A) (s : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) (x : ℝ) :
    unnormLogDensity (bayesianLogisticPotential A s y w) x =
      bayesianLogisticDensity A s y w x := by
  rw [unnormLogDensity_apply, bayesianLogisticPotential_apply, bayesianLogisticDensity_apply]
  have hneg : -(x ^ 2 / (2 * s ^ 2) + (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) -
      Real.log A) = Real.log A + (-x ^ 2 / (2 * s ^ 2)) +
        ∑ j : Fin J, -Real.log (1 + Real.exp (y j * (w j * x))) := by
    rw [Finset.sum_neg_distrib]; simp_rw [mul_assoc]; ring
  rw [hneg, Real.exp_add, Real.exp_add, Real.exp_log hA, Real.exp_sum]
private lemma hasDerivAt_logistic_scaled (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (a * x)))
      (a * deriv logisticPotential (a * t)) t := by
  have hfn : (fun x : ℝ ↦ Real.log (1 + Real.exp (a * x))) =
      fun x ↦ logisticPotential (a * x) := funext fun _ ↦ (logisticPotential_apply _).symm
  rw [hfn]
  have hmul : HasDerivAt (fun x : ℝ ↦ a * x) a t := by simpa using (hasDerivAt_id t).const_mul a
  exact ((differentiable_logisticPotential (a * t)).hasDerivAt.comp t hmul).congr_deriv
    (mul_comm _ _)
private lemma differentiable_sum_logistic {J : ℕ} (y w : Fin J → ℝ) :
    Differentiable ℝ (fun x : ℝ ↦ ∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) :=
  fun x ↦ (HasDerivAt.fun_sum fun j _ ↦
    hasDerivAt_logistic_scaled (y j * w j) x).differentiableAt
private lemma logistic_scaled_quad_upper (a t x : ℝ) :
    Real.log (1 + Real.exp (a * x)) ≤
      Real.log (1 + Real.exp (a * t)) + (a * deriv logisticPotential (a * t)) * (x - t) +
        (a ^ 2 * logisticPsi (a * t)) / 2 * (x - t) ^ 2 := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h := (hasMajorantCurvature_logisticPotential.comp_mul_left ha).2.2 t x
    dsimp only at h
    have hd : deriv (fun y : ℝ ↦ logisticPotential (a * y)) t =
        a * deriv logisticPotential (a * t) := by
      have hfn : (fun y : ℝ ↦ logisticPotential (a * y)) =
          fun y ↦ Real.log (1 + Real.exp (a * y)) := funext fun _ ↦ logisticPotential_apply _
      rw [hfn]; exact (hasDerivAt_logistic_scaled a t).deriv
    rw [hd, logisticPotential_apply, logisticPotential_apply] at h; exact h
private lemma sum_logistic_quad_upper {J : ℕ} (y w : Fin J → ℝ) (t x : ℝ) :
    (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) ≤
      (∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * t))) +
        (∑ j : Fin J, (y j * w j) * deriv logisticPotential (y j * w j * t)) * (x - t) +
        (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) / 2 * (x - t) ^ 2 := by
  have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) fun j _ ↦
    logistic_scaled_quad_upper (y j * w j) t x
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_div] at h1
private lemma monotone_logistic_scaled_deriv (a : ℝ) :
    Monotone (fun x : ℝ ↦ a * deriv logisticPotential (a * x)) := fun u v huv ↦ by
  have hd_mono : Monotone (deriv logisticPotential) := fun x₁ x₂ hx ↦ by
    rw [deriv_logisticPotential, deriv_logisticPotential,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_le_exp.mpr hx]
  rcases le_or_gt 0 a with ha | ha
  · exact mul_le_mul_of_nonneg_left (hd_mono (mul_le_mul_of_nonneg_left huv ha)) ha
  · exact mul_le_mul_of_nonpos_left (hd_mono (mul_le_mul_of_nonpos_left huv ha.le)) ha.le
private lemma convexOn_sum_logistic {J : ℕ} (y w : Fin J → ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) := by
  have hhd := fun t : ℝ ↦ HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) ↦
    hasDerivAt_logistic_scaled (y j * w j) t
  refine Monotone.convexOn_univ_of_deriv (differentiable_sum_logistic y w) fun u v huv ↦ ?_
  rw [(hhd u).deriv, (hhd v).deriv]
  exact Finset.sum_le_sum fun j _ ↦ monotone_logistic_scaled_deriv (y j * w j) huv
private lemma hasDerivAt_sub_sq_div_two_mul {θ : ℝ} (hθ : 0 < θ) (μ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - μ) ^ 2 / (2 * θ)) ((t - μ) / θ) t := by
  refine ((((hasDerivAt_id t).sub_const μ).pow 2).div_const (2 * θ)).congr_deriv ?_
  change (2 * (t - μ) ^ 1 * 1) / (2 * θ) = (t - μ) / θ
  rw [pow_one]; field_simp [hθ.ne']
private lemma continuous_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma hasDerivAt_bayesianLogisticPotential (A : ℝ) {s : ℝ} (hs : 0 < s) {J : ℕ}
    (y w : Fin J → ℝ) (t : ℝ) : HasDerivAt (bayesianLogisticPotential A s y w)
      (t / s ^ 2 + ∑ j : Fin J, (y j * w j) * deriv logisticPotential (y j * w j * t)) t := by
  have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * s ^ 2)) (t / s ^ 2) t := by
    simpa using hasDerivAt_sub_sq_div_two_mul (sq_pos_of_pos hs) 0 t
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) ↦
    hasDerivAt_logistic_scaled (y j * w j) t
  simpa [bayesianLogisticPotential_def] using (hq.add hsum).sub_const (Real.log A)
/-- For `0 < s`, `bayesianLogisticPotential A s y w` satisfies `HasMajorantCurvature` with
`bayesianLogisticBeta s y w`. -/
theorem hasMajorantCurvature_bayesianLogisticPotential (A : ℝ) {s : ℝ} (hs : 0 < s) {J : ℕ}
    (y w : Fin J → ℝ) :
    HasMajorantCurvature (bayesianLogisticPotential A s y w) (bayesianLogisticBeta s y w) := by
  refine ⟨fun t ↦ (hasDerivAt_bayesianLogisticPotential A hs y w t).differentiableAt,
    fun t ↦ ?_, fun t x ↦ ?_⟩
  · rw [bayesianLogisticBeta_apply]
    linarith [show 0 < 1 / s ^ 2 by positivity, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (sq_nonneg (y j * w j)) (logisticPsi_pos (y j * w j * t)).le]
  · rw [(hasDerivAt_bayesianLogisticPotential A hs y w t).deriv,
      bayesianLogisticPotential_apply, bayesianLogisticPotential_apply, bayesianLogisticBeta_apply]
    have hquad_eq : x ^ 2 / (2 * s ^ 2) =
        t ^ 2 / (2 * s ^ 2) + (t / s ^ 2) * (x - t) + (1 / s ^ 2) / 2 * (x - t) ^ 2 := by
      field_simp [(sq_pos_of_pos hs).ne']; ring
    linarith [sum_logistic_quad_upper y w t x]
/-- For `0 < s`, `bayesianLogisticPotential A s y w` satisfies `HasMinorantCurvature` with
constant curvature `bayesianLogisticNu s = 1 / s ^ 2`. -/
theorem hasMinorantCurvature_bayesianLogisticPotential (A : ℝ) {s : ℝ} (hs : 0 < s) {J : ℕ}
    (y w : Fin J → ℝ) :
    HasMinorantCurvature (bayesianLogisticPotential A s y w) (bayesianLogisticNu s) := by
  have hquad := hasMinorantCurvature_convex_add_mul_sq
    (differentiable_const (-Real.log A)) (convexOn_const (-Real.log A) convex_univ)
    (show 0 < 1 / (2 * s ^ 2) by positivity)
  have hcomb := hquad.add_convex (differentiable_sum_logistic y w) (convexOn_sum_logistic y w)
  have hfn : (fun x : ℝ ↦ (-Real.log A + 1 / (2 * s ^ 2) * x ^ 2) +
      ∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) =
      bayesianLogisticPotential A s y w := by
    ext x; simp only [bayesianLogisticPotential_apply]; ring
  have hnu : (fun _ : ℝ ↦ 2 * (1 / (2 * s ^ 2))) = bayesianLogisticNu s := by
    ext t; rw [bayesianLogisticNu_apply]; ring
  rwa [hfn, hnu] at hcomb
/-- Continuity of `bayesianLogisticBeta s y w` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_bayesianLogisticBeta (s : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    Continuous (bayesianLogisticBeta s y w) := by
  rw [bayesianLogisticBeta_def]
  exact (continuous_finsetSum_real Finset.univ fun _ _ ↦
    continuous_const.mul (continuous_logisticPsi.comp (continuous_id.const_mul _))).add
    continuous_const
/-- Global upper bound `bayesianLogisticBeta s y w t ≤ ∑ j, (y j * w j) ^ 2 / 4 + 1 / s ^ 2`. -/
theorem bayesianLogisticBeta_le (s : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) :
    bayesianLogisticBeta s y w t ≤ (∑ j : Fin J, (y j * w j) ^ 2 / 4) + 1 / s ^ 2 := by
  rw [bayesianLogisticBeta_apply]; gcongr with j
  nlinarith [logisticPsi_le (y j * w j * t), sq_nonneg (y j * w j)]
/-- Any potential `φ` satisfying both `HasMajorantCurvature` and `HasMinorantCurvature` has strictly
positive normalization constant `normConst φ = ∫ x, unnormLogDensity φ x`. -/
theorem normConst_pos_of_curvatures {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) : 0 < normConst φ := by
  have hle := singleLowerBound_le_momentIntegral hβ hν
    (aestronglyMeasurable_monomialFun 0) (abs_monomialFun_le 0) 0
  rw [momentIntegral_monomialFun_zero, singleLowerBound_eq_scale_mul] at hle
  have hpos : (∫ x : ℝ, funPosPart (monomialFun 0) x *
      gaussDensity (minorantMean φ β 0) (minorantSigma β 0) x) = 1 := by
    rw [show (fun x : ℝ ↦ funPosPart (monomialFun 0) x *
        gaussDensity (minorantMean φ β 0) (minorantSigma β 0) x) =
        gaussDensity (minorantMean φ β 0) (minorantSigma β 0) by
      ext x; simp [monomialFun_apply]]
    exact integral_gaussDensity_eq_one (minorantSigma_pos (hβ.2.1 0)) _
  have hneg : (∫ x : ℝ, funNegPart (monomialFun 0) x *
      gaussDensity (majorantMean φ ν 0) (majorantSigma ν 0) x) = 0 := by
    rw [show (fun x : ℝ ↦ funNegPart (monomialFun 0) x *
        gaussDensity (majorantMean φ ν 0) (majorantSigma ν 0) x) = fun _ ↦ 0 by
      ext x; simp [monomialFun_apply], integral_zero]
  rw [hpos, hneg, mul_one, mul_zero, sub_zero] at hle
  exact (minorantScale_pos φ (hβ.2.1 0)).trans_le hle
/-- Strict positivity `0 < ∫ x, bayesianLogisticDensity A s y w x` when `0 < A` and `0 < s`. -/
theorem normConst_bayesianLogisticPotential_pos {A s : ℝ} (hA : 0 < A) (hs : 0 < s) {J : ℕ}
    (y w : Fin J → ℝ) : 0 < ∫ x : ℝ, bayesianLogisticDensity A s y w x := by
  rw [show bayesianLogisticDensity A s y w =
      unnormLogDensity (bayesianLogisticPotential A s y w) from
    funext fun x ↦ (unnormLogDensity_bayesianLogisticPotential hA s y w x).symm, ← normConst_def]
  exact normConst_pos_of_curvatures
    (hasMajorantCurvature_bayesianLogisticPotential A hs y w)
    (hasMinorantCurvature_bayesianLogisticPotential A hs y w)
/-- Negative log-density potential of the importance-sampling second-moment ratio
`p(x)^2 / g(x; \mu_q, \sqrt{\theta})`. -/
def bayesianLogisticRatioPotential (A s μ_q θ : ℝ) {J : ℕ} (y w : Fin J → ℝ) (x : ℝ) : ℝ :=
  2 * bayesianLogisticPotential A s y w x -
    ((x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ)))
theorem bayesianLogisticRatioPotential_def (A s μ_q θ : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    bayesianLogisticRatioPotential A s μ_q θ y w = fun x ↦ 2 * bayesianLogisticPotential A s y w x -
      ((x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ))) := rfl
@[simp, grind =] theorem bayesianLogisticRatioPotential_apply (A s μ_q θ : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) (x : ℝ) : bayesianLogisticRatioPotential A s μ_q θ y w x =
      2 * bayesianLogisticPotential A s y w x -
        ((x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ))) := rfl
/-- Majorant curvature `2 \sum_{j=1}^J (y_j w_j)^2 \psi(y_j w_j t) + (2 / s^2 - 1 / \theta)` for
`bayesianLogisticRatioPotential`. -/
def bayesianLogisticRatioBeta (s θ : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) : ℝ :=
  2 * (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + (2 / s ^ 2 - 1 / θ)
theorem bayesianLogisticRatioBeta_def (s θ : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    bayesianLogisticRatioBeta s θ y w = fun t ↦
      2 * (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + (2 / s ^ 2 - 1 / θ) := rfl
@[simp, grind =] theorem bayesianLogisticRatioBeta_apply (s θ : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) (t : ℝ) : bayesianLogisticRatioBeta s θ y w t =
      2 * (∑ j : Fin J, (y j * w j) ^ 2 * logisticPsi (y j * w j * t)) + (2 / s ^ 2 - 1 / θ) := rfl
/-- Constant minorant curvature `2 / s^2 - 1 / \theta` for `bayesianLogisticRatioPotential`. -/
def bayesianLogisticRatioNu (s θ : ℝ) : ℝ → ℝ := fun _ ↦ 2 / s ^ 2 - 1 / θ
theorem bayesianLogisticRatioNu_def (s θ : ℝ) :
    bayesianLogisticRatioNu s θ = fun _ ↦ 2 / s ^ 2 - 1 / θ := rfl
@[simp, grind =] theorem bayesianLogisticRatioNu_apply (s θ t : ℝ) :
    bayesianLogisticRatioNu s θ t = 2 / s ^ 2 - 1 / θ := rfl
/-- Identification `\exp(-\psi(x)) = p(x)^2 / g(x; \mu_q, \sqrt{\theta})` for `0 < A` and
`0 < \theta`. -/
theorem unnormLogDensity_bayesianLogisticRatioPotential {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (s μ_q : ℝ) {J : ℕ} (y w : Fin J → ℝ) (x : ℝ) :
    unnormLogDensity (bayesianLogisticRatioPotential A s μ_q θ y w) x =
      bayesianLogisticDensity A s y w x ^ 2 / gaussDensity μ_q (Real.sqrt θ) x := by
  have hp := unnormLogDensity_bayesianLogisticPotential hA s y w x
  rw [unnormLogDensity_apply] at hp
  rw [unnormLogDensity_apply, bayesianLogisticRatioPotential_apply, gaussDensity_apply,
    Real.sq_sqrt hθ.le, ← hp]
  have hpi : 0 < Real.sqrt (2 * Real.pi * θ) :=
    Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
  rw [eq_div_iff (mul_ne_zero (inv_ne_zero hpi.ne') (Real.exp_pos _).ne')]
  have hneg : -(2 * bayesianLogisticPotential A s y w x -
      ((x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ)))) =
      (-bayesianLogisticPotential A s y w x + -bayesianLogisticPotential A s y w x) +
        (x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ)) := by ring
  rw [hneg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hpi]
  set ephi := Real.exp (-bayesianLogisticPotential A s y w x)
  calc ephi * ephi * Real.exp ((x - μ_q) ^ 2 / (2 * θ)) * Real.sqrt (2 * Real.pi * θ) *
        ((Real.sqrt (2 * Real.pi * θ))⁻¹ * Real.exp (-(x - μ_q) ^ 2 / (2 * θ)))
      = ephi ^ 2 * (Real.sqrt (2 * Real.pi * θ) * (Real.sqrt (2 * Real.pi * θ))⁻¹) *
          (Real.exp ((x - μ_q) ^ 2 / (2 * θ)) * Real.exp (-(x - μ_q) ^ 2 / (2 * θ))) := by ring
    _ = ephi ^ 2 := by
        rw [mul_inv_cancel₀ hpi.ne', ← Real.exp_add,
          show (x - μ_q) ^ 2 / (2 * θ) + -(x - μ_q) ^ 2 / (2 * θ) = 0 by ring,
          Real.exp_zero, mul_one, mul_one]
private lemma ratioNu_pos {s θ : ℝ} (hs : 0 < s) (hθ : s ^ 2 / 2 < θ) :
    0 < 2 / s ^ 2 - 1 / θ := by
  have hs2 : 0 < s ^ 2 / 2 := half_pos (sq_pos_of_pos hs)
  linarith [one_div_lt_one_div_of_lt hs2 hθ,
    show 1 / (s ^ 2 / 2) = 2 / s ^ 2 by field_simp [(sq_pos_of_pos hs).ne']]
private lemma ratio_quad_taylor {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (μ_q t x : ℝ) :
    2 * (x ^ 2 / (2 * s ^ 2)) - (x - μ_q) ^ 2 / (2 * θ) =
      2 * (t ^ 2 / (2 * s ^ 2)) - (t - μ_q) ^ 2 / (2 * θ) +
        (2 * t / s ^ 2 - (t - μ_q) / θ) * (x - t) +
        (2 / s ^ 2 - 1 / θ) / 2 * (x - t) ^ 2 := by
  field_simp [(sq_pos_of_pos hs).ne', hθ.ne']; ring
private lemma hasDerivAt_bayesianLogisticRatioPotential (A : ℝ) {s θ : ℝ}
    (hs : 0 < s) (hθ : 0 < θ) (μ_q : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) :
    HasDerivAt (bayesianLogisticRatioPotential A s μ_q θ y w)
      ((2 * t / s ^ 2 - (t - μ_q) / θ) +
        2 * ∑ j : Fin J, (y j * w j) * deriv logisticPotential (y j * w j * t)) t := by
  have hphi := hasDerivAt_bayesianLogisticPotential A hs y w t
  have hq2 := (hasDerivAt_sub_sq_div_two_mul hθ μ_q t).add_const
    (Real.log (Real.sqrt (2 * Real.pi * θ)))
  rw [bayesianLogisticRatioPotential_def]
  exact ((hphi.const_mul 2).sub hq2).congr_deriv (by ring)
/-- When `0 < s` and `s ^ 2 / 2 < θ`, `bayesianLogisticRatioPotential A s μ_q θ y w` satisfies
`HasMajorantCurvature` with `bayesianLogisticRatioBeta s θ y w`. -/
theorem hasMajorantCurvature_bayesianLogisticRatioPotential (A : ℝ) {s θ : ℝ}
    (hs : 0 < s) (hθ : s ^ 2 / 2 < θ) (μ_q : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    HasMajorantCurvature (bayesianLogisticRatioPotential A s μ_q θ y w)
      (bayesianLogisticRatioBeta s θ y w) := by
  have hθ_pos : 0 < θ := (half_pos (sq_pos_of_pos hs)).trans hθ
  refine ⟨fun t ↦
      (hasDerivAt_bayesianLogisticRatioPotential A hs hθ_pos μ_q y w t).differentiableAt,
    fun t ↦ ?_, fun t x ↦ ?_⟩
  · rw [bayesianLogisticRatioBeta_apply]
    linarith [ratioNu_pos hs hθ, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (sq_nonneg (y j * w j)) (logisticPsi_pos (y j * w j * t)).le]
  · rw [(hasDerivAt_bayesianLogisticRatioPotential A hs hθ_pos μ_q y w t).deriv,
      bayesianLogisticRatioPotential_apply, bayesianLogisticRatioPotential_apply,
      bayesianLogisticPotential_apply, bayesianLogisticPotential_apply,
      bayesianLogisticRatioBeta_apply]
    linarith [ratio_quad_taylor hs hθ_pos μ_q t x, sum_logistic_quad_upper y w t x]
/-- When `0 < s` and `s ^ 2 / 2 < θ`, `bayesianLogisticRatioPotential A s μ_q θ y w` satisfies
`HasMinorantCurvature` with `bayesianLogisticRatioNu s θ`. -/
theorem hasMinorantCurvature_bayesianLogisticRatioPotential (A : ℝ) {s θ : ℝ}
    (hs : 0 < s) (hθ : s ^ 2 / 2 < θ) (μ_q : ℝ) {J : ℕ} (y w : Fin J → ℝ) :
    HasMinorantCurvature (bayesianLogisticRatioPotential A s μ_q θ y w)
      (bayesianLogisticRatioNu s θ) := by
  have hθ_pos : 0 < θ := (half_pos (sq_pos_of_pos hs)).trans hθ
  let φ_quad : ℝ → ℝ := fun x ↦ 2 * (x ^ 2 / (2 * s ^ 2) - Real.log A) -
    ((x - μ_q) ^ 2 / (2 * θ) + Real.log (Real.sqrt (2 * Real.pi * θ)))
  have hqd : ∀ t : ℝ, HasDerivAt φ_quad (2 * t / s ^ 2 - (t - μ_q) / θ) t := fun t ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * s ^ 2)) (t / s ^ 2) t := by
      simpa using hasDerivAt_sub_sq_div_two_mul (sq_pos_of_pos hs) 0 t
    exact (((h0.sub_const (Real.log A)).const_mul 2).congr_deriv (by ring)).sub
      ((hasDerivAt_sub_sq_div_two_mul hθ_pos μ_q t).add_const
        (Real.log (Real.sqrt (2 * Real.pi * θ))))
  have hmin_quad : HasMinorantCurvature φ_quad (bayesianLogisticRatioNu s θ) := by
    refine ⟨fun t ↦ (hqd t).differentiableAt,
      fun t ↦ by rw [bayesianLogisticRatioNu_apply]; exact ratioNu_pos hs hθ, fun t x ↦ ?_⟩
    rw [(hqd t).deriv, bayesianLogisticRatioNu_apply]; dsimp only [φ_quad]
    linarith [ratio_quad_taylor hs hθ_pos μ_q t x]
  have hcomb := hmin_quad.add_convex ((differentiable_sum_logistic y w).const_mul 2)
    ((convexOn_sum_logistic y w).smul zero_le_two)
  have hfn : (fun x : ℝ ↦ φ_quad x + 2 * ∑ j : Fin J, Real.log (1 + Real.exp (y j * w j * x))) =
      bayesianLogisticRatioPotential A s μ_q θ y w := by
    ext x
    simp only [φ_quad, bayesianLogisticRatioPotential_apply, bayesianLogisticPotential_apply]; ring
  rwa [hfn] at hcomb
/-- Continuity of `bayesianLogisticRatioBeta s θ y w` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_bayesianLogisticRatioBeta (s θ : ℝ) {J : ℕ}
    (y w : Fin J → ℝ) : Continuous (bayesianLogisticRatioBeta s θ y w) := by
  rw [bayesianLogisticRatioBeta_def]
  exact (continuous_const.mul (continuous_finsetSum_real Finset.univ fun _ _ ↦
    continuous_const.mul (continuous_logisticPsi.comp (continuous_id.const_mul _)))).add
    continuous_const
/-- Global upper bound
`bayesianLogisticRatioBeta s θ y w t ≤ 2 * (∑ j, (y j * w j) ^ 2 / 4) + (2 / s ^ 2 - 1 / θ)`. -/
theorem bayesianLogisticRatioBeta_le (s θ : ℝ) {J : ℕ} (y w : Fin J → ℝ) (t : ℝ) :
    bayesianLogisticRatioBeta s θ y w t ≤
      2 * (∑ j : Fin J, (y j * w j) ^ 2 / 4) + (2 / s ^ 2 - 1 / θ) := by
  rw [bayesianLogisticRatioBeta_apply]; gcongr with j
  nlinarith [logisticPsi_le (y j * w j * t), sq_nonneg (y j * w j)]
/-- Whenever `0 < A`, `0 < s`, and `s ^ 2 / 2 < θ`, every squared monomial importance-ratio
integrand `x ↦ (monomialFun k x)^2 * bayesianLogisticDensity A s y w x ^ 2 /
gaussDensity μ_q (Real.sqrt θ) x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_monomialFun_sq_bayesianLogisticDensity_div_gaussDensity {A s θ : ℝ}
    (hA : 0 < A) (hs : 0 < s) (hθ : s ^ 2 / 2 < θ) (μ_q : ℝ) {J : ℕ} (y w : Fin J → ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (monomialFun k x) ^ 2 *
      bayesianLogisticDensity A s y w x ^ 2 / gaussDensity μ_q (Real.sqrt θ) x) := by
  have hθ_pos : 0 < θ := (half_pos (sq_pos_of_pos hs)).trans hθ
  have hmin := hasMinorantCurvature_bayesianLogisticRatioPotential A hs hθ μ_q y w
  refine (integrable_monomialFun_mul_unnormLogDensity hmin (2 * k)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [unnormLogDensity_bayesianLogisticRatioPotential hA hθ_pos s μ_q y w x,
    monomialFun_apply, monomialFun_apply, pow_mul', mul_div_assoc]
/-- On the Bayesian logistic posterior configuration (`A = 1`, `s = 6 / 5`, `J = 10`, binary labels
`y_j = 1 ∈ {-1, 1}`, features `w = 0`, proposal `q = gaussDensity 2 (Real.sqrt (3 / 2))`, test
function `m = monomialFun 2`, and sample size `N = 20`), even with exact zero-error intermediate
bounds `(Z_hi, I_hi, J_lo) = (Z, I, J)`, `isVarLowerPrinted` strictly exceeds the true estimator
variance. -/
theorem not_isVarLowerPrinted_le_bayesianLogistic_experiment :
    let y : Fin 10 → ℝ := fun _ ↦ 1; let w : Fin 10 → ℝ := fun _ ↦ 0
    let p := bayesianLogisticDensity 1 (6 / 5) y w
    let q := gaussDensity 2 (Real.sqrt (3 / 2)); let m := monomialFun 2
    let Z := ∫ u : ℝ, p u; let I := ∫ u : ℝ, m u * p u
    let J := ∫ u : ℝ, m u ^ 2 * p u ^ 2 / q u
    (∀ j : Fin 10, y j = 1 ∨ y j = -1) ∧ IsProposalDensity q ∧ 0 < Z ∧ Z < 1 ∧ 0 < I ∧
      Integrable (fun u : ℝ ↦ m u ^ 2 * p u ^ 2 / q u) ∧
      ¬ (isVarLowerPrinted 20 Z I J ≤
          variance (isUnbiasedEst m p q Z 20) (isSampleMeasure q 20)) := by
  intro y w p q m Z I J
  have hs : (0 : ℝ) < 6 / 5 := by norm_num
  have hθ : (6 / 5 : ℝ) ^ 2 / 2 < 3 / 2 := by norm_num
  have hq : IsProposalDensity q :=
    isProposalDensity_gaussDensity (Real.sqrt_pos.mpr (by norm_num)) 2
  let c : ℝ := (1 / 2 : ℝ) ^ 10 * Real.sqrt (2 * Real.pi * (6 / 5 : ℝ) ^ 2)
  have hp_eq : p = fun x : ℝ ↦ c * gaussDensity 0 (6 / 5) x := by
    ext x; dsimp only [p, c, y, w]; rw [bayesianLogisticDensity_apply, gaussDensity_apply]
    have hprod : (∏ _j : Fin 10, Real.exp (-Real.log (1 + Real.exp (1 * (0 * x))))) =
        (1 / 2 : ℝ) ^ 10 := by
      simp only [zero_mul, mul_zero, Real.exp_zero, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 1 + 1), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    rw [hprod]
    have hne : Real.sqrt (2 * Real.pi * (6 / 5 : ℝ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)).ne'
    simp only [sub_zero, one_mul]; field_simp [hne]
  have hc_pos : 0 < c := by dsimp only [c]; have := Real.pi_pos; positivity
  have hZ_eq : Z = c := by
    dsimp only [Z]; rw [hp_eq, integral_const_mul, integral_gaussDensity_eq_one hs 0, mul_one]
  have hZ_pos : 0 < Z := hZ_eq ▸ hc_pos
  have hZ_lt_one : Z < 1 := by
    rw [hZ_eq]; dsimp only [c]; have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h16 : Real.sqrt (2 * Real.pi * (6 / 5 : ℝ) ^ 2) < Real.sqrt 16 :=
      Real.sqrt_lt_sqrt (by have := Real.pi_pos; positivity) (by linarith)
    have hs16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  have hI_eq : I = c * (6 / 5 : ℝ) ^ 2 := by
    dsimp only [I, m]; rw [hp_eq]
    have hfn : (fun u : ℝ ↦ monomialFun 2 u * (c * gaussDensity 0 (6 / 5) u)) =
        fun u ↦ c * (u ^ 2 * gaussDensity 0 (6 / 5) u) := by
      ext u; simp only [monomialFun_apply]; ring
    rw [hfn, integral_const_mul, integral_sq_mul_gaussDensity_zero hs]
  have hI_pos : 0 < I := by rw [hI_eq]; positivity
  have hJ_int := integrable_monomialFun_sq_bayesianLogisticDensity_div_gaussDensity
    one_pos hs hθ 2 y w 2
  have hp_meas : AEStronglyMeasurable p volume := by
    rw [hp_eq]; exact ((continuous_gaussDensity 0 (6 / 5)).const_mul c).aestronglyMeasurable
  refine ⟨fun _ ↦ Or.inl rfl, hq, hZ_pos, hZ_lt_one, hI_pos, hJ_int, not_le.mpr ?_⟩
  exact variance_lt_isVarLowerPrinted_of_lt_one (by decide) hq hZ_pos hZ_lt_one
    (aestronglyMeasurable_monomialFun 2) hp_meas hJ_int hI_pos.ne'
end BayesianLogistic
end Papers.arxiv_2512_01761
