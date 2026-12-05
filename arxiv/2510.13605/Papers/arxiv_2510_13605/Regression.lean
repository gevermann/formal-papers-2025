module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19
   data", arXiv:2510.13605v1, https://arxiv.org/abs/2510.13605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Survival.CompetingRisks
public import Papers.arxiv_2510_13605.Model

import TauCeti.Probability.Quantile

/-!
# Maximum Likelihood Estimation, Censored Regression, and Quantile Residuals for the GMOL Model

This module formalizes maximum likelihood parameter estimation for independent identically
distributed samples, the right-censored generalized Marshall–Olkin Lomax (GMOL) regression model
with two exponential covariate link functions, nested submodel likelihood-ratio test dominance, and
the exact standard-normal distribution of Dunn–Smyth quantile residuals from Ferreira and Cordeiro
(`arXiv:2510.13605v1`) under standard Lean axioms:

1. **IID log-likelihood and maximum likelihood estimation**: the four-term GMOL log-likelihood
   `gmolLogLikelihood`, exact sum-of-log-densities and product-density exponential identities
   `gmolLogLikelihood_eq_sum_log_pdf` and `exp_gmolLogLikelihood_eq_prod_pdf`, the uniform envelope
   bound `gmolPdf_le_four_div` (`f(x) ≤ 4 / x` across the entire parameter domain), and the global
   maximum-likelihood predicate `IsGmolMle` with joint-density maximization characterization
   `isGmolMle_iff_prod_pdf`.
2. **GMOL right-censored regression model**: exponential systematic link components `gmolRegBeta`
   and `gmolRegTau` (including intercept-plus-covariate expansions), conditional survival function
   `gmolRegSurvival` bridged to `ProbabilityTheory.survivalFun` and `gmolMeasure` via
   `gmolRegSurvival_eq_survivalFun`, finite-sample failure/censoring sets `gmolFailureSet` and
   `gmolCensoredSet` bridged to `ProbabilityTheory.censoredTime` and
   `ProbabilityTheory.eventIndicator`, independent right-censoring product survival
   `survivalFun_censoredTime_gmolReg`, and the repaired right-censored regression log-likelihood
   `gmolRegLogLikelihood` with log-density/log-survival decomposition
   `gmolRegLogLikelihood_eq_sum_log`, homogeneous-covariate reductions, and concrete
   heterogeneous-sample counterexamples documenting two typographical discrepancies in the printed
   regression log-likelihood display.
3. **Nested regression submodel likelihood-ratio hierarchy and Dunn–Smyth quantile residuals**:
   parameter sets `gmolRegParamSet`, `molRegParamSet` (`lam = 1`), and `lomaxRegParamSet`
   (`α = 1`, `lam = 1`); likelihood-ratio test statistics `molLrStat` and `lomaxLrStat` with
   nonnegativity and Lomax-over-MOL dominance (both under general `BddAbove` and unconditionally for
   `gmolRegLogLikelihood` on positive failure observations); Dunn–Smyth quantile residuals
   `gmolQuantileResidual` via `ProbabilityTheory.stdNormalQuantile`; exact standard-normal
   pushforward `map_gmolQuantileResidual_gmolMeasure` (`gaussianReal 0 1`) and random-variable
   corollary `hasLaw_gmolQuantileResidual`; and a joint non-vacuity witness on non-degenerate
   interior regression parameters with mixed uncensored and censored observations.

## Main declarations

* `Papers.«arxiv-2510.13605».gmolLogLikelihood`,
  `Papers.«arxiv-2510.13605».gmolLogLikelihood_eq_sum_log_pdf`,
  `Papers.«arxiv-2510.13605».exp_gmolLogLikelihood_eq_prod_pdf`,
  `Papers.«arxiv-2510.13605».gmolPdf_le_four_div`, `Papers.«arxiv-2510.13605».IsGmolMle`,
  `Papers.«arxiv-2510.13605».isGmolMle_iff_prod_pdf`: IID log-likelihood, uniform density envelope,
  and MLE characterization.
* `Papers.«arxiv-2510.13605».gmolRegBeta`, `Papers.«arxiv-2510.13605».gmolRegTau`,
  `Papers.«arxiv-2510.13605».gmolRegSurvival`, `Papers.«arxiv-2510.13605».gmolFailureSet`,
  `Papers.«arxiv-2510.13605».gmolCensoredSet`, `Papers.«arxiv-2510.13605».gmolRegLogLikelihood`,
  `Papers.«arxiv-2510.13605».gmolRegLogLikelihood_eq_sum_log`,
  `Papers.«arxiv-2510.13605».survivalFun_censoredTime_gmolReg`: GMOL censored regression systematic
  components, conditional survival, sample partition, independent censoring bridge, and repaired
  log-likelihood.
* `Papers.«arxiv-2510.13605».gmolRegLogLikelihood_heterogeneous_printed_ne`,
  `Papers.«arxiv-2510.13605».gmolRegLogLikelihood_const_obs_fourth_term_ne`: concrete
  counterexamples for the printed regression log-likelihood display.
* `Papers.«arxiv-2510.13605».gmolRegParamSet`, `Papers.«arxiv-2510.13605».molRegParamSet`,
  `Papers.«arxiv-2510.13605».lomaxRegParamSet`, `Papers.«arxiv-2510.13605».molLrStat`,
  `Papers.«arxiv-2510.13605».lomaxLrStat`, `Papers.«arxiv-2510.13605».gmolQuantileResidual`,
  `Papers.«arxiv-2510.13605».map_gmolQuantileResidual_gmolMeasure`,
  `Papers.«arxiv-2510.13605».hasLaw_gmolQuantileResidual`,
  `Papers.«arxiv-2510.13605».gmol_regression_nonvacuity`: nested submodel likelihood-ratio
  hierarchy, Dunn–Smyth quantile residual standard-normal law, and intended-domain non-vacuity
  witness.

## Source correspondence

Cited from `GMOL.tex` (`arXiv:2510.13605v1`):
* Section 3.4, `\label{GMOLMLE}` (lines 290–301): `gmolLogLikelihood`, `gmolLogLikelihood_def`,
  `gmolLogLikelihood_eq_sum_log_pdf`, `exp_gmolLogLikelihood_eq_prod_pdf`, `IsGmolMle`,
  `isGmolMle_iff`, `isGmolMle_iff_prod_pdf`.
* Section 4, `\label{sec4}`, unnumbered conditional survival display, and
  `\label{GMOLmleregression}` (lines 302–316, together with censoring indicator specification on
  lines 364 and 572 and intercept-plus-covariate links on lines 362 and 576): `gmolRegBeta`,
  `gmolRegTau`, `gmolRegBeta_vecCons_one`, `gmolRegTau_vecCons_one`, `gmolRegSurvival`,
  `gmolRegSurvival_eq_survivalFun`, `gmolRegSurvival_pos`, `gmolFailureSet`, `gmolCensoredSet`,
  `disjoint_gmolFailureSet_gmolCensoredSet`, `gmolFailureSet_union_gmolCensoredSet`,
  `mem_gmolFailureSet_iff_eventIndicator`, `survivalFun_censoredTime_gmolReg`,
  `gmolRegLogLikelihood`, `gmolRegLogLikelihood_eq_sum_log`,
  `gmolRegLogLikelihood_of_const_cov`, `gmolRegLogLikelihood_univ_empty_const`.
* Section 6.3, `\label{sub6.3}`, `\label{TBLRGMOL}`, and unnumbered quantile residual display
  (lines 574–615): `gmolRegParamSet`, `molRegParamSet`, `lomaxRegParamSet`,
  `lomaxRegParamSet_subset_molRegParamSet`, `molRegParamSet_subset_gmolRegParamSet`, `molLrStat`,
  `lomaxLrStat`, `molLrStat_nonneg`, `lomaxLrStat_nonneg`, `molLrStat_le_lomaxLrStat`,
  `bddAbove_image_gmolRegLogLikelihood`, `gmolReg_lr_hierarchy`, `gmolQuantileResidual`,
  `gmolQuantileResidual_of_pos`, `gmolQuantileResidual_reg_of_pos`,
  `map_gmolQuantileResidual_gmolMeasure`, `hasLaw_gmolQuantileResidual`,
  `hasLaw_gmolRegQuantileResidual`.
* Section 5 regression simulation design (line 358): `gmol_regression_nonvacuity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_13605

/-! ### 1. IID log-likelihood, uniform density envelope, and maximum likelihood estimation -/

section IidMaximumLikelihood

/-- Four-term log-likelihood function of an independent identically distributed sample
`x : Fin n → ℝ` under the GMOL parameter vector `(α, lam, τ, β)`. -/
def gmolLogLikelihood (n : ℕ) (α lam τ β : ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.log (τ * β ^ τ) +
    (∑ i : Fin n,
      Real.log ((1 - α) * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) ^ 2 +
        2 * α * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) + α * lam)) -
    (τ + 1) * (∑ i : Fin n, Real.log (β + x i)) -
    2 * ∑ i : Fin n, Real.log (α + (1 - α) * (1 - (β * (β + x i)⁻¹) ^ τ))

/-- Definitional unfolding of `gmolLogLikelihood`. -/
theorem gmolLogLikelihood_def (n : ℕ) (α lam τ β : ℝ) (x : Fin n → ℝ) :
    gmolLogLikelihood n α lam τ β x =
      (n : ℝ) * Real.log (τ * β ^ τ) +
        (∑ i : Fin n,
          Real.log ((1 - α) * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) ^ 2 +
            2 * α * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) + α * lam)) -
        (τ + 1) * (∑ i : Fin n, Real.log (β + x i)) -
        2 * ∑ i : Fin n, Real.log (α + (1 - α) * (1 - (β * (β + x i)⁻¹) ^ τ)) := by
  rfl

/-- On an empty sample (`n = 0`), `gmolLogLikelihood` evaluates to `0`. -/
@[simp, grind =]
theorem gmolLogLikelihood_zero (α lam τ β : ℝ) (x : Fin 0 → ℝ) :
    gmolLogLikelihood 0 α lam τ β x = 0 := by
  rw [gmolLogLikelihood_def]
  simp

/-- For valid GMOL parameters `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0` and strictly positive
observations `x i > 0`, `gmolLogLikelihood` equals the sum of single-observation log-densities
`∑ i, Real.log (gmolPdf α lam τ β (x i))`. -/
theorem gmolLogLikelihood_eq_sum_log_pdf {n : ℕ} {α lam τ β : ℝ} {x : Fin n → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hx : ∀ i : Fin n, 0 < x i) :
    gmolLogLikelihood n α lam τ β x = ∑ i : Fin n, Real.log (gmolPdf α lam τ β (x i)) := by
  have hterm : ∀ i : Fin n,
      Real.log (gmolPdf α lam τ β (x i)) =
        Real.log (τ * β ^ τ) +
          Real.log ((1 - α) * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) ^ 2 +
            2 * α * (1 - lam) * (1 - (β * (β + x i)⁻¹) ^ τ) + α * lam) -
          (τ + 1) * Real.log (β + x i) -
          2 * Real.log (α + (1 - α) * (1 - (β * (β + x i)⁻¹) ^ τ)) :=
    fun i ↦ log_gmolPdf_of_pos hα hlam hτ hβ (hx i)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    gmolLogLikelihood_def]

/-- Exponential product-density representation of `gmolLogLikelihood` for valid GMOL parameters and
strictly positive observations `x i > 0`. -/
theorem exp_gmolLogLikelihood_eq_prod_pdf {n : ℕ} {α lam τ β : ℝ} {x : Fin n → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hx : ∀ i : Fin n, 0 < x i) :
    Real.exp (gmolLogLikelihood n α lam τ β x) = ∏ i : Fin n, gmolPdf α lam τ β (x i) := by
  rw [gmolLogLikelihood_eq_sum_log_pdf hα hlam hτ hβ hx, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.exp_log (gmolPdf_pos hα hlam hτ hβ (hx i))

/-- Parameter-free pointwise envelope `lomaxPdf τ β x ≤ lomaxCdf τ β x / x` on `(0, ∞)` for all
`τ > 0` and `β > 0`. -/
private lemma lomaxPdf_le_lomaxCdf_div {τ β x : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    lomaxPdf τ β x ≤ lomaxCdf τ β x / x := by
  have hbx : 0 < β + x := add_pos hβ hx
  set q : ℝ := β * (β + x)⁻¹
  have hq_pos : 0 < q := mul_pos hβ (inv_pos.mpr hbx)
  have h1q : 1 - q = x * (β + x)⁻¹ := by
    dsimp [q]
    have hbx_ne : β + x ≠ 0 := hbx.ne'
    field_simp
    ring
  have hlog_q : 1 - q ≤ -Real.log q := by
    have hexp := Real.add_one_le_exp (Real.log q)
    rw [Real.exp_log hq_pos] at hexp
    linarith
  set t : ℝ := -τ * Real.log q
  have htx : τ * (x * (β + x)⁻¹) ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left hlog_q hτ.le
    rw [h1q] at hmul
    linarith
  have htexp : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hexp
    linarith
  have hexp_eq : Real.exp (-t) = q ^ τ := by
    have hnt : -t = Real.log q * τ := by dsimp [t]; ring
    rw [hnt, ← Real.rpow_def_of_pos hq_pos]
  have hpdf_eq : x * lomaxPdf τ β x = (τ * (x * (β + x)⁻¹)) * q ^ τ := by
    rw [lomaxPdf_of_pos hx, Real.rpow_add_one hbx.ne' τ]
    have hq_rpow : q ^ τ = β ^ τ / (β + x) ^ τ := by
      dsimp [q]
      rw [← div_eq_mul_inv, Real.div_rpow hβ.le hbx.le]
    rw [hq_rpow]
    have hbx_pow : (β + x) ^ τ ≠ 0 := (Real.rpow_pos_of_pos hbx τ).ne'
    have hbx_ne : β + x ≠ 0 := hbx.ne'
    field_simp
  rw [le_div_iff₀ hx, mul_comm, hpdf_eq, lomaxCdf_of_pos hx, ← hexp_eq]
  exact (mul_le_mul_of_nonneg_right htx (Real.exp_pos (-t)).le).trans htexp

/-- Parameter-free uniform density envelope `gmolPdf α lam τ β x ≤ 4 / x` across all
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `x > 0`. -/
theorem gmolPdf_le_four_div {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolPdf α lam τ β x ≤ 4 / x := by
  set u : ℝ := lomaxCdf τ β x
  have hu : u ∈ Set.Ioo 0 1 := lomaxCdf_mem_Ioo hτ hβ hx
  set D : ℝ := α + (1 - α) * u
  have hα_le_D : α ≤ D := by
    dsimp [D]
    nlinarith [sub_nonneg.mpr hα.2, hu.1]
  have hu_le_D : u ≤ D := by
    have hdiff : D - u = α * (1 - u) := by dsimp [D]; ring
    nlinarith [hα.1, hu.2]
  have hD_pos : 0 < D := lt_of_lt_of_le hα.1 hα_le_D
  set N : ℝ := (1 - α) * (1 - lam) * u ^ 2 + 2 * α * (1 - lam) * u + α * lam
  have hterm1 : u * ((1 - α) * (1 - lam) * u ^ 2) ≤ D ^ 2 := by
    have h1 : (1 - α) * (1 - lam) ≤ 1 := by
      nlinarith [hα.1, hα.2, hlam.1, hlam.2]
    have h2 : u * ((1 - α) * (1 - lam) * u ^ 2) ≤ u ^ 3 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith [mul_le_of_le_one_left (mul_nonneg hu.1.le hu2) h1]
    have h3 : u ^ 3 ≤ u ^ 2 := by nlinarith [hu.1, hu.2, sq_nonneg u]
    have h4 : u ^ 2 ≤ D ^ 2 := sq_le_sq' (by linarith [hu.1, hD_pos]) hu_le_D
    exact h2.trans (h3.trans h4)
  have hterm2 : u * (2 * α * (1 - lam) * u) ≤ 2 * D ^ 2 := by
    have h1 : (1 - lam) * u ≤ 1 := by nlinarith [hlam.1, hlam.2, hu.1, hu.2]
    have h2 : α * u ≤ D ^ 2 := by
      have := mul_le_mul hα_le_D hu_le_D hu.1.le hD_pos.le
      nlinarith
    nlinarith [mul_pos hα.1 hu.1]
  have hterm3 : u * (α * lam) ≤ D ^ 2 := by
    have h1 : α * u ≤ D ^ 2 := by
      have := mul_le_mul hα_le_D hu_le_D hu.1.le hD_pos.le
      nlinarith
    nlinarith [hlam.1, hlam.2, mul_pos hα.1 hu.1]
  have hdist_bound : N / D ^ 2 ≤ 4 / u := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hD_pos) hu.1]
    have hsum : N * u = u * ((1 - α) * (1 - lam) * u ^ 2) +
        u * (2 * α * (1 - lam) * u) + u * (α * lam) := by dsimp [N]; ring
    linarith
  have hlomax_bound : lomaxPdf τ β x ≤ u / x := lomaxPdf_le_lomaxCdf_div hτ hβ hx
  rw [gmolPdf_eq_gmoPdf, gmoPdf_apply]
  change N * lomaxPdf τ β x / D ^ 2 ≤ 4 / x
  rw [← div_mul_eq_mul_div]
  calc
    N / D ^ 2 * lomaxPdf τ β x ≤ (4 / u) * (u / x) :=
      mul_le_mul hdist_bound hlomax_bound (lomaxPdf_nonneg hτ hβ x)
        (div_nonneg (by norm_num) hu.1.le)
    _ = 4 / x := by
      have hu_ne : u ≠ 0 := hu.1.ne'
      field_simp

/-- Finite-sample upper bound on `gmolLogLikelihood` across the entire valid GMOL parameter space
for any strictly positive sample `x`. -/
theorem gmolLogLikelihood_le_sum_log_four_div {n : ℕ} {α lam τ β : ℝ} {x : Fin n → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hx : ∀ i : Fin n, 0 < x i) :
    gmolLogLikelihood n α lam τ β x ≤ ∑ i : Fin n, Real.log (4 / x i) := by
  rw [gmolLogLikelihood_eq_sum_log_pdf hα hlam hτ hβ hx]
  exact Finset.sum_le_sum fun i _ ↦
    Real.log_le_log (gmolPdf_pos hα hlam hτ hβ (hx i))
      (gmolPdf_le_four_div hα hlam hτ hβ (hx i))

/-- Predicate asserting that `(α, lam, τ, β)` belongs to the valid GMOL parameter domain
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0` and globally maximizes
`gmolLogLikelihood n · · · · x` over that domain. -/
def IsGmolMle (n : ℕ) (x : Fin n → ℝ) (α lam τ β : ℝ) : Prop :=
  α ∈ Set.Ioc 0 1 ∧ lam ∈ Set.Icc 0 1 ∧ 0 < τ ∧ 0 < β ∧
    ∀ α' lam' τ' β' : ℝ,
      α' ∈ Set.Ioc 0 1 → lam' ∈ Set.Icc 0 1 → 0 < τ' → 0 < β' →
        gmolLogLikelihood n α' lam' τ' β' x ≤ gmolLogLikelihood n α lam τ β x

/-- Definitional unfolding of `IsGmolMle`. -/
theorem isGmolMle_def (n : ℕ) (x : Fin n → ℝ) (α lam τ β : ℝ) :
    IsGmolMle n x α lam τ β =
      (α ∈ Set.Ioc 0 1 ∧ lam ∈ Set.Icc 0 1 ∧ 0 < τ ∧ 0 < β ∧
        ∀ α' lam' τ' β' : ℝ,
          α' ∈ Set.Ioc 0 1 → lam' ∈ Set.Icc 0 1 → 0 < τ' → 0 < β' →
            gmolLogLikelihood n α' lam' τ' β' x ≤ gmolLogLikelihood n α lam τ β x) := by
  rfl

/-- Equivalence characterization of `IsGmolMle`. -/
@[simp, grind =]
theorem isGmolMle_iff {n : ℕ} {x : Fin n → ℝ} {α lam τ β : ℝ} :
    IsGmolMle n x α lam τ β ↔
      α ∈ Set.Ioc 0 1 ∧ lam ∈ Set.Icc 0 1 ∧ 0 < τ ∧ 0 < β ∧
        ∀ α' lam' τ' β' : ℝ,
          α' ∈ Set.Ioc 0 1 → lam' ∈ Set.Icc 0 1 → 0 < τ' → 0 < β' →
            gmolLogLikelihood n α' lam' τ' β' x ≤ gmolLogLikelihood n α lam τ β x :=
  Iff.rfl

/-- For strictly positive observations `x i > 0`, maximizing `gmolLogLikelihood` over the valid GMOL
parameter domain is equivalent to maximizing the joint product density
`∏ i, gmolPdf α' lam' τ' β' (x i)`. -/
theorem isGmolMle_iff_prod_pdf {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 < x i)
    {α lam τ β : ℝ} :
    IsGmolMle n x α lam τ β ↔
      α ∈ Set.Ioc 0 1 ∧ lam ∈ Set.Icc 0 1 ∧ 0 < τ ∧ 0 < β ∧
        ∀ α' lam' τ' β' : ℝ,
          α' ∈ Set.Ioc 0 1 → lam' ∈ Set.Icc 0 1 → 0 < τ' → 0 < β' →
            (∏ i : Fin n, gmolPdf α' lam' τ' β' (x i)) ≤
              ∏ i : Fin n, gmolPdf α lam τ β (x i) := by
  rw [isGmolMle_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun hlam ↦
    and_congr_right fun hτ ↦ and_congr_right fun hβ ↦ ?_
  refine forall₄_congr fun α' lam' τ' β' ↦ imp_congr_right fun hα' ↦
    imp_congr_right fun hlam' ↦ imp_congr_right fun hτ' ↦ imp_congr_right fun hβ' ↦ ?_
  rw [← Real.exp_le_exp, exp_gmolLogLikelihood_eq_prod_pdf hα' hlam' hτ' hβ' hx,
    exp_gmolLogLikelihood_eq_prod_pdf hα hlam hτ hβ hx]

end IidMaximumLikelihood

/-! ### 2. The GMOL right-censored regression model -/

section CensoredRegression

/-- First exponential systematic regression component `β_i = exp (∑ j, v_j * η_{1j})` linking an
explanatory vector `v : Fin r → ℝ` and regression parameter `η₁ : Fin r → ℝ` to the GMOL scale. -/
def gmolRegBeta {r : ℕ} (v η₁ : Fin r → ℝ) : ℝ :=
  Real.exp (∑ j : Fin r, v j * η₁ j)

/-- Definitional unfolding of `gmolRegBeta`. -/
theorem gmolRegBeta_def {r : ℕ} (v η₁ : Fin r → ℝ) :
    gmolRegBeta v η₁ = Real.exp (∑ j : Fin r, v j * η₁ j) := by
  rfl

/-- Strict positivity of the exponential link `gmolRegBeta v η₁`. -/
@[simp]
theorem gmolRegBeta_pos {r : ℕ} (v η₁ : Fin r → ℝ) : 0 < gmolRegBeta v η₁ :=
  Real.exp_pos _

/-- Logarithmic link recovery `log (gmolRegBeta v η₁) = ∑ j, v j * η₁ j`. -/
@[simp, grind =]
theorem log_gmolRegBeta {r : ℕ} (v η₁ : Fin r → ℝ) :
    Real.log (gmolRegBeta v η₁) = ∑ j : Fin r, v j * η₁ j := by
  rw [gmolRegBeta_def, Real.log_exp]

/-- Second exponential systematic regression component `τ_i = exp (∑ j, v_j * η_{2j})` linking an
explanatory vector `v : Fin r → ℝ` and regression parameter `η₂ : Fin r → ℝ` to the GMOL shape. -/
def gmolRegTau {r : ℕ} (v η₂ : Fin r → ℝ) : ℝ :=
  Real.exp (∑ j : Fin r, v j * η₂ j)

/-- Definitional unfolding of `gmolRegTau`. -/
theorem gmolRegTau_def {r : ℕ} (v η₂ : Fin r → ℝ) :
    gmolRegTau v η₂ = Real.exp (∑ j : Fin r, v j * η₂ j) := by
  rfl

/-- Strict positivity of the exponential link `gmolRegTau v η₂`. -/
@[simp]
theorem gmolRegTau_pos {r : ℕ} (v η₂ : Fin r → ℝ) : 0 < gmolRegTau v η₂ :=
  Real.exp_pos _

/-- Logarithmic link recovery `log (gmolRegTau v η₂) = ∑ j, v j * η₂ j`. -/
@[simp, grind =]
theorem log_gmolRegTau {r : ℕ} (v η₂ : Fin r → ℝ) :
    Real.log (gmolRegTau v η₂) = ∑ j : Fin r, v j * η₂ j := by
  rw [gmolRegTau_def, Real.log_exp]

/-- Intercept-plus-covariate expansion of `gmolRegBeta` when the leading regressor equals `1`. -/
theorem gmolRegBeta_vecCons_one {p : ℕ} (w : Fin p → ℝ) (η₀ : ℝ) (η : Fin p → ℝ) :
    gmolRegBeta (Matrix.vecCons 1 w) (Matrix.vecCons η₀ η) =
      Real.exp (η₀ + ∑ j : Fin p, w j * η j) := by
  rw [gmolRegBeta_def, Fin.sum_univ_succ]
  simp

/-- Intercept-plus-covariate expansion of `gmolRegTau` when the leading regressor equals `1`. -/
theorem gmolRegTau_vecCons_one {p : ℕ} (w : Fin p → ℝ) (η₀ : ℝ) (η : Fin p → ℝ) :
    gmolRegTau (Matrix.vecCons 1 w) (Matrix.vecCons η₀ η) =
      Real.exp (η₀ + ∑ j : Fin p, w j * η j) := by
  rw [gmolRegTau_def, Fin.sum_univ_succ]
  simp

/-- Conditional survival function `S(x | v)` of a GMOL regression response given covariates `v`,
equal to `1` on `(-∞, 0]` and to the explicit rational GMO-Lomax complement on `(0, ∞)`. -/
def gmolRegSurvival {r : ℕ} (α lam : ℝ) (v η₁ η₂ : Fin r → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then
    1 -
      (lam * (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) +
        (1 - lam) *
          (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) ^ 2) /
        (α + (1 - α) *
          (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂))
  else 1

/-- Definitional unfolding of `gmolRegSurvival`. -/
theorem gmolRegSurvival_def {r : ℕ} (α lam : ℝ) (v η₁ η₂ : Fin r → ℝ) (x : ℝ) :
    gmolRegSurvival α lam v η₁ η₂ x =
      if 0 < x then
        1 -
          (lam * (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) +
            (1 - lam) *
              (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) ^ 2) /
            (α + (1 - α) *
              (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂))
      else 1 := by
  rfl

/-- Evaluation of `gmolRegSurvival` on `(0, ∞)`. -/
@[simp, grind =]
theorem gmolRegSurvival_of_pos {r : ℕ} {α lam : ℝ} (v η₁ η₂ : Fin r → ℝ) {x : ℝ} (hx : 0 < x) :
    gmolRegSurvival α lam v η₁ η₂ x =
      1 -
        (lam * (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) +
          (1 - lam) *
            (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) ^ 2) /
          (α + (1 - α) *
            (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂)) := by
  rw [gmolRegSurvival_def, ite_eq_left hx]

/-- Evaluation of `gmolRegSurvival` on `(-∞, 0]`. -/
@[simp, grind =]
theorem gmolRegSurvival_of_nonpos {r : ℕ} {α lam : ℝ} (v η₁ η₂ : Fin r → ℝ) {x : ℝ}
    (hx : x ≤ 0) :
    gmolRegSurvival α lam v η₁ η₂ x = 1 := by
  rw [gmolRegSurvival_def, ite_eq_right (not_lt.mpr hx)]

/-- Agreement of `gmolRegSurvival` with `1 - gmolCdf` across all real arguments when `α ≠ 0`. -/
theorem gmolRegSurvival_eq_one_sub_gmolCdf {r : ℕ} {α lam : ℝ} (hα : α ≠ 0)
    (v η₁ η₂ : Fin r → ℝ) (x : ℝ) :
    gmolRegSurvival α lam v η₁ η₂ x =
      1 - gmolCdf α lam (gmolRegTau v η₂) (gmolRegBeta v η₁) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gmolRegSurvival_of_nonpos v η₁ η₂ hx, gmolCdf_of_nonpos hα hx, sub_zero]
  · rw [gmolRegSurvival_of_pos v η₁ η₂ hx, gmolCdf_of_pos hx]

/-- Exact bridge identifying `gmolRegSurvival` with `ProbabilityTheory.survivalFun` of the
covariate-conditional GMOL probability measure
`gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)`. -/
theorem gmolRegSurvival_eq_survivalFun {r : ℕ} {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (v η₁ η₂ : Fin r → ℝ) (x : ℝ) :
    gmolRegSurvival α lam v η₁ η₂ x =
      ProbabilityTheory.survivalFun
        (gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)) x := by
  rw [gmolRegSurvival_eq_one_sub_gmolCdf hα.1.ne',
    survivalFun_gmolMeasure hα hlam (gmolRegTau_pos v η₂) (gmolRegBeta_pos v η₁)]

/-- Strict positivity of `gmolRegSurvival α lam v η₁ η₂ x` at every real `x` when `α ∈ (0, 1]` and
`lam ∈ [0, 1]`. -/
theorem gmolRegSurvival_pos {r : ℕ} {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (v η₁ η₂ : Fin r → ℝ) (x : ℝ) :
    0 < gmolRegSurvival α lam v η₁ η₂ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gmolRegSurvival_of_nonpos v η₁ η₂ hx]
    exact zero_lt_one
  · rw [gmolRegSurvival_eq_one_sub_gmolCdf hα.1.ne']
    exact sub_pos.mpr
      (gmolCdf_mem_Ioo hα hlam (gmolRegTau_pos v η₂) (gmolRegBeta_pos v η₁) hx).2

/-- Upper bound `gmolRegSurvival α lam v η₁ η₂ x ≤ 1` on `ℝ` for `α ∈ (0, 1]` and
`lam ∈ [0, 1]`. -/
theorem gmolRegSurvival_le_one {r : ℕ} {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (v η₁ η₂ : Fin r → ℝ) (x : ℝ) :
    gmolRegSurvival α lam v η₁ η₂ x ≤ 1 := by
  rw [gmolRegSurvival_eq_survivalFun hα hlam]
  exact ProbabilityTheory.survivalFun_le_one _ x

/-- Finite-sample failure (uncensored lifetime) index set `{i | X i ≤ C i}` for latent lifetimes
`X : Fin n → ℝ` and right-censoring times `C : Fin n → ℝ`. -/
def gmolFailureSet {n : ℕ} (X C : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ X i ≤ C i

/-- Definitional unfolding of `gmolFailureSet`. -/
theorem gmolFailureSet_def {n : ℕ} (X C : Fin n → ℝ) :
    gmolFailureSet X C = Finset.univ.filter fun i ↦ X i ≤ C i := by
  rfl

/-- Membership characterization of `gmolFailureSet`. -/
@[simp, grind =]
theorem mem_gmolFailureSet {n : ℕ} {X C : Fin n → ℝ} {i : Fin n} :
    i ∈ gmolFailureSet X C ↔ X i ≤ C i := by
  rw [gmolFailureSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- Finite-sample right-censored index set `{i | C i < X i}` for latent lifetimes `X : Fin n → ℝ`
and right-censoring times `C : Fin n → ℝ`. -/
def gmolCensoredSet {n : ℕ} (X C : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ C i < X i

/-- Definitional unfolding of `gmolCensoredSet`. -/
theorem gmolCensoredSet_def {n : ℕ} (X C : Fin n → ℝ) :
    gmolCensoredSet X C = Finset.univ.filter fun i ↦ C i < X i := by
  rfl

/-- Membership characterization of `gmolCensoredSet`. -/
@[simp, grind =]
theorem mem_gmolCensoredSet {n : ℕ} {X C : Fin n → ℝ} {i : Fin n} :
    i ∈ gmolCensoredSet X C ↔ C i < X i := by
  rw [gmolCensoredSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- Disjointness of `gmolFailureSet X C` and `gmolCensoredSet X C`. -/
theorem disjoint_gmolFailureSet_gmolCensoredSet {n : ℕ} (X C : Fin n → ℝ) :
    Disjoint (gmolFailureSet X C) (gmolCensoredSet X C) :=
  Finset.disjoint_left.mpr fun _ hF hC ↦
    (mem_gmolCensoredSet.mp hC).not_ge (mem_gmolFailureSet.mp hF)

/-- Exhaustive sample partition `gmolFailureSet X C ∪ gmolCensoredSet X C = Finset.univ`. -/
theorem gmolFailureSet_union_gmolCensoredSet {n : ℕ} (X C : Fin n → ℝ) :
    gmolFailureSet X C ∪ gmolCensoredSet X C = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_gmolFailureSet, mem_gmolCensoredSet, Finset.mem_univ, iff_true]
  exact le_or_gt (X i) (C i)

/-- Sample-size cardinality partition `(gmolFailureSet X C).card + (gmolCensoredSet X C).card = n`.
-/
theorem card_gmolFailureSet_add_card_gmolCensoredSet {n : ℕ} (X C : Fin n → ℝ) :
    (gmolFailureSet X C).card + (gmolCensoredSet X C).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_gmolFailureSet_gmolCensoredSet X C),
    gmolFailureSet_union_gmolCensoredSet, Finset.card_univ, Fintype.card_fin]

/-- Bridge between `gmolFailureSet` membership and `ProbabilityTheory.eventIndicator`. -/
theorem mem_gmolFailureSet_iff_eventIndicator {n : ℕ} {X C : Fin n → ℝ} {i : Fin n} :
    i ∈ gmolFailureSet X C ↔ ProbabilityTheory.eventIndicator X C i = true := by
  rw [mem_gmolFailureSet, ProbabilityTheory.eventIndicator_eq_true_iff]

/-- Bridge between `gmolCensoredSet` membership and `ProbabilityTheory.eventIndicator`. -/
theorem mem_gmolCensoredSet_iff_eventIndicator {n : ℕ} {X C : Fin n → ℝ} {i : Fin n} :
    i ∈ gmolCensoredSet X C ↔ ProbabilityTheory.eventIndicator X C i = false := by
  rw [mem_gmolCensoredSet, ProbabilityTheory.eventIndicator_eq_false_iff]

/-- On `gmolFailureSet X C`, the observed response `ProbabilityTheory.censoredTime X C i` equals the
latent lifetime `X i`. -/
theorem censoredTime_eq_left_of_mem_gmolFailureSet {n : ℕ} {X C : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ gmolFailureSet X C) :
    ProbabilityTheory.censoredTime X C i = X i := by
  rw [ProbabilityTheory.censoredTime_apply]
  exact min_eq_left (mem_gmolFailureSet.mp hi)

/-- On `gmolCensoredSet X C`, the observed response `ProbabilityTheory.censoredTime X C i` equals
the censoring time `C i`. -/
theorem censoredTime_eq_right_of_mem_gmolCensoredSet {n : ℕ} {X C : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ gmolCensoredSet X C) :
    ProbabilityTheory.censoredTime X C i = C i := by
  rw [ProbabilityTheory.censoredTime_apply]
  exact min_eq_right (mem_gmolCensoredSet.mp hi).le

/-- Under independent right censoring of a covariate-conditional GMOL lifetime `T` by a censoring
variable `C_rv` with law `μC`, the observed time `censoredTime T C_rv` has survival function
`gmolRegSurvival α lam v η₁ η₂ x * survivalFun μC x`. -/
theorem survivalFun_censoredTime_gmolReg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {α lam : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (v η₁ η₂ : Fin r → ℝ)
    {T C_rv : Ω → ℝ} {μC : Measure ℝ} (hIndep : IndepFun T C_rv P)
    (hT : HasLaw T (gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)) P)
    (hC : HasLaw C_rv μC P) (x : ℝ) :
    ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime T C_rv)) x =
      gmolRegSurvival α lam v η₁ η₂ x * ProbabilityTheory.survivalFun μC x := by
  rw [ProbabilityTheory.survivalFun_map_censoredTime_eq_mul hIndep hT hC x,
    gmolRegSurvival_eq_survivalFun hα hlam v η₁ η₂ x]

/-- Under independent right censoring of a covariate-conditional GMOL lifetime `T` by an
a.e.-measurable censoring variable `C_rv`, the observed time `censoredTime T C_rv` has survival
function `gmolRegSurvival α lam v η₁ η₂ x * survivalFun (P.map C_rv) x`. -/
theorem survivalFun_censoredTime_gmolReg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {α lam : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (v η₁ η₂ : Fin r → ℝ)
    {T C_rv : Ω → ℝ} (hIndep : IndepFun T C_rv P)
    (hT : HasLaw T (gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)) P)
    (hC : AEMeasurable C_rv P) (x : ℝ) :
    ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime T C_rv)) x =
      gmolRegSurvival α lam v η₁ η₂ x * ProbabilityTheory.survivalFun (P.map C_rv) x :=
  survivalFun_censoredTime_gmolReg_of_hasLaw hα hlam v η₁ η₂ hIndep hT ⟨hC, rfl⟩ x

/-- Repaired right-censored GMOL regression log-likelihood for parameter vector `(α, lam, η₁, η₂)`,
covariates `v : Fin n → Fin r → ℝ`, observed times `x : Fin n → ℝ`, failure set `F`, and censoring
set `C`, placing the observation-dependent `log (τ_i * β_i ^ τ_i)` and `(τ_i + 1) * log (β_i + x_i)`
summands inside `∑ i ∈ F` and evaluating the fourth sum at `x i`. -/
def gmolRegLogLikelihood {n r : ℕ} (α lam : ℝ) (η₁ η₂ : Fin r → ℝ)
    (v : Fin n → Fin r → ℝ) (x : Fin n → ℝ) (F C : Finset (Fin n)) : ℝ :=
  (∑ i ∈ F, Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂)) +
    (∑ i ∈ F,
      Real.log ((1 - α) * (1 - lam) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
            gmolRegTau (v i) η₂) ^ 2 +
        2 * α * (1 - lam) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
            gmolRegTau (v i) η₂) +
        α * lam)) -
    (∑ i ∈ F, (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i)) -
    2 * (∑ i ∈ F,
      Real.log (α + (1 - α) *
        (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
          gmolRegTau (v i) η₂))) +
    ∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i))

/-- Definitional unfolding of `gmolRegLogLikelihood`. -/
theorem gmolRegLogLikelihood_def {n r : ℕ} (α lam : ℝ) (η₁ η₂ : Fin r → ℝ)
    (v : Fin n → Fin r → ℝ) (x : Fin n → ℝ) (F C : Finset (Fin n)) :
    gmolRegLogLikelihood α lam η₁ η₂ v x F C =
      (∑ i ∈ F, Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂)) +
        (∑ i ∈ F,
          Real.log ((1 - α) * (1 - lam) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) ^ 2 +
            2 * α * (1 - lam) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) +
            α * lam)) -
        (∑ i ∈ F, (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i)) -
        2 * (∑ i ∈ F,
          Real.log (α + (1 - α) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
              gmolRegTau (v i) η₂))) +
        ∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i)) := by
  rfl

/-- Exact right-censored log-likelihood decomposition: for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, and
strictly positive observed failure times `∀ i ∈ F, 0 < x i`, `gmolRegLogLikelihood` equals the sum
of failure log-densities plus the sum of censored log-survivals. -/
theorem gmolRegLogLikelihood_eq_sum_log {n r : ℕ} {α lam : ℝ} {η₁ η₂ : Fin r → ℝ}
    {v : Fin n → Fin r → ℝ} {x : Fin n → ℝ} {F C : Finset (Fin n)}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hF : ∀ i ∈ F, 0 < x i) :
    gmolRegLogLikelihood α lam η₁ η₂ v x F C =
      (∑ i ∈ F, Real.log (gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))) +
        ∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i)) := by
  have hF_eq : ∑ i ∈ F,
        Real.log (gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i)) =
      (∑ i ∈ F, Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂)) +
        (∑ i ∈ F,
          Real.log ((1 - α) * (1 - lam) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) ^ 2 +
            2 * α * (1 - lam) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) +
            α * lam)) -
        (∑ i ∈ F, (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i)) -
        2 * (∑ i ∈ F,
          Real.log (α + (1 - α) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
              gmolRegTau (v i) η₂))) := by
    have hcongr : ∑ i ∈ F,
          Real.log (gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i)) =
        ∑ i ∈ F,
          (Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂) +
            Real.log ((1 - α) * (1 - lam) *
                (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                  gmolRegTau (v i) η₂) ^ 2 +
              2 * α * (1 - lam) *
                (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                  gmolRegTau (v i) η₂) +
              α * lam) -
            (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i) -
            2 * Real.log (α + (1 - α) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂))) :=
      Finset.sum_congr rfl fun i hi ↦
        log_gmolPdf_of_pos hα hlam (gmolRegTau_pos (v i) η₂) (gmolRegBeta_pos (v i) η₁) (hF i hi)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hF_eq, gmolRegLogLikelihood_def]

/-- When all censored observations are strictly positive (`∀ i ∈ C, 0 < x i`), the censored
contribution in `gmolRegLogLikelihood` expands to the explicit rational GMO-Lomax survival sum. -/
theorem sum_censored_log_gmolRegSurvival_of_pos {n r : ℕ} {α lam : ℝ} {η₁ η₂ : Fin r → ℝ}
    {v : Fin n → Fin r → ℝ} {x : Fin n → ℝ} {C : Finset (Fin n)} (hC : ∀ i ∈ C, 0 < x i) :
    (∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i))) =
      ∑ i ∈ C,
        Real.log (1 -
          (lam *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) +
            (1 - lam) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) ^ 2) /
            (α + (1 - α) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂))) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [gmolRegSurvival_of_pos (v i) η₁ η₂ (hC i hi)]

/-- Exponential right-censored likelihood factorization into failure densities times censored
survivals for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, and `∀ i ∈ F, 0 < x i`. -/
theorem exp_gmolRegLogLikelihood_eq_prod {n r : ℕ} {α lam : ℝ} {η₁ η₂ : Fin r → ℝ}
    {v : Fin n → Fin r → ℝ} {x : Fin n → ℝ} {F C : Finset (Fin n)}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hF : ∀ i ∈ F, 0 < x i) :
    Real.exp (gmolRegLogLikelihood α lam η₁ η₂ v x F C) =
      (∏ i ∈ F, gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i)) *
        ∏ i ∈ C, gmolRegSurvival α lam (v i) η₁ η₂ (x i) := by
  rw [gmolRegLogLikelihood_eq_sum_log hα hlam hF, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦
      Real.exp_log
        (gmolPdf_pos hα hlam (gmolRegTau_pos (v i) η₂) (gmolRegBeta_pos (v i) η₁) (hF i hi))
  · exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (gmolRegSurvival_pos hα hlam (v i) η₁ η₂ _)

/-- Homogeneous-covariate reduction on the failure set: when `∀ i ∈ F, v i = v₀`, the first and
third sums in `gmolRegLogLikelihood` factor out `(F.card : ℝ) * log (τ₀ * β₀ ^ τ₀)` and
`-(τ₀ + 1) * ∑ i ∈ F, log (β₀ + x i)`. -/
theorem gmolRegLogLikelihood_of_const_cov {n r : ℕ} (α lam : ℝ) (η₁ η₂ v₀ : Fin r → ℝ)
    {v : Fin n → Fin r → ℝ} (x : Fin n → ℝ) {F : Finset (Fin n)} (C : Finset (Fin n))
    (hv : ∀ i ∈ F, v i = v₀) :
    gmolRegLogLikelihood α lam η₁ η₂ v x F C =
      (F.card : ℝ) * Real.log (gmolRegTau v₀ η₂ * gmolRegBeta v₀ η₁ ^ gmolRegTau v₀ η₂) +
        (∑ i ∈ F,
          Real.log ((1 - α) * (1 - lam) *
              (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
                gmolRegTau v₀ η₂) ^ 2 +
            2 * α * (1 - lam) *
              (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
                gmolRegTau v₀ η₂) +
            α * lam)) -
        (gmolRegTau v₀ η₂ + 1) * (∑ i ∈ F, Real.log (gmolRegBeta v₀ η₁ + x i)) -
        2 * (∑ i ∈ F,
          Real.log (α + (1 - α) *
            (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
              gmolRegTau v₀ η₂))) +
        ∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i)) := by
  rw [gmolRegLogLikelihood_def]
  have hs1 :
      (∑ i ∈ F, Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂)) =
        (F.card : ℝ) * Real.log (gmolRegTau v₀ η₂ * gmolRegBeta v₀ η₁ ^ gmolRegTau v₀ η₂) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi], Finset.sum_const, nsmul_eq_mul]
  have hs2 : (∑ i ∈ F,
        Real.log ((1 - α) * (1 - lam) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
              gmolRegTau (v i) η₂) ^ 2 +
          2 * α * (1 - lam) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
              gmolRegTau (v i) η₂) +
          α * lam)) =
      ∑ i ∈ F,
        Real.log ((1 - α) * (1 - lam) *
            (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
              gmolRegTau v₀ η₂) ^ 2 +
          2 * α * (1 - lam) *
            (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
              gmolRegTau v₀ η₂) +
          α * lam) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi]
  have hs3 : (∑ i ∈ F, (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i)) =
      (gmolRegTau v₀ η₂ + 1) * ∑ i ∈ F, Real.log (gmolRegBeta v₀ η₁ + x i) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi], ← Finset.mul_sum]
  have hs4 : (∑ i ∈ F,
        Real.log (α + (1 - α) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
            gmolRegTau (v i) η₂))) =
      ∑ i ∈ F,
        Real.log (α + (1 - α) *
          (1 - (gmolRegBeta v₀ η₁ * (gmolRegBeta v₀ η₁ + x i)⁻¹) ^
            gmolRegTau v₀ η₂)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi]
  rw [hs1, hs2, hs3, hs4]

/-- Uncensored homogeneous-covariate reduction: when `F = Finset.univ`, `C = ∅`, and `v` is
constant with value `v₀`, `gmolRegLogLikelihood` reduces identically to `gmolLogLikelihood`. -/
theorem gmolRegLogLikelihood_univ_empty_const {n r : ℕ} (α lam : ℝ) (η₁ η₂ v₀ : Fin r → ℝ)
    (x : Fin n → ℝ) :
    gmolRegLogLikelihood α lam η₁ η₂ (fun _ ↦ v₀) x Finset.univ ∅ =
      gmolLogLikelihood n α lam (gmolRegTau v₀ η₂) (gmolRegBeta v₀ η₁) x := by
  rw [gmolRegLogLikelihood_of_const_cov α lam η₁ η₂ v₀ x ∅ (fun _ _ ↦ rfl),
    Finset.card_univ, Fintype.card_fin, Finset.sum_empty, add_zero, gmolLogLikelihood_def]

/-- Heterogeneous-covariate counterexample for the unsummed outer index `i` in the printed
regression log-likelihood: on `n = 2, r = 1, α = 1, lam = 1, η₁ = ![0], η₂ = ![Real.log 2],
v 0 = ![0], v 1 = ![1], x = ![2, 2], F = Finset.univ, C = ∅`, substituting either `i = 0` or
`i = 1` into `(F.card : ℝ) * log (τ_i * β_i ^ τ_i) - (τ_i + 1) * ∑ j ∈ F, log (β_j + x_j)` strictly
disagrees with the true joint log-density `∑ j ∈ F, log (gmolPdf 1 1 τ_j β_j (x j))`. -/
theorem gmolRegLogLikelihood_heterogeneous_printed_ne :
    let η₁ : Fin 1 → ℝ := ![0]
    let η₂ : Fin 1 → ℝ := ![Real.log 2]
    let v : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
    let x : Fin 2 → ℝ := ![2, 2]
    let F : Finset (Fin 2) := Finset.univ
    let trueLL : ℝ :=
      ∑ j ∈ F, Real.log (gmolPdf 1 1 (gmolRegTau (v j) η₂) (gmolRegBeta (v j) η₁) (x j))
    let printedAt : Fin 2 → ℝ := fun i ↦
      (F.card : ℝ) * Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂) -
        (gmolRegTau (v i) η₂ + 1) * ∑ j ∈ F, Real.log (gmolRegBeta (v j) η₁ + x j)
    gmolRegLogLikelihood 1 1 η₁ η₂ v x F ∅ = trueLL ∧
      trueLL = Real.log (2 / 243) ∧
      printedAt 0 = Real.log (1 / 81) ∧
      printedAt 1 = Real.log (4 / 729) ∧
      printedAt 0 ≠ trueLL ∧
      printedAt 1 ≠ trueLL := by
  intro η₁ η₂ v x F trueLL printedAt
  have hβ0 : gmolRegBeta (v 0) η₁ = 1 := by
    rw [gmolRegBeta_def, Fin.sum_univ_one]
    simp [v, η₁]
  have hβ1 : gmolRegBeta (v 1) η₁ = 1 := by
    rw [gmolRegBeta_def, Fin.sum_univ_one]
    simp [v, η₁]
  have hτ0 : gmolRegTau (v 0) η₂ = 1 := by
    rw [gmolRegTau_def, Fin.sum_univ_one]
    simp [v, η₂]
  have hτ1 : gmolRegTau (v 1) η₂ = 2 := by
    rw [gmolRegTau_def, Fin.sum_univ_one]
    simp [v, η₂, Real.exp_log two_pos]
  have hx_pos : ∀ j ∈ F, 0 < x j := by
    intro j _
    fin_cases j <;> norm_num [x]
  have hreg_eq : gmolRegLogLikelihood 1 1 η₁ η₂ v x F ∅ = trueLL := by
    rw [gmolRegLogLikelihood_eq_sum_log ⟨zero_lt_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hx_pos,
      Finset.sum_empty, add_zero]
  have htrue : trueLL = Real.log (2 / 243) := by
    dsimp [trueLL, F]
    rw [Fin.sum_univ_two, hτ0, hβ0, hτ1, hβ1]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, gmolPdf_one_one,
      lomaxPdf_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hp1 : (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) / ((1 : ℝ) + 2) ^ ((1 : ℝ) + 1) = 1 / 9 := by
      norm_num
    have hp2 : (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) / ((1 : ℝ) + 2) ^ ((2 : ℝ) + 1) = 2 / 27 := by
      norm_num
    rw [hp1, hp2, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hsum_bx : (∑ j ∈ F, Real.log (gmolRegBeta (v j) η₁ + x j)) = 2 * Real.log 3 := by
    dsimp [F]
    rw [Fin.sum_univ_two, hβ0, hβ1]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hp0 : printedAt 0 = Real.log (1 / 81) := by
    dsimp [printedAt]
    rw [hτ0, hβ0, hsum_bx]
    have hcard : (F.card : ℝ) = 2 := by dsimp [F]; simp
    rw [hcard]
    have h81 : (1 / 81 : ℝ) = ((3 : ℝ) ^ 4)⁻¹ := by norm_num
    rw [h81, Real.log_inv, Real.log_pow]
    norm_num
    ring
  have hp1 : printedAt 1 = Real.log (4 / 729) := by
    dsimp [printedAt]
    rw [hτ1, hβ1, hsum_bx]
    have hcard : (F.card : ℝ) = 2 := by dsimp [F]; simp
    rw [hcard]
    have h4_729 : (4 / 729 : ℝ) = (2 : ℝ) ^ 2 / (3 : ℝ) ^ 6 := by norm_num
    rw [h4_729, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hne0 : printedAt 0 ≠ trueLL := by
    rw [hp0, htrue]
    intro heq
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 81))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2 / 243)) heq
    norm_num at hinj
  have hne1 : printedAt 1 ≠ trueLL := by
    rw [hp1, htrue]
    intro heq
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 4 / 729))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2 / 243)) heq
    norm_num at hinj
  exact ⟨hreg_eq, htrue, hp0, hp1, hne0, hne1⟩

/-- Counterexample for replacing `x i` by a single unindexed `x` in the fourth sum of the printed
regression log-likelihood: on the homogeneous uncensored sample `n = 2, r = 1, α = 1 / 2, lam = 1,
η₁ = ![0], η₂ = ![0], v = ![![0], ![0]], x = ![1, 2], F = Finset.univ, C = ∅`,
`gmolRegLogLikelihood` equals the joint log-density
`∑ i ∈ F, Real.log (gmolPdf (1 / 2) 1 (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))`,
whereas substituting either `x 0` or `x 1` for the unindexed `x` in the fourth sum yields a value
strictly unequal to `gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅`. -/
theorem gmolRegLogLikelihood_const_obs_fourth_term_ne :
    let η₁ : Fin 1 → ℝ := ![0]
    let η₂ : Fin 1 → ℝ := ![0]
    let v : Fin 2 → Fin 1 → ℝ := ![![0], ![0]]
    let x : Fin 2 → ℝ := ![1, 2]
    let F : Finset (Fin 2) := Finset.univ
    let trueLL : ℝ :=
      ∑ i ∈ F, Real.log (gmolPdf (1 / 2) 1 (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))
    let printedFourthConst : ℝ → ℝ := fun x₀ ↦
      (∑ i ∈ F, Real.log (gmolRegTau (v i) η₂ * gmolRegBeta (v i) η₁ ^ gmolRegTau (v i) η₂)) +
        (∑ i ∈ F,
          Real.log ((1 - 1 / 2) * (1 - 1) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) ^ 2 +
            2 * (1 / 2) * (1 - 1) *
              (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
                gmolRegTau (v i) η₂) +
            (1 / 2) * 1)) -
        (∑ i ∈ F, (gmolRegTau (v i) η₂ + 1) * Real.log (gmolRegBeta (v i) η₁ + x i)) -
        2 * ∑ i ∈ F,
          Real.log (1 / 2 + (1 - 1 / 2) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x₀)⁻¹) ^
              gmolRegTau (v i) η₂))
    gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅ = trueLL ∧
      printedFourthConst (x 0) ≠ gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅ ∧
      printedFourthConst (x 1) ≠ gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅ := by
  intro η₁ η₂ v x F trueLL printedFourthConst
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hx_pos : ∀ i ∈ F, 0 < x i := by
    intro i _
    fin_cases i <;> norm_num [x]
  have hreg_eq : gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅ = trueLL := by
    rw [gmolRegLogLikelihood_eq_sum_log hα hlam hx_pos, Finset.sum_empty, add_zero]
  have hβ : ∀ i : Fin 2, gmolRegBeta (v i) η₁ = 1 := by
    intro i
    rw [gmolRegBeta_def, Fin.sum_univ_one]
    fin_cases i <;> simp [v, η₁]
  have hτ : ∀ i : Fin 2, gmolRegTau (v i) η₂ = 1 := by
    intro i
    rw [gmolRegTau_def, Fin.sum_univ_one]
    fin_cases i <;> simp [v, η₂]
  have hdiff : ∀ x₀ : ℝ,
      printedFourthConst x₀ - gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅ =
        2 * (∑ i ∈ F,
          Real.log (1 / 2 + (1 - 1 / 2) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
              gmolRegTau (v i) η₂))) -
        2 * ∑ i ∈ F,
          Real.log (1 / 2 + (1 - 1 / 2) *
            (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x₀)⁻¹) ^
              gmolRegTau (v i) η₂)) := by
    intro x₀
    dsimp [printedFourthConst]
    rw [gmolRegLogLikelihood_def, Finset.sum_empty, add_zero]
    ring
  have hs_true : (∑ i ∈ F,
        Real.log (1 / 2 + (1 - 1 / 2) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x i)⁻¹) ^
            gmolRegTau (v i) η₂))) =
      Real.log (5 / 8) := by
    dsimp [F]
    rw [Fin.sum_univ_two, hβ 0, hτ 0, hβ 1, hτ 1]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
    have h0 : (1 / 2 : ℝ) + (1 - 1 / 2) * (1 - 1 * (1 + 1)⁻¹) = 3 / 4 := by norm_num
    have h1 : (1 / 2 : ℝ) + (1 - 1 / 2) * (1 - 1 * (1 + 2)⁻¹) = 5 / 6 := by norm_num
    rw [h0, h1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hs_c0 : (∑ i ∈ F,
        Real.log (1 / 2 + (1 - 1 / 2) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x 0)⁻¹) ^
            gmolRegTau (v i) η₂))) =
      Real.log (9 / 16) := by
    dsimp [F]
    rw [Fin.sum_univ_two, hβ 0, hτ 0, hβ 1, hτ 1]
    simp only [x, Matrix.cons_val_zero, Real.rpow_one]
    have h0 : (1 / 2 : ℝ) + (1 - 1 / 2) * (1 - 1 * (1 + 1)⁻¹) = 3 / 4 := by norm_num
    rw [h0, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hs_c1 : (∑ i ∈ F,
        Real.log (1 / 2 + (1 - 1 / 2) *
          (1 - (gmolRegBeta (v i) η₁ * (gmolRegBeta (v i) η₁ + x 1)⁻¹) ^
            gmolRegTau (v i) η₂))) =
      Real.log (25 / 36) := by
    dsimp [F]
    rw [Fin.sum_univ_two, hβ 0, hτ 0, hβ 1, hτ 1]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
    have h1 : (1 / 2 : ℝ) + (1 - 1 / 2) * (1 - 1 * (1 + 2)⁻¹) = 5 / 6 := by norm_num
    rw [h1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hreg_eq, ?_, ?_⟩
  · intro heq
    have hd := hdiff (x 0)
    rw [heq, sub_self, hs_true, hs_c0] at hd
    have hlog : Real.log (9 / 16) = Real.log (5 / 8) := by linarith
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 9 / 16))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 5 / 8)) hlog
    norm_num at hinj
  · intro heq
    have hd := hdiff (x 1)
    rw [heq, sub_self, hs_true, hs_c1] at hd
    have hlog : Real.log (25 / 36) = Real.log (5 / 8) := by linarith
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 25 / 36))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 5 / 8)) hlog
    norm_num at hinj

end CensoredRegression

/-! ### 3. Nested submodel likelihood-ratio hierarchy and Dunn–Smyth quantile residuals -/

section LikelihoodRatioAndQuantileResiduals

/-- Full GMOL regression parameter space `(0, 1] × [0, 1] × ℝ^r × ℝ^r` for tuples
`(α, lam, η₁, η₂)`. -/
def gmolRegParamSet (r : ℕ) : Set (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) :=
  {ζ | ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 ∈ Set.Icc 0 1}

/-- Definitional unfolding of `gmolRegParamSet`. -/
theorem gmolRegParamSet_def (r : ℕ) :
    gmolRegParamSet r = {ζ | ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 ∈ Set.Icc 0 1} := by
  rfl

/-- Membership characterization of `gmolRegParamSet`. -/
@[simp, grind =]
theorem mem_gmolRegParamSet {r : ℕ} {ζ : ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)} :
    ζ ∈ gmolRegParamSet r ↔ ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Marshall–Olkin Lomax (MOL) regression null parameter space (`lam = 1`, `α ∈ (0, 1]`). -/
def molRegParamSet (r : ℕ) : Set (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) :=
  {ζ | ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 = 1}

/-- Definitional unfolding of `molRegParamSet`. -/
theorem molRegParamSet_def (r : ℕ) :
    molRegParamSet r = {ζ | ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 = 1} := by
  rfl

/-- Membership characterization of `molRegParamSet`. -/
@[simp, grind =]
theorem mem_molRegParamSet {r : ℕ} {ζ : ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)} :
    ζ ∈ molRegParamSet r ↔ ζ.1 ∈ Set.Ioc 0 1 ∧ ζ.2.1 = 1 :=
  Iff.rfl

/-- Baseline Lomax regression null parameter space (`α = 1` and `lam = 1`). -/
def lomaxRegParamSet (r : ℕ) : Set (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) :=
  {ζ | ζ.1 = 1 ∧ ζ.2.1 = 1}

/-- Definitional unfolding of `lomaxRegParamSet`. -/
theorem lomaxRegParamSet_def (r : ℕ) :
    lomaxRegParamSet r = {ζ | ζ.1 = 1 ∧ ζ.2.1 = 1} := by
  rfl

/-- Membership characterization of `lomaxRegParamSet`. -/
@[simp, grind =]
theorem mem_lomaxRegParamSet {r : ℕ} {ζ : ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)} :
    ζ ∈ lomaxRegParamSet r ↔ ζ.1 = 1 ∧ ζ.2.1 = 1 :=
  Iff.rfl

/-- Nonemptiness of `lomaxRegParamSet r`. -/
theorem lomaxRegParamSet_nonempty (r : ℕ) : (lomaxRegParamSet r).Nonempty :=
  ⟨(1, 1, 0, 0), rfl, rfl⟩

/-- Nested inclusion `lomaxRegParamSet r ⊆ molRegParamSet r`. -/
theorem lomaxRegParamSet_subset_molRegParamSet (r : ℕ) :
    lomaxRegParamSet r ⊆ molRegParamSet r :=
  fun _ ⟨hα, hlam⟩ ↦ ⟨by rw [hα]; exact ⟨zero_lt_one, le_rfl⟩, hlam⟩

/-- Nested inclusion `molRegParamSet r ⊆ gmolRegParamSet r`. -/
theorem molRegParamSet_subset_gmolRegParamSet (r : ℕ) :
    molRegParamSet r ⊆ gmolRegParamSet r :=
  fun _ ⟨hα, hlam⟩ ↦ ⟨hα, by rw [hlam]; exact ⟨zero_le_one, le_rfl⟩⟩

/-- Transitive inclusion `lomaxRegParamSet r ⊆ gmolRegParamSet r`. -/
theorem lomaxRegParamSet_subset_gmolRegParamSet (r : ℕ) :
    lomaxRegParamSet r ⊆ gmolRegParamSet r :=
  (lomaxRegParamSet_subset_molRegParamSet r).trans (molRegParamSet_subset_gmolRegParamSet r)

/-- Strict nested inclusion `lomaxRegParamSet r ⊂ molRegParamSet r`. -/
theorem lomaxRegParamSet_ssubset_molRegParamSet (r : ℕ) :
    lomaxRegParamSet r ⊂ molRegParamSet r := by
  refine ⟨lomaxRegParamSet_subset_molRegParamSet r, fun hsub ↦ ?_⟩
  have hmem : ((1 / 2 : ℝ), (1 : ℝ), (0 : Fin r → ℝ), (0 : Fin r → ℝ)) ∈ molRegParamSet r :=
    ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hlom := (mem_lomaxRegParamSet.mp (hsub hmem)).1
  norm_num at hlom

/-- Strict nested inclusion `molRegParamSet r ⊂ gmolRegParamSet r`. -/
theorem molRegParamSet_ssubset_gmolRegParamSet (r : ℕ) :
    molRegParamSet r ⊂ gmolRegParamSet r := by
  refine ⟨molRegParamSet_subset_gmolRegParamSet r, fun hsub ↦ ?_⟩
  have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : Fin r → ℝ), (0 : Fin r → ℝ)) ∈ gmolRegParamSet r :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmol := (mem_molRegParamSet.mp (hsub hmem)).2
  norm_num at hmol

/-- Nonemptiness of `molRegParamSet r`. -/
theorem molRegParamSet_nonempty (r : ℕ) : (molRegParamSet r).Nonempty :=
  (lomaxRegParamSet_nonempty r).mono (lomaxRegParamSet_subset_molRegParamSet r)

/-- Nonemptiness of `gmolRegParamSet r`. -/
theorem gmolRegParamSet_nonempty (r : ℕ) : (gmolRegParamSet r).Nonempty :=
  (molRegParamSet_nonempty r).mono (molRegParamSet_subset_gmolRegParamSet r)

/-- Likelihood-ratio test statistic `2 * (sup_{GMOL} ℓ - sup_{MOL} ℓ)` for testing the MOL null
hypothesis `lam = 1` within the GMOL regression model. -/
def molLrStat (r : ℕ) (ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ) : ℝ :=
  2 * (sSup (ℓ '' gmolRegParamSet r) - sSup (ℓ '' molRegParamSet r))

/-- Definitional unfolding of `molLrStat`. -/
theorem molLrStat_def (r : ℕ) (ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ) :
    molLrStat r ℓ = 2 * (sSup (ℓ '' gmolRegParamSet r) - sSup (ℓ '' molRegParamSet r)) := by
  rfl

/-- Likelihood-ratio test statistic `2 * (sup_{GMOL} ℓ - sup_{Lomax} ℓ)` for testing the baseline
Lomax null hypothesis `α = 1 ∧ lam = 1` within the GMOL regression model. -/
def lomaxLrStat (r : ℕ) (ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ) : ℝ :=
  2 * (sSup (ℓ '' gmolRegParamSet r) - sSup (ℓ '' lomaxRegParamSet r))

/-- Definitional unfolding of `lomaxLrStat`. -/
theorem lomaxLrStat_def (r : ℕ) (ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ) :
    lomaxLrStat r ℓ = 2 * (sSup (ℓ '' gmolRegParamSet r) - sSup (ℓ '' lomaxRegParamSet r)) := by
  rfl

/-- Nonnegativity of the GMOL-versus-MOL likelihood-ratio statistic whenever
`ℓ '' gmolRegParamSet r` is bounded above. -/
theorem molLrStat_nonneg {r : ℕ} {ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ}
    (hbdd : BddAbove (ℓ '' gmolRegParamSet r)) :
    0 ≤ molLrStat r ℓ := by
  rw [molLrStat_def]
  have hle : sSup (ℓ '' molRegParamSet r) ≤ sSup (ℓ '' gmolRegParamSet r) :=
    csSup_le_csSup hbdd ((molRegParamSet_nonempty r).image ℓ)
      (Set.image_mono (molRegParamSet_subset_gmolRegParamSet r))
  linarith

/-- Dominance `molLrStat r ℓ ≤ lomaxLrStat r ℓ` of the Lomax likelihood-ratio statistic over the
MOL likelihood-ratio statistic whenever `ℓ '' gmolRegParamSet r` is bounded above. -/
theorem molLrStat_le_lomaxLrStat {r : ℕ} {ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ}
    (hbdd : BddAbove (ℓ '' gmolRegParamSet r)) :
    molLrStat r ℓ ≤ lomaxLrStat r ℓ := by
  rw [molLrStat_def, lomaxLrStat_def]
  have hbdd_mol : BddAbove (ℓ '' molRegParamSet r) :=
    hbdd.mono (Set.image_mono (molRegParamSet_subset_gmolRegParamSet r))
  have hle : sSup (ℓ '' lomaxRegParamSet r) ≤ sSup (ℓ '' molRegParamSet r) :=
    csSup_le_csSup hbdd_mol ((lomaxRegParamSet_nonempty r).image ℓ)
      (Set.image_mono (lomaxRegParamSet_subset_molRegParamSet r))
  linarith

/-- Nonnegativity of the GMOL-versus-Lomax likelihood-ratio statistic whenever
`ℓ '' gmolRegParamSet r` is bounded above. -/
theorem lomaxLrStat_nonneg {r : ℕ} {ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ}
    (hbdd : BddAbove (ℓ '' gmolRegParamSet r)) :
    0 ≤ lomaxLrStat r ℓ :=
  (molLrStat_nonneg hbdd).trans (molLrStat_le_lomaxLrStat hbdd)

/-- Uniform upper bound `BddAbove` on the image of `gmolRegParamSet r` under `gmolRegLogLikelihood`
for every right-censored sample whose observed failure times are strictly positive. -/
theorem bddAbove_image_gmolRegLogLikelihood {n r : ℕ} (v : Fin n → Fin r → ℝ) (x : Fin n → ℝ)
    {F : Finset (Fin n)} (C : Finset (Fin n)) (hF : ∀ i ∈ F, 0 < x i) :
    BddAbove ((fun ζ : ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ) ↦
      gmolRegLogLikelihood ζ.1 ζ.2.1 ζ.2.2.1 ζ.2.2.2 v x F C) '' gmolRegParamSet r) := by
  refine ⟨∑ i ∈ F, Real.log (4 / x i), ?_⟩
  rintro _ ⟨⟨α, lam, η₁, η₂⟩, ⟨hα, hlam⟩, rfl⟩
  dsimp only at hα hlam ⊢
  rw [gmolRegLogLikelihood_eq_sum_log hα hlam hF]
  have hF_le : (∑ i ∈ F,
        Real.log (gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))) ≤
      ∑ i ∈ F, Real.log (4 / x i) :=
    Finset.sum_le_sum fun i hi ↦
      Real.log_le_log
        (gmolPdf_pos hα hlam (gmolRegTau_pos (v i) η₂) (gmolRegBeta_pos (v i) η₁) (hF i hi))
        (gmolPdf_le_four_div hα hlam (gmolRegTau_pos (v i) η₂)
          (gmolRegBeta_pos (v i) η₁) (hF i hi))
  have hC_nonpos : (∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i))) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      Real.log_nonpos (gmolRegSurvival_pos hα hlam (v i) η₁ η₂ (x i)).le
        (gmolRegSurvival_le_one hα hlam (v i) η₁ η₂ (x i))
  linarith

/-- Unconditional likelihood-ratio nonnegativity and Lomax-over-MOL dominance for
`gmolRegLogLikelihood` on any right-censored dataset with strictly positive observed failure times.
-/
theorem gmolReg_lr_hierarchy {n r : ℕ} (v : Fin n → Fin r → ℝ) (x : Fin n → ℝ)
    {F : Finset (Fin n)} (C : Finset (Fin n)) (hF : ∀ i ∈ F, 0 < x i) :
    let ℓ : (ℝ × ℝ × (Fin r → ℝ) × (Fin r → ℝ)) → ℝ :=
      fun ζ ↦ gmolRegLogLikelihood ζ.1 ζ.2.1 ζ.2.2.1 ζ.2.2.2 v x F C
    0 ≤ molLrStat r ℓ ∧ molLrStat r ℓ ≤ lomaxLrStat r ℓ ∧ 0 ≤ lomaxLrStat r ℓ := by
  intro ℓ
  have hbdd : BddAbove (ℓ '' gmolRegParamSet r) :=
    bddAbove_image_gmolRegLogLikelihood v x C hF
  exact ⟨molLrStat_nonneg hbdd, molLrStat_le_lomaxLrStat hbdd, lomaxLrStat_nonneg hbdd⟩

/-- Dunn–Smyth quantile residual `Φ⁻¹(F_{GMOL}(x; α, lam, τ, β))` transforming a GMOL observation
`x` through `gmolCdf` and the standard normal quantile `ProbabilityTheory.stdNormalQuantile`. -/
def gmolQuantileResidual (α lam τ β x : ℝ) : ℝ :=
  ProbabilityTheory.stdNormalQuantile (gmolCdf α lam τ β x)

/-- Definitional unfolding of `gmolQuantileResidual`. -/
theorem gmolQuantileResidual_def (α lam τ β x : ℝ) :
    gmolQuantileResidual α lam τ β x =
      ProbabilityTheory.stdNormalQuantile (gmolCdf α lam τ β x) := by
  rfl

/-- Explicit rational GMO-Lomax form of `gmolQuantileResidual` on `(0, ∞)`. -/
@[simp, grind =]
theorem gmolQuantileResidual_of_pos {α lam τ β x : ℝ} (hx : 0 < x) :
    gmolQuantileResidual α lam τ β x =
      ProbabilityTheory.stdNormalQuantile
        ((lam * (1 - (β * (β + x)⁻¹) ^ τ) +
          (1 - lam) * (1 - (β * (β + x)⁻¹) ^ τ) ^ 2) /
          (α + (1 - α) * (1 - (β * (β + x)⁻¹) ^ τ))) := by
  rw [gmolQuantileResidual_def, gmolCdf_of_pos hx]

/-- Regression specialization of `gmolQuantileResidual` at `τ = gmolRegTau v η₂` and
`β = gmolRegBeta v η₁` for `x > 0`. -/
theorem gmolQuantileResidual_reg_of_pos {r : ℕ} {α lam : ℝ} (v η₁ η₂ : Fin r → ℝ)
    {x : ℝ} (hx : 0 < x) :
    gmolQuantileResidual α lam (gmolRegTau v η₂) (gmolRegBeta v η₁) x =
      ProbabilityTheory.stdNormalQuantile
        ((lam * (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) +
          (1 - lam) *
            (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂) ^ 2) /
          (α + (1 - α) *
            (1 - (gmolRegBeta v η₁ * (gmolRegBeta v η₁ + x)⁻¹) ^ gmolRegTau v η₂))) :=
  gmolQuantileResidual_of_pos hx

/-- Borel measurability of `gmolQuantileResidual α lam τ β` for `α ∈ (0, 1]`, `τ > 0`, and `β > 0`.
-/
theorem measurable_gmolQuantileResidual {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) :
    Measurable (gmolQuantileResidual α lam τ β) := by
  have hcomp : gmolQuantileResidual α lam τ β =
      (ProbabilityTheory.gaussianReal 0 1).quantile ∘ gmolCdf α lam τ β := by
    ext x
    rw [gmolQuantileResidual_def, Function.comp_apply,
      ProbabilityTheory.stdNormalQuantile_eq_quantile]
  rw [hcomp]
  exact (Measure.measurable_quantile _).comp (continuous_gmolCdf hα hτ hβ).measurable

/-- Standard-normal CDF inversion of `gmolQuantileResidual` on `(0, ∞)` for valid GMOL parameters:
`cdf (gaussianReal 0 1) (gmolQuantileResidual α lam τ β x) = gmolCdf α lam τ β x`. -/
theorem cdf_gaussianReal_gmolQuantileResidual {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (gmolQuantileResidual α lam τ β x) =
      gmolCdf α lam τ β x := by
  have hmem := gmolCdf_mem_Ioo hα hlam hτ hβ hx
  rw [gmolQuantileResidual_def]
  exact ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hmem.1 hmem.2

/-- Strict monotonicity of `gmolQuantileResidual α lam τ β` on `(0, ∞)` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem strictMonoOn_gmolQuantileResidual_Ioi {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    StrictMonoOn (gmolQuantileResidual α lam τ β) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [gmolQuantileResidual_def, gmolQuantileResidual_def]
  exact ProbabilityTheory.strictMonoOn_stdNormalQuantile
    (gmolCdf_mem_Ioo hα hlam hτ hβ hx)
    (gmolCdf_mem_Ioo hα hlam hτ hβ hy)
    (strictMonoOn_gmolCdf_Ici hα hlam hτ hβ (Set.Ioi_subset_Ici_self hx)
      (Set.Ioi_subset_Ici_self hy) hxy)

/-- Exact standard-normal law of Dunn–Smyth quantile residuals: pushing `gmolMeasure α lam τ β`
forward along `gmolQuantileResidual α lam τ β` yields `ProbabilityTheory.gaussianReal 0 1`. -/
theorem map_gmolQuantileResidual_gmolMeasure {α lam τ β : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    (gmolMeasure α lam τ β).map (gmolQuantileResidual α lam τ β) =
      ProbabilityTheory.gaussianReal 0 1 := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  have hq_meas : Measurable (ProbabilityTheory.gaussianReal 0 1).quantile :=
    Measure.measurable_quantile _
  have hcdf_meas : Measurable (ProbabilityTheory.cdf (gmolMeasure α lam τ β)) :=
    (ProbabilityTheory.cdf (gmolMeasure α lam τ β)).mono.measurable
  have hcomp : gmolQuantileResidual α lam τ β =
      (ProbabilityTheory.gaussianReal 0 1).quantile ∘
        ProbabilityTheory.cdf (gmolMeasure α lam τ β) := by
    ext x
    rw [gmolQuantileResidual_def, Function.comp_apply,
      ProbabilityTheory.stdNormalQuantile_eq_quantile, cdf_gmolMeasure_apply hα hlam hτ hβ]
  rw [hcomp, ← Measure.map_map hq_meas hcdf_meas,
    Measure.cdf_map_eq_volume_restrict (gmolMeasure α lam τ β),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo (ProbabilityTheory.gaussianReal 0 1)]

/-- Random-variable form of Dunn–Smyth quantile residual normality: if `X` has law
`gmolMeasure α lam τ β` under `P`, then `ω ↦ gmolQuantileResidual α lam τ β (X ω)` has standard
normal law `ProbabilityTheory.gaussianReal 0 1` under `P`. -/
theorem hasLaw_gmolQuantileResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) {X : Ω → ℝ}
    (hX : HasLaw X (gmolMeasure α lam τ β) P) :
    HasLaw (fun ω ↦ gmolQuantileResidual α lam τ β (X ω))
      (ProbabilityTheory.gaussianReal 0 1) P := by
  have hg : Measurable (gmolQuantileResidual α lam τ β) :=
    measurable_gmolQuantileResidual hα hτ hβ
  refine ⟨hg.comp_aemeasurable hX.aemeasurable, ?_⟩
  change P.map (gmolQuantileResidual α lam τ β ∘ X) = ProbabilityTheory.gaussianReal 0 1
  rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable, hX.map_eq,
    map_gmolQuantileResidual_gmolMeasure hα hlam hτ hβ]

/-- Regression random-variable corollary: for covariates `v` and link vectors `η₁, η₂`, if `X` has
law `gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)` under `P`, then its regression
quantile residual follows `ProbabilityTheory.gaussianReal 0 1`. -/
theorem hasLaw_gmolRegQuantileResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (v η₁ η₂ : Fin r → ℝ) {X : Ω → ℝ}
    (hX : HasLaw X (gmolMeasure α lam (gmolRegTau v η₂) (gmolRegBeta v η₁)) P) :
    HasLaw
      (fun ω ↦ gmolQuantileResidual α lam (gmolRegTau v η₂) (gmolRegBeta v η₁) (X ω))
      (ProbabilityTheory.gaussianReal 0 1) P :=
  hasLaw_gmolQuantileResidual hα hlam (gmolRegTau_pos v η₂) (gmolRegBeta_pos v η₁) hX

/-- Joint intended-domain non-vacuity witness at the interior simulation regression parameter vector
`(α, lam, η₁, η₂) = (1 / 2, 3 / 10, ![3 / 5, 4 / 5], ![1 / 5, 2 / 5])` (`α ≠ 1`, `lam ∉ {0, 1}`) on
a heterogeneous two-observation mixed uncensored/right-censored sample (`X = ![1, 3]`,
`C_t = ![2, 2]`): simultaneously witnesses strict membership outside `molRegParamSet 2`, nonempty
disjoint failure and censoring sets, exact censored regression log-likelihood decomposition,
`BddAbove` and likelihood-ratio dominance, and exact standard-normal quantile residual pushforwards
for every observation's covariate profile. -/
theorem gmol_regression_nonvacuity :
    let α : ℝ := 1 / 2
    let lam : ℝ := 3 / 10
    let η₁ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let η₂ : Fin 2 → ℝ := ![1 / 5, 2 / 5]
    let v : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 4], ![1, 3 / 4]]
    let X : Fin 2 → ℝ := ![1, 3]
    let C_t : Fin 2 → ℝ := ![2, 2]
    let x : Fin 2 → ℝ := ProbabilityTheory.censoredTime X C_t
    let F : Finset (Fin 2) := gmolFailureSet X C_t
    let C : Finset (Fin 2) := gmolCensoredSet X C_t
    let ℓ : (ℝ × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
      fun ζ ↦ gmolRegLogLikelihood ζ.1 ζ.2.1 ζ.2.2.1 ζ.2.2.2 v x F C
    (α, lam, η₁, η₂) ∈ gmolRegParamSet 2 ∧
      (α, lam, η₁, η₂) ∉ molRegParamSet 2 ∧
      F.Nonempty ∧
      C.Nonempty ∧
      Disjoint F C ∧
      F ∪ C = Finset.univ ∧
      gmolRegLogLikelihood α lam η₁ η₂ v x F C =
        (∑ i ∈ F, Real.log (gmolPdf α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))) +
          ∑ i ∈ C, Real.log (gmolRegSurvival α lam (v i) η₁ η₂ (x i)) ∧
      BddAbove (ℓ '' gmolRegParamSet 2) ∧
      0 ≤ molLrStat 2 ℓ ∧
      molLrStat 2 ℓ ≤ lomaxLrStat 2 ℓ ∧
      ∀ i : Fin 2,
        (gmolMeasure α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁)).map
            (gmolQuantileResidual α lam (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁)) =
          ProbabilityTheory.gaussianReal 0 1 := by
  intro α lam η₁ η₂ v X C_t x F C ℓ
  have hα : α ∈ Set.Ioc 0 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hlam : lam ∈ Set.Icc 0 1 := ⟨by norm_num [lam], by norm_num [lam]⟩
  have hnot_mol : (α, lam, η₁, η₂) ∉ molRegParamSet 2 := by
    rw [mem_molRegParamSet]
    rintro ⟨_, hlam1⟩
    norm_num [lam] at hlam1
  have h0F : (0 : Fin 2) ∈ F := by
    rw [mem_gmolFailureSet]
    norm_num [X, C_t]
  have h1C : (1 : Fin 2) ∈ C := by
    rw [mem_gmolCensoredSet]
    norm_num [X, C_t]
  have hxF : ∀ i ∈ F, 0 < x i := by
    intro i _
    dsimp [x]
    rw [ProbabilityTheory.censoredTime_apply]
    fin_cases i <;> norm_num [X, C_t]
  have hbdd : BddAbove (ℓ '' gmolRegParamSet 2) :=
    bddAbove_image_gmolRegLogLikelihood v x C hxF
  refine ⟨⟨hα, hlam⟩, hnot_mol, ⟨0, h0F⟩, ⟨1, h1C⟩,
    disjoint_gmolFailureSet_gmolCensoredSet X C_t,
    gmolFailureSet_union_gmolCensoredSet X C_t,
    gmolRegLogLikelihood_eq_sum_log hα hlam hxF,
    hbdd, molLrStat_nonneg hbdd, molLrStat_le_lomaxLrStat hbdd,
    fun i ↦ map_gmolQuantileResidual_gmolMeasure hα hlam
      (gmolRegTau_pos (v i) η₂) (gmolRegBeta_pos (v i) η₁)⟩

end LikelihoodRatioAndQuantileResiduals

end Papers.arxiv_2510_13605
