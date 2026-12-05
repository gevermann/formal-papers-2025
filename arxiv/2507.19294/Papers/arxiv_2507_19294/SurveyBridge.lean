module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastiaan J. Braams,
   "A Better Linear Unbiased Estimator for Averages over Discrete Structures",
   arXiv:2507.19294 (v1), https://arxiv.org/abs/2507.19294v1 (arXiv math.ST, 2025-07-25).
   Original paper copyright (c) 2025 Bastiaan J. Braams, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.DesignCovariance
public import Papers.arxiv_2507_19294.Moments

import PaperLib.Statistics.Dependence.Correlation

/-!
# Canonical Survey-Sampling Bridge, General Observable Variances, and Lomax Test Distribution

This module connects the discrete multinomial estimators of Bastiaan J. Braams, *A Better Linear
Unbiased Estimator for Averages over Discrete Structures* (`arXiv:2507.19294v1`,
`main.tex`) to the canonical finite-population survey-sampling API
in `PaperLib.Statistics.SurveySampling`, establishes general quadratic-form variance identities
and large-sample zero-variance limits for arbitrary observables $f : D \to \mathbb{R}$, and
formalizes the Lomax (Pareto Type II) finite-difference mass construction used in the numerical
experiments (`main.tex`, line 281).

## Main declarations

- `Papers.arxiv_2507_19294.inclusionProb_eq_surveySampling`,
  `Papers.arxiv_2507_19294.secondOrderInclusionProb_eq_surveySampling`,
  `Papers.arxiv_2507_19294.htEstimator_eq_surveySampling`: identification of Braams's first- and
  second-order inclusion probabilities and Horvitz--Thompson estimator with
  `ProbabilityTheory.inclusionProb`, `ProbabilityTheory.secondOrderInclusionProb`, and
  `ProbabilityTheory.horvitzThompsonEst` under `samplingLaw hp hZ N` and design `sampledSet`.
- `Papers.arxiv_2507_19294.variance_blueEstimator_eq`,
  `Papers.arxiv_2507_19294.variance_htEstimator_eq`: exact quadratic-form variance formulas
  $\mathrm{Var}(\hat f) = \sum_{i, j \in D} f(i) \Sigma_{ij} f(j)$ for general observables.
- `Papers.arxiv_2507_19294.tendsto_htCovEntry_diag_atTop`,
  `Papers.arxiv_2507_19294.tendsto_variance_htEstimator_atTop`,
  `Papers.arxiv_2507_19294.variance_htEstimator_eq_zero_of_singleton_support`: large-$N$
  exponential convergence of diagonal covariances and full observable variance to $0$, and exact
  zero variance on singleton-supported weights.
- `Papers.arxiv_2507_19294.lomaxCdf`, `Papers.arxiv_2507_19294.lomaxBinMass`,
  `Papers.arxiv_2507_19294.sum_lomaxBinMass`, `Papers.arxiv_2507_19294.lomaxBinMass_pos`:
  Lomax cumulative distribution $1 - (1 + x/a)^{-b}$, telescoping finite-difference bin masses
  $p(i) = F(i + 1) - F(i)$, and strict positivity for $a, b > 0$.
- `Papers.arxiv_2507_19294.exists_sampling_moment_witness`: unconditional non-degenerate witness
  on `Fin 3` (`N = 3`, `p = ![2, 1, 1]`, `f = ![1, -1, 0]`) demonstrating strict diagonal and
  full-observable variance reduction of the proposed estimator over BLUE.

## Source correspondence

- Inclusion-probability & Horvitz--Thompson formulation (`main.tex`,
  lines 98–116 & 234–249): `inclusionProb_eq_surveySampling`,
  `secondOrderInclusionProb_eq_surveySampling`, `htEstimator_eq_surveySampling`.
- Quadratic variance forms, large-$N$ variance decay, and degenerate support (`main.tex`,
  lines 221–226 & 251–273): `variance_blueEstimator_eq`, `variance_htEstimator_eq`,
  `tendsto_htCovEntry_diag_atTop`, `tendsto_variance_htEstimator_atTop`,
  `variance_htEstimator_eq_zero_of_singleton_support`.
- Lomax / Pareto Type II finite-difference tail distribution (`main.tex`, line 281):
  `lomaxCdf`, `lomaxBinMass`, `sum_lomaxBinMass`, `lomaxBinMass_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2507_19294

section CanonicalSurveyBridge

variable {D : Type*} [Fintype D]

/-- First-order inclusion probability `inclusionProb p (totalMass p) N i` agrees with the canonical
`ProbabilityTheory.inclusionProb` of the design `sampledSet` under `samplingLaw hp hZ N`. -/
theorem inclusionProb_eq_surveySampling {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) (i : D) :
    inclusionProb p (totalMass p) N i =
      ProbabilityTheory.inclusionProb (samplingLaw hp hZ N) sampledSet i := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  rw [ProbabilityTheory.inclusionProb_def,
    ← integral_indicator_one (MeasurableSet.of_discrete (s := {c : D → ℕ | i ∈ sampledSet c})),
    ← integral_ind_one_le_count hp hZ N i]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  by_cases hci : 1 ≤ c i
  · simp [hci]
  · simp [hci]

/-- Closed-form second-order inclusion probability
$\mathbb{P}(i \in S(c) \wedge j \in S(c))$ under `samplingLaw hp hZ N` and design `sampledSet`. -/
theorem secondOrderInclusionProb_eq_surveySampling {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (N : ℕ) (i j : D) :
    ProbabilityTheory.secondOrderInclusionProb (samplingLaw hp hZ N) sampledSet i j =
      1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
        Set.indicator {i} (fun _ ↦ (1 - p i / totalMass p) ^ N) j +
        Set.indicator ({i}ᶜ) (fun _ ↦ (1 - p i / totalMass p - p j / totalMass p) ^ N) j := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  rw [ProbabilityTheory.secondOrderInclusionProb_apply,
    ← integral_indicator_one
      (MeasurableSet.of_discrete (s := {c : D → ℕ | i ∈ sampledSet c ∧ j ∈ sampledSet c})),
    ← integral_ind_one_le_count_and_one_le_count hp hZ N i j]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  by_cases hcij : 1 ≤ c i ∧ 1 ≤ c j
  · simp [hcij]
  · simp [hcij]

/-- Identification of Braams's estimator `htEstimator p (totalMass p) N c f` with the canonical
`ProbabilityTheory.horvitzThompsonEst` for target vector `i ↦ (p i / totalMass p) * f i`. -/
theorem htEstimator_eq_surveySampling {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) (c : D → ℕ) (f : D → ℝ) :
    htEstimator p (totalMass p) N c f =
      ProbabilityTheory.horvitzThompsonEst (samplingLaw hp hZ N) sampledSet
        (fun i ↦ (p i / totalMass p) * f i) c := by
  rw [htEstimator_eq_sum_sampledSet, ProbabilityTheory.horvitzThompsonEst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inclusionProb_eq_surveySampling hp hZ N i]
  ring

end CanonicalSurveyBridge

section DiagonalLimit

variable {D : Type*}

/-- Every diagonal covariance entry `htCovEntry p Z N i i` converges to `0` as `N → ∞` whenever
`0 < Z` and `0 ≤ p i ≤ Z`. -/
theorem tendsto_htCovEntry_diag_atTop {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) (i : D)
    (hp0 : 0 ≤ p i) (hpZ : p i ≤ Z) :
    Tendsto (fun N : ℕ ↦ htCovEntry p Z N i i) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hp0 with hpi0 | hpi_pos
  · have hzero : (fun N : ℕ ↦ htCovEntry p Z N i i) = fun _ ↦ 0 := by
      ext N; simp [htCovEntry_diag, ← hpi0]
    rw [hzero]
    exact tendsto_const_nhds
  · rcases eq_or_lt_of_le hpZ with rfl | hpi_lt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [htCovEntry_diag_eq hZ hN hpi_pos le_rfl, div_self hZ.ne', sub_self,
        zero_pow (by omega), mul_zero, zero_div]
    · let π : ℝ := p i / Z
      have hπ0 : 0 < π := div_pos hpi_pos hZ
      have hπ1 : π < 1 := (div_lt_one hZ).mpr hpi_lt
      have h1π_nonneg : 0 ≤ 1 - π := sub_nonneg.mpr hπ1.le
      have h1π_lt : 1 - π < 1 := sub_lt_self 1 hπ0
      have hexp_lt : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hπ0)
      have h_upper_tendsto : Tendsto (fun N : ℕ ↦ π * Real.exp (-((N : ℝ) * π))) atTop (𝓝 0) := by
        have hrew : (fun N : ℕ ↦ π * Real.exp (-((N : ℝ) * π))) =
            fun N : ℕ ↦ π * (Real.exp (-π)) ^ N := by
          ext N
          congr 1
          rw [← Real.exp_nat_mul]
          ring_nf
        rw [hrew, ← mul_zero π]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hexp_lt).const_mul π
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        rw [htCovEntry_diag_eq hZ hN hpi_pos hpZ]
        have hq_pos : 0 < 1 - (1 - π) ^ N := inclusionProb_pos hZ hN hpi_pos hpZ
        exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h1π_nonneg N)) hq_pos.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hle1 := htCovEntry_diag_le_exp_bound hZ hN hpi_pos hpi_lt
        have hpow_le : (1 - π) ^ N ≤ 1 - π := pow_le_of_le_one h1π_nonneg h1π_lt.le (by omega)
        have hq_ge : π ≤ 1 - (1 - π) ^ N := by linarith
        have hdiv_le : π ^ 2 / (1 - (1 - π) ^ N) ≤ π := by
          rw [div_le_iff₀ (lt_of_lt_of_le hπ0 hq_ge)]
          calc π ^ 2 = π * π := sq π
            _ ≤ π * (1 - (1 - π) ^ N) := mul_le_mul_of_nonneg_left hq_ge hπ0.le
        exact hle1.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_nonneg _))

end DiagonalLimit

section ObservableVariance

variable {D : Type*} [Fintype D]

/-- Exact quadratic-form variance of the classical BLUE estimator for an arbitrary observable
`f : D → ℝ` when `1 ≤ N`. -/
theorem variance_blueEstimator_eq {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (f : D → ℝ) :
    Var[fun c : D → ℕ ↦ blueEstimator N c f; samplingLaw hp hZ N] =
      ∑ i : D, ∑ j : D, f i * blueCovEntry p (totalMass p) N i j * f j := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hrew : (fun c : D → ℕ ↦ blueEstimator N c f) =
      fun c : D → ℕ ↦ ∑ i : D, f i * ((c i : ℝ) / (N : ℝ)) := by
    ext c
    rw [blueEstimator_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, ← covariance_self (memLp_two_samplingLaw hp hZ N _).aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ memLp_two_samplingLaw hp hZ N _)
      (fun j ↦ memLp_two_samplingLaw hp hZ N _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    cov_count_div_samplingLaw hp hZ hN i j]
  ring

/-- Exact quadratic-form variance of the proposed Horvitz--Thompson estimator for an arbitrary
observable `f : D → ℝ` when `1 ≤ N`. -/
theorem variance_htEstimator_eq {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (f : D → ℝ) :
    Var[fun c : D → ℕ ↦ htEstimator p (totalMass p) N c f; samplingLaw hp hZ N] =
      ∑ i : D, ∑ j : D, f i * htCovEntry p (totalMass p) N i j * f j := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hrew : (fun c : D → ℕ ↦ htEstimator p (totalMass p) N c f) =
      fun c : D → ℕ ↦ ∑ i : D, f i * (htWeight p (totalMass p) N c i / totalMass p) := by
    ext c
    rw [htEstimator_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, ← covariance_self (memLp_two_samplingLaw hp hZ N _).aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ memLp_two_samplingLaw hp hZ N _)
      (fun j ↦ memLp_two_samplingLaw hp hZ N _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    cov_htWeight_div_samplingLaw hp hZ hN i j]
  ring

private lemma abs_htCovEntry_le_sqrt_mul {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) {N : ℕ} (hN : 1 ≤ N) (i j : D) :
    |htCovEntry p (totalMass p) N i j| ≤
      √(htCovEntry p (totalMass p) N i i) * √(htCovEntry p (totalMass p) N j j) := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  let X : D → (D → ℕ) → ℝ := fun r c ↦ htWeight p (totalMass p) N c r / totalMass p
  have hcov_ij : htCovEntry p (totalMass p) N i j = cov[X i, X j; samplingLaw hp hZ N] :=
    (cov_htWeight_div_samplingLaw hp hZ hN i j).symm
  have hvar_i : htCovEntry p (totalMass p) N i i = Var[X i; samplingLaw hp hZ N] := by
    rw [← cov_htWeight_div_samplingLaw hp hZ hN i i,
      covariance_self (memLp_two_samplingLaw hp hZ N _).aemeasurable]
  have hvar_j : htCovEntry p (totalMass p) N j j = Var[X j; samplingLaw hp hZ N] := by
    rw [← cov_htWeight_div_samplingLaw hp hZ hN j j,
      covariance_self (memLp_two_samplingLaw hp hZ N _).aemeasurable]
  rw [hcov_ij, hvar_i, hvar_j]
  exact ProbabilityTheory.abs_covariance_le_sqrt_variance_mul
    (memLp_two_samplingLaw hp hZ N _) (memLp_two_samplingLaw hp hZ N _)

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, g i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun N : ℕ ↦ ∑ i ∈ insert a s, g i N) =
        fun N : ℕ ↦ g a N + ∑ i ∈ s, g i N := by
      ext N; exact Finset.sum_insert ha
    rw [hrew, ← zero_add (0 : ℝ)]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- For every observable `f : D → ℝ`, the variance of the proposed Horvitz--Thompson estimator
converges to `0` as `N → ∞`. -/
theorem tendsto_variance_htEstimator_atTop {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (f : D → ℝ) :
    Tendsto
      (fun N : ℕ ↦ Var[fun c : D → ℕ ↦ htEstimator p (totalMass p) N c f; samplingLaw hp hZ N])
      atTop (𝓝 0) := by
  have hdiag_sqrt : ∀ i : D,
      Tendsto (fun N : ℕ ↦ √(htCovEntry p (totalMass p) N i i)) atTop (𝓝 0) := fun i ↦ by
    have hpi_le : p i ≤ totalMass p :=
      totalMass_def p ▸ Finset.single_le_sum (fun r _ ↦ hp r) (Finset.mem_univ i)
    have hcomp : Tendsto ((fun x : ℝ ↦ √x) ∘ fun N : ℕ ↦ htCovEntry p (totalMass p) N i i)
        atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_htCovEntry_diag_atTop hZ i (hp i) hpi_le)
    simpa [Function.comp_def, Real.sqrt_zero] using hcomp
  have h_upper_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ i : D, ∑ j : D,
        |f i| * (√(htCovEntry p (totalMass p) N i i) * √(htCovEntry p (totalMass p) N j j)) *
          |f j|) atTop (𝓝 0) := by
    refine tendsto_sum_atTop_zero Finset.univ _ fun i _ ↦ ?_
    refine tendsto_sum_atTop_zero Finset.univ _ fun j _ ↦ ?_
    have hprod := (hdiag_sqrt i).mul (hdiag_sqrt j)
    rw [zero_mul] at hprod
    simpa using (hprod.const_mul |f i|).mul_const |f j|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N _
    exact variance_nonneg _ _
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [variance_htEstimator_eq hp hZ hN f]
    calc ∑ i : D, ∑ j : D, f i * htCovEntry p (totalMass p) N i j * f j
        ≤ |∑ i : D, ∑ j : D, f i * htCovEntry p (totalMass p) N i j * f j| := le_abs_self _
      _ ≤ ∑ i : D, |∑ j : D, f i * htCovEntry p (totalMass p) N i j * f j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : D, ∑ j : D, |f i * htCovEntry p (totalMass p) N i j * f j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : D, ∑ j : D,
            |f i| * (√(htCovEntry p (totalMass p) N i i) * √(htCovEntry p (totalMass p) N j j)) *
              |f j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (abs_htCovEntry_le_sqrt_mul hp hZ hN i j) (abs_nonneg _)

/-- When all probability mass is concentrated at a single point `i₀` (`p i = 0` for `i ≠ i₀` and
`0 < p i₀`), the Horvitz--Thompson estimator has variance `0` for every `1 ≤ N` and `f : D → ℝ`. -/
theorem variance_htEstimator_eq_zero_of_singleton_support {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) {N : ℕ} (hN : 1 ≤ N) {i₀ : D} (hsupp : ∀ i, i ≠ i₀ → p i = 0)
    (hpi0 : 0 < p i₀) (f : D → ℝ) :
    Var[fun c : D → ℕ ↦ htEstimator p (totalMass p) N c f; samplingLaw hp hZ N] = 0 := by
  have hZ_eq : totalMass p = p i₀ := by
    rw [totalMass_def]
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ hsupp i hi) (fun h ↦ absurd (Finset.mem_univ i₀) h)
  rw [variance_htEstimator_eq hp hZ hN f]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hcov_zero : htCovEntry p (totalMass p) N i j = 0 := by
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = i
      · subst hj
        rw [htCovEntry_diag_eq hZ hN hpi0 (hZ_eq ▸ le_rfl), hZ_eq, div_self hpi0.ne', sub_self,
          zero_pow (by omega), mul_zero, zero_div]
      · rw [htCovEntry_of_ne p (totalMass p) N (Ne.symm hj), hsupp j hj]
        simp
    · by_cases hj : i = j
      · subst hj
        rw [htCovEntry_diag, hsupp i hi]
        simp
      · rw [htCovEntry_of_ne p (totalMass p) N hj, hsupp i hi]
        simp
  rw [hcov_zero, mul_zero, zero_mul]

end ObservableVariance

section LomaxAndWitness

/-- Lomax (Pareto Type II) cumulative distribution function $F(x) = 1 - (1 + x / a)^{-b}$ for
$x \ge 0$ (`main.tex`, line 281). -/
def lomaxCdf (a b x : ℝ) : ℝ :=
  1 - (1 + x / a) ^ (-b)

/-- Definitional expansion of `lomaxCdf`. -/
theorem lomaxCdf_def (a b x : ℝ) : lomaxCdf a b x = 1 - (1 + x / a) ^ (-b) := rfl

/-- Evaluation of `lomaxCdf` at `x = 0`. -/
@[simp, grind =]
theorem lomaxCdf_zero (a b : ℝ) : lomaxCdf a b 0 = 0 := by
  simp [lomaxCdf_def]

/-- Finite-difference bin probability mass $p(i) = F(i + 1) - F(i)$ derived from the Lomax
cumulative distribution (`main.tex`, line 281). -/
def lomaxBinMass (a b : ℝ) (i : ℕ) : ℝ :=
  lomaxCdf a b (i + 1) - lomaxCdf a b i

/-- Definitional expansion of `lomaxBinMass`. -/
theorem lomaxBinMass_def (a b : ℝ) (i : ℕ) :
    lomaxBinMass a b i = lomaxCdf a b (i + 1) - lomaxCdf a b i := rfl

/-- Telescoping finite sum of `lomaxBinMass` over `Finset.range K`:
$\sum_{i=0}^{K-1} p(i) = 1 - (1 + K / a)^{-b}$. -/
theorem sum_lomaxBinMass (a b : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, lomaxBinMass a b i = 1 - (1 + (K : ℝ) / a) ^ (-b) := by
  have hterm : ∀ i : ℕ,
      lomaxBinMass a b i = lomaxCdf a b ((i + 1 : ℕ) : ℝ) - lomaxCdf a b (i : ℝ) := fun i ↦ by
    simp [lomaxBinMass_def]
  simp_rw [hterm, Finset.sum_range_sub (fun i : ℕ ↦ lomaxCdf a b (i : ℝ)) K, Nat.cast_zero,
    lomaxCdf_zero, sub_zero, lomaxCdf_def]

/-- Every Lomax finite-difference bin mass is strictly positive for `0 < a` and `0 < b`. -/
theorem lomaxBinMass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    0 < lomaxBinMass a b i := by
  rw [lomaxBinMass_def, lomaxCdf_def, lomaxCdf_def]
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hx_pos : 0 < 1 + (i : ℝ) / a := by positivity
  have hxy : 1 + (i : ℝ) / a < 1 + ((i : ℝ) + 1) / a := by
    gcongr
    linarith
  have hrpow := Real.rpow_lt_rpow_of_neg hx_pos hxy (neg_lt_zero.mpr hb)
  linarith

/-- Unconditional non-degenerate variance comparison witness on `Fin 3` (`N = 3`,
`p = ![2, 1, 1]`, `f = ![1, -1, 0]`): total mass is positive, the diagonal `(0, 0)` covariance of
the proposed estimator is strictly smaller than that of BLUE, and the full observable variance is
strictly smaller than that of BLUE. -/
theorem exists_sampling_moment_witness :
    let p : Fin 3 → ℝ := ![2, 1, 1]
    let f : Fin 3 → ℝ := ![1, -1, 0]
    ∃ (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p),
      0 < totalMass p ∧
      htCovEntry p (totalMass p) 3 0 0 < blueCovEntry p (totalMass p) 3 0 0 ∧
      Var[fun c : Fin 3 → ℕ ↦ htEstimator p (totalMass p) 3 c f; samplingLaw hp hZ 3] <
        Var[fun c : Fin 3 → ℕ ↦ blueEstimator 3 c f; samplingLaw hp hZ 3] := by
  intro p f
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i <;> simp [p]
  have hZ_eq : totalMass p = 4 := by
    simp [totalMass_def, Fin.sum_univ_three, p]
    norm_num
  have hZ : 0 < totalMass p := by linarith
  refine ⟨hp, hZ, hZ, ?_, ?_⟩
  · simp only [htCovEntry_diag, blueCovEntry_diag, inclusionProb_def, hZ_eq, p,
      Matrix.cons_val_zero]
    norm_num
  · rw [variance_htEstimator_eq hp hZ (by omega) f, variance_blueEstimator_eq hp hZ (by omega) f]
    simp only [Fin.sum_univ_three, htCovEntry_def, blueCovEntry_def, inclusionProb_def, hZ_eq,
      p, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Set.mem_singleton_iff, Set.mem_compl_iff, Fin.isValue, zero_ne_one, not_false_eq_true,
      one_ne_zero, Set.indicator_of_mem, Set.indicator_of_notMem]
    norm_num

end LomaxAndWitness

end Papers.arxiv_2507_19294
