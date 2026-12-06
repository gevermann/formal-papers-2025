module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.SpectralAndErrorBounds
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Prevalence Estimator Unbiasedness and Variance Bounds

This module formalizes the two-stage multinomial sampling model, the plug-in prevalence estimator
`q̂ = P⁻¹ q̂_bin`, unbiasedness, the law of total variance decomposition (Section 3, Eqs. 14–16),
the general variance bound (Lemma 1, Eq. 13), the weighted variance bound and counterexample to
the squared operator norm factor (Corollary 1, Eq. 24), the sharper variance bound for symmetric
confusion matrices (Corollary 2, Eq. 25), the excess-uncertainty definitions (Remark 8,
Eqs. 27a–27b), and mean-square convergence as `s → ∞` (Section 2, line 178) in Patrone and
Kearsley (`arXiv:2508.01065v1`).

## Main declarations

- `Papers.«arxiv-2508.01065».SampleCounts`, `Papers.«arxiv-2508.01065».colSimplex`,
  `Papers.«arxiv-2508.01065».condBinMeasure`, `Papers.«arxiv-2508.01065».sampleMeasure`:
  Two-stage hierarchical multinomial sampling law.
- `Papers.«arxiv-2508.01065».empiricalClassFreq`, `Papers.«arxiv-2508.01065».empiricalBinFreq`,
  `Papers.«arxiv-2508.01065».prevalenceEstimator`,
  `Papers.«arxiv-2508.01065».weightedEstimatorVariance`,
  `Papers.«arxiv-2508.01065».estimatorVariance`,
  `Papers.«arxiv-2508.01065».estimatorVariance_nonneg`,
  `Papers.«arxiv-2508.01065».weightedEstimatorVariance_nonneg_of_posSemidef`: Empirical
  frequencies, plug-in estimator, and weighted/unweighted estimator variances (Eqs. 5, 10, 11, 12).
- `Papers.«arxiv-2508.01065».empiricalBinFreq_cond_expectation`,
  `Papers.«arxiv-2508.01065».prevalenceEstimator_unbiased`,
  `Papers.«arxiv-2508.01065».law_of_total_variance_prevalence`,
  `Papers.«arxiv-2508.01065».multinomial_freq_variance`: Unbiasedness and law of total variance
  decomposition (Eqs. 14–17).
- `Papers.«arxiv-2508.01065».cond_bin_residual_sq_eq`,
  `Papers.«arxiv-2508.01065».cond_bin_residual_sq_le`,
  `Papers.«arxiv-2508.01065».variance_bound`: Conditional residual bound and Lemma 1 (Eqs. 10,
  17–20).
- `Papers.«arxiv-2508.01065».weighted_variance_bound`,
  `Papers.«arxiv-2508.01065».weighted_variance_sq_bound_counterexample`: Repaired Corollary 1 and
  counterexample to `‖A‖_2^2` (Eq. 24).
- `Papers.«arxiv-2508.01065».symmetric_variance_bound`: Sharper variance bound for symmetric `P`
  (Corollary 2, Eq. 25).
- `Papers.«arxiv-2508.01065».epsRhoMaxGeneral`, `Papers.«arxiv-2508.01065».epsRhoMaxSymm`,
  `Papers.«arxiv-2508.01065».epsSigmaGeneral`, `Papers.«arxiv-2508.01065».epsSigmaSymm`:
  Excess-uncertainty quantities (Remark 8, Eqs. 27a–27b).
- `Papers.«arxiv-2508.01065».tendsto_estimatorVariance_atTop`,
  `Papers.«arxiv-2508.01065».tendsto_weightedEstimatorVariance_atTop`: Mean-square convergence as
  `s → ∞` (Section 2, line 178).

## Source correspondence

- `sec:background` (line 178) and Eq. (5) (line 180) and `sec:bounds`,
  Eqs. (10)–(12) (lines 249–258): `empiricalBinFreq`, `prevalenceEstimator`,
  `weightedEstimatorVariance`, `estimatorVariance`, `tendsto_estimatorVariance_atTop`,
  `tendsto_weightedEstimatorVariance_atTop`.
- `sec:bounds`, Eqs. (14)–(17) (lines 271–288):
  `empiricalBinFreq_cond_expectation`, `prevalenceEstimator_unbiased`,
  `law_of_total_variance_prevalence`, `multinomial_freq_variance`.
- Lemma 1 (lines 261–324, Eqs. 13, 18–21):
  `cond_bin_residual_sq_eq`, `cond_bin_residual_sq_le`, `variance_bound`.
- Corollary 1 (lines 327–332, Eq. 24): `weighted_variance_bound`,
  `weighted_variance_sq_bound_counterexample`.
- Corollary 2 (lines 340–355, Eq. 25): `symmetric_variance_bound`.
- Remark 8 (lines 357–366, Eqs. 27a–27b): `epsRhoMaxGeneral`,
  `epsRhoMaxSymm`, `epsSigmaGeneral`, `epsSigmaSymm`, `epsRhoMaxSymm_eq_div_card`,
  `epsSigmaGeneral_eq`, `epsSigmaSymm_eq`.
-/

public section

open Function Matrix MeasureTheory Set

namespace Papers.arxiv_2508_01065

private lemma integrable_finset_sum' {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Two-Stage Multinomial Sampling Model and Prevalence Estimator -/

/-- Sample space of two-stage class and domain counts: `ω.1 j` is the true count of class `j`,
and `ω.2 k i` is the number of class-`k` samples falling into decision domain `D_i`. -/
@[nolint defsWithUnderscore]
abbrev SampleCounts (ι : Type*) :=
  (ι → ℕ) × (ι → ι → ℕ)

/-- Finite set of non-negative integer count vectors on `ι` summing to `n` (using classical
decidable equality to match `TauCeti.Probability.multinomialMeasure`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev sampleAntidiag (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := by
  classical
  exact Finset.piAntidiag Finset.univ n

/-- Column `k` of a left-stochastic matrix `P` viewed as an element of `Convexity.StdSimplex`. -/
@[nolint defsWithUnderscore]
noncomputable def colSimplex {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k : ι) :
    Convexity.StdSimplex NNReal ι where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ Real.toNNReal (P j k)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.coe_injective
    push_cast
    have hsum : ∑ j, ((Finsupp.equivFunOnFinite.symm (fun i ↦ Real.toNNReal (P i k))) j : ℝ) =
        ∑ j, P j k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.coe_toNNReal (P j k) (hP.nonneg j k)]
    rw [hsum, hP.col_sum k]

/-- Evaluation of `colSimplex` weights at a row index. -/
@[simp]
lemma coe_colSimplex_weights {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k j : ι) :
    ((colSimplex hP k).weights j : ℝ) = P j k := by
  simp [colSimplex, Real.coe_toNNReal (P j k) (hP.nonneg j k)]

/-- Conditional law of domain bin counts `Z = (Z_k)_{k ∈ ι}` given true class counts `m`, where
each `Z_k` is drawn independently from `multinomialMeasure (m k) (colSimplex hP k)`. -/
@[nolint defsWithUnderscore]
noncomputable def condBinMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) : Measure (ι → ι → ℕ) :=
  ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
    (∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k)) •
      Measure.dirac Z

/-- Unfolding lemma for `condBinMeasure`. -/
lemma condBinMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) :
    condBinMeasure hP m =
      ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
        (∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k)) •
          Measure.dirac Z := by
  rfl

private lemma condBinWeight_ne_top {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (Z : ι → ι → ℕ) :
    (∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k)) ≠ ⊤ :=
  ENNReal.prod_ne_top fun k _ ↦
    TauCeti.Probability.multinomialWeight_ne_top (colSimplex hP k).weights (Z k)

private lemma sum_condBinWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) :
    ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
      ∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k) = 1 := by
  rw [← Finset.prod_univ_sum]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  exact TauCeti.Probability.sum_multinomialWeight_eq_one (m k) (colSimplex hP k)

private lemma sum_condBinWeightReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) :
    ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
      ∏ k, TauCeti.Probability.multinomialWeightReal (colSimplex hP k).weights (Z k) = 1 := by
  rw [← Finset.prod_univ_sum]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  exact TauCeti.Probability.sum_multinomialWeightReal_eq_one (m k) (colSimplex hP k)

/-- `condBinMeasure hP m` is a probability measure. -/
theorem isProbabilityMeasure_condBinMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) :
    IsProbabilityMeasure (condBinMeasure hP m) := by
  refine ⟨?_⟩
  rw [condBinMeasure_def]
  simp [sum_condBinWeight_eq_one hP m]

private lemma integrable_condBinMeasure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddGroup E] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ)
    (f : (ι → ι → ℕ) → E) :
    Integrable f (condBinMeasure hP m) := by
  rw [condBinMeasure_def]
  exact integrable_finsetSum_measure.mpr fun Z _ ↦
    (integrable_dirac (by simp)).smul_measure (condBinWeight_ne_top hP Z)

private lemma integral_condBinMeasure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) (f : (ι → ι → ℕ) → E) :
    ∫ Z, f Z ∂condBinMeasure hP m =
      ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
        (∏ k, TauCeti.Probability.multinomialWeightReal (colSimplex hP k).weights (Z k)) •
          f Z := by
  rw [condBinMeasure_def, integral_finsetSum_measure]
  · simp [ENNReal.toReal_prod, TauCeti.Probability.multinomialWeight_toReal]
  · exact fun Z _ ↦ (integrable_dirac (by simp)).smul_measure (condBinWeight_ne_top hP Z)

/-- Joint two-stage multinomial probability measure on `SampleCounts ι` for sample size `s`,
true prevalence `q`, and confusion matrix `P`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) : Measure (SampleCounts ι) :=
  ∑ m ∈ sampleAntidiag ι s,
    ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
      (TauCeti.Probability.multinomialWeight hq.toNNRealSimplex.weights m *
        ∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k)) •
        Measure.dirac (m, Z)

/-- Unfolding lemma for `sampleMeasure`. -/
lemma sampleMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    sampleMeasure s hq hP =
      ∑ m ∈ sampleAntidiag ι s,
        ∑ Z ∈ Fintype.piFinset (fun k : ι ↦ sampleAntidiag ι (m k)),
          (TauCeti.Probability.multinomialWeight hq.toNNRealSimplex.weights m *
            ∏ k, TauCeti.Probability.multinomialWeight (colSimplex hP k).weights (Z k)) •
            Measure.dirac (m, Z) := by
  rfl

/-- `sampleMeasure s hq hP` is a probability measure. -/
theorem isProbabilityMeasure_sampleMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    IsProbabilityMeasure (sampleMeasure s hq hP) := by
  refine ⟨?_⟩
  rw [sampleMeasure_def]
  simp [← Finset.mul_sum, sum_condBinWeight_eq_one hP,
    TauCeti.Probability.sum_multinomialWeight_eq_one s hq.toNNRealSimplex]

private lemma integrable_sampleMeasure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddGroup E] (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (f : SampleCounts ι → E) :
    Integrable f (sampleMeasure s hq hP) := by
  rw [sampleMeasure_def]
  refine integrable_finsetSum_measure.mpr fun m _ ↦
    integrable_finsetSum_measure.mpr fun Z _ ↦ ?_
  refine (integrable_dirac (by simp)).smul_measure ?_
  exact ENNReal.mul_ne_top
    (TauCeti.Probability.multinomialWeight_ne_top _ _) (condBinWeight_ne_top hP Z)

private lemma integral_sampleMeasure_eq_iterated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (f : SampleCounts ι → ℝ) :
    ∫ ω, f ω ∂sampleMeasure s hq hP =
      ∫ m, (∫ Z, f (m, Z) ∂condBinMeasure hP m)
        ∂TauCeti.Probability.multinomialMeasure s hq.toNNRealSimplex := by
  rw [sampleMeasure_def, integral_finsetSum_measure,
    TauCeti.Probability.integral_multinomialMeasure]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum_measure, integral_condBinMeasure hP m, smul_eq_mul, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun Z _ ↦ ?_
      simp [ENNReal.toReal_mul, ENNReal.toReal_prod,
        TauCeti.Probability.multinomialWeight_toReal, mul_assoc]
    · exact fun Z _ ↦ (integrable_dirac (by simp)).smul_measure
        (ENNReal.mul_ne_top
          (TauCeti.Probability.multinomialWeight_ne_top _ _) (condBinWeight_ne_top hP Z))
  · intro m _
    refine integrable_finsetSum_measure.mpr fun Z _ ↦ ?_
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.mul_ne_top
        (TauCeti.Probability.multinomialWeight_ne_top _ _) (condBinWeight_ne_top hP Z))

private lemma integral_sampleMeasure_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (g : (ι → ℕ) → ℝ) :
    ∫ ω, g ω.1 ∂sampleMeasure s hq hP =
      ∫ m, g m ∂TauCeti.Probability.multinomialMeasure s hq.toNNRealSimplex := by
  rw [integral_sampleMeasure_eq_iterated]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  have : IsProbabilityMeasure (condBinMeasure hP m) := isProbabilityMeasure_condBinMeasure hP m
  simp

/-- Empirical class frequency `q̃_j = m_j / s`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalClassFreq {ι : Type*} (s : ℕ) (ω : SampleCounts ι) (j : ι) : ℝ :=
  (ω.1 j : ℝ) / (s : ℝ)

/-- Unfolding lemma for `empiricalClassFreq`. -/
lemma empiricalClassFreq_def {ι : Type*} (s : ℕ) (ω : SampleCounts ι) :
    empiricalClassFreq s ω = fun j ↦ (ω.1 j : ℝ) / (s : ℝ) := by
  rfl

/-- Pointwise evaluation of `empiricalClassFreq`. -/
@[simp]
lemma empiricalClassFreq_apply {ι : Type*} (s : ℕ) (ω : SampleCounts ι) (j : ι) :
    empiricalClassFreq s ω j = (ω.1 j : ℝ) / (s : ℝ) := by
  rfl

/-- Empirical decision-domain frequency `q̂_bin,i = (1 / s) ∑_k Z_{k,i}` (Section 3, Eq. 10). -/
@[nolint defsWithUnderscore]
noncomputable def empiricalBinFreq {ι : Type*} [Fintype ι]
    (s : ℕ) (ω : SampleCounts ι) (i : ι) : ℝ :=
  (∑ k, ω.2 k i : ℝ) / (s : ℝ)

/-- Unfolding lemma for `empiricalBinFreq`. -/
lemma empiricalBinFreq_def {ι : Type*} [Fintype ι] (s : ℕ) (ω : SampleCounts ι) :
    empiricalBinFreq s ω = fun i ↦ (∑ k, ω.2 k i : ℝ) / (s : ℝ) := by
  rfl

/-- Pointwise evaluation of `empiricalBinFreq`. -/
@[simp]
lemma empiricalBinFreq_apply {ι : Type*} [Fintype ι] (s : ℕ) (ω : SampleCounts ι) (i : ι) :
    empiricalBinFreq s ω i = (∑ k, ω.2 k i : ℝ) / (s : ℝ) := by
  rfl

/-- Plug-in prevalence estimator `q̂ = P⁻¹ q̂_bin` (Section 3, Eq. 15). -/
@[nolint defsWithUnderscore]
noncomputable def prevalenceEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (s : ℕ) (ω : SampleCounts ι) : ι → ℝ :=
  P⁻¹ *ᵥ empiricalBinFreq s ω

/-- Unfolding lemma for `prevalenceEstimator`. -/
lemma prevalenceEstimator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (s : ℕ) (ω : SampleCounts ι) :
    prevalenceEstimator P s ω = P⁻¹ *ᵥ empiricalBinFreq s ω := by
  rfl

/-- Entrywise evaluation of `prevalenceEstimator`. -/
@[simp]
lemma prevalenceEstimator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (s : ℕ) (ω : SampleCounts ι) (i : ι) :
    prevalenceEstimator P s ω i = (P⁻¹ *ᵥ empiricalBinFreq s ω) i := by
  rfl

/-- Weighted estimator variance `σ²(A) = E[(q̂ - q)ᵀ A (q̂ - q)]` (Section 2, Eq. 5). -/
@[nolint defsWithUnderscore]
noncomputable def weightedEstimatorVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    ℝ :=
  ∫ ω, dotProduct (prevalenceEstimator P s ω - q) (A *ᵥ (prevalenceEstimator P s ω - q))
    ∂sampleMeasure s hq hP

/-- Unfolding lemma for `weightedEstimatorVariance`. -/
lemma weightedEstimatorVariance_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    weightedEstimatorVariance P A q s hq hP =
      ∫ ω, dotProduct (prevalenceEstimator P s ω - q) (A *ᵥ (prevalenceEstimator P s ω - q))
        ∂sampleMeasure s hq hP := by
  rfl

/-- Unweighted estimator variance `σ²(I) = E[‖q̂ - q‖_2^2]` (Section 3, Eq. 15). -/
@[nolint defsWithUnderscore]
noncomputable def estimatorVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    ℝ :=
  weightedEstimatorVariance P 1 q s hq hP

/-- Unfolding lemma for `estimatorVariance`. -/
lemma estimatorVariance_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    estimatorVariance P q s hq hP = weightedEstimatorVariance P 1 q s hq hP := by
  rfl

/-- Coordinate-sum form `σ²(I) = E[∑ i, (q̂_i - q_i)²]`. -/
theorem estimatorVariance_eq_integral_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    estimatorVariance P q s hq hP =
      ∫ ω, ∑ i, (prevalenceEstimator P s ω i - q i) ^ 2 ∂sampleMeasure s hq hP := by
  rw [estimatorVariance_def, weightedEstimatorVariance_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [Matrix.one_mulVec, dotProduct, sq]

/-- The unweighted estimator variance `σ²(I)` is nonnegative. -/
theorem estimatorVariance_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    0 ≤ estimatorVariance P q s hq hP := by
  rw [estimatorVariance_eq_integral_sum_sq]
  exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- For any positive semidefinite weighting matrix `A`, the weighted estimator variance `σ²(A)`
is nonnegative. -/
theorem weightedEstimatorVariance_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A : Matrix ι ι ℝ) (hA : A.PosSemidef) (q : ι → ℝ) (s : ℕ)
    (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    0 ≤ weightedEstimatorVariance P A q s hq hP := by
  rw [weightedEstimatorVariance_def]
  refine integral_nonneg fun ω ↦ ?_
  simpa using hA.dotProduct_mulVec_nonneg (prevalenceEstimator P s ω - q)

/-! ### Conditional Moments, Unbiasedness, and Law of Total Variance -/

private lemma integral_condBinMeasure_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) (k i : ι) :
    ∫ Z, (Z k i : ℝ) ∂condBinMeasure hP m = (m k : ℝ) * P i k := by
  rw [integral_condBinMeasure hP m]
  have hfactor : ∀ Z : ι → ι → ℕ,
      (∏ j, TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j)) *
        (Z k i : ℝ) =
      ∏ j, (TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j) *
        if j = k then (Z j i : ℝ) else 1) := by
    intro Z
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  simp_rw [smul_eq_mul, hfactor]
  rw [← Finset.prod_univ_sum (fun j ↦ sampleAntidiag ι (m j))
      (fun j z ↦ TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
        if j = k then (z i : ℝ) else 1),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hother : ∏ j ∈ Finset.univ.erase k,
      ∑ z ∈ sampleAntidiag ι (m j),
        TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
          (if j = k then (z i : ℝ) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [hne, ↓reduceIte, mul_one]
    exact TauCeti.Probability.sum_multinomialWeightReal_eq_one (m j) (colSimplex hP j)
  rw [hother, mul_one]
  simp only [↓reduceIte]
  have hmult := TauCeti.Probability.integral_cast_apply_multinomialMeasure (m k) (colSimplex hP k) i
  rw [TauCeti.Probability.integral_multinomialMeasure] at hmult
  simpa [smul_eq_mul, coe_colSimplex_weights] using hmult

private lemma integral_condBinMeasure_mul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ)
    {k₁ k₂ : ι} (hk : k₁ ≠ k₂) (i₁ i₂ : ι) :
    ∫ Z, (Z k₁ i₁ : ℝ) * (Z k₂ i₂ : ℝ) ∂condBinMeasure hP m =
      ((m k₁ : ℝ) * P i₁ k₁) * ((m k₂ : ℝ) * P i₂ k₂) := by
  rw [integral_condBinMeasure hP m]
  have hfactor : ∀ Z : ι → ι → ℕ,
      (∏ j, TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j)) *
        ((Z k₁ i₁ : ℝ) * (Z k₂ i₂ : ℝ)) =
      ∏ j, (TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j) *
        (if j = k₁ then (Z j i₁ : ℝ) else 1) *
        (if j = k₂ then (Z j i₂ : ℝ) else 1)) := by
    intro Z
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp
  simp_rw [smul_eq_mul, hfactor]
  rw [← Finset.prod_univ_sum (fun j ↦ sampleAntidiag ι (m j))
      (fun j z ↦ TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
        (if j = k₁ then (z i₁ : ℝ) else 1) * (if j = k₂ then (z i₂ : ℝ) else 1))]
  let s₁ := Finset.univ.erase k₁
  let s₂ := s₁.erase k₂
  have hk₂_mem : k₂ ∈ s₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
    ← Finset.mul_prod_erase s₁ _ hk₂_mem]
  have hother : ∏ j ∈ s₂,
      ∑ z ∈ sampleAntidiag ι (m j),
        TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
          (if j = k₁ then (z i₁ : ℝ) else 1) *
          (if j = k₂ then (z i₂ : ℝ) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj₁ : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    have hj₂ : j ≠ k₂ := (Finset.mem_erase.mp hj).1
    simp only [hj₁, hj₂, ↓reduceIte, mul_one]
    exact TauCeti.Probability.sum_multinomialWeightReal_eq_one (m j) (colSimplex hP j)
  rw [hother, mul_one]
  have hm₁ :=
    TauCeti.Probability.integral_cast_apply_multinomialMeasure (m k₁) (colSimplex hP k₁) i₁
  have hm₂ :=
    TauCeti.Probability.integral_cast_apply_multinomialMeasure (m k₂) (colSimplex hP k₂) i₂
  rw [TauCeti.Probability.integral_multinomialMeasure] at hm₁ hm₂
  simp only [↓reduceIte, hk, hk.symm, mul_one]
  have h1 : (∑ z ∈ sampleAntidiag ι (m k₁),
      TauCeti.Probability.multinomialWeightReal (colSimplex hP k₁).weights z * (z i₁ : ℝ)) =
      (m k₁ : ℝ) * P i₁ k₁ := by
    simpa [smul_eq_mul, coe_colSimplex_weights] using hm₁
  have h2 : (∑ z ∈ sampleAntidiag ι (m k₂),
      TauCeti.Probability.multinomialWeightReal (colSimplex hP k₂).weights z * (z i₂ : ℝ)) =
      (m k₂ : ℝ) * P i₂ k₂ := by
    simpa [smul_eq_mul, coe_colSimplex_weights] using hm₂
  rw [h1, h2]

private lemma integral_condBinMeasure_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) (k i : ι) :
    ∫ Z, (Z k i : ℝ) ^ 2 ∂condBinMeasure hP m =
      (m k : ℝ) * P i k * (1 - P i k) + ((m k : ℝ) * P i k) ^ 2 := by
  have hfactor : ∫ Z, (Z k i : ℝ) ^ 2 ∂condBinMeasure hP m =
      ∫ z, (z i : ℝ) ^ 2 ∂TauCeti.Probability.multinomialMeasure (m k) (colSimplex hP k) := by
    rw [integral_condBinMeasure hP m, TauCeti.Probability.integral_multinomialMeasure]
    have hterm : ∀ Z : ι → ι → ℕ,
        (∏ j, TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j)) *
          (Z k i : ℝ) ^ 2 =
        ∏ j, (TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights (Z j) *
          if j = k then (Z j i : ℝ) ^ 2 else 1) := by
      intro Z
      rw [Finset.prod_mul_distrib]
      congr 1
      simp
    simp_rw [smul_eq_mul, hterm]
    rw [← Finset.prod_univ_sum (fun j ↦ sampleAntidiag ι (m j))
        (fun j z ↦ TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
          if j = k then (z i : ℝ) ^ 2 else 1),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hother : ∏ j ∈ Finset.univ.erase k,
        ∑ z ∈ sampleAntidiag ι (m j),
          TauCeti.Probability.multinomialWeightReal (colSimplex hP j).weights z *
            (if j = k then (z i : ℝ) ^ 2 else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte, mul_one]
      exact TauCeti.Probability.sum_multinomialWeightReal_eq_one (m j) (colSimplex hP j)
    rw [hother, mul_one]
    simp
  rw [hfactor]
  let μ := TauCeti.Probability.multinomialMeasure (m k) (colSimplex hP k)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (m k) (colSimplex hP k)
  have hcov := TauCeti.Probability.covariance_cast_apply_multinomialMeasure
    (m k) (colSimplex hP k) i i
  rw [ProbabilityTheory.covariance] at hcov
  have hmean : ∫ z, (z i : ℝ) ∂μ = (m k : ℝ) * P i k := by
    simp [μ, coe_colSimplex_weights]
  have hcenter : ∫ z, ((z i : ℝ) - (m k : ℝ) * P i k) * ((z i : ℝ) - (m k : ℝ) * P i k) ∂μ =
      (m k : ℝ) * P i k * (1 - P i k) := by
    have hcov' : ∫ z, ((z i : ℝ) - (m k : ℝ) * P i k) * ((z i : ℝ) - (m k : ℝ) * P i k) ∂μ =
        (m k : ℝ) * (P i k - P i k * P i k) := by
      simpa [μ, hmean, coe_colSimplex_weights] using hcov
    rw [hcov']
    ring
  have hexpand : ∀ z : ι → ℕ,
      (z i : ℝ) ^ 2 =
        ((z i : ℝ) - (m k : ℝ) * P i k) * ((z i : ℝ) - (m k : ℝ) * P i k) +
          2 * ((m k : ℝ) * P i k) * (z i : ℝ) - ((m k : ℝ) * P i k) ^ 2 := by
    intro z
    ring
  simp_rw [hexpand]
  rw [integral_sub, integral_add, integral_const_mul, integral_const, hcenter, hmean]
  · simp only [probReal_univ, one_smul]
    ring
  · exact TauCeti.Probability.integrable_multinomialMeasure _ _ _
  · exact (TauCeti.Probability.integrable_multinomialMeasure _ _ _).const_mul _
  · exact (TauCeti.Probability.integrable_multinomialMeasure _ _ _).add
      ((TauCeti.Probability.integrable_multinomialMeasure _ _ _).const_mul _)
  · exact integrable_const _

/-- Conditional expectation of the empirical bin frequency vector given class counts `m`:
`E[q̂_bin | m] = P q̃` (Section 3, Eq. 15). -/
theorem empiricalBinFreq_cond_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) (i : ι) :
    ∫ Z, empiricalBinFreq s (m, Z) i ∂condBinMeasure hP m =
      (P *ᵥ fun j ↦ (m j : ℝ) / (s : ℝ)) i := by
  have hexp : ∀ Z : ι → ι → ℕ,
      empiricalBinFreq s (m, Z) i = ∑ k, (Z k i : ℝ) * (s : ℝ)⁻¹ := by
    intro Z
    simp [empiricalBinFreq_apply, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hexp]
  rw [integral_finset_sum' _ _ fun k _ ↦
    (integrable_condBinMeasure hP m _).mul_const _]
  simp_rw [integral_mul_const, integral_condBinMeasure_coord hP m _ i]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Unbiasedness of the plug-in prevalence estimator: `E[q̂_i] = q_i` when `0 < s` and
`ρ_max < 1 / 2` (Section 3, line 255). -/
theorem prevalenceEstimator_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ℕ} (hs : 0 < s) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (i : ι) :
    ∫ ω, prevalenceEstimator P s ω i ∂sampleMeasure s hq hP = q i := by
  have hdet : IsUnit P.det :=
    P.isUnit_iff_isUnit_det.mp (hP.isUnit_of_maxGershgorinRadius_lt_half hrho)
  have hcond : ∀ m : ι → ℕ,
      ∫ Z, prevalenceEstimator P s (m, Z) i ∂condBinMeasure hP m = (m i : ℝ) / (s : ℝ) := by
    intro m
    simp only [prevalenceEstimator_apply, Matrix.mulVec, dotProduct]
    rw [integral_finset_sum' _ _ fun j _ ↦
      (integrable_condBinMeasure hP m _).const_mul _]
    simp_rw [integral_const_mul, empiricalBinFreq_cond_expectation s hP m]
    have hmul : (P⁻¹ *ᵥ (P *ᵥ fun k ↦ (m k : ℝ) / (s : ℝ))) i = (m i : ℝ) / (s : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using hmul
  rw [integral_sampleMeasure_eq_iterated]
  simp_rw [hcond, div_eq_mul_inv]
  rw [integral_mul_const, TauCeti.Probability.integral_cast_apply_multinomialMeasure]
  simp only [IsPrevalence.coe_toNNRealSimplex_weights]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp [hs_ne]

/-- Law of total variance decomposition for the prevalence estimator (Section 3, Eq. 16):
`σ²(I) = E[‖q̂ - q̃‖_2^2] + E[‖q̃ - q‖_2^2]`. -/
theorem law_of_total_variance_prevalence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : ℕ) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) :
    estimatorVariance P q s hq hP =
      (∫ ω, ∑ i, (prevalenceEstimator P s ω i - empiricalClassFreq s ω i) ^ 2
        ∂sampleMeasure s hq hP) +
      (∫ ω, ∑ i, (empiricalClassFreq s ω i - q i) ^ 2 ∂sampleMeasure s hq hP) := by
  have hdet : IsUnit P.det :=
    P.isUnit_iff_isUnit_det.mp (hP.isUnit_of_maxGershgorinRadius_lt_half hrho)
  rw [estimatorVariance_eq_integral_sum_sq]
  have hsplit : ∀ ω : SampleCounts ι,
      ∑ i, (prevalenceEstimator P s ω i - q i) ^ 2 =
        (∑ i, (prevalenceEstimator P s ω i - empiricalClassFreq s ω i) ^ 2) +
        (∑ i, (empiricalClassFreq s ω i - q i) ^ 2) +
        ∑ i, 2 * (empiricalClassFreq s ω i - q i) *
          (prevalenceEstimator P s ω i - empiricalClassFreq s ω i) := by
    intro ω
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hsplit]
  rw [integral_add, integral_add]
  · have hcross : ∫ ω, ∑ i, 2 * (empiricalClassFreq s ω i - q i) *
        (prevalenceEstimator P s ω i - empiricalClassFreq s ω i)
        ∂sampleMeasure s hq hP = 0 := by
      rw [integral_sampleMeasure_eq_iterated]
      have hzero_m : ∀ m : ι → ℕ,
          ∫ Z, ∑ i, 2 * (empiricalClassFreq s (m, Z) i - q i) *
            (prevalenceEstimator P s (m, Z) i - empiricalClassFreq s (m, Z) i)
            ∂condBinMeasure hP m = 0 := by
        intro m
        have : IsProbabilityMeasure (condBinMeasure hP m) :=
          isProbabilityMeasure_condBinMeasure hP m
        rw [integral_finset_sum' _ _ fun i _ ↦ integrable_condBinMeasure hP m _]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hconst : ∀ Z : ι → ι → ℕ,
            2 * (empiricalClassFreq s (m, Z) i - q i) *
              (prevalenceEstimator P s (m, Z) i - empiricalClassFreq s (m, Z) i) =
            (2 * ((m i : ℝ) / (s : ℝ) - q i)) *
              (prevalenceEstimator P s (m, Z) i - (m i : ℝ) / (s : ℝ)) := fun _ ↦ rfl
        simp_rw [hconst]
        rw [integral_const_mul, integral_sub (integrable_condBinMeasure hP m _)
          (integrable_const _)]
        have hcond_i : ∫ Z, prevalenceEstimator P s (m, Z) i ∂condBinMeasure hP m =
            (m i : ℝ) / (s : ℝ) := by
          simp only [prevalenceEstimator_apply, Matrix.mulVec, dotProduct]
          rw [integral_finset_sum' _ _ fun j _ ↦
            (integrable_condBinMeasure hP m _).const_mul _]
          simp_rw [integral_const_mul, empiricalBinFreq_cond_expectation s hP m]
          have hmul : (P⁻¹ *ᵥ (P *ᵥ fun k ↦ (m k : ℝ) / (s : ℝ))) i = (m i : ℝ) / (s : ℝ) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
          simpa [Matrix.mulVec, dotProduct] using hmul
        rw [hcond_i, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
      simp_rw [hzero_m]
      simp
    rw [hcross, add_zero]
  · exact integrable_sampleMeasure s hq hP _
  · exact integrable_sampleMeasure s hq hP _
  · exact (integrable_sampleMeasure s hq hP _).add (integrable_sampleMeasure s hq hP _)
  · exact integrable_sampleMeasure s hq hP _

/-- Multinomial sampling variance of empirical class frequencies (Section 3, Eq. 20):
`E[‖q̃ - q‖_2^2] = ∑ j, q_j (1 - q_j) / s`. -/
theorem multinomial_freq_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 0 < s) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    (∫ ω, ∑ i, (empiricalClassFreq s ω i - q i) ^ 2 ∂sampleMeasure s hq hP) =
      ∑ j, q j * (1 - q j) / (s : ℝ) := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp_rw [empiricalClassFreq_apply]
  rw [integral_sampleMeasure_fst s hq hP (fun m ↦ ∑ i, ((m i : ℝ) / (s : ℝ) - q i) ^ 2)]
  let μ := TauCeti.Probability.multinomialMeasure s hq.toNNRealSimplex
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s hq.toNNRealSimplex
  rw [integral_finset_sum' _ _ fun i _ ↦
    TauCeti.Probability.integrable_multinomialMeasure _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrew : ∀ m : ι → ℕ,
      ((m j : ℝ) / (s : ℝ) - q j) ^ 2 =
        (((m j : ℝ) - (s : ℝ) * q j) * ((m j : ℝ) - (s : ℝ) * q j)) / (s : ℝ) ^ 2 := by
    intro m
    field_simp [hs_ne]
  simp_rw [hrew, div_eq_mul_inv, integral_mul_const]
  have hcov := TauCeti.Probability.covariance_cast_apply_multinomialMeasure
    s hq.toNNRealSimplex j j
  rw [ProbabilityTheory.covariance] at hcov
  have hmean : ∫ m, (m j : ℝ) ∂μ = (s : ℝ) * q j := by
    simp [μ]
  have hcenter : ∫ m, ((m j : ℝ) - (s : ℝ) * q j) * ((m j : ℝ) - (s : ℝ) * q j) ∂μ =
      (s : ℝ) * q j * (1 - q j) := by
    have hcov' : ∫ m, ((m j : ℝ) - (s : ℝ) * q j) * ((m j : ℝ) - (s : ℝ) * q j) ∂μ =
        (s : ℝ) * (q j - q j * q j) := by
      simpa [μ, hmean] using hcov
    rw [hcov']
    ring
  rw [hcenter]
  field_simp [hs_ne]

/-! ### Conditional Bin Residual Bound and Lemma 1 -/

/-- Exact conditional second moment of `q̂_bin - P q̃` given class counts `m`
(Section 3, Eq. 20). -/
theorem cond_bin_residual_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 0 < s) {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (m : ι → ℕ) :
    (∫ Z, ∑ i, (empiricalBinFreq s (m, Z) i - (P *ᵥ empiricalClassFreq s (m, Z)) i) ^ 2
      ∂condBinMeasure hP m) =
      ∑ i, ∑ j, P i j * (1 - P i j) * ((m j : ℝ) / (s : ℝ)) / (s : ℝ) := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [integral_finset_sum' _ _ fun i _ ↦ integrable_condBinMeasure hP m _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : ∀ Z : ι → ι → ℕ,
      (empiricalBinFreq s (m, Z) i - (P *ᵥ empiricalClassFreq s (m, Z)) i) ^ 2 =
        (∑ k, ((Z k i : ℝ) - (m k : ℝ) * P i k)) ^ 2 / (s : ℝ) ^ 2 := by
    intro Z
    have hterm : empiricalBinFreq s (m, Z) i - (P *ᵥ empiricalClassFreq s (m, Z)) i =
        (∑ k, ((Z k i : ℝ) - (m k : ℝ) * P i k)) / (s : ℝ) := by
      simp only [empiricalBinFreq_apply, empiricalClassFreq_apply, Matrix.mulVec, dotProduct,
        Finset.sum_div]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hterm, div_pow]
  simp_rw [hdiff, div_eq_mul_inv, integral_mul_const]
  have hsq_expand : ∀ Z : ι → ι → ℕ,
      (∑ k, ((Z k i : ℝ) - (m k : ℝ) * P i k)) ^ 2 =
        (∑ k, ((Z k i : ℝ) - (m k : ℝ) * P i k) ^ 2) +
          ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁,
            ((Z k₁ i : ℝ) - (m k₁ : ℝ) * P i k₁) * ((Z k₂ i : ℝ) - (m k₂ : ℝ) * P i k₂) := by
    intro Z
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁), sq]
  simp_rw [hsq_expand]
  rw [integral_add, integral_finset_sum' _ _ fun k _ ↦ integrable_condBinMeasure hP m _]
  · have hdiag : ∑ k, ∫ Z, ((Z k i : ℝ) - (m k : ℝ) * P i k) ^ 2 ∂condBinMeasure hP m =
        ∑ k, (m k : ℝ) * P i k * (1 - P i k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : ∀ Z : ι → ι → ℕ,
          ((Z k i : ℝ) - (m k : ℝ) * P i k) ^ 2 =
            (Z k i : ℝ) ^ 2 - 2 * ((m k : ℝ) * P i k) * (Z k i : ℝ) + ((m k : ℝ) * P i k) ^ 2 := by
        intro Z
        ring
      simp_rw [hexp]
      have : IsProbabilityMeasure (condBinMeasure hP m) := isProbabilityMeasure_condBinMeasure hP m
      rw [integral_add, integral_sub, integral_const_mul, integral_const,
        integral_condBinMeasure_sq hP m k i, integral_condBinMeasure_coord hP m k i]
      · simp only [probReal_univ, one_smul]
        ring
      · exact integrable_condBinMeasure hP m _
      · exact (integrable_condBinMeasure hP m _).const_mul _
      · exact (integrable_condBinMeasure hP m _).sub
          ((integrable_condBinMeasure hP m _).const_mul _)
      · exact integrable_const _
    have hoff : ∫ Z, ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁,
        ((Z k₁ i : ℝ) - (m k₁ : ℝ) * P i k₁) * ((Z k₂ i : ℝ) - (m k₂ : ℝ) * P i k₂)
        ∂condBinMeasure hP m = 0 := by
      rw [integral_finset_sum' _ _ fun k₁ _ ↦ integrable_condBinMeasure hP m _]
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
      rw [integral_finset_sum' _ _ fun k₂ _ ↦ integrable_condBinMeasure hP m _]
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      have hk : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂).1.symm
      have hexp : ∀ Z : ι → ι → ℕ,
          ((Z k₁ i : ℝ) - (m k₁ : ℝ) * P i k₁) * ((Z k₂ i : ℝ) - (m k₂ : ℝ) * P i k₂) =
            (Z k₁ i : ℝ) * (Z k₂ i : ℝ) - ((m k₁ : ℝ) * P i k₁) * (Z k₂ i : ℝ) -
              ((m k₂ : ℝ) * P i k₂) * (Z k₁ i : ℝ) +
              ((m k₁ : ℝ) * P i k₁) * ((m k₂ : ℝ) * P i k₂) := by
        intro Z
        ring
      simp_rw [hexp]
      have : IsProbabilityMeasure (condBinMeasure hP m) := isProbabilityMeasure_condBinMeasure hP m
      rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
        integral_const, integral_condBinMeasure_mul_of_ne hP m hk i i,
        integral_condBinMeasure_coord hP m k₂ i, integral_condBinMeasure_coord hP m k₁ i]
      · simp only [probReal_univ, one_smul]
        ring
      · exact integrable_condBinMeasure hP m _
      · exact (integrable_condBinMeasure hP m _).const_mul _
      · exact (integrable_condBinMeasure hP m _).sub
          ((integrable_condBinMeasure hP m _).const_mul _)
      · exact (integrable_condBinMeasure hP m _).const_mul _
      · exact ((integrable_condBinMeasure hP m _).sub
          ((integrable_condBinMeasure hP m _).const_mul _)).sub
          ((integrable_condBinMeasure hP m _).const_mul _)
      · exact integrable_const _
    rw [hdiag, hoff, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hs_ne]
  · exact integrable_condBinMeasure hP m _
  · exact integrable_condBinMeasure hP m _

private lemma col_sum_mul_one_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (j : ι) :
    ∑ i, P i j * (1 - P i j) ≤
      2 * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2 := by
  classical
  let ρj : ℝ := gershgorinColRadius P j
  let ρm : ℝ := maxGershgorinRadius P
  let c : ℝ := (Fintype.card ι : ℝ)
  have hc_ge : (2 : ℝ) ≤ c := by
    dsimp [c]
    exact_mod_cast hc
  have hc1_pos : 0 < c - 1 := by linarith
  have hρj_nonneg : 0 ≤ ρj := hP.gershgorinColRadius_nonneg j
  have hρj_le : ρj ≤ ρm := gershgorinColRadius_le_maxGershgorinRadius P j
  have hρm_lt : ρm < 1 / 2 := hrho
  have hcol_split : ∑ i, P i j * (1 - P i j) =
      ρj * (2 - ρj) - ∑ i ∈ Finset.univ.erase j, P i j ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ P i j * (1 - P i j)) (Finset.mem_univ j)]
    have hdiag : P j j * (1 - P j j) = (1 - ρj) * ρj := by
      simp [ρj, gershgorinColRadius_apply]
    have hoff : ∑ i ∈ Finset.univ.erase j, P i j * (1 - P i j) =
        ρj - ∑ i ∈ Finset.univ.erase j, P i j ^ 2 := by
      have hterm : ∀ i, P i j * (1 - P i j) = P i j - P i j ^ 2 := fun i ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← hP.one_sub_diag_eq_offDiagColSum j]
      simp [ρj, gershgorinColRadius_apply]
    rw [hdiag, hoff]
    ring
  have hcs : ρj ^ 2 / (c - 1) ≤ ∑ i ∈ Finset.univ.erase j, P i j ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase j) (f := fun i ↦ P i j)
    have hcard : ((Finset.univ.erase j).card : ℝ) = c - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Nat.cast_sub (by omega)]
      simp [c]
    have hoff_eq : ∑ i ∈ Finset.univ.erase j, P i j = ρj := by
      rw [← hP.one_sub_diag_eq_offDiagColSum j]
      simp [ρj, gershgorinColRadius_apply]
    rw [hcard, hoff_eq] at hsq
    exact (div_le_iff₀' hc1_pos).mpr hsq
  have hmono : ρj * (2 - ρj) - ρj ^ 2 / (c - 1) ≤
      2 * ρm - (c / (c - 1)) * ρm ^ 2 := by
    have hdiff : (2 * ρm - (c / (c - 1)) * ρm ^ 2) - (ρj * (2 - ρj) - ρj ^ 2 / (c - 1)) =
        (ρm - ρj) * (2 - (c / (c - 1)) * (ρm + ρj)) := by
      field_simp [hc1_pos.ne']
      ring
    have hfac2 : (c / (c - 1)) * (ρm + ρj) ≤ 2 := by
      have hc_div : c / (c - 1) ≤ 2 := (div_le_iff₀ hc1_pos).mpr (by linarith)
      have hsum_nonneg : 0 ≤ ρm + ρj := by linarith
      have hsum_le : ρm + ρj ≤ 1 := by linarith
      nlinarith
    have hprod_nonneg : 0 ≤ (ρm - ρj) * (2 - (c / (c - 1)) * (ρm + ρj)) :=
      mul_nonneg (sub_nonneg.mpr hρj_le) (sub_nonneg.mpr hfac2)
    linarith
  linarith

/-- Uniform upper bound on the conditional bin residual second moment (Section 3, Eq. 21). -/
theorem cond_bin_residual_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2)
    {m : ι → ℕ} (hm : m ∈ Finset.piAntidiag Finset.univ s) :
    (∑ i, ∑ j, P i j * (1 - P i j) * ((m j : ℝ) / (s : ℝ)) / (s : ℝ)) ≤
      (2 * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hm_sum : ∑ j, (m j : ℝ) / (s : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, (Finset.mem_piAntidiag.mp hm).1]
    exact div_self hs_ne
  rw [Finset.sum_comm]
  have hlhs : (∑ j, ∑ i, P i j * (1 - P i j) * ((m j : ℝ) / (s : ℝ)) / (s : ℝ)) =
      (∑ j, (∑ i, P i j * (1 - P i j)) * ((m j : ℝ) / (s : ℝ))) / (s : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hlhs]
  refine div_le_div_of_nonneg_right ?_ hs_pos.le
  calc
    ∑ j, (∑ i, P i j * (1 - P i j)) * ((m j : ℝ) / (s : ℝ))
      ≤ ∑ j, (2 * maxGershgorinRadius P -
          ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) *
          ((m j : ℝ) / (s : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (col_sum_mul_one_sub_le hc hP hrho j)
            (div_nonneg (Nat.cast_nonneg _) hs_pos.le)
    _ = (2 * maxGershgorinRadius P -
          ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) *
          ∑ j, (m j : ℝ) / (s : ℝ) := by
          rw [← Finset.mul_sum]
    _ = 2 * maxGershgorinRadius P -
          ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2 := by
          rw [hm_sum, mul_one]

private lemma estimatorVariance_le_of_l2OpNorm_inv_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2)
    {B : ℝ} (hB : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹‖ ^ 2 ≤ B) :
    estimatorVariance P q s hq hP ≤
      B * ((2 * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        (s : ℝ)) +
      ∑ j, q j * (1 - q j) / (s : ℝ) := by
  have hdet : IsUnit P.det :=
    P.isUnit_iff_isUnit_det.mp (hP.isUnit_of_maxGershgorinRadius_lt_half hrho)
  rw [law_of_total_variance_prevalence s hq hP hrho, multinomial_freq_variance hs hq hP]
  gcongr
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹
  have hpt : ∀ ω : SampleCounts ι,
      ∑ i, (prevalenceEstimator P s ω i - empiricalClassFreq s ω i) ^ 2 ≤
        ‖T‖ ^ 2 * ∑ i, (empiricalBinFreq s ω i - (P *ᵥ empiricalClassFreq s ω) i) ^ 2 := by
    intro ω
    set v : ι → ℝ := empiricalBinFreq s ω - (P *ᵥ empiricalClassFreq s ω)
    have hv_apply : ∀ i, empiricalBinFreq s ω i - (P *ᵥ empiricalClassFreq s ω) i = v i :=
      fun _ ↦ rfl
    have hvec : prevalenceEstimator P s ω - empiricalClassFreq s ω = P⁻¹ *ᵥ v := by
      rw [prevalenceEstimator_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    have hnorm_lhs : ∑ i, (prevalenceEstimator P s ω i - empiricalClassFreq s ω i) ^ 2 =
        ‖T (WithLp.toLp 2 v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (T (WithLp.toLp 2 v)).ofLp i = (P⁻¹ *ᵥ v) i := by
        rw [Matrix.ofLp_toEuclideanCLM]
      rw [hi, Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2) (congr_fun hvec i)
    have hnorm_rhs : ∑ i, (v i) ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    simp_rw [hv_apply]
    rw [hnorm_lhs, hnorm_rhs]
    calc
      ‖T (WithLp.toLp 2 v)‖ ^ 2
        ≤ (‖T‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
            (T.le_opNorm _)
      _ = ‖T‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
  rw [integral_sampleMeasure_eq_iterated, TauCeti.Probability.integral_multinomialMeasure]
  let R : ℝ := (2 * maxGershgorinRadius P -
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
      (s : ℝ)
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hsum_nonneg : 0 ≤ ∑ i, P i j₀ * (1 - P i j₀) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.nonneg i j₀) (sub_nonneg.mpr (hP.le_one i j₀))
    exact div_nonneg (hsum_nonneg.trans (col_sum_mul_one_sub_le hc hP hrho j₀)) (Nat.cast_nonneg _)
  calc
    ∑ m ∈ sampleAntidiag ι s,
        TauCeti.Probability.multinomialWeightReal hq.toNNRealSimplex.weights m •
          ∫ Z, ∑ i, (prevalenceEstimator P s (m, Z) i - empiricalClassFreq s (m, Z) i) ^ 2
            ∂condBinMeasure hP m
      ≤ ∑ m ∈ sampleAntidiag ι s,
          TauCeti.Probability.multinomialWeightReal hq.toNNRealSimplex.weights m •
            (‖T‖ ^ 2 * R) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_
            (TauCeti.Probability.multinomialWeightReal_nonneg _ _)
          calc
            ∫ Z, ∑ i, (prevalenceEstimator P s (m, Z) i - empiricalClassFreq s (m, Z) i) ^ 2
                ∂condBinMeasure hP m
              ≤ ∫ Z, ‖T‖ ^ 2 * ∑ i, (empiricalBinFreq s (m, Z) i -
                  (P *ᵥ empiricalClassFreq s (m, Z)) i) ^ 2 ∂condBinMeasure hP m :=
                  integral_mono (integrable_condBinMeasure hP m _)
                    (integrable_condBinMeasure hP m _) fun Z ↦ hpt (m, Z)
            _ = ‖T‖ ^ 2 * ∫ Z, ∑ i, (empiricalBinFreq s (m, Z) i -
                  (P *ᵥ empiricalClassFreq s (m, Z)) i) ^ 2 ∂condBinMeasure hP m :=
                  integral_const_mul _ _
            _ ≤ ‖T‖ ^ 2 * R := by
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  rw [cond_bin_residual_sq_eq hs hP m]
                  exact cond_bin_residual_sq_le hc hs hP hrho (by convert hm)
    _ = (∑ m ∈ sampleAntidiag ι s,
          TauCeti.Probability.multinomialWeightReal hq.toNNRealSimplex.weights m) *
          (‖T‖ ^ 2 * R) := by
          simp_rw [smul_eq_mul]
          rw [← Finset.sum_mul]
    _ = ‖T‖ ^ 2 * R := by
          rw [TauCeti.Probability.sum_multinomialWeightReal_eq_one, one_mul]
    _ ≤ B * R := mul_le_mul_of_nonneg_right hB hR_nonneg

/-- **Lemma 1** (`lem:var`, Section 3, Eq. 13): General upper bound on the prevalence estimator
variance `σ²(I)` in terms of the largest Gershgorin radius `ρ_max`. -/
theorem variance_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) :
    estimatorVariance P q s hq hP ≤
      (2 * (Fintype.card ι : ℝ) * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2) +
      ∑ j, q j * (1 - q j) / (s : ℝ) := by
  have hgen := estimatorVariance_le_of_l2OpNorm_inv_sq_le hc hs hq hP hrho
    (hP.l2OpNorm_inv_sq_le hrho)
  refine hgen.trans_eq ?_
  congr 1
  field_simp

/-! ### Corollary 1: Weighted Variance Bound and Counterexample to Squared Norm -/

/-- **Corollary 1** (repaired Section 3, Eq. 24): For any weighting matrix `A`, the weighted
variance satisfies `σ²(A) ≤ ‖A‖_2 σ²(I)`. -/
theorem weighted_variance_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) (hq : IsPrevalence q) (hP : IsLeftStochastic P) :
    weightedEstimatorVariance P A q s hq hP ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * estimatorVariance P q s hq hP := by
  rw [weightedEstimatorVariance_def, estimatorVariance_def, weightedEstimatorVariance_def,
    ← integral_const_mul]
  refine integral_mono (integrable_sampleMeasure s hq hP _)
    ((integrable_sampleMeasure s hq hP _).const_mul _) fun ω ↦ ?_
  let v : ι → ℝ := prevalenceEstimator P s ω - q
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let TA := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hinner : dotProduct v (A *ᵥ v) = inner ℝ x (TA x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, TA, dotProduct_comm]
  have hnorm_sq : dotProduct v (1 *ᵥ v) = ‖x‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [x, Real.norm_eq_abs, sq]
  calc
    dotProduct v (A *ᵥ v)
      = inner ℝ x (TA x) := hinner
    _ ≤ ‖x‖ * ‖TA x‖ := real_inner_le_norm x (TA x)
    _ ≤ ‖x‖ * (‖TA‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (TA.le_opNorm x) (norm_nonneg x)
    _ = ‖TA‖ * ‖x‖ ^ 2 := by ring
    _ = ‖TA‖ * dotProduct v (1 *ᵥ v) := by rw [hnorm_sq]

/-- Counterexample showing that the literal Eq. (24) with `‖A‖_2^2` (`σ²(A) ≤ ‖A‖_2^2 σ²(I)`)
fails even under all standing and local hypotheses of the paper (`A` positive definite,
confusion matrix `P = confusionMatrix volume p U` symmetric with `ρ_max < 1 / 2`, `s = 1`,
`q = (1 / 2, 1 / 2)`), where `P = I_2`, `A = (1 / 2) I_2`, and
`σ²(A) = 1 / 4 > 1 / 8 = ‖A‖_2^2 σ²(I)`. -/
theorem weighted_variance_sq_bound_counterexample :
    ∃ (p : Fin 2 → ℝ → ℝ) (U : Fin 2 → Set ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (q : Fin 2 → ℝ) (s : ℕ) (hq : IsPrevalence q)
      (hp : ∀ k, IsCondPDF volume (p k)) (hU : IsMeasurablePartition U),
      let P := confusionMatrix volume p U
      let hP := confusionMatrix_isLeftStochastic hp hU
      0 < s ∧ P.IsSymm ∧ A.PosDef ∧ A.PosSemidef ∧
        maxGershgorinRadius P < 1 / 2 ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * estimatorVariance P q s hq hP <
          weightedEstimatorVariance P A q s hq hP := by
  let p : Fin 2 → ℝ → ℝ :=
    ![fun x ↦ if 0 ≤ x ∧ x ≤ 1 then 1 else 0,
      fun x ↦ if 2 ≤ x ∧ x ≤ 3 then 1 else 0]
  let U : Fin 2 → Set ℝ := ![Set.Iic 1, Set.Ioi 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq : IsPrevalence q := by
    rw [isPrevalence_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [q]
  have hp_ind0 : p 0 = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp [p, Set.indicator, Set.mem_Icc]
  have hp_ind1 : p 1 = (Set.Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp [p, Set.indicator, Set.mem_Icc]
  have hcond_Icc : ∀ {a b : ℝ}, b - a = 1 →
      IsCondPDF volume ((Set.Icc a b).indicator fun _ ↦ (1 : ℝ)) := by
    intro a b hab
    rw [isCondPDF_iff]
    refine ⟨measurable_const.indicator measurableSet_Icc,
      fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, hab, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hp : ∀ k, IsCondPDF volume (p k) := by
    intro k
    fin_cases k
    · exact hp_ind0.symm ▸ hcond_Icc (by norm_num)
    · exact hp_ind1.symm ▸ hcond_Icc (by norm_num)
  have hU : IsMeasurablePartition U := by
    rw [isMeasurablePartition_iff]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases j
      · change MeasurableSet (Set.Iic (1 : ℝ)); exact measurableSet_Iic
      · change MeasurableSet (Set.Ioi (1 : ℝ)); exact measurableSet_Ioi
    · fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
      · exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx2 hx1
      · exact False.elim (hij rfl)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ≤ 1
      · exact ⟨0, hx⟩
      · exact ⟨1, lt_of_not_ge hx⟩
  have hP00 : confusionMatrix volume p U 0 0 = 1 := by
    rw [confusionMatrix_apply]
    change ∫ r in Set.Iic (1 : ℝ), p 0 r ∂volume = 1
    have hinter : Set.Iic (1 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.mpr fun _ hx ↦ hx.2
    rw [hp_ind0, setIntegral_indicator measurableSet_Icc, hinter, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc]
    norm_num
  have hP01 : confusionMatrix volume p U 0 1 = 0 := by
    rw [confusionMatrix_apply]
    change ∫ r in Set.Iic (1 : ℝ), p 1 r ∂volume = 0
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_le : x ≤ 1 := hx
    dsimp [p]; split_ifs with h
    · linarith
    · rfl
  have hP10 : confusionMatrix volume p U 1 0 = 0 := by
    rw [confusionMatrix_apply]
    change ∫ r in Set.Ioi (1 : ℝ), p 0 r ∂volume = 0
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_gt : 1 < x := hx
    dsimp [p]; split_ifs with h
    · linarith
    · rfl
  have hP11 : confusionMatrix volume p U 1 1 = 1 := by
    rw [confusionMatrix_apply]
    change ∫ r in Set.Ioi (1 : ℝ), p 1 r ∂volume = 1
    have hinter : Set.Ioi (1 : ℝ) ∩ Set.Icc 2 3 = Set.Icc 2 3 :=
      Set.inter_eq_right.mpr fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    rw [hp_ind1, setIntegral_indicator measurableSet_Icc, hinter, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc]
    norm_num
  have hP_eq : confusionMatrix volume p U = 1 := by
    ext j k
    fin_cases j <;> fin_cases k
    · change confusionMatrix volume p U 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [hP00, Matrix.one_apply_eq]
    · change confusionMatrix volume p U 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [hP01, Matrix.one_apply_ne (by decide)]
    · change confusionMatrix volume p U 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [hP10, Matrix.one_apply_ne (by decide)]
    · change confusionMatrix volume p U 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [hP11, Matrix.one_apply_eq]
  have hP1 : IsLeftStochastic (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (isLeftStochastic_iff_mem_colStochastic 1).mpr (one_mem _)
  have hsymm : (confusionMatrix volume p U).IsSymm := by
    rw [hP_eq]; exact Matrix.isSymm_one
  have hA_posDef : A.PosDef := by
    refine ⟨by ext i j; simp [A, Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
    have hinner : ∀ i xi, (x.sum fun j xj ↦ star xi * A i j * xj) =
        ∑ j, star xi * A i j * x j := fun i xi ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hexp : ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * A i j * x j =
        (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by
      simp [Fin.sum_univ_two, A]; ring
    rw [hexp]
    have hx0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hx0 with h0 | h1 <;> positivity
  have hA_posSemidef : A.PosSemidef := hA_posDef.posSemidef
  have hrho1 : maxGershgorinRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) < 1 / 2 := by
    rw [maxGershgorinRadius_lt_iff]
    intro j
    simp [gershgorinColRadius_apply]
  have hrho : maxGershgorinRadius (confusionMatrix volume p U) < 1 / 2 := by
    rw [hP_eq]
    exact hrho1
  have hA_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 1 / 2 := by
    refine (Matrix.toEuclideanCLM (𝕜 := ℝ) A).opNorm_le_bound (by norm_num) fun x ↦ ?_
    have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = (1 / 2 : ℝ) • x := by
      apply WithLp.ofLp_injective
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
      simp [A, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hAx, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hA_norm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 ≤ 1 / 4 := by
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2
        ≤ (1 / 2 : ℝ) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hA_norm
      _ = 1 / 4 := by norm_num
  have hvar_pos : 1 / 2 ≤ estimatorVariance (1 : Matrix (Fin 2) (Fin 2) ℝ) q 1 hq hP1 := by
    rw [law_of_total_variance_prevalence 1 hq hP1 hrho1,
      multinomial_freq_variance zero_lt_one hq hP1]
    have hnonneg : 0 ≤ ∫ ω, ∑ i, (prevalenceEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ω i -
        empiricalClassFreq 1 ω i) ^ 2 ∂sampleMeasure 1 hq hP1 :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hmult : ∑ j : Fin 2, q j * (1 - q j) / (1 : ℕ) = 1 / 2 := by
      simp [q]
      norm_num
    linarith
  have hwvar : weightedEstimatorVariance (1 : Matrix (Fin 2) (Fin 2) ℝ) A q 1 hq hP1 =
      (1 / 2 : ℝ) * estimatorVariance (1 : Matrix (Fin 2) (Fin 2) ℝ) q 1 hq hP1 := by
    rw [weightedEstimatorVariance_def, estimatorVariance_def, weightedEstimatorVariance_def,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hev_congr : ∀ {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : IsLeftStochastic P₁)
      (h₂ : IsLeftStochastic P₂), P₁ = P₂ →
      estimatorVariance P₁ q 1 hq h₁ = estimatorVariance P₂ q 1 hq h₂ := by
    rintro P₁ P₂ h₁ h₂ rfl
    rfl
  have hwv_congr : ∀ {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : IsLeftStochastic P₁)
      (h₂ : IsLeftStochastic P₂), P₁ = P₂ →
      weightedEstimatorVariance P₁ A q 1 hq h₁ = weightedEstimatorVariance P₂ A q 1 hq h₂ := by
    rintro P₁ P₂ h₁ h₂ rfl
    rfl
  refine ⟨p, U, A, q, 1, hq, hp, hU, zero_lt_one, hsymm, hA_posDef, hA_posSemidef, hrho, ?_⟩
  rw [hev_congr _ hP1 hP_eq, hwv_congr _ hP1 hP_eq, hwvar]
  nlinarith

/-! ### Corollary 2 and Remark 8: Symmetric Confusion Matrices and Excess Uncertainty -/

/-- **Corollary 2** (`eq:tightinequality`, Section 3, Eq. 25): Sharper variance bound when the
confusion matrix `P` is symmetric, removing a factor of `c = Fintype.card ι`. -/
theorem symmetric_variance_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (hsymm : P.IsSymm) :
    estimatorVariance P q s hq hP ≤
      (2 * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2) +
      ∑ j, q j * (1 - q j) / (s : ℝ) := by
  have hsymm_bound := estimatorVariance_le_of_l2OpNorm_inv_sq_le hc hs hq hP hrho
    (hP.l2OpNorm_inv_sq_le_of_isSymm hrho hsymm)
  refine hsymm_bound.trans_eq ?_
  congr 1
  field_simp

/-- General excess uncertainty `ε_{ρ_max}` due to class overlap (Remark 8, Eq. 27a). -/
@[nolint defsWithUnderscore]
noncomputable def epsRhoMaxGeneral {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (s : ℕ) : ℝ :=
  (2 * (Fintype.card ι : ℝ) * maxGershgorinRadius P -
    ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
    ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2)

/-- Unfolding lemma for `epsRhoMaxGeneral`. -/
lemma epsRhoMaxGeneral_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (s : ℕ) :
    epsRhoMaxGeneral P s =
      (2 * (Fintype.card ι : ℝ) * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2) := by
  rfl

/-- Symmetric-matrix excess uncertainty `ϵ_{ρ_max}` due to class overlap (Remark 8, Eq. 27a). -/
@[nolint defsWithUnderscore]
noncomputable def epsRhoMaxSymm {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (s : ℕ) : ℝ :=
  (2 * maxGershgorinRadius P -
    ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
    ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2)

/-- Unfolding lemma for `epsRhoMaxSymm`. -/
lemma epsRhoMaxSymm_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (s : ℕ) :
    epsRhoMaxSymm P s =
      (2 * maxGershgorinRadius P -
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
        ((s : ℝ) * (1 - 2 * maxGershgorinRadius P) ^ 2) := by
  rfl

/-- General total variance upper bound `ε_σ` (Remark 8, Eq. 27b). -/
@[nolint defsWithUnderscore]
noncomputable def epsSigmaGeneral {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) : ℝ :=
  epsRhoMaxGeneral P s + ∑ j, q j * (1 - q j) / (s : ℝ)

/-- Unfolding lemma for `epsSigmaGeneral`. -/
lemma epsSigmaGeneral_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) :
    epsSigmaGeneral P q s = epsRhoMaxGeneral P s + ∑ j, q j * (1 - q j) / (s : ℝ) := by
  rfl

/-- Symmetric-matrix total variance upper bound `ϵ_σ` (Remark 8, Eq. 27b). -/
@[nolint defsWithUnderscore]
noncomputable def epsSigmaSymm {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) : ℝ :=
  epsRhoMaxSymm P s + ∑ j, q j * (1 - q j) / (s : ℝ)

/-- Unfolding lemma for `epsSigmaSymm`. -/
lemma epsSigmaSymm_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) :
    epsSigmaSymm P q s = epsRhoMaxSymm P s + ∑ j, q j * (1 - q j) / (s : ℝ) := by
  rfl

/-- Relation `ϵ_{ρ_max} = ε_{ρ_max} / c` (Remark 8, Eq. 27a). -/
lemma epsRhoMaxSymm_eq_div_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (s : ℕ) :
    epsRhoMaxSymm P s = epsRhoMaxGeneral P s / (Fintype.card ι : ℝ) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [epsRhoMaxSymm_def, epsRhoMaxGeneral_def]
  field_simp [hc]

/-- Expansion of `ε_σ` (Remark 8, Eq. 27b). -/
lemma epsSigmaGeneral_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) :
    epsSigmaGeneral P q s = epsRhoMaxGeneral P s + ∑ j, q j * (1 - q j) / (s : ℝ) :=
  epsSigmaGeneral_def P q s

/-- Expansion of `ϵ_σ` (Remark 8, Eq. 27b). -/
lemma epsSigmaSymm_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (s : ℕ) :
    epsSigmaSymm P q s = epsRhoMaxSymm P s + ∑ j, q j * (1 - q j) / (s : ℝ) :=
  epsSigmaSymm_def P q s

/-- Lemma 1 restated in terms of `epsSigmaGeneral`. -/
theorem variance_bound_le_epsSigmaGeneral {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) :
    estimatorVariance P q s hq hP ≤ epsSigmaGeneral P q s := by
  simpa [epsSigmaGeneral_def, epsRhoMaxGeneral_def] using variance_bound hc hs hq hP hrho

/-- Corollary 2 restated in terms of `epsSigmaSymm`. -/
theorem symmetric_variance_bound_le_epsSigmaSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s)
    {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (hsymm : P.IsSymm) :
    estimatorVariance P q s hq hP ≤ epsSigmaSymm P q s := by
  simpa [epsSigmaSymm_def, epsRhoMaxSymm_def] using
    symmetric_variance_bound hc hs hq hP hrho hsymm

/-- Mean-square convergence of the unweighted prevalence estimator as `s → ∞` (Section 2,
line 178). -/
theorem tendsto_estimatorVariance_atTop {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 2 ≤ Fintype.card ι) {q : ι → ℝ} (hq : IsPrevalence q)
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (hrho : maxGershgorinRadius P < 1 / 2) :
    Filter.Tendsto (fun s : ℕ ↦ estimatorVariance P q s hq hP) Filter.atTop (nhds 0) := by
  let C : ℝ :=
    (2 * (Fintype.card ι : ℝ) * maxGershgorinRadius P -
      ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) - 1)) * maxGershgorinRadius P ^ 2) /
      (1 - 2 * maxGershgorinRadius P) ^ 2 +
    ∑ j, q j * (1 - q j)
  have hbound : ∀ᶠ s : ℕ in Filter.atTop,
      estimatorVariance P q s hq hP ≤ C / (s : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    have hle := variance_bound_le_epsSigmaGeneral hc hs_pos hq hP hrho
    refine hle.trans_eq ?_
    rw [epsSigmaGeneral_def, epsRhoMaxGeneral_def, ← Finset.sum_div]
    dsimp [C]
    rw [add_div, div_div, mul_comm ((1 - 2 * maxGershgorinRadius P) ^ 2) (s : ℝ)]
  have hnonneg : ∀ᶠ s : ℕ in Filter.atTop,
      (0 : ℝ) ≤ estimatorVariance P q s hq hP :=
    Filter.Eventually.of_forall fun s ↦ estimatorVariance_nonneg P q s hq hP
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C) hnonneg hbound

/-- Mean-square convergence of the weighted prevalence estimator as `s → ∞` for any positive
semidefinite weighting matrix `A` (Section 2, line 178). -/
theorem tendsto_weightedEstimatorVariance_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hc : 2 ≤ Fintype.card ι) (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    {q : ι → ℝ} (hq : IsPrevalence q) {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) :
    Filter.Tendsto (fun s : ℕ ↦ weightedEstimatorVariance P A q s hq hP)
      Filter.atTop (nhds 0) := by
  have hbound_lim : Filter.Tendsto
      (fun s : ℕ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * estimatorVariance P q s hq hP)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_estimatorVariance_atTop hc hq hP hrho)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
    (fun s ↦ weightedEstimatorVariance_nonneg_of_posSemidef P A hA q s hq hP)
    (fun s ↦ weighted_variance_bound P A q s hq hP)

end Papers.arxiv_2508_01065
