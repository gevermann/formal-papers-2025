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

public import TauCeti.Probability.Distributions.Multinomial.Moments
public import Papers.arxiv_2507_19294.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Multinomial.Aggregation

/-!
# Means, Covariances, and Variance Comparison for BLUE and Inclusion-Probability Estimators

This module formalizes the moment, covariance, non-positive-semidefinite dominance, and diagonal
variance comparison results from Section "Calculation of means and covariances" of Bastiaan J.
Braams, *A Better Linear Unbiased Estimator for Averages over Discrete Structures*
(`arXiv:2507.19294v1`, `main.tex`, lines 199–274), together with
density-of-states bijection invariance (line 279).

## Main declarations

- `Papers.arxiv_2507_19294.samplingLaw`,
  `Papers.arxiv_2507_19294.sum_multinomialWeight_eq_totalMass_pow`: multinomial count-vector
  law and multinomial normalization identity $\sum_{c : \sum_i c(i) = N} \binom{N}{c} p^c = Z^N$.
- `Papers.arxiv_2507_19294.blueCovEntry`,
  `Papers.arxiv_2507_19294.integral_count_div_samplingLaw`,
  `Papers.arxiv_2507_19294.integral_blueEstimator_samplingLaw`,
  `Papers.arxiv_2507_19294.cov_count_div_samplingLaw`,
  `Papers.arxiv_2507_19294.integral_count_mul_div_samplingLaw`,
  `Papers.arxiv_2507_19294.sum_blueCovEntry_eq_zero`,
  `Papers.arxiv_2507_19294.variance_blueEstimator_one`: unbiasedness, covariance matrix
  `eq:covblue`, and constant-observable exactness of the classical BLUE estimator.
- `Papers.arxiv_2507_19294.integral_ind_count_eq_zero`,
  `Papers.arxiv_2507_19294.integral_ind_one_le_count`,
  `Papers.arxiv_2507_19294.integral_ind_count_eq_zero_and_eq_zero`,
  `Papers.arxiv_2507_19294.integral_ind_one_le_count_and_one_le_count`: single and pairwise
  inclusion probabilities $q(i)$ and $\mathbb{P}(1 \le c(i) \wedge 1 \le c(j))$.
- `Papers.arxiv_2507_19294.htCovEntry`,
  `Papers.arxiv_2507_19294.integral_htWeight_div_samplingLaw`,
  `Papers.arxiv_2507_19294.integral_htEstimator_samplingLaw`,
  `Papers.arxiv_2507_19294.integral_htWeight_mul_samplingLaw`,
  `Papers.arxiv_2507_19294.cov_htWeight_div_samplingLaw`,
  `Papers.arxiv_2507_19294.integral_htWeight_mul_div_samplingLaw`,
  `Papers.arxiv_2507_19294.htCovEntry_nonpos_of_ne`: unbiasedness, second moments, and covariance
  matrix `eq:covnew` of the proposed Horvitz--Thompson inclusion-probability estimator.
- `Papers.arxiv_2507_19294.variance_htEstimator_one_pos_of_two_pos`,
  `Papers.arxiv_2507_19294.not_htCovEntry_psd_le_blueCovEntry`: positive variance of the proposed
  estimator on constant observables and failure of Loewner PSD dominance over BLUE.
- `Papers.arxiv_2507_19294.blueCovEntry_diag`, `Papers.arxiv_2507_19294.htCovEntry_diag`,
  `Papers.arxiv_2507_19294.htCovEntry_diag_eq`,
  `Papers.arxiv_2507_19294.htCovEntry_diag_le_blueCovEntry_diag`,
  `Papers.arxiv_2507_19294.htCovEntry_diag_lt_blueCovEntry_diag`,
  `Papers.arxiv_2507_19294.tendsto_htCovEntry_diag_div_blueCovEntry_diag_nhdsWithin_zero`,
  `Papers.arxiv_2507_19294.htCovEntry_diag_le_exp_bound`: pointwise diagonal variance dominance
  of the proposed estimator over BLUE, small-mass asymptotic equivalence to BLUE, and large-mass
  exponential variance decay.
- `Papers.arxiv_2507_19294.normIterMap_equiv`, `Papers.arxiv_2507_19294.blueEstimator_equiv`,
  `Papers.arxiv_2507_19294.htEstimator_equiv`: density-of-states bijection invariance.

## Source correspondence

- Multinomial identity & BLUE mean/covariance (`main.tex`,
  lines 203–226, `eq:covblue`): `samplingLaw`, `sum_multinomialWeight_eq_totalMass_pow`,
  `integral_count_div_samplingLaw`, `integral_blueEstimator_samplingLaw`, `blueCovEntry`,
  `cov_count_div_samplingLaw`, `integral_count_mul_div_samplingLaw`, `sum_blueCovEntry_eq_zero`,
  `variance_blueEstimator_one`.
- Proposed estimator mean/covariance (`main.tex`, lines 228–259, `eq:covnew`):
  `integral_ind_count_eq_zero`, `integral_ind_one_le_count`,
  `integral_ind_count_eq_zero_and_eq_zero`, `integral_ind_one_le_count_and_one_le_count`,
  `integral_htWeight_div_samplingLaw`, `integral_htEstimator_samplingLaw`,
  `integral_htWeight_mul_samplingLaw`, `htCovEntry`, `cov_htWeight_div_samplingLaw`,
  `integral_htWeight_mul_div_samplingLaw`, `htCovEntry_nonpos_of_ne`.
- Non-PSD dominance & diagonal variance bounds/asymptotics (`main.tex`, lines 261–273):
  `variance_htEstimator_one_pos_of_two_pos`, `not_htCovEntry_psd_le_blueCovEntry`,
  `blueCovEntry_diag`, `htCovEntry_diag`, `htCovEntry_diag_eq`,
  `htCovEntry_diag_le_blueCovEntry_diag`, `htCovEntry_diag_lt_blueCovEntry_diag`,
  `tendsto_htCovEntry_diag_div_blueCovEntry_diag_nhdsWithin_zero`, `htCovEntry_diag_le_exp_bound`.
- Density-of-states bijection invariance (`main.tex`, line 279):
  `normIterMap_equiv`, `blueEstimator_equiv`, `htEstimator_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2507_19294

section SamplingLaw

variable {D : Type*} [Fintype D]

/-- Canonical multinomial probability measure on count vectors `c : D → ℕ` induced by `N`
independent draws from `p / totalMass p`. -/
def samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p) (N : ℕ) :
    Measure (D → ℕ) :=
  TauCeti.Probability.multinomialMeasure N (normalizedSimplex hp hZ)

/-- Definitional expansion of `samplingLaw`. -/
theorem samplingLaw_def {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p) (N : ℕ) :
    samplingLaw hp hZ N = TauCeti.Probability.multinomialMeasure N (normalizedSimplex hp hZ) :=
  rfl

/-- `samplingLaw` is a probability measure. -/
theorem isProbabilityMeasure_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) : IsProbabilityMeasure (samplingLaw hp hZ N) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N (normalizedSimplex hp hZ)

/-- Every function `g : (D → ℕ) → ℝ` is integrable under `samplingLaw`. -/
theorem integrable_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p) (N : ℕ)
    (g : (D → ℕ) → ℝ) : Integrable g (samplingLaw hp hZ N) :=
  TauCeti.Probability.integrable_multinomialMeasure g N (normalizedSimplex hp hZ)

/-- Every function `g : (D → ℕ) → ℝ` belongs to `MemLp g 2 (samplingLaw hp hZ N)`. -/
theorem memLp_two_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p) (N : ℕ)
    (g : (D → ℕ) → ℝ) : MemLp g 2 (samplingLaw hp hZ N) :=
  (memLp_two_iff_integrable_sq_norm (integrable_samplingLaw hp hZ N g).aestronglyMeasurable).mpr
    (integrable_samplingLaw hp hZ N fun c ↦ ‖g c‖ ^ 2)

/-- Evaluation of any expectation under `samplingLaw` as a finite multinomial sum over
`Finset.piAntidiag Finset.univ N`. -/
theorem integral_samplingLaw [DecidableEq D] {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (N : ℕ) (g : (D → ℕ) → ℝ) :
    ∫ c : D → ℕ, g c ∂samplingLaw hp hZ N =
      ∑ c ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c * g c := by
  rw [samplingLaw_def]
  convert TauCeti.Probability.integral_multinomialMeasure g N (normalizedSimplex hp hZ)

/-- Real measure of any set `s : Set (D → ℕ)` under `samplingLaw` as a finite multinomial sum. -/
theorem probReal_samplingLaw [DecidableEq D] {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (N : ℕ) (s : Set (D → ℕ)) :
    (samplingLaw hp hZ N).real s =
      ∑ c ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          s.indicator 1 c := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := s)), integral_samplingLaw]

/-- Multinomial normalization identity:
$$\sum_{c : \sum_i c(i) = N} \binom{N}{c} \prod_{i \in D} p(i)^{c(i)} = Z^N.$$ -/
theorem sum_multinomialWeight_eq_totalMass_pow [DecidableEq D] (p : D → ℝ) (N : ℕ) :
    ∑ c ∈ Finset.piAntidiag Finset.univ N,
      (Nat.multinomial Finset.univ c : ℝ) * ∏ i : D, p i ^ c i = (totalMass p) ^ N := by
  rw [totalMass_def, Finset.sum_pow_eq_sum_piAntidiag]

end SamplingLaw

section CovDefinitions

variable {D : Type*}

/-- Closed-form covariance entry $\mathrm{Cov}(c(i)/N, c(j)/N)$ of the classical BLUE estimator:
$$N^{-1}\left(\delta(i, j) \frac{p(i)}{Z}\left(1 - \frac{p(i)}{Z}\right) -
  (1 - \delta(i, j)) \frac{p(i) p(j)}{Z^2}\right).$$ -/
def blueCovEntry (p : D → ℝ) (Z : ℝ) (N : ℕ) (i j : D) : ℝ :=
  (N : ℝ)⁻¹ * (Set.indicator {i} (fun _ ↦ (p i / Z) * (1 - p i / Z)) j -
    Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / Z ^ 2) j)

/-- Definitional expansion of `blueCovEntry`. -/
theorem blueCovEntry_def (p : D → ℝ) (Z : ℝ) (N : ℕ) (i j : D) :
    blueCovEntry p Z N i j =
      (N : ℝ)⁻¹ * (Set.indicator {i} (fun _ ↦ (p i / Z) * (1 - p i / Z)) j -
        Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / Z ^ 2) j) :=
  rfl

/-- Diagonal entry of `blueCovEntry`:
$\mathrm{Var}(c(i)/N) = N^{-1} (p(i)/Z)(1 - p(i)/Z)$. -/
theorem blueCovEntry_diag (p : D → ℝ) (Z : ℝ) (N : ℕ) (i : D) :
    blueCovEntry p Z N i i = (N : ℝ)⁻¹ * (p i / Z) * (1 - p i / Z) := by
  rw [blueCovEntry_def, Set.indicator_of_mem (Set.mem_singleton i),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton i)), sub_zero, mul_assoc]

/-- Off-diagonal entry of `blueCovEntry` (`i ≠ j`):
$\mathrm{Cov}(c(i)/N, c(j)/N) = -N^{-1} p(i) p(j) / Z^2$. -/
theorem blueCovEntry_of_ne (p : D → ℝ) (Z : ℝ) (N : ℕ) {i j : D} (hij : i ≠ j) :
    blueCovEntry p Z N i j = -((N : ℝ)⁻¹ * ((p i * p j) / Z ^ 2)) := by
  rw [blueCovEntry_def, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hij.symm),
    Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hij.symm), zero_sub, mul_neg]

/-- Closed-form covariance entry $\mathrm{Cov}(w(i)/Z, w(j)/Z)$ of the proposed
Horvitz--Thompson inclusion-probability estimator (`eq:covnew`):
$$\delta(i, j) \left(\frac{p(i)}{Z}\right)^2 \left(\frac{1}{q(i)} - 1\right) -
  (1 - \delta(i, j)) \frac{p(i) p(j) / Z^2}{q(i) q(j)}
    \left(\left(1 - \frac{p(i)}{Z} - \frac{p(j)}{Z} + \frac{p(i) p(j)}{Z^2}\right)^N -
      \left(1 - \frac{p(i)}{Z} - \frac{p(j)}{Z}\right)^N\right).$$ -/
def htCovEntry (p : D → ℝ) (Z : ℝ) (N : ℕ) (i j : D) : ℝ :=
  Set.indicator {i} (fun _ ↦ (p i / Z) ^ 2 * ((inclusionProb p Z N i)⁻¹ - 1)) j -
    Set.indicator ({i}ᶜ) (fun _ ↦
      (((p i * p j) / Z ^ 2) / (inclusionProb p Z N i * inclusionProb p Z N j)) *
        ((1 - p i / Z - p j / Z + p i * p j / Z ^ 2) ^ N - (1 - p i / Z - p j / Z) ^ N)) j

/-- Definitional expansion of `htCovEntry`. -/
theorem htCovEntry_def (p : D → ℝ) (Z : ℝ) (N : ℕ) (i j : D) :
    htCovEntry p Z N i j =
      Set.indicator {i} (fun _ ↦ (p i / Z) ^ 2 * ((inclusionProb p Z N i)⁻¹ - 1)) j -
        Set.indicator ({i}ᶜ) (fun _ ↦
          (((p i * p j) / Z ^ 2) / (inclusionProb p Z N i * inclusionProb p Z N j)) *
            ((1 - p i / Z - p j / Z + p i * p j / Z ^ 2) ^ N - (1 - p i / Z - p j / Z) ^ N)) j :=
  rfl

/-- Diagonal entry of `htCovEntry`:
$\mathrm{Var}(w(i)/Z) = (p(i)/Z)^2 (1/q(i) - 1)$. -/
theorem htCovEntry_diag (p : D → ℝ) (Z : ℝ) (N : ℕ) (i : D) :
    htCovEntry p Z N i i = (p i / Z) ^ 2 * ((inclusionProb p Z N i)⁻¹ - 1) := by
  rw [htCovEntry_def, Set.indicator_of_mem (Set.mem_singleton i),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton i)), sub_zero]

/-- Expanded diagonal formula for `htCovEntry` when `0 < p i ≤ Z`, `0 < Z`, and `1 ≤ N`:
$\mathrm{Var}(w(i)/Z) = (p(i)/Z)^2 (1 - p(i)/Z)^N / (1 - (1 - p(i)/Z)^N)$. -/
theorem htCovEntry_diag_eq {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) {N : ℕ} (hN : 1 ≤ N) {i : D}
    (hp0 : 0 < p i) (hpZ : p i ≤ Z) :
    htCovEntry p Z N i i =
      (p i / Z) ^ 2 * (1 - p i / Z) ^ N / (1 - (1 - p i / Z) ^ N) := by
  have hq_pos : 0 < inclusionProb p Z N i := inclusionProb_pos hZ hN hp0 hpZ
  rw [htCovEntry_diag, inclusionProb_def]
  rw [inclusionProb_def] at hq_pos
  generalize (1 - p i / Z) ^ N = u at hq_pos ⊢
  have hrew : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [hq_pos.ne']
    ring
  rw [hrew, ← mul_div_assoc]

/-- Off-diagonal entry of `htCovEntry` (`i ≠ j`). -/
theorem htCovEntry_of_ne (p : D → ℝ) (Z : ℝ) (N : ℕ) {i j : D} (hij : i ≠ j) :
    htCovEntry p Z N i j =
      -(((p i * p j) / Z ^ 2) / (inclusionProb p Z N i * inclusionProb p Z N j)) *
        ((1 - p i / Z - p j / Z + p i * p j / Z ^ 2) ^ N - (1 - p i / Z - p j / Z) ^ N) := by
  rw [htCovEntry_def, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hij.symm),
    Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hij.symm), zero_sub, neg_mul]

/-- Pointwise diagonal variance dominance (`main.tex`, lines 268–269):
for every `1 ≤ N`, `0 < Z`, and `0 ≤ p i ≤ Z`,
$$\mathrm{Var}(w(i)/Z) \le \mathrm{Var}(c(i)/N).$$ -/
theorem htCovEntry_diag_le_blueCovEntry_diag {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) {N : ℕ}
    (hN : 1 ≤ N) (i : D) (hp0 : 0 ≤ p i) (hpZ : p i ≤ Z) :
    htCovEntry p Z N i i ≤ blueCovEntry p Z N i i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [blueCovEntry_diag]
  rcases eq_or_lt_of_le hp0 with hpi0 | hpi_pos
  · rw [htCovEntry_diag]
    simp [← hpi0]
  · rcases eq_or_lt_of_le hpZ with rfl | hpi_lt
    · rw [htCovEntry_diag_eq hZ hN hpi_pos le_rfl, div_self hZ.ne', sub_self,
        zero_pow (by omega), mul_zero, zero_div, mul_zero]
    · rw [htCovEntry_diag_eq hZ hN hpi_pos hpZ]
      let π : ℝ := p i / Z
      let u : ℝ := 1 - π
      have hπ0 : 0 < π := div_pos hpi_pos hZ
      have hπ1 : π < 1 := (div_lt_one hZ).mpr hpi_lt
      have hu0 : 0 < u := sub_pos.mpr hπ1
      have hu1 : u < 1 := sub_lt_self 1 hπ0
      have hgeom : 1 - u ^ N = (∑ k ∈ Finset.range N, u ^ k) * π := by
        simpa [u] using (geom_sum_mul_neg u N).symm
      have hS_pos : 0 < ∑ k ∈ Finset.range N, u ^ k :=
        Finset.sum_pos (fun k _ ↦ pow_pos hu0 k) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hsum_ge : (N : ℝ) * u ^ (N - 1) ≤ ∑ k ∈ Finset.range N, u ^ k := by
        calc (N : ℝ) * u ^ (N - 1) = ∑ _k ∈ Finset.range N, u ^ (N - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range N, u ^ k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt : k < N := Finset.mem_range.mp hk
              exact pow_le_pow_of_le_one hu0.le hu1.le (by omega)
      have huN : u ^ N = u ^ (N - 1) * u := by
        rw [← pow_succ, Nat.sub_add_cancel hN]
      change π ^ 2 * u ^ N / (1 - u ^ N) ≤ (N : ℝ)⁻¹ * π * u
      rw [hgeom, div_le_iff₀ (mul_pos hS_pos hπ0), huN]
      have hmul_id : ((N : ℝ)⁻¹ * π * u) * ((∑ k ∈ Finset.range N, u ^ k) * π) =
          π ^ 2 * u * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u ^ k) := by ring
      have hlhs_id : π ^ 2 * (u ^ (N - 1) * u) = π ^ 2 * u * u ^ (N - 1) := by ring
      rw [hmul_id, hlhs_id]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg π) hu0.le)
      rw [le_inv_mul_iff₀ hNpos]
      exact hsum_ge

/-- Strict diagonal variance reduction (`main.tex`, lines 268–269):
for `2 ≤ N` and `0 < p i < Z`,
$$\mathrm{Var}(w(i)/Z) < \mathrm{Var}(c(i)/N).$$ -/
theorem htCovEntry_diag_lt_blueCovEntry_diag {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) {N : ℕ}
    (hN : 2 ≤ N) (i : D) (hp0 : 0 < p i) (hpZ : p i < Z) :
    htCovEntry p Z N i i < blueCovEntry p Z N i i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [blueCovEntry_diag, htCovEntry_diag_eq hZ (by omega) hp0 hpZ.le]
  let π : ℝ := p i / Z
  let u : ℝ := 1 - π
  have hπ0 : 0 < π := div_pos hp0 hZ
  have hπ1 : π < 1 := (div_lt_one hZ).mpr hpZ
  have hu0 : 0 < u := sub_pos.mpr hπ1
  have hu1 : u < 1 := sub_lt_self 1 hπ0
  have hgeom : 1 - u ^ N = (∑ k ∈ Finset.range N, u ^ k) * π := by
    simpa [u] using (geom_sum_mul_neg u N).symm
  have hS_pos : 0 < ∑ k ∈ Finset.range N, u ^ k :=
    Finset.sum_pos (fun k _ ↦ pow_pos hu0 k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_gt : (N : ℝ) * u ^ (N - 1) < ∑ k ∈ Finset.range N, u ^ k := by
    calc (N : ℝ) * u ^ (N - 1) = ∑ _k ∈ Finset.range N, u ^ (N - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < ∑ k ∈ Finset.range N, u ^ k := by
          refine Finset.sum_lt_sum (fun k hk ↦ ?_)
            ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          · have hk_lt : k < N := Finset.mem_range.mp hk
            exact pow_le_pow_of_le_one hu0.le hu1.le (by omega)
          · simpa using pow_lt_pow_right_of_lt_one₀ hu0 hu1 (show 0 < N - 1 by omega)
  have huN : u ^ N = u ^ (N - 1) * u := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  change π ^ 2 * u ^ N / (1 - u ^ N) < (N : ℝ)⁻¹ * π * u
  rw [hgeom, div_lt_iff₀ (mul_pos hS_pos hπ0), huN]
  have hmul_id : ((N : ℝ)⁻¹ * π * u) * ((∑ k ∈ Finset.range N, u ^ k) * π) =
      π ^ 2 * u * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u ^ k) := by ring
  have hlhs_id : π ^ 2 * (u ^ (N - 1) * u) = π ^ 2 * u * u ^ (N - 1) := by ring
  rw [hmul_id, hlhs_id]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (sq_pos_of_pos hπ0) hu0)
  rw [lt_inv_mul_iff₀ hNpos]
  exact hsum_gt

/-- Large-mass exponential variance bound (`main.tex`, line 271): for `1 ≤ N` and `0 < p i < Z`,
$$\mathrm{Var}(w(i)/Z) \le \frac{(p(i)/Z)^2}{1 - (1 - p(i)/Z)^N} \exp(-N p(i) / Z).$$ -/
theorem htCovEntry_diag_le_exp_bound {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) {N : ℕ} (hN : 1 ≤ N)
    {i : D} (hp0 : 0 < p i) (hpZ : p i < Z) :
    htCovEntry p Z N i i ≤
      ((p i / Z) ^ 2 / (1 - (1 - p i / Z) ^ N)) * Real.exp (-((N : ℝ) * (p i / Z))) := by
  rw [htCovEntry_diag_eq hZ hN hp0 hpZ.le]
  have hq_pos : 0 < 1 - (1 - p i / Z) ^ N := inclusionProb_pos hZ hN hp0 hpZ.le
  have h1_nonneg : 0 ≤ 1 - p i / Z := sub_nonneg.mpr ((div_le_one hZ).mpr hpZ.le)
  have hpow_le : (1 - p i / Z) ^ N ≤ Real.exp (-((N : ℝ) * (p i / Z))) := by
    calc (1 - p i / Z) ^ N ≤ (Real.exp (-(p i / Z))) ^ N :=
          pow_le_pow_left₀ h1_nonneg (Real.one_sub_le_exp_neg (p i / Z)) N
      _ = Real.exp ((N : ℝ) * -(p i / Z)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((N : ℝ) * (p i / Z))) := by ring_nf
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg (p i / Z))) hq_pos.le

end CovDefinitions

section BlueMoments

variable {D : Type*} [Fintype D]

/-- Unbiasedness of normalized sample frequencies: $\mathbb{E}[c(i) / N] = p(i) / Z$ for `1 ≤ N`. -/
theorem integral_count_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (i : D) :
    ∫ c : D → ℕ, (c i : ℝ) / (N : ℝ) ∂samplingLaw hp hZ N = p i / totalMass p := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [samplingLaw_def]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, TauCeti.Probability.integral_cast_apply_multinomialMeasure,
    normalizedSimplex_weights]
  field_simp [hN0]

/-- Unbiasedness of the classical BLUE estimator:
$\mathbb{E}[\mathrm{blueEstimator}\; N\; c\; f] = \bar f$ for `1 ≤ N`. -/
theorem integral_blueEstimator_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (f : D → ℝ) :
    ∫ c : D → ℕ, blueEstimator N c f ∂samplingLaw hp hZ N = weightedAvg p f := by
  classical
  rw [integral_samplingLaw]
  simp_rw [blueEstimator_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : D,
      (∑ c ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          ((N : ℝ)⁻¹ * ((c i : ℝ) * f i))) =
      (p i / totalMass p) * f i := fun i ↦ by
    have hpull : ∀ c : D → ℕ,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          ((N : ℝ)⁻¹ * ((c i : ℝ) * f i)) =
        (TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          ((c i : ℝ) / (N : ℝ))) * f i := fun c ↦ by ring
    simp_rw [hpull, ← Finset.sum_mul, ← integral_samplingLaw hp hZ N,
      integral_count_div_samplingLaw hp hZ hN i]
  simp_rw [hterm, weightedAvg_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hZ.ne']

/-- Covariance of normalized sample counts (`eq:covblue`):
$\mathrm{Cov}(c(i)/N, c(j)/N) = \mathrm{blueCovEntry}\; p\; Z\; N\; i\; j$ for `1 ≤ N`. -/
theorem cov_count_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (i j : D) :
    cov[fun c : D → ℕ ↦ (c i : ℝ) / (N : ℝ), fun c ↦ (c j : ℝ) / (N : ℝ);
      samplingLaw hp hZ N] = blueCovEntry p (totalMass p) N i j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hrew1 : (fun c : D → ℕ ↦ (c i : ℝ) / (N : ℝ)) = fun c ↦ (N : ℝ)⁻¹ * (c i : ℝ) := by
    ext c; rw [div_eq_mul_inv, mul_comm]
  have hrew2 : (fun c : D → ℕ ↦ (c j : ℝ) / (N : ℝ)) = fun c ↦ (N : ℝ)⁻¹ * (c j : ℝ) := by
    ext c; rw [div_eq_mul_inv, mul_comm]
  rw [hrew1, hrew2, covariance_const_mul_left, covariance_const_mul_right, samplingLaw_def,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [normalizedSimplex_weights]
  by_cases hij : i = j
  · subst j
    rw [blueCovEntry_diag]
    simp only [ite_true]
    field_simp [hN0, hZ.ne']
  · rw [blueCovEntry_of_ne p (totalMass p) N hij]
    simp only [hij, ite_false]
    field_simp [hN0, hZ.ne']
    ring

/-- Explicit second-moment formula for BLUE (`eq:covblue`):
$\mathbb{E}[c(i) c(j) / N^2] - p(i) p(j) / Z^2 = \mathrm{blueCovEntry}\; p\; Z\; N\; i\; j$. -/
theorem integral_count_mul_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (i j : D) :
    (∫ c : D → ℕ, (c i : ℝ) * (c j : ℝ) / (N : ℝ) ^ 2 ∂samplingLaw hp hZ N) -
      (p i * p j) / (totalMass p) ^ 2 = blueCovEntry p (totalMass p) N i j := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hcov := cov_count_div_samplingLaw hp hZ hN i j
  rw [covariance_eq_sub (memLp_two_samplingLaw hp hZ N _) (memLp_two_samplingLaw hp hZ N _),
    integral_count_div_samplingLaw hp hZ hN i,
    integral_count_div_samplingLaw hp hZ hN j] at hcov
  have hmul : ((fun c : D → ℕ ↦ (c i : ℝ) / (N : ℝ)) * fun c : D → ℕ ↦ (c j : ℝ) / (N : ℝ)) =
      fun c : D → ℕ ↦ (c i : ℝ) * (c j : ℝ) / (N : ℝ) ^ 2 := by
    ext c; dsimp; ring
  rw [hmul] at hcov
  have hprod : (p i / totalMass p) * (p j / totalMass p) =
      (p i * p j) / (totalMass p) ^ 2 := by ring
  linarith

/-- Sanity check on `eq:covblue`: the sum of all BLUE covariance matrix entries over `i, j ∈ D`
vanishes whenever `totalMass p ≠ 0`. -/
theorem sum_blueCovEntry_eq_zero {p : D → ℝ} (hZ : totalMass p ≠ 0) (N : ℕ) :
    ∑ i : D, ∑ j : D, blueCovEntry p (totalMass p) N i j = 0 := by
  classical
  simp_rw [blueCovEntry_def, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hdiag_ind : ∀ i : D,
      (∑ j : D, Set.indicator {i} (fun _ ↦ (p i / totalMass p) * (1 - p i / totalMass p)) j) =
      (p i / totalMass p) * (1 - p i / totalMass p) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Set.indicator_of_mem (Set.mem_singleton i)]
    have herase : ∑ j ∈ Finset.univ.erase i,
        Set.indicator {i} (fun _ ↦ (p i / totalMass p) * (1 - p i / totalMass p)) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Finset.ne_of_mem_erase hj)) _
    rw [herase, add_zero]
  simp_rw [hdiag_ind]
  have hdiag : ∑ i : D, (p i / totalMass p) * (1 - p i / totalMass p) =
      1 - ∑ i : D, (p i / totalMass p) ^ 2 := by
    simp_rw [mul_sub, mul_one, sq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← totalMass_def, div_self hZ]
  have hoff : ∑ i : D, ∑ j : D, Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / (totalMass p) ^ 2) j =
      1 - ∑ i : D, (p i / totalMass p) ^ 2 := by
    have hsplit : ∀ i : D,
        (∑ j : D, Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / (totalMass p) ^ 2) j) +
          (p i / totalMass p) ^ 2 =
        (p i / totalMass p) * (∑ j : D, p j / totalMass p) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton i)), zero_add]
      have herase : ∑ j ∈ Finset.univ.erase i,
          Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / (totalMass p) ^ 2) j =
          ∑ j ∈ Finset.univ.erase i, (p i * p j) / (totalMass p) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦
          Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr (Finset.ne_of_mem_erase hj)) _
      have hterm : (p i / totalMass p) ^ 2 = (p i * p i) / (totalMass p) ^ 2 := by ring
      rw [herase, hterm, add_comm,
        Finset.add_sum_erase Finset.univ (fun j : D ↦ (p i * p j) / (totalMass p) ^ 2)
          (Finset.mem_univ i),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_p : ∑ j : D, p j / totalMass p = 1 := by
      rw [← Finset.sum_div, ← totalMass_def, div_self hZ]
    have hsum_all :
        (∑ i : D, ∑ j : D, Set.indicator ({i}ᶜ) (fun _ ↦ (p i * p j) / (totalMass p) ^ 2) j) +
          ∑ i : D, (p i / totalMass p) ^ 2 = 1 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hsplit, hsum_p, mul_one]
      rw [← Finset.sum_div, ← totalMass_def, div_self hZ]
    linarith
  rw [hdiag, hoff, sub_self, mul_zero]

/-- BLUE is exact on the constant observable `1`:
$\mathrm{Var}(\mathrm{blueEstimator}\; N\; \cdot\; 1) = 0$ for `1 ≤ N`. -/
theorem variance_blueEstimator_one {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) :
    Var[fun c : D → ℕ ↦ blueEstimator N c (fun _ ↦ 1); samplingLaw hp hZ N] = 0 := by
  classical
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hae : (fun c : D → ℕ ↦ blueEstimator N c (fun _ ↦ 1)) =ᵐ[samplingLaw hp hZ N]
      fun _ ↦ (1 : ℝ) := by
    change ∀ᵐ c ∂samplingLaw hp hZ N, blueEstimator N c (fun _ ↦ 1) = 1
    rw [ae_iff, ← measureReal_eq_zero_iff, probReal_samplingLaw]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_sum : totalCount k = N := totalCount_def k ▸ (Finset.mem_piAntidiag.mp hk).1
    have hnot : k ∉ {c : D → ℕ | ¬ blueEstimator N c (fun _ ↦ 1) = 1} := by
      simpa using blueEstimator_one hN hk_sum
    simp [Set.indicator_of_notMem hnot]
  rw [variance_congr hae, variance_eq_sub (memLp_two_samplingLaw hp hZ N _)]
  simp

end BlueMoments

section InclusionProbabilities

variable {D : Type*} [Fintype D]

/-- Probability of zero occurrences of element `i`:
$\mathbb{P}(c(i) = 0) = (1 - p(i) / Z)^N$. -/
theorem integral_ind_count_eq_zero {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) (i : D) :
    ∫ c : D → ℕ, (if c i = 0 then (1 : ℝ) else 0) ∂samplingLaw hp hZ N =
      (1 - p i / totalMass p) ^ N := by
  classical
  let f : D → Bool := fun x ↦ decide (x = i)
  let k₀ : Bool → ℕ := fun b ↦ if b then 0 else N
  have hmap := TauCeti.Probability.map_funOnFinite_map_multinomialMeasure f N
    (normalizedSimplex hp hZ)
  have hreal := TauCeti.Probability.multinomialMeasure_real_singleton N
    ((normalizedSimplex hp hZ).map f) k₀
  rw [← hmap] at hreal
  have hsum_k0 : ∑ b : Bool, k₀ b = N := by simp [k₀]
  rw [ite_eq_left hsum_k0, Fintype.prod_bool, Fintype.prod_bool] at hreal
  have hk0_t : k₀ true = 0 := rfl
  have hk0_f : k₀ false = N := rfl
  rw [hk0_t, hk0_f, Nat.factorial_zero, Nat.cast_one, one_mul,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul, pow_zero,
    one_mul] at hreal
  have hw_false : (((normalizedSimplex hp hZ).map f).weights false : ℝ) =
      1 - p i / totalMass p := by
    have hsum1 : ∑ x : D, ((normalizedSimplex hp hZ).weights x : ℝ) = 1 := by
      simp_rw [normalizedSimplex_weights, ← Finset.sum_div, ← totalMass_def, div_self hZ.ne']
    have hfilt : (∑ x : D with f x = false, ((normalizedSimplex hp hZ).weights x : ℝ)) +
        ((normalizedSimplex hp hZ).weights i : ℝ) = 1 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : D ↦ f x = false)
        (fun x : D ↦ ((normalizedSimplex hp hZ).weights x : ℝ))
      have htrue : Finset.univ.filter (fun x : D ↦ ¬ f x = false) = {i} := by
        ext x; simp [f]
      rw [htrue, Finset.sum_singleton] at hpart
      linarith
    have hcast : (((normalizedSimplex hp hZ).map f).weights false : ℝ) =
        ∑ x : D with f x = false, ((normalizedSimplex hp hZ).weights x : ℝ) := by
      rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
        Finsupp.sum_fintype _ _ (by simp), NNReal.coe_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : f x = false <;> simp [hx, eq_comm]
    rw [← hcast, normalizedSimplex_weights] at hfilt
    linarith
  rw [hw_false] at hreal
  have hmeas_pre : (Measure.real ((TauCeti.Probability.multinomialMeasure N
      (normalizedSimplex hp hZ)).map (FunOnFinite.map (M := ℕ) f)) {k₀}) =
      ∫ c : D → ℕ, (if c i = 0 then (1 : ℝ) else 0) ∂samplingLaw hp hZ N := by
    rw [Measure.real_def, Measure.map_apply (FunOnFinite.continuous_map ℕ f).measurable
      (MeasurableSet.singleton k₀), ← samplingLaw_def, ← Measure.real_def,
      probReal_samplingLaw, integral_samplingLaw]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : ∑ x : D, c x = N := (Finset.mem_piAntidiag.mp hc).1
    have heq_iff : c ∈ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} ↔ c i = 0 := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have htrue := congrFun h true
        simp only [FunOnFinite.map_apply_apply, hk0_t] at htrue
        have hle : c i ≤ ∑ x : D with f x = true, c x :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [f])
        omega
      · intro hci
        ext b
        cases b
        · simp only [FunOnFinite.map_apply_apply, hk0_f]
          have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : D ↦ f x = false) c
          have htrue : Finset.univ.filter (fun x : D ↦ ¬ f x = false) = {i} := by
            ext x; simp [f]
          rw [htrue, Finset.sum_singleton, hci, add_zero] at hpart
          omega
        · simp only [FunOnFinite.map_apply_apply, hk0_t]
          have htrue : Finset.univ.filter (fun x : D ↦ f x = true) = {i} := by
            ext x; simp [f]
          rw [htrue, Finset.sum_singleton, hci]
    by_cases hci : c i = 0
    · have hmem : c ∈ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} := heq_iff.mpr hci
      simp [hci, Set.indicator_of_mem hmem]
    · have hnmem : c ∉ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} := mt heq_iff.mp hci
      simp [hci, Set.indicator_of_notMem hnmem]
  linarith

/-- Single-element inclusion expectation:
$\mathbb{E}[\mathbf{1}_{1 \le c(i)}] = q(i) = 1 - (1 - p(i) / Z)^N$. -/
theorem integral_ind_one_le_count {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) (i : D) :
    ∫ c : D → ℕ, (if 1 ≤ c i then (1 : ℝ) else 0) ∂samplingLaw hp hZ N =
      inclusionProb p (totalMass p) N i := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hsum : (fun c : D → ℕ ↦ (if 1 ≤ c i then (1 : ℝ) else 0) +
      (if c i = 0 then (1 : ℝ) else 0)) = fun _ ↦ (1 : ℝ) := by
    ext c
    by_cases h0 : c i = 0
    · simp [h0]
    · have h1 : 1 ≤ c i := by omega
      simp [h0, h1]
  have hint := congrArg (fun g : (D → ℕ) → ℝ ↦ ∫ c, g c ∂samplingLaw hp hZ N) hsum
  rw [integral_add (integrable_samplingLaw hp hZ N _) (integrable_samplingLaw hp hZ N _),
    integral_const, probReal_univ, one_smul, integral_ind_count_eq_zero hp hZ N i] at hint
  rw [inclusionProb_def]
  linarith

/-- Pairwise simultaneous exclusion expectation for distinct indices `i ≠ j`:
$\mathbb{P}(c(i) = 0 \wedge c(j) = 0) = (1 - p(i)/Z - p(j)/Z)^N$. -/
theorem integral_ind_count_eq_zero_and_eq_zero {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (N : ℕ) {i j : D} (hij : i ≠ j) :
    ∫ c : D → ℕ, (if c i = 0 ∧ c j = 0 then (1 : ℝ) else 0) ∂samplingLaw hp hZ N =
      (1 - p i / totalMass p - p j / totalMass p) ^ N := by
  classical
  let f : D → Fin 3 := fun x ↦ if x = i then 0 else if x = j then 1 else 2
  let k₀ : Fin 3 → ℕ := ![0, 0, N]
  have hmap := TauCeti.Probability.map_funOnFinite_map_multinomialMeasure f N
    (normalizedSimplex hp hZ)
  have hreal := TauCeti.Probability.multinomialMeasure_real_singleton N
    ((normalizedSimplex hp hZ).map f) k₀
  rw [← hmap] at hreal
  have hsum_k0 : ∑ r : Fin 3, k₀ r = N := by simp [Fin.sum_univ_three, k₀]
  rw [ite_eq_left hsum_k0, Fin.prod_univ_three, Fin.prod_univ_three] at hreal
  have hk0_0 : k₀ 0 = 0 := rfl
  have hk0_1 : k₀ 1 = 0 := rfl
  have hk0_2 : k₀ 2 = N := rfl
  rw [hk0_0, hk0_1, hk0_2, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul, pow_zero, pow_zero,
    one_mul, one_mul] at hreal
  have hw2 : (((normalizedSimplex hp hZ).map f).weights 2 : ℝ) =
      1 - p i / totalMass p - p j / totalMass p := by
    have hsum1 : ∑ x : D, ((normalizedSimplex hp hZ).weights x : ℝ) = 1 := by
      simp_rw [normalizedSimplex_weights, ← Finset.sum_div, ← totalMass_def, div_self hZ.ne']
    have hfilt : (∑ x : D with f x = 2, ((normalizedSimplex hp hZ).weights x : ℝ)) +
        ((normalizedSimplex hp hZ).weights i : ℝ) +
        ((normalizedSimplex hp hZ).weights j : ℝ) = 1 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : D ↦ f x = 2)
        (fun x : D ↦ ((normalizedSimplex hp hZ).weights x : ℝ))
      have hnot2 : Finset.univ.filter (fun x : D ↦ ¬ f x = 2) = {i, j} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f]
        by_cases hxi : x = i
        · simp [hxi]
        · by_cases hxj : x = j
          · simp [hxj, hij.symm]
          · simp [hxi, hxj]
      rw [hnot2, Finset.sum_pair hij] at hpart
      linarith
    have hcast : (((normalizedSimplex hp hZ).map f).weights 2 : ℝ) =
        ∑ x : D with f x = 2, ((normalizedSimplex hp hZ).weights x : ℝ) := by
      rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
        Finsupp.sum_fintype _ _ (by simp), NNReal.coe_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : f x = 2 <;> simp [hx]
    rw [← hcast, normalizedSimplex_weights, normalizedSimplex_weights] at hfilt
    linarith
  rw [hw2] at hreal
  have hmeas_pre : (Measure.real ((TauCeti.Probability.multinomialMeasure N
      (normalizedSimplex hp hZ)).map (FunOnFinite.map (M := ℕ) f)) {k₀}) =
      ∫ c : D → ℕ, (if c i = 0 ∧ c j = 0 then (1 : ℝ) else 0) ∂samplingLaw hp hZ N := by
    rw [Measure.real_def, Measure.map_apply (FunOnFinite.continuous_map ℕ f).measurable
      (MeasurableSet.singleton k₀), ← samplingLaw_def, ← Measure.real_def,
      probReal_samplingLaw, integral_samplingLaw]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : ∑ x : D, c x = N := (Finset.mem_piAntidiag.mp hc).1
    have heq_iff : c ∈ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} ↔ c i = 0 ∧ c j = 0 := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [FunOnFinite.map_apply_apply, hk0_0, hk0_1] at h0 h1
        have hle0 : c i ≤ ∑ x : D with f x = 0, c x :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [f])
        have hle1 : c j ≤ ∑ x : D with f x = 1, c x :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [f, hij.symm])
        exact ⟨by omega, by omega⟩
      · rintro ⟨hci, hcj⟩
        ext r
        fin_cases r <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, FunOnFinite.map_apply_apply,
            hk0_0, hk0_1, hk0_2]
        · have hf0 : Finset.univ.filter (fun x : D ↦ f x = 0) = {i} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
            by_cases hxi : x = i
            · simp [hxi]
            · by_cases hxj : x = j <;> simp [hxi, hxj]
          rw [hf0, Finset.sum_singleton, hci]
        · have hf1 : Finset.univ.filter (fun x : D ↦ f x = 1) = {j} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
            by_cases hxi : x = i
            · simp [hxi, hij]
            · by_cases hxj : x = j <;> simp [hxi, hxj, hij.symm]
          rw [hf1, Finset.sum_singleton, hcj]
        · have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : D ↦ f x = 2) c
          have hnot2 : Finset.univ.filter (fun x : D ↦ ¬ f x = 2) = {i, j} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, f]
            by_cases hxi : x = i
            · simp [hxi]
            · by_cases hxj : x = j
              · simp [hxj, hij.symm]
              · simp [hxi, hxj]
          rw [hnot2, Finset.sum_pair hij, hci, hcj, add_zero, add_zero] at hpart
          omega
    by_cases hcij : c i = 0 ∧ c j = 0
    · have hmem : c ∈ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} := heq_iff.mpr hcij
      simp [hcij, Set.indicator_of_mem hmem]
    · have hnmem : c ∉ FunOnFinite.map (M := ℕ) f ⁻¹' {k₀} := mt heq_iff.mp hcij
      simp [hcij, Set.indicator_of_notMem hnmem]
  linarith

/-- Pairwise simultaneous inclusion expectation:
$$\mathbb{E}[\mathbf{1}_{1 \le c(i) \wedge 1 \le c(j)}] =
  1 - (1 - p(i)/Z)^N - (1 - p(j)/Z)^N +
    \delta(i, j) (1 - p(i)/Z)^N + (1 - \delta(i, j)) (1 - p(i)/Z - p(j)/Z)^N.$$ -/
theorem integral_ind_one_le_count_and_one_le_count {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) (N : ℕ) (i j : D) :
    ∫ c : D → ℕ, (if 1 ≤ c i ∧ 1 ≤ c j then (1 : ℝ) else 0) ∂samplingLaw hp hZ N =
      1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
        Set.indicator {i} (fun _ ↦ (1 - p i / totalMass p) ^ N) j +
        Set.indicator ({i}ᶜ) (fun _ ↦ (1 - p i / totalMass p - p j / totalMass p) ^ N) j := by
  classical
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hid : (fun c : D → ℕ ↦ (if 1 ≤ c i ∧ 1 ≤ c j then (1 : ℝ) else 0)) =
      fun c : D → ℕ ↦ (1 : ℝ) - (if c i = 0 then 1 else 0) - (if c j = 0 then 1 else 0) +
        (if c i = 0 ∧ c j = 0 then 1 else 0) := by
    ext c
    by_cases hi : c i = 0 <;> by_cases hj : c j = 0
    · simp [hi, hj]
    · have h1j : 1 ≤ c j := by omega
      simp [hi, hj, h1j]
    · have h1i : 1 ≤ c i := by omega
      simp [hi, hj, h1i]
    · have h1i : 1 ≤ c i := by omega
      have h1j : 1 ≤ c j := by omega
      simp [hi, hj, h1i, h1j]
  rw [hid,
    integral_add
      (f := fun c : D → ℕ ↦ (1 : ℝ) - (if c i = 0 then 1 else 0) - (if c j = 0 then 1 else 0))
      (g := fun c : D → ℕ ↦ if c i = 0 ∧ c j = 0 then (1 : ℝ) else 0)
      (integrable_samplingLaw hp hZ N _) (integrable_samplingLaw hp hZ N _),
    integral_sub
      (f := fun c : D → ℕ ↦ (1 : ℝ) - (if c i = 0 then 1 else 0))
      (g := fun c : D → ℕ ↦ if c j = 0 then (1 : ℝ) else 0)
      (integrable_samplingLaw hp hZ N _) (integrable_samplingLaw hp hZ N _),
    integral_sub
      (f := fun _ : D → ℕ ↦ (1 : ℝ))
      (g := fun c : D → ℕ ↦ if c i = 0 then (1 : ℝ) else 0)
      (integrable_samplingLaw hp hZ N _) (integrable_samplingLaw hp hZ N _),
    integral_const, probReal_univ, one_smul, integral_ind_count_eq_zero hp hZ N i,
    integral_ind_count_eq_zero hp hZ N j]
  by_cases hij : i = j
  · subst j
    have hdiag : (fun c : D → ℕ ↦ (if c i = 0 ∧ c i = 0 then (1 : ℝ) else 0)) =
        fun c : D → ℕ ↦ (if c i = 0 then (1 : ℝ) else 0) := by
      ext c; simp
    rw [hdiag, integral_ind_count_eq_zero hp hZ N i,
      Set.indicator_of_mem (Set.mem_singleton i),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton i)), add_zero]
  · rw [integral_ind_count_eq_zero_and_eq_zero hp hZ N hij,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hij)),
      Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr (Ne.symm hij)), add_zero]

end InclusionProbabilities

section ProposedEstimatorMoments

variable {D : Type*} [Fintype D]

/-- Pointwise unbiasedness of the Horvitz--Thompson weights:
$\mathbb{E}[w(i) / Z] = p(i) / Z$ for every `i : D` when `1 ≤ N`. -/
theorem integral_htWeight_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (i : D) :
    ∫ c : D → ℕ, htWeight p (totalMass p) N c i / totalMass p ∂samplingLaw hp hZ N =
      p i / totalMass p := by
  have hrew : (fun c : D → ℕ ↦ htWeight p (totalMass p) N c i / totalMass p) =
      fun c : D → ℕ ↦ (if 1 ≤ c i then (1 : ℝ) else 0) *
        ((p i / inclusionProb p (totalMass p) N i) / totalMass p) := by
    ext c
    by_cases hc : 1 ≤ c i <;> simp [hc]
  rw [hrew, integral_mul_const, integral_ind_one_le_count hp hZ N i]
  rcases eq_or_lt_of_le (hp i) with hpi0 | hpi_pos
  · simp [← hpi0]
  · have hpi_le : p i ≤ totalMass p :=
      totalMass_def p ▸ Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
    have hq_pos : 0 < inclusionProb p (totalMass p) N i := inclusionProb_pos hZ hN hpi_pos hpi_le
    field_simp [hq_pos.ne', hZ.ne']

/-- Unbiasedness of the proposed Horvitz--Thompson estimator for every observable `f : D → ℝ`:
$\mathbb{E}[\mathrm{htEstimator}\; p\; Z\; N\; c\; f] = \bar f$ when `1 ≤ N`. -/
theorem integral_htEstimator_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (f : D → ℝ) :
    ∫ c : D → ℕ, htEstimator p (totalMass p) N c f ∂samplingLaw hp hZ N = weightedAvg p f := by
  classical
  rw [integral_samplingLaw]
  simp_rw [htEstimator_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : D,
      (∑ c ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          ((totalMass p)⁻¹ * (htWeight p (totalMass p) N c i * f i))) =
      (p i / totalMass p) * f i := fun i ↦ by
    have hpull : ∀ c : D → ℕ,
        TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          ((totalMass p)⁻¹ * (htWeight p (totalMass p) N c i * f i)) =
        (TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
          (htWeight p (totalMass p) N c i / totalMass p)) * f i := fun c ↦ by ring
    simp_rw [hpull, ← Finset.sum_mul, ← integral_samplingLaw hp hZ N,
      integral_htWeight_div_samplingLaw hp hZ hN i]
  simp_rw [hterm, weightedAvg_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hZ.ne']

/-- Second-moment formula for the Horvitz--Thompson weights (`main.tex`, lines 241–247):
$$\mathbb{E}[w(i) w(j)] = \frac{p(i) p(j)}{q(i) q(j)}
  \left(1 - (1 - p(i)/Z)^N - (1 - p(j)/Z)^N +
    \delta(i, j)(1 - p(i)/Z)^N + (1 - \delta(i, j))(1 - p(i)/Z - p(j)/Z)^N\right).$$ -/
theorem integral_htWeight_mul_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) (i j : D) :
    ∫ c : D → ℕ, htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j
      ∂samplingLaw hp hZ N =
      (p i * p j / (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j)) *
        (1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
          Set.indicator {i} (fun _ ↦ (1 - p i / totalMass p) ^ N) j +
          Set.indicator ({i}ᶜ) (fun _ ↦ (1 - p i / totalMass p - p j / totalMass p) ^ N) j) := by
  classical
  have hrew : (fun c : D → ℕ ↦ htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j) =
      fun c : D → ℕ ↦ (if 1 ≤ c i ∧ 1 ≤ c j then (1 : ℝ) else 0) *
        (p i * p j / (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j)) := by
    ext c
    by_cases hci : 1 ≤ c i <;> by_cases hcj : 1 ≤ c j
    · simp only [htWeight_of_mem_sampledSet, mem_sampledSet_iff, hci, hcj, and_self, ite_true,
        one_mul]
      ring
    · simp [hci, hcj]
    · simp [hci, hcj]
    · simp [hci, hcj]
  rw [hrew, integral_mul_const, integral_ind_one_le_count_and_one_le_count hp hZ N i j, mul_comm]

/-- Covariance of normalized Horvitz--Thompson weights (`eq:covnew`):
$\mathrm{Cov}(w(i)/Z, w(j)/Z) = \mathrm{htCovEntry}\; p\; Z\; N\; i\; j$ for `1 ≤ N`. -/
theorem cov_htWeight_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    {N : ℕ} (hN : 1 ≤ N) (i j : D) :
    cov[fun c : D → ℕ ↦ htWeight p (totalMass p) N c i / totalMass p,
      fun c ↦ htWeight p (totalMass p) N c j / totalMass p;
      samplingLaw hp hZ N] = htCovEntry p (totalMass p) N i j := by
  classical
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  rw [covariance_eq_sub (memLp_two_samplingLaw hp hZ N _) (memLp_two_samplingLaw hp hZ N _),
    integral_htWeight_div_samplingLaw hp hZ hN i,
    integral_htWeight_div_samplingLaw hp hZ hN j]
  have hmul : ((fun c : D → ℕ ↦ htWeight p (totalMass p) N c i / totalMass p) *
      fun c : D → ℕ ↦ htWeight p (totalMass p) N c j / totalMass p) =
      fun c : D → ℕ ↦
        (htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j) *
          ((totalMass p) ^ 2)⁻¹ := by
    ext c; dsimp; ring
  rw [hmul, integral_mul_const, integral_htWeight_mul_samplingLaw hp hZ N i j]
  rcases eq_or_lt_of_le (hp i) with hpi0 | hpi_pos
  · by_cases hij : i = j
    · subst j; rw [htCovEntry_diag]; simp [← hpi0]
    · rw [htCovEntry_of_ne p (totalMass p) N hij]; simp [← hpi0]
  · rcases eq_or_lt_of_le (hp j) with hpj0 | hpj_pos
    · by_cases hij : i = j
      · subst j; rw [htCovEntry_diag]; simp [← hpj0]
      · rw [htCovEntry_of_ne p (totalMass p) N hij]; simp [← hpj0]
    · have hpi_le : p i ≤ totalMass p :=
        totalMass_def p ▸ Finset.single_le_sum (fun r _ ↦ hp r) (Finset.mem_univ i)
      have hpj_le : p j ≤ totalMass p :=
        totalMass_def p ▸ Finset.single_le_sum (fun r _ ↦ hp r) (Finset.mem_univ j)
      have hqi_pos : 0 < inclusionProb p (totalMass p) N i := inclusionProb_pos hZ hN hpi_pos hpi_le
      have hqj_pos : 0 < inclusionProb p (totalMass p) N j := inclusionProb_pos hZ hN hpj_pos hpj_le
      by_cases hij : i = j
      · subst j
        rw [htCovEntry_diag, Set.indicator_of_mem (Set.mem_singleton i),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton i)), add_zero]
        have hqi_def : 1 - (1 - p i / totalMass p) ^ N = inclusionProb p (totalMass p) N i := rfl
        rw [show 1 - (1 - p i / totalMass p) ^ N - (1 - p i / totalMass p) ^ N +
            (1 - p i / totalMass p) ^ N = inclusionProb p (totalMass p) N i by rw [← hqi_def]; ring]
        field_simp [hqi_pos.ne', hZ.ne']
      · rw [htCovEntry_of_ne p (totalMass p) N hij,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hij)),
          Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr (Ne.symm hij)), add_zero]
        have hqi_def : 1 - (1 - p i / totalMass p) ^ N = inclusionProb p (totalMass p) N i := rfl
        have hqj_def : 1 - (1 - p j / totalMass p) ^ N = inclusionProb p (totalMass p) N j := rfl
        have hprod_id :
            1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
              (1 - p i / totalMass p - p j / totalMass p) ^ N -
              inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j =
            -((1 - p i / totalMass p - p j / totalMass p + p i * p j / totalMass p ^ 2) ^ N -
              (1 - p i / totalMass p - p j / totalMass p) ^ N) := by
          rw [← hqi_def, ← hqj_def]
          have hfac : (1 - p i / totalMass p) * (1 - p j / totalMass p) =
              1 - p i / totalMass p - p j / totalMass p + p i * p j / totalMass p ^ 2 := by ring
          rw [← hfac, mul_pow]
          ring
        calc (p i * p j / (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j)) *
              (1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
                (1 - p i / totalMass p - p j / totalMass p) ^ N) * ((totalMass p) ^ 2)⁻¹ -
              p i / totalMass p * (p j / totalMass p)
            = ((p i * p j / totalMass p ^ 2) /
                (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j)) *
              (1 - (1 - p i / totalMass p) ^ N - (1 - p j / totalMass p) ^ N +
                (1 - p i / totalMass p - p j / totalMass p) ^ N -
                inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j) := by
              field_simp [hqi_pos.ne', hqj_pos.ne', hZ.ne']
          _ = -(((p i * p j) / totalMass p ^ 2) /
                (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j)) *
              ((1 - p i / totalMass p - p j / totalMass p + p i * p j / totalMass p ^ 2) ^ N -
                (1 - p i / totalMass p - p j / totalMass p) ^ N) := by
              rw [hprod_id]
              ring

/-- Explicit second-moment formula for the proposed estimator (`eq:covnew`):
$\mathbb{E}[w(i) w(j) / Z^2] - p(i) p(j) / Z^2 = \mathrm{htCovEntry}\; p\; Z\; N\; i\; j$. -/
theorem integral_htWeight_mul_div_samplingLaw {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) {N : ℕ} (hN : 1 ≤ N) (i j : D) :
    (∫ c : D → ℕ, htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j /
        (totalMass p) ^ 2 ∂samplingLaw hp hZ N) -
      (p i * p j) / (totalMass p) ^ 2 = htCovEntry p (totalMass p) N i j := by
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  have hcov := cov_htWeight_div_samplingLaw hp hZ hN i j
  rw [covariance_eq_sub (memLp_two_samplingLaw hp hZ N _) (memLp_two_samplingLaw hp hZ N _),
    integral_htWeight_div_samplingLaw hp hZ hN i,
    integral_htWeight_div_samplingLaw hp hZ hN j] at hcov
  have hmul : ((fun c : D → ℕ ↦ htWeight p (totalMass p) N c i / totalMass p) *
      fun c : D → ℕ ↦ htWeight p (totalMass p) N c j / totalMass p) =
      fun c : D → ℕ ↦ htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j /
        (totalMass p) ^ 2 := by
    ext c; dsimp; ring
  rw [hmul] at hcov
  have hprod : (p i / totalMass p) * (p j / totalMass p) =
      (p i * p j) / (totalMass p) ^ 2 := by ring
  linarith

/-- Off-diagonal covariance entries of the proposed estimator are nonpositive (`i ≠ j`). -/
theorem htCovEntry_nonpos_of_ne {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (N : ℕ) {i j : D} (hij : i ≠ j) :
    htCovEntry p (totalMass p) N i j ≤ 0 := by
  classical
  rw [htCovEntry_of_ne p (totalMass p) N hij]
  have hpair_le : p i + p j ≤ totalMass p := by
    have hsub := subsetMass_le_totalMass hp ({i, j} : Finset D)
    rwa [subsetMass_def, Finset.sum_pair hij] at hsub
  have hbase_nonneg : 0 ≤ 1 - p i / totalMass p - p j / totalMass p := by
    rw [sub_sub, sub_nonneg, ← add_div, div_le_one hZ]
    exact hpair_le
  have hprod_nonneg : 0 ≤ p i * p j / (totalMass p) ^ 2 := by
    have := hp i; have := hp j; positivity
  have hpow_le : (1 - p i / totalMass p - p j / totalMass p) ^ N ≤
      (1 - p i / totalMass p - p j / totalMass p + p i * p j / (totalMass p) ^ 2) ^ N :=
    pow_le_pow_left₀ hbase_nonneg (le_add_of_nonneg_right hprod_nonneg) N
  have hpi_le : p i ≤ totalMass p :=
    totalMass_def p ▸ Finset.single_le_sum (fun r _ ↦ hp r) (Finset.mem_univ i)
  have hpj_le : p j ≤ totalMass p :=
    totalMass_def p ▸ Finset.single_le_sum (fun r _ ↦ hp r) (Finset.mem_univ j)
  have hqi_nonneg : 0 ≤ inclusionProb p (totalMass p) N i :=
    (inclusionProb_mem_Icc hZ N (hp i) hpi_le).1
  have hqj_nonneg : 0 ≤ inclusionProb p (totalMass p) N j :=
    (inclusionProb_mem_Icc hZ N (hp j) hpj_le).1
  have hpref_nonneg : 0 ≤ ((p i * p j) / (totalMass p) ^ 2) /
      (inclusionProb p (totalMass p) N i * inclusionProb p (totalMass p) N j) :=
    div_nonneg hprod_nonneg (mul_nonneg hqi_nonneg hqj_nonneg)
  nlinarith

end ProposedEstimatorMoments

section NonPsdDominance

variable {D : Type*} [Fintype D]

/-- When `2 ≤ N` and at least two distinct states `i₁ ≠ i₂` carry positive mass (`0 < p i₁`,
`0 < p i₂`), the proposed estimator with known `Z = totalMass p` has strictly positive variance on
the constant observable `1`. -/
theorem variance_htEstimator_one_pos_of_two_pos {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) {N : ℕ} (hN : 2 ≤ N) {i₁ i₂ : D} (hne : i₁ ≠ i₂)
    (hp1 : 0 < p i₁) (hp2 : 0 < p i₂) :
    0 < Var[fun c : D → ℕ ↦ htEstimator p (totalMass p) N c (fun _ ↦ 1); samplingLaw hp hZ N] := by
  classical
  have _ := isProbabilityMeasure_samplingLaw hp hZ N
  refine lt_of_le_of_ne (variance_nonneg _ _) fun hzero ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_two_samplingLaw hp hZ N _) hzero.symm
  rw [integral_htEstimator_samplingLaw hp hZ (by omega) (fun _ ↦ 1), weightedAvg_one hZ.ne'] at hae
  let c₁ : D → ℕ := fun x ↦ if x = i₁ then N else 0
  have hsum_c1 : ∑ x : D, c₁ x = N := by simp [c₁]
  have hmem_c1 : c₁ ∈ Finset.piAntidiag Finset.univ N :=
    Finset.mem_piAntidiag.mpr ⟨hsum_c1, by simp⟩
  have hS_c1 : sampledSet c₁ = {i₁} := by
    ext x
    simp only [mem_sampledSet_iff, Finset.mem_singleton, c₁]
    by_cases hxi : x = i₁ <;> simp [hxi]; omega
  have hp1_lt_Z : p i₁ < totalMass p := by
    have hsub := subsetMass_le_totalMass hp ({i₁, i₂} : Finset D)
    rw [subsetMass_def, Finset.sum_pair hne] at hsub
    linarith
  have hval_lt : htEstimator p (totalMass p) N c₁ (fun _ ↦ 1) < 1 := by
    rw [htEstimator_eq_sum_sampledSet, hS_c1, Finset.sum_singleton, mul_one, inclusionProb_def]
    have hu0 : 0 < 1 - p i₁ / totalMass p := sub_pos.mpr ((div_lt_one hZ).mpr hp1_lt_Z)
    have hu1 : 1 - p i₁ / totalMass p < 1 := sub_lt_self 1 (div_pos hp1 hZ)
    have hpow_lt : (1 - p i₁ / totalMass p) ^ N < 1 - p i₁ / totalMass p := by
      simpa using pow_lt_pow_right_of_lt_one₀ hu0 hu1 (show 1 < N by omega)
    have hden_pos : 0 < 1 - (1 - p i₁ / totalMass p) ^ N := by linarith
    rw [inv_mul_eq_div, div_right_comm, div_lt_one hden_pos]
    linarith
  have hw_pos : 0 < TauCeti.Probability.multinomialWeightReal
      (normalizedSimplex hp hZ).weights c₁ := by
    rw [TauCeti.Probability.multinomialWeightReal_def]
    refine mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)) (Finset.prod_pos fun x _ ↦ ?_)
    by_cases hxi : x = i₁
    · subst x
      simp only [c₁, ite_true]
      refine pow_pos ?_ N
      rw [normalizedSimplex_weights]
      exact div_pos hp1 hZ
    · simp [c₁, hxi]
  change ∀ᵐ ω ∂samplingLaw hp hZ N, htEstimator p (totalMass p) N ω (fun _ ↦ 1) = 1 at hae
  rw [ae_iff, ← measureReal_eq_zero_iff, probReal_samplingLaw] at hae
  have hmem_bad : c₁ ∈ {c : D → ℕ | ¬ htEstimator p (totalMass p) N c (fun _ ↦ 1) = 1} :=
    hval_lt.ne
  have hsingle := Finset.single_le_sum (f := fun c : D → ℕ ↦
      TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
        {c : D → ℕ | ¬ htEstimator p (totalMass p) N c (fun _ ↦ 1) = 1}.indicator 1 c)
    (fun c _ ↦ mul_nonneg (TauCeti.Probability.multinomialWeightReal_nonneg _ _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)) hmem_c1
  simp only [Set.indicator_of_mem hmem_bad, Pi.one_apply, mul_one] at hsingle
  linarith

/-- Non-PSD dominance (`main.tex`, lines 261–263): when `2 ≤ N` and at least two states carry
positive mass, the covariance matrix `htCovEntry` is **not** dominated in the Loewner positive
semidefinite ordering by `blueCovEntry` (tested on the all-ones vector `fun _ ↦ 1`). -/
theorem not_htCovEntry_psd_le_blueCovEntry {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hZ : 0 < totalMass p) {N : ℕ} (hN : 2 ≤ N) {i₁ i₂ : D} (hne : i₁ ≠ i₂)
    (hp1 : 0 < p i₁) (hp2 : 0 < p i₂) :
    ¬ (∀ v : D → ℝ,
      ∑ i : D, ∑ j : D, v i * htCovEntry p (totalMass p) N i j * v j ≤
        ∑ i : D, ∑ j : D, v i * blueCovEntry p (totalMass p) N i j * v j) := by
  intro hpsd
  classical
  have h1 := hpsd (fun _ ↦ 1)
  simp only [one_mul, mul_one] at h1
  rw [sum_blueCovEntry_eq_zero hZ.ne' N] at h1
  have hsum_ht : ∑ i : D, ∑ j : D, htCovEntry p (totalMass p) N i j =
      Var[fun c : D → ℕ ↦ htEstimator p (totalMass p) N c (fun _ ↦ 1); samplingLaw hp hZ N] := by
    have _ := isProbabilityMeasure_samplingLaw hp hZ N
    rw [variance_eq_sub (memLp_two_samplingLaw hp hZ N _),
      integral_htEstimator_samplingLaw hp hZ (by omega) (fun _ ↦ 1), weightedAvg_one hZ.ne',
      one_pow]
    have hsq_exp : (fun c : D → ℕ ↦ htEstimator p (totalMass p) N c (fun _ ↦ 1)) ^ 2 =
        fun c : D → ℕ ↦ ∑ i : D, ∑ j : D,
          htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j / (totalMass p) ^ 2 := by
      ext c
      simp only [Pi.pow_apply, sq, htEstimator_def, mul_one, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsq_exp, integral_samplingLaw]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    have hinner : ∀ i : D,
        (∑ c ∈ Finset.piAntidiag Finset.univ N,
          ∑ j : D, TauCeti.Probability.multinomialWeightReal (normalizedSimplex hp hZ).weights c *
            (htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j /
              (totalMass p) ^ 2)) =
        ∑ j : D, ∫ c : D → ℕ,
          htWeight p (totalMass p) N c i * htWeight p (totalMass p) N c j /
            (totalMass p) ^ 2 ∂samplingLaw hp hZ N := fun i ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_samplingLaw]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    have h1_sum : (1 : ℝ) = ∑ i : D, ∑ j : D, (p i * p j) / (totalMass p) ^ 2 := by
      have hrow : ∀ i : D,
          ∑ j : D, (p i * p j) / (totalMass p) ^ 2 = p i / totalMass p := fun i ↦ by
        simp_rw [mul_div_assoc, ← Finset.mul_sum]
        rw [← Finset.sum_div, ← totalMass_def]
        field_simp [hZ.ne']
      simp_rw [hrow]
      rw [← Finset.sum_div, ← totalMass_def, div_self hZ.ne']
    rw [h1_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      (integral_htWeight_mul_div_samplingLaw hp hZ (show 1 ≤ N by omega) i j).symm
  linarith [variance_htEstimator_one_pos_of_two_pos hp hZ hN hne hp1 hp2]

end NonPsdDominance

section SmallMassAsymptotic

/-- Small-mass asymptotic equivalence (`main.tex`, line 270): for fixed `1 ≤ N`, as the cell
probability `π → 0⁺`, the ratio of the proposed diagonal variance
`π^2 (1 - π)^N / (1 - (1 - π)^N)` to the BLUE diagonal variance `N⁻¹ π (1 - π)` tends to `1`. -/
theorem tendsto_htCovEntry_diag_div_blueCovEntry_diag_nhdsWithin_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun π : ℝ ↦
        (π ^ 2 * (1 - π) ^ N / (1 - (1 - π) ^ N)) / ((N : ℝ)⁻¹ * π * (1 - π)))
      (𝓝[>] 0) (𝓝 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let F : ℝ → ℝ := fun π ↦ (N : ℝ) * (1 - π) ^ (N - 1) / ∑ k ∈ Finset.range N, (1 - π) ^ k
  have hF0_den : ∑ _k ∈ Finset.range N, (1 - (0 : ℝ)) ^ _k ≠ 0 := by simp [hN0]
  have hF_cont : ContinuousAt F 0 := by
    dsimp [F]
    fun_prop (disch := exact hF0_den)
  have hF0 : F 0 = 1 := by simp [F, hN0]
  have hev : F =ᶠ[𝓝[>] 0] fun π : ℝ ↦
      (π ^ 2 * (1 - π) ^ N / (1 - (1 - π) ^ N)) / ((N : ℝ)⁻¹ * π * (1 - π)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with π hπ
    have hπ0 : π ≠ 0 := hπ.1.ne'
    have h1π : 1 - π ≠ 0 := (sub_pos.mpr hπ.2).ne'
    have hgeom : 1 - (1 - π) ^ N = (∑ k ∈ Finset.range N, (1 - π) ^ k) * π := by
      have h := geom_sum_mul_neg (1 - π) N
      rw [show 1 - (1 - π) = π by ring] at h
      exact h.symm
    have hS0 : ∑ k ∈ Finset.range N, (1 - π) ^ k ≠ 0 :=
      (Finset.sum_pos (fun k _ ↦ pow_pos (sub_pos.mpr hπ.2) k)
        ⟨0, Finset.mem_range.mpr (by omega)⟩).ne'
    have hpow : (1 - π) ^ N = (1 - π) ^ (N - 1) * (1 - π) := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    dsimp [F]
    rw [hgeom, hpow]
    field_simp [hN0, hπ0, h1π, hS0]
  exact (hF0 ▸ hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

end SmallMassAsymptotic

section DensityOfStatesInvariance

variable {D₁ D₂ : Type*}

/-- Bijection invariance of `normIterMap` (`main.tex`, line 279: "Only the density of states
matters"). -/
theorem normIterMap_equiv (e : D₁ ≃ D₂) (p : D₂ → ℝ) (S : Finset D₁) (N : ℕ) (Z : ℝ) :
    normIterMap (p ∘ e) S N Z = normIterMap p (S.map e.toEmbedding) N Z := by
  rw [normIterMap_def, normIterMap_def, Finset.sum_map]
  rfl

/-- Bijection invariance of `blueEstimator`. -/
theorem blueEstimator_equiv [Fintype D₁] [Fintype D₂] (e : D₁ ≃ D₂) (N : ℕ) (c : D₂ → ℕ)
    (f : D₂ → ℝ) :
    blueEstimator N (c ∘ e) (f ∘ e) = blueEstimator N c f := by
  rw [blueEstimator_def, blueEstimator_def]
  congr 1
  exact e.sum_comp fun j ↦ (c j : ℝ) * f j

/-- Bijection invariance of `htEstimator`. -/
theorem htEstimator_equiv [Fintype D₁] [Fintype D₂] (e : D₁ ≃ D₂) (p : D₂ → ℝ) (Z : ℝ) (N : ℕ)
    (c : D₂ → ℕ) (f : D₂ → ℝ) :
    htEstimator (p ∘ e) Z N (c ∘ e) (f ∘ e) = htEstimator p Z N c f := by
  rw [htEstimator_def, htEstimator_def]
  congr 1
  refine e.sum_comp fun j ↦ htWeight p Z N c j * f j

end DensityOfStatesInvariance

end Papers.arxiv_2507_19294
