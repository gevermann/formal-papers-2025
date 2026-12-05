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

public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Definitions for the Inclusion-Probability Estimator over Discrete Structures

This module defines the discrete sampling objects, normalization and subset-mass quantities, the
standard Monte Carlo (BLUE) count estimator, the inclusion-probability Horvitz--Thompson weight
vector and linear estimator, the fixed-point iteration map $\phi$, the auxiliary function $\psi$,
the exponential limit function $\eta$, and the Good--Turing missing-mass initializer from
Bastiaan J. Braams, *A Better Linear Unbiased Estimator for Averages over Discrete Structures*
(`arXiv:2507.19294v1`, `main.tex`).

All probability distributions are modeled directly on finite domains `D : Type*` (`[Fintype D]`)
with unnormalized nonnegative weight functions `p : D → ℝ` (normalized via
`Convexity.StdSimplex NNReal D` when connecting to `TauCeti.Probability.multinomialMeasure`), and
count vectors `c : D → ℕ`.

## Main declarations

- `Papers.arxiv_2507_19294.totalMass`, `Papers.arxiv_2507_19294.subsetMass`,
  `Papers.arxiv_2507_19294.weightedAvg`: unnormalized total mass $Z = \sum_{i \in D} p(i)$,
  subset mass $P(D') = \sum_{i \in D'} p(i)$, and target average $\bar f = Z^{-1} \sum_i p(i) f(i)$.
- `Papers.arxiv_2507_19294.sampledSet`, `Papers.arxiv_2507_19294.sampledCard`,
  `Papers.arxiv_2507_19294.singletonCount`, `Papers.arxiv_2507_19294.totalCount`:
  sampled set $S = \{i \in D \mid 1 \le c(i)\}$, its cardinality $M = |S|$, singleton count
  $M' = |\{i \in D \mid c(i) = 1\}|$, and total sample size $N = \sum_{i \in D} c(i)$.
- `Papers.arxiv_2507_19294.inclusionProb`, `Papers.arxiv_2507_19294.htWeight`,
  `Papers.arxiv_2507_19294.blueEstimator`, `Papers.arxiv_2507_19294.htEstimator`:
  inclusion probability $q(i) = 1 - (1 - p(i)/Z)^N$, unbiased weight $w(i) = p(i)/q(i)$ on $S$,
  the standard Monte Carlo estimator $N^{-1} \sum_i c(i) f(i)$, and the proposed estimator
  $Z^{-1} \sum_{i \in S} w(i) f(i)$.
- `Papers.arxiv_2507_19294.normIterTerm`, `Papers.arxiv_2507_19294.normIterMap`,
  `Papers.arxiv_2507_19294.iterAuxPsi`, `Papers.arxiv_2507_19294.iterLimitEta`,
  `Papers.arxiv_2507_19294.goodTuringMissingMass`,
  `Papers.arxiv_2507_19294.goodTuringInitialZ`: fixed-point operator
  $\phi(Z) = \sum_{i \in S} p(i)/(1 - (1 - p(i)/Z)^N)$, auxiliary $\psi(t) = 1/(1 - (1 - t/N)^N)$,
  limit $\eta(t) = 1/(1 - e^{-t})$, and Good--Turing missing-mass initial guess.
- `Papers.arxiv_2507_19294.normalizedSimplex`: canonical embedding of a nonnegative weight
  function with positive total mass into `Convexity.StdSimplex NNReal D`.

## Source correspondence

- Introduction & Notation (`main.tex`, lines 62–116):
  `totalMass`, `subsetMass`, `weightedAvg`, `sampledSet`, `sampledCard`, `totalCount`,
  `inclusionProb`, `htWeight`, `blueEstimator`, `htEstimator`, `normalizedSimplex`.
- Determining the normalization constant (lines 117–198):
  `normIterTerm`, `normIterMap`, `iterAuxPsi`, `iterLimitEta`, `goodTuringMissingMass`,
  `goodTuringInitialZ`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for algebraic typography notes in
later proof steps.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators NNReal

namespace Papers.arxiv_2507_19294

section DomainMass

section NoFintype

variable {D : Type*}

/-- Subset unnormalized mass $P(D') = \sum_{i \in D'} p(i)$ for a finite subset `D' : Finset D`. -/
def subsetMass (p : D → ℝ) (D' : Finset D) : ℝ :=
  ∑ i ∈ D', p i

/-- Definitional expansion of `subsetMass`. -/
theorem subsetMass_def (p : D → ℝ) (D' : Finset D) : subsetMass p D' = ∑ i ∈ D', p i := rfl

@[simp, grind =]
theorem subsetMass_empty (p : D → ℝ) : subsetMass p ∅ = 0 := by
  simp [subsetMass_def]

@[simp, grind =]
theorem subsetMass_singleton (p : D → ℝ) (i : D) : subsetMass p {i} = p i := by
  simp [subsetMass_def]

/-- Subset mass is nonnegative when `p` is pointwise nonnegative. -/
theorem subsetMass_nonneg {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (D' : Finset D) : 0 ≤ subsetMass p D' :=
  Finset.sum_nonneg fun i _ ↦ hp i

end NoFintype

section FintypeMass

variable {D : Type*} [Fintype D]

/-- Total unnormalized mass $Z = \sum_{i \in D} p(i)$ on a finite domain `D`. -/
def totalMass (p : D → ℝ) : ℝ :=
  ∑ i : D, p i

/-- Definitional expansion of `totalMass`. -/
theorem totalMass_def (p : D → ℝ) : totalMass p = ∑ i : D, p i := rfl

@[simp, grind =]
theorem subsetMass_univ (p : D → ℝ) : subsetMass p Finset.univ = totalMass p := rfl

/-- Total mass is nonnegative when `p` is pointwise nonnegative. -/
theorem totalMass_nonneg {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 ≤ totalMass p :=
  Finset.sum_nonneg fun i _ ↦ hp i

/-- Every subset mass is bounded above by the total mass when `p` is nonnegative. -/
theorem subsetMass_le_totalMass {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (D' : Finset D) :
    subsetMass p D' ≤ totalMass p :=
  Finset.sum_le_univ_sum_of_nonneg hp

/-- Target weighted average $\bar f = Z^{-1} \sum_{i \in D} p(i) f(i)$ with normalization
constant `Z = totalMass p` (returning `0` when `totalMass p = 0`). -/
def weightedAvg (p f : D → ℝ) : ℝ :=
  (totalMass p)⁻¹ * ∑ i : D, p i * f i

/-- Definitional expansion of `weightedAvg`. -/
theorem weightedAvg_def (p f : D → ℝ) :
    weightedAvg p f = (totalMass p)⁻¹ * ∑ i : D, p i * f i := rfl

/-- Linearity of `weightedAvg` under addition of observables. -/
theorem weightedAvg_add (p f g : D → ℝ) :
    weightedAvg p (fun i ↦ f i + g i) = weightedAvg p f + weightedAvg p g := by
  simp only [weightedAvg_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `weightedAvg` in the observable. -/
theorem weightedAvg_const_mul (p : D → ℝ) (a : ℝ) (f : D → ℝ) :
    weightedAvg p (fun i ↦ a * f i) = a * weightedAvg p f := by
  simp only [weightedAvg_def]
  have hsum : ∑ i : D, p i * (a * f i) = a * ∑ i : D, p i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- The target weighted average of the constant function `1` equals `1` whenever
`totalMass p ≠ 0`. -/
theorem weightedAvg_one {p : D → ℝ} (hp : totalMass p ≠ 0) :
    weightedAvg p (fun _ ↦ 1) = 1 := by
  simp only [weightedAvg_def, mul_one, ← totalMass_def]
  exact inv_mul_cancel₀ hp

/-- Canonical point on `Convexity.StdSimplex NNReal D` induced by a nonnegative unnormalized
distribution `p : D → ℝ` with positive total mass `0 < totalMass p`. -/
def normalizedSimplex {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p) :
    Convexity.StdSimplex NNReal D where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ Real.toNNReal (p i / totalMass p)
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    ext
    simp only [Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_sum, NNReal.coe_one]
    have hval : ∀ i : D, (Real.toNNReal (p i / totalMass p) : ℝ) = p i / totalMass p :=
      fun i ↦ Real.coe_toNNReal _ (div_nonneg (hp i) hZ.le)
    simp_rw [hval]
    rw [← Finset.sum_div, ← totalMass_def, div_self hZ.ne']

@[simp, grind =]
theorem normalizedSimplex_weights {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hZ : 0 < totalMass p)
    (i : D) :
    ((normalizedSimplex hp hZ).weights i : ℝ) = p i / totalMass p :=
  Real.coe_toNNReal _ (div_nonneg (hp i) hZ.le)

end FintypeMass

end DomainMass

section SampleCounts

variable {D : Type*} [Fintype D]

/-- Set of sampled points $S = \{i \in D \mid 1 \le c(i)\}$ associated with count vector `c`. -/
def sampledSet (c : D → ℕ) : Finset D :=
  Finset.univ.filter fun i ↦ 1 ≤ c i

/-- Definitional expansion of `sampledSet`. -/
theorem sampledSet_def (c : D → ℕ) :
    sampledSet c = Finset.univ.filter fun i ↦ 1 ≤ c i := rfl

@[simp, grind =]
theorem mem_sampledSet_iff (c : D → ℕ) (i : D) : i ∈ sampledSet c ↔ 1 ≤ c i := by
  simp [sampledSet_def]

/-- Cardinality $M = |S|$ of the distinct sampled points. -/
def sampledCard (c : D → ℕ) : ℕ :=
  (sampledSet c).card

/-- Definitional expansion of `sampledCard`. -/
theorem sampledCard_def (c : D → ℕ) : sampledCard c = (sampledSet c).card := rfl

/-- Number $M' = |\{i \in D \mid c(i) = 1\}|$ of singleton items in the sample (for Good--Turing
missing mass estimation). -/
def singletonCount (c : D → ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ c i = 1).card

/-- Definitional expansion of `singletonCount`. -/
theorem singletonCount_def (c : D → ℕ) :
    singletonCount c = (Finset.univ.filter fun i ↦ c i = 1).card := rfl

/-- Total sample size $N = \sum_{i \in D} c(i)$ including repetitions. -/
def totalCount (c : D → ℕ) : ℕ :=
  ∑ i : D, c i

/-- Definitional expansion of `totalCount`. -/
theorem totalCount_def (c : D → ℕ) : totalCount c = ∑ i : D, c i := rfl

/-- Total sample size equals the sum of counts over the sampled set `sampledSet c`. -/
theorem sum_sampledSet_count_eq_totalCount (c : D → ℕ) :
    ∑ i ∈ sampledSet c, c i = totalCount c := by
  rw [totalCount_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ c i)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 ≤ c i), c i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    omega
  rw [hzero, add_zero]
  rfl

/-- Ordering of sample counts: `M' ≤ M ≤ N`. -/
theorem singletonCount_le_sampledCard (c : D → ℕ) : singletonCount c ≤ sampledCard c := by
  rw [singletonCount_def, sampledCard_def, sampledSet_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- The number of distinct sampled elements never exceeds the total sample size: `M ≤ N`. -/
theorem sampledCard_le_totalCount (c : D → ℕ) : sampledCard c ≤ totalCount c := by
  rw [sampledCard_def, ← sum_sampledSet_count_eq_totalCount]
  calc (sampledSet c).card = ∑ _i ∈ sampledSet c, 1 := by simp
    _ ≤ ∑ i ∈ sampledSet c, c i := Finset.sum_le_sum fun i hi ↦ (mem_sampledSet_iff c i).mp hi

/-- Characterization of the boundary case `M = N`: every sampled point appears once (`c i = 1`). -/
theorem sampledCard_eq_totalCount_iff (c : D → ℕ) :
    sampledCard c = totalCount c ↔ ∀ i ∈ sampledSet c, c i = 1 := by
  rw [sampledCard_def, ← sum_sampledSet_count_eq_totalCount]
  constructor
  · intro h i hi
    by_contra hne
    have hgt : 2 ≤ c i := by
      have := (mem_sampledSet_iff c i).mp hi
      omega
    have hsum_gt : (sampledSet c).card < ∑ j ∈ sampledSet c, c j := by
      calc (sampledSet c).card = ∑ _j ∈ sampledSet c, 1 := by simp
        _ < ∑ j ∈ sampledSet c, c j := by
          refine Finset.sum_lt_sum (fun j hj ↦ (mem_sampledSet_iff c j).mp hj) ?_
          exact ⟨i, hi, by omega⟩
    omega
  · intro h
    calc (sampledSet c).card = ∑ _i ∈ sampledSet c, 1 := by simp
      _ = ∑ i ∈ sampledSet c, c i := Finset.sum_congr rfl fun i hi ↦ (h i hi).symm

/-- If `singletonCount c = totalCount c`, then `sampledCard c = totalCount c` (`M' = N` implies
`M = N`). -/
theorem sampledCard_eq_totalCount_of_singletonCount_eq {c : D → ℕ}
    (h : singletonCount c = totalCount c) : sampledCard c = totalCount c :=
  le_antisymm (sampledCard_le_totalCount c) (h ▸ singletonCount_le_sampledCard c)

end SampleCounts

section PointwiseEstimators

variable {D : Type*}

/-- Inclusion probability $q(i) = 1 - (1 - p(i) / Z)^N$ that element `i` appears at least once in
`N` independent draws from `p / Z`. -/
def inclusionProb (p : D → ℝ) (Z : ℝ) (N : ℕ) (i : D) : ℝ :=
  1 - (1 - p i / Z) ^ N

/-- Definitional expansion of `inclusionProb`. -/
theorem inclusionProb_def (p : D → ℝ) (Z : ℝ) (N : ℕ) (i : D) :
    inclusionProb p Z N i = 1 - (1 - p i / Z) ^ N := rfl

/-- At `N = 0` trials, every inclusion probability vanishes. -/
@[simp, grind =]
theorem inclusionProb_zero_trials (p : D → ℝ) (Z : ℝ) (i : D) :
    inclusionProb p Z 0 i = 0 := by
  simp [inclusionProb_def]

/-- At `N = 1` trial, the inclusion probability reduces to `p i / Z`. -/
@[simp, grind =]
theorem inclusionProb_one_trial (p : D → ℝ) (Z : ℝ) (i : D) :
    inclusionProb p Z 1 i = p i / Z := by
  simp [inclusionProb_def]

/-- When `p i = 0`, the inclusion probability vanishes for `N ≥ 1` (and for `N = 0`). -/
@[simp, grind =]
theorem inclusionProb_of_prob_zero {p : D → ℝ} {Z : ℝ} (N : ℕ) {i : D} (hpi : p i = 0) :
    inclusionProb p Z N i = 0 := by
  simp [inclusionProb_def, hpi]

/-- When `0 ≤ p i ≤ Z` and `0 < Z`, the inclusion probability lies in `[0, 1]`. -/
theorem inclusionProb_mem_Icc {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) (N : ℕ) {i : D}
    (hp0 : 0 ≤ p i) (hpZ : p i ≤ Z) : inclusionProb p Z N i ∈ Set.Icc 0 1 := by
  have hdiv_nonneg : 0 ≤ p i / Z := div_nonneg hp0 hZ.le
  have hdiv_le : p i / Z ≤ 1 := (div_le_one hZ).mpr hpZ
  have hsub_nonneg : 0 ≤ 1 - p i / Z := sub_nonneg.mpr hdiv_le
  have hsub_le : 1 - p i / Z ≤ 1 := sub_le_self 1 hdiv_nonneg
  have hpow_nonneg : 0 ≤ (1 - p i / Z) ^ N := pow_nonneg hsub_nonneg N
  have hpow_le : (1 - p i / Z) ^ N ≤ 1 := pow_le_one₀ hsub_nonneg hsub_le
  exact ⟨sub_nonneg.mpr hpow_le, sub_le_self 1 hpow_nonneg⟩

/-- When `0 < p i ≤ Z`, `0 < Z`, and `1 ≤ N`, the inclusion probability is strictly positive. -/
theorem inclusionProb_pos {p : D → ℝ} {Z : ℝ} (hZ : 0 < Z) {N : ℕ} (hN : 1 ≤ N) {i : D}
    (hp0 : 0 < p i) (hpZ : p i ≤ Z) : 0 < inclusionProb p Z N i := by
  rw [inclusionProb_def, sub_pos]
  have hdiv_pos : 0 < p i / Z := div_pos hp0 hZ
  have hdiv_le : p i / Z ≤ 1 := (div_le_one hZ).mpr hpZ
  have hsub_nonneg : 0 ≤ 1 - p i / Z := sub_nonneg.mpr hdiv_le
  have hsub_lt : 1 - p i / Z < 1 := sub_lt_self 1 hdiv_pos
  exact pow_lt_one₀ hsub_nonneg hsub_lt (by omega)

/-- Unbiased Horvitz--Thompson weight vector $w(i) = p(i) / q(i)$ for $i \in S$ (i.e. $1 \le c(i)$)
and $w(i) = 0$ otherwise. -/
def htWeight (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (i : D) : ℝ :=
  if 1 ≤ c i then p i / inclusionProb p Z N i else 0

/-- Definitional expansion of `htWeight`. -/
theorem htWeight_def (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (i : D) :
    htWeight p Z N c i = if 1 ≤ c i then p i / inclusionProb p Z N i else 0 := rfl

end PointwiseEstimators

section Estimators

variable {D : Type*} [Fintype D]

@[simp, grind =]
theorem htWeight_of_mem_sampledSet {p : D → ℝ} {Z : ℝ} {N : ℕ} {c : D → ℕ} {i : D}
    (hi : i ∈ sampledSet c) :
    htWeight p Z N c i = p i / inclusionProb p Z N i := by
  rw [htWeight_def, ite_eq_left ((mem_sampledSet_iff c i).mp hi)]

@[simp, grind =]
theorem htWeight_of_not_mem_sampledSet {p : D → ℝ} {Z : ℝ} {N : ℕ} {c : D → ℕ} {i : D}
    (hi : i ∉ sampledSet c) :
    htWeight p Z N c i = 0 := by
  rw [htWeight_def, ite_eq_right (mt (mem_sampledSet_iff c i).mpr hi)]

/-- Standard Monte Carlo (BLUE) linear estimator $N^{-1} \sum_{i \in D} c(i) f(i)$. -/
def blueEstimator (N : ℕ) (c : D → ℕ) (f : D → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : D, (c i : ℝ) * f i

/-- Definitional expansion of `blueEstimator`. -/
theorem blueEstimator_def (N : ℕ) (c : D → ℕ) (f : D → ℝ) :
    blueEstimator N c f = (N : ℝ)⁻¹ * ∑ i : D, (c i : ℝ) * f i := rfl

/-- Reduction of `blueEstimator` to a sum over `sampledSet c`. -/
theorem blueEstimator_eq_sum_sampledSet (N : ℕ) (c : D → ℕ) (f : D → ℝ) :
    blueEstimator N c f = (N : ℝ)⁻¹ * ∑ i ∈ sampledSet c, (c i : ℝ) * f i := by
  rw [blueEstimator_def]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ c i)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 ≤ c i), (c i : ℝ) * f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    have hci : c i = 0 := by omega
    simp [hci]
  rw [hzero, add_zero, sampledSet_def]

/-- Exactness of `blueEstimator` on the constant function `1` when `N = totalCount c ≥ 1`. -/
theorem blueEstimator_one {N : ℕ} {c : D → ℕ} (hN : 1 ≤ N) (hc : totalCount c = N) :
    blueEstimator N c (fun _ ↦ 1) = 1 := by
  rw [blueEstimator_def]
  have hsum : ∑ i : D, (c i : ℝ) * 1 = (N : ℝ) := by
    simp only [mul_one, ← Nat.cast_sum, ← totalCount_def, hc]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Linearity of `blueEstimator` in the observable `f`. -/
theorem blueEstimator_add (N : ℕ) (c : D → ℕ) (f g : D → ℝ) :
    blueEstimator N c (fun i ↦ f i + g i) = blueEstimator N c f + blueEstimator N c g := by
  simp only [blueEstimator_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `blueEstimator` in the observable `f`. -/
theorem blueEstimator_const_mul (N : ℕ) (c : D → ℕ) (a : ℝ) (f : D → ℝ) :
    blueEstimator N c (fun i ↦ a * f i) = a * blueEstimator N c f := by
  simp only [blueEstimator_def]
  have hsum : ∑ i : D, (c i : ℝ) * (a * f i) = a * ∑ i : D, (c i : ℝ) * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Proposed Horvitz--Thompson inclusion-probability linear estimator
$Z^{-1} \sum_{i \in S} (p(i) / (1 - (1 - p(i)/Z)^N)) f(i) = Z^{-1} \sum_{i \in D} w(i) f(i)$. -/
def htEstimator (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (f : D → ℝ) : ℝ :=
  Z⁻¹ * ∑ i : D, htWeight p Z N c i * f i

/-- Definitional expansion of `htEstimator`. -/
theorem htEstimator_def (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (f : D → ℝ) :
    htEstimator p Z N c f = Z⁻¹ * ∑ i : D, htWeight p Z N c i * f i := rfl

/-- Sum over `sampledSet c` expression for `htEstimator`. -/
theorem htEstimator_eq_sum_sampledSet (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (f : D → ℝ) :
    htEstimator p Z N c f = Z⁻¹ * ∑ i ∈ sampledSet c, (p i / inclusionProb p Z N i) * f i := by
  rw [htEstimator_def]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ c i)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 ≤ c i), htWeight p Z N c i * f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    rw [htWeight_of_not_mem_sampledSet (by simpa [sampledSet_def] using hi), zero_mul]
  rw [hzero, add_zero, sampledSet_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [htWeight_of_mem_sampledSet (by simpa [sampledSet_def] using hi)]

/-- Linearity of `htEstimator` in the observable `f`. -/
theorem htEstimator_add (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (f g : D → ℝ) :
    htEstimator p Z N c (fun i ↦ f i + g i) =
      htEstimator p Z N c f + htEstimator p Z N c g := by
  simp only [htEstimator_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `htEstimator` in the observable `f`. -/
theorem htEstimator_const_mul (p : D → ℝ) (Z : ℝ) (N : ℕ) (c : D → ℕ) (a : ℝ) (f : D → ℝ) :
    htEstimator p Z N c (fun i ↦ a * f i) = a * htEstimator p Z N c f := by
  simp only [htEstimator_def]
  have hsum : ∑ i : D, htWeight p Z N c i * (a * f i) =
      a * ∑ i : D, htWeight p Z N c i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

end Estimators

section IterationAndGoodTuring

section IterMaps

variable {D : Type*}

/-- Single summand $\phi_i(Z) = p(i) / (1 - (1 - p(i) / Z)^N)$ in the normalization equation. -/
def normIterTerm (a : ℝ) (N : ℕ) (Z : ℝ) : ℝ :=
  a / (1 - (1 - a / Z) ^ N)

/-- Definitional expansion of `normIterTerm`. -/
theorem normIterTerm_def (a : ℝ) (N : ℕ) (Z : ℝ) :
    normIterTerm a N Z = a / (1 - (1 - a / Z) ^ N) := rfl

/-- Normalization fixed-point operator $\phi(Z) = \sum_{i \in S} p(i) / (1 - (1 - p(i)/Z)^N)$. -/
def normIterMap (p : D → ℝ) (S : Finset D) (N : ℕ) (Z : ℝ) : ℝ :=
  ∑ i ∈ S, normIterTerm (p i) N Z

/-- Definitional expansion of `normIterMap`. -/
theorem normIterMap_def (p : D → ℝ) (S : Finset D) (N : ℕ) (Z : ℝ) :
    normIterMap p S N Z = ∑ i ∈ S, normIterTerm (p i) N Z := rfl

/-- Auxiliary function $\psi_N(t) = (1 - (1 - t / N)^N)^{-1}$. -/
def iterAuxPsi (N : ℕ) (t : ℝ) : ℝ :=
  (1 - (1 - t / N) ^ N)⁻¹

/-- Definitional expansion of `iterAuxPsi`. -/
theorem iterAuxPsi_def (N : ℕ) (t : ℝ) :
    iterAuxPsi N t = (1 - (1 - t / N) ^ N)⁻¹ := rfl

/-- Relation $\phi_i(Z) = p(i) \psi_N(N p(i) / Z)$ for `1 ≤ N`. -/
theorem normIterTerm_eq_mul_iterAuxPsi {a Z : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    normIterTerm a N Z = a * iterAuxPsi N (N * a / Z) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normIterTerm_def, iterAuxPsi_def, div_eq_mul_inv]
  congr 3
  field_simp [hN0]

/-- Limit auxiliary function $\eta(t) = (1 - e^{-t})^{-1}$. -/
def iterLimitEta (t : ℝ) : ℝ :=
  (1 - Real.exp (-t))⁻¹

/-- Definitional expansion of `iterLimitEta`. -/
theorem iterLimitEta_def (t : ℝ) : iterLimitEta t = (1 - Real.exp (-t))⁻¹ := rfl

end IterMaps

section IterFintype

variable {D : Type*} [Fintype D]

/-- Requiring `htEstimator` to be exact on the constant function `1` is equivalent to the
fixed-point equation `Z = normIterMap p (sampledSet c) N Z` (whenever `Z ≠ 0`). -/
theorem htEstimator_one_eq_one_iff {p : D → ℝ} {Z : ℝ} (hZ : Z ≠ 0) (N : ℕ) (c : D → ℕ) :
    htEstimator p Z N c (fun _ ↦ 1) = 1 ↔ Z = normIterMap p (sampledSet c) N Z := by
  rw [htEstimator_eq_sum_sampledSet, normIterMap_def]
  simp only [mul_one, inclusionProb_def, normIterTerm_def]
  rw [inv_mul_eq_one₀ hZ, eq_comm]

/-- Good--Turing missing-mass estimate $M' / N$, where $M' = |\{i \in D \mid c(i) = 1\}|$. -/
def goodTuringMissingMass (c : D → ℕ) (N : ℕ) : ℝ :=
  (singletonCount c : ℝ) / (N : ℝ)

/-- Definitional expansion of `goodTuringMissingMass`. -/
theorem goodTuringMissingMass_def (c : D → ℕ) (N : ℕ) :
    goodTuringMissingMass c N = (singletonCount c : ℝ) / (N : ℝ) := rfl

/-- Initial guess $Z_0 = P(S) / (1 - M' / N)$ derived from the Good--Turing missing-mass relation
$1 - P(S) / Z = M' / N$. -/
def goodTuringInitialZ (p : D → ℝ) (c : D → ℕ) (N : ℕ) : ℝ :=
  subsetMass p (sampledSet c) / (1 - goodTuringMissingMass c N)

/-- Definitional expansion of `goodTuringInitialZ`. -/
theorem goodTuringInitialZ_def (p : D → ℝ) (c : D → ℕ) (N : ℕ) :
    goodTuringInitialZ p c N = subsetMass p (sampledSet c) / (1 - goodTuringMissingMass c N) := rfl

/-- When `singletonCount c < N` and `0 < subsetMass p (sampledSet c)`, `goodTuringInitialZ` solves
the Good--Turing equation $1 - P(S) / Z_0 = M' / N$. -/
theorem one_sub_subsetMass_div_goodTuringInitialZ {p : D → ℝ} {c : D → ℕ} {N : ℕ}
    (hM' : singletonCount c < N) (hPS : 0 < subsetMass p (sampledSet c)) :
    1 - subsetMass p (sampledSet c) / goodTuringInitialZ p c N = goodTuringMissingMass c N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM'_lt : goodTuringMissingMass c N < 1 := by
    rw [goodTuringMissingMass_def, div_lt_one hNpos]
    exact Nat.cast_lt.mpr hM'
  have hden : 1 - goodTuringMissingMass c N ≠ 0 := sub_ne_zero.mpr hM'_lt.ne'
  rw [goodTuringInitialZ_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hPS.ne']
  ring

/-- When `singletonCount c < N` and `0 ≤ p`, the Good--Turing initial guess satisfies
$P(S) \le Z_0$. -/
theorem subsetMass_le_goodTuringInitialZ {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) {c : D → ℕ} {N : ℕ}
    (hM' : singletonCount c < N) :
    subsetMass p (sampledSet c) ≤ goodTuringInitialZ p c N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM'_nonneg : 0 ≤ goodTuringMissingMass c N := by
    rw [goodTuringMissingMass_def]
    positivity
  have hM'_lt : goodTuringMissingMass c N < 1 := by
    rw [goodTuringMissingMass_def, div_lt_one hNpos]
    exact Nat.cast_lt.mpr hM'
  have hden_pos : 0 < 1 - goodTuringMissingMass c N := sub_pos.mpr hM'_lt
  rw [goodTuringInitialZ_def, le_div_iff₀ hden_pos]
  exact mul_le_of_le_one_right (subsetMass_nonneg hp _) (sub_le_self 1 hM'_nonneg)

end IterFintype

end IterationAndGoodTuring

end Papers.arxiv_2507_19294
