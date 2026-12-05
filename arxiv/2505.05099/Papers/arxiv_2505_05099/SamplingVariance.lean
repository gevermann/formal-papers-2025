module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2505_05099.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Total Aggregation Weight Variance for Subset and Multinomial Client Sampling

Exact mean, second-moment, and total weight variance formulas for client aggregation weights
under uniform random `m`-subset sampling without replacement and data-size-proportional
multinomial sampling with replacement in federated learning, proved under standard Lean axioms
for arXiv:2505.05099v1 (*Balancing Client Participation in Federated Learning Using AoI*,
Alireza Javani and Zhiying Wang).

## Main declarations

- `Papers.arxiv_2505_05099.uniformSubsetMeasure`: uniform probability measure on the `m`-element
  subsets of `Fin n`.
- `Papers.arxiv_2505_05099.sum_pos_of_mem_powersetCard`,
  `Papers.arxiv_2505_05099.sum_randomPolicyWeight_eq_one`: strict positivity of subset
  data-size denominators and unit normalization of `randomPolicyWeight` for positive client data
  sizes.
- `Papers.arxiv_2505_05099.th3_random_policy_variance`,
  `Papers.arxiv_2505_05099.th3_random_policy_variance_pos`,
  `Papers.arxiv_2505_05099.remark4_random_policy_homogeneous`: exact total weight variance
  under uniform `m`-subset sampling, its denominator-positivity companion, and the homogeneous
  simplification `1 / m - 1 / n`.
- `Papers.arxiv_2505_05099.isProbDist_dataSizeWeights`,
  `Papers.arxiv_2505_05099.dataSizeUnitWeights`: probability-distribution structure and
  `unitInterval` lifting of normalized dataset-size weights `dataSizeWeights`.
- `Papers.arxiv_2505_05099.th4_probabilistic_policy_variance`,
  `Papers.arxiv_2505_05099.probPolicyMeasure`,
  `Papers.arxiv_2505_05099.hasLaw_probPolicyCount`,
  `Papers.arxiv_2505_05099.th4_probPolicyMeasure_variance`,
  `Papers.arxiv_2505_05099.remark5_probabilistic_policy_homogeneous`: exact variance
  `∑_i q_i (1 - q_i) / m` under `m` draws with replacement, concrete product-measure realization
  on `Fin m → Fin n`, specialization to `dataSizeWeights`, and homogeneous simplification
  `(1 / m) * (1 - 1 / n)`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Client selection Policies 1–2 (`\label{policy:random}`, `\label{policy:probabilistic}` at
  `main.tex:216-226`).
- Random subset selection variance (`\label{th3}`, `\label{eq:weight-datasize}` at
  `main.tex:698-725`, proof at `1589-1644`) and homogeneous reduction
  (`\label{remark:homogeneous}` at `main.tex:727-753`).
- Dataset-size-proportional selection with replacement (`\label{th4}` at `main.tex:787-792`,
  proof at `1646-1701`) and homogeneous reduction (`\label{remark5}` at `main.tex:794-807`).
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Uniform Random Subset Selection without Replacement -/

section RandomPolicy

/-- Uniform probability measure on the `m`-element subsets of `Fin n`. -/
noncomputable def uniformSubsetMeasure (n m : ℕ) : Measure (Finset (Fin n)) :=
  Measure.uniformOfFinset (Finset.univ.powersetCard m)

/-- Definitional equality for `uniformSubsetMeasure`. -/
theorem uniformSubsetMeasure_def (n m : ℕ) :
    uniformSubsetMeasure n m = Measure.uniformOfFinset (Finset.univ.powersetCard m) := by
  rfl

/-- Equivalence between `uniformSubsetMeasure n m` and `ProbabilityTheory.uniformOn` on the
collection of `m`-element subsets of `Fin n`. -/
theorem uniformSubsetMeasure_eq_uniformOn (n m : ℕ) :
    uniformSubsetMeasure n m =
      uniformOn ((Finset.univ : Finset (Fin n)).powersetCard m : Set (Finset (Fin n))) := by
  rw [uniformSubsetMeasure_def,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset
      ((Finset.univ : Finset (Fin n)).powersetCard m)]

/-- When `m ≤ n`, `uniformSubsetMeasure n m` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {n m : ℕ} (hmn : m ≤ n) :
    IsProbabilityMeasure (uniformSubsetMeasure n m) := by
  rw [uniformSubsetMeasure_eq_uniformOn]
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  exact Finset.powersetCard_nonempty.mpr (by simpa using hmn)

private lemma card_powersetCard_fin_univ (n m : ℕ) :
    (Finset.univ.powersetCard m : Finset (Finset (Fin n))).card = Nat.choose n m := by
  simp

private lemma integral_uniformSubsetMeasure {n m : ℕ} (f : Finset (Fin n) → ℝ) :
    ∫ S, f S ∂uniformSubsetMeasure n m =
      (1 / (Nat.choose n m : ℝ)) * ∑ S ∈ Finset.univ.powersetCard m, f S := by
  rw [uniformSubsetMeasure_eq_uniformOn, Finset.integral_uniformOn_finset,
    card_powersetCard_fin_univ, smul_eq_mul, one_div]

private lemma memLp_uniformSubsetMeasure {n m : ℕ} (hmn : m ≤ n) (f : Finset (Fin n) → ℝ) :
    MemLp f 2 (uniformSubsetMeasure n m) := by
  let _ := isProbabilityMeasure_uniformSubsetMeasure hmn
  refine (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr ?_
  rw [uniformSubsetMeasure_eq_uniformOn]
  exact Finset.integrable_uniformOn_finset _ _

/-- For `0 < m` and positive client data sizes `0 < d i`, every `m`-element subset `S` has
strictly positive total data size `0 < ∑ j ∈ S, d j`. -/
theorem sum_pos_of_mem_powersetCard {n m : ℕ} (hm : 0 < m) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) {S : Finset (Fin n)}
    (hS : S ∈ Finset.univ.powersetCard m) :
    0 < ∑ j ∈ S, d j := by
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  have hne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hm)
  exact Finset.sum_pos (fun j _ ↦ hd j) hne

/-- For `0 < m` and positive client data sizes `0 < d i`, the data-size-proportional weights
`randomPolicyWeight d S i` sum to `1` across all `n` clients for every `m`-element subset `S`. -/
theorem sum_randomPolicyWeight_eq_one {n m : ℕ} (hm : 0 < m) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) {S : Finset (Fin n)}
    (hS : S ∈ Finset.univ.powersetCard m) :
    ∑ i : Fin n, randomPolicyWeight d S i = 1 := by
  have hden_ne : (∑ j ∈ S, d j) ≠ 0 := (sum_pos_of_mem_powersetCard hm hd hS).ne'
  calc
    ∑ i : Fin n, randomPolicyWeight d S i
      = ∑ i ∈ S, randomPolicyWeight d S i := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
          exact randomPolicyWeight_of_notMem d hi
    _ = ∑ i ∈ S, d i / ∑ j ∈ S, d j := by
          refine Finset.sum_congr rfl fun i hi ↦ randomPolicyWeight_of_mem d hi
    _ = (∑ i ∈ S, d i) / ∑ j ∈ S, d j :=
          (Finset.sum_div S d _).symm
    _ = 1 := div_self hden_ne

/-- Mean client weight `(1 / choose n m) * ∑_{S : i ∈ S, |S| = m} d_i / ∑_{j ∈ S} d_j` under
uniform `m`-subset sampling. -/
theorem integral_randomPolicyWeight_eq {n m : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    ∫ S, randomPolicyWeight d S i ∂uniformSubsetMeasure n m =
      (1 / (Nat.choose n m : ℝ)) *
        ∑ S ∈ (Finset.univ.powersetCard m).filter (i ∈ ·), d i / ∑ j ∈ S, d j := by
  rw [integral_uniformSubsetMeasure]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- Sum of client second moments
`(1 / choose n m) * ∑_{|S| = m} ∑_{i ∈ S} d_i^2 / (∑_{j ∈ S} d_j)^2` under uniform `m`-subset
sampling. -/
theorem sum_integral_sq_randomPolicyWeight_eq {n m : ℕ} (d : Fin n → ℝ) :
    (∑ i : Fin n, ∫ S, (randomPolicyWeight d S i) ^ 2 ∂uniformSubsetMeasure n m) =
      (1 / (Nat.choose n m : ℝ)) *
        ∑ S ∈ Finset.univ.powersetCard m,
          ∑ i ∈ S, (d i) ^ 2 / (∑ j ∈ S, d j) ^ 2 := by
  simp_rw [integral_uniformSubsetMeasure]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  calc
    ∑ i : Fin n, (randomPolicyWeight d S i) ^ 2
      = ∑ i ∈ S, (randomPolicyWeight d S i) ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
          rw [randomPolicyWeight_of_notMem d hi, sq, zero_mul]
    _ = ∑ i ∈ S, (d i) ^ 2 / (∑ j ∈ S, d j) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [randomPolicyWeight_of_mem d hi, div_pow]

/-- Under uniform sampling of an `m`-element subset `S ⊆ Fin n` (`m ≤ n`), the total variance
of data-size-proportional client aggregation weights `randomPolicyWeight d S i` equals
`(1 / choose n m) ∑_{|S|=m} ∑_{i ∈ S} d_i^2 / (∑_{j ∈ S} d_j)^2 -
 ∑_i ((1 / choose n m) ∑_{S : i ∈ S} d_i / ∑_{j ∈ S} d_j)^2`. -/
theorem th3_random_policy_variance {n m : ℕ} (hmn : m ≤ n) (d : Fin n → ℝ) :
    totalWeightVariance (uniformSubsetMeasure n m) (fun i S ↦ randomPolicyWeight d S i) =
      (1 / (Nat.choose n m : ℝ)) *
          ∑ S ∈ Finset.univ.powersetCard m,
            ∑ i ∈ S, (d i) ^ 2 / (∑ j ∈ S, d j) ^ 2 -
        ∑ i : Fin n,
          ((1 / (Nat.choose n m : ℝ)) *
            ∑ S ∈ (Finset.univ.powersetCard m).filter (i ∈ ·),
              d i / ∑ j ∈ S, d j) ^ 2 := by
  let _ := isProbabilityMeasure_uniformSubsetMeasure hmn
  rw [totalWeightVariance_def]
  have hvar : ∀ i : Fin n,
      ProbabilityTheory.variance (fun S ↦ randomPolicyWeight d S i) (uniformSubsetMeasure n m) =
        (∫ S, (randomPolicyWeight d S i) ^ 2 ∂uniformSubsetMeasure n m) -
          (∫ S, randomPolicyWeight d S i ∂uniformSubsetMeasure n m) ^ 2 := fun i ↦
    variance_eq_sub (memLp_uniformSubsetMeasure hmn _)
  simp_rw [hvar, Finset.sum_sub_distrib]
  rw [sum_integral_sq_randomPolicyWeight_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_randomPolicyWeight_eq]

/-- Total weight variance formula under uniform `m`-subset sampling for `0 < m ≤ n` and strictly
positive client data sizes `0 < d i`, paired with strict positivity of the binomial normalization
`Nat.choose n m` and every subset data-size denominator `∑ j ∈ S, d j`. -/
theorem th3_random_policy_variance_pos {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) :
    0 < (Nat.choose n m : ℝ) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, 0 < ∑ j ∈ S, d j) ∧
      totalWeightVariance (uniformSubsetMeasure n m) (fun i S ↦ randomPolicyWeight d S i) =
        (1 / (Nat.choose n m : ℝ)) *
            ∑ S ∈ Finset.univ.powersetCard m,
              ∑ i ∈ S, (d i) ^ 2 / (∑ j ∈ S, d j) ^ 2 -
          ∑ i : Fin n,
            ((1 / (Nat.choose n m : ℝ)) *
              ∑ S ∈ (Finset.univ.powersetCard m).filter (i ∈ ·),
                d i / ∑ j ∈ S, d j) ^ 2 :=
  ⟨Nat.cast_pos.mpr (Nat.choose_pos hmn),
    fun _ hS ↦ sum_pos_of_mem_powersetCard hm hd hS,
    th3_random_policy_variance hmn d⟩

/-- When all client data sizes are equal to `d > 0` and `0 < m ≤ n`, the total weight variance
under uniform `m`-subset selection simplifies to `1 / m - 1 / n`. -/
theorem remark4_random_policy_homogeneous {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {d : ℝ} (hd : 0 < d) :
    totalWeightVariance (uniformSubsetMeasure n m)
        (fun i S ↦ randomPolicyWeight (fun _ ↦ d) S i) =
      1 / (m : ℝ) - 1 / (n : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  have hchoose_pos : 0 < Nat.choose n m := Nat.choose_pos hmn
  have hchoose_ne : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  rw [th3_random_policy_variance hmn (fun _ ↦ d)]
  have hterm1 :
      (1 / (Nat.choose n m : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ∑ _i ∈ S, d ^ 2 / (∑ _j ∈ S, d) ^ 2 =
        1 / (m : ℝ) := by
    have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ _i ∈ S, d ^ 2 / (∑ _j ∈ S, d) ^ 2 = 1 / (m : ℝ) := by
      intro S hS
      have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hm_ne, hd_ne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_powersetCard_fin_univ, nsmul_eq_mul]
    field_simp [hchoose_ne, hm_ne]
  have hterm2 :
      ∑ i : Fin n,
        ((1 / (Nat.choose n m : ℝ)) *
          ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·),
            d / ∑ _j ∈ S, d) ^ 2 =
        1 / (n : ℝ) := by
    have hclient : ∀ i : Fin n,
        (1 / (Nat.choose n m : ℝ)) *
          ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·),
            d / ∑ _j ∈ S, d =
          1 / (n : ℝ) := by
      intro i
      have hfilt_eq :
          ((Finset.univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·) =
            ((Finset.univ : Finset (Fin n)).powersetCard m).filter ({i} ⊆ ·) := by
        ext S
        simp
      have hfilt_card :
          (((Finset.univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·)).card =
            Nat.choose (n - 1) (m - 1) := by
        rw [hfilt_eq, Finset.card_filter_powersetCard_subset {i} Finset.univ m
          (Finset.subset_univ _)
          (by simpa only [Finset.card_singleton] using Nat.succ_le_of_lt hm)]
        simp
      have hinner : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·),
          d / ∑ _j ∈ S, d = 1 / (m : ℝ) := by
        intro S hS
        have hcard : S.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        simp only [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp [hm_ne, hd_ne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hfilt_card, nsmul_eq_mul]
      have hchoose_nat : Nat.choose (n - 1) (m - 1) * n = Nat.choose n m * m := by
        have h1 := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
        rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm, mul_comm n] at h1
        exact h1
      have hchoose_rel : (Nat.choose (n - 1) (m - 1) : ℝ) * (n : ℝ) =
          (Nat.choose n m : ℝ) * (m : ℝ) := by
        exact_mod_cast hchoose_nat
      have h_eq :
          (1 / (Nat.choose n m : ℝ)) * ((Nat.choose (n - 1) (m - 1) : ℝ) * (1 / (m : ℝ))) *
              ((Nat.choose n m : ℝ) * (m : ℝ) * (n : ℝ)) =
            (1 / (n : ℝ)) * ((Nat.choose n m : ℝ) * (m : ℝ) * (n : ℝ)) := by
        calc
          (1 / (Nat.choose n m : ℝ)) * ((Nat.choose (n - 1) (m - 1) : ℝ) * (1 / (m : ℝ))) *
              ((Nat.choose n m : ℝ) * (m : ℝ) * (n : ℝ))
            = ((Nat.choose n m : ℝ) * (1 / (Nat.choose n m : ℝ))) *
                ((m : ℝ) * (1 / (m : ℝ))) *
                  ((Nat.choose (n - 1) (m - 1) : ℝ) * (n : ℝ)) := by ring
          _ = 1 * 1 * ((Nat.choose n m : ℝ) * (m : ℝ)) := by
                rw [mul_one_div_cancel hchoose_ne, mul_one_div_cancel hm_ne, hchoose_rel]
          _ = (1 / (n : ℝ)) * ((Nat.choose n m : ℝ) * (m : ℝ) * (n : ℝ)) := by
                have hnn : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_ne
                calc
                  1 * 1 * ((Nat.choose n m : ℝ) * (m : ℝ))
                    = ((1 / (n : ℝ)) * (n : ℝ)) * ((Nat.choose n m : ℝ) * (m : ℝ)) := by
                        rw [hnn]
                        ring
                  _ = (1 / (n : ℝ)) * ((Nat.choose n m : ℝ) * (m : ℝ) * (n : ℝ)) := by ring
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hchoose_ne hm_ne) hn_ne) h_eq
    simp_rw [hclient]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  rw [hterm1, hterm2]

end RandomPolicy

/-! ### Normalized Data-Size Weights and Multinomial Selection with Replacement -/

section ProbabilisticPolicy

/-- When `0 < n` and every client has positive dataset size `0 < d i`, the total dataset size
`∑ j, d j` is strictly positive. -/
theorem sum_dataSize_pos {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) :
    0 < ∑ j : Fin n, d j := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ hd j) hne

/-- Each normalized dataset-size weight `dataSizeWeights d i` is strictly positive when
`∀ j, 0 < d j`. -/
theorem dataSizeWeights_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) (i : Fin n) :
    0 < dataSizeWeights d i := by
  rw [dataSizeWeights_apply]
  exact div_pos (hd i) (sum_dataSize_pos (Nat.zero_lt_of_lt i.isLt) hd)

/-- Each normalized dataset-size weight `dataSizeWeights d i` is nonnegative when
`∀ j, 0 ≤ d j`. -/
theorem dataSizeWeights_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i) (i : Fin n) :
    0 ≤ dataSizeWeights d i := by
  rw [dataSizeWeights_apply]
  exact div_nonneg (hd i) (Finset.sum_nonneg fun j _ ↦ hd j)

/-- For `0 < n` and positive client dataset sizes `0 < d i`, `dataSizeWeights d` sums to `1`. -/
theorem sum_dataSizeWeights {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) :
    ∑ i : Fin n, dataSizeWeights d i = 1 := by
  have hden_ne : (∑ j : Fin n, d j) ≠ 0 := (sum_dataSize_pos hn hd).ne'
  simp only [dataSizeWeights_apply, ← Finset.sum_div]
  exact div_self hden_ne

/-- For `0 < n` and positive client dataset sizes `0 < d i`, `dataSizeWeights d` is a finite
probability distribution on `Fin n`. -/
theorem isProbDist_dataSizeWeights {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) :
    IsProbDist (dataSizeWeights d) :=
  isProbDist_iff.mpr ⟨fun i ↦ (dataSizeWeights_pos hd i).le, sum_dataSizeWeights hn hd⟩

/-- Each normalized dataset-size weight `dataSizeWeights d i` belongs to `Set.Icc 0 1` when
`∀ j, 0 < d j`. -/
theorem dataSizeWeights_mem_Icc {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i)
    (i : Fin n) :
    dataSizeWeights d i ∈ Set.Icc 0 1 :=
  (isProbDist_dataSizeWeights (Nat.zero_lt_of_lt i.isLt) hd).mem_Icc i

/-- Normalized client dataset-size weights `dataSizeWeights d` bundled into `unitInterval`. -/
noncomputable def dataSizeUnitWeights {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) (i : Fin n) : unitInterval :=
  ⟨dataSizeWeights d i, dataSizeWeights_mem_Icc hd i⟩

/-- Definitional equality for `dataSizeUnitWeights`. -/
theorem dataSizeUnitWeights_def {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    dataSizeUnitWeights hd = fun i ↦ ⟨dataSizeWeights d i, dataSizeWeights_mem_Icc hd i⟩ := by
  rfl

@[simp]
theorem coe_dataSizeUnitWeights {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i)
    (i : Fin n) :
    (dataSizeUnitWeights hd i : ℝ) = dataSizeWeights d i := by
  rfl

private lemma hasLaw_cast_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial m p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) (ProbabilityTheory.binomial m p |>.map Nat.cast) P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (ProbabilityTheory.binomial m p |>.map Nat.cast)
      (ProbabilityTheory.binomial m p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa [Function.comp_def] using hcast.comp hX

/-- When `0 < m` and client `i`'s selection count `counts i` has law `Binomial(m, q i)`, the
expected aggregation weight `E[counts i / m]` equals `q i`. -/
theorem integral_probPolicyWeight_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 0 < m) (q : Fin n → unitInterval)
    (counts : Fin n → Ω → ℕ) {i : Fin n}
    (hCount : HasLaw (counts i) (ProbabilityTheory.binomial m (q i)) P) :
    ∫ ω, probPolicyWeight m (fun j ↦ counts j ω) i ∂P = (q i : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hreal := hasLaw_cast_binomial hCount
  simp_rw [probPolicyWeight_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_of_hasLaw_binomial hreal]
  field_simp [hm_ne]

/-- When `0 < m` and client `i`'s selection count `counts i` has law `Binomial(m, q i)`, the
second moment `E[(counts i / m)^2]` equals `q_i (1 - q_i) / m + q_i^2`. -/
theorem weightSecondMoment_probPolicyWeight_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 0 < m) (q : Fin n → unitInterval)
    (counts : Fin n → Ω → ℕ) {i : Fin n}
    (hCount : HasLaw (counts i) (ProbabilityTheory.binomial m (q i)) P) :
    weightSecondMoment P (fun ω ↦ probPolicyWeight m (fun j ↦ counts j ω) i) =
      (q i : ℝ) * (1 - (q i : ℝ)) / (m : ℝ) + (q i : ℝ) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hreal := hasLaw_cast_binomial hCount
  rw [weightSecondMoment_def]
  have hfun :
      (fun ω ↦ (probPolicyWeight m (fun j ↦ counts j ω) i) ^ 2) =
        fun ω ↦ (counts i ω : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2) := by
    ext ω
    rw [probPolicyWeight_def, div_pow, div_eq_mul_inv, one_div]
  rw [hfun, integral_mul_const]
  have hsq : ∫ ω, (counts i ω : ℝ) ^ 2 ∂P =
      (q i : ℝ) * (1 - (q i : ℝ)) * (m : ℝ) + ((q i : ℝ) * (m : ℝ)) ^ 2 := by
    rw [← integral_map hreal.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hreal.map_eq]
    exact integral_sq_id_map_cast_binomial m (q i)
  rw [hsq]
  field_simp [hm_ne]

/-- Under `m > 0` selections with replacement where each client `i`'s selection count `counts i`
has law `Binomial(m, q_i)` and aggregation weight `counts i / m`, the total weight variance
equals `∑_{i=1}^n q_i (1 - q_i) / m`. -/
theorem th4_probabilistic_policy_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 0 < m) (q : Fin n → unitInterval)
    (counts : Fin n → Ω → ℕ)
    (hCounts : ∀ i : Fin n, HasLaw (counts i) (ProbabilityTheory.binomial m (q i)) P) :
    totalWeightVariance P (fun i ω ↦ probPolicyWeight m (fun j ↦ counts j ω) i) =
      ∑ i : Fin n, (q i : ℝ) * (1 - (q i : ℝ)) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [totalWeightVariance_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreal := hasLaw_cast_binomial (hCounts i)
  have hw_eq : (fun ω ↦ probPolicyWeight m (fun j ↦ counts j ω) i) =
      fun ω ↦ (counts i ω : ℝ) * (1 / (m : ℝ)) := by
    ext ω
    rw [probPolicyWeight_def, div_eq_mul_inv, one_div]
  rw [hw_eq, variance_mul_const, variance_of_hasLaw_binomial hreal]
  field_simp [hm_ne]

/-- Single-draw probability measure on `Fin n` with point probabilities
`q : Fin n → unitInterval`. -/
noncomputable def probPolicyDrawMeasure {n : ℕ} (q : Fin n → unitInterval) : Measure (Fin n) :=
  ∑ i : Fin n, (unitInterval.toNNReal (q i) : ℝ≥0∞) • Measure.dirac i

/-- Definitional equality for `probPolicyDrawMeasure`. -/
theorem probPolicyDrawMeasure_def {n : ℕ} (q : Fin n → unitInterval) :
    probPolicyDrawMeasure q =
      ∑ i : Fin n, (unitInterval.toNNReal (q i) : ℝ≥0∞) • Measure.dirac i := by
  rfl

/-- When `∑ i, (q i : ℝ) = 1`, `probPolicyDrawMeasure q` is a probability measure. -/
theorem isProbabilityMeasure_probPolicyDrawMeasure {n : ℕ} {q : Fin n → unitInterval}
    (hq : ∑ i : Fin n, (q i : ℝ) = 1) :
    IsProbabilityMeasure (probPolicyDrawMeasure q) := by
  refine ⟨?_⟩
  rw [probPolicyDrawMeasure_def, sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hnn : ∑ i : Fin n, unitInterval.toNNReal (q i) = 1 := by
    ext
    push_cast
    exact hq
  have henn := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hnn
  push_cast at henn
  exact henn

/-- Product measure on `Fin m → Fin n` modeling `m` independent client draws with replacement
from `probPolicyDrawMeasure q`. -/
noncomputable def probPolicyMeasure (m : ℕ) {n : ℕ} (q : Fin n → unitInterval) :
    Measure (Fin m → Fin n) :=
  Measure.pi fun _ : Fin m ↦ probPolicyDrawMeasure q

/-- Definitional equality for `probPolicyMeasure`. -/
theorem probPolicyMeasure_def (m : ℕ) {n : ℕ} (q : Fin n → unitInterval) :
    probPolicyMeasure m q = Measure.pi fun _ : Fin m ↦ probPolicyDrawMeasure q := by
  rfl

/-- When `∑ i, (q i : ℝ) = 1`, `probPolicyMeasure m q` is a probability measure on
`Fin m → Fin n`. -/
theorem isProbabilityMeasure_probPolicyMeasure (m : ℕ) {n : ℕ} {q : Fin n → unitInterval}
    (hq : ∑ i : Fin n, (q i : ℝ) = 1) :
    IsProbabilityMeasure (probPolicyMeasure m q) := by
  let _ := isProbabilityMeasure_probPolicyDrawMeasure hq
  rw [probPolicyMeasure_def]
  infer_instance

/-- Number of times client `i` is selected across `m` draws `ω : Fin m → Fin n`. -/
def probPolicyCount {m n : ℕ} (i : Fin n) (ω : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin m ↦ ω r = i)).card

/-- Definitional equality for `probPolicyCount`. -/
theorem probPolicyCount_def {m n : ℕ} (i : Fin n) (ω : Fin m → Fin n) :
    probPolicyCount i ω = (Finset.univ.filter (fun r : Fin m ↦ ω r = i)).card := by
  rfl

/-- For every draw sequence `ω : Fin m → Fin n` with `0 < m`, the aggregation weights
`probPolicyWeight m (fun j ↦ probPolicyCount j ω)` sum to `1` across all `n` clients. -/
theorem sum_probPolicyWeight_probPolicyCount {m n : ℕ} (hm : 0 < m) (ω : Fin m → Fin n) :
    ∑ i : Fin n, probPolicyWeight m (fun j ↦ probPolicyCount j ω) i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_counts : ∑ i : Fin n, probPolicyCount i ω = m := by
    simp only [probPolicyCount_def, Finset.card_eq_sum_ones]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    simp
  simp only [probPolicyWeight_def, ← Finset.sum_div, ← Nat.cast_sum, hsum_counts]
  exact div_self hm_ne

private lemma probPolicyDrawMeasure_singleton {n : ℕ} (q : Fin n → unitInterval) (i : Fin n) :
    probPolicyDrawMeasure q {i} = (unitInterval.toNNReal (q i) : ℝ≥0∞) := by
  rw [probPolicyDrawMeasure_def, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Measure.dirac_apply' _ (measurableSet_singleton i), hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When `∑ i, (q i : ℝ) = 1`, each client's selection count `probPolicyCount i` has law
`Binomial(m, q i)` under `probPolicyMeasure m q`. -/
theorem hasLaw_probPolicyCount (m : ℕ) {n : ℕ} {q : Fin n → unitInterval}
    (hq : ∑ i : Fin n, (q i : ℝ) = 1) (i : Fin n) :
    HasLaw (probPolicyCount i) (ProbabilityTheory.binomial m (q i)) (probPolicyMeasure m q) := by
  let _ := isProbabilityMeasure_probPolicyDrawMeasure hq
  let ind : Fin m → (Fin m → Fin n) → ℕ := fun r ω ↦ if ω r = i then 1 else 0
  have hcount_eq : probPolicyCount i = fun ω ↦ ∑ r : Fin m, ind r ω := by
    ext ω
    simp [probPolicyCount_def, ind, Finset.sum_boole]
  have hind_law : ∀ r : Fin m,
      HasLaw (ind r) (bernoulliMeasure (1 : ℕ) 0 (q i)) (probPolicyMeasure m q) := by
    intro r
    have heval : HasLaw (fun ω : Fin m → Fin n ↦ ω r)
        (probPolicyDrawMeasure q) (probPolicyMeasure m q) :=
      (measurePreserving_eval (fun _ : Fin m ↦ probPolicyDrawMeasure q) r).hasLaw
    have hmap : HasLaw (fun x : Fin n ↦ if x = i then (1 : ℕ) else 0)
        (bernoulliMeasure (1 : ℕ) 0 (q i)) (probPolicyDrawMeasure q) := by
      refine ⟨Measurable.of_discrete.aemeasurable, eq_bernoulliMeasure ?_ ?_ ?_ ?_⟩
      · intro s _ h1 h0
        have huniv : (fun x : Fin n ↦ if x = i then (1 : ℕ) else 0) ⁻¹' s = Set.univ := by
          ext x
          by_cases hx : x = i <;> simp [hx, h1, h0]
        rw [Measure.map_apply Measurable.of_discrete .of_discrete, huniv, measure_univ]
      · intro s _ h1 h0
        have hpre : (fun x : Fin n ↦ if x = i then (1 : ℕ) else 0) ⁻¹' s = {i} := by
          ext x
          by_cases hx : x = i <;> simp [hx, h1, h0]
        rw [Measure.map_apply Measurable.of_discrete .of_discrete, hpre,
          probPolicyDrawMeasure_singleton]
      · intro s _ h1 h0
        have hpre :
            (fun x : Fin n ↦ if x = i then (1 : ℕ) else 0) ⁻¹' s = ({i} : Set (Fin n))ᶜ := by
          ext x
          by_cases hx : x = i <;> simp [hx, h1, h0]
        have hcompl := prob_compl_eq_one_sub (μ := probPolicyDrawMeasure q)
          (measurableSet_singleton i)
        rw [Measure.map_apply Measurable.of_discrete .of_discrete, hpre, hcompl,
          probPolicyDrawMeasure_singleton, ← ENNReal.coe_one, ← ENNReal.coe_sub]
        have hsub : 1 - unitInterval.toNNReal (q i) =
            unitInterval.toNNReal (unitInterval.symm (q i)) := by
          have hle : unitInterval.toNNReal (q i) ≤ 1 := (q i).2.2
          ext
          rw [NNReal.coe_sub hle]
          exact (unitInterval.coe_symm_eq (q i)).symm
        rw [hsub]
      · intro s _ h1 h0
        have hemp : (fun x : Fin n ↦ if x = i then (1 : ℕ) else 0) ⁻¹' s = ∅ := by
          ext x
          by_cases hx : x = i <;> simp [hx, h1, h0]
        rw [Measure.map_apply Measurable.of_discrete .of_discrete, hemp, measure_empty]
    simpa [ind, Function.comp_def] using hmap.comp heval
  have hindep : iIndepFun ind (probPolicyMeasure m q) := by
    rw [probPolicyMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin m ↦ probPolicyDrawMeasure q)
      (X := fun _ (x : Fin n) ↦ if x = i then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [hcount_eq]
  simpa only [Fintype.card_fin] using iIndepFun.hasLaw_sum_bernoulli hindep hind_law

/-- Concrete total weight variance on `probPolicyMeasure m (dataSizeUnitWeights hd)` for `0 < n`,
`0 < m`, and positive client dataset sizes `0 < d i`: the variance of `probPolicyCount / m`
across all `n` clients equals `∑ i, dataSizeWeights d i * (1 - dataSizeWeights d i) / m`. -/
theorem th4_probPolicyMeasure_variance {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    totalWeightVariance (probPolicyMeasure m (dataSizeUnitWeights hd))
        (fun i ω ↦ probPolicyWeight m (fun j ↦ probPolicyCount j ω) i) =
      ∑ i : Fin n, dataSizeWeights d i * (1 - dataSizeWeights d i) / (m : ℝ) := by
  have hsum : ∑ i : Fin n, (dataSizeUnitWeights hd i : ℝ) = 1 := by
    simpa using sum_dataSizeWeights hn hd
  rw [th4_probabilistic_policy_variance hm (dataSizeUnitWeights hd)
    (fun i ↦ probPolicyCount i) (hasLaw_probPolicyCount m hsum)]
  simp

/-- When all `n > 0` clients have equal dataset size `d > 0` so that `q_i = d / ∑_j d = 1 / n`
and `0 < m`, the total weight variance under `m` selections with replacement simplifies to
`(1 / m) * (1 - 1 / n)`. -/
theorem remark5_probabilistic_policy_homogeneous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {d : ℝ} (hd : 0 < d)
    (q : Fin n → unitInterval) (hq : ∀ i : Fin n, (q i : ℝ) = dataSizeWeights (fun _ ↦ d) i)
    (counts : Fin n → Ω → ℕ)
    (hCounts : ∀ i : Fin n, HasLaw (counts i) (ProbabilityTheory.binomial m (q i)) P) :
    totalWeightVariance P (fun i ω ↦ probPolicyWeight m (fun j ↦ counts j ω) i) =
      (1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  have hq_val : ∀ i : Fin n, (q i : ℝ) = 1 / (n : ℝ) := by
    intro i
    rw [hq i, dataSizeWeights_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hd_ne]
  rw [th4_probabilistic_policy_variance hm q counts hCounts]
  simp only [hq_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne, hm_ne]

end ProbabilisticPolicy

end Papers.arxiv_2505_05099
