module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stacked Area Charts, Wiggle Minimization, and Prefix-Sum Minimization

Core mathematical definitions and reduction lemmas from Section 2 (`section:prelims`) of
Alexander Dobler and Martin Nöllenburg, *On Minimizing Wiggle in Stacked Area Charts*
(`arXiv:2506.21175`).

## Main definitions

* `Papers.arxiv_2506_21175.IsTimeSeriesFamily`: nonnegativity of an `n`-family of `ℓ`-time series.
* `Papers.arxiv_2506_21175.IsBalanced`: constant column sum across all `ℓ` time points.
* `Papers.arxiv_2506_21175.wiggle`: cumulative border wiggle `W^π_{i, j}` (`main.tex:298`).
* `Papers.arxiv_2506_21175.pWiggleCost`: unweighted `p`-wiggle objective (`main.tex:300-302`).
* `Papers.arxiv_2506_21175.weightedPWiggleCost`: weighted `p`-wiggle objective
  (`main.tex:309-314`).
* `Papers.arxiv_2506_21175.prefixSum`, `Papers.arxiv_2506_21175.minPrefixSumCost`:
  prefix sums `P^π_i` and the `Min-Σ|Prefixsum|` objective (`main.tex:321-329`).

## Main results

* `Papers.arxiv_2506_21175.lemma_prefsumsum_to_wigglemin` and
  `Papers.arxiv_2506_21175.lemma_wigglemin_to_prefsumsum`: Lemma 2.1
  (`lemma:prefsumsumtowigglemin`, `main.tex:332-336`).
* `Papers.arxiv_2506_21175.lemma_wigglemin_to_weighted_wigglemin`: Lemma 2.2
  (`lemma:wigglemintoweightedwigglemin`, `main.tex:351-354`).
-/

public section

namespace Papers.arxiv_2506_21175

/-- A family `F` of `n` `ℓ`-time series is valid if every data point is nonnegative
(`main.tex:291`). -/
def IsTimeSeriesFamily {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) : Prop :=
  ∀ i j, 0 ≤ F i j

/-- Characterization of `IsTimeSeriesFamily` as pointwise nonnegativity. -/
theorem isTimeSeriesFamily_iff {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} :
    IsTimeSeriesFamily F ↔ ∀ i j, 0 ≤ F i j := by rfl

/-- Pointwise nonnegativity from `IsTimeSeriesFamily`. -/
theorem IsTimeSeriesFamily.nonneg {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} (hF : IsTimeSeriesFamily F)
    (i : Fin n) (j : Fin ℓ) : 0 ≤ F i j :=
  hF i j

/-- A family `F` of `ℓ`-time series is balanced if the sum of all time series is constant across
all time points (`main.tex:292`). -/
def IsBalanced {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) : Prop :=
  ∀ j₁ j₂ : Fin ℓ, ∑ i, F i j₁ = ∑ i, F i j₂

/-- Characterization of `IsBalanced` as equality of column sums across all time points. -/
theorem isBalanced_iff {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} :
    IsBalanced F ↔ ∀ j₁ j₂ : Fin ℓ, ∑ i, F i j₁ = ∑ i, F i j₂ := by rfl

/-- The wiggle value `W^π_{i, j} = ∑_{k=1}^i (π(k)(j+1) - π(k)(j))` for `i ∈ {0, ..., n}` and
`j ∈ {0, ..., ℓ - 2}` (`main.tex:298`). -/
def wiggle {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : ℕ) (j : Fin (ℓ - 1)) : ℝ :=
  ∑ k : Fin n with k.val < i,
    (F (π k) ⟨j.val + 1, by omega⟩ - F (π k) ⟨j.val, by omega⟩)

/-- The unweighted `p`-wiggle objective `∑_{i=1}^n ∑_{j=1}^{ℓ-1} |W^π_{i, j}|^p`
(Problem `p-WiggleMin`, `main.tex:300-302`). -/
def pWiggleCost (p : ℕ) {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (ℓ - 1), |wiggle F π (i.val + 1) j| ^ p

/-- The average border weight `(π(i)(j) + π(i)(j+1) + π(i+1)(j) + π(i+1)(j+1)) / 4`, where
`π(n + 1)` is the identically zero time series (`main.tex:312-313`). -/
noncomputable def borderWeight {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin (ℓ - 1)) : ℝ :=
  let nextSum : ℝ :=
    if h : i.val + 1 < n then
      F (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩ + F (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩
    else 0
  (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩ + nextSum) / 4

/-- The weighted `p`-wiggle objective (Problem `Weighted-p-WiggleMin`, `main.tex:309-314`). -/
noncomputable def weightedPWiggleCost (p : ℕ) {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (ℓ - 1), borderWeight F π i j * |wiggle F π (i.val + 1) j| ^ p

/-- The `i`-th prefix sum `P^π_i = ∑_{j=1}^i π(j)` (`main.tex:329`). -/
def prefixSum {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : ℕ) : ℝ :=
  ∑ j : Fin n with j.val < i, S (π j)

/-- The `Min-Σ|Prefixsum|` objective `∑_{i=1}^n |P^π_i|` (`main.tex:321-323`). -/
def minPrefixSumCost {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, |prefixSum S π (i.val + 1)|

/-! ### Basic API for `wiggle`, `borderWeight`, `prefixSum`, and objective costs -/

@[simp]
theorem wiggle_zero {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (j : Fin (ℓ - 1)) : wiggle F π 0 j = 0 := by
  simp [wiggle]

/-- Step recurrence for cumulative wiggle across consecutive rows. -/
theorem wiggle_succ {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin (ℓ - 1)) :
    wiggle F π (i.val + 1) j =
      wiggle F π i.val j + (F (π i) ⟨j.val + 1, by omega⟩ - F (π i) ⟨j.val, by omega⟩) := by
  unfold wiggle
  have hfilter :
      (Finset.univ.filter fun k : Fin n => k.val < i.val + 1) =
        insert i (Finset.univ.filter fun k : Fin n => k.val < i.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n => k.val < i.val) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- For a balanced family of time series, the top-border wiggle vanishes at every time interval. -/
theorem wiggle_full_eq_zero {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} (hbal : IsBalanced F)
    (π : Equiv.Perm (Fin n)) (j : Fin (ℓ - 1)) : wiggle F π n j = 0 := by
  unfold wiggle
  have hall : (Finset.univ.filter fun k : Fin n => k.val < n) = Finset.univ := by
    ext k; simp
  rw [hall, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, F (π k) ⟨j.val + 1, by omega⟩ =
      ∑ k : Fin n, F k ⟨j.val + 1, by omega⟩ :=
    Equiv.sum_comp π (fun k => F k ⟨j.val + 1, by omega⟩)
  have h2 : ∑ k : Fin n, F (π k) ⟨j.val, by omega⟩ =
      ∑ k : Fin n, F k ⟨j.val, by omega⟩ :=
    Equiv.sum_comp π (fun k => F k ⟨j.val, by omega⟩)
  rw [h1, h2, hbal ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩, sub_self]

/-- Unweighted `p`-wiggle cost is nonnegative. -/
theorem pWiggleCost_nonneg (p : ℕ) {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) : 0 ≤ pWiggleCost p F π := by
  unfold pWiggleCost
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Border weights are nonnegative for any valid (nonnegative) family of time series. -/
theorem borderWeight_nonneg {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} (hF : IsTimeSeriesFamily F)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin (ℓ - 1)) : 0 ≤ borderWeight F π i j := by
  unfold borderWeight
  dsimp only
  split_ifs with h
  · have h1 := hF (π i) ⟨j.val, by omega⟩
    have h2 := hF (π i) ⟨j.val + 1, by omega⟩
    have h3 := hF (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩
    have h4 := hF (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩
    linarith
  · have h1 := hF (π i) ⟨j.val, by omega⟩
    have h2 := hF (π i) ⟨j.val + 1, by omega⟩
    linarith

/-- Weighted `p`-wiggle cost is nonnegative for any valid family of time series. -/
theorem weightedPWiggleCost_nonneg (p : ℕ) {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ}
    (hF : IsTimeSeriesFamily F) (π : Equiv.Perm (Fin n)) : 0 ≤ weightedPWiggleCost p F π := by
  unfold weightedPWiggleCost
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (borderWeight_nonneg hF π i j) (by positivity)

@[simp]
theorem prefixSum_zero {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefixSum S π 0 = 0 := by
  simp [prefixSum]

/-- Step recurrence for prefix sums `P^π_{i+1} = P^π_i + S (π i)`. -/
theorem prefixSum_succ {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    prefixSum S π (i.val + 1) = prefixSum S π i.val + S (π i) := by
  unfold prefixSum
  have hfilter :
      (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- The final prefix sum `P^π_n` equals the total sum `∑ i, S i`. -/
theorem prefixSum_full {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefixSum S π n = ∑ i : Fin n, S i := by
  unfold prefixSum
  have hall : (Finset.univ.filter fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hall]
  exact Equiv.sum_comp π S

/-- The `Min-Σ|Prefixsum|` objective is nonnegative. -/
theorem minPrefixSumCost_nonneg {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    0 ≤ minPrefixSumCost S π :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Negating every element of `S` preserves the `Min-Σ|Prefixsum|` cost of every permutation. -/
theorem minPrefixSumCost_neg {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    minPrefixSumCost (fun i => -S i) π = minPrefixSumCost S π := by
  unfold minPrefixSumCost prefixSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_neg_distrib, abs_neg]

/-- Expansion of `minPrefixSumCost` as the sum of absolute prefix sums. -/
theorem minPrefixSumCost_eq_sum {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    minPrefixSumCost S π = ∑ i : Fin n, |prefixSum S π (i.val + 1)| := by rfl

/-- Expansion of `prefixSum` as a filtered sum over indices `< i`. -/
theorem prefixSum_eq_sum {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : ℕ) :
    prefixSum S π i = ∑ j : Fin n with j.val < i, S (π j) := by rfl

/-- Expansion of `wiggle` as a filtered sum of time-step differences. -/
theorem wiggle_eq_sum {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : ℕ) (j : Fin (ℓ - 1)) :
    wiggle F π i j =
      ∑ k : Fin n with k.val < i,
        (F (π k) ⟨j.val + 1, by omega⟩ - F (π k) ⟨j.val, by omega⟩) := by rfl

/-- Expansion of `pWiggleCost` as a double sum of `|W^π_{i,j}|^p`. -/
theorem pWiggleCost_eq_sum (p : ℕ) {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) :
    pWiggleCost p F π = ∑ i : Fin n, ∑ j : Fin (ℓ - 1), |wiggle F π (i.val + 1) j| ^ p := by rfl

/-- Expansion of `borderWeight` at row `i` and interval `j`. -/
theorem borderWeight_eq {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin (ℓ - 1)) :
    borderWeight F π i j =
      (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩ +
        if h : i.val + 1 < n then
          F (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩ + F (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩
        else 0) / 4 := by rfl

/-- Expansion of `weightedPWiggleCost` as a double weighted sum. -/
theorem weightedPWiggleCost_eq_sum (p : ℕ) {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) :
    weightedPWiggleCost p F π =
      ∑ i : Fin n, ∑ j : Fin (ℓ - 1),
        borderWeight F π i j * |wiggle F π (i.val + 1) j| ^ p := by rfl

/-! ### Lemma 2.1 (`lemma:prefsumsumtowigglemin`, `main.tex:332-336`) -/

/-- Forward construction of Lemma 2.1 (`main.tex:340-344`): maps `s_i` to `(0, s_i)` if `s_i ≥ 0`
and `(-s_i, 0)` otherwise. -/
noncomputable def prefSumToTwoTimeSeries {n : ℕ} (S : Fin n → ℝ) : Fin n → Fin 2 → ℝ :=
  fun i j =>
    if j.val = 0 then
      if 0 ≤ S i then 0 else -S i
    else
      if 0 ≤ S i then S i else 0

/-- Entrywise unfolding equation for `prefSumToTwoTimeSeries`. -/
theorem prefSumToTwoTimeSeries_apply {n : ℕ} (S : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    prefSumToTwoTimeSeries S i j =
      if j.val = 0 then
        if 0 ≤ S i then 0 else -S i
      else
        if 0 ≤ S i then S i else 0 := by rfl

/-- The time difference `f_i(2) - f_i(1)` recovers `S i`. -/
theorem prefSumToTwoTimeSeries_diff {n : ℕ} (S : Fin n → ℝ) (i : Fin n) :
    prefSumToTwoTimeSeries S i 1 - prefSumToTwoTimeSeries S i 0 = S i := by
  simp only [prefSumToTwoTimeSeries, Fin.val_one, Fin.val_zero, one_ne_zero, ↓reduceIte]
  split_ifs <;> ring

/-- Every data point in `prefSumToTwoTimeSeries S` is nonnegative. -/
theorem prefSumToTwoTimeSeries_nonneg {n : ℕ} (S : Fin n → ℝ) :
    IsTimeSeriesFamily (prefSumToTwoTimeSeries S) := by
  intro i j
  unfold prefSumToTwoTimeSeries
  split_ifs with h1 h2 h3 <;> linarith

/-- Every data point in `prefSumToTwoTimeSeries S` is bounded by `|S i|`. -/
theorem prefSumToTwoTimeSeries_le_abs {n : ℕ} (S : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    prefSumToTwoTimeSeries S i j ≤ |S i| := by
  unfold prefSumToTwoTimeSeries
  split_ifs with h1 h2 h3
  · exact abs_nonneg _
  · rw [abs_of_neg (not_le.mp h2)]
  · rw [abs_of_nonneg h3]
  · exact abs_nonneg _

/-- If `∑ S = 0`, the constructed 2-time-point instance is balanced. -/
theorem prefSumToTwoTimeSeries_isBalanced {n : ℕ} {S : Fin n → ℝ} (hsum : ∑ i, S i = 0) :
    IsBalanced (prefSumToTwoTimeSeries S) := by
  intro j₁ j₂
  have hdiff :
      ∑ i : Fin n, prefSumToTwoTimeSeries S i 1 -
        ∑ i : Fin n, prefSumToTwoTimeSeries S i 0 = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [prefSumToTwoTimeSeries_diff]
    exact hsum
  have h01 : ∑ i : Fin n, prefSumToTwoTimeSeries S i 0 =
      ∑ i : Fin n, prefSumToTwoTimeSeries S i 1 := by
    linarith
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-- Permutation-wise objective equality for Lemma 2.1. -/
theorem pWiggleCost_one_prefSumToTwoTimeSeries {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    pWiggleCost 1 (prefSumToTwoTimeSeries S) π = minPrefixSumCost S π := by
  unfold pWiggleCost minPrefixSumCost wiggle prefixSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one, pow_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact prefSumToTwoTimeSeries_diff S (π k)

/-- **Lemma 2.1, forward direction** (`lemma:prefsumsumtowigglemin`, `main.tex:332-334`):
every `Min-Σ|Prefixsum|` instance `S` converts to a 2-time-point `1-WiggleMin` instance `F`
preserving solution values for every permutation, balanced whenever `∑ S = 0`, with data points
bounded by `|S i|`. -/
theorem lemma_prefsumsum_to_wigglemin {n : ℕ} (S : Fin n → ℝ) :
    ∃ F : Fin n → Fin 2 → ℝ,
      IsTimeSeriesFamily F ∧
      (∀ x : ℝ, (∃ π, minPrefixSumCost S π = x) ↔ (∃ π, pWiggleCost 1 F π = x)) ∧
      ((∑ i, S i = 0) → IsBalanced F) ∧
      (∀ i j, F i j ≤ |S i|) := by
  refine ⟨prefSumToTwoTimeSeries S, prefSumToTwoTimeSeries_nonneg S, fun x => ?_,
    prefSumToTwoTimeSeries_isBalanced, prefSumToTwoTimeSeries_le_abs S⟩
  constructor <;> rintro ⟨π, hπ⟩
  · exact ⟨π, (pWiggleCost_one_prefSumToTwoTimeSeries S π).trans hπ⟩
  · exact ⟨π, (pWiggleCost_one_prefSumToTwoTimeSeries S π).symm.trans hπ⟩

/-- Converse construction of Lemma 2.1 (`main.tex:347`): maps a 2-time-point series `f_i` to
`f_i(2) - f_i(1)`. -/
def twoTimeSeriesToPrefSum {n : ℕ} (F : Fin n → Fin 2 → ℝ) : Fin n → ℝ :=
  fun i => F i 1 - F i 0

/-- Permutation-wise objective equality for the converse of Lemma 2.1. -/
theorem minPrefixSumCost_twoTimeSeriesToPrefSum {n : ℕ} (F : Fin n → Fin 2 → ℝ)
    (π : Equiv.Perm (Fin n)) :
    minPrefixSumCost (twoTimeSeriesToPrefSum F) π = pWiggleCost 1 F π := by
  unfold minPrefixSumCost pWiggleCost prefixSum wiggle twoTimeSeriesToPrefSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one, pow_one]
  rfl

/-- **Lemma 2.1, converse direction** (`lemma:prefsumsumtowigglemin`, `main.tex:335`):
every 2-time-point `1-WiggleMin` instance `F` converts to a `Min-Σ|Prefixsum|` instance `S`
preserving solution values. -/
theorem lemma_wigglemin_to_prefsumsum {n : ℕ} (F : Fin n → Fin 2 → ℝ) :
    ∃ S : Fin n → ℝ,
      ∀ x : ℝ, (∃ π, minPrefixSumCost S π = x) ↔ (∃ π, pWiggleCost 1 F π = x) := by
  refine ⟨twoTimeSeriesToPrefSum F, fun x => ?_⟩
  constructor <;> rintro ⟨π, hπ⟩
  · exact ⟨π, (minPrefixSumCost_twoTimeSeriesToPrefSum F π).symm.trans hπ⟩
  · exact ⟨π, (minPrefixSumCost_twoTimeSeriesToPrefSum F π).trans hπ⟩

/-! ### Lemma 2.2 (`lemma:wigglemintoweightedwigglemin`, `main.tex:351-354`) -/

/-- Nonnegative upper bound `M` on all data points of `F`. -/
noncomputable def maxDataPoint {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin ℓ)).Nonempty then
    max 0 (Finset.univ.sup' h fun p => F p.1 p.2)
  else 0

/-- `maxDataPoint F` is always nonnegative. -/
theorem maxDataPoint_nonneg {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) : 0 ≤ maxDataPoint F := by
  unfold maxDataPoint
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Every data point of `F` is at most `maxDataPoint F`. -/
theorem le_maxDataPoint {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (i : Fin n) (j : Fin ℓ) :
    F i j ≤ maxDataPoint F := by
  unfold maxDataPoint
  have hne : (Finset.univ : Finset (Fin n × Fin ℓ)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  simp only [hne, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (f := fun p : Fin n × Fin ℓ => F p.1 p.2) (Finset.mem_univ (i, j)))
    (le_max_right _ _)

/-- Construction of Lemma 2.2 (`main.tex:358-367`): embeds an `ℓ`-time-point instance `F` into a
`(4 * ℓ + 1)`-time-point instance centered at height `M` (repeating each step `d = f(j+1) - f(j)`
via the 4-step pattern `M, M + d, M, M - d, M` and padding the tail with constant `M`). -/
def unweightedToWeighted {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ) :
    Fin n → Fin (4 * ℓ + 1) → ℝ :=
  fun i t =>
    let q := t.val / 4
    let r := t.val % 4
    if hq : q + 1 < ℓ then
      let d := F i ⟨q + 1, hq⟩ - F i ⟨q, by omega⟩
      if r = 1 then M + d
      else if r = 3 then M - d
      else M
    else M

/-- Entrywise unfolding equation for `unweightedToWeighted`. -/
theorem unweightedToWeighted_apply {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ)
    (i : Fin n) (t : Fin (4 * ℓ + 1)) :
    unweightedToWeighted F M i t =
      let q := t.val / 4
      let r := t.val % 4
      if hq : q + 1 < ℓ then
        let d := F i ⟨q + 1, hq⟩ - F i ⟨q, by omega⟩
        if r = 1 then M + d
        else if r = 3 then M - d
        else M
      else M := by rfl

/-- All data points of `unweightedToWeighted F M` are nonnegative when `M` dominates `F`. -/
theorem unweightedToWeighted_nonneg {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ}
    (hF : IsTimeSeriesFamily F) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, F i j ≤ M) :
    IsTimeSeriesFamily (unweightedToWeighted F M) := by
  intro i t
  unfold unweightedToWeighted
  dsimp only
  split_ifs with hq hr1 hr3
  · linarith [hF i ⟨t.val / 4 + 1, hq⟩, hM i ⟨t.val / 4, by omega⟩]
  · linarith [hF i ⟨t.val / 4, by omega⟩, hM i ⟨t.val / 4 + 1, hq⟩]
  · exact hM0
  · exact hM0

/-- All data points of `unweightedToWeighted F M` are bounded by `2 * M`. -/
theorem unweightedToWeighted_le {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ}
    (hF : IsTimeSeriesFamily F) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, F i j ≤ M)
    (i : Fin n) (t : Fin (4 * ℓ + 1)) :
    unweightedToWeighted F M i t ≤ 2 * M := by
  unfold unweightedToWeighted
  dsimp only
  split_ifs with hq hr1 hr3
  · linarith [hF i ⟨t.val / 4, by omega⟩, hM i ⟨t.val / 4 + 1, hq⟩]
  · linarith [hF i ⟨t.val / 4 + 1, hq⟩, hM i ⟨t.val / 4, by omega⟩]
  · linarith
  · linarith

private lemma unweightedToWeighted_at_block {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ)
    (i : Fin n) (j : Fin (ℓ - 1)) :
    unweightedToWeighted F M i ⟨4 * j.val, by omega⟩ = M ∧
    unweightedToWeighted F M i ⟨4 * j.val + 1, by omega⟩ =
      M + (F i ⟨j.val + 1, by omega⟩ - F i ⟨j.val, by omega⟩) ∧
    unweightedToWeighted F M i ⟨4 * j.val + 2, by omega⟩ = M ∧
    unweightedToWeighted F M i ⟨4 * j.val + 3, by omega⟩ =
      M - (F i ⟨j.val + 1, by omega⟩ - F i ⟨j.val, by omega⟩) ∧
    unweightedToWeighted F M i ⟨4 * j.val + 4, by omega⟩ = M := by
  have hj : j.val + 1 < ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold unweightedToWeighted <;> dsimp only
  · have hq : (4 * j.val) / 4 = j.val := by omega
    have hr : (4 * j.val) % 4 = 0 := by omega
    simp [hq, hr, hj]
  · have hq : (4 * j.val + 1) / 4 = j.val := by omega
    have hr : (4 * j.val + 1) % 4 = 1 := by omega
    simp [hq, hr, hj]
  · have hq : (4 * j.val + 2) / 4 = j.val := by omega
    have hr : (4 * j.val + 2) % 4 = 2 := by omega
    simp [hq, hr, hj]
  · have hq : (4 * j.val + 3) / 4 = j.val := by omega
    have hr : (4 * j.val + 3) % 4 = 3 := by omega
    simp [hq, hr, hj]
  · have hq : (4 * j.val + 4) / 4 = j.val + 1 := by omega
    have hr : (4 * j.val + 4) % 4 = 0 := by omega
    simp [hq, hr]

private lemma unweightedToWeighted_tail {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ)
    (i : Fin n) (t : Fin (4 * ℓ + 1)) (ht : 4 * (ℓ - 1) ≤ t.val) :
    unweightedToWeighted F M i t = M := by
  unfold unweightedToWeighted
  dsimp only
  split_ifs with hq hr1 hr3
  · omega
  · omega
  · rfl
  · rfl

private lemma abs_wiggle_unweightedToWeighted_block {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ)
    (π : Equiv.Perm (Fin n)) (i : ℕ) (j : Fin (ℓ - 1)) :
    |wiggle (unweightedToWeighted F M) π i ⟨4 * j.val, by omega⟩| = |wiggle F π i j| ∧
    |wiggle (unweightedToWeighted F M) π i ⟨4 * j.val + 1, by omega⟩| = |wiggle F π i j| ∧
    |wiggle (unweightedToWeighted F M) π i ⟨4 * j.val + 2, by omega⟩| = |wiggle F π i j| ∧
    |wiggle (unweightedToWeighted F M) π i ⟨4 * j.val + 3, by omega⟩| = |wiggle F π i j| := by
  have hblk (k : Fin n) := unweightedToWeighted_at_block F M (π k) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wiggle
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨h0, h1, -, -, -⟩ := hblk k
    rw [h0, h1]; ring
  · unfold wiggle
    rw [← abs_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨-, h1, h2, -, -⟩ := hblk k
    rw [h1, h2]; ring
  · unfold wiggle
    rw [← abs_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨-, -, h2, h3, -⟩ := hblk k
    rw [h2, h3]; ring
  · unfold wiggle
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨-, -, -, h3, h4⟩ := hblk k
    rw [h3, h4]; ring

private lemma wiggle_unweightedToWeighted_tail {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (M : ℝ)
    (π : Equiv.Perm (Fin n)) (i : ℕ) (t : Fin (4 * ℓ + 1 - 1)) (ht : 4 * (ℓ - 1) ≤ t.val) :
    wiggle (unweightedToWeighted F M) π i t = 0 := by
  unfold wiggle
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 := unweightedToWeighted_tail F M (π k) ⟨t.val + 1, by omega⟩ (by dsimp; omega)
  have h2 := unweightedToWeighted_tail F M (π k) ⟨t.val, by omega⟩ (by dsimp; omega)
  rw [h1, h2, sub_self]

private lemma sum_borderWeight_unweightedToWeighted_block {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (M : ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n) (j : Fin (ℓ - 1)) :
    borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val, by omega⟩ +
      borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 1, by omega⟩ +
      borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 2, by omega⟩ +
      borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 3, by omega⟩ = 4 * M := by
  have hcur := unweightedToWeighted_at_block F M (π i) j
  have hnxt := unweightedToWeighted_at_block F M (π ⟨i.val + 1, hi⟩) j
  obtain ⟨c0, c1, c2, c3, c4⟩ := hcur
  obtain ⟨n0, n1, n2, n3, n4⟩ := hnxt
  unfold borderWeight
  simp only [hi, ↓reduceDIte]
  rw [c0, c1, c2, c3, c4, n0, n1, n2, n3, n4]
  ring

/-- Exact scaling identity for Lemma 2.2 (`main.tex:372-374`): for every balanced `F`, every
`p ≥ 1`, any `M : ℝ`, and every permutation `π`, the weighted `p`-wiggle cost of
`unweightedToWeighted F M` equals `4 * M * pWiggleCost p F π`. -/
theorem weightedPWiggleCost_unweightedToWeighted {p n ℓ : ℕ} (hp : 1 ≤ p)
    {F : Fin n → Fin ℓ → ℝ} (hbal : IsBalanced F) (M : ℝ) (π : Equiv.Perm (Fin n)) :
    weightedPWiggleCost p (unweightedToWeighted F M) π = 4 * M * pWiggleCost p F π := by
  unfold weightedPWiggleCost pWiggleCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  by_cases hi : i.val + 1 < n
  · -- Split `t : Fin (4 * ℓ + 1 - 1)` into the `ℓ - 1` blocks of 4 and the zero-wiggle tail.
    have hsplit :
        ∑ t : Fin (4 * ℓ + 1 - 1),
            borderWeight (unweightedToWeighted F M) π i t *
              |wiggle (unweightedToWeighted F M) π (i.val + 1) t| ^ p =
          ∑ t : Fin (4 * (ℓ - 1)),
            borderWeight (unweightedToWeighted F M) π i ⟨t.val, by omega⟩ *
              |wiggle (unweightedToWeighted F M) π (i.val + 1) ⟨t.val, by omega⟩| ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin (4 * ℓ + 1 - 1) => t.val < 4 * (ℓ - 1))]
      have htail :
          ∑ t ∈ Finset.univ.filter (fun t : Fin (4 * ℓ + 1 - 1) => ¬ t.val < 4 * (ℓ - 1)),
              borderWeight (unweightedToWeighted F M) π i t *
                |wiggle (unweightedToWeighted F M) π (i.val + 1) t| ^ p = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hge : 4 * (ℓ - 1) ≤ t.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
          exact ht
        rw [wiggle_unweightedToWeighted_tail F M π (i.val + 1) t hge, abs_zero,
          zero_pow (by omega), mul_zero]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _
        exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
      · intro t _; rfl
    rw [hsplit]
    -- Group `Fin (4 * (ℓ - 1))` into `Fin (ℓ - 1) × Fin 4`.
    have hgroup :
        ∑ t : Fin (4 * (ℓ - 1)),
            borderWeight (unweightedToWeighted F M) π i ⟨t.val, by omega⟩ *
              |wiggle (unweightedToWeighted F M) π (i.val + 1) ⟨t.val, by omega⟩| ^ p =
          ∑ j : Fin (ℓ - 1), ∑ r : Fin 4,
            borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + r.val, by omega⟩ *
              |wiggle (unweightedToWeighted F M) π (i.val + 1)
                ⟨4 * j.val + r.val, by omega⟩| ^ p := by
      rw [← Fintype.sum_prod_type']
      let e : Fin (4 * (ℓ - 1)) ≃ Fin (ℓ - 1) × Fin 4 :=
        { toFun := fun t => (⟨t.val / 4, by omega⟩, ⟨t.val % 4, by omega⟩)
          invFun := fun q => ⟨4 * q.1.val + q.2.val, by omega⟩
          left_inv := fun t => by ext; dsimp; omega
          right_inv := fun q => by ext <;> dsimp <;> omega }
      refine Fintype.sum_equiv e _ _ fun t => ?_
      have hfin : (⟨t.val, by omega⟩ : Fin (4 * ℓ + 1 - 1)) =
          ⟨4 * (e t).1.val + (e t).2.val, by omega⟩ := by
        ext; dsimp [e]; omega
      rw [hfin]
    rw [hgroup]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_four]
    obtain ⟨hw0, hw1, hw2, hw3⟩ := abs_wiggle_unweightedToWeighted_block F M π (i.val + 1) j
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero]
    rw [hw0, hw1, hw2, hw3]
    have hbw := sum_borderWeight_unweightedToWeighted_block F M π i hi j
    calc
      borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val, by omega⟩ *
            |wiggle F π (i.val + 1) j| ^ p +
          borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 1, by omega⟩ *
            |wiggle F π (i.val + 1) j| ^ p +
          borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 2, by omega⟩ *
            |wiggle F π (i.val + 1) j| ^ p +
          borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 3, by omega⟩ *
            |wiggle F π (i.val + 1) j| ^ p
          = (borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val, by omega⟩ +
              borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 1, by omega⟩ +
              borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 2, by omega⟩ +
              borderWeight (unweightedToWeighted F M) π i ⟨4 * j.val + 3, by omega⟩) *
              |wiggle F π (i.val + 1) j| ^ p := by ring
      _ = 4 * M * |wiggle F π (i.val + 1) j| ^ p := by rw [hbw]
  · -- For the final row `i.val + 1 = n`, balance forces every wiggle to vanish.
    have hin : i.val + 1 = n := by omega
    have hlhs :
        ∑ t : Fin (4 * ℓ + 1 - 1),
            borderWeight (unweightedToWeighted F M) π i t *
              |wiggle (unweightedToWeighted F M) π (i.val + 1) t| ^ p = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hin]
      by_cases ht : t.val < 4 * (ℓ - 1)
      · let j : Fin (ℓ - 1) := ⟨t.val / 4, by omega⟩
        obtain ⟨hw0, hw1, hw2, hw3⟩ := abs_wiggle_unweightedToWeighted_block F M π n j
        have hzero : |wiggle F π n j| = 0 := by
          rw [wiggle_full_eq_zero hbal π j, abs_zero]
        have hwt : |wiggle (unweightedToWeighted F M) π n t| = 0 := by
          have hr : t.val % 4 = 0 ∨ t.val % 4 = 1 ∨ t.val % 4 = 2 ∨ t.val % 4 = 3 := by omega
          rcases hr with hr | hr | hr | hr
          · have : t = ⟨4 * j.val, by omega⟩ := by ext; dsimp [j]; omega
            rw [this, hw0, hzero]
          · have : t = ⟨4 * j.val + 1, by omega⟩ := by ext; dsimp [j]; omega
            rw [this, hw1, hzero]
          · have : t = ⟨4 * j.val + 2, by omega⟩ := by ext; dsimp [j]; omega
            rw [this, hw2, hzero]
          · have : t = ⟨4 * j.val + 3, by omega⟩ := by ext; dsimp [j]; omega
            rw [this, hw3, hzero]
        rw [hwt, zero_pow (by omega), mul_zero]
      · rw [wiggle_unweightedToWeighted_tail F M π n t (by omega), abs_zero,
          zero_pow (by omega), mul_zero]
    have hrhs : ∑ j : Fin (ℓ - 1), 4 * M * |wiggle F π (i.val + 1) j| ^ p = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hin, wiggle_full_eq_zero hbal π j, abs_zero, zero_pow (by omega), mul_zero]
    rw [hlhs, hrhs]

/-- **Lemma 2.2** (`lemma:wigglemintoweightedwigglemin`, `main.tex:351-354`): for every integer
`p ≥ 1` and balanced `p-WiggleMin` instance `F` on `ℓ` time points, there exists a
`Weighted-p-WiggleMin` instance `F'` on `4 * ℓ + 1` time points and a positive constant `C` such
that `F` has a solution with value `x` iff `F'` has a solution with value `C * x`, with all data
points of `F'` bounded linearly by `2 * (maxDataPoint F + 1)`. -/
theorem lemma_wigglemin_to_weighted_wigglemin {p n ℓ : ℕ} (hp : 1 ≤ p)
    {F : Fin n → Fin ℓ → ℝ} (hF : IsTimeSeriesFamily F) (hbal : IsBalanced F) :
    ∃ (F' : Fin n → Fin (4 * ℓ + 1) → ℝ) (C : ℝ),
      0 < C ∧
      IsTimeSeriesFamily F' ∧
      (∀ x : ℝ, (∃ π, pWiggleCost p F π = x) ↔ (∃ π, weightedPWiggleCost p F' π = C * x)) ∧
      (∀ i t, F' i t ≤ 2 * (maxDataPoint F + 1)) := by
  let M : ℝ := maxDataPoint F + 1
  have hM0 : 0 < M := by linarith [maxDataPoint_nonneg F]
  have hMle : ∀ i j, F i j ≤ M := fun i j => by linarith [le_maxDataPoint F i j]
  refine ⟨unweightedToWeighted F M, 4 * M, by linarith,
    unweightedToWeighted_nonneg hF hM0.le hMle, fun x => ?_,
    unweightedToWeighted_le hF hM0.le hMle⟩
  constructor <;> rintro ⟨π, hπ⟩
  · refine ⟨π, ?_⟩
    rw [weightedPWiggleCost_unweightedToWeighted hp hbal M π, hπ]
  · refine ⟨π, ?_⟩
    rw [weightedPWiggleCost_unweightedToWeighted hp hbal M π] at hπ
    exact mul_left_cancel₀ (by linarith : (4 * M : ℝ) ≠ 0) hπ

end Papers.arxiv_2506_21175
