module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinivass Arunachalam Balasubramanian,
   "Adaptive Hybrid Sort: Dynamic Strategy Selection for Optimal Sorting Across Diverse Data
   Distributions", arXiv:2506.20677, https://arxiv.org/abs/2506.20677. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Cslib.Probability.PMF
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Hybrid Sort: Core Definitions, State Vector, Entropy, and Decision FSM

Core mathematical definitions for Adaptive Hybrid Sort (AHS) from `arXiv:2506.20677`
(Section III, Section III.A, Section III.C, Section III.H, and Listing 6).

## Main definitions

* `Papers.arxiv_2506_20677.Strategy`: the four sorting strategies (`insertion`, `counting`,
  `radix`, `quick`) forming the strategy space `S` (Section III.A and Equation (3)).
* `Papers.arxiv_2506_20677.AHSThresholds`: threshold parameters `(n_t, k_t, k_max, θ)` with
  canonical defaults (`defaultThresholds`) and calibrated Table II values (`calibratedThresholds`).
* `Papers.arxiv_2506_20677.arrayMin`, `arrayMax`, `valueRange`: extrema and value range
  `k = max(arr) - min(arr) + 1` of an integer array (Section III.A).
* `Papers.arxiv_2506_20677.empiricalPMF`, `empiricalEntropy`: empirical distribution over the
  value range and its base-2 Shannon entropy `H = -∑ p_i log₂ p_i` via
  `Cslib.Probability.PMF.entropy` (Section III.A, Section III.H, Table VII).
* `Papers.arxiv_2506_20677.StateVector`, `extractStateVector`: input feature vector
  `v = (n, k, H)` (Section III.A).
* `Papers.arxiv_2506_20677.selectStrategy`, `selectStrategyRangeOnly`: hierarchical decision
  finite state machine (Section III.A) and range-only variant (Listing 6).
* `Papers.arxiv_2506_20677.calibrationObjective`, `hardwareKMax`: threshold calibration
  objective (Equation (1)) and hardware-aware `k_max` formula (Equation (2)).

## Main results

* `valueRange_eq_one_iff` and `sortedLE_of_valueRange_eq_one`: uniform-array characterization and
  early-exit sortedness (Section III.K).
* `empiricalEntropy_eq_sum`, `empiricalEntropy_nonneg`, `empiricalEntropy_le_log_range`, and
  `empiricalEntropy_uniform_eq_log_range`: exact Shannon formula, `[0, log₂ k]` range (Section
  III.H), and uniform maximum `log₂ k` (Table VII).
* `selectStrategy_ne_insertion_of_gt`: Insertion Sort receives zero selection weight for
  `n > n_t` (used in Theorem 3.1).
-/

public section

namespace Papers.arxiv_2506_20677

/-- The four component sorting strategies in the Adaptive Hybrid Sort strategy space
`S = {Insertion, Counting, Radix, Quick}` (Section III.A and Equation (3)). -/
inductive Strategy : Type
  /-- Insertion Sort for small arrays (`n ≤ n_t`). -/
  | insertion
  /-- Counting Sort for constrained value ranges (`k ≤ k_t`). -/
  | counting
  /-- Radix Sort for large value ranges (`k > k_max`, low entropy in Section III.A). -/
  | radix
  /-- Quicksort as the general-purpose fallback strategy. -/
  | quick
  deriving DecidableEq, Repr

/-- Explicit enumeration of the four strategies in `Strategy`. -/
instance instFintypeStrategy : Fintype Strategy where
  elems := {.insertion, .counting, .radix, .quick}
  complete s := by cases s <;> simp

/-- `Strategy` has cardinality 4. -/
theorem card_strategy : Fintype.card Strategy = 4 := by decide

/-- Threshold configuration `(n_t, k_t, k_max, θ)` governing the AHS decision engine
(Section III.A, Section III.C, Table II). -/
@[ext]
structure AHSThresholds where
  /-- Maximum input length routed to Insertion Sort (`n_t`, default `20`). -/
  nThreshold : ℕ
  /-- Maximum value range routed to Counting Sort (`k_t`, default `1000`, calibrated `1024`). -/
  kThreshold : ℕ
  /-- Value-range cutoff above which Radix Sort is eligible (`k_max`, default `10^6`). -/
  kMax : ℕ
  /-- Normalized entropy ratio cutoff (`θ`, default `0.7` in `H < θ log₂ k`). -/
  entropyRatio : ℝ

/-- Default AHS thresholds from Section III, Section III.A, and Listing 6:
`n_t = 20`, `k_t = 1000`, `k_max = 10^6`, `θ = 0.7`. -/
@[expose, simps] noncomputable def defaultThresholds : AHSThresholds where
  nThreshold := 20
  kThreshold := 1000
  kMax := 10 ^ 6
  entropyRatio := 7 / 10

/-- Bayesian-calibrated AHS thresholds from Table II (Section III.C):
`n_t = 20`, `k_t = 1024`, `k_max = 10^6`, `θ = 0.7`. -/
@[expose, simps] noncomputable def calibratedThresholds : AHSThresholds where
  nThreshold := 20
  kThreshold := 1024
  kMax := 10 ^ 6
  entropyRatio := 7 / 10

/-- Helper computing the minimum element of a nonempty integer list starting from an accumulator. -/
private def minAux : ℤ → List ℤ → ℤ
  | acc, [] => acc
  | acc, x :: xs => minAux (min acc x) xs

/-- Helper computing the maximum element of a nonempty integer list starting from an accumulator. -/
private def maxAux : ℤ → List ℤ → ℤ
  | acc, [] => acc
  | acc, x :: xs => maxAux (max acc x) xs

private theorem minAux_le_acc (acc : ℤ) (xs : List ℤ) : minAux acc xs ≤ acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem minAux_le_of_mem (acc : ℤ) (xs : List ℤ) {y : ℤ} (hy : y ∈ xs) :
    minAux acc xs ≤ y := by
  induction xs generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact (minAux_le_acc (min acc y) xs).trans (min_le_right acc y)
    · exact ih _ hy

private theorem minAux_mem (acc : ℤ) (xs : List ℤ) :
    minAux acc xs = acc ∨ minAux acc xs ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (min acc x) with h | h
    · simp only [minAux]
      rw [h]
      rcases min_cases acc x with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr (by simp [hm])
    · exact Or.inr (List.mem_cons_of_mem x h)

private theorem acc_le_maxAux (acc : ℤ) (xs : List ℤ) : acc ≤ maxAux acc xs := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private theorem le_maxAux_of_mem (acc : ℤ) (xs : List ℤ) {y : ℤ} (hy : y ∈ xs) :
    y ≤ maxAux acc xs := by
  induction xs generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact (le_max_right acc y).trans (acc_le_maxAux (max acc y) xs)
    · exact ih _ hy

private theorem maxAux_mem (acc : ℤ) (xs : List ℤ) :
    maxAux acc xs = acc ∨ maxAux acc xs ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (max acc x) with h | h
    · simp only [maxAux]
      rw [h]
      rcases max_cases acc x with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr (by simp [hm])
    · exact Or.inr (List.mem_cons_of_mem x h)

/-- Minimum element of an integer array (returning `0` on the empty list). -/
def arrayMin : List ℤ → ℤ
  | [] => 0
  | x :: xs => minAux x xs

/-- Maximum element of an integer array (returning `0` on the empty list). -/
def arrayMax : List ℤ → ℤ
  | [] => 0
  | x :: xs => maxAux x xs

/-- `arrayMin` on the empty list is `0`. -/
@[simp] theorem arrayMin_nil : arrayMin [] = 0 := by rfl

/-- `arrayMax` on the empty list is `0`. -/
@[simp] theorem arrayMax_nil : arrayMax [] = 0 := by rfl

/-- `arrayMin` on a singleton `[x]` is `x`. -/
@[simp] theorem arrayMin_singleton (x : ℤ) : arrayMin [x] = x := by rfl

/-- `arrayMax` on a singleton `[x]` is `x`. -/
@[simp] theorem arrayMax_singleton (x : ℤ) : arrayMax [x] = x := by rfl

/-- Every element of `arr` is at least `arrayMin arr`. -/
theorem arrayMin_le_of_mem {arr : List ℤ} {x : ℤ} (hx : x ∈ arr) : arrayMin arr ≤ x := by
  cases arr with
  | nil => cases hx
  | cons a xs =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact minAux_le_acc x xs
    · exact minAux_le_of_mem a xs hx

/-- Every element of `arr` is at most `arrayMax arr`. -/
theorem le_arrayMax_of_mem {arr : List ℤ} {x : ℤ} (hx : x ∈ arr) : x ≤ arrayMax arr := by
  cases arr with
  | nil => cases hx
  | cons a xs =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact acc_le_maxAux x xs
    · exact le_maxAux_of_mem a xs hx

/-- For a nonempty array, `arrayMin arr` belongs to `arr`. -/
theorem arrayMin_mem_of_ne_nil {arr : List ℤ} (h : arr ≠ []) : arrayMin arr ∈ arr := by
  cases arr with
  | nil => exact absurd rfl h
  | cons a xs =>
    rcases minAux_mem a xs with hm | hm
    · simp [arrayMin, hm]
    · exact List.mem_cons_of_mem a hm

/-- For a nonempty array, `arrayMax arr` belongs to `arr`. -/
theorem arrayMax_mem_of_ne_nil {arr : List ℤ} (h : arr ≠ []) : arrayMax arr ∈ arr := by
  cases arr with
  | nil => exact absurd rfl h
  | cons a xs =>
    rcases maxAux_mem a xs with hm | hm
    · simp [arrayMax, hm]
    · exact List.mem_cons_of_mem a hm

/-- For every array, `arrayMin arr ≤ arrayMax arr`. -/
theorem arrayMin_le_arrayMax (arr : List ℤ) : arrayMin arr ≤ arrayMax arr := by
  cases arr with
  | nil => exact le_rfl
  | cons a xs =>
    exact (minAux_le_acc a xs).trans (acc_le_maxAux a xs)

/-- Value range `k = max(arr) - min(arr) + 1` of a nonempty integer array, and `0` for the empty
array (Section III.A and Listing 6). -/
def valueRange : List ℤ → ℕ
  | [] => 0
  | x :: xs => (arrayMax (x :: xs) - arrayMin (x :: xs)).toNat + 1

/-- The empty array has value range `0`. -/
@[simp] theorem valueRange_nil : valueRange [] = 0 := by rfl

/-- A singleton array has value range `1`. -/
@[simp] theorem valueRange_singleton (x : ℤ) : valueRange [x] = 1 := by
  simp [valueRange]

/-- For a nonempty array, `valueRange arr = (arrayMax arr - arrayMin arr).toNat + 1`. -/
theorem valueRange_eq_of_ne_nil {arr : List ℤ} (h : arr ≠ []) :
    valueRange arr = (arrayMax arr - arrayMin arr).toNat + 1 := by
  cases arr with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- Every nonempty array has strictly positive value range. -/
theorem valueRange_pos_of_ne_nil {arr : List ℤ} (h : arr ≠ []) : 0 < valueRange arr := by
  rw [valueRange_eq_of_ne_nil h]
  exact Nat.succ_pos _

/-- Integer identity `(valueRange arr : ℤ) = arrayMax arr - arrayMin arr + 1` for nonempty
arrays. -/
theorem valueRange_cast_of_ne_nil {arr : List ℤ} (h : arr ≠ []) :
    (valueRange arr : ℤ) = arrayMax arr - arrayMin arr + 1 := by
  rw [valueRange_eq_of_ne_nil h]
  have hle := arrayMin_le_arrayMax arr
  omega

/-- Every element `x ∈ arr` maps to an offset `(x - arrayMin arr).toNat < valueRange arr`. -/
theorem sub_arrayMin_toNat_lt_valueRange {arr : List ℤ} {x : ℤ} (hx : x ∈ arr) :
    (x - arrayMin arr).toNat < valueRange arr := by
  have hne : arr ≠ [] := List.ne_nil_of_mem hx
  have hmin := arrayMin_le_of_mem hx
  have hmax := le_arrayMax_of_mem hx
  have hcast := valueRange_cast_of_ne_nil hne
  omega

/-- Every element `x ∈ arr` satisfies `arrayMin arr ≤ x < arrayMin arr + valueRange arr`. -/
theorem mem_bounds_valueRange {arr : List ℤ} {x : ℤ} (hx : x ∈ arr) :
    arrayMin arr ≤ x ∧ x < arrayMin arr + (valueRange arr : ℤ) := by
  have hne : arr ≠ [] := List.ne_nil_of_mem hx
  have hmin := arrayMin_le_of_mem hx
  have hmax := le_arrayMax_of_mem hx
  have hcast := valueRange_cast_of_ne_nil hne
  omega

/-- Characterization of uniform-value arrays (`k = 1`, Section III.K): an array has value range `1`
if and only if it is nonempty and all its elements are equal. -/
theorem valueRange_eq_one_iff (arr : List ℤ) :
    valueRange arr = 1 ↔ arr ≠ [] ∧ ∀ x ∈ arr, ∀ y ∈ arr, x = y := by
  constructor
  · intro hk
    have hne : arr ≠ [] := by
      intro hnil
      simp [hnil] at hk
    refine ⟨hne, fun x hx y hy ↦ ?_⟩
    have hcast := valueRange_cast_of_ne_nil hne
    have hx1 := arrayMin_le_of_mem hx
    have hx2 := le_arrayMax_of_mem hx
    have hy1 := arrayMin_le_of_mem hy
    have hy2 := le_arrayMax_of_mem hy
    omega
  · rintro ⟨hne, hall⟩
    have hmin_mem := arrayMin_mem_of_ne_nil hne
    have hmax_mem := arrayMax_mem_of_ne_nil hne
    have heq : arrayMax arr = arrayMin arr := hall _ hmax_mem _ hmin_mem
    rw [valueRange_eq_of_ne_nil hne, heq, sub_self]
    rfl

/-- Early-exit justification for uniform arrays (`k = 1`, Section III.K): any array with
`valueRange arr = 1` is already sorted in nondecreasing order. -/
theorem sortedLE_of_valueRange_eq_one {arr : List ℤ} (hk : valueRange arr = 1) :
    arr.SortedLE := by
  have hall := ((valueRange_eq_one_iff arr).mp hk).2
  rw [List.sortedLE_iff_pairwise]
  exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦
    le_of_eq (hall _ (List.getElem_mem hi) _ (List.getElem_mem hj))

/-- Summing element multiplicities across offsets `0, ..., k - 1` recovers the list length. -/
private theorem sum_count_fin (l : List ℤ) (m : ℤ) (k : ℕ)
    (h : ∀ x ∈ l, m ≤ x ∧ x < m + (k : ℤ)) :
    ∑ i : Fin k, l.count (m + (i.val : ℤ)) = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (List.mem_cons_self)
    let idx : Fin k := ⟨(a - m).toNat, by omega⟩
    have hidx : m + (idx.val : ℤ) = a := by
      change m + ((a - m).toNat : ℤ) = a
      omega
    have hstep : ∀ i : Fin k,
        (a :: tl).count (m + (i.val : ℤ)) =
          tl.count (m + (i.val : ℤ)) + if i = idx then 1 else 0 := by
      intro i
      rw [List.count_cons]
      by_cases hi : i = idx
      · subst hi
        simp [hidx]
      · have hne : a ≠ m + (i.val : ℤ) := by
          intro heq
          apply hi
          ext
          change i.val = (a - m).toNat
          omega
        simp [hi, beq_false_of_ne hne]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    simp

/-- Empirical probability distribution over the value range `Fin (valueRange arr)` of a nonempty
integer array, assigning mass `p_i = count(min + i) / n` to offset `i` (Section III.A). -/
noncomputable def empiricalPMF (arr : List ℤ) (hne : arr ≠ []) :
    PMF (Fin (valueRange arr)) :=
  PMF.ofFintype
    (fun i ↦ ((arr.count (arrayMin arr + (i.val : ℤ)) : ℕ) : ENNReal) / (arr.length : ENNReal))
    (by
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [← Finset.mul_sum]
      have hsum :
          ∑ i : Fin (valueRange arr),
            ((arr.count (arrayMin arr + (i.val : ℤ)) : ℕ) : ENNReal) =
            (arr.length : ENNReal) := by
        rw [← Nat.cast_sum, sum_count_fin arr (arrayMin arr) (valueRange arr)
          (fun _ hx ↦ mem_bounds_valueRange hx)]
      rw [hsum]
      have hlen_ne : (arr.length : ENNReal) ≠ 0 := by
        exact_mod_cast List.length_pos_of_ne_nil hne |>.ne'
      exact ENNReal.inv_mul_cancel hlen_ne (ENNReal.natCast_ne_top arr.length))

/-- Pointwise real probability mass of `empiricalPMF` equals the empirical frequency
`count(min + i) / n`. -/
theorem empiricalPMF_toReal (arr : List ℤ) (hne : arr ≠ []) (i : Fin (valueRange arr)) :
    (empiricalPMF arr hne i).toReal =
      (arr.count (arrayMin arr + (i.val : ℤ)) : ℝ) / (arr.length : ℝ) := by
  simp only [empiricalPMF, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- Empirical Shannon entropy `H = -∑_{i=1}^k p_i log₂ p_i` of an integer array in bits, defined
via `Cslib.Probability.PMF.entropy` for nonempty arrays and `0` for the empty array
(Section III.A and Section III.H). -/
noncomputable def empiricalEntropy (arr : List ℤ) : ℝ :=
  if h : arr ≠ [] then Cslib.Probability.PMF.entropy (empiricalPMF arr h) else 0

/-- The empty array has empirical entropy `0`. -/
@[simp] theorem empiricalEntropy_nil : empiricalEntropy [] = 0 := by
  simp [empiricalEntropy]

/-- On nonempty arrays, `empiricalEntropy` coincides with `Cslib.Probability.PMF.entropy` of the
empirical distribution `empiricalPMF`. -/
theorem empiricalEntropy_eq_pmf_entropy {arr : List ℤ} (h : arr ≠ []) :
    empiricalEntropy arr = Cslib.Probability.PMF.entropy (empiricalPMF arr h) := by
  simp [empiricalEntropy, h]

/-- Exact formula `H = -∑_{i} p_i log₂ p_i` for the empirical entropy of a nonempty array
(Section III.A). -/
theorem empiricalEntropy_eq_sum {arr : List ℤ} (h : arr ≠ []) :
    empiricalEntropy arr =
      -∑ i : Fin (valueRange arr),
        ((arr.count (arrayMin arr + (i.val : ℤ)) : ℝ) / (arr.length : ℝ)) *
          Real.logb 2 ((arr.count (arrayMin arr + (i.val : ℤ)) : ℝ) / (arr.length : ℝ)) := by
  rw [empiricalEntropy_eq_pmf_entropy h, Cslib.Probability.PMF.entropy_eq_sum, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empiricalPMF_toReal arr h i, Real.negMulLog, Real.logb]
  ring

/-- Empirical Shannon entropy is always nonnegative (`0 ≤ H`, Section III.H). -/
theorem empiricalEntropy_nonneg (arr : List ℤ) : 0 ≤ empiricalEntropy arr := by
  by_cases h : arr ≠ []
  · rw [empiricalEntropy_eq_pmf_entropy h]
    exact Cslib.Probability.PMF.entropy_nonneg _
  · simp [empiricalEntropy, h]

/-- Empirical Shannon entropy is bounded above by `log₂ k` (`H ≤ log₂ k`, Section III.H). -/
theorem empiricalEntropy_le_log_range (arr : List ℤ) :
    empiricalEntropy arr ≤ Real.logb 2 (valueRange arr) := by
  by_cases h : arr ≠ []
  · rw [empiricalEntropy_eq_pmf_entropy h]
    simpa only [Fintype.card_fin] using
      Cslib.Probability.PMF.entropy_le_log_card (empiricalPMF arr h)
  · simp only [ne_eq, Decidable.not_not] at h
    subst h
    simp

/-- A uniform-value array (`k = 1`) has empirical entropy `0`. -/
theorem empiricalEntropy_eq_zero_of_valueRange_eq_one {arr : List ℤ} (hk : valueRange arr = 1) :
    empiricalEntropy arr = 0 := by
  have h1 := empiricalEntropy_nonneg arr
  have h2 := empiricalEntropy_le_log_range arr
  rw [hk, Nat.cast_one, Real.logb_one] at h2
  linarith

/-- If every value in `[min, max]` occurs with equal multiplicity `c` in a nonempty array, then
its empirical distribution is uniform and its entropy attains `log₂ k` (Table VII). -/
theorem empiricalEntropy_uniform_eq_log_range {arr : List ℤ} (h : arr ≠ []) {c : ℕ}
    (hc : ∀ i : Fin (valueRange arr), arr.count (arrayMin arr + (i.val : ℤ)) = c) :
    empiricalEntropy arr = Real.logb 2 (valueRange arr) := by
  have hkpos : 0 < valueRange arr := valueRange_pos_of_ne_nil h
  have : Nonempty (Fin (valueRange arr)) := ⟨⟨0, hkpos⟩⟩
  have hlen : arr.length = valueRange arr * c := by
    have hsum := sum_count_fin arr (arrayMin arr) (valueRange arr)
      (fun _ hx ↦ mem_bounds_valueRange hx)
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact hsum.symm
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hlen
    exact h (List.eq_nil_of_length_eq_zero hlen)
  have hpmf :
      empiricalPMF arr h = Cslib.Probability.PMF.uniformOfFintype (Fin (valueRange arr)) := by
    ext i
    simp only [empiricalPMF, PMF.ofFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, hc, hlen, Nat.cast_mul]
    have hc_en_ne : (c : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hc_ne
    have hc_en_top : (c : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top c
    rw [mul_comm ((valueRange arr : ℕ) : ENNReal) (c : ENNReal),
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hc_en_ne) (Or.inl hc_en_top),
      mul_comm ((c : ENNReal)⁻¹) _, mul_assoc, ENNReal.inv_mul_cancel hc_en_ne hc_en_top, mul_one]
  rw [empiricalEntropy_eq_pmf_entropy h, hpmf, Cslib.Probability.PMF.entropy_uniform,
    Fintype.card_fin]

/-- Feature state vector `v = (n, k, H)` extracted from an input array (Section III.A). -/
@[ext]
structure StateVector where
  /-- Cardinality `n` of the input array. -/
  n : ℕ
  /-- Value range `k = max(arr) - min(arr) + 1` (or `0` when empty). -/
  k : ℕ
  /-- Empirical Shannon entropy `H` in bits. -/
  entropy : ℝ

/-- Extract the state vector `v = (n, k, H)` from an integer array `arr` (Section III.A). -/
noncomputable def extractStateVector (arr : List ℤ) : StateVector where
  n := arr.length
  k := valueRange arr
  entropy := empiricalEntropy arr

/-- Length projection of `extractStateVector`. -/
@[simp] theorem extractStateVector_n (arr : List ℤ) :
    (extractStateVector arr).n = arr.length := by rfl

/-- Value-range projection of `extractStateVector`. -/
@[simp] theorem extractStateVector_k (arr : List ℤ) :
    (extractStateVector arr).k = valueRange arr := by rfl

/-- Entropy projection of `extractStateVector`. -/
@[simp] theorem extractStateVector_entropy (arr : List ℤ) :
    (extractStateVector arr).entropy = empiricalEntropy arr := by rfl

/-- Hierarchical decision finite state machine of AHS on a state vector `v = (n, k, H)`
(Section III and Section III.A):
1. If `n ≤ n_t`, select Insertion Sort.
2. Else if `k ≤ k_t`, select Counting Sort.
3. Else if `k > k_max` and `H < θ log₂ k`, select Radix Sort.
4. Otherwise select Quicksort. -/
noncomputable def selectStrategy (cfg : AHSThresholds) (v : StateVector) : Strategy :=
  if v.n ≤ cfg.nThreshold then
    .insertion
  else if v.k ≤ cfg.kThreshold then
    .counting
  else if cfg.kMax < v.k ∧ v.entropy < cfg.entropyRatio * Real.logb 2 (v.k : ℝ) then
    .radix
  else
    .quick

/-- Range-only decision logic from Listing 6 (Section III.J): omits the entropy guard on the
Radix Sort branch (`n ≤ n_t → insertion`, `k ≤ k_t → counting`, `k > k_max → radix`, else
`quick`). -/
def selectStrategyRangeOnly (cfg : AHSThresholds) (arr : List ℤ) : Strategy :=
  if arr.length ≤ cfg.nThreshold then
    .insertion
  else
    let k := valueRange arr
    if k ≤ cfg.kThreshold then
      .counting
    else if cfg.kMax < k then
      .radix
    else
      .quick

/-- `selectStrategy` selects `.insertion` whenever `v.n ≤ cfg.nThreshold`. -/
theorem selectStrategy_of_n_le (cfg : AHSThresholds) (v : StateVector)
    (hn : v.n ≤ cfg.nThreshold) : selectStrategy cfg v = .insertion := by
  simp [selectStrategy, hn]

/-- `selectStrategy` never selects `.insertion` when `cfg.nThreshold < v.n`. -/
theorem selectStrategy_ne_insertion_of_gt (cfg : AHSThresholds) (v : StateVector)
    (hn : cfg.nThreshold < v.n) : selectStrategy cfg v ≠ .insertion := by
  have hnot : ¬ v.n ≤ cfg.nThreshold := Nat.not_le.mpr hn
  simp only [selectStrategy, hnot, ↓reduceIte]
  split_ifs <;> decide

/-- `selectStrategy` selects `.counting` when `cfg.nThreshold < v.n` and `v.k ≤ cfg.kThreshold`. -/
theorem selectStrategy_of_k_le (cfg : AHSThresholds) (v : StateVector)
    (hn : cfg.nThreshold < v.n) (hk : v.k ≤ cfg.kThreshold) :
    selectStrategy cfg v = .counting := by
  have hnot : ¬ v.n ≤ cfg.nThreshold := Nat.not_le.mpr hn
  simp [selectStrategy, hnot, hk]

/-- `selectStrategy` selects `.radix` when `cfg.nThreshold < v.n`, `cfg.kThreshold < v.k`,
`cfg.kMax < v.k`, and `v.entropy < cfg.entropyRatio * Real.logb 2 v.k`. -/
theorem selectStrategy_radix (cfg : AHSThresholds) (v : StateVector)
    (hn : cfg.nThreshold < v.n) (hkt : cfg.kThreshold < v.k) (hkm : cfg.kMax < v.k)
    (hH : v.entropy < cfg.entropyRatio * Real.logb 2 (v.k : ℝ)) :
    selectStrategy cfg v = .radix := by
  have hnotn : ¬ v.n ≤ cfg.nThreshold := Nat.not_le.mpr hn
  have hnotk : ¬ v.k ≤ cfg.kThreshold := Nat.not_le.mpr hkt
  simp [selectStrategy, hnotn, hnotk, hkm, hH]

/-- `selectStrategy` selects `.quick` when `cfg.nThreshold < v.n`, `cfg.kThreshold < v.k`, and
the Radix Sort guard fails. -/
theorem selectStrategy_quick (cfg : AHSThresholds) (v : StateVector)
    (hn : cfg.nThreshold < v.n) (hkt : cfg.kThreshold < v.k)
    (hnotr : ¬ (cfg.kMax < v.k ∧ v.entropy < cfg.entropyRatio * Real.logb 2 (v.k : ℝ))) :
    selectStrategy cfg v = .quick := by
  have hnotn : ¬ v.n ≤ cfg.nThreshold := Nat.not_le.mpr hn
  have hnotk : ¬ v.k ≤ cfg.kThreshold := Nat.not_le.mpr hkt
  simp [selectStrategy, hnotn, hnotk, hnotr]

/-- `selectStrategyRangeOnly` never selects `.insertion` when `cfg.nThreshold < arr.length`. -/
theorem selectStrategyRangeOnly_ne_insertion_of_gt (cfg : AHSThresholds) (arr : List ℤ)
    (hn : cfg.nThreshold < arr.length) : selectStrategyRangeOnly cfg arr ≠ .insertion := by
  have hnot : ¬ arr.length ≤ cfg.nThreshold := Nat.not_le.mpr hn
  simp only [selectStrategyRangeOnly, hnot, ↓reduceIte]
  split_ifs <;> decide

/-- `selectStrategyRangeOnly` selects `.radix` when `cfg.nThreshold < arr.length`,
`cfg.kThreshold < valueRange arr`, and `cfg.kMax < valueRange arr`. -/
theorem selectStrategyRangeOnly_radix (cfg : AHSThresholds) (arr : List ℤ)
    (hn : cfg.nThreshold < arr.length) (hkt : cfg.kThreshold < valueRange arr)
    (hkm : cfg.kMax < valueRange arr) :
    selectStrategyRangeOnly cfg arr = .radix := by
  have hnotn : ¬ arr.length ≤ cfg.nThreshold := Nat.not_le.mpr hn
  have hnotk : ¬ valueRange arr ≤ cfg.kThreshold := Nat.not_le.mpr hkt
  simp [selectStrategyRangeOnly, hnotn, hnotk, hkm]

/-- Multi-objective threshold calibration objective `α T + (1 - α) M` (Section III.C,
Equation (1)). -/
@[expose] def calibrationObjective (α T M : ℝ) : ℝ :=
  α * T + (1 - α) * M

/-- For `α ∈ [0, 1]`, the calibration objective (Equation (1)) lies between `min T M` and
`max T M`. -/
theorem calibrationObjective_mem_Icc {α T M : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    min T M ≤ calibrationObjective α T M ∧ calibrationObjective α T M ≤ max T M := by
  constructor
  · have hminT : min T M ≤ T := min_le_left T M
    have hminM : min T M ≤ M := min_le_right T M
    unfold calibrationObjective
    nlinarith
  · have hTmax : T ≤ max T M := le_max_left T M
    have hMmax : M ≤ max T M := le_max_right T M
    unfold calibrationObjective
    nlinarith

/-- Hardware-aware maximum Counting Sort range `k_max = L3_Cache / (4 * ThreadCount)`
(Section III.C, Equation (2)). -/
@[expose] def hardwareKMax (l3Cache threadCount : ℕ) : ℕ :=
  l3Cache / (4 * threadCount)

/-- Cache budget invariant for Equation (2): allocating 4-byte counters per thread never exceeds
the L3 cache size. -/
theorem four_mul_threadCount_mul_hardwareKMax_le (l3Cache threadCount : ℕ) :
    4 * threadCount * hardwareKMax l3Cache threadCount ≤ l3Cache :=
  Nat.mul_div_le l3Cache (4 * threadCount)

/-- `hardwareKMax` is monotone in L3 cache size. -/
@[gcongr]
theorem hardwareKMax_mono_cache {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) (threadCount : ℕ) :
    hardwareKMax c₁ threadCount ≤ hardwareKMax c₂ threadCount :=
  Nat.div_le_div_right h

/-- `hardwareKMax` is antitone in positive thread count. -/
theorem hardwareKMax_anti_threads (l3Cache : ℕ) {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    hardwareKMax l3Cache t₂ ≤ hardwareKMax l3Cache t₁ :=
  Nat.div_le_div_left (Nat.mul_le_mul_left 4 h) (by omega)

end Papers.arxiv_2506_20677

end
