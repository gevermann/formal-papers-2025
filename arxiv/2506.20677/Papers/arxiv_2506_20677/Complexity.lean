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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_20677.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Hybrid Sort: Time and Space Complexity Analysis (Section III.I)

Formalization of the asymptotic time and space complexity results from `arXiv:2506.20677`
(Section III.G.1, Section III.I: Theorem 3.1, Lemma 3.1, Equation (4), Lemma 3.2; Section III.J),
together with formal counterexamples and sharp repairs for literal statement discrepancies.

## Main definitions

* `Papers.arxiv_2506_20677.radixDigitCount`, `paperEq4Formula`: exact base-`b` digit count
  `⌈log_b k⌉` and the paper's literal piecewise Equation (4).
* `Papers.arxiv_2506_20677.radixSpaceModel`, `countingSpaceModel`, `radixBucketReuseSpace`:
  paper memory models `M_Radix = n d`, `M_Counting = n + k`, and reusable-bucket peak space
  `n + b` (Section III.I).
* `Papers.arxiv_2506_20677.expectedAHSTime`, `concreteComponentTime`: Equation (3) law of
  total expectation `T(n) = ∑_{s ∈ S} P(s) T_s(n)` and concrete component cost instantiation.
* `Papers.arxiv_2506_20677.parallelRadixTime`: parallel execution model
  `t_seq / 1.79 + 0.12 * t_seq` (Section III.J).

## Main results

* `radixDigitCount_eq_clog`, `radixDigitCount_256_eq_three`, `radixDigitCount_256_eq_four`,
  `eq4_counterexample_below_cube`, `eq4_counterexample_genomic_kmers`: exact Equation (4)
  analysis on 32-bit ranges and counterexamples at `k = 16,750,000` and `k = 4^30`.
* `lemma_3_1_space_efficiency_bounded`, `lemma_3_1_space_efficiency_uint32`,
  `lemma_3_1_space_efficiency_bucket_reuse`, `lemma_3_1_counterexample_unbounded_range`:
  Lemma 3.1 under bounded word width and reusable-bucket memory, plus unbounded-`k` counterexample.
* `lemma_3_2_adaptive_selection`, `lemma_3_2_adaptive_selection_nat`,
  `lemma_3_2_radix_beats_counting_uint32`, `lemma_3_2_high_density_converse`: Lemma 3.2
  selection criterion `n d < n + k ↔ d < 1 + k / n`, sufficient density regime, and Table V
  high-density converse.
* `quicksort_balanced_recurrence_isBigO`: Section III.G.1 recurrence
  `T(n) ≤ T(⌊3n/4⌋) + T(⌊n/4⌋) + c n ⇒ T(n) = O(n log n)`.
* `theorem_3_1_average_case_complexity`, `theorem_3_1_concrete_costs`,
  `theorem_3_1_nonvacuity_witness`, `theorem_3_1_counterexample_superpolynomial_range`:
  Theorem 3.1 `O(n log n)` average-case time bound, concrete instantiation, non-vacuity witness,
  and super-polynomial key-range counterexample.
* `parallelRadixTime_lt_seq`: unconditional speedup inequality for `t_seq > 0` (Section III.J).
-/

public section

namespace Papers.arxiv_2506_20677

open Filter Asymptotics

/-! ### 1. Digit Count and Equation (4) Analysis (Section III.I) -/

/-- Exact base-`b` digit count `d = ⌈log_b k⌉` (Section III.I, Equation (4)). -/
@[expose] noncomputable def radixDigitCount (b k : ℕ) : ℕ :=
  ⌈Real.logb (b : ℝ) (k : ℝ)⌉₊

/-- Literal piecewise digit-count formula from Equation (4) of `arXiv:2506.20677`:
`3` if `k ≤ 16.7 × 10^6`, else `4`. -/
@[expose] def paperEq4Formula (k : ℕ) : ℕ :=
  if k ≤ 16700000 then 3 else 4

/-- Exact identity bridging real `⌈log_b k⌉₊` with integer `Nat.clog b k` for `b ≥ 2` and
`k ≥ 1`. -/
theorem radixDigitCount_eq_clog {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    radixDigitCount b k = Nat.clog b k := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hiff : ∀ n : ℕ, radixDigitCount b k ≤ n ↔ Nat.clog b k ≤ n := by
    intro n
    rw [radixDigitCount, Nat.ceil_le, Real.logb_le_iff_le_rpow hb1 hk0, Real.rpow_natCast,
      ← Nat.cast_pow, Nat.cast_le, Nat.clog_le_iff_le_pow (by omega : 1 < b)]
  exact le_antisymm ((hiff (Nat.clog b k)).mpr le_rfl) ((hiff (radixDigitCount b k)).mp le_rfl)

/-- For `k ≤ b ^ D` with `b ≥ 2`, `radixDigitCount b k ≤ D`. -/
theorem radixDigitCount_le_of_le_pow {b k D : ℕ} (hb : 2 ≤ b) (hk : k ≤ b ^ D) :
    radixDigitCount b k ≤ D := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [radixDigitCount]
  · rw [radixDigitCount_eq_clog hb hkpos]
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < b)).mpr hk

/-- Sharp Equation (4) branch 1: for `256^2 < k ≤ 256^3 = 16,777,216` (in particular all
`10^6 < k ≤ 16,777,216`), `⌈log_{256} k⌉ = 3`. -/
theorem radixDigitCount_256_eq_three {k : ℕ} (hlo : 256 ^ 2 < k) (hhi : k ≤ 256 ^ 3) :
    radixDigitCount 256 k = 3 := by
  rw [radixDigitCount_eq_clog (by omega) (by omega)]
  have hle : Nat.clog 256 k ≤ 3 := (Nat.clog_le_iff_le_pow (by omega)).mpr hhi
  have hlt : 2 < Nat.clog 256 k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlo
  omega

/-- Sharp Equation (4) branch 2: for `256^3 < k ≤ 256^4 = 2^32`, `⌈log_{256} k⌉ = 4`. -/
theorem radixDigitCount_256_eq_four {k : ℕ} (hlo : 256 ^ 3 < k) (hhi : k ≤ 256 ^ 4) :
    radixDigitCount 256 k = 4 := by
  rw [radixDigitCount_eq_clog (by omega) (by omega)]
  have hle : Nat.clog 256 k ≤ 4 := (Nat.clog_le_iff_le_pow (by omega)).mpr hhi
  have hlt : 3 < Nat.clog 256 k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr hlo
  omega

/-- For every 32-bit key range `k ≤ 2^32` (matching `Uint32Array` in Section III.J),
`⌈log_{256} k⌉ ≤ 4`. -/
theorem radixDigitCount_256_le_four_of_uint32 {k : ℕ} (hk : k ≤ 2 ^ 32) :
    radixDigitCount 256 k ≤ 4 :=
  radixDigitCount_le_of_le_pow (by omega) (by norm_num at hk ⊢; omega)

/-- Counterexample 1 to literal Equation (4): at `k = 16,750,000` (between `16.7 × 10^6` and
`256^3 = 16,777,216`), literal Equation (4) evaluates to `4`, whereas `⌈log_{256} k⌉ = 3`. -/
theorem eq4_counterexample_below_cube :
    let k : ℕ := 16750000
    10 ^ 6 < k ∧ k ≤ 256 ^ 3 ∧ paperEq4Formula k = 4 ∧
      radixDigitCount 256 k = 3 ∧ radixDigitCount 256 k ≠ paperEq4Formula k := by
  have hd : radixDigitCount 256 16750000 = 3 :=
    radixDigitCount_256_eq_three (by norm_num) (by norm_num)
  have hp : paperEq4Formula 16750000 = 4 := by decide
  refine ⟨by norm_num, by norm_num, hp, hd, by omega⟩

/-- Counterexample 2 to literal Equation (4): for the paper's own genomic `k`-mer benchmark
`k = 4^30` (Section III.B), literal Equation (4) evaluates to `4`, whereas
`⌈log_{256}(4^30)⌉ = 8`. -/
theorem eq4_counterexample_genomic_kmers :
    let k : ℕ := 4 ^ 30
    10 ^ 6 < k ∧ paperEq4Formula k = 4 ∧
      radixDigitCount 256 k = 8 ∧ radixDigitCount 256 k ≠ paperEq4Formula k := by
  have hd : radixDigitCount 256 (4 ^ 30) = 8 := by
    rw [radixDigitCount_eq_clog (by omega) (by norm_num)]
    have hle : Nat.clog 256 (4 ^ 30) ≤ 8 := (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
    have hlt : 7 < Nat.clog 256 (4 ^ 30) := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by norm_num)
    omega
  have hp : paperEq4Formula (4 ^ 30) = 4 := by
    unfold paperEq4Formula
    simp
  refine ⟨by norm_num, hp, hd, by omega⟩

/-! ### 2. Space Complexity and Lemma 3.1 (Section III.I) -/

/-- Radix Sort space model `M_Radix = n d` from the proof of Lemma 3.1 and Lemma 3.2
(Section III.I). -/
@[expose] def radixSpaceModel (n d : ℕ) : ℝ :=
  (n : ℝ) * (d : ℝ)

/-- Counting Sort space model `M_Counting = n + k` (Section III.I, Lemma 3.1 and Lemma 3.2). -/
@[expose] def countingSpaceModel (n k : ℕ) : ℝ :=
  (n : ℝ) + (k : ℝ)

/-- Peak memory model `n + b` for a bucket-reusing base-`b` LSD Radix Sort (one output buffer of
size `n` and `b` bucket headers reused across passes). -/
@[expose] def radixBucketReuseSpace (n b : ℕ) : ℝ :=
  (n : ℝ) + (b : ℝ)

/-- Lemma 3.1 (Space Efficiency, fixed word width): whenever the key range `k(n)` is uniformly
bounded by a constant `K` (e.g., 32-bit or 64-bit machine integers), `M_Radix = n ⌈log_{256} k⌉`
satisfies `O(n)` space complexity. -/
theorem lemma_3_1_space_efficiency_bounded {K : ℕ} {k : ℕ → ℕ} (hK : ∀ n, k n ≤ K) :
    (fun n : ℕ ↦ radixSpaceModel n (radixDigitCount 256 (k n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  let D : ℕ := Nat.clog 256 K
  have hbound : ∀ n, radixDigitCount 256 (k n) ≤ D := fun n ↦
    radixDigitCount_le_of_le_pow (by omega)
      ((hK n).trans (Nat.le_pow_clog (by omega : 1 < 256) K))
  refine IsBigO.of_bound (D : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [radixSpaceModel, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  have hd : (radixDigitCount 256 (k n) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hbound n
  calc
    (n : ℝ) * (radixDigitCount 256 (k n) : ℝ) ≤ (n : ℝ) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
    _ = (D : ℝ) * (n : ℝ) := mul_comm _ _

/-- Explicit constant bound for Lemma 3.1 on 32-bit `Uint32Array` keys (`k ≤ 2^32`):
`M_Radix(n, ⌈log_{256} k⌉) ≤ 4 n`. -/
theorem lemma_3_1_space_efficiency_uint32 {k : ℕ → ℕ} (hk : ∀ n, k n ≤ 2 ^ 32) (n : ℕ) :
    radixSpaceModel n (radixDigitCount 256 (k n)) ≤ 4 * (n : ℝ) := by
  have hd : (radixDigitCount 256 (k n) : ℝ) ≤ 4 := by
    exact_mod_cast radixDigitCount_256_le_four_of_uint32 (hk n)
  unfold radixSpaceModel
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Unconditional `O(n)` space complexity for base-256 Radix Sort under bucket reuse (`n + 256`),
valid for arbitrarily large key ranges `k`. -/
theorem lemma_3_1_space_efficiency_bucket_reuse :
    (fun n : ℕ ↦ radixBucketReuseSpace n 256) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound (2 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 256] with n hn
  simp only [radixBucketReuseSpace, Real.norm_eq_abs]
  have hn' : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 256), abs_of_nonneg (Nat.cast_nonneg n)]
  linarith

/-- Counterexample showing Lemma 3.1's `M_Radix = n d` bound fails to be `O(n)` if `k(n)` grows
unboundedly with `n`: for `k(n) = 256^n`, `M_Radix(n, ⌈log_{256}(256^n)⌉) = n^2 ≠ O(n)`. -/
theorem lemma_3_1_counterexample_unbounded_range :
    ¬ (fun n : ℕ ↦ radixSpaceModel n (radixDigitCount 256 (256 ^ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  let n : ℕ := max (max N 1) (⌈max C 0⌉₊ + 1)
  have hn_ge_N : N ≤ n := le_trans (le_max_left N 1) (le_max_left _ _)
  have hn_pos : 1 ≤ n := le_trans (le_max_right N 1) (le_max_left _ _)
  have hn_gt_C : C < (n : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) _
    linarith
  have hd : radixDigitCount 256 (256 ^ n) = n := by
    rw [radixDigitCount_eq_clog (by omega) (Nat.pow_pos (by omega))]
    exact Nat.clog_pow 256 n (by omega)
  have hspec := hN n hn_ge_N
  simp only [radixSpaceModel, hd, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at hspec
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  nlinarith

/-! ### 3. Adaptive Selection Criterion and Lemma 3.2 (Section III.I) -/

/-- Lemma 3.2 (Adaptive Selection, real form): for `n > 0`, `M_Radix < M_Counting`
(`n * d < n + k`) holds if and only if `d < 1 + k / n`. -/
theorem lemma_3_2_adaptive_selection {n d k : ℝ} (hn : 0 < n) :
    n * d < n + k ↔ d < 1 + k / n := by
  have hne : n ≠ 0 := ne_of_gt hn
  constructor
  · intro h
    have hdiv : (n * d) / n < (n + k) / n := div_lt_div_of_pos_right h hn
    have h1 : (n * d) / n = d := mul_div_cancel_left₀ d hne
    have h2 : (n + k) / n = 1 + k / n := by
      rw [add_div, div_self hne]
    linarith
  · intro h
    have hmul : n * d < n * (1 + k / n) := mul_lt_mul_of_pos_left h hn
    have h2 : n * (1 + k / n) = n + k := by
      field_simp [hne]
    linarith

/-- Lemma 3.2 (Adaptive Selection, natural-number parameters): for `0 < n`,
`radixSpaceModel n d < countingSpaceModel n k ↔ d < 1 + k / n`. -/
theorem lemma_3_2_adaptive_selection_nat {n d k : ℕ} (hn : 0 < n) :
    radixSpaceModel n d < countingSpaceModel n k ↔
      (d : ℝ) < 1 + (k : ℝ) / (n : ℝ) :=
  lemma_3_2_adaptive_selection (by exact_mod_cast hn)

/-- Sufficient density regime for Lemma 3.2 on 32-bit key ranges (`k ≤ 2^32`): whenever
`3 * n < k` (with `0 < n`), base-256 Radix Sort uses strictly less space than Counting Sort
under the paper's `n d` vs `n + k` space model. -/
theorem lemma_3_2_radix_beats_counting_uint32 {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2 ^ 32)
    (hdense : 3 * n < k) :
    radixSpaceModel n (radixDigitCount 256 k) < countingSpaceModel n k := by
  have hd : radixDigitCount 256 k ≤ 4 := radixDigitCount_256_le_four_of_uint32 hk
  have hd_real : (radixDigitCount 256 k : ℝ) ≤ 4 := by exact_mod_cast hd
  have hdense_real : 3 * (n : ℝ) < (k : ℝ) := by exact_mod_cast hdense
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold radixSpaceModel countingSpaceModel
  nlinarith

/-- High-density converse witness for Lemma 3.2 (consistent with Table V's `k / n < 5` row):
at `k = 2 × 10^6 > 10^6` and `n = 10^7`, `d = ⌈log_{256} k⌉ = 3` fails `d < 1 + k / n`, and
Counting Sort uses strictly less model space than Radix Sort (`1.2 × 10^7 < 3 × 10^7`). -/
theorem lemma_3_2_high_density_converse :
    let n : ℕ := 10 ^ 7
    let k : ℕ := 2 * 10 ^ 6
    10 ^ 6 < k ∧ radixDigitCount 256 k = 3 ∧
      ¬ ((radixDigitCount 256 k : ℝ) < 1 + (k : ℝ) / (n : ℝ)) ∧
      countingSpaceModel n k < radixSpaceModel n (radixDigitCount 256 k) := by
  have hd : radixDigitCount 256 (2 * 10 ^ 6) = 3 :=
    radixDigitCount_256_eq_three (by norm_num) (by norm_num)
  refine ⟨by norm_num, hd, ?_, ?_⟩
  · rw [hd]
    norm_num
  · rw [hd]
    unfold countingSpaceModel radixSpaceModel
    norm_num

/-! ### 4. Quicksort Balanced Partition Recurrence (Section III.G.1) -/

/-- Section III.G.1 recurrence bound: any nonnegative function `T : ℕ → ℝ` satisfying the
`3/4 : 1/4` partition recurrence `T(n) ≤ T(⌊3n/4⌋) + T(⌊n/4⌋) + c n` for `n ≥ 4` satisfies
`T(n) = O(n log n)`. -/
theorem quicksort_balanced_recurrence_isBigO {T : ℕ → ℝ} {c : ℝ}
    (hnonneg : ∀ n, 0 ≤ T n) (hc : 0 ≤ c)
    (hrec : ∀ n, 4 ≤ n → T n ≤ T (3 * n / 4) + T (n / 4) + c * (n : ℝ)) :
    T =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  let α : ℝ := Real.log 4 - (3 / 4 : ℝ) * Real.log 3
  have hα_pos : 0 < α := by
    have h4 : 4 * α = Real.log 256 - Real.log 27 := by
      have hlog256 : Real.log (256 : ℝ) = 4 * Real.log 4 := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hlog27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      simp only [α]
      linarith
    have hlog_lt : Real.log (27 : ℝ) < Real.log (256 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  let M0 : ℝ := ∑ m ∈ Finset.Icc 2 7, T m / ((m : ℝ) * Real.log (m : ℝ))
  let A : ℝ := max (c / α) M0
  have hM0_ge : ∀ m ∈ Finset.Icc 2 7, T m / ((m : ℝ) * Real.log (m : ℝ)) ≤ M0 := by
    intro m hm
    refine Finset.single_le_sum (f := fun j : ℕ ↦ T j / ((j : ℝ) * Real.log (j : ℝ)))
      (fun j hj ↦ ?_) hm
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog_pos : 0 < Real.log (j : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    exact div_nonneg (hnonneg j) (mul_nonneg (le_of_lt hj_pos) (le_of_lt hlog_pos))
  have hA_nonneg : 0 ≤ A := le_trans (div_nonneg hc (le_of_lt hα_pos)) (le_max_left _ _)
  have hA_mul : c ≤ A * α := by
    have h1 : c / α ≤ A := le_max_left _ _
    exact (div_le_iff₀ hα_pos).mp h1
  have hmain : ∀ n : ℕ, 2 ≤ n → T n ≤ A * ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn2
      by_cases hn7 : n ≤ 7
      · have hmem : n ∈ Finset.Icc 2 7 := Finset.mem_Icc.mpr ⟨hn2, hn7⟩
        have hpos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
          mul_pos (by exact_mod_cast (by omega : 0 < n))
            (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        have hle : T n / ((n : ℝ) * Real.log (n : ℝ)) ≤ A :=
          le_trans (hM0_ge n hmem) (le_max_right _ _)
        exact (div_le_iff₀ hpos).mp hle
      · have hn8 : 8 ≤ n := by omega
        let m1 : ℕ := 3 * n / 4
        let m2 : ℕ := n / 4
        have hm1_ge : 2 ≤ m1 := by omega
        have hm1_lt : m1 < n := by omega
        have hm2_ge : 2 ≤ m2 := by omega
        have hm2_lt : m2 < n := by omega
        have hih1 : T m1 ≤ A * ((m1 : ℝ) * Real.log (m1 : ℝ)) := ih m1 hm1_lt hm1_ge
        have hih2 : T m2 ≤ A * ((m2 : ℝ) * Real.log (m2 : ℝ)) := ih m2 hm2_lt hm2_ge
        have hm1_le : (m1 : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
          have h : 4 * m1 ≤ 3 * n := by omega
          have h' : (4 : ℝ) * (m1 : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h
          linarith
        have hm2_le : (m2 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
          have h : 4 * m2 ≤ n := by omega
          have h' : (4 : ℝ) * (m2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast (by omega : 0 < m1)
        have hm2_pos : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (by omega : 0 < m2)
        have hlog1_nonneg : 0 ≤ Real.log ((3 / 4 : ℝ) * (n : ℝ)) :=
          Real.log_nonneg (by
            have hn8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
            linarith)
        have hlog2_nonneg : 0 ≤ Real.log ((1 / 4 : ℝ) * (n : ℝ)) :=
          Real.log_nonneg (by
            have hn8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
            linarith)
        have hm1_bound :
            (m1 : ℝ) * Real.log (m1 : ℝ) ≤
              ((3 / 4 : ℝ) * (n : ℝ)) * Real.log ((3 / 4 : ℝ) * (n : ℝ)) := by
          calc
            (m1 : ℝ) * Real.log (m1 : ℝ)
              ≤ (m1 : ℝ) * Real.log ((3 / 4 : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log hm1_pos hm1_le) (le_of_lt hm1_pos)
            _ ≤ ((3 / 4 : ℝ) * (n : ℝ)) * Real.log ((3 / 4 : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hm1_le hlog1_nonneg
        have hm2_bound :
            (m2 : ℝ) * Real.log (m2 : ℝ) ≤
              ((1 / 4 : ℝ) * (n : ℝ)) * Real.log ((1 / 4 : ℝ) * (n : ℝ)) := by
          calc
            (m2 : ℝ) * Real.log (m2 : ℝ)
              ≤ (m2 : ℝ) * Real.log ((1 / 4 : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log hm2_pos hm2_le) (le_of_lt hm2_pos)
            _ ≤ ((1 / 4 : ℝ) * (n : ℝ)) * Real.log ((1 / 4 : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hm2_le hlog2_nonneg
        have hlog_34 :
            Real.log ((3 / 4 : ℝ) * (n : ℝ)) = Real.log 3 - Real.log 4 + Real.log n := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos),
            Real.log_div (by norm_num) (by norm_num)]
        have hlog_14 : Real.log ((1 / 4 : ℝ) * (n : ℝ)) = -Real.log 4 + Real.log n := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos),
            Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
        have hsum_log :
            (m1 : ℝ) * Real.log (m1 : ℝ) + (m2 : ℝ) * Real.log (m2 : ℝ) ≤
              (n : ℝ) * Real.log (n : ℝ) - α * (n : ℝ) := by
          have h1 := hm1_bound
          have h2 := hm2_bound
          rw [hlog_34] at h1
          rw [hlog_14] at h2
          simp only [α]
          linarith
        have hstep := hrec n (by omega)
        calc
          T n ≤ T m1 + T m2 + c * (n : ℝ) := hstep
          _ ≤ A * ((m1 : ℝ) * Real.log (m1 : ℝ)) + A * ((m2 : ℝ) * Real.log (m2 : ℝ)) +
                c * (n : ℝ) := by linarith
          _ = A * ((m1 : ℝ) * Real.log (m1 : ℝ) + (m2 : ℝ) * Real.log (m2 : ℝ)) +
                c * (n : ℝ) := by ring
          _ ≤ A * ((n : ℝ) * Real.log (n : ℝ) - α * (n : ℝ)) + c * (n : ℝ) := by
              nlinarith [hA_nonneg, hsum_log]
          _ = A * ((n : ℝ) * Real.log (n : ℝ)) - (A * α - c) * (n : ℝ) := by ring
          _ ≤ A * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith [hA_mul, hn_pos]
  refine IsBigO.of_bound A ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg)]
  exact hmain n hn

/-! ### 5. Theorem 3.1: Average-Case Time Complexity (Section III.I, Equation (3)) -/

/-- Expected execution time `T(n) = ∑_{s ∈ S} P(s) T_s(n)` from Equation (3) of `arXiv:2506.20677`
(Section III.I). -/
@[expose] def expectedAHSTime (P : ℕ → Strategy → ℝ) (T : Strategy → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s : Strategy, P n s * T s n

private theorem id_isBigO_mul_log :
    (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (1 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈Real.exp 1⌉₊] with n hn
  have he : Real.exp 1 ≤ (n : ℝ) :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hn)
  have h1_le_log : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using hlog
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, one_mul]
  rw [abs_of_nonneg (by linarith)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem prob_le_one {P : ℕ → Strategy → ℝ} (hnonneg : ∀ n s, 0 ≤ P n s)
    (hsum : ∀ n, ∑ s : Strategy, P n s = 1) (n : ℕ) (s : Strategy) :
    P n s ≤ 1 := by
  rw [← hsum n]
  exact Finset.single_le_sum (fun t _ ↦ hnonneg n t) (Finset.mem_univ s)

private theorem mul_prob_isBigO {P : ℕ → Strategy → ℝ} {f g : ℕ → ℝ}
    (hnonneg : ∀ n s, 0 ≤ P n s) (hsum : ∀ n, ∑ s : Strategy, P n s = 1)
    (s : Strategy) (hf : f =O[atTop] g) :
    (fun n ↦ P n s * f n) =O[atTop] g := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  rcases hf with ⟨C, hEv⟩
  refine ⟨max C 0, ?_⟩
  filter_upwards [hEv] with n hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg n s)]
  have hp1 : P n s ≤ 1 := prob_le_one hnonneg hsum n s
  have hle : |f n| ≤ max C 0 * ‖g n‖ :=
    hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc
    P n s * |f n| ≤ 1 * |f n| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    _ = |f n| := one_mul _
    _ ≤ max C 0 * ‖g n‖ := hle

/-- Theorem 3.1 (Average-Case Complexity, Section III.I): under Equation (3)'s law of total
expectation, when Insertion Sort is gated off above `nThreshold`, Counting Sort runs in `O(n)`
time on its limited range, and Radix Sort and Quicksort run in `O(n log n)` time, AHS achieves
`O(n log n)` average-case time complexity. -/
theorem theorem_3_1_average_case_complexity
    (P : ℕ → Strategy → ℝ) (T : Strategy → ℕ → ℝ) (nThreshold : ℕ)
    (hP_nonneg : ∀ n s, 0 ≤ P n s)
    (hP_sum : ∀ n, ∑ s : Strategy, P n s = 1)
    (hP_ins_zero : ∀ n, nThreshold < n → P n .insertion = 0)
    (hT_count : T .counting =O[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hT_radix : T .radix =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)))
    (hT_quick : T .quick =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))) :
    expectedAHSTime P T =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  have h_ins :
      (fun n ↦ P n .insertion * T .insertion n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
    refine IsBigO.of_bound (0 : ℝ) ?_
    filter_upwards [Filter.eventually_gt_atTop nThreshold] with n hn
    simp [hP_ins_zero n hn]
  have h_cnt :
      (fun n ↦ P n .counting * T .counting n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) :=
    mul_prob_isBigO hP_nonneg hP_sum .counting (hT_count.trans id_isBigO_mul_log)
  have h_rad :
      (fun n ↦ P n .radix * T .radix n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) :=
    mul_prob_isBigO hP_nonneg hP_sum .radix hT_radix
  have h_qck :
      (fun n ↦ P n .quick * T .quick n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) :=
    mul_prob_isBigO hP_nonneg hP_sum .quick hT_quick
  have hsum_eq :
      expectedAHSTime P T =
        fun n ↦ P n .insertion * T .insertion n + P n .counting * T .counting n +
          P n .radix * T .radix n + P n .quick * T .quick n := by
    funext n
    simp only [expectedAHSTime]
    have huniv : (Finset.univ : Finset Strategy) = {.insertion, .counting, .radix, .quick} := rfl
    rw [huniv]
    simp [add_assoc]
  rw [hsum_eq]
  exact ((h_ins.add h_cnt).add h_rad).add h_qck

/-- Concrete component time cost functions matching Sections III.E–III.I:
Insertion Sort `n(n-1)/2`, Counting Sort `n + min(k, 1000)` on its `k ≤ 1000` regime,
Radix Sort `n * ⌈log_{256}(max(1, k))⌉`, and Quicksort `tQuick`. -/
@[expose] noncomputable def concreteComponentTime (k : ℕ → ℕ) (tQuick : ℕ → ℝ) :
    Strategy → ℕ → ℝ
  | .insertion, n => ((n * (n - 1) / 2 : ℕ) : ℝ)
  | .counting, n => (n : ℝ) + (min (k n) 1000 : ℝ)
  | .radix, n => (n : ℝ) * (radixDigitCount 256 (max 1 (k n)) : ℝ)
  | .quick, n => tQuick n

/-- Concrete Theorem 3.1 instantiation: for any key-range sequence `k(n)` bounded by a fixed
word width `K` (e.g., 32-bit `K = 2^32`) and any Quicksort expected time `tQuick` satisfying the
`3/4 : 1/4` recurrence of Section III.G.1, Equation (3)'s expected AHS time is `O(n log n)`. -/
theorem theorem_3_1_concrete_costs
    (P : ℕ → Strategy → ℝ) (k : ℕ → ℕ) (K : ℕ) (tQuick : ℕ → ℝ) (c : ℝ)
    (hP_nonneg : ∀ n s, 0 ≤ P n s)
    (hP_sum : ∀ n, ∑ s : Strategy, P n s = 1)
    (hP_ins_zero : ∀ n, 20 < n → P n .insertion = 0)
    (hK : ∀ n, k n ≤ K)
    (htq_nonneg : ∀ n, 0 ≤ tQuick n)
    (hc : 0 ≤ c)
    (htq_rec : ∀ n, 4 ≤ n → tQuick n ≤ tQuick (3 * n / 4) + tQuick (n / 4) + c * (n : ℝ)) :
    expectedAHSTime P (concreteComponentTime k tQuick) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  refine theorem_3_1_average_case_complexity P (concreteComponentTime k tQuick) 20
    hP_nonneg hP_sum hP_ins_zero ?_ ?_ ?_
  · refine IsBigO.of_bound (2 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    simp only [concreteComponentTime, Real.norm_eq_abs]
    have hmin : (min (k n) 1000 : ℝ) ≤ 1000 := by exact_mod_cast Nat.min_le_right (k n) 1000
    have hn' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) + (min (k n) 1000 : ℝ) := by positivity
    rw [abs_of_nonneg hnonneg, Nat.abs_cast]
    linarith
  · have hbound : ∀ n, max 1 (k n) ≤ max 1 K := fun n ↦ max_le_max_left 1 (hK n)
    exact (lemma_3_1_space_efficiency_bounded hbound).trans id_isBigO_mul_log
  · exact quicksort_balanced_recurrence_isBigO htq_nonneg hc htq_rec

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 3.1: exhibits a concrete
strategy distribution `P` placing positive mass on all three large-`n` strategies (and mass `1` on
`.insertion` for `n ≤ 20`), a concrete 32-bit key range `k(n)`, and a concrete `O(n log n)`
Quicksort cost satisfying all hypotheses of `theorem_3_1_average_case_complexity` simultaneously. -/
theorem theorem_3_1_nonvacuity_witness :
    ∃ (P : ℕ → Strategy → ℝ) (T : Strategy → ℕ → ℝ),
      (∀ n s, 0 ≤ P n s) ∧
      (∀ n, ∑ s : Strategy, P n s = 1) ∧
      (∀ n, 20 < n → P n .insertion = 0) ∧
      (∀ n, 20 < n → 0 < P n .counting ∧ 0 < P n .radix ∧ 0 < P n .quick) ∧
      (T .counting =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      (T .radix =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))) ∧
      (T .quick =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))) ∧
      (expectedAHSTime P T =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))) := by
  let P : ℕ → Strategy → ℝ := fun n s ↦
    if n ≤ 20 then
      match s with
      | .insertion => 1
      | _ => 0
    else
      match s with
      | .insertion => 0
      | .counting => 1 / 4
      | .radix => 1 / 4
      | .quick => 1 / 2
  let k : ℕ → ℕ := fun n ↦ min (n + 10 ^ 6 + 1) (2 ^ 32)
  let tQuick : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log (n : ℝ)
  let T := concreteComponentTime k tQuick
  have hP_nonneg : ∀ n s, 0 ≤ P n s := by
    intro n s
    simp only [P]
    split_ifs <;> cases s <;> norm_num
  have hP_sum : ∀ n, ∑ s : Strategy, P n s = 1 := by
    intro n
    have huniv : (Finset.univ : Finset Strategy) = {.insertion, .counting, .radix, .quick} := rfl
    rw [huniv]
    simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      or_self, not_false_eq_true, reduceCtorEq]
    split_ifs <;> norm_num
  have hP_ins : ∀ n, 20 < n → P n .insertion = 0 := by
    intro n hn
    have hnot : ¬ n ≤ 20 := Nat.not_le.mpr hn
    simp [P, hnot]
  have hP_pos : ∀ n, 20 < n → 0 < P n .counting ∧ 0 < P n .radix ∧ 0 < P n .quick := by
    intro n hn
    have hnot : ¬ n ≤ 20 := Nat.not_le.mpr hn
    simp [P, hnot]
  have hT_cnt : T .counting =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine IsBigO.of_bound (2 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    simp only [T, concreteComponentTime, Real.norm_eq_abs]
    have hmin : (min (k n) 1000 : ℝ) ≤ 1000 := by exact_mod_cast Nat.min_le_right (k n) 1000
    have hn' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (by positivity), Nat.abs_cast]
    linarith
  have hT_rad : T .radix =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
    have hbound : ∀ n, max 1 (k n) ≤ 2 ^ 32 := fun n ↦
      max_le (by norm_num) (Nat.min_le_right _ _)
    exact (lemma_3_1_space_efficiency_bounded hbound).trans id_isBigO_mul_log
  have hT_qck : T .quick =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) :=
    Asymptotics.isBigO_refl _ _
  refine ⟨P, T, hP_nonneg, hP_sum, hP_ins, hP_pos, hT_cnt, hT_rad, hT_qck, ?_⟩
  exact theorem_3_1_average_case_complexity P T 20 hP_nonneg hP_sum hP_ins hT_cnt hT_rad hT_qck

/-- Sharpness counterexample for Theorem 3.1: if the key range `k(n) = 256^(n^2)` grows
super-polynomially in `n` while Radix Sort is selected with probability `1`, then Equation (3)'s
expected time equals `n^3`, which is NOT `O(n log n)`. -/
theorem theorem_3_1_counterexample_superpolynomial_range :
    let P : ℕ → Strategy → ℝ := fun _ s ↦ if s = .radix then 1 else 0
    let k : ℕ → ℕ := fun n ↦ 256 ^ (n ^ 2)
    let tQuick : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log (n : ℝ)
    ¬ expectedAHSTime P (concreteComponentTime k tQuick) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  intro P k tQuick hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  let n : ℕ := max (max N 2) (⌈max C 0⌉₊ + 1)
  have hn_ge_N : N ≤ n := le_trans (le_max_left N 2) (le_max_left _ _)
  have hn_ge_2 : 2 ≤ n := le_trans (le_max_right N 2) (le_max_left _ _)
  have hn_gt_C : C < (n : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 2) _
    linarith
  have hk_pos : 1 ≤ k n := Nat.pow_pos (by omega)
  have hd : radixDigitCount 256 (max 1 (k n)) = n ^ 2 := by
    rw [max_eq_right hk_pos, radixDigitCount_eq_clog (by omega) hk_pos]
    exact Nat.clog_pow 256 (n ^ 2) (by omega)
  have hexp :
      expectedAHSTime P (concreteComponentTime k tQuick) n = (n : ℝ) * ((n ^ 2 : ℕ) : ℝ) := by
    have huniv : (Finset.univ : Finset Strategy) = {.insertion, .counting, .radix, .quick} := rfl
    simp only [expectedAHSTime, huniv, P, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true,
      ↓reduceIte, zero_mul, one_mul, zero_add, add_zero, concreteComponentTime, hd]
  have hspec := hN n hn_ge_N
  rw [hexp] at hspec
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))
    linarith
  have hlog_pos : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  simp only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg hlog_pos] at hspec
  have hC_bound : C * ((n : ℝ) * Real.log (n : ℝ)) ≤ (max C 0) * ((n : ℝ) * (n : ℝ)) := by
    calc
      C * ((n : ℝ) * Real.log (n : ℝ))
        ≤ max C 0 * ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (le_of_lt hn_pos) hlog_pos)
      _ ≤ max C 0 * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hn_pos))
            (le_max_right C 0)
  have hmaxC_lt : max C 0 < (n : ℝ) := by
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 2) _
    linarith
  have hstrict : max C 0 * ((n : ℝ) * (n : ℝ)) < (n : ℝ) * ((n : ℝ) * (n : ℝ)) :=
    mul_lt_mul_of_pos_right hmaxC_lt (mul_pos hn_pos hn_pos)
  have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) := by push_cast; ring
  rw [hcast] at hspec
  linarith

/-- Counterexample to the `O(n / k)` typo in the proof of Theorem 3.1 (Section III.I):
Counting Sort's actual `n + k` cost is not `O(n / k)` when `k` grows with `n` (e.g., `k(n) = n^2`,
where `n + n^2` diverges while `n / n^2 = 1 / n → 0`). -/
theorem counting_cost_not_isBigO_div_range :
    ¬ (fun n : ℕ ↦ countingSpaceModel n (n ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  let n : ℕ := max (max N 1) (⌈max C 0⌉₊ + 1)
  have hn_ge_N : N ≤ n := le_trans (le_max_left N 1) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) (le_max_left _ _)
    exact_mod_cast h1
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) (le_max_left _ _)
    exact_mod_cast h1
  have hspec := hN n hn_ge_N
  simp only [countingSpaceModel, Real.norm_eq_abs, abs_div, Nat.abs_cast] at hspec
  have hdiv_le : (n : ℝ) / ((n ^ 2 : ℕ) : ℝ) ≤ 1 := by
    have hsq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hsq, div_le_one (mul_pos hn_pos hn_pos)]
    nlinarith
  have hmaxC_lt : max C 0 < (n : ℝ) := by
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) _
    linarith
  have hC_le : C * ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) ≤ max C 0 := by
    calc
      C * ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ))
        ≤ max C 0 * ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hdiv_le (le_max_right C 0)
      _ = max C 0 := mul_one _
  rw [abs_of_nonneg (by positivity)] at hspec
  have hsq_nonneg : (0 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by positivity
  linarith

/-! ### 6. Parallel Radix Sort Speedup Inequality (Section III.J) -/

/-- Parallel Radix Sort execution time model `t_parallel = t_seq / 1.79 + 0.12 * t_seq`
from Section III.J. -/
@[expose] noncomputable def parallelRadixTime (tSeq : ℝ) : ℝ :=
  tSeq / (179 / 100) + (12 / 100) * tSeq

/-- Under the constant-factor parallel model of Section III.J, `t_parallel < t_seq` holds
unconditionally for every positive sequential time `t_seq > 0`
(since `1 / 1.79 + 0.12 = 12148 / 17900 < 1`). -/
theorem parallelRadixTime_lt_seq {tSeq : ℝ} (h : 0 < tSeq) :
    parallelRadixTime tSeq < tSeq := by
  unfold parallelRadixTime
  linarith

end Papers.arxiv_2506_20677

end
