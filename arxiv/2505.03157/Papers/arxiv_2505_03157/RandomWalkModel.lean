module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2505_03157.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Kernel.Invariance

/-!
# Random Walk Model and Stationary Distribution Verification

Formalizes the reflected random walk numerical example from Section 3 (`lines 543–568`) of
`main.tex` (`arXiv:2505.03157`):

1. **Kernel, cost, Lyapunov function, and exterior bound**: `rwParam` (`1 / 3`), `rwKernel`
   (reusing `ProbabilityTheory.Kernel.reflectedNatWalk`), `rwCost` (`x / 2`), `rwLyap` (`x ^ 2`),
   and `rwExt`, together with Markovity, irreducibility, positive recurrence, transition
   evaluations, and row summability.
2. **Stationary distribution and exact expectation**: `rwStatProb` and `rwStatMeasure`, proving
   `IsProbabilityMeasure`, `rwKernel`-invariance, uniqueness, and the exact stationary expectation
   `∑' x, rwStatMeasure.real {x} * rwCost x = 3 / 4` (confirming `0.75000` in Table 1).
3. **Lyapunov drift, exterior boundary, and admissibility**: quadratic drift outside
   `K = Set.Iic 300`, exact exterior boundary evaluations on `A = Set.Iic a` (`1 ≤ a`), and full
   `IsLyapunovAdmissible` verification for `300 ≤ a`.
4. **Truncation-set boundary counterexample**: explicit demonstration that `A = Set.Iio a` fails
   the exterior boundary condition at `a - 1` (`2 ≤ a`) and is never `IsLyapunovAdmissible`.

## Source correspondence

* Section 3, Model 2 ("Random Walk"), `lines 543–568`, and Table 1 (`line 586`) of
  `main.tex`.

## Formalization notes

* In `line 546`, `A` is typeset as `{0, 1, ..., a - 1}` (`Set.Iio a`), whereas `lines 560–563`
  specify `h_i(x) = 0` for `x ≤ a - 1` and `(a + 1)^2 / 3` at `x = a`, which matches
  `A = {0, 1, ..., a} = Set.Iic a` (`rw_exterior_boundary`, `rw_isLyapunovAdmissible`) and fails on
  `Set.Iio a` at `x = a - 1` (`rw_setIio_ext_counterexample`, `rw_setIio_not_isLyapunovAdmissible`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_03157

/-! ### 1. Random walk kernel, cost, Lyapunov function, and transition probabilities -/

/-- Upward transition probability parameter `1 / 3` in the unit interval. -/
noncomputable def rwParam : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

/-- Definitional expansion of `rwParam`. -/
theorem rwParam_def : rwParam = ⟨1 / 3, by constructor <;> norm_num⟩ := rfl

/-- Real coercion of `rwParam`. -/
@[simp, grind =]
theorem rwParam_coe : (rwParam : ℝ) = 1 / 3 := rfl

/-- Reflected random walk Markov kernel on `ℕ` with upward probability `1 / 3`, downward
probability `2 / 3`, and deterministic reflection `0 ↦ 1`. -/
noncomputable def rwKernel : Kernel ℕ ℕ :=
  Kernel.reflectedNatWalk rwParam

/-- Definitional expansion of `rwKernel`. -/
theorem rwKernel_def : rwKernel = Kernel.reflectedNatWalk rwParam := rfl

/-- Linear cost function `r(x) = x / 2` on `ℕ`. -/
noncomputable def rwCost (x : ℕ) : ℝ :=
  (x : ℝ) / 2

/-- Definitional expansion of `rwCost`. -/
theorem rwCost_def (x : ℕ) : rwCost x = (x : ℝ) / 2 := rfl

/-- Value of `rwCost` at `0`. -/
@[simp, grind =]
theorem rwCost_zero : rwCost 0 = 0 := by
  rw [rwCost_def, Nat.cast_zero, zero_div]

/-- Nonnegativity of `rwCost`. -/
theorem rwCost_nonneg (x : ℕ) : 0 ≤ rwCost x := by
  rw [rwCost_def]
  positivity

/-- Lower bound `1 ≤ rwCost x` for `2 ≤ x`. -/
theorem one_le_rwCost {x : ℕ} (hx : 2 ≤ x) : 1 ≤ rwCost x := by
  rw [rwCost_def]
  have hx' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  linarith

/-- Quadratic Lyapunov function `g(x) = x ^ 2` on `ℕ`. -/
noncomputable def rwLyap (x : ℕ) : ℝ :=
  (x : ℝ) ^ 2

/-- Definitional expansion of `rwLyap`. -/
theorem rwLyap_def (x : ℕ) : rwLyap x = (x : ℝ) ^ 2 := rfl

/-- Value of `rwLyap` at `0`. -/
@[simp, grind =]
theorem rwLyap_zero : rwLyap 0 = 0 := by
  rw [rwLyap_def, Nat.cast_zero, zero_pow (by decide)]

/-- Nonnegativity of `rwLyap`. -/
theorem rwLyap_nonneg (x : ℕ) : 0 ≤ rwLyap x := by
  rw [rwLyap_def]
  positivity

/-- Exterior boundary function equal to `(a + 1)^2 / 3` at `x = a` and `0` elsewhere. -/
noncomputable def rwExt (a x : ℕ) : ℝ :=
  if x = a then ((a + 1 : ℝ) ^ 2) / 3 else 0

/-- Definitional expansion of `rwExt`. -/
theorem rwExt_def (a x : ℕ) :
    rwExt a x = if x = a then ((a + 1 : ℝ) ^ 2) / 3 else 0 := rfl

/-- Evaluation of `rwExt a` at the boundary state `a`. -/
@[simp, grind =]
theorem rwExt_self (a : ℕ) : rwExt a a = ((a + 1 : ℝ) ^ 2) / 3 := by
  rw [rwExt_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `rwExt a` away from the boundary state `a`. -/
@[simp, grind =]
theorem rwExt_of_ne {a x : ℕ} (hx : x ≠ a) : rwExt a x = 0 := by
  rw [rwExt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

/-- Nonnegativity of `rwExt`. -/
theorem rwExt_nonneg (a x : ℕ) : 0 ≤ rwExt a x := by
  rw [rwExt_def]
  split_ifs <;> positivity

/-- `rwKernel` is a Markov kernel. -/
theorem isMarkovKernel_rwKernel : IsMarkovKernel rwKernel := by
  rw [rwKernel_def]
  infer_instance

/-- Typeclass instance witnessing that `rwKernel` is a Markov kernel. -/
instance instIsMarkovKernelRwKernel : IsMarkovKernel rwKernel :=
  isMarkovKernel_rwKernel

/-- `rwKernel` is irreducible with respect to counting measure on `ℕ`. -/
theorem isIrreducible_rwKernel : rwKernel.IsIrreducible Measure.count := by
  rw [rwKernel_def]
  exact Kernel.isIrreducible_reflectedNatWalk rwParam (by norm_num) (by norm_num)

/-- Typeclass instance witnessing `Measure.count`-irreducibility of `rwKernel`. -/
instance instIsIrreducibleRwKernel : rwKernel.IsIrreducible Measure.count :=
  isIrreducible_rwKernel

/-- Every state `n : ℕ` is positive recurrent for `rwKernel`. -/
theorem isPositiveRecurrent_rwKernel : ∀ n : ℕ, rwKernel.IsPositiveRecurrent n := by
  intro n
  exact Kernel.exists_infinite_isPositiveRecurrent_of_foster.2.2.1 n

/-- Singleton transition mass of `rwKernel` from `0` in `ℝ≥0∞`. -/
theorem rwKernel_zero_singleton (y : ℕ) :
    rwKernel 0 {y} = if y = 1 then 1 else 0 := by
  rw [rwKernel_def, Kernel.reflectedNatWalk_zero,
    Measure.dirac_apply' 1 (measurableSet_singleton y)]
  by_cases hy : y = 1
  · subst hy; simp
  · simp [Set.mem_singleton_iff, Ne.symm hy, hy]

/-- Singleton transition mass of `rwKernel` from `n + 1` in `ℝ≥0∞`. -/
theorem rwKernel_succ_singleton (n y : ℕ) :
    rwKernel (n + 1) {y} =
      (if y = n + 2 then (1 / 3 : ℝ≥0∞) else 0) +
        (if y = n then (2 / 3 : ℝ≥0∞) else 0) := by
  rw [rwKernel_def, Kernel.reflectedNatWalk_succ, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' (n + 2) (measurableSet_singleton y),
    Measure.dirac_apply' n (measurableSet_singleton y), rwParam_coe]
  have hp : ENNReal.ofReal ((1 : ℝ) / 3) = (1 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hq : ENNReal.ofReal (1 - (1 : ℝ) / 3) = (2 / 3 : ℝ≥0∞) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [hp, hq]
  congr 1
  · by_cases hy : y = n + 2
    · subst hy; simp
    · simp [Set.mem_singleton_iff, Ne.symm hy, hy]
  · by_cases hy : y = n
    · subst hy; simp
    · simp [Set.mem_singleton_iff, Ne.symm hy, hy]

/-- Exact real transition probability from `0` to `y`. -/
theorem transProb_rwKernel_zero (y : ℕ) :
    transProb rwKernel 0 y = if y = 1 then 1 else 0 := by
  rw [transProb_def, rwKernel_zero_singleton]
  split_ifs <;> simp

/-- Deterministic transition probability from `0` to `1`. -/
@[simp, grind =]
theorem transProb_rwKernel_zero_one : transProb rwKernel 0 1 = 1 := by
  rw [transProb_rwKernel_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Vanishing transition probability from `0` to any `y ≠ 1`. -/
theorem transProb_rwKernel_zero_of_ne {y : ℕ} (hy : y ≠ 1) :
    transProb rwKernel 0 y = 0 := by
  rw [transProb_rwKernel_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]

/-- Exact real transition probability from `n + 1` to `y`. -/
theorem transProb_rwKernel_succ (n y : ℕ) :
    transProb rwKernel (n + 1) y =
      (if y = n + 2 then (1 / 3 : ℝ) else 0) + (if y = n then (2 / 3 : ℝ) else 0) := by
  rw [transProb_def, rwKernel_succ_singleton]
  by_cases hy2 : y = n + 2
  · have hyn : y ≠ n := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyn), add_zero]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyn), add_zero,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  · by_cases hyn : y = n
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy2),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyn h), zero_add]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy2),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyn h), zero_add,
        ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyn), add_zero, ENNReal.toReal_zero]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyn), add_zero]

/-- Upward transition probability `P(n + 1, n + 2) = 1 / 3`. -/
@[simp, grind =]
theorem transProb_rwKernel_succ_add_two (n : ℕ) :
    transProb rwKernel (n + 1) (n + 2) = 1 / 3 := by
  rw [transProb_rwKernel_succ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]

/-- Downward transition probability `P(n + 1, n) = 2 / 3`. -/
@[simp, grind =]
theorem transProb_rwKernel_succ_self (n : ℕ) :
    transProb rwKernel (n + 1) n = 2 / 3 := by
  rw [transProb_rwKernel_succ, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]

/-- Vanishing transition probability from `n + 1` to any `y` other than `n + 2` or `n`. -/
theorem transProb_rwKernel_succ_of_ne {n y : ℕ} (hy1 : y ≠ n + 2) (hy2 : y ≠ n) :
    transProb rwKernel (n + 1) y = 0 := by
  rw [transProb_rwKernel_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hy1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hy2), add_zero]

/-- Vanishing transition probability above the one-step ceiling `x + 1 < y`. -/
theorem transProb_rwKernel_of_succ_lt {x y : ℕ} (hy : x + 1 < y) :
    transProb rwKernel x y = 0 := by
  cases x with
  | zero => exact transProb_rwKernel_zero_of_ne (by omega)
  | succ n => exact transProb_rwKernel_succ_of_ne (by omega) (by omega)

/-- Row summability of `y ↦ transProb rwKernel x y * f y` for arbitrary `f : ℕ → ℝ`. -/
theorem summable_transProb_rwKernel_mul (x : ℕ) (f : ℕ → ℝ) :
    Summable (fun y ↦ transProb rwKernel x y * f y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ ?_
  rw [Finset.mem_range, not_lt] at hy
  rw [transProb_rwKernel_of_succ_lt (by omega), zero_mul]

/-- Row summability of an indicator-restricted product
`s.indicator (fun y ↦ transProb rwKernel x y * f y)`. -/
theorem summable_indicator_transProb_rwKernel_mul (s : Set ℕ) (x : ℕ) (f : ℕ → ℝ) :
    Summable (s.indicator fun y ↦ transProb rwKernel x y * f y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ ?_
  rw [Finset.mem_range, not_lt] at hy
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys, transProb_rwKernel_of_succ_lt (by omega), zero_mul]
  · rw [Set.indicator_of_notMem hys]

/-- Exact one-step expectation from `0`: `∑' y, P(0, y) f(y) = f(1)`. -/
theorem tsum_transProb_rwKernel_mul_zero (f : ℕ → ℝ) :
    ∑' y : ℕ, transProb rwKernel 0 y * f y = f 1 := by
  rw [tsum_eq_single 1]
  · rw [transProb_rwKernel_zero_one, one_mul]
  · intro y hy
    rw [transProb_rwKernel_zero_of_ne hy, zero_mul]

/-- Exact one-step expectation from `n + 1`:
`∑' y, P(n + 1, y) f(y) = (1 / 3) * f(n + 2) + (2 / 3) * f(n)`. -/
theorem tsum_transProb_rwKernel_mul_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑' y : ℕ, transProb rwKernel (n + 1) y * f y =
      (1 / 3 : ℝ) * f (n + 2) + (2 / 3 : ℝ) * f n := by
  have hzero : ∀ y ∉ ({n + 2, n} : Finset ℕ), transProb rwKernel (n + 1) y * f y = 0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [transProb_rwKernel_succ_of_ne hy.1 hy.2, zero_mul]
  rw [tsum_eq_sum hzero, Finset.sum_pair (by omega),
    transProb_rwKernel_succ_add_two, transProb_rwKernel_succ_self]

/-! ### 2. Stationary distribution and exact stationary cost expectation -/

/-- Stationary probability mass function on `ℕ`:
`π(0) = 1 / 4` and `π(k) = (3 / 4) * (1 / 2) ^ k` for `k ≥ 1`. -/
noncomputable def rwStatProb (k : ℕ) : ℝ :=
  if k = 0 then 1 / 4 else (3 / 4) * (1 / 2) ^ k

/-- Definitional expansion of `rwStatProb`. -/
theorem rwStatProb_def (k : ℕ) :
    rwStatProb k = if k = 0 then 1 / 4 else (3 / 4) * (1 / 2) ^ k := rfl

/-- Stationary probability at `0`. -/
@[simp, grind =]
theorem rwStatProb_zero : rwStatProb 0 = 1 / 4 := by
  rw [rwStatProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Stationary probability at `k + 1`. -/
@[simp, grind =]
theorem rwStatProb_succ (k : ℕ) :
    rwStatProb (k + 1) = (3 / 4) * (1 / 2) ^ (k + 1) := by
  rw [rwStatProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]

/-- Strict positivity of `rwStatProb`. -/
theorem rwStatProb_pos (k : ℕ) : 0 < rwStatProb k := by
  rw [rwStatProb_def]
  split_ifs <;> positivity

/-- Nonnegativity of `rwStatProb`. -/
theorem rwStatProb_nonneg (k : ℕ) : 0 ≤ rwStatProb k :=
  (rwStatProb_pos k).le

/-- Summability of `rwStatProb`. -/
theorem summable_rwStatProb : Summable rwStatProb := by
  rw [← summable_nat_add_iff 1]
  have hfun : (fun k : ℕ ↦ rwStatProb (k + 1)) = fun k ↦ (3 / 8 : ℝ) * (1 / 2) ^ k := by
    ext k
    rw [rwStatProb_succ, pow_succ']
    ring
  rw [hfun]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 8)

/-- Total mass of `rwStatProb` equals `1`. -/
theorem tsum_rwStatProb : ∑' k : ℕ, rwStatProb k = 1 := by
  rw [summable_rwStatProb.tsum_eq_zero_add, rwStatProb_zero]
  have hfun : (fun k : ℕ ↦ rwStatProb (k + 1)) = fun k ↦ (3 / 8 : ℝ) * (1 / 2) ^ k := by
    ext k
    rw [rwStatProb_succ, pow_succ']
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Stationary probability measure `rwStatMeasure` on `ℕ`. -/
noncomputable def rwStatMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (rwStatProb k) • Measure.dirac k

/-- Definitional expansion of `rwStatMeasure`. -/
theorem rwStatMeasure_def :
    rwStatMeasure =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (rwStatProb k) • Measure.dirac k := rfl

/-- Singleton measure mass of `rwStatMeasure`. -/
@[simp, grind =]
theorem rwStatMeasure_apply_singleton (k : ℕ) :
    rwStatMeasure {k} = ENNReal.ofReal (rwStatProb k) := by
  rw [rwStatMeasure_def, Measure.sum_apply _ (measurableSet_singleton k)]
  calc ∑' w : ℕ, (ENNReal.ofReal (rwStatProb w) • Measure.dirac w) {k}
      = ∑' w : ℕ, if w = k then ENNReal.ofReal (rwStatProb k) else 0 := by
        refine tsum_congr fun w ↦ ?_
        by_cases hw : w = k
        · subst hw; simp
        · simp [Measure.dirac_apply' _ (measurableSet_singleton k), hw]
    _ = ENNReal.ofReal (rwStatProb k) := tsum_ite_eq k _

/-- Real singleton measure mass `rwStatMeasure.real {k}`. -/
@[simp, grind =]
theorem rwStatMeasure_real_apply_singleton (k : ℕ) :
    rwStatMeasure.real {k} = rwStatProb k := by
  rw [Measure.real_def, rwStatMeasure_apply_singleton,
    ENNReal.toReal_ofReal (rwStatProb_nonneg k)]

/-- `rwStatMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_rwStatMeasure : IsProbabilityMeasure rwStatMeasure := by
  refine ⟨?_⟩
  rw [rwStatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun k : ℕ ↦ (ENNReal.ofReal (rwStatProb k) • Measure.dirac k) Set.univ) =
      fun k ↦ ENNReal.ofReal (rwStatProb k) := by
    ext k
    simp
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg rwStatProb_nonneg summable_rwStatProb,
    tsum_rwStatProb, ENNReal.ofReal_one]

/-- Typeclass instance witnessing that `rwStatMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRwStatMeasure : IsProbabilityMeasure rwStatMeasure :=
  isProbabilityMeasure_rwStatMeasure

/-- Detailed balance equation for `rwStatProb` with respect to `transProb rwKernel`. -/
theorem rwStatProb_balance (y : ℕ) :
    ∑' x : ℕ, rwStatProb x * transProb rwKernel x y = rwStatProb y := by
  cases y with
  | zero =>
    have hzero : ∀ x ∉ Finset.range 2, rwStatProb x * transProb rwKernel x 0 = 0 := by
      intro x hx
      rw [Finset.mem_range, not_lt] at hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      rw [transProb_rwKernel_succ_of_ne (by omega) (by omega), mul_zero]
    rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one, rwStatProb_zero,
      rwStatProb_succ, transProb_rwKernel_zero_of_ne (by decide), transProb_rwKernel_succ_self]
    norm_num
  | succ k =>
    cases k with
    | zero =>
      have hzero : ∀ x ∉ Finset.range 3, rwStatProb x * transProb rwKernel x 1 = 0 := by
        intro x hx
        rw [Finset.mem_range, not_lt] at hx
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
        rw [transProb_rwKernel_succ_of_ne (by omega) (by omega), mul_zero]
      rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        rwStatProb_zero, rwStatProb_succ, rwStatProb_succ,
        transProb_rwKernel_zero_one, transProb_rwKernel_succ_of_ne (by decide) (by decide),
        transProb_rwKernel_succ_self]
      norm_num
    | succ m =>
      have hzero : ∀ x ∉ ({m + 1, m + 3} : Finset ℕ),
          rwStatProb x * transProb rwKernel x (m + 2) = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        cases x with
        | zero => rw [transProb_rwKernel_zero_of_ne (by omega), mul_zero]
        | succ n => rw [transProb_rwKernel_succ_of_ne (by omega) (by omega), mul_zero]
      rw [tsum_eq_sum hzero, Finset.sum_pair (by omega), transProb_rwKernel_succ_add_two,
        transProb_rwKernel_succ_self, rwStatProb_succ m, rwStatProb_succ (m + 2),
        rwStatProb_succ (m + 1)]
      have hp1 : ((1 : ℝ) / 2) ^ (m + 1) = 2 * ((1 : ℝ) / 2) ^ (m + 2) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
      have hp3 : ((1 : ℝ) / 2) ^ (m + 3) = (1 / 2) * ((1 : ℝ) / 2) ^ (m + 2) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
      rw [hp1, hp3]
      ring

/-- `rwStatMeasure` is invariant under `rwKernel`. -/
theorem invariant_rwStatMeasure : rwKernel.Invariant rwStatMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  have hterm (x : ℕ) :
      rwStatMeasure {x} * rwKernel x {y} =
        ENNReal.ofReal (rwStatProb x * transProb rwKernel x y) := by
    rw [rwStatMeasure_apply_singleton, ← ofReal_transProb rwKernel x y,
      ENNReal.ofReal_mul (rwStatProb_nonneg x)]
  simp_rw [hterm]
  have hs : Summable (fun x : ℕ ↦ rwStatProb x * transProb rwKernel x y) := by
    refine summable_of_ne_finset_zero (s := Finset.range (y + 2)) fun x hx ↦ ?_
    rw [Finset.mem_range, not_lt] at hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [transProb_rwKernel_succ_of_ne (by omega) (by omega), mul_zero]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ mul_nonneg (rwStatProb_nonneg x) (transProb_nonneg rwKernel x y)) hs,
    rwStatProb_balance y, rwStatMeasure_apply_singleton]

/-- Uniqueness of the invariant probability measure for `rwKernel`. -/
theorem eq_rwStatMeasure_of_invariant {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : rwKernel.Invariant π) : π = rwStatMeasure :=
  hπ.eq_of_isProbabilityMeasure invariant_rwStatMeasure

private lemma rwStatMeasure_real_mul_rwCost (x : ℕ) :
    rwStatMeasure.real {x} * rwCost x = (3 / 8 : ℝ) * ((x : ℝ) * (1 / 2 : ℝ) ^ x) := by
  rw [rwStatMeasure_real_apply_singleton, rwCost_def]
  cases x with
  | zero => simp
  | succ k =>
    rw [rwStatProb_succ]
    ring

/-- Summability of the stationary cost expectation series
`x ↦ rwStatMeasure.real {x} * rwCost x`. -/
theorem summable_rwStatMeasure_mul_rwCost :
    Summable (fun x : ℕ ↦ rwStatMeasure.real {x} * rwCost x) := by
  simp_rw [rwStatMeasure_real_mul_rwCost]
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (3 / 8)

/-- Exact stationary cost expectation `∑' x, rwStatMeasure.real {x} * rwCost x = 3 / 4`. -/
theorem tsum_rwStatMeasure_mul_rwCost :
    ∑' x : ℕ, rwStatMeasure.real {x} * rwCost x = 3 / 4 := by
  simp_rw [rwStatMeasure_real_mul_rwCost]
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  norm_num

/-! ### 3. Foster–Lyapunov drift, exterior boundary, and admissibility -/

/-- Exact one-step quadratic Lyapunov expectation from `n + 1`. -/
theorem tsum_rwKernel_mul_rwLyap_succ (n : ℕ) :
    ∑' y : ℕ, transProb rwKernel (n + 1) y * rwLyap y =
      ((n + 1 : ℕ) : ℝ) ^ 2 - (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 := by
  rw [tsum_transProb_rwKernel_mul_succ, rwLyap_def, rwLyap_def]
  push_cast
  ring

/-- Quadratic Foster–Lyapunov drift outside the core `K = Set.Iic 300` for cost `rwCost`. -/
theorem rw_drift_quad (x : ℕ) (hx : x ∉ Set.Iic 300) :
    Summable ((Set.Iic 300 : Set ℕ)ᶜ.indicator fun y ↦ transProb rwKernel x y * rwLyap y) ∧
      ∑' y : ℕ, (Set.Iic 300 : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel x y * rwLyap y) y ≤ rwLyap x - rwCost x := by
  have hx301 : 301 ≤ x := by
    simp only [Set.mem_Iic, not_le] at hx
    omega
  refine ⟨summable_indicator_transProb_rwKernel_mul _ x _, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have hle : ∑' y : ℕ, (Set.Iic 300 : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel (n + 1) y * rwLyap y) y ≤
      ∑' y : ℕ, transProb rwKernel (n + 1) y * rwLyap y :=
    (summable_indicator_transProb_rwKernel_mul _ (n + 1) _).tsum_le_tsum
      (fun y ↦ Set.indicator_le_self'
        (fun _ _ ↦ mul_nonneg (transProb_nonneg rwKernel (n + 1) _) (rwLyap_nonneg _)) y)
      (summable_transProb_rwKernel_mul (n + 1) _)
  rw [tsum_rwKernel_mul_rwLyap_succ] at hle
  have hreal : (301 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hx301
  rw [rwLyap_def, rwCost_def]
  linarith

/-- Unit-step Foster–Lyapunov drift outside the core `K = Set.Iic 300`. -/
theorem rw_drift_unit (x : ℕ) (hx : x ∉ Set.Iic 300) :
    Summable ((Set.Iic 300 : Set ℕ)ᶜ.indicator fun y ↦ transProb rwKernel x y * rwLyap y) ∧
      ∑' y : ℕ, (Set.Iic 300 : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel x y * rwLyap y) y ≤ rwLyap x - 1 := by
  have hx301 : 301 ≤ x := by
    simp only [Set.mem_Iic, not_le] at hx
    omega
  have hq := rw_drift_quad x hx
  refine ⟨hq.1, hq.2.trans ?_⟩
  exact sub_le_sub_left (one_le_rwCost (by omega)) _

/-- Exact exterior boundary evaluation on `A = Set.Iic a` (`1 ≤ a`) for `rwLyap`. -/
theorem rw_exterior_boundary (a : ℕ) (ha : 1 ≤ a) (x : ℕ) (hx : x ∈ Set.Iic a) :
    Summable ((Set.Iic a : Set ℕ)ᶜ.indicator fun y ↦ transProb rwKernel x y * rwLyap y) ∧
      ∑' y : ℕ, (Set.Iic a : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel x y * rwLyap y) y = rwExt a x := by
  refine ⟨summable_indicator_transProb_rwKernel_mul _ x _, ?_⟩
  have hxa : x ≤ a := hx
  by_cases hxa_eq : x = a
  · subst hxa_eq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [rwExt_self, tsum_eq_single (m + 2)]
    · have hmem : m + 2 ∈ (Set.Iic (m + 1) : Set ℕ)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
        omega
      rw [Set.indicator_of_mem hmem, transProb_rwKernel_succ_add_two, rwLyap_def]
      push_cast
      ring
    · intro y hy
      by_cases hyc : y ∈ (Set.Iic (m + 1) : Set ℕ)ᶜ
      · have hgt : m + 2 < y := by
          simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hyc
          omega
        rw [Set.indicator_of_mem hyc, transProb_rwKernel_of_succ_lt hgt, zero_mul]
      · rw [Set.indicator_of_notMem hyc]
  · rw [rwExt_of_ne hxa_eq, tsum_congr (fun y ↦ ?_), tsum_zero]
    by_cases hyc : y ∈ (Set.Iic a : Set ℕ)ᶜ
    · have hgt : x + 1 < y := by
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hyc
        omega
      rw [Set.indicator_of_mem hyc, transProb_rwKernel_of_succ_lt hgt, zero_mul]
    · rw [Set.indicator_of_notMem hyc]

/-- Full Lyapunov admissibility of the random walk on `A = Set.Iic a` (`300 ≤ a`) with core
`K = Set.Iic 300`, cost `rwCost`, Lyapunov function `rwLyap`, and exterior bound `rwExt a`. -/
theorem rw_isLyapunovAdmissible (a : ℕ) (ha : 300 ≤ a) :
    IsLyapunovAdmissible rwKernel 0 (Set.Iic a) (Set.Iic 300)
      rwCost rwLyap rwLyap (rwExt a) (rwExt a) :=
  IsLyapunovAdmissible.same_lyapunov_of_one_le
    (Set.finite_Iic a) (Set.finite_Iic 300)
    (Set.mem_Iic.mpr (Nat.zero_le 300)) (Set.Iic_subset_Iic.mpr ha)
    rwCost_nonneg
    (fun _ hx ↦ one_le_rwCost (by simp only [Set.mem_Iic, not_le] at hx; omega))
    rwLyap_nonneg (rwExt_nonneg a)
    (fun x hx ↦ (rw_drift_quad x hx).1)
    (fun x hx ↦ (rw_drift_quad x hx).2)
    (fun x hx ↦ (rw_exterior_boundary a (by omega) x hx).1)
    (fun x hx ↦ (rw_exterior_boundary a (by omega) x hx).2.le)

/-- Concrete Lyapunov admissibility at truncation cutoff `a = 1000`. -/
theorem rw_isLyapunovAdmissible_1000 :
    IsLyapunovAdmissible rwKernel 0 (Set.Iic 1000) (Set.Iic 300)
      rwCost rwLyap rwLyap (rwExt 1000) (rwExt 1000) :=
  rw_isLyapunovAdmissible 1000 (by decide)

/-! ### 4. `Set.Iio` truncation-set boundary counterexample -/

/-- Exact exterior exit sum at `a - 1` when `A = Set.Iio a` (`2 ≤ a`). -/
theorem rw_setIio_ext_boundary_pred (a : ℕ) (ha : 2 ≤ a) :
    ∑' y : ℕ, (Set.Iio a : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel (a - 1) y * rwLyap y) y =
      ((a : ℝ) ^ 2) / 3 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a - 1 ≠ 0)
  have ha_eq : a = m + 2 := by omega
  rw [hm, tsum_eq_single a]
  · have hmem : a ∈ (Set.Iio a : Set ℕ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt]
      exact le_rfl
    rw [Set.indicator_of_mem hmem, ha_eq, transProb_rwKernel_succ_add_two, rwLyap_def]
    ring
  · intro y hy
    by_cases hyc : y ∈ (Set.Iio a : Set ℕ)ᶜ
    · have hgt : m + 2 < y := by
        simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt] at hyc
        omega
      rw [Set.indicator_of_mem hyc, transProb_rwKernel_of_succ_lt hgt, zero_mul]
    · rw [Set.indicator_of_notMem hyc]

/-- Boundary violation on `Set.Iio a` (`2 ≤ a`): `a - 1 ∈ Set.Iio a` has strictly positive
exterior exit weight while `rwExt a (a - 1) = 0`. -/
theorem rw_setIio_ext_counterexample (a : ℕ) (ha : 2 ≤ a) :
    a - 1 ∈ Set.Iio a ∧
      0 < ∑' y : ℕ, (Set.Iio a : Set ℕ)ᶜ.indicator
        (fun y ↦ transProb rwKernel (a - 1) y * rwLyap y) y ∧
      rwExt a (a - 1) = 0 := by
  refine ⟨by simp only [Set.mem_Iio]; omega, ?_, rwExt_of_ne (by omega)⟩
  rw [rw_setIio_ext_boundary_pred a ha]
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  positivity

/-- Choosing `A = Set.Iio a` never satisfies `IsLyapunovAdmissible` with `rwExt a`. -/
theorem rw_setIio_not_isLyapunovAdmissible (a : ℕ) :
    ¬ IsLyapunovAdmissible rwKernel 0 (Set.Iio a) (Set.Iic 300)
      rwCost rwLyap rwLyap (rwExt a) (rwExt a) := by
  intro hadm
  by_cases ha : 2 ≤ a
  · obtain ⟨hmem, hpos, hext⟩ := rw_setIio_ext_counterexample a ha
    have hle := hadm.ext₁ (a - 1) hmem
    linarith
  · have hmem : 300 ∈ Set.Iio a := hadm.core_subset (Set.mem_Iic.mpr le_rfl)
    simp only [Set.mem_Iio] at hmem
    omega

end Papers.arxiv_2505_03157
