module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2505_15362.Defs
public import Papers.arxiv_2505_15362.HighDimRecurrences
public import Papers.arxiv_2505_15362.ModZeroOne
public import Papers.arxiv_2505_15362.ModTwo

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Blocking Sets for Families of Partitions: Main Results

This module combines the residue-class analyses for `d = 3`, the higher-dimensional recurrences,
and the recursive `γ_d` bounds to prove the main theorems from Guillermo Gamboa Quintero and Ida
Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_15362.minBlockingSize_three_eq_ceil`,
  `Papers.arxiv_2505_15362.minBlockingSize_three`, and
  `Papers.arxiv_2505_15362.minBlockingSize_three_le_sq_div_three`: exact formula
  `φ_3(n) = ⌈n(n - 2) / 3⌉ = (n * (n - 2) + 2) / 3` for all `n : ℕ`, together with the base
  quadratic bound `φ_3(n) ≤ n ^ 2 / 3`.
* `Papers.arxiv_2505_15362.minBlockingSize_le_gammaConst_mul_pow_add` and
  `Papers.arxiv_2505_15362.asymptotic_upper_bound_minBlockingSize_gammaConst`: for every
  `d ≥ 1`, there exists `β ≥ 0` (with `β = 0` for `1 ≤ d ≤ 3`) such that
  `φ_d(n) ≤ γ_d * n ^ (d - 1) + β * n ^ (d - 2)` for all `n : ℕ`, yielding
  `φ_d(n) ≤ γ_d * n ^ (d - 1) + o(n ^ (d - 1))`.
* `Papers.arxiv_2505_15362.minBlockingSize_asymptotic_bounds`: for all `d ≥ 3` (in particular
  `d > 3`), `2 / d! * n ^ (d - 1) - o(n ^ (d - 1)) ≤ φ_d(n) ≤ 0.86 / (d - 1)! * n ^ (d - 1) +
  o(n ^ (d - 1))`.
* `Papers.arxiv_2505_15362.minBlockingSize_eventually_lt_pred_choose` and
  `Papers.arxiv_2505_15362.exists_pos_order_of_magnitude_bounds`: strict asymptotic improvement
  over the trivial `(n - 1).choose (d - 1)` bound (`d ≥ 3`) and explicit `Θ(n ^ (d - 1))`
  two-sided bounds valid for all `d ≥ 1` and `n ≥ d`.
* `Papers.arxiv_2505_15362.ExistsAsymptoticConstant`: `Prop` formalization of Open Problem 2
  (whether `φ_d(n) / n ^ (d - 1)` converges as `n → ∞`), proved for `d = 1, 2, 3`, together with
  non-vacuity witnesses and a counterexample to the line-278 typo `⌈n(n - 1) / 3⌉`.

## Source correspondence

* Abstract and Section 1 (`Spanning_Turan_250721.tex`, lines 39–42 and `\label{thm:main3}`,
  lines 86–94): `minBlockingSize_three_eq_ceil`, `minBlockingSize_three` (Theorem 1), and
  `minBlockingSize_asymptotic_bounds` (Theorem 2).
* Section 5 (`\label{sec:ubhighd}`, lines 287–324 and 346):
  `minBlockingSize_le_gammaConst_mul_pow_add_with_zero_base`,
  `minBlockingSize_le_gammaConst_mul_pow_add` (Theorem 5), `gammaConst_lt_inv_factorial`, and
  `minBlockingSize_eventually_lt_pred_choose` (line 346).
* Section 11 (lines 667–675): `exists_pos_order_of_magnitude_bounds` (line 667) and
  `ExistsAsymptoticConstant` (Problem 2, line 673), with resolved limits
  `existsAsymptoticConstant_one`, `existsAsymptoticConstant_two`, and
  `existsAsymptoticConstant_three`.

## Formalization Notes

* Line 278 of `Spanning_Turan_250721.tex` (`arXiv:2505.15362`) writes
  `φ_3(n) = ⌈n(n - 1) / 3⌉` in place of `⌈n(n - 2) / 3⌉`, which fails at `n = 3` where
  `φ_3(3) = 1 ≠ 2 = ⌈3 * (3 - 1) / 3⌉` (`minBlockingSize_three_formula_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Exact formula for `d = 3` (Theorem 1) -/

section ExactThree

/-- Exact ceiling formula for `3`-blocking sets: `(φ_3(n) : ℤ) = ⌈n(n - 2) / 3⌉` for every
`n : ℕ`. -/
theorem minBlockingSize_three_eq_ceil (n : ℕ) :
    (minBlockingSize 3 n : ℤ) = ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · exact minBlockingSize_three_eq_ceil_of_mod_eq_zero h0
  · exact minBlockingSize_three_eq_ceil_of_mod_eq_one h1
  · exact minBlockingSize_three_eq_ceil_of_mod_eq_two h2

/-- Exact natural-number formula `φ_3(n) = (n * (n - 2) + 2) / 3` for every `n : ℕ`. -/
theorem minBlockingSize_three (n : ℕ) :
    minBlockingSize 3 n = (n * (n - 2) + 2) / 3 := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · exact minBlockingSize_three_of_mod_eq_zero h0
  · exact minBlockingSize_three_of_mod_eq_one h1
  · exact minBlockingSize_three_of_mod_eq_two h2

/-- Lower real bound `n * (n - 2) / 3 ≤ φ_3(n)` for every `n : ℕ`. -/
theorem minBlockingSize_three_ge_div_three (n : ℕ) :
    ((n : ℝ) * ((n : ℝ) - 2)) / 3 ≤ (minBlockingSize 3 n : ℝ) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · simp
  · norm_num [minBlockingSize_eq_zero_of_lt (by decide : 1 < 3)]
  · have hnat : n * (n - 2) ≤ 3 * minBlockingSize 3 n := three_mul_minBlockingSize_three_ge n
    have hreal : ((n * (n - 2) : ℕ) : ℝ) ≤ ((3 * minBlockingSize 3 n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn2, Nat.cast_ofNat] at hreal
    norm_num at hreal
    linarith

/-- Quadratic upper bound `φ_3(n) ≤ n ^ 2 / 3` valid for every `n : ℕ`, serving as the `d = 3`
base case (`β_3 = 0`) of the general higher-dimensional bound. -/
theorem minBlockingSize_three_le_sq_div_three (n : ℕ) :
    (minBlockingSize 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 3 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · simp
  · norm_num [minBlockingSize_eq_zero_of_lt (by decide : 1 < 3)]
  · have hnat : 3 * minBlockingSize 3 n ≤ n * (n - 2) + 2 := by
      rw [minBlockingSize_three]
      exact Nat.mul_div_le (n * (n - 2) + 2) 3
    have hnat_sq : n * (n - 2) + 2 ≤ n * n := by
      have h1 : n * (n - 2) + 2 * n = n * n := by
        calc
          n * (n - 2) + 2 * n = n * ((n - 2) + 2) := by ring
          _ = n * n := by rw [Nat.sub_add_cancel hn2]
      omega
    have hreal : (3 : ℝ) * (minBlockingSize 3 n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : ((3 * minBlockingSize 3 n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        exact_mod_cast hnat.trans hnat_sq
      push_cast at hle
      linarith
    linarith

/-- Comparison of the exact `d = 3` minimum with the star bound: for all `1 ≤ n`,
`φ_3(n) ≤ (n - 1).choose 2`. -/
theorem minBlockingSize_three_le_pred_choose_two {n : ℕ} (hn : 1 ≤ n) :
    minBlockingSize 3 n ≤ (n - 1).choose 2 :=
  minBlockingSize_le_pred_choose (by decide : 1 ≤ 3) hn

end ExactThree

/-! ### Higher-dimensional `γ_d` upper bound (Theorem 5) and asymptotic theorem (Theorem 2) -/

section HigherDimBounds

private lemma choose_cast_le_pow_div_factorial (k i : ℕ) :
    (k.choose i : ℝ) ≤ (k : ℝ) ^ i / (i.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  rw [le_div_iff₀ hfac_pos]
  have hnat : k.choose i * i.factorial ≤ k ^ i := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k i
  exact_mod_cast hnat

private lemma step_bound_gammaConst {d : ℕ} (hd : 4 ≤ d) {β : ℕ → ℝ}
    (hβ_nonneg : ∀ m, 1 ≤ m → m < d → 0 ≤ β m)
    (hβ_one : β 1 = 0)
    (hβ_bound : ∀ m, 1 ≤ m → m < d → ∀ n : ℕ,
      (minBlockingSize m n : ℝ) ≤ gammaConst m * (n : ℝ) ^ (m - 1) + β m * (n : ℝ) ^ (m - 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
      (minBlockingSize d n : ℝ) ≤
        (minBlockingSize d (n / 2) : ℝ) +
          ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
          c * (n : ℝ) ^ (d - 2) := by
  let c : ℝ := (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) +
    gammaConst (d - 1) + β (d - 1)
  have hc_nonneg : 0 ≤ c := by
    refine add_nonneg (add_nonneg ?_ (gammaConst_nonneg (d - 1)))
      (hβ_nonneg (d - 1) (by omega) (by omega))
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hid : i < d := (Finset.mem_Ico.1 hi).2
    exact div_nonneg (hβ_nonneg (d - i) (by omega) (by omega)) (by positivity)
  refine ⟨c, hc_nonneg, fun n hn ↦ ?_⟩
  let k : ℕ := n / 2
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have h2k : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n 2
    push_cast at h2k
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrec1 : (minBlockingSize d n : ℝ) ≤
      (minBlockingSize d (2 * k) : ℝ) + (minBlockingSize (d - 1) (n - 1) : ℝ) := by
    exact_mod_cast minBlockingSize_le_two_mul_div_two_add (by omega : 1 ≤ d) n
  have hrec2 : (minBlockingSize d (2 * k) : ℝ) ≤
      (minBlockingSize d k : ℝ) +
        ∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ) := by
    exact_mod_cast minBlockingSize_two_mul (by omega : 1 ≤ d) k
  have hsum_bound :
      (∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ)) ≤
        ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
          (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (n : ℝ) ^ (d - 2) := by
    have hterm :
        ∀ i ∈ Finset.Ico 1 d,
          (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ) ≤
            (gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) +
              (β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hid : i < d := (Finset.mem_Ico.1 hi).2
      have hch := choose_cast_le_pow_div_factorial k i
      have hih := hβ_bound (d - i) (by omega) (by omega) k
      have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      have hprod_le :
          (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ) ≤
            ((k : ℝ) ^ i / (i.factorial : ℝ)) *
              (gammaConst (d - i) * (k : ℝ) ^ (d - i - 1) +
                β (d - i) * (k : ℝ) ^ (d - i - 2)) := by
        exact mul_le_mul hch hih (Nat.cast_nonneg _) (by positivity)
      have hexp1 : (k : ℝ) ^ i * (k : ℝ) ^ (d - i - 1) = (k : ℝ) ^ (d - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hrhs1 :
          ((k : ℝ) ^ i / (i.factorial : ℝ)) * (gammaConst (d - i) * (k : ℝ) ^ (d - i - 1)) =
            (gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) := by
        calc
          ((k : ℝ) ^ i / (i.factorial : ℝ)) * (gammaConst (d - i) * (k : ℝ) ^ (d - i - 1))
            = (gammaConst (d - i) / (i.factorial : ℝ)) * ((k : ℝ) ^ i * (k : ℝ) ^ (d - i - 1)) := by
              ring
          _ = (gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) := by rw [hexp1]
      have hrhs2 :
          ((k : ℝ) ^ i / (i.factorial : ℝ)) * (β (d - i) * (k : ℝ) ^ (d - i - 2)) =
            (β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by
        by_cases hid1 : i = d - 1
        · have hdi : d - i = 1 := by omega
          simp [hdi, hβ_one]
        · have hexp2 : (k : ℝ) ^ i * (k : ℝ) ^ (d - i - 2) = (k : ℝ) ^ (d - 2) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            ((k : ℝ) ^ i / (i.factorial : ℝ)) * (β (d - i) * (k : ℝ) ^ (d - i - 2))
              = (β (d - i) / (i.factorial : ℝ)) * ((k : ℝ) ^ i * (k : ℝ) ^ (d - i - 2)) := by
                ring
            _ = (β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by rw [hexp2]
      calc
        (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ)
          ≤ ((k : ℝ) ^ i / (i.factorial : ℝ)) *
              (gammaConst (d - i) * (k : ℝ) ^ (d - i - 1) +
                β (d - i) * (k : ℝ) ^ (d - i - 2)) := hprod_le
        _ = ((k : ℝ) ^ i / (i.factorial : ℝ)) * (gammaConst (d - i) * (k : ℝ) ^ (d - i - 1)) +
              ((k : ℝ) ^ i / (i.factorial : ℝ)) * (β (d - i) * (k : ℝ) ^ (d - i - 2)) := by
            ring
        _ = (gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) +
              (β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by
            rw [hrhs1, hrhs2]
    have hsum1 :
        (∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ)) ≤
          (∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) +
            (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by
      calc
        (∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ))
          ≤ ∑ i ∈ Finset.Ico 1 d,
              ((gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) +
                (β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2)) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 1) +
              (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    have hk_pow1 : (k : ℝ) ^ (d - 1) ≤ ((n : ℝ) / 2) ^ (d - 1) := pow_le_pow_left₀ hk0 hk_le _
    have hk_pow2 : (k : ℝ) ^ (d - 2) ≤ (n : ℝ) ^ (d - 2) :=
      pow_le_pow_left₀ hk0 (by linarith) _
    have hcoeff1 :
        0 ≤ ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d := by
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      exact mul_nonneg (sub_nonneg.2 hpow.le) (gammaConst_nonneg d)
    have hcoeff2 : 0 ≤ ∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hid : i < d := (Finset.mem_Ico.1 hi).2
      exact div_nonneg (hβ_nonneg (d - i) (by omega) (by omega)) (by positivity)
    rw [← two_pow_sub_one_mul_gammaConst hd] at hsum1
    calc
      (∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ))
        ≤ ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * (k : ℝ) ^ (d - 1) +
            (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (k : ℝ) ^ (d - 2) := hsum1
      _ ≤ ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
            (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (n : ℝ) ^ (d - 2) := by
          gcongr
  have hpred_bound :
      (minBlockingSize (d - 1) (n - 1) : ℝ) ≤
        (gammaConst (d - 1) + β (d - 1)) * (n : ℝ) ^ (d - 2) := by
    have hih := hβ_bound (d - 1) (by omega) (by omega) (n - 1)
    rw [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega] at hih
    have hn_sub0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn_sub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n 1
    have hpow2 : ((n - 1 : ℕ) : ℝ) ^ (d - 2) ≤ (n : ℝ) ^ (d - 2) :=
      pow_le_pow_left₀ hn_sub0 hn_sub_le _
    have hpow3 : ((n - 1 : ℕ) : ℝ) ^ (d - 3) ≤ (n : ℝ) ^ (d - 2) :=
      (pow_le_pow_left₀ hn_sub0 hn_sub_le _).trans (pow_le_pow_right₀ hn1 (by omega))
    have hg0 : 0 ≤ gammaConst (d - 1) := gammaConst_nonneg (d - 1)
    have hb0 : 0 ≤ β (d - 1) := hβ_nonneg (d - 1) (by omega) (by omega)
    calc
      (minBlockingSize (d - 1) (n - 1) : ℝ)
        ≤ gammaConst (d - 1) * ((n - 1 : ℕ) : ℝ) ^ (d - 2) +
            β (d - 1) * ((n - 1 : ℕ) : ℝ) ^ (d - 3) := hih
      _ ≤ gammaConst (d - 1) * (n : ℝ) ^ (d - 2) + β (d - 1) * (n : ℝ) ^ (d - 2) := by
          gcongr
      _ = (gammaConst (d - 1) + β (d - 1)) * (n : ℝ) ^ (d - 2) := by ring
  calc
    (minBlockingSize d n : ℝ)
      ≤ (minBlockingSize d (2 * k) : ℝ) + (minBlockingSize (d - 1) (n - 1) : ℝ) := hrec1
    _ ≤ ((minBlockingSize d k : ℝ) +
          ∑ i ∈ Finset.Ico 1 d, (k.choose i : ℝ) * (minBlockingSize (d - i) k : ℝ)) +
          (minBlockingSize (d - 1) (n - 1) : ℝ) := by gcongr
    _ ≤ (minBlockingSize d k : ℝ) +
          (((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
            (∑ i ∈ Finset.Ico 1 d, β (d - i) / (i.factorial : ℝ)) * (n : ℝ) ^ (d - 2)) +
          (gammaConst (d - 1) + β (d - 1)) * (n : ℝ) ^ (d - 2) := by gcongr
    _ = (minBlockingSize d k : ℝ) +
          ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
          c * (n : ℝ) ^ (d - 2) := by
        dsimp only [c]
        ring

/-- Strong version of the `γ_d` upper bound: for every `d ≥ 1`, there exists `β ≥ 0` (with
`β = 0` when `1 ≤ d ≤ 3`) such that `φ_d(n) ≤ γ_d * n ^ (d - 1) + β * n ^ (d - 2)` for all
`n : ℕ`. -/
theorem minBlockingSize_le_gammaConst_mul_pow_add_with_zero_base {d : ℕ} (hd : 1 ≤ d) :
    ∃ β : ℝ, 0 ≤ β ∧ (d ≤ 3 → β = 0) ∧
      ∀ n : ℕ, (minBlockingSize d n : ℝ) ≤
        gammaConst d * (n : ℝ) ^ (d - 1) + β * (n : ℝ) ^ (d - 2) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d 4 with hd4 | hd4
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
      · refine ⟨0, le_refl 0, fun _ ↦ rfl, fun n ↦ ?_⟩
        simp only [gammaConst_one, Nat.sub_self, pow_zero, mul_one, zero_mul, add_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [minBlockingSize_one hn]
      · refine ⟨0, le_refl 0, fun _ ↦ rfl, fun n ↦ ?_⟩
        simp only [gammaConst_two, Nat.reduceSub, pow_one, one_mul, Nat.sub_self, pow_zero,
          zero_mul, add_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [minBlockingSize_two hn]
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          exact hle
      · refine ⟨0, le_refl 0, fun _ ↦ rfl, fun n ↦ ?_⟩
        simp only [gammaConst_three, Nat.reduceSub, zero_mul, add_zero]
        calc
          (minBlockingSize 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 3 := minBlockingSize_three_le_sq_div_three n
          _ = (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by ring
    · have ih_ex : ∀ m : ℕ, 1 ≤ m → m < d →
          ∃ β : ℝ, 0 ≤ β ∧ (m ≤ 3 → β = 0) ∧
            ∀ n : ℕ, (minBlockingSize m n : ℝ) ≤
              gammaConst m * (n : ℝ) ^ (m - 1) + β * (n : ℝ) ^ (m - 2) :=
        fun m hm1 hmd ↦ ih m hmd hm1
      let β_fn : ℕ → ℝ := fun m ↦
        if h : 1 ≤ m ∧ m < d then (ih_ex m h.1 h.2).choose else 0
      have hβ_nonneg : ∀ m, 1 ≤ m → m < d → 0 ≤ β_fn m := by
        intro m hm1 hmd
        simp only [β_fn, hm1, hmd, and_self, ↓reduceDIte]
        exact (ih_ex m hm1 hmd).choose_spec.1
      have hβ_one : β_fn 1 = 0 := by
        simp only [β_fn, le_refl 1, (by omega : 1 < d), and_self, ↓reduceDIte]
        exact (ih_ex 1 (le_refl 1) (by omega)).choose_spec.2.1 (by omega)
      have hβ_bound : ∀ m, 1 ≤ m → m < d → ∀ n : ℕ,
          (minBlockingSize m n : ℝ) ≤
            gammaConst m * (n : ℝ) ^ (m - 1) + β_fn m * (n : ℝ) ^ (m - 2) := by
        intro m hm1 hmd n
        simp only [β_fn, hm1, hmd, and_self, ↓reduceDIte]
        exact (ih_ex m hm1 hmd).choose_spec.2.2 n
      obtain ⟨c, hc0, hstep⟩ := step_bound_gammaConst hd4 hβ_nonneg hβ_one hβ_bound
      have hpow2_gt : (1 : ℝ) < (2 : ℝ) ^ (d - 2) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 2) - 1 := sub_pos.2 hpow2_gt
      let βd : ℝ := ((2 : ℝ) ^ (d - 2) / ((2 : ℝ) ^ (d - 2) - 1)) * c
      have hβd0 : 0 ≤ βd := mul_nonneg (div_nonneg (by positivity) hden_pos.le) hc0
      have hβd_id : βd / (2 : ℝ) ^ (d - 2) + c = βd := by
        dsimp only [βd]
        have h2pow_ne : (2 : ℝ) ^ (d - 2) ≠ 0 := by positivity
        field_simp [h2pow_ne, hden_pos.ne']
        ring
      refine ⟨βd, hβd0, fun hle3 ↦ absurd hle3 (by omega), fun n ↦ ?_⟩
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Nat.cast_zero, zero_pow (by omega : d - 1 ≠ 0),
            zero_pow (by omega : d - 2 ≠ 0), minBlockingSize_eq_zero_of_lt (by omega : 0 < d),
            mul_zero, add_zero, le_refl]
        · have hk_lt : n / 2 < n := Nat.div_lt_self hn (by decide : 1 < 2)
          have hrec := hstep n hn
          have hIH := ihn (n / 2) hk_lt
          have hk0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hk_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            have h2k : ((2 * (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast Nat.mul_div_le n 2
            push_cast at h2k
            linarith
          have hg0 : 0 ≤ gammaConst d := gammaConst_nonneg d
          have hIH' :
              (minBlockingSize d (n / 2) : ℝ) ≤
                gammaConst d * ((n : ℝ) / 2) ^ (d - 1) + βd * ((n : ℝ) / 2) ^ (d - 2) := by
            calc
              (minBlockingSize d (n / 2) : ℝ)
                ≤ gammaConst d * ((n / 2 : ℕ) : ℝ) ^ (d - 1) +
                    βd * ((n / 2 : ℕ) : ℝ) ^ (d - 2) := hIH
              _ ≤ gammaConst d * ((n : ℝ) / 2) ^ (d - 1) + βd * ((n : ℝ) / 2) ^ (d - 2) := by
                  gcongr
          calc
            (minBlockingSize d n : ℝ)
              ≤ (minBlockingSize d (n / 2) : ℝ) +
                  ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
                  c * (n : ℝ) ^ (d - 2) := hrec
            _ ≤ (gammaConst d * ((n : ℝ) / 2) ^ (d - 1) + βd * ((n : ℝ) / 2) ^ (d - 2)) +
                  ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d * ((n : ℝ) / 2) ^ (d - 1) +
                  c * (n : ℝ) ^ (d - 2) := by gcongr
            _ = gammaConst d * (n : ℝ) ^ (d - 1) +
                  (βd / (2 : ℝ) ^ (d - 2) + c) * (n : ℝ) ^ (d - 2) := by
                rw [div_pow, div_pow]
                have h2p1 : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
                have h2p2 : (2 : ℝ) ^ (d - 2) ≠ 0 := by positivity
                field_simp [h2p1, h2p2]
                ring
            _ = gammaConst d * (n : ℝ) ^ (d - 1) + βd * (n : ℝ) ^ (d - 2) := by
                rw [hβd_id]

/-- General `γ_d` upper bound: for every `d ≥ 1`, there exists a constant `β ≥ 0` such that
`φ_d(n) ≤ γ_d * n ^ (d - 1) + β * n ^ (d - 2)` for all `n : ℕ`. -/
theorem minBlockingSize_le_gammaConst_mul_pow_add {d : ℕ} (hd : 1 ≤ d) :
    ∃ β : ℝ, 0 ≤ β ∧
      ∀ n : ℕ, (minBlockingSize d n : ℝ) ≤
        gammaConst d * (n : ℝ) ^ (d - 1) + β * (n : ℝ) ^ (d - 2) :=
  let ⟨β, hβ0, _, hbound⟩ := minBlockingSize_le_gammaConst_mul_pow_add_with_zero_base hd
  ⟨β, hβ0, hbound⟩

private lemma isLittleO_const_mul_pow_of_lt (β : ℝ) {k m : ℕ} (hkm : k < m) :
    (fun n : ℕ ↦ β * (n : ℝ) ^ k) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℕ := max 1 (⌈|β| / ε⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ceil : ⌈|β| / ε⌉₊ ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hx0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one hx1
  have hβ_le : |β| ≤ ε * (n : ℝ) := by
    have hdiv : |β| / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil)
    rwa [div_le_iff₀ hε, mul_comm] at hdiv
  have hpow_le : (n : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ m :=
    pow_le_pow_right₀ hx1 (Nat.succ_le_of_lt hkm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 k),
    abs_of_nonneg (pow_nonneg hx0 m)]
  calc
    |β| * (n : ℝ) ^ k ≤ (ε * (n : ℝ)) * (n : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
    _ ≤ ε * (n : ℝ) ^ m := by gcongr

/-- Asymptotic `γ_d` upper bound: for every `d ≥ 1`,
`φ_d(n) ≤ γ_d * n ^ (d - 1) + o(n ^ (d - 1))` as `n → ∞`. -/
theorem asymptotic_upper_bound_minBlockingSize_gammaConst {d : ℕ} (hd : 1 ≤ d) :
    ∃ g : ℕ → ℝ,
      g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) ∧
        ∀ n : ℕ, (minBlockingSize d n : ℝ) ≤ gammaConst d * (n : ℝ) ^ (d - 1) + g n := by
  obtain ⟨β, _, hβ_zero, hbound⟩ := minBlockingSize_le_gammaConst_mul_pow_add_with_zero_base hd
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨fun _ ↦ 0, ?_, fun n ↦ ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro ε hε
      exact Filter.Eventually.of_forall fun n ↦ by simp [hε.le]
    · simpa [hβ_zero (by decide : 1 ≤ 3)] using hbound n
  · exact ⟨fun n ↦ β * (n : ℝ) ^ (d - 2), isLittleO_const_mul_pow_of_lt β (by omega), hbound⟩

/-- Two-sided asymptotic bounds for higher dimensions: for every `d ≥ 3` (in particular for
`d > 3`),
`(2 / d!) * n ^ (d - 1) - o(n ^ (d - 1)) ≤ φ_d(n)` and
`φ_d(n) ≤ (0.86 / (d - 1)!) * n ^ (d - 1) + o(n ^ (d - 1))`. -/
theorem minBlockingSize_asymptotic_bounds {d : ℕ} (hd : 3 ≤ d) :
    ∃ f g : ℕ → ℝ,
      f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) ∧
        g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) ∧
        ∀ n : ℕ,
          (2 : ℝ) / (d.factorial : ℝ) * (n : ℝ) ^ (d - 1) - f n ≤ (minBlockingSize d n : ℝ) ∧
            (minBlockingSize d n : ℝ) ≤
              (0.86 : ℝ) / ((d - 1).factorial : ℝ) * (n : ℝ) ^ (d - 1) + g n := by
  obtain ⟨f, hf_o, hf_bound⟩ := asymptotic_lower_bound_minBlockingSize hd
  obtain ⟨g, hg_o, hg_bound⟩ := asymptotic_upper_bound_minBlockingSize_gammaConst (by omega : 1 ≤ d)
  have hγ : gammaConst d ≤ (0.86 : ℝ) / ((d - 1).factorial : ℝ) :=
    (gammaConst_lt_point86_div_factorial hd).le
  refine ⟨f, g, hf_o, hg_o, fun n ↦ ⟨?_, ?_⟩⟩
  · have h := hf_bound n
    ring_nf at h ⊢
    exact h
  · have hpow0 : (0 : ℝ) ≤ (n : ℝ) ^ (d - 1) := pow_nonneg (Nat.cast_nonneg n) _
    calc
      (minBlockingSize d n : ℝ) ≤ gammaConst d * (n : ℝ) ^ (d - 1) + g n := hg_bound n
      _ ≤ (0.86 : ℝ) / ((d - 1).factorial : ℝ) * (n : ℝ) ^ (d - 1) + g n := by gcongr

/-- Strict improvement of `γ_d` over the trivial star constant `1 / (d - 1)!` for all `d ≥ 3`. -/
theorem gammaConst_lt_inv_factorial {d : ℕ} (hd : 3 ≤ d) :
    gammaConst d < 1 / ((d - 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d - 1)
  have hdiv : (0.86 : ℝ) / ((d - 1).factorial : ℝ) < 1 / ((d - 1).factorial : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hfac_pos
  exact (gammaConst_lt_point86_div_factorial hd).trans hdiv

/-- Asymptotic strict superiority over the star / one-step-further construction of size
`(n - 1).choose (d - 1)`: for every `d ≥ 3`, `φ_d(n) < (n - 1).choose (d - 1)` for all
sufficiently large `n`. -/
theorem minBlockingSize_eventually_lt_pred_choose {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (minBlockingSize d n : ℝ) < (((n - 1).choose (d - 1) : ℕ) : ℝ) := by
  obtain ⟨β, _, hbound⟩ := minBlockingSize_le_gammaConst_mul_pow_add (by omega : 1 ≤ d)
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d - 1)
  have htend_sub :
      Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (d : ℝ) / (n : ℝ)) ^ (d - 1)) Filter.atTop
        (nhds 1) := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (d : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (d : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 - 0)) := tendsto_const_nhds.sub hzero
    simpa using hsub.pow (d - 1)
  have hev_pow : ∀ᶠ n : ℕ in Filter.atTop,
      0.9 < ((1 : ℝ) - (d : ℝ) / (n : ℝ)) ^ (d - 1) :=
    htend_sub.eventually (Ioi_mem_nhds (by norm_num))
  have hev_beta : ∀ᶠ n : ℕ in Filter.atTop,
      β / (n : ℝ) < (0.04 : ℝ) / ((d - 1).factorial : ℝ) := by
    have htend_beta : Filter.Tendsto (fun n : ℕ ↦ β / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact htend_beta.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev_pow, hev_beta, Filter.eventually_ge_atTop d] with n hpow hbeta hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsub_lb :
      ((n : ℝ) - (d : ℝ)) ^ (d - 1) ≤
        (((n - 1).choose (d - 1) : ℕ) : ℝ) * ((d - 1).factorial : ℝ) := by
    have hnat_lb_aux : ∀ m ≤ d - 1, (n - d) ^ m ≤ (n - 1).descFactorial m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hdm : n - d ≤ (n - 1) - m := by omega
        calc
          (n - d) ^ (m + 1) = (n - d) ^ m * (n - d) := pow_succ _ m
          _ ≤ (n - 1).descFactorial m * ((n - 1) - m) :=
              Nat.mul_le_mul (ihm (by omega)) hdm
          _ = ((n - 1) - m) * (n - 1).descFactorial m := mul_comm _ _
          _ = (n - 1).descFactorial (m + 1) := (Nat.descFactorial_succ _ _).symm
    have hnat_lb : (n - d) ^ (d - 1) ≤ (n - 1).descFactorial (d - 1) := hnat_lb_aux (d - 1) le_rfl
    have hnat_eq : (n - 1).descFactorial (d - 1) = (d - 1).factorial * (n - 1).choose (d - 1) :=
      Nat.descFactorial_eq_factorial_mul_choose (n - 1) (d - 1)
    have hcast : (((n - d : ℕ) : ℝ) ^ (d - 1)) ≤
        (((n - 1).choose (d - 1) : ℕ) : ℝ) * ((d - 1).factorial : ℝ) := by
      have hle := hnat_lb.trans_eq hnat_eq
      have hreal : ((n - d : ℕ) : ℝ) ^ (d - 1) ≤
          ((d - 1).factorial : ℝ) * (((n - 1).choose (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      linarith
    rwa [Nat.cast_sub hdn] at hcast
  have hchoose_lb :
      ((0.9 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) <
        (((n - 1).choose (d - 1) : ℕ) : ℝ) := by
    have h1 : (0.9 : ℝ) * (n : ℝ) ^ (d - 1) < ((n : ℝ) - (d : ℝ)) ^ (d - 1) := by
      have hfactor : (1 - (d : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (d : ℝ) := by
        field_simp [hn_pos.ne']
      calc
        (0.9 : ℝ) * (n : ℝ) ^ (d - 1)
          < ((1 : ℝ) - (d : ℝ) / (n : ℝ)) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
            gcongr
        _ = ((1 - (d : ℝ) / (n : ℝ)) * (n : ℝ)) ^ (d - 1) := (mul_pow _ _ _).symm
        _ = ((n : ℝ) - (d : ℝ)) ^ (d - 1) := by rw [hfactor]
    have h2 : (0.9 : ℝ) * (n : ℝ) ^ (d - 1) <
        (((n - 1).choose (d - 1) : ℕ) : ℝ) * ((d - 1).factorial : ℝ) := lt_of_lt_of_le h1 hsub_lb
    rw [div_mul_eq_mul_div, div_lt_iff₀ hfac_pos]
    exact h2
  have hγ := (gammaConst_lt_point86_div_factorial hd).le
  have hpow_split : (n : ℝ) ^ (d - 1) = (n : ℝ) * (n : ℝ) ^ (d - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hbeta_mul : β * (n : ℝ) ^ (d - 2) <
      ((0.04 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
    have hlt := mul_lt_mul_of_pos_right hbeta (pow_pos hn_pos (d - 2))
    calc
      β * (n : ℝ) ^ (d - 2) = ((β / (n : ℝ)) * (n : ℝ) ^ (d - 2)) * (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ < (((0.04 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 2)) * (n : ℝ) := by
          exact mul_lt_mul_of_pos_right hlt hn_pos
      _ = ((0.04 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
          rw [hpow_split]; ring
  have hφ_le : (minBlockingSize d n : ℝ) <
      ((0.9 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
    have hpow0 : (0 : ℝ) ≤ (n : ℝ) ^ (d - 1) := pow_nonneg hn_pos.le _
    calc
      (minBlockingSize d n : ℝ) ≤ gammaConst d * (n : ℝ) ^ (d - 1) + β * (n : ℝ) ^ (d - 2) :=
        hbound n
      _ < (0.86 : ℝ) / ((d - 1).factorial : ℝ) * (n : ℝ) ^ (d - 1) +
            ((0.04 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
          have h1 : gammaConst d * (n : ℝ) ^ (d - 1) ≤
              (0.86 : ℝ) / ((d - 1).factorial : ℝ) * (n : ℝ) ^ (d - 1) := by gcongr
          linarith
      _ = ((0.9 : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by ring
  exact hφ_le.trans hchoose_lb

private lemma exists_pos_order_of_magnitude_bounds_three_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, d ≤ n →
        c₁ * (n : ℝ) ^ (d - 1) ≤ (minBlockingSize d n : ℝ) ∧
          (minBlockingSize d n : ℝ) ≤ c₂ * (n : ℝ) ^ (d - 1) := by
  obtain ⟨β, hβ0, hbound⟩ := minBlockingSize_le_gammaConst_mul_pow_add (by omega : 1 ≤ d)
  let c₁_big : ℝ := (2 : ℝ) / (d.factorial : ℝ) * ((1 : ℝ) / 2) ^ (d - 1)
  let c₁_small : ℝ := (1 : ℝ) / ((2 * d : ℝ) ^ (d - 1))
  let c₁ : ℝ := min c₁_big c₁_small
  let c₂ : ℝ := gammaConst d + β
  have hc₁_pos : 0 < c₁ := by
    have hbig : 0 < c₁_big := by
      have : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      positivity
    have hsmall : 0 < c₁_small := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    exact lt_min hbig hsmall
  have hc₂_pos : 0 < c₂ := by
    have hγ := gammaConst_pos (by omega : 1 ≤ d)
    linarith
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n hdn ↦ ⟨?_, ?_⟩⟩
  · by_cases hn2d : 2 * d ≤ n
    · have hlb := lower_bound_minBlockingSize hd hdn
      have hprod_lb :
          ((1 : ℝ) / 2) ^ (d - 1) * (n : ℝ) ^ (d - 1) ≤
            (∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ))) *
              ((n : ℝ) - ((d - 1 : ℕ) : ℝ)) := by
        have hfac1 : ∀ i ∈ Finset.range (d - 2), (n : ℝ) / 2 ≤ (n : ℝ) - (i : ℝ) := by
          intro i hi
          have hid : i < d - 2 := Finset.mem_range.1 hi
          have h2i : (2 * i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
          linarith
        have hfac2 : (n : ℝ) / 2 ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) := by
          have h2d1 : (2 : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 2 * (d - 1) ≤ n)
          linarith
        have hprod1 :
            ((n : ℝ) / 2) ^ (d - 2) ≤ ∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ)) := by
          calc
            ((n : ℝ) / 2) ^ (d - 2) = ∏ _i ∈ Finset.range (d - 2), ((n : ℝ) / 2) := by
              rw [Finset.prod_const, Finset.card_range]
            _ ≤ ∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac1
        have hsplit : ((1 : ℝ) / 2) ^ (d - 1) * (n : ℝ) ^ (d - 1) =
            ((n : ℝ) / 2) ^ (d - 2) * ((n : ℝ) / 2) := by
          rw [← mul_pow, show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring,
            show d - 1 = (d - 2) + 1 by omega, pow_succ]
        have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ)) :=
          le_trans (by positivity) hprod1
        rw [hsplit]
        exact mul_le_mul hprod1 hfac2 (by positivity) hprod_nonneg
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      have hbig_le : c₁_big * (n : ℝ) ^ (d - 1) ≤ (minBlockingSize d n : ℝ) := by
        calc
          c₁_big * (n : ℝ) ^ (d - 1)
            = (2 : ℝ) * (((1 : ℝ) / 2) ^ (d - 1) * (n : ℝ) ^ (d - 1)) / (d.factorial : ℝ) := by
              dsimp only [c₁_big]; ring
          _ ≤ (2 : ℝ) * ((∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ))) *
                ((n : ℝ) - ((d - 1 : ℕ) : ℝ))) / (d.factorial : ℝ) := by gcongr
          _ ≤ (minBlockingSize d n : ℝ) := by simpa [mul_assoc] using hlb
      calc
        c₁ * (n : ℝ) ^ (d - 1) ≤ c₁_big * (n : ℝ) ^ (d - 1) := by
          gcongr; exact min_le_left _ _
        _ ≤ (minBlockingSize d n : ℝ) := hbig_le
    · have hmin_pos : 1 ≤ minBlockingSize d n := by
        obtain ⟨E, hE, hcard⟩ :=
          exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin n))) d
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        let P : Fin d → Finset (Fin n) := fun i ↦
          if hi : i.val < d - 1 then {⟨i.val, by omega⟩}
          else Finset.univ.filter (fun x : Fin n ↦ d - 1 ≤ x.val)
        have hP : IsDPartition d (Finset.univ : Finset (Fin n)) P := by
          refine isDPartition_def.2 ⟨?_, ?_, ?_⟩
          · intro i
            dsimp only [P]
            split_ifs with hi
            · exact Finset.singleton_nonempty _
            · exact ⟨⟨d - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩⟩
          · intro i j hij
            by_cases hi : i.val < d - 1 <;> by_cases hj : j.val < d - 1 <;>
              simp only [P, hi, hj, ↓reduceDIte]
            · refine Finset.disjoint_singleton.2 fun heq ↦ hij ?_
              exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
            · refine Finset.disjoint_singleton_left.2 fun hmem ↦ ?_
              have := (Finset.mem_filter.1 hmem).2
              dsimp at this
              omega
            · refine Finset.disjoint_singleton_right.2 fun hmem ↦ ?_
              have := (Finset.mem_filter.1 hmem).2
              dsimp at this
              omega
            · exact absurd (Fin.ext (by omega : i.val = j.val)) hij
          · intro x
            simp only [Finset.mem_univ, true_iff]
            by_cases hx : x.val < d - 1
            · refine ⟨⟨x.val, by omega⟩, ?_⟩
              simp [P, hx]
            · refine ⟨⟨d - 1, by omega⟩, ?_⟩
              have hnot : ¬ (d - 1 < d - 1) := by omega
              simp only [P, hnot, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
        obtain ⟨e, heE, -⟩ := blocksPartition_def.1 (hE.blocksPartition hP)
        rw [← hcard]
        exact Finset.card_pos.2 ⟨e, heE⟩
      have hsmall_le : c₁_small * (n : ℝ) ^ (d - 1) ≤ 1 := by
        have hn_lt : (n : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * d)
        have hpow_le : (n : ℝ) ^ (d - 1) ≤ (2 * d : ℝ) ^ (d - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt _
        have hden_pos : (0 : ℝ) < (2 * d : ℝ) ^ (d - 1) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          positivity
        dsimp only [c₁_small]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden_pos, one_mul]
        exact hpow_le
      have hone_le : (1 : ℝ) ≤ (minBlockingSize d n : ℝ) := by exact_mod_cast hmin_pos
      calc
        c₁ * (n : ℝ) ^ (d - 1) ≤ c₁_small * (n : ℝ) ^ (d - 1) := by
          gcongr; exact min_le_right _ _
        _ ≤ 1 := hsmall_le
        _ ≤ (minBlockingSize d n : ℝ) := hone_le
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hpow_le : (n : ℝ) ^ (d - 2) ≤ (n : ℝ) ^ (d - 1) := pow_le_pow_right₀ hn1 (by omega)
    calc
      (minBlockingSize d n : ℝ) ≤ gammaConst d * (n : ℝ) ^ (d - 1) + β * (n : ℝ) ^ (d - 2) :=
        hbound n
      _ ≤ gammaConst d * (n : ℝ) ^ (d - 1) + β * (n : ℝ) ^ (d - 1) := by gcongr
      _ = c₂ * (n : ℝ) ^ (d - 1) := by dsimp only [c₂]; ring

/-- Order-of-magnitude bounds (`φ_d(n) = Θ(n ^ (d - 1))`): for every `d ≥ 1`, there exist
constants `c₁, c₂ > 0` such that `c₁ * n ^ (d - 1) ≤ φ_d(n) ≤ c₂ * n ^ (d - 1)` for all
`n ≥ d`. -/
theorem exists_pos_order_of_magnitude_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, d ≤ n →
        c₁ * (n : ℝ) ^ (d - 1) ≤ (minBlockingSize d n : ℝ) ∧
          (minBlockingSize d n : ℝ) ≤ c₂ * (n : ℝ) ^ (d - 1) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n hn ↦ ?_⟩
    simp [minBlockingSize_one hn]
  · refine ⟨1 / 2, 1, by norm_num, zero_lt_one, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    rw [minBlockingSize_two hn1, pow_one, one_mul, Nat.cast_sub hn1, Nat.cast_one]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨by linarith, by linarith⟩
  · exact exists_pos_order_of_magnitude_bounds_three_le hd3

end HigherDimBounds

/-! ### Open Problem 2, small-`d` limits, errata witness, and non-vacuity -/

section OpenProblemsAndWitnesses

/-- Open Problem 2 from Section 11: existence of a finite asymptotic density limit
`lim_{n → ∞} φ_d(n) / n ^ (d - 1)`. -/
def ExistsAsymptoticConstant (d : ℕ) : Prop :=
  ∃ c : ℝ,
    Filter.Tendsto (fun n : ℕ ↦ (minBlockingSize d n : ℝ) / (n : ℝ) ^ (d - 1))
      Filter.atTop (nhds c)

/-- Unfolding characterization of `ExistsAsymptoticConstant`. -/
theorem existsAsymptoticConstant_def (d : ℕ) :
    ExistsAsymptoticConstant d ↔
      ∃ c : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ (minBlockingSize d n : ℝ) / (n : ℝ) ^ (d - 1))
          Filter.atTop (nhds c) :=
  Iff.rfl

/-- Normalized asymptotic limit for `d = 1`: `φ_1(n) / n ^ 0 → 1` as `n → ∞`. -/
theorem tendsto_minBlockingSize_one_div_pow :
    Filter.Tendsto (fun n : ℕ ↦ (minBlockingSize 1 n : ℝ) / (n : ℝ) ^ 0) Filter.atTop (nhds 1) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp [minBlockingSize_one hn]

/-- Resolution of Open Problem 2 for `d = 1`. -/
theorem existsAsymptoticConstant_one : ExistsAsymptoticConstant 1 :=
  ⟨1, tendsto_minBlockingSize_one_div_pow⟩

/-- Normalized asymptotic limit for `d = 2`: `φ_2(n) / n ^ 1 → 1` as `n → ∞`. -/
theorem tendsto_minBlockingSize_two_div_pow :
    Filter.Tendsto (fun n : ℕ ↦ (minBlockingSize 2 n : ℝ) / (n : ℝ) ^ 1) Filter.atTop (nhds 1) := by
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  rw [minBlockingSize_two hn, pow_one, Nat.cast_sub hn, Nat.cast_one]
  field_simp [hn_pos]

/-- Resolution of Open Problem 2 for `d = 2`. -/
theorem existsAsymptoticConstant_two : ExistsAsymptoticConstant 2 :=
  ⟨1, tendsto_minBlockingSize_two_div_pow⟩

/-- Normalized asymptotic limit for `d = 3`: `φ_3(n) / n ^ 2 → 1 / 3` as `n → ∞`. -/
theorem tendsto_minBlockingSize_three_div_pow :
    Filter.Tendsto (fun n : ℕ ↦ (minBlockingSize 3 n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 3)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (3 * (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa [div_mul_eq_div_div] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hsq : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (3 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    have hnat_sq : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop tendsto_natCast_atTop_atTop
        |> Filter.Tendsto.congr (fun n ↦ (sq (n : ℝ)).symm)
    simpa [div_mul_eq_div_div] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).div_atTop hnat_sq
  have hlo_lim : Filter.Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) - (2 : ℝ) / (3 * (n : ℝ)))
      Filter.atTop (nhds (1 / 3)) := by
    simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub hinv
  have hhi_lim : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 3 : ℝ) - (2 : ℝ) / (3 * (n : ℝ)) + (2 : ℝ) / (3 * (n : ℝ) ^ 2))
      Filter.atTop (nhds (1 / 3)) := by
    simpa using hlo_lim.add hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hge := minBlockingSize_three_ge_div_three n
    calc
      (1 / 3 : ℝ) - (2 : ℝ) / (3 * (n : ℝ))
        = ((n : ℝ) * ((n : ℝ) - 2) / 3) / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
      _ ≤ (minBlockingSize 3 n : ℝ) / (n : ℝ) ^ 2 := by gcongr
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hnat : 3 * minBlockingSize 3 n ≤ n * (n - 2) + 2 := by
      rw [minBlockingSize_three]
      exact Nat.mul_div_le (n * (n - 2) + 2) 3
    have hreal : (3 : ℝ) * (minBlockingSize 3 n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 2) + 2 := by
      have hcast : ((3 * minBlockingSize 3 n : ℕ) : ℝ) ≤ ((n * (n - 2) + 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat] at hcast
    have hle : (minBlockingSize 3 n : ℝ) ≤ ((n : ℝ) * ((n : ℝ) - 2) + 2) / 3 := by linarith
    calc
      (minBlockingSize 3 n : ℝ) / (n : ℝ) ^ 2
        ≤ (((n : ℝ) * ((n : ℝ) - 2) + 2) / 3) / (n : ℝ) ^ 2 := by gcongr
      _ = (1 / 3 : ℝ) - (2 : ℝ) / (3 * (n : ℝ)) + (2 : ℝ) / (3 * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']

/-- Resolution of Open Problem 2 for `d = 3`. -/
theorem existsAsymptoticConstant_three : ExistsAsymptoticConstant 3 :=
  ⟨1 / 3, tendsto_minBlockingSize_three_div_pow⟩

/-- Counterexample witnessing the typographical formula `φ_3(n) = ⌈n(n - 1) / 3⌉` on line 278 of
`Spanning_Turan_250721.tex`: at `n = 3`, `φ_3(3) = 1` whereas `⌈3 * (3 - 1) / 3⌉ = 2`. -/
theorem minBlockingSize_three_formula_typo_counterexample :
    minBlockingSize 3 3 = 1 ∧ ⌈((3 : ℚ) * ((3 : ℚ) - 1)) / 3⌉ = 2 ∧
      (minBlockingSize 3 3 : ℤ) ≠ ⌈((3 : ℚ) * ((3 : ℚ) - 1)) / 3⌉ := by
  have h1 : minBlockingSize 3 3 = 1 := minBlockingSize_self (by decide : 0 < 3)
  have h2 : ⌈((3 : ℚ) * ((3 : ℚ) - 1)) / 3⌉ = 2 := by norm_num
  refine ⟨h1, h2, ?_⟩
  omega

/-- Concrete non-vacuity checks on small parameters confirming joint satisfiability of
`IsBlockingSet`, `IsArchConnected`, `constrGround`, `constrTriples`, `minBlockingSize`, and
`gammaConst`. -/
theorem blockingSet_nonvacuous_small_cases :
    IsBlockingSet 3 (constrGround 4) (constrTriples 4) ∧
      IsArchConnected (toUniformHypergraph (constrTriples_subset_powersetCard 4)) ∧
      (constrTriples 4).card = minBlockingSize 3 4 ∧
      minBlockingSize 3 3 = 1 ∧ minBlockingSize 3 4 = 3 ∧
      minBlockingSize 3 5 = 5 ∧ minBlockingSize 3 6 = 8 ∧
      minBlockingSize 1 4 = 1 ∧ minBlockingSize 2 4 = 3 ∧
      gammaConst 4 = 1 / 7 := by
  have hB4 : IsBlockingSet 3 (constrGround 4) (constrTriples 4) :=
    isBlockingSet_constrTriples_of_mod_eq_one (by decide : 4 % 3 = 1)
  have hArch4 : IsArchConnected (toUniformHypergraph (constrTriples_subset_powersetCard 4)) :=
    (isArchConnected_toUniformHypergraph_iff (constrTriples_subset_powersetCard 4)).2 hB4
  have h33 : minBlockingSize 3 3 = 1 := (minBlockingSize_three 3).trans (by decide)
  have h34 : minBlockingSize 3 4 = 3 := (minBlockingSize_three 4).trans (by decide)
  have h35 : minBlockingSize 3 5 = 5 := (minBlockingSize_three 5).trans (by decide)
  have h36 : minBlockingSize 3 6 = 8 := (minBlockingSize_three 6).trans (by decide)
  have hcard4 : (constrTriples 4).card = minBlockingSize 3 4 := by
    rw [card_constrTriples 4, h34]
  have hg4 : gammaConst 4 = 1 / 7 := by
    rw [gammaConst_of_four_le (by decide : 4 ≤ 4)]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Ico_succ_top (by decide : 1 ≤ 2),
      Finset.sum_Ico_succ_top (by decide : 1 ≤ 1),
      Finset.Ico_self, Finset.sum_empty, Nat.factorial_succ, Nat.factorial_zero]
    norm_num
  exact ⟨hB4, hArch4, hcard4, h33, h34, h35, h36, minBlockingSize_one (by decide),
    minBlockingSize_two (by decide), hg4⟩

end OpenProblemsAndWitnesses

end Papers.arxiv_2505_15362
