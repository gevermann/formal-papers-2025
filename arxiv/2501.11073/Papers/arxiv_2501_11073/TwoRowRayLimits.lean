module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2501_11073.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2501_11073.TwoRowLimits
import Papers.arxiv_2501_11073.TwoRowProbability

/-!
# Two-Row `b = 1` Closed Forms, Monotonicity, Matrix Spot-Checks, and Ray Limits

This module formalizes the remaining Section 4.4.1 results of Albin Jaldevik and Jan Snellman,
"Poset probability in two-row partition posets" (`arXiv:2501.11073v5`,
`blocking_ideals.tex:1463-1624`):

* **Example `example-a2` (`blocking_ideals.tex:1463-1511`)**: Closed-form rational expression
  `posetProb_twoRow_a2_b1` (`eq:f3a2`), row- and column-increment difference identities and
  monotonicity `posetProb_twoRow_a2_b1_succ_fst` (`eq:u1`) and `posetProb_twoRow_a2_b1_succ_snd`
  (`eq:u2`), and fixed-column and parallel-diagonal limits `tendsto_posetProb_twoRow_a2_b1_col` and
  `tendsto_posetProb_twoRow_a2_b1_diag`.
* **Concrete `b = 1` matrices (`blocking_ideals.tex:1518-1564`)**: `example_b1_matrices_spotcheck`
  checking entries for `a = 3, 4, 5` and `b = 1`.
* **Rational ray limits (`a2-conj`, `ex-skewlimit`, and the Section 4.4.1 conjecture at
  `blocking_ideals.tex:1504-1507, 1609-1624`)**: `tendsto_posetProb_twoRow_b1_ray_of_lt`,
  `tendsto_posetProb_twoRow_b1_ray`, `twoRow_b1_ray_sum_one_one`,
  `tendsto_posetProb_twoRow_a2_b1_ray`, `tendsto_posetProb_twoRow_b1_two_one`, and the
  counterexample `erratum_ex_skewlimit_counterexample` for the grouping typo `(2^{{a+1}-1})3^{-a}`.

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat Topology

public section

/-! ### Private factorial-product and algebraic helpers -/

private lemma prod_range_sub_mul_factorial {m k : ℕ} (hk : k ≤ m) :
    (∏ j ∈ Finset.range k, (m - j)) * (m - k)! = m ! := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hpred : (m - k) * (m - (k + 1))! = (m - k)! := by
      have hpos : m - k ≠ 0 := by omega
      rw [← Nat.mul_factorial_pred hpos, Nat.sub_sub]
    rw [hpred]
    exact ih (Nat.le_of_succ_le hk)

private lemma prod_range_sub_real_eq_div {m k : ℕ} (hk : k ≤ m) :
    ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) = (m ! : ℝ) / ((m - k)! : ℝ) := by
  have hne : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne]
  have hnat := congrArg (Nat.cast (R := ℝ)) (prod_range_sub_mul_factorial hk)
  push_cast at hnat
  have hcongr : ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) =
      ∏ x ∈ Finset.range k, (((m - x : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hk)]
  rwa [hcongr]

private lemma twoRowSkewRatioFormula_eq_prod {lam₁ lam₂ a : ℕ}
    (hle : lam₂ ≤ lam₁) (hlt : a < lam₂) :
    twoRowSkewRatioFormula lam₁ lam₂ a =
      (∏ j ∈ Finset.range (a + 1), ((lam₁ : ℝ) + 1 - (j : ℝ)) -
        ∏ j ∈ Finset.range (a + 1), ((lam₂ : ℝ) - (j : ℝ))) /
        (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) *
          ∏ j ∈ Finset.range a, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) := by
  have hnum1 : ∏ j ∈ Finset.range (a + 1), ((lam₁ : ℝ) + 1 - (j : ℝ)) =
      ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) := by
    have hcongr : ∏ j ∈ Finset.range (a + 1), ((lam₁ : ℝ) + 1 - (j : ℝ)) =
        ∏ j ∈ Finset.range (a + 1), (((lam₁ + 1 : ℕ) : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      rfl
    have hsub : lam₁ + 1 - (a + 1) = lam₁ - a := by omega
    rw [hcongr, prod_range_sub_real_eq_div (by omega), hsub]
  have hnum2 : ∏ j ∈ Finset.range (a + 1), ((lam₂ : ℝ) - (j : ℝ)) =
      (lam₂ ! : ℝ) / ((lam₂ - a - 1)! : ℝ) := by
    have hsub : lam₂ - (a + 1) = lam₂ - a - 1 := by omega
    rw [prod_range_sub_real_eq_div hlt, hsub]
  have hden : ∏ j ∈ Finset.range a, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ)) =
      ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ) := by
    have hcongr : ∏ j ∈ Finset.range a, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ)) =
        ∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      rfl
    rw [hcongr, prod_range_sub_real_eq_div (by omega)]
  have hfac1 : ((lam₁ + 1)! : ℝ) = ((lam₁ : ℝ) + 1) * (lam₁ ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : (lam₂ ! : ℝ) = (lam₂ : ℝ) * ((lam₂ - 1)! : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₂ ≠ 0))
    push_cast at hnat
    exact hnat.symm
  have h12 : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
  have hdiff : ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) ≠ 0 := by linarith
  have hf1 : ((lam₁ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((lam₂ - a - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₁ + lam₂ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [twoRowSkewRatioFormula_def, hnum1, hnum2, hden, hfac1, hfac2]
  field_simp

private lemma sub_mul_geom_sum_rev (x y : ℝ) (a : ℕ) :
    (x - y) * ∑ k ∈ Finset.range (a + 1), x ^ (a - k) * y ^ k = x ^ (a + 1) - y ^ (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ k ∈ Finset.range (a + 1), x ^ (a + 1 - k) * y ^ k =
        x * ∑ k ∈ Finset.range (a + 1), x ^ (a - k) * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : a + 1 - k = (a - k) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hshift]
    calc
      (x - y) * (x * ∑ k ∈ Finset.range (a + 1), x ^ (a - k) * y ^ k + y ^ (a + 1))
        = x * ((x - y) * ∑ k ∈ Finset.range (a + 1), x ^ (a - k) * y ^ k) +
            (x - y) * y ^ (a + 1) := by ring
      _ = x * (x ^ (a + 1) - y ^ (a + 1)) + (x - y) * y ^ (a + 1) := by rw [ih]
      _ = x ^ (a + 1 + 1) - y ^ (a + 1 + 1) := by
          rw [pow_succ' x (a + 1), pow_succ' y (a + 1)]
          ring

/-! ### Example `example-a2`: closed form, monotonicity, and column/diagonal limits -/

private lemma twoRow_a2_den_factor (x y : ℝ) :
    x ^ 2 + (2 * x - 1) * y + y ^ 2 - x = (x + y) * (x + y - 1) := by ring

/-- Section 4.4.1 (`Example example-a2`, `eq:f3a2`, `blocking_ideals.tex:1463-1470`): for
`2 ≤ λ₁` and `1 ≤ λ₂ ≤ λ₁`,
`Pr(P_{(λ₁, λ₂)}; (0, 1) < (1, 0)) =
  (λ₁ ^ 2 + (λ₁ - 2) * λ₂ + λ₂ ^ 2 - λ₁) / (λ₁ ^ 2 + (2 * λ₁ - 1) * λ₂ + λ₂ ^ 2 - λ₁)`. -/
theorem posetProb_twoRow_a2_b1 {lam₁ lam₂ : ℕ} (h : lam₂ ≤ lam₁) (h1 : 2 ≤ lam₁)
    (h2 : 1 ≤ lam₂) {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)}
    (hα : α.1 = (0, 1)) (hβ : β.1 = (1, 0)) :
    posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ((lam₁ : ℝ) ^ 2 + ((lam₁ : ℝ) - 2) * (lam₂ : ℝ) + (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ)) /
        ((lam₁ : ℝ) ^ 2 + (2 * (lam₁ : ℝ) - 1) * (lam₂ : ℝ) + (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ)) := by
  have h1R : (2 : ℝ) ≤ (lam₁ : ℝ) := by exact_mod_cast h1
  have h2R : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast h2
  have hleR : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr h
  rcases (by omega : lam₂ = 1 ∨ lam₂ = 2 ∨ 2 < lam₂) with rfl | rfl | hgt
  · rw [posetProb_twoRow_b1_of_le h (a := 2) le_rfl h2 (by omega) h1 hα hβ]
    have hsub : lam₁ + 1 - 2 = lam₁ - 1 := by omega
    have hfac1 : ((lam₁ - 1 : ℕ)! : ℝ) = ((lam₁ : ℝ) - 1) * ((lam₁ - 2 : ℕ)! : ℝ) := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ - 1 ≠ 0))
      have hsub2 : lam₁ - 1 - 1 = lam₁ - 2 := by omega
      rw [hsub2] at hnat
      push_cast at hnat
      have hcast : ((lam₁ - 1 : ℕ) : ℝ) = (lam₁ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hnat
      exact hnat.symm
    have hlam1_ne : (lam₁ : ℝ) ≠ 0 := by linarith
    have hf1 : ((lam₁ - 2 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((lam₁ + 1 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsub, hfac1]
    push_cast
    rw [twoRow_a2_den_factor]
    have hd1 : (lam₁ : ℝ) + 1 ≠ 0 := by linarith
    have hd2 : (lam₁ : ℝ) + 1 - 1 ≠ 0 := by linarith
    have hdiff : 1 + (lam₁ : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [posetProb_twoRow_b1_of_le h (a := 2) le_rfl h2 le_rfl h1 hα hβ]
    have hsub : lam₁ + 2 - 2 = lam₁ := by omega
    have hfac1 : (lam₁ ! : ℝ) = (lam₁ : ℝ) * ((lam₁ : ℝ) - 1) * ((lam₁ - 2 : ℕ)! : ℝ) := by
      have hn1 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ ≠ 0))
      have hn2 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ - 1 ≠ 0))
      have hsub2 : lam₁ - 1 - 1 = lam₁ - 2 := by omega
      rw [hsub2] at hn2
      push_cast at hn1 hn2
      have hcast : ((lam₁ - 1 : ℕ) : ℝ) = (lam₁ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hn2
      rw [← hn1, ← hn2]
      ring
    have hfac2 : ((lam₁ + 2 : ℕ)! : ℝ) = ((lam₁ : ℝ) + 2) * ((lam₁ + 1 : ℕ)! : ℝ) := by
      have hn := congrArg (Nat.cast (R := ℝ)) (Nat.factorial_succ (lam₁ + 1))
      push_cast at hn
      rw [hn]
      ring
    have hf1 : ((lam₁ - 2 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((lam₁ + 1 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsub, hfac1, hfac2]
    push_cast
    rw [twoRow_a2_den_factor]
    have hd1 : (lam₁ : ℝ) + 2 ≠ 0 := by linarith
    have hd2 : (lam₁ : ℝ) + 2 - 1 ≠ 0 := by linarith
    have hdiff : 1 + (lam₁ : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  · rw [posetProb_twoRow_b1_of_lt h le_rfl hgt hα hβ, twoRowSkewRatioFormula_def]
    have hfac1 : (lam₁ ! : ℝ) = (lam₁ : ℝ) * ((lam₁ : ℝ) - 1) * ((lam₁ - 2 : ℕ)! : ℝ) := by
      have hn1 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ ≠ 0))
      have hn2 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ - 1 ≠ 0))
      have hsub2 : lam₁ - 1 - 1 = lam₁ - 2 := by omega
      rw [hsub2] at hn2
      push_cast at hn1 hn2
      have hcast : ((lam₁ - 1 : ℕ) : ℝ) = (lam₁ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hn2
      rw [← hn1, ← hn2]
      ring
    have hfac2 :
        ((lam₂ - 1 : ℕ)! : ℝ) =
          ((lam₂ : ℝ) - 1) * ((lam₂ : ℝ) - 2) * ((lam₂ - 2 - 1 : ℕ)! : ℝ) := by
      have hn1 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₂ - 1 ≠ 0))
      have hn2 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₂ - 2 ≠ 0))
      have hsub1 : lam₂ - 1 - 1 = lam₂ - 2 := by omega
      have hsub2 : lam₂ - 2 - 1 = lam₂ - 2 - 1 := rfl
      rw [hsub1] at hn1
      rw [hsub2] at hn2
      push_cast at hn1 hn2
      have hc1 : ((lam₂ - 1 : ℕ) : ℝ) = (lam₂ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : ((lam₂ - 2 : ℕ) : ℝ) = (lam₂ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc1] at hn1
      rw [hc2] at hn2
      rw [← hn1, ← hn2]
      ring
    have hfac3 :
        ((lam₁ + lam₂)! : ℝ) =
          ((lam₁ : ℝ) + (lam₂ : ℝ)) * ((lam₁ : ℝ) + (lam₂ : ℝ) - 1) *
            ((lam₁ + lam₂ - 2 : ℕ)! : ℝ) := by
      have hn1 := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ + lam₂ ≠ 0))
      have hn2 :=
        congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : lam₁ + lam₂ - 1 ≠ 0))
      have hsub2 : lam₁ + lam₂ - 1 - 1 = lam₁ + lam₂ - 2 := by omega
      rw [hsub2] at hn2
      push_cast at hn1 hn2
      have hcast : ((lam₁ + lam₂ - 1 : ℕ) : ℝ) = (lam₁ : ℝ) + (lam₂ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast] at hn2
      rw [← hn1, ← hn2]
      ring
    have hf1 : ((lam₁ - 2 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((lam₂ - 2 - 1 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((lam₁ + lam₂ - 2 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdiff : (lam₁ : ℝ) - (lam₂ : ℝ) + 1 ≠ 0 := by linarith
    have hd1 : (lam₁ : ℝ) + (lam₂ : ℝ) ≠ 0 := by linarith
    have hd2 : (lam₁ : ℝ) + (lam₂ : ℝ) - 1 ≠ 0 := by linarith
    rw [hfac1, hfac2, hfac3, twoRow_a2_den_factor]
    field_simp
    ring

/-- Section 4.4.1 (`Example example-a2`, `eq:u1`, `blocking_ideals.tex:1487-1492`): row-increment
difference formula and strict increase for `c(λ₁, λ₂) = Pr(P_{(λ₁, λ₂)}; (0, 1) < (1, 0))`
when `2 ≤ λ₁` and `1 ≤ λ₂ ≤ λ₁`. -/
theorem posetProb_twoRow_a2_b1_succ_fst {lam₁ lam₂ : ℕ} (h : lam₂ ≤ lam₁) (h1 : 2 ≤ lam₁)
    (h2 : 1 ≤ lam₂) :
    posetProb (CellPoset (twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h)))
        ⟨(0, 1),
          (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (0, 1)).mpr
            (Or.inl ⟨rfl, by omega⟩)⟩
        ⟨(1, 0),
          (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (1, 0)).mpr
            (Or.inr ⟨rfl, by omega⟩)⟩ -
      posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h))
        ⟨(0, 1), (mem_twoRowDiagram lam₁ lam₂ h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram lam₁ lam₂ h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ =
        (((lam₁ : ℝ) - (lam₂ : ℝ) + 3) * (lam₂ : ℝ)) /
          (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
            ((lam₁ : ℝ) + (lam₂ : ℝ) - 1)) ∧
      posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h))
          ⟨(0, 1), (mem_twoRowDiagram lam₁ lam₂ h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0), (mem_twoRowDiagram lam₁ lam₂ h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ <
        posetProb (CellPoset (twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h)))
          ⟨(0, 1),
            (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (0, 1)).mpr
              (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0),
            (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (1, 0)).mpr
              (Or.inr ⟨rfl, by omega⟩)⟩ := by
  have h1R : (2 : ℝ) ≤ (lam₁ : ℝ) := by exact_mod_cast h1
  have h2R : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast h2
  have hleR : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr h
  have heq :
      posetProb (CellPoset (twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h)))
          ⟨(0, 1),
            (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (0, 1)).mpr
              (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0),
            (mem_twoRowDiagram (lam₁ + 1) lam₂ (Nat.le_succ_of_le h) (1, 0)).mpr
              (Or.inr ⟨rfl, by omega⟩)⟩ -
        posetProb (CellPoset (twoRowDiagram lam₁ lam₂ h))
          ⟨(0, 1), (mem_twoRowDiagram lam₁ lam₂ h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0), (mem_twoRowDiagram lam₁ lam₂ h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ =
        (((lam₁ : ℝ) - (lam₂ : ℝ) + 3) * (lam₂ : ℝ)) /
          (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
            ((lam₁ : ℝ) + (lam₂ : ℝ) - 1)) := by
    rw [posetProb_twoRow_a2_b1 (Nat.le_succ_of_le h) (by omega) h2 rfl rfl,
      posetProb_twoRow_a2_b1 h h1 h2 rfl rfl]
    push_cast
    rw [twoRow_a2_den_factor, twoRow_a2_den_factor]
    have ha1 : (lam₁ : ℝ) + 1 + (lam₂ : ℝ) ≠ 0 := by linarith
    have ha2 : (lam₁ : ℝ) + 1 + (lam₂ : ℝ) - 1 ≠ 0 := by linarith
    have hb1 : (lam₁ : ℝ) + (lam₂ : ℝ) ≠ 0 := by linarith
    have hb2 : (lam₁ : ℝ) + (lam₂ : ℝ) - 1 ≠ 0 := by linarith
    have hc1 : (lam₁ : ℝ) + (lam₂ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨heq, ?_⟩
  have hpos :
      0 < (((lam₁ : ℝ) - (lam₂ : ℝ) + 3) * (lam₂ : ℝ)) /
        (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
          ((lam₁ : ℝ) + (lam₂ : ℝ) - 1)) := by
    have hnum_pos : 0 < ((lam₁ : ℝ) - (lam₂ : ℝ) + 3) * (lam₂ : ℝ) :=
      mul_pos (by linarith) (by linarith)
    have hden_pos :
        0 < ((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
          ((lam₁ : ℝ) + (lam₂ : ℝ) - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact div_pos hnum_pos hden_pos
  rw [← heq] at hpos
  exact sub_pos.mp hpos

/-- Section 4.4.1 (`Example example-a2`, `eq:u2`, `blocking_ideals.tex:1487-1497`):
column-increment difference formula and monotonicity for
`c(λ₁, λ₂) = Pr(P_{(λ₁, λ₂)}; (0, 1) < (1, 0))` when `2 ≤ λ₁`, `1 ≤ λ₂`, and `λ₂ + 1 ≤ λ₁`. -/
theorem posetProb_twoRow_a2_b1_succ_snd {lam₁ lam₂ : ℕ} (h : lam₂ + 1 ≤ lam₁) (h1 : 2 ≤ lam₁)
    (h2 : 1 ≤ lam₂) :
    posetProb (CellPoset (twoRowDiagram lam₁ (lam₂ + 1) h))
        ⟨(0, 1), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ -
      posetProb (CellPoset (twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h)))
        ⟨(0, 1),
          (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (0, 1)).mpr
            (Or.inl ⟨rfl, by omega⟩)⟩
        ⟨(1, 0),
          (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (1, 0)).mpr
            (Or.inr ⟨rfl, by omega⟩)⟩ =
        -((((lam₁ : ℝ) - (lam₂ : ℝ) - 1) * ((lam₁ : ℝ) + 1)) /
          (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
            ((lam₁ : ℝ) + (lam₂ : ℝ) - 1))) ∧
      posetProb (CellPoset (twoRowDiagram lam₁ (lam₂ + 1) h))
          ⟨(0, 1), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ ≤
        posetProb (CellPoset (twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h)))
          ⟨(0, 1),
            (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (0, 1)).mpr
              (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0),
            (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (1, 0)).mpr
              (Or.inr ⟨rfl, by omega⟩)⟩ := by
  have h1R : (2 : ℝ) ≤ (lam₁ : ℝ) := by exact_mod_cast h1
  have h2R : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast h2
  have hleR : (lam₂ : ℝ) + 1 ≤ (lam₁ : ℝ) := by exact_mod_cast h
  have heq :
      posetProb (CellPoset (twoRowDiagram lam₁ (lam₂ + 1) h))
          ⟨(0, 1), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0), (mem_twoRowDiagram lam₁ (lam₂ + 1) h (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩ -
        posetProb (CellPoset (twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h)))
          ⟨(0, 1),
            (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (0, 1)).mpr
              (Or.inl ⟨rfl, by omega⟩)⟩
          ⟨(1, 0),
            (mem_twoRowDiagram lam₁ lam₂ (Nat.le_of_succ_le h) (1, 0)).mpr
              (Or.inr ⟨rfl, by omega⟩)⟩ =
        -((((lam₁ : ℝ) - (lam₂ : ℝ) - 1) * ((lam₁ : ℝ) + 1)) /
          (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
            ((lam₁ : ℝ) + (lam₂ : ℝ) - 1))) := by
    rw [posetProb_twoRow_a2_b1 h h1 (by omega) rfl rfl,
      posetProb_twoRow_a2_b1 (Nat.le_of_succ_le h) h1 h2 rfl rfl]
    push_cast
    rw [twoRow_a2_den_factor, twoRow_a2_den_factor]
    have ha1 : (lam₁ : ℝ) + ((lam₂ : ℝ) + 1) ≠ 0 := by linarith
    have ha2 : (lam₁ : ℝ) + ((lam₂ : ℝ) + 1) - 1 ≠ 0 := by linarith
    have hb1 : (lam₁ : ℝ) + (lam₂ : ℝ) ≠ 0 := by linarith
    have hb2 : (lam₁ : ℝ) + (lam₂ : ℝ) - 1 ≠ 0 := by linarith
    have hc1 : (lam₁ : ℝ) + (lam₂ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨heq, ?_⟩
  have hnonneg :
      0 ≤ (((lam₁ : ℝ) - (lam₂ : ℝ) - 1) * ((lam₁ : ℝ) + 1)) /
        (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
          ((lam₁ : ℝ) + (lam₂ : ℝ) - 1)) := by
    have hnum_nn : 0 ≤ ((lam₁ : ℝ) - (lam₂ : ℝ) - 1) * ((lam₁ : ℝ) + 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hden_pos :
        0 < ((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
          ((lam₁ : ℝ) + (lam₂ : ℝ) - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact div_nonneg hnum_nn hden_pos.le
  have hnonpos :
      -((((lam₁ : ℝ) - (lam₂ : ℝ) - 1) * ((lam₁ : ℝ) + 1)) /
        (((lam₁ : ℝ) + (lam₂ : ℝ) + 1) * ((lam₁ : ℝ) + (lam₂ : ℝ)) *
          ((lam₁ : ℝ) + (lam₂ : ℝ) - 1))) ≤ 0 :=
    neg_nonpos.mpr hnonneg
  rw [← heq] at hnonpos
  exact sub_nonpos.mp hnonpos

/-- Section 4.4.1 (`Example example-a2`, `blocking_ideals.tex:1498-1499`): for fixed `λ₂ ≥ 1`,
`lim_{t → ∞} c(t, λ₂) = 1`. -/
theorem tendsto_posetProb_twoRow_a2_b1_col (lam₂ : ℕ) (h2 : 1 ≤ lam₂) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : lam₂ ≤ t ∧ 2 ≤ t then
          posetProb (CellPoset (twoRowDiagram t lam₂ h.1))
            ⟨(0, 1), (mem_twoRowDiagram t lam₂ h.1 (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0), (mem_twoRowDiagram t lam₂ h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop (𝓝 1) :=
  tendsto_posetProb_twoRow_b1_atTop lam₂ 2 h2 le_rfl

/-- Section 4.4.1 (`Example example-a2`, `blocking_ideals.tex:1500-1501`): for any fixed offset
`r : ℕ`, `lim_{t → ∞} c(t + r, t) = 3 / 4`. -/
theorem tendsto_posetProb_twoRow_a2_b1_diag (r : ℕ) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : 2 ≤ t + r ∧ 1 ≤ t then
          posetProb (CellPoset (twoRowDiagram (t + r) t (Nat.le_add_right t r)))
            ⟨(0, 1),
              (mem_twoRowDiagram (t + r) t (Nat.le_add_right t r) (0, 1)).mpr
                (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0),
              (mem_twoRowDiagram (t + r) t (Nat.le_add_right t r) (1, 0)).mpr
                (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop (𝓝 (3 / 4 : ℝ)) := by
  have hmap : Filter.Tendsto (fun t : ℕ ↦ (t + r, t)) Filter.atTop (boundedDiffFilter r) := by
    rw [boundedDiffFilter_def, Filter.tendsto_inf]
    exact ⟨Filter.tendsto_comap_iff.mpr Filter.tendsto_id,
      Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun t ↦
        ⟨Nat.le_add_right t r, le_rfl⟩)⟩
  have hlim := (tendsto_posetProb_twoRow_b1_boundedDiff 2 r le_rfl).comp hmap
  have h34 : (((2 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (2 : ℕ) = 3 / 4 := by norm_num
  rw [h34] at hlim
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨2, fun t ht ↦ ?_⟩
  dsimp only [Function.comp_def]
  split_ifs with h1 h2
  · rfl
  · exact absurd ⟨by omega, by omega⟩ h2
  · exact absurd ⟨Nat.le_add_right t r, by omega, by omega⟩ h1
  · rfl

/-! ### Concrete `b = 1` matrix entries (`blocking_ideals.tex:1518-1564`) -/

/-- Section 4.4.1 (`blocking_ideals.tex:1518-1564`): spot-checks of concrete matrix entries for
`Pr(P_{(λ₁, λ₂)}; (0, a - 1) < (1, 0))` at `a = 3, 4, 5` and `b = 1`. -/
theorem example_b1_matrices_spotcheck :
    posetProb (CellPoset (twoRowDiagram 3 3 le_rfl))
        ⟨(0, 2), (mem_twoRowDiagram 3 3 le_rfl (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 3 3 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 1 / 5 ∧
      posetProb (CellPoset (twoRowDiagram 4 3 (by omega)))
        ⟨(0, 2), (mem_twoRowDiagram 4 3 (by omega) (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 4 3 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          2 / 7 ∧
      posetProb (CellPoset (twoRowDiagram 4 4 le_rfl))
        ⟨(0, 2), (mem_twoRowDiagram 4 4 le_rfl (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 4 4 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 2 / 7 ∧
      posetProb (CellPoset (twoRowDiagram 5 3 (by omega)))
        ⟨(0, 2), (mem_twoRowDiagram 5 3 (by omega) (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 5 3 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          5 / 14 ∧
      posetProb (CellPoset (twoRowDiagram 5 4 (by omega)))
        ⟨(0, 2), (mem_twoRowDiagram 5 4 (by omega) (0, 2)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 5 4 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ = 1 / 3 ∧
      posetProb (CellPoset (twoRowDiagram 4 4 le_rfl))
        ⟨(0, 3), (mem_twoRowDiagram 4 4 le_rfl (0, 3)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 4 4 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          1 / 14 ∧
      posetProb (CellPoset (twoRowDiagram 5 4 (by omega)))
        ⟨(0, 3), (mem_twoRowDiagram 5 4 (by omega) (0, 3)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 5 4 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          5 / 42 ∧
      posetProb (CellPoset (twoRowDiagram 5 5 le_rfl))
        ⟨(0, 3), (mem_twoRowDiagram 5 5 le_rfl (0, 3)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 5 5 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          5 / 42 ∧
      posetProb (CellPoset (twoRowDiagram 5 5 le_rfl))
        ⟨(0, 4), (mem_twoRowDiagram 5 5 le_rfl (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 5 5 le_rfl (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          1 / 42 ∧
      posetProb (CellPoset (twoRowDiagram 6 5 (by omega)))
        ⟨(0, 4), (mem_twoRowDiagram 6 5 (by omega) (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
        ⟨(1, 0), (mem_twoRowDiagram 6 5 (by omega) (1, 0)).mpr (Or.inr ⟨rfl, by decide⟩)⟩ =
          1 / 22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 3) (lam₂ := 3) (a := 3)
      le_rfl (by omega) (by omega) le_rfl le_rfl rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 4) (lam₂ := 3) (a := 3)
      (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_lt (lam₁ := 4) (lam₂ := 4) (a := 3)
      le_rfl (by omega) (by omega) rfl rfl, twoRowSkewRatioFormula_def]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 5) (lam₂ := 3) (a := 3)
      (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_lt (lam₁ := 5) (lam₂ := 4) (a := 3)
      (by omega) (by omega) (by omega) rfl rfl, twoRowSkewRatioFormula_def]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 4) (lam₂ := 4) (a := 4)
      le_rfl (by omega) (by omega) le_rfl le_rfl rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 5) (lam₂ := 4) (a := 4)
      (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_lt (lam₁ := 5) (lam₂ := 5) (a := 4)
      le_rfl (by omega) (by omega) rfl rfl, twoRowSkewRatioFormula_def]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 5) (lam₂ := 5) (a := 5)
      le_rfl (by omega) (by omega) le_rfl le_rfl rfl rfl]
    norm_num [Nat.factorial]
  · rw [posetProb_twoRow_b1_of_le (lam₁ := 6) (lam₂ := 5) (a := 5)
      (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl]
    norm_num [Nat.factorial]

/-! ### Rational ray limits (`a2-conj`, `ex-skewlimit`, and the Section 4.4.1 conjecture) -/

/-- Proved rational-ray conjecture (`blocking_ideals.tex:1616-1623`), strict-slope case
`1 ≤ q < p`: for `a ≥ 2`,
`lim_{t → ∞} Pr(P_{(t * p, t * q)}; (0, a - 1) < (1, 0)) =
  (p ^ (a + 1) - q ^ (a + 1)) / ((p - q) * (p + q) ^ a)`. -/
theorem tendsto_posetProb_twoRow_b1_ray_of_lt (a p q : ℕ) (ha : 2 ≤ a) (hq : 1 ≤ q)
    (hqp : q < p) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : t * q ≤ t * p ∧ a ≤ t * p ∧ 1 ≤ t * q then
          posetProb (CellPoset (twoRowDiagram (t * p) (t * q) h.1))
            ⟨(0, a - 1),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop
      (𝓝 (((p : ℝ) ^ (a + 1) - (q : ℝ) ^ (a + 1)) /
        (((p : ℝ) - (q : ℝ)) * ((p : ℝ) + (q : ℝ)) ^ a))) := by
  have hinv : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hp_lim :
      Filter.Tendsto
        (fun t : ℕ ↦ ∏ j ∈ Finset.range (a + 1), ((p : ℝ) + (1 - (j : ℝ)) * (t : ℝ)⁻¹))
        Filter.atTop (𝓝 ((p : ℝ) ^ (a + 1))) := by
    have hprod :
        Filter.Tendsto
          (fun t : ℕ ↦ ∏ j ∈ Finset.range (a + 1), ((p : ℝ) + (1 - (j : ℝ)) * (t : ℝ)⁻¹))
          Filter.atTop (𝓝 (∏ _j ∈ Finset.range (a + 1), (p : ℝ))) := by
      refine tendsto_finsetProd (Finset.range (a + 1)) fun j _ ↦ ?_
      have hfac := (tendsto_const_nhds (x := (p : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ) - (j : ℝ))).mul hinv)
      simpa using hfac
    simpa [Finset.prod_const, Finset.card_range] using hprod
  have hq_lim :
      Filter.Tendsto
        (fun t : ℕ ↦ ∏ j ∈ Finset.range (a + 1), ((q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹))
        Filter.atTop (𝓝 ((q : ℝ) ^ (a + 1))) := by
    have hprod :
        Filter.Tendsto
          (fun t : ℕ ↦ ∏ j ∈ Finset.range (a + 1), ((q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹))
          Filter.atTop (𝓝 (∏ _j ∈ Finset.range (a + 1), (q : ℝ))) := by
      refine tendsto_finsetProd (Finset.range (a + 1)) fun j _ ↦ ?_
      have hfac := (tendsto_const_nhds (x := (q : ℝ))).sub
        ((tendsto_const_nhds (x := (j : ℝ))).mul hinv)
      simpa using hfac
    simpa [Finset.prod_const, Finset.card_range] using hprod
  have hden_lim :
      Filter.Tendsto
        (fun t : ℕ ↦
          ((p : ℝ) - (q : ℝ) + (t : ℝ)⁻¹) *
            ∏ j ∈ Finset.range a, ((p : ℝ) + (q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹))
        Filter.atTop (𝓝 (((p : ℝ) - (q : ℝ)) * ((p : ℝ) + (q : ℝ)) ^ a)) := by
    have hd1 :
        Filter.Tendsto (fun t : ℕ ↦ (p : ℝ) - (q : ℝ) + (t : ℝ)⁻¹)
          Filter.atTop (𝓝 ((p : ℝ) - (q : ℝ))) := by
      simpa using (tendsto_const_nhds (x := (p : ℝ) - (q : ℝ))).add hinv
    have hd2 :
        Filter.Tendsto
          (fun t : ℕ ↦ ∏ j ∈ Finset.range a, ((p : ℝ) + (q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹))
          Filter.atTop (𝓝 (((p : ℝ) + (q : ℝ)) ^ a)) := by
      have hprod :
          Filter.Tendsto
            (fun t : ℕ ↦ ∏ j ∈ Finset.range a, ((p : ℝ) + (q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹))
            Filter.atTop (𝓝 (∏ _j ∈ Finset.range a, ((p : ℝ) + (q : ℝ)))) := by
        refine tendsto_finsetProd (Finset.range a) fun j _ ↦ ?_
        have hfac := (tendsto_const_nhds (x := (p : ℝ) + (q : ℝ))).sub
          ((tendsto_const_nhds (x := (j : ℝ))).mul hinv)
        simpa using hfac
      simpa [Finset.prod_const, Finset.card_range] using hprod
    exact hd1.mul hd2
  have hden_ne : ((p : ℝ) - (q : ℝ)) * ((p : ℝ) + (q : ℝ)) ^ a ≠ 0 := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqpR : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
    exact mul_ne_zero (by linarith) (pow_ne_zero a (by linarith))
  have hratio := (hp_lim.sub hq_lim).div hden_lim hden_ne
  refine hratio.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨a + 1, fun t ht ↦ ?_⟩
  have hqle : t * q ≤ t * p := Nat.mul_le_mul_left t hqp.le
  have hqge1 : 1 ≤ t * q := Nat.mul_pos (by omega) hq
  have hpgta : a < t * q := by
    calc
      a < t := by omega
      _ = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * q := Nat.mul_le_mul_left t hq
  have hap : a ≤ t * p := by omega
  split_ifs
  · rw [posetProb_twoRow_b1_of_lt hqle ha hpgta rfl rfl,
      twoRowSkewRatioFormula_eq_prod hqle hpgta]
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htpow : (t : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) ht0
    have hsc1 :
        (∏ j ∈ Finset.range (a + 1), (((t * p : ℕ) : ℝ) + 1 - (j : ℝ))) / (t : ℝ) ^ (a + 1) =
          ∏ j ∈ Finset.range (a + 1), ((p : ℝ) + (1 - (j : ℝ)) * (t : ℝ)⁻¹) := by
      have hpow : (t : ℝ) ^ (a + 1) = ∏ _j ∈ Finset.range (a + 1), (t : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      field_simp
      ring
    have hsc2 :
        (∏ j ∈ Finset.range (a + 1), (((t * q : ℕ) : ℝ) - (j : ℝ))) / (t : ℝ) ^ (a + 1) =
          ∏ j ∈ Finset.range (a + 1), ((q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹) := by
      have hpow : (t : ℝ) ^ (a + 1) = ∏ _j ∈ Finset.range (a + 1), (t : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      field_simp
    have hsc3 :
        ((((t * p : ℕ) : ℝ) - ((t * q : ℕ) : ℝ) + 1) *
            ∏ j ∈ Finset.range a, (((t * p : ℕ) : ℝ) + ((t * q : ℕ) : ℝ) - (j : ℝ))) /
          (t : ℝ) ^ (a + 1) =
          ((p : ℝ) - (q : ℝ) + (t : ℝ)⁻¹) *
            ∏ j ∈ Finset.range a, ((p : ℝ) + (q : ℝ) - (j : ℝ) * (t : ℝ)⁻¹) := by
      have hpow_split : (t : ℝ) ^ (a + 1) = (t : ℝ) * (t : ℝ) ^ a := pow_succ' (t : ℝ) a
      have hpow_a : (t : ℝ) ^ a = ∏ _j ∈ Finset.range a, (t : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow_split, ← div_mul_div_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · push_cast
        field_simp
      · rw [hpow_a, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast
        field_simp
    simp only [Pi.div_apply]
    rw [← hsc1, ← hsc2, ← hsc3, ← sub_div]
    exact div_div_div_cancel_right₀ htpow _ _
  · next h' => exact absurd ⟨hqle, hap, hqge1⟩ h'

/-- Proved rational-ray conjecture (`blocking_ideals.tex:1616-1623`): for `a ≥ 2` and
`1 ≤ q ≤ p`,
`lim_{t → ∞} Pr(P_{(t * p, t * q)}; (0, a - 1) < (1, 0)) =
  (∑ k ∈ Finset.range (a + 1), p ^ (a - k) * q ^ k) / (p + q) ^ a`. -/
theorem tendsto_posetProb_twoRow_b1_ray (a p q : ℕ) (ha : 2 ≤ a) (hq : 1 ≤ q) (hqp : q ≤ p) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : t * q ≤ t * p ∧ a ≤ t * p ∧ 1 ≤ t * q then
          posetProb (CellPoset (twoRowDiagram (t * p) (t * q) h.1))
            ⟨(0, a - 1),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop
      (𝓝 ((∑ k ∈ Finset.range (a + 1), (p : ℝ) ^ (a - k) * (q : ℝ) ^ k) /
        ((p : ℝ) + (q : ℝ)) ^ a)) := by
  by_cases heq : q = p
  · subst heq
    have hmap : Filter.Tendsto (fun t : ℕ ↦ (t * q, t * q)) Filter.atTop (boundedDiffFilter 0) := by
      rw [boundedDiffFilter_def, Filter.tendsto_inf]
      refine ⟨Filter.tendsto_comap_iff.mpr ?_, Filter.tendsto_principal.mpr ?_⟩
      · rw [Filter.tendsto_atTop]
        intro N
        rw [Filter.eventually_atTop]
        exact ⟨N, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_right t hq)⟩
      · exact Filter.Eventually.of_forall fun t ↦ ⟨le_rfl, by omega⟩
    have hlim := (tendsto_posetProb_twoRow_b1_boundedDiff a 0 ha).comp hmap
    have hsum_eq :
        (∑ k ∈ Finset.range (a + 1), (q : ℝ) ^ (a - k) * (q : ℝ) ^ k) /
            ((q : ℝ) + (q : ℝ)) ^ a =
          ((a : ℝ) + 1) / (2 : ℝ) ^ a := by
      have hcongr :
          ∑ k ∈ Finset.range (a + 1), (q : ℝ) ^ (a - k) * (q : ℝ) ^ k =
            ∑ _k ∈ Finset.range (a + 1), (q : ℝ) ^ a := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqa : (q : ℝ) ^ a ≠ 0 := pow_ne_zero a hq0
      have h2q : ((q : ℝ) + (q : ℝ)) ^ a = (2 : ℝ) ^ a * (q : ℝ) ^ a := by
        rw [← two_mul, mul_pow]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h2q, Nat.cast_add,
        Nat.cast_one]
      field_simp
    rw [hsum_eq]
    exact hlim
  · have hlt : q < p := lt_of_le_of_ne hqp heq
    have hlim := tendsto_posetProb_twoRow_b1_ray_of_lt a p q ha hq hlt
    have hdiff_ne : (p : ℝ) - (q : ℝ) ≠ 0 := by
      have hltR : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have hsum_ne : ((p : ℝ) + (q : ℝ)) ^ a ≠ 0 := by
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hltR : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hlt
      exact pow_ne_zero a (by linarith)
    have hrat_eq :
        ((p : ℝ) ^ (a + 1) - (q : ℝ) ^ (a + 1)) /
            (((p : ℝ) - (q : ℝ)) * ((p : ℝ) + (q : ℝ)) ^ a) =
          (∑ k ∈ Finset.range (a + 1), (p : ℝ) ^ (a - k) * (q : ℝ) ^ k) /
            ((p : ℝ) + (q : ℝ)) ^ a := by
      rw [← sub_mul_geom_sum_rev (p : ℝ) (q : ℝ) a]
      field_simp
    rwa [hrat_eq] at hlim

/-- Section 4.4.1 (`blocking_ideals.tex:1624`): specializing the rational-ray limit formula at
`p = q = 1` recovers `(a + 1) / 2 ^ a`. -/
theorem twoRow_b1_ray_sum_one_one (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), (1 : ℝ) ^ (a - k) * (1 : ℝ) ^ k) / ((1 : ℝ) + 1) ^ a =
      ((a : ℝ) + 1) / (2 : ℝ) ^ a := by
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  norm_num

/-- Proved conjecture (`a2-conj`, `blocking_ideals.tex:1502-1507`): for `1 ≤ q ≤ p`,
`lim_{t → ∞} c(t * p, t * q) = (p ^ 2 + p * q + q ^ 2) / (p + q) ^ 2`. -/
theorem tendsto_posetProb_twoRow_a2_b1_ray (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : t * q ≤ t * p ∧ 2 ≤ t * p ∧ 1 ≤ t * q then
          posetProb (CellPoset (twoRowDiagram (t * p) (t * q) h.1))
            ⟨(0, 1),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0),
              (mem_twoRowDiagram (t * p) (t * q) h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop
      (𝓝 (((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2)) := by
  have hlim := tendsto_posetProb_twoRow_b1_ray 2 p q le_rfl hq hqp
  have hsum :
      (∑ k ∈ Finset.range (2 + 1), (p : ℝ) ^ (2 - k) * (q : ℝ) ^ k) / ((p : ℝ) + (q : ℝ)) ^ 2 =
        ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.reduceSub, pow_one, Nat.sub_self, one_mul]
  rwa [hsum] at hlim

/-- Sharp repair for `Example ex-skewlimit` (`blocking_ideals.tex:1609-1613`,
`arXiv:2501.11073v5`): for `a ≥ 2`, along the `(2t, t)` ray,
`lim_{t → ∞} Pr(P_{(2t, t)}; (0, a - 1) < (1, 0)) = (2 ^ (a + 1) - 1) * 3 ^ (-a)`. -/
theorem tendsto_posetProb_twoRow_b1_two_one (a : ℕ) (ha : 2 ≤ a) :
    Filter.Tendsto
      (fun t : ℕ ↦
        if h : a ≤ 2 * t ∧ 1 ≤ t then
          posetProb (CellPoset (twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))))
            ⟨(0, a - 1),
              (mem_twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))
                (0, a - 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
            ⟨(1, 0),
              (mem_twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))
                (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
        else 0)
      Filter.atTop
      (𝓝 (((2 : ℝ) ^ (a + 1) - 1) * (3 : ℝ) ^ (-(a : ℤ)))) := by
  have hlim := tendsto_posetProb_twoRow_b1_ray_of_lt a 2 1 ha le_rfl (by omega)
  have hrhs :
      (((2 : ℕ) : ℝ) ^ (a + 1) - ((1 : ℕ) : ℝ) ^ (a + 1)) /
          ((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) ^ a) =
        ((2 : ℝ) ^ (a + 1) - 1) * (3 : ℝ) ^ (-(a : ℤ)) := by
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [one_pow, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, show (2 : ℝ) + 1 = 3 by norm_num,
      div_eq_mul_inv, ← zpow_natCast (3 : ℝ) a, ← zpow_neg]
  rw [hrhs] at hlim
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨a + 1, fun t ht ↦ ?_⟩
  split_ifs with h1 h2
  · rw [posetProb_twoRow_b1_of_lt h1.1 ha (by omega) rfl rfl,
      posetProb_twoRow_b1_of_lt (Nat.le_mul_of_pos_left t (by omega)) ha (by omega) rfl rfl,
      Nat.mul_comm t 2, Nat.mul_one]
  · exact absurd ⟨by omega, by omega⟩ h2
  · exact absurd ⟨by omega, by omega, by omega⟩ h1
  · rfl

/-- Counterexample for `Example ex-skewlimit` (`blocking_ideals.tex:1611`, `arXiv:2501.11073v5`):
the compiled LaTeX prints `(2^{{a+1} - 1})3^{-a}`, grouping `-1` inside the exponent of `2`, so
at `a = 2` it evaluates to `4 / 9`, whereas the true limit of `Pr(P_{(2t, t)}; (0, 1) < (1, 0))`
is `(2 ^ (2 + 1) - 1) * 3 ^ (-2) = 7 / 9`. -/
theorem erratum_ex_skewlimit_counterexample :
    (2 : ℝ) ^ ((2 + 1 : ℕ) - 1) * (3 : ℝ) ^ (-(2 : ℤ)) = 4 / 9 ∧
      ((2 : ℝ) ^ (2 + 1) - 1) * (3 : ℝ) ^ (-(2 : ℤ)) = 7 / 9 ∧
      (2 : ℝ) ^ ((2 + 1 : ℕ) - 1) * (3 : ℝ) ^ (-(2 : ℤ)) ≠
        ((2 : ℝ) ^ (2 + 1) - 1) * (3 : ℝ) ^ (-(2 : ℤ)) ∧
      ¬ Filter.Tendsto
          (fun t : ℕ ↦
            if h : 2 ≤ 2 * t ∧ 1 ≤ t then
              posetProb
                (CellPoset (twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))))
                ⟨(0, 1),
                  (mem_twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))
                    (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
                ⟨(1, 0),
                  (mem_twoRowDiagram (2 * t) t (Nat.le_mul_of_pos_left t (by omega))
                    (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
            else 0)
          Filter.atTop
          (𝓝 ((2 : ℝ) ^ ((2 + 1 : ℕ) - 1) * (3 : ℝ) ^ (-(2 : ℤ)))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique (tendsto_posetProb_twoRow_b1_two_one 2 le_rfl) hbad
  norm_num at heq

private lemma int_dvd_five_of_sq_dvd {y : ℤ} (hy : (y ^ 2) % 5 = 0) : (5 : ℤ) ∣ y := by
  have hmod : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · exact Int.dvd_of_emod_eq_zero h
  · have hsq : y ^ 2 % 5 = (y % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
    rw [h] at hsq; omega
  · have hsq : y ^ 2 % 5 = (y % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
    rw [h] at hsq; omega
  · have hsq : y ^ 2 % 5 = (y % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
    rw [h] at hsq; omega
  · have hsq : y ^ 2 % 5 = (y % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
    rw [h] at hsq; omega

private lemma int_sq_ne_five_mul_sq :
    ∀ n : ℕ, ∀ x : ℤ, 1 ≤ n → x ^ 2 ≠ 5 * (n : ℤ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hEq
    have hx5 : (5 : ℤ) ∣ x := int_dvd_five_of_sq_dvd (by rw [hEq]; omega)
    rcases hx5 with ⟨x', rfl⟩
    have hn5_sq : (n : ℤ) ^ 2 = 5 * x' ^ 2 := by linarith
    have hn5 : (5 : ℤ) ∣ (n : ℤ) := int_dvd_five_of_sq_dvd (by rw [hn5_sq]; omega)
    rcases hn5 with ⟨n', hn'⟩
    have hn'_pos : 1 ≤ n'.natAbs := by omega
    have hn'_lt : n'.natAbs < n := by omega
    have hcast : (n : ℤ) = 5 * (n'.natAbs : ℤ) := by omega
    rw [hcast] at hn5_sq
    exact ih n'.natAbs hn'_lt x' hn'_pos (by linarith)

/-- Sharp identity and range (`[3/4, 1)`) for the rational-slope limit in `Example example-a2`
(`blocking_ideals.tex:1506-1509`, `arXiv:2501.11073v5`): for all `1 ≤ q ≤ p`,
`(p ^ 2 + p * q + q ^ 2) / (p + q) ^ 2 = 3 / 4 + ((p - q) / (p + q)) ^ 2 / 4` and lies in
`Set.Ico (3 / 4 : ℝ) 1`. -/
theorem twoRow_a2_b1_ray_eq_three_quarters_add {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 =
        3 / 4 + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 2 / 4 ∧
      (3 / 4 : ℝ) ≤
        ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 ∧
      ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 < 1 := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  have hden0 : (p : ℝ) + (q : ℝ) ≠ 0 := by linarith
  have hden2 : 0 < ((p : ℝ) + (q : ℝ)) ^ 2 := sq_pos_of_ne_zero hden0
  have hid :
      ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 =
        3 / 4 + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 2 / 4 := by
    field_simp
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hsq : 0 ≤ (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 2 / 4 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    linarith
  · rw [div_lt_one hden2]
    nlinarith

/-- Counterexample for the rational-values claim in `Example example-a2`
(`blocking_ideals.tex:1508-1509`, `arXiv:2501.11073v5`): although the text states that the limit
of `c(t * p, t * q)` along a line with rational slope can take *any* rational value in
`[3 / 4, 1]`, the rational `4 / 5 ∈ [3 / 4, 1]` (as well as `1`) is never attained by
`(p ^ 2 + p * q + q ^ 2) / (p + q) ^ 2` for any integers `1 ≤ q ≤ p`. -/
theorem erratum_a2_conj_range_counterexample :
    (3 / 4 : ℝ) ≤ 4 / 5 ∧ (4 / 5 : ℝ) ≤ 1 ∧
      (∀ p q : ℕ, 1 ≤ q → q ≤ p →
        ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 ≠ 4 / 5) ∧
      (∀ p q : ℕ, 1 ≤ q → q ≤ p →
        ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 ≠ 1) ∧
      (∀ p q : ℕ, 1 ≤ q → q ≤ p →
        ¬ Filter.Tendsto
          (fun t : ℕ ↦
            if h : t * q ≤ t * p ∧ 2 ≤ t * p ∧ 1 ≤ t * q then
              posetProb (CellPoset (twoRowDiagram (t * p) (t * q) h.1))
                ⟨(0, 1),
                  (mem_twoRowDiagram (t * p) (t * q) h.1 (0, 1)).mpr (Or.inl ⟨rfl, by omega⟩)⟩
                ⟨(1, 0),
                  (mem_twoRowDiagram (t * p) (t * q) h.1 (1, 0)).mpr (Or.inr ⟨rfl, by omega⟩)⟩
            else 0)
          Filter.atTop (𝓝 (4 / 5 : ℝ))) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro p q hq hqp hEq
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
    have hden0 : ((p : ℝ) + (q : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hreal :
        (2 * (p : ℝ) - 3 * (q : ℝ)) ^ 2 = 5 * (q : ℝ) ^ 2 := by
      field_simp at hEq
      linarith
    have hint : (2 * (p : ℤ) - 3 * (q : ℤ)) ^ 2 = 5 * (q : ℤ) ^ 2 := by
      exact_mod_cast hreal
    exact int_sq_ne_five_mul_sq q (2 * (p : ℤ) - 3 * (q : ℤ)) hq hint
  · intro p q hq hqp
    exact (twoRow_a2_b1_ray_eq_three_quarters_add hq hqp).2.2.ne
  · intro p q hq hqp hbad
    have heq := tendsto_nhds_unique (tendsto_posetProb_twoRow_a2_b1_ray p q hq hqp) hbad
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
    have hden0 : ((p : ℝ) + (q : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hreal : (2 * (p : ℝ) - 3 * (q : ℝ)) ^ 2 = 5 * (q : ℝ) ^ 2 := by
      field_simp at heq
      linarith
    have hint : (2 * (p : ℤ) - 3 * (q : ℤ)) ^ 2 = 5 * (q : ℤ) ^ 2 := by
      exact_mod_cast hreal
    exact int_sq_ne_five_mul_sq q (2 * (p : ℤ) - 3 * (q : ℤ)) hq hint

/-- Sharp repair for the range claim in `Example example-a2` (`blocking_ideals.tex:1508-1509`,
`arXiv:2501.11073v5`): the rational-slope limits `(p ^ 2 + p * q + q ^ 2) / (p + q) ^ 2` for
coprime `1 ≤ q ≤ p` are dense in `[3 / 4, 1]`. -/
theorem twoRow_a2_b1_ray_dense (x : ℝ) (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ Nat.Coprime p q ∧
      |((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) ^ 2 - x| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) 2)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinv_lt : 1 / (N : ℝ) < ε := by
    have h1 : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact (div_lt_comm₀ hNpos hε).mpr h1
  let s : ℕ → ℝ := fun k ↦ 3 / 4 + ((k : ℝ) / (N : ℝ)) ^ 2 / 4
  have hstep_bound : ∀ k : ℕ, k < N → 0 ≤ s (k + 1) - s k ∧ s (k + 1) - s k < 1 / (N : ℝ) := by
    intro k hk
    have hk1R : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    have hk0R : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff : s (k + 1) - s k = (2 * (k : ℝ) + 1) / (4 * (N : ℝ) ^ 2) := by
      simp only [s]
      push_cast
      field_simp
      ring
    have hden_pos : 0 < 4 * (N : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hNpos.ne')
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      exact div_nonneg (by linarith) hden_pos.le
    · rw [hdiff, div_lt_div_iff₀ hden_pos hNpos]
      nlinarith
  have hs0 : s 0 = 3 / 4 := by simp [s]
  have hsN : s N = 1 := by
    simp only [s]
    rw [div_self hNpos.ne']
    norm_num
  have hex_k : ∃ k : ℕ, k < N ∧ |s k - x| < ε := by
    rcases lt_or_eq_of_le hx1 with hxlt | rfl
    · have hfind : ∀ m : ℕ, x < s m → ∃ k < m, s k ≤ x ∧ x < s (k + 1) := by
        intro m
        induction m with
        | zero => intro hlt; linarith
        | succ m ih =>
          intro hlt
          by_cases hm : s m ≤ x
          · exact ⟨m, Nat.lt_succ_self m, hm, hlt⟩
          · obtain ⟨k, hk, h1, h2⟩ := ih (not_le.mp hm)
            exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      obtain ⟨k, hkN, h1, h2⟩ := hfind N (by rwa [hsN])
      refine ⟨k, hkN, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      linarith [(hstep_bound k hkN).2]
    · refine ⟨N - 1, by omega, ?_⟩
      have hstep := hstep_bound (N - 1) (by omega)
      have hsucc : N - 1 + 1 = N := by omega
      rw [hsucc, hsN] at hstep
      rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hstep.1)), neg_sub]
      linarith [hstep.2]
  obtain ⟨k, hkN, hkx⟩ := hex_k
  let p0 : ℕ := N + k
  let q0 : ℕ := N - k
  let d : ℕ := Nat.gcd p0 q0
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p0 (by omega)
  have hd_dvd_p : d ∣ p0 := Nat.gcd_dvd_left p0 q0
  have hd_dvd_q : d ∣ q0 := Nat.gcd_dvd_right p0 q0
  refine ⟨p0 / d, q0 / d, ?_, ?_, Nat.coprime_div_gcd_div_gcd hd_pos, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_q) hd_pos
  · exact Nat.div_le_div_right (by omega)
  · have hq_sub : (q0 : ℝ) = (N : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hkN.le]
    have hp_add : (p0 : ℝ) = (N : ℝ) + (k : ℝ) := by
      push_cast [p0]
      rfl
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hpd : ((p0 / d : ℕ) : ℝ) = (p0 : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd_p hdR
    have hqd : ((q0 / d : ℕ) : ℝ) = (q0 : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd_q hdR
    have hval :
        (((p0 / d : ℕ) : ℝ) ^ 2 + ((p0 / d : ℕ) : ℝ) * ((q0 / d : ℕ) : ℝ) +
            ((q0 / d : ℕ) : ℝ) ^ 2) / (((p0 / d : ℕ) : ℝ) + ((q0 / d : ℕ) : ℝ)) ^ 2 = s k := by
      rw [hpd, hqd, hp_add, hq_sub]
      simp only [s]
      field_simp [hdR, hNpos.ne']
      ring
    rwa [hval]

end

end Papers.arxiv_2501_11073
