module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2507_14460.CompositionsAndSimplex

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integration of Monomials, Power Series, and Successive Differences on the $k$-Simplex

This module formalizes Section 3 of Rafael Díaz, *A Continuous Analogue for Young Diagrams*
(`arXiv:2507.14460v1`) in Lean 4 with standard Lean axioms, building on the ordered $k$-simplex
$\Delta^k_x$ and recursive simplex integration formalized in
`Papers.arxiv_2507_14460.CompositionsAndSimplex`.

## Main declarations

- `Papers.arxiv_2507_14460.divPow`,
  `Papers.arxiv_2507_14460.integral_orderedSimplex_monomial`, and
  `Papers.arxiv_2507_14460.integral_orderedSimplex_divPow`: Lemma 1 evaluating ordinary and
  divided-power monomial integrals on $\Delta^k_x$.
- `Papers.arxiv_2507_14460.discreteT`,
  `Papers.arxiv_2507_14460.integral_orderedSimplex_prod`, and
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_prod`: Example 2 evaluating products
  of coordinates on $\Delta^k_x$ and their exponential generating series $e^{x^2/2} - 1$.
- `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_series`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_series_grouped`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_divPow_series`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_divPow_series_grouped`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_coord_series`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_antideriv`,
  `Papers.arxiv_2507_14460.iterate_intervalIntegral_eq_integral_orderedSimplex`, and
  `Papers.arxiv_2507_14460.hasSum_iterate_intervalIntegral_divPow`: Theorem 3 and Example 4 for
  term-by-term integration of multivariate and single-coordinate power series and $k$-fold
  antiderivatives.
- `Papers.arxiv_2507_14460.stepDiff`,
  `Papers.arxiv_2507_14460.integral_orderedSimplex_stepDiff_monomial`,
  `Papers.arxiv_2507_14460.integral_orderedSimplex_stepDiff_divPow`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_stepDiff_series`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_stepDiff_series_grouped`,
  `Papers.arxiv_2507_14460.hasSum_integral_orderedSimplex_stepDiff_divPow_series_grouped`,
  `Papers.arxiv_2507_14460.discreteU`, and
  `Papers.arxiv_2507_14460.continuousV`: Lemma 5, Theorem 6, and Example 7 for successive
  differences on $\Delta^k_x$.

## Source correspondence

- Section 3 (`cafd.tex`, lines 102–221): Lemma 1, Example 2, Theorem 3,
  Example 4, Lemma 5, Theorem 6, and Example 7.

## Formalization Notes

- Example 7 (`cafd.tex`, line 212): printed recursion
  $U_{k+1, n} = \sum_{i=k+1}^{n-1} (n-i) T_{k, i}$ uses $T_{k,i}$ in place of $U_{k,i}$
  (corrected in `discreteU_succ`).
-/

public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval

private lemma continuous_prod_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∏ i, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
  exact h Finset.univ

private lemma abs_prod_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    |∏ i ∈ s, g i| = ∏ i ∈ s, |g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, abs_mul, ih]

private lemma prod_abs_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ g i) : (∏ i ∈ s, |f i|) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    exact mul_le_mul h1 (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) ((abs_nonneg _).trans h1)

private lemma one_le_prod_nat_factorial {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (1 : ℝ) ≤ ∏ i ∈ s, ((a i).factorial : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos _)) ih

private lemma hasSum_pos_terms_of_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then x ^ k / (k.factorial : ℝ) else 0) (Real.exp x - 1) := by
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_single 0 (fun _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hb)
  refine (hexp.sub h0).congr_fun fun k ↦ ?_
  cases k <;> simp

/-! ### Section 3: Integrals on the $k$-Simplex $\Delta^k_x$ -/

/-- Divided power $x^{(a)} := x^a / a!$. -/
@[expose] noncomputable def divPow (x : ℝ) (a : ℕ) : ℝ := x ^ a / (a.factorial : ℝ)

theorem divPow_def (x : ℝ) (a : ℕ) : divPow x a = x ^ a / (a.factorial : ℝ) := rfl

@[simp] theorem divPow_zero (x : ℝ) : divPow x 0 = 1 := by simp [divPow]

/-- Product identity $x^{(a)} x^{(b)} = \binom{a + b}{b} x^{(a + b)}$. -/
theorem divPow_mul_divPow (x : ℝ) (a b : ℕ) :
    divPow x a * divPow x b = ((a + b).choose b : ℝ) * divPow x (a + b) := by
  simp only [divPow]
  have hchoose : (((a + b).choose b * (a.factorial * b.factorial) : ℕ) : ℝ) =
      ((a + b).factorial : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
    rw [Nat.add_sub_cancel_right, mul_assoc, mul_comm b.factorial a.factorial] at h1
    exact_mod_cast h1
  have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab : ((a + b).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  rw [pow_add]; field_simp; push_cast at hchoose
  linarith [mul_comm (x ^ a * x ^ b)
    (((a + b).choose b : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)),
    congrArg (fun c : ℝ ↦ x ^ a * x ^ b * c) hchoose]

/-- Partial prefix sum $|a|_i = \sum_{j \le i} a_j$. -/
@[expose] def prefixSum {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : ℕ := ∑ j ∈ Finset.Iic i, a j

theorem prefixSum_def {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    prefixSum a i = ∑ j ∈ Finset.Iic i, a j := rfl

/-- Total degree $|a| = \sum_{j} a_j$. -/
@[expose] def totalDeg {k : ℕ} (a : Fin k → ℕ) : ℕ := ∑ j, a j

theorem totalDeg_def {k : ℕ} (a : Fin k → ℕ) : totalDeg a = ∑ j, a j := rfl

private lemma totalDeg_snoc {k : ℕ} (b : Fin k → ℕ) (m : ℕ) :
    totalDeg (Fin.snoc b m) = totalDeg b + m := by simp [totalDeg, Fin.sum_univ_castSucc]

private lemma prefixSum_snoc_castSucc {k : ℕ} (b : Fin k → ℕ) (m : ℕ) (i : Fin k) :
    prefixSum (Fin.snoc b m) i.castSucc = prefixSum b i := by
  simp only [prefixSum]
  refine (Finset.sum_bij (s := Finset.Iic i) (t := Finset.Iic i.castSucc)
    (f := fun j : Fin k ↦ b j) (g := fun j : Fin (k + 1) ↦ (Fin.snoc b m : Fin (k + 1) → ℕ) j)
    (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
  · intro j hj; exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hj))
  · intro _ _ _ _ h; exact Fin.castSucc_injective k h
  · intro j hj
    have hjle : j.val ≤ i.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
    refine ⟨⟨j.val, Nat.lt_of_le_of_lt hjle i.isLt⟩,
      Finset.mem_Iic.mpr (Fin.le_def.mpr hjle), Fin.ext rfl⟩
  · intro j _; simp only [Fin.snoc_castSucc]

private lemma prefixSum_snoc_last {k : ℕ} (b : Fin k → ℕ) (m : ℕ) :
    prefixSum (Fin.snoc b m) (Fin.last k) = totalDeg b + m := by
  have hall : Finset.Iic (Fin.last k) = Finset.univ := by ext j; simp [Fin.le_last]
  rw [prefixSum, hall]; exact totalDeg_snoc b m

/-- Integration of ordinary monomials on $\Delta^k_x$: for $k \in \mathbb{N}$,
$a \in \mathbb{N}^k$, and $x \ge 0$,
$\int_{\Delta^k_x} u_1^{a_1} \cdots u_k^{a_k}\,du = \frac{x^{|a|+k}}{\prod_{i=1}^k (|a|_i + i)}$. -/
theorem integral_orderedSimplex_monomial (k : ℕ) (a : Fin k → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in orderedSimplex k x, ∏ i, u i ^ a i) =
      x ^ (totalDeg a + k) / ∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ) := by
  induction k generalizing x with
  | zero =>
    have h1 : (fun u : Fin 0 → ℝ ↦ ∏ i, u i ^ a i) = fun _ ↦ (1 : ℝ) := by ext; simp
    have huniv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by ext; simp
      rw [hpi, MeasureTheory.volume_pi_pi]; simp
    rw [h1, orderedSimplex_zero, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    simp [MeasureTheory.Measure.real, huniv, totalDeg]
  | succ k ih =>
    let b : Fin k → ℕ := Fin.init a
    let m : ℕ := a (Fin.last k)
    have ha : a = Fin.snoc b m := (Fin.snoc_init_self a).symm
    have hcont : Continuous fun u : Fin (k + 1) → ℝ ↦ ∏ i, u i ^ a i :=
      continuous_prod_univ (fun i (u : Fin (k + 1) → ℝ) ↦ u i ^ a i) fun i ↦
        (continuous_apply i).pow (a i)
    rw [integral_orderedSimplex_succ k hx hcont]
    have hcongr : ∀ t ∈ Set.uIcc 0 x,
        (∫ v in orderedSimplex k t, ∏ i : Fin (k + 1), Fin.snoc v t i ^ a i) =
          (t ^ (totalDeg b + k) / ∏ i : Fin k, ((prefixSum b i + i.val + 1 : ℕ) : ℝ)) *
            t ^ m := by
      intro t ht; rw [Set.uIcc_of_le hx] at ht
      have hprod : ∀ v : Fin k → ℝ,
          (∏ i : Fin (k + 1), Fin.snoc v t i ^ a i) = (∏ i : Fin k, v i ^ b i) * t ^ m := by
        intro v; rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, b, m, Fin.init_def]
      simp_rw [hprod, MeasureTheory.integral_mul_const, ih b ht.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hsimp : ∀ t : ℝ,
        (t ^ (totalDeg b + k) / ∏ i : Fin k, ((prefixSum b i + i.val + 1 : ℕ) : ℝ)) * t ^ m =
          (∏ i : Fin k, ((prefixSum b i + i.val + 1 : ℕ) : ℝ))⁻¹ * t ^ (totalDeg b + k + m) := by
      intro t; rw [pow_add]; ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [ha, totalDeg_snoc, Fin.prod_univ_castSucc]
    simp_rw [prefixSum_snoc_castSucc, Fin.val_castSucc]; rw [prefixSum_snoc_last]
    have hadd : totalDeg b + m + (k + 1) = totalDeg b + k + m + 1 := by omega
    have hadd' : totalDeg b + m + (Fin.last k).val + 1 = totalDeg b + k + m + 1 := by simp; omega
    rw [hadd, hadd']
    have hden1 : (∏ i : Fin k, ((prefixSum b i + i.val + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by omega)
    have hden2 : ((totalDeg b + k + m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at hden2 ⊢; field_simp

private lemma prod_choose_mul_factorial_eq (k : ℕ) (a : Fin k → ℕ) :
    (∏ i : Fin k, (prefixSum a i + i.val).choose (a i)) *
      (∏ i : Fin k, (a i).factorial) *
      (∏ i : Fin k, (prefixSum a i + i.val + 1)) = (totalDeg a + k).factorial := by
  induction k with
  | zero => simp [totalDeg]
  | succ k ih =>
    let b : Fin k → ℕ := Fin.init a
    let m : ℕ := a (Fin.last k)
    have ha : a = Fin.snoc b m := (Fin.snoc_init_self a).symm
    rw [ha]
    simp only [Fin.prod_univ_castSucc, prefixSum_snoc_castSucc, Fin.val_castSucc,
      prefixSum_snoc_last, Fin.snoc_castSucc, Fin.snoc_last, totalDeg_snoc, Fin.val_last]
    have hchoose : (totalDeg b + m + k).choose m * m.factorial *
        (totalDeg b + k).factorial = (totalDeg b + m + k).factorial := by
      have hsub : totalDeg b + k + m - m = totalDeg b + k := by omega
      have hcomm : totalDeg b + k + m = totalDeg b + m + k := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m (totalDeg b + k))
      rw [hsub, hcomm] at h1; exact h1
    calc
      ((∏ i, (prefixSum b i + i.val).choose (b i)) * (totalDeg b + m + k).choose m) *
        ((∏ i, (b i).factorial) * m.factorial) *
        ((∏ i, (prefixSum b i + i.val + 1)) * (totalDeg b + m + k + 1))
        = ((∏ i, (prefixSum b i + i.val).choose (b i)) *
            (∏ i, (b i).factorial) * (∏ i, (prefixSum b i + i.val + 1))) *
          ((totalDeg b + m + k).choose m * m.factorial) * (totalDeg b + m + k + 1) := by ring
      _ = ((totalDeg b + m + k).choose m * m.factorial *
            (totalDeg b + k).factorial) * (totalDeg b + m + k + 1) := by rw [ih b]; ring
      _ = (totalDeg b + m + k).factorial * (totalDeg b + m + k + 1) := by rw [hchoose]
      _ = (totalDeg b + m + (k + 1)).factorial := by
          have h1 : totalDeg b + m + (k + 1) = (totalDeg b + m + k) + 1 := by omega
          rw [h1, Nat.factorial_succ, mul_comm]

private lemma prod_choose_mul_factorial_cast_eq (k : ℕ) (a : Fin k → ℕ) :
    ((∏ i : Fin k, ((prefixSum a i + i.val).choose (a i) : ℝ)) *
      (∏ i : Fin k, ((a i).factorial : ℝ)) *
      (∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ))) =
      ((totalDeg a + k).factorial : ℝ) := by
  exact_mod_cast prod_choose_mul_factorial_eq k a

/-- Integration of divided-power monomials on $\Delta^k_x$: for $k \in \mathbb{N}$,
$a \in \mathbb{N}^k$, and $x \ge 0$,
$\int_{\Delta^k_x} u_1^{(a_1)} \cdots u_k^{(a_k)}\,du =
\prod_{i=1}^k \binom{|a|_i + i - 1}{a_i}\, x^{(|a|+k)}$. -/
theorem integral_orderedSimplex_divPow (k : ℕ) (a : Fin k → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in orderedSimplex k x, ∏ i, divPow (u i) (a i)) =
      (∏ i : Fin k, ((prefixSum a i + i.val).choose (a i) : ℝ)) *
        divPow x (totalDeg a + k) := by
  have hprod : (fun u : Fin k → ℝ ↦ ∏ i, divPow (u i) (a i)) =
      fun u ↦ (∏ i, ((a i).factorial : ℝ))⁻¹ * (∏ i, u i ^ a i) := by
    ext u; simp only [divPow, div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hprod]
  simp_rw [MeasureTheory.integral_const_mul, integral_orderedSimplex_monomial k a hx, divPow]
  have h1 : (∏ i : Fin k, ((a i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((totalDeg a + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linarith [congrArg (fun c : ℝ ↦ x ^ (totalDeg a + k) * c)
    (prod_choose_mul_factorial_cast_eq k a)]

/-! ### Example 2: Products of Coordinates -/

/-- Discrete sums $T_{k,n} = \sum_{0 < n_1 < \dots < n_k < n} n_1 \cdots n_k$. -/
@[expose] def discreteT (k n : ℕ) : ℕ := ∑ u ∈ (Finset.Ioo 0 n).powersetCard k, ∏ m ∈ u, m

theorem discreteT_def (k n : ℕ) :
    discreteT k n = ∑ u ∈ (Finset.Ioo 0 n).powersetCard k, ∏ m ∈ u, m := rfl

/-- Base case $T_{1,n} = n(n-1)/2$. -/
theorem discreteT_one (n : ℕ) : discreteT 1 n = n * (n - 1) / 2 := by
  rw [discreteT_def, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  have hioo : ∑ m ∈ Finset.Ioo 0 n, m = ∑ m ∈ Finset.range n, m := by
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ioo.mp hm).2)
      (fun m hm hnot ↦ ?_)
    rw [Finset.mem_range] at hm; rw [Finset.mem_Ioo] at hnot
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  rw [hioo, Finset.sum_range_id]

/-- Recursion $T_{k+1,n} = \sum_{i=k+1}^{n-1} i\, T_{k,i}$. -/
theorem discreteT_succ (k n : ℕ) :
    discreteT (k + 1) n = ∑ i ∈ Finset.Icc (k + 1) (n - 1), i * discreteT k i := by
  rw [discreteT_def]
  let maxOrZero : Finset ℕ → ℕ := fun u ↦ if h : u.Nonempty then u.max' h else 0
  have hfiber : ∀ u ∈ (Finset.Ioo 0 n).powersetCard (k + 1),
      maxOrZero u ∈ Finset.Icc (k + 1) (n - 1) := fun u hu ↦ by
    rcases Finset.mem_powersetCard.mp hu with ⟨hsub, hcard⟩
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [maxOrZero]; split_ifs; set i := u.max' ‹u.Nonempty›
    have hioo := Finset.mem_Ioo.mp (hsub (Finset.max'_mem u ‹u.Nonempty›))
    have hsub_icc : u ⊆ Finset.Icc 1 i := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ioo.mp (hsub hm)).1, Finset.le_max' u m hm⟩
    have hle_i : k + 1 ≤ i := by
      calc k + 1 = u.card := hcard.symm
        _ ≤ (Finset.Icc 1 i).card := Finset.card_le_card hsub_icc
        _ = i := Nat.card_Icc 1 i
    exact Finset.mem_Icc.mpr ⟨hle_i, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := maxOrZero) hfiber]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Icc.mp hi
  rw [discreteT_def, Finset.mul_sum]
  refine Finset.sum_bij (fun u _ ↦ u.erase i) ?_ ?_ ?_ ?_
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_pc, hmax⟩
    rcases Finset.mem_powersetCard.mp hu_pc with ⟨hsub, hcard⟩
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [maxOrZero] at hmax; split_ifs at hmax
    have himem : i ∈ u := hmax ▸ Finset.max'_mem u ‹u.Nonempty›
    rw [Finset.mem_powersetCard]
    refine ⟨fun m hm ↦ ?_, by rw [Finset.card_erase_of_mem himem, hcard]; simp⟩
    rcases Finset.mem_erase.mp hm with ⟨_, hmu⟩
    have hle : m ≤ i := hmax ▸ Finset.le_max' u m hmu
    exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hsub hmu)).1, by omega⟩
  · intro u₁ hu₁ u₂ hu₂ herase
    rcases Finset.mem_filter.mp hu₁ with ⟨hu₁_pc, hmax₁⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨hu₂_pc, hmax₂⟩
    have hne₁ : u₁.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hu₁_pc).2]; omega)
    have hne₂ : u₂.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hu₂_pc).2]; omega)
    dsimp only [maxOrZero] at hmax₁ hmax₂; split_ifs at hmax₁ hmax₂
    have h1 := Finset.insert_erase (hmax₁ ▸ Finset.max'_mem u₁ ‹u₁.Nonempty›)
    have h2 := Finset.insert_erase (hmax₂ ▸ Finset.max'_mem u₂ ‹u₂.Nonempty›)
    rw [← h1, ← h2, herase]
  · intro v hv; rcases Finset.mem_powersetCard.mp hv with ⟨hv_sub, hv_card⟩
    have hi_notin : i ∉ v := fun hmem ↦ (Finset.mem_Ioo.mp (hv_sub hmem)).2.false
    refine ⟨insert i v, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
      Finset.erase_insert hi_notin⟩
    · intro m hm; rcases Finset.mem_insert.mp hm with rfl | hmv
      · exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Ioo.mp (hv_sub hmv) with ⟨hm0, hmi⟩
        exact Finset.mem_Ioo.mpr ⟨hm0, by omega⟩
    · rw [Finset.card_insert_of_notMem hi_notin, hv_card]
    · have hne_ins : (insert i v).Nonempty := Finset.insert_nonempty i v
      dsimp only [maxOrZero]; split_ifs
      refine (Finset.max'_eq_iff (insert i v) hne_ins i).mpr
        ⟨Finset.mem_insert_self i v, fun m hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmv
      · exact le_rfl
      · exact (Finset.mem_Ioo.mp (hv_sub hmv)).2.le
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_pc, hmax⟩
    have hne : u.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hu_pc).2]; omega)
    dsimp only [maxOrZero] at hmax; split_ifs at hmax
    exact (Finset.mul_prod_erase u id (hmax ▸ Finset.max'_mem u ‹u.Nonempty›)).symm

/-- Continuous analogue of $T_{k,n}$:
$\int_{\Delta^k_x} u_1 \cdots u_k\,du = \frac{(x^2/2)^k}{k!}$. -/
theorem integral_orderedSimplex_prod (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in orderedSimplex k x, ∏ i, u i) = (x ^ 2 / 2) ^ k / (k.factorial : ℝ) := by
  have h1 : (fun u : Fin k → ℝ ↦ ∏ i, u i) = fun u ↦ ∏ i, u i ^ (1 : ℕ) := by ext u; simp
  rw [h1, integral_orderedSimplex_monomial k (fun _ ↦ 1) hx]
  have htot : totalDeg (fun _ : Fin k ↦ 1) = k := by simp [totalDeg]
  have hpref : ∀ i : Fin k, prefixSum (fun _ : Fin k ↦ 1) i = i.val + 1 := fun i ↦ by
    simp only [prefixSum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have hmap : (Finset.Iic i).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (i.val + 1) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_Iic, Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hval⟩ ↦ hval ▸ Nat.lt_succ_of_le hj,
        fun hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le hm i.isLt⟩, Nat.le_of_lt_succ hm, rfl⟩⟩
    rw [hmap, Finset.card_range]
  rw [htot]; simp_rw [hpref]
  have hdenom : (∏ i : Fin k, ((i.val + 1 + i.val + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    have hterm : ∀ i : Fin k, ((i.val + 1 + i.val + 1 : ℕ) : ℝ) = 2 * ((i.val + 1 : ℕ) : ℝ) :=
      fun i ↦ by push_cast; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    congr 1; rw [Fin.prod_univ_eq_prod_range (fun m ↦ ((m + 1 : ℕ) : ℝ)) k]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial k
  rw [hdenom, show x ^ (k + k) = (x ^ 2) ^ k by rw [← pow_mul, two_mul], div_pow]; ring

/-- Series identity $\sum_{k=1}^{\infty} \int_{\Delta^k_x} u_1 \cdots u_k\,du = e^{x^2/2} - 1$. -/
theorem hasSum_integral_orderedSimplex_prod {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then ∫ u in orderedSimplex k x, ∏ i, u i else 0)
      (Real.exp (x ^ 2 / 2) - 1) := by
  refine (hasSum_pos_terms_of_exp (x ^ 2 / 2)).congr_fun fun k ↦ ?_
  split_ifs with hk
  · exact integral_orderedSimplex_prod k hx
  · rfl

/-! ### Theorem 3 and Example 4: Power Series Integration on $\Delta^k_x$ -/

private lemma integrableOn_orderedSimplex_of_continuous {k : ℕ} (x : ℝ)
    {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) : IntegrableOn g (orderedSimplex k x) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_orderedSimplex k x)

private lemma summable_div_prod_factorial {ι : Type*} [Fintype ι] (f : (ι → ℕ) → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun a : ι → ℕ ↦ |f a| * x ^ ∑ i, a i)) :
    Summable (fun a : ι → ℕ ↦ |(f a / ∏ i : ι, ((a i).factorial : ℝ))| * x ^ ∑ i, a i) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hx _))
    (fun a ↦ ?_) hf
  have hpos : 0 < ∏ i : ι, ((a i).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [abs_div, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (abs_nonneg _) (one_le_prod_nat_factorial Finset.univ a)) (pow_nonneg hx _)

private lemma integral_norm_monomial_le {k : ℕ} {x : ℝ} (c : ℝ) (a : Fin k → ℕ) :
    (∫ u in orderedSimplex k x, ‖c * ∏ i, u i ^ a i‖) ≤
      (|c| * x ^ totalDeg a) * MeasureTheory.volume.real (orderedSimplex k x) := by
  have hcont : Continuous fun u : Fin k → ℝ ↦ ‖c * ∏ i, u i ^ a i‖ :=
    (continuous_const.mul (continuous_prod_univ (fun i (u : Fin k → ℝ) ↦ u i ^ a i)
      fun i ↦ (continuous_apply i).pow _)).norm
  calc
    (∫ u in orderedSimplex k x, ‖c * ∏ i, u i ^ a i‖) ≤
        ∫ _ in orderedSimplex k x, (|c| * x ^ totalDeg a) := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_orderedSimplex_of_continuous x hcont)
        (integrableOn_orderedSimplex_of_continuous x continuous_const)
        (measurableSet_orderedSimplex k x) fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_prod_finset]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      calc (∏ i : Fin k, |u i ^ a i|) ≤ ∏ i : Fin k, x ^ a i :=
            prod_abs_le_prod Finset.univ _ _ fun i _ ↦ by
              rw [abs_of_nonneg (pow_nonneg (hu.1 i) _)]
              exact pow_le_pow_left₀ (hu.1 i) (hu.2.2 i) (a i)
        _ = x ^ totalDeg a := by rw [totalDeg, Finset.prod_pow_eq_pow_sum]
    _ = (|c| * x ^ totalDeg a) * MeasureTheory.volume.real (orderedSimplex k x) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-- Term-by-term integration of ordinary multivariate power series on $\Delta^k_x$: if
$x \ge 0$ and $\sum_{a \in \mathbb{N}^k} |f_a| x^{|a|} < \infty$, then term-by-term integration over
$\Delta^k_x$ is valid and yields
$\sum_{a \in \mathbb{N}^k} \frac{f_a}{\prod_{i=1}^k (|a|_i + i)} x^{|a|+k}$. -/
theorem hasSum_integral_orderedSimplex_series {k : ℕ} (f : (Fin k → ℕ) → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable (fun a : Fin k → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun a : Fin k → ℕ ↦
        f a * x ^ (totalDeg a + k) / ∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ))
      (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, u i ^ a i) := by
  have hsum_int : HasSum (fun a : Fin k → ℕ ↦ ∫ u in orderedSimplex k x, f a * ∏ i, u i ^ a i)
      (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, u i ^ a i) :=
    MeasureTheory.hasSum_integral_of_summable_integral_norm
      (fun a ↦ integrableOn_orderedSimplex_of_continuous x (continuous_const.mul
        (continuous_prod_univ (fun i (u : Fin k → ℝ) ↦ u i ^ a i)
          fun i ↦ (continuous_apply i).pow _)))
      (Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun a ↦ integral_norm_monomial_le (f a) a)
        (hf.mul_right (MeasureTheory.volume.real (orderedSimplex k x))))
  refine hsum_int.congr_fun fun a ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_orderedSimplex_monomial k a hx, mul_div_assoc]

/-- Term-by-term integration of divided-power multivariate series on $\Delta^k_x$: if $x \ge 0$
and $\sum_{a \in \mathbb{N}^k} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^k} f_a u^{(a)}\right) du =
\sum_{a \in \mathbb{N}^k} \left(\prod_{i=1}^k \binom{|a|_i + i - 1}{a_i}\right) f_a x^{(|a|+k)}$. -/
theorem hasSum_integral_orderedSimplex_divPow_series {k : ℕ} (f : (Fin k → ℕ) → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hf : Summable (fun a : Fin k → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun a : Fin k → ℕ ↦
        (∏ i : Fin k, ((prefixSum a i + i.val).choose (a i) : ℝ)) * f a *
          divPow x (totalDeg a + k))
      (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, divPow (u i) (a i)) := by
  have hmain := hasSum_integral_orderedSimplex_series
    (fun a : Fin k → ℕ ↦ f a / ∏ i : Fin k, ((a i).factorial : ℝ)) hx
    (summable_div_prod_factorial f hx hf)
  have heq_int : (∫ u in orderedSimplex k x,
      ∑' a : Fin k → ℕ, (f a / ∏ i : Fin k, ((a i).factorial : ℝ)) * ∏ i, u i ^ a i) =
      ∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, divPow (u i) (a i) := by
    congr 1 with u; congr 1 with a; simp only [divPow, Finset.prod_div_distrib]; ring
  rw [heq_int] at hmain
  refine hmain.congr_fun fun a ↦ ?_
  have h1 : (∏ i : Fin k, ((a i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((totalDeg a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [divPow]; field_simp
  linarith [congrArg (fun c : ℝ ↦ f a * x ^ (totalDeg a + k) * c)
    (prod_choose_mul_factorial_cast_eq k a)]

private def sigmaPiAntidiagEquiv (k : ℕ) :
    (Σ m : ℕ, Finset.piAntidiag (Finset.univ : Finset (Fin k)) m) ≃ (Fin k → ℕ) where
  toFun p := p.2.1
  invFun a := ⟨totalDeg a, ⟨a, Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩⟩⟩
  left_inv := fun ⟨m, ⟨a, ha⟩⟩ ↦ by
    have hm : totalDeg a = m := (Finset.mem_piAntidiag.mp ha).1
    subst hm
    rfl
  right_inv _ := rfl

private lemma hasSum_grouped_of_piAntidiag {m : ℕ} (k : ℕ) (g : (Fin m → ℕ) → ℝ)
    (h : ℕ → ℝ) (I : ℝ) (hg : HasSum g I)
    (heq : ∀ d : ℕ, h (d + k) =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) d, g a)
    (h0 : ∀ n < k, h n = 0) : HasSum h I := by
  have hsigma : HasSum
      (fun p : Σ d : ℕ, Finset.piAntidiag (Finset.univ : Finset (Fin m)) d ↦ g p.2.1) I :=
    (sigmaPiAntidiagEquiv m).hasSum_iff.mpr hg
  have hdeg : HasSum
      (fun d : ℕ ↦ ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) d, g a) I := by
    refine hsigma.sigma fun d ↦ ?_
    rw [← Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset (Fin m)) d) g]
    exact hasSum_fintype _
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, h i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ h0 i (Finset.mem_range.mp hi)
  rw [hzero, sub_zero]
  exact hdeg.congr_fun fun d ↦ heq d

/-- Term-by-term integration of ordinary multivariate power series on $\Delta^k_x$, grouped by
total degree $n \ge k$: if $x \ge 0$ and $\sum_{a \in \mathbb{N}^k} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^k} f_a u^a\right) du =
\sum_{n=k}^{\infty} \left(\sum_{|a| = n - k} \frac{f_a}{\prod_{i=1}^k (|a|_i + i)}\right)
x^n$. -/
theorem hasSum_integral_orderedSimplex_series_grouped {k : ℕ} (f : (Fin k → ℕ) → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hf : Summable (fun a : Fin k → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun n : ℕ ↦
        if k ≤ n then
          (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - k),
            f a / ∏ i : Fin k, ((prefixSum a i + i.val + 1 : ℕ) : ℝ)) * x ^ n
        else 0)
      (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, u i ^ a i) := by
  refine hasSum_grouped_of_piAntidiag k _ _ _ (hasSum_integral_orderedSimplex_series f hx hf)
    (fun d ↦ ?_) (fun n hn ↦ by simp [show ¬(k ≤ n) by omega])
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdeg : totalDeg a = d := (Finset.mem_piAntidiag.mp ha).1
  rw [hdeg, div_mul_eq_mul_div]

/-- Term-by-term integration of divided-power multivariate series on $\Delta^k_x$, grouped by
total degree $n \ge k$: if $x \ge 0$ and $\sum_{a \in \mathbb{N}^k} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^k} f_a u^{(a)}\right) du =
\sum_{n=k}^{\infty} \left(\sum_{|a| = n - k}
\left(\prod_{i=1}^k \binom{|a|_i + i - 1}{a_i}\right) f_a\right) x^{(n)}$. -/
theorem hasSum_integral_orderedSimplex_divPow_series_grouped {k : ℕ} (f : (Fin k → ℕ) → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun a : Fin k → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun n : ℕ ↦
        if k ≤ n then
          (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) (n - k),
            (∏ i : Fin k, ((prefixSum a i + i.val).choose (a i) : ℝ)) * f a) * divPow x n
        else 0)
      (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, f a * ∏ i, divPow (u i) (a i)) := by
  refine hasSum_grouped_of_piAntidiag k _ _ _
    (hasSum_integral_orderedSimplex_divPow_series f hx hf)
    (fun d ↦ ?_) (fun n hn ↦ by simp [show ¬(k ≤ n) by omega])
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdeg : totalDeg a = d := (Finset.mem_piAntidiag.mp ha).1
  rw [hdeg]

private lemma single_coord_prod_eq {k : ℕ} (i : Fin k) (m : ℕ) :
    (∏ j : Fin k, (prefixSum (Pi.single i m) j + j.val + 1)) *
      (i.val + 1).ascFactorial m = (m + k).factorial := by
  have hsplit : (∏ j : Fin k, (prefixSum (Pi.single i m) j + j.val + 1)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), (j.val + 1)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ j < i)]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ ¬j < i) =
        Finset.univ.filter (fun j : Fin k ↦ i ≤ j) := by ext j; simp [not_lt]
    rw [hfilt]; congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : j < i := (Finset.mem_filter.mp hj).2
      have hp : prefixSum (Pi.single i m) j = 0 := by
        simp only [prefixSum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp [Pi.single_eq_of_ne (ne_of_lt ((Finset.mem_Iic.mp hr).trans_lt hjlt))]
      rw [hp]; omega
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjge : i ≤ j := (Finset.mem_filter.mp hj).2
      have hp : prefixSum (Pi.single i m) j = m := by
        simp only [prefixSum]; rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_Iic.mpr hjge) hnot
      rw [hp]
  have hlow : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), (j.val + 1)) =
      i.val.factorial := by
    have hmap : (Finset.univ.filter (fun j : Fin k ↦ j < i)).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.range i.val := by
      ext r; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hval⟩ ↦ hval ▸ hj, fun hr ↦ ⟨⟨r, hr.trans i.isLt⟩, hr, rfl⟩⟩
    rw [← Finset.prod_range_add_one_eq_factorial i.val, ← hmap, Finset.prod_map]; rfl
  have hhigh : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) *
      (m + i.val).factorial = (m + k).factorial := by
    have hmap : (Finset.univ.filter (fun j : Fin k ↦ i ≤ j)).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.Ico i.val k := by
      ext r; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      exact ⟨fun ⟨j, hj, hval⟩ ↦ ⟨hval ▸ hj, hval ▸ j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨r, h2⟩, h1, rfl⟩⟩
    have hshift : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) =
        ∏ s ∈ Finset.Ico (m + i.val) (m + k), (s + 1) := by
      have hico : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) =
          ∏ r ∈ Finset.Ico i.val k, (m + r + 1) := by rw [← hmap, Finset.prod_map]; rfl
      rw [hico]; refine Finset.prod_bij (fun r _ ↦ m + r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
      · intro _ _ _ _ h; omega
      · intro s hs; rw [Finset.mem_Ico] at hs
        exact ⟨s - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; ring
    rw [hshift]
    have hprod_range : (∏ s ∈ Finset.range (m + k), (s + 1)) =
        (∏ s ∈ Finset.range (m + i.val), (s + 1)) *
        (∏ s ∈ Finset.Ico (m + i.val) (m + k), (s + 1)) :=
      (Finset.prod_range_mul_prod_Ico (fun s ↦ s + 1) (by omega)).symm
    rw [Finset.prod_range_add_one_eq_factorial,
      Finset.prod_range_add_one_eq_factorial] at hprod_range
    linarith
  have hasc : i.val.factorial * (i.val + 1).ascFactorial m = (m + i.val).factorial := by
    rw [Nat.factorial_mul_ascFactorial, add_comm]
  rw [hsplit, hlow]
  calc i.val.factorial * (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) *
        (i.val + 1).ascFactorial m
      = (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j), (m + j.val + 1)) *
          (i.val.factorial * (i.val + 1).ascFactorial m) := by ring
    _ = (m + k).factorial := by rw [hasc]; exact hhigh

/-- Single-coordinate ordinary power series integration on $\Delta^k_x$: for fixed coordinate
$i \in \mathrm{Fin}\ k$,
$\int_{\Delta^k_x} \left(\sum_{m=0}^{\infty} f_m u_i^m\right) du =
\sum_{m=0}^{\infty} \frac{(i+1)^{(m)}}{(m+k)!} f_m x^{m+k}$. -/
theorem hasSum_integral_orderedSimplex_coord_series {k : ℕ} (f : ℕ → ℝ) (i : Fin k)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun m : ℕ ↦ |f m| * x ^ m)) :
    HasSum (fun m : ℕ ↦
        (((i.val + 1).ascFactorial m : ℝ) / ((m + k).factorial : ℝ)) * f m * x ^ (m + k))
      (∫ u in orderedSimplex k x, ∑' m : ℕ, f m * u i ^ m) := by
  let F : (Fin k → ℕ) → ℝ := fun a ↦ if a = Pi.single i (a i) then f (a i) else 0
  have hF_emb : Function.Injective (fun m : ℕ ↦ (Pi.single i m : Fin k → ℕ)) := fun _ _ h ↦ by
    simpa using congrFun h i
  have hF_apply : ∀ m : ℕ, F (Pi.single i m) = f m := fun m ↦ by
    dsimp only [F]; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by simp) hne), Pi.single_eq_same]
  have hF_zero : ∀ a : Fin k → ℕ, a ∉ Set.range (fun m : ℕ ↦ (Pi.single i m : Fin k → ℕ)) →
      F a = 0 := fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a i, h.symm⟩ ha
  have hF_sum : Summable (fun a : Fin k → ℕ ↦ |F a| * x ^ totalDeg a) := by
    rw [← hF_emb.summable_iff]
    · refine hf.congr fun m ↦ ?_
      have htot : totalDeg (Pi.single i m) = m := by simp [totalDeg]
      dsimp only [Function.comp_apply]; rw [hF_apply, htot]
    · intro a ha; rw [hF_zero a ha]; simp
  have hmain := hasSum_integral_orderedSimplex_series F hx hF_sum
  have heq_int : (∫ u in orderedSimplex k x, ∑' a : Fin k → ℕ, F a * ∏ j, u j ^ a j) =
      ∫ u in orderedSimplex k x, ∑' m : ℕ, f m * u i ^ m := by
    congr 1 with u; rw [← hF_emb.tsum_eq]
    · refine tsum_congr fun m ↦ ?_
      have hprod : (∏ j : Fin k, u j ^ (Pi.single i m : Fin k → ℕ) j) = u i ^ m := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hF_apply, hprod]
    · intro a ha; simp only [Function.mem_support] at ha
      refine ⟨a i, ?_⟩; by_contra hne
      have hFa : F a = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      simp [hFa] at ha
  rw [heq_int, ← hF_emb.hasSum_iff] at hmain
  · refine hmain.congr_fun fun m ↦ ?_
    have htot : totalDeg (Pi.single i m) = m := by simp [totalDeg]
    have hnat : ((∏ j : Fin k, ((prefixSum (Pi.single i m) j + j.val + 1 : ℕ) : ℝ)) *
        ((i.val + 1).ascFactorial m : ℝ)) = ((m + k).factorial : ℝ) := by
      exact_mod_cast single_coord_prod_eq i m
    have hd1 : (∏ j : Fin k, ((prefixSum (Pi.single i m) j + j.val + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (by omega)
    have hd2 : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [Function.comp_apply]; rw [hF_apply, htot]
    field_simp; linarith [congrArg (fun c : ℝ ↦ f m * x ^ (m + k) * c) hnat]
  · intro a ha; rw [hF_zero a ha]; simp

/-- Single-coordinate divided-power series integration on $\Delta^k_x$:
$\int_{\Delta^k_x} \left(\sum_{m=0}^{\infty} f_m u_i^{(m)}\right) du =
\sum_{m=0}^{\infty} \binom{m + i}{i} f_m x^{(m+k)}$. -/
theorem hasSum_integral_orderedSimplex_coord_divPow_series {k : ℕ} (f : ℕ → ℝ) (i : Fin k)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun m : ℕ ↦ |f m| * x ^ m)) :
    HasSum (fun m : ℕ ↦ (((m + i.val).choose i.val : ℝ)) * f m * divPow x (m + k))
      (∫ u in orderedSimplex k x, ∑' m : ℕ, f m * divPow (u i) m) := by
  have hf_div : Summable (fun m : ℕ ↦ |(f m / (m.factorial : ℝ))| * x ^ m) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hx _))
      (fun m ↦ ?_) hf
    rw [abs_div,
      abs_of_pos (show 0 < (m.factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos m))]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos m))) (pow_nonneg hx _)
  have hmain := hasSum_integral_orderedSimplex_coord_series
    (fun m : ℕ ↦ f m / (m.factorial : ℝ)) i hx hf_div
  have heq_int : (∫ u in orderedSimplex k x, ∑' m : ℕ, (f m / (m.factorial : ℝ)) * u i ^ m) =
      ∫ u in orderedSimplex k x, ∑' m : ℕ, f m * divPow (u i) m := by
    congr 1 with u; congr 1 with m; simp only [divPow]; ring
  rw [heq_int] at hmain
  refine hmain.congr_fun fun m ↦ ?_
  have hasc : (((i.val + 1).ascFactorial m : ℝ)) =
      (m.factorial : ℝ) * ((m + i.val).choose i.val : ℝ) := by
    have hnat : (i.val + 1).ascFactorial m = m.factorial * (m + i.val).choose i.val := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm i.val m, Nat.choose_symm_add]
    exact_mod_cast hnat
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmk : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  simp only [divPow, hasc]; field_simp

/-- $k$-fold antiderivative specialization at $i = 0$ when $1 \le k$:
$\int_{\Delta^k_x} \left(\sum_{m=0}^{\infty} f_m u_0^{(m)}\right) du =
\sum_{m=0}^{\infty} f_m x^{(m+k)}$. -/
theorem hasSum_integral_orderedSimplex_antideriv {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun m : ℕ ↦ |f m| * x ^ m)) :
    HasSum (fun m : ℕ ↦ f m * divPow x (m + k))
      (∫ u in orderedSimplex k x, ∑' m : ℕ, f m * divPow (u ⟨0, hk⟩) m) := by
  simpa using hasSum_integral_orderedSimplex_coord_divPow_series f ⟨0, hk⟩ hx hf

/-- Recursive integration identity for functions of the first simplex coordinate: for $k \ge 1$ and
$x \ge 0$, $\int_{\Delta^{k+1}_x} g(u_0)\, du = \int_0^x \left(\int_{\Delta^k_t} g(v_0)\, dv\right)
dt$. -/
theorem integral_orderedSimplex_firstCoord_succ {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in orderedSimplex (k + 1) x, g (u ⟨0, by omega⟩)) =
      ∫ t in (0 : ℝ)..x, ∫ v in orderedSimplex k t, g (v ⟨0, hk⟩) := by
  have hg_cont : Continuous fun u : Fin (k + 1) → ℝ ↦ g (u ⟨0, by omega⟩) :=
    hg.comp (continuous_apply (⟨0, by omega⟩ : Fin (k + 1)))
  rw [integral_orderedSimplex_succ k hx hg_cont]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h0 : ∀ v : Fin k → ℝ,
      (Fin.snoc v t : Fin (k + 1) → ℝ) ⟨0, by omega⟩ = v ⟨0, hk⟩ := fun v ↦ by
    have hidx : (⟨0, by omega⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
  simp_rw [h0]

private lemma intervalIntegral_iterated_sub_pow (m : ℕ) {x : ℝ} (hx : 0 ≤ x) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s) =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) * g s := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x}
  let F : ℝ × ℝ → ℝ := fun p ↦ ((p.1 - p.2) ^ m / (m.factorial : ℝ)) * g p.2
  have hS_meas : MeasurableSet S := by
    have heq : S = {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} ∩
        {p : ℝ × ℝ | p.1 ≤ x} := by ext p; simp [S, and_assoc]
    rw [heq]
    exact ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)).inter
      (measurableSet_le measurable_fst measurable_const)
  have hS_sub : S ⊆ Set.Icc 0 x ×ˢ Set.Icc 0 x := by
    rintro ⟨t, s⟩ ⟨hs0, hst, htx⟩
    exact ⟨⟨hs0.trans hst, htx⟩, ⟨hs0, hst.trans htx⟩⟩
  have hF_cont : Continuous F :=
    (((continuous_fst.sub continuous_snd).pow m).div_const _).mul (hg.comp continuous_snd)
  have hF_int : IntegrableOn F S volume :=
    (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub
  have hind : Integrable (Function.uncurry fun t s ↦ S.indicator F (t, s))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hF_int.integrable_indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hind
  have h_lhs : (∫ t : ℝ, ∫ s : ℝ, S.indicator F (t, s)) =
      ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s := by
    have hinner : (fun t : ℝ ↦ ∫ s : ℝ, S.indicator F (t, s)) =
        (Set.Icc 0 x).indicator (fun t ↦ ∫ s in (0 : ℝ)..t,
          ((t - s) ^ m / (m.factorial : ℝ)) * g s) := by
      ext t
      by_cases ht : t ∈ Set.Icc 0 x
      · rw [Set.indicator_of_mem ht]
        have heq_s : (fun s : ℝ ↦ S.indicator F (t, s)) =
            (Set.Icc 0 t).indicator (fun s ↦ F (t, s)) := by
          ext s; rw [Set.indicator_apply, Set.indicator_apply]
          by_cases hs : s ∈ Set.Icc 0 t
          · have hmem : (t, s) ∈ S := ⟨hs.1, hs.2, ht.2⟩
            simp [hs, hmem]
          · have hnot : (t, s) ∉ S := fun h ↦ hs ⟨h.1, h.2.1⟩
            simp [hs, hnot]
        rw [heq_s, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      · rw [Set.indicator_of_notMem ht]
        have hzero : (fun s : ℝ ↦ S.indicator F (t, s)) = 0 := by
          ext s
          have hnot : ¬ (0 ≤ s ∧ s ≤ t ∧ t ≤ x) := fun h ↦
            ht ⟨h.1.trans h.2.1, h.2.2⟩
          simp [S, hnot]
        rw [hzero]; simp
    rw [hinner, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  have h_rhs : (∫ s : ℝ, ∫ t : ℝ, S.indicator F (t, s)) =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) * g s := by
    have hinner : (fun s : ℝ ↦ ∫ t : ℝ, S.indicator F (t, s)) =
        (Set.Icc 0 x).indicator
          (fun s ↦ ((x - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) * g s) := by
      ext s
      by_cases hs : s ∈ Set.Icc 0 x
      · rw [Set.indicator_of_mem hs]
        have heq_t : (fun t : ℝ ↦ S.indicator F (t, s)) =
            (Set.Icc s x).indicator (fun t ↦ F (t, s)) := by
          ext t; rw [Set.indicator_apply, Set.indicator_apply]
          by_cases ht : t ∈ Set.Icc s x
          · have hmem : (t, s) ∈ S := ⟨hs.1, ht.1, ht.2⟩
            simp [ht, hmem]
          · have hnot : (t, s) ∉ S := fun h ↦ ht ⟨h.2.1, h.2.2⟩
            simp [ht, hnot]
        rw [heq_t, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
        have hlin : (∫ t in s..x, F (t, s)) =
            (∫ t in s..x, (t - s) ^ m) * (g s / (m.factorial : ℝ)) := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp [F]; ring
        rw [hlin, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ m) s,
          sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
        push_cast
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf]
      · rw [Set.indicator_of_notMem hs]
        have hzero : (fun t : ℝ ↦ S.indicator F (t, s)) = 0 := by
          ext t
          have hnot : ¬ (0 ≤ s ∧ s ≤ t ∧ t ≤ x) := fun h ↦
            hs ⟨h.1, h.2.1.trans h.2.2⟩
          simp [S, hnot]
        rw [hzero]; simp
    rw [hinner, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  rw [← h_lhs, ← h_rhs, hswap]

/-- Equivalence between first-coordinate simplex integration $\int_{\Delta^{m+1}_x} g(u_0)\, du$
and Cauchy's single-integral representation $\int_0^x \frac{(x - s)^m}{m!} g(s)\, ds$ for
$x \ge 0$ and continuous $g$. -/
theorem integral_orderedSimplex_firstCoord_eq_intervalIntegral (m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in orderedSimplex (m + 1) x, g (u ⟨0, Nat.succ_pos m⟩)) =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * g s := by
  induction m generalizing x with
  | zero =>
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ :=
      { toFun := fun u ↦ u 0
        invFun := fun s _ ↦ s
        left_inv := fun u ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_apply 0
        measurable_invFun := Measurable.of_eval (fun _ ↦ measurable_id) }
    have hmp : MeasurePreserving e volume volume := by
      have he1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0)
      have heq : (e : (Fin 1 → ℝ) → ℝ) =
          Prod.fst ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0 := by
        ext u; rfl
      rw [heq]
      have hfst : MeasurePreserving (Prod.fst : ℝ × (Fin 0 → ℝ) → ℝ) volume volume := by
        have huniv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
          have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by
            ext; simp
          rw [hpi, MeasureTheory.volume_pi_pi]; simp
        have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨huniv⟩
        rw [Measure.volume_eq_prod]
        exact MeasureTheory.measurePreserving_fst
      exact hfst.comp he1
    have hpre : e ⁻¹' Set.Icc 0 x = orderedSimplex 1 x := by
      ext u; simp only [Set.mem_preimage, Set.mem_Icc, mem_orderedSimplex, e, Equiv.coe_fn_mk,
        MeasurableEquiv.coe_mk]
      exact ⟨fun ⟨h0, hx'⟩ ↦ ⟨fun i ↦ by fin_cases i; exact h0, fun i j _ ↦ by
          fin_cases i; fin_cases j; exact le_rfl, fun i ↦ by fin_cases i; exact hx'⟩,
        fun ⟨h0, _, hx'⟩ ↦ ⟨h0 0, hx' 0⟩⟩
    have hset : (∫ u in orderedSimplex 1 x, g (u ⟨0, Nat.succ_pos 0⟩)) =
        ∫ s in Set.Icc 0 x, g s := by
      rw [← hpre]
      exact hmp.setIntegral_preimage_emb e.measurableEmbedding g (Set.Icc 0 x)
    rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    simp
  | succ m ih =>
    rw [integral_orderedSimplex_firstCoord_succ (Nat.succ_pos m) hx hg]
    have hcongr : ∀ t ∈ Set.uIcc 0 x,
        (∫ v in orderedSimplex (m + 1) t, g (v ⟨0, Nat.succ_pos m⟩)) =
          ∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      exact ih ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_iterated_sub_pow m hx hg]

/-- Iterated single-variable integration identity: for $k \ge 1$, $x \ge 0$, and continuous $g$,
$\int_0^x \cdots \int_0^{x_2} g(x_1)\, dx_1 \cdots dx_k = \int_{\Delta^k_x} g(u_0)\, du$. -/
theorem iterate_intervalIntegral_eq_integral_orderedSimplex {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 0 ≤ x) {g : ℝ → ℝ} (hg : Continuous g) :
    ((fun (F : ℝ → ℝ) (t : ℝ) ↦ ∫ s in (0 : ℝ)..t, F s)^[k] g) x =
      ∫ u in orderedSimplex k x, g (u ⟨0, hk⟩) := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [Function.iterate_one]
      simpa using (integral_orderedSimplex_firstCoord_eq_intervalIntegral 0 hx hg).symm
    · rw [Function.iterate_succ_apply']
      have hcongr : ∀ t ∈ Set.uIcc 0 x,
          ((fun (F : ℝ → ℝ) (r : ℝ) ↦ ∫ s in (0 : ℝ)..r, F s)^[m + 1] g) t =
            ∫ v in orderedSimplex (m + 1) t, g (v ⟨0, Nat.succ_pos m⟩) := fun t ht ↦ by
        rw [Set.uIcc_of_le hx] at ht
        exact ih (Nat.succ_pos m) ht.1
      rw [intervalIntegral.integral_congr hcongr,
        ← integral_orderedSimplex_firstCoord_succ (Nat.succ_pos m) hx hg]

/-- $k$-fold antiderivative series identity: for $k \ge 1$, $x \ge 0$, and
$\sum_{m=0}^{\infty} |f_m| x^m < \infty$, the $k$-fold iterated integral of
$g(s) = \sum_{m=0}^{\infty} f_m s^{(m)}$ on $[0, x]$ equals
$\sum_{m=0}^{\infty} f_m x^{(m+k)}$. -/
theorem hasSum_iterate_intervalIntegral_divPow {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hf : Summable (fun m : ℕ ↦ |f m| * x ^ m)) :
    HasSum (fun m : ℕ ↦ f m * divPow x (m + k))
      (((fun (F : ℝ → ℝ) (t : ℝ) ↦ ∫ s in (0 : ℝ)..t, F s)^[k]
        (fun s ↦ ∑' m : ℕ, f m * divPow s m)) x) := by
  let g : ℝ → ℝ := fun s ↦ ∑' m : ℕ, f m * divPow s m
  let gClamped : ℝ → ℝ := fun s ↦ g (max 0 (min x s))
  have hg_cont : Continuous gClamped := by
    refine continuous_tsum (fun m ↦ ?_) hf (fun m s ↦ ?_)
    · exact continuous_const.mul
        (((continuous_const.max (continuous_const.min continuous_id)).pow m).div_const _)
    · have hnn : 0 ≤ max (0 : ℝ) (min x s) := le_max_left _ _
      have hle : max (0 : ℝ) (min x s) ≤ x := max_le hx (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_mul, divPow, abs_div,
        abs_of_pos (show (0 : ℝ) < (m.factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos m)),
        abs_pow, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left
        ((div_le_self (pow_nonneg hnn m) (Nat.one_le_cast.mpr (Nat.factorial_pos m))).trans
          (pow_le_pow_left₀ hnn hle m))
        (abs_nonneg _)
  have hclamped_eq : ∀ s ∈ Set.Icc 0 x, gClamped s = g s := fun s hs ↦ by
    dsimp only [gClamped]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hiter_eq : ∀ (j : ℕ) {t : ℝ}, t ∈ Set.Icc 0 x →
      ((fun (F : ℝ → ℝ) (r : ℝ) ↦ ∫ s in (0 : ℝ)..r, F s)^[j] gClamped) t =
        ((fun (F : ℝ → ℝ) (r : ℝ) ↦ ∫ s in (0 : ℝ)..r, F s)^[j] g) t := by
    intro j
    induction j with
    | zero => intro t ht; exact hclamped_eq t ht
    | succ j ih =>
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact ih ⟨hs.1, hs.2.trans ht.2⟩
  have hint_eq : (∫ u in orderedSimplex k x, gClamped (u ⟨0, hk⟩)) =
      ∫ u in orderedSimplex k x, g (u ⟨0, hk⟩) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_orderedSimplex k x) fun u hu ↦ ?_
    exact hclamped_eq _ ⟨hu.1 _, hu.2.2 _⟩
  rw [← hiter_eq k ⟨hx, le_rfl⟩,
    iterate_intervalIntegral_eq_integral_orderedSimplex hk hx hg_cont, hint_eq]
  exact hasSum_integral_orderedSimplex_antideriv hk f hx hf

/-! ### Lemma 5, Theorem 6, and Example 7: Successive-Difference Integrals -/

/-- Successive differences along a tuple $u \in \mathbb{R}^k$ with endpoints $0$ and $x$. -/
@[expose] def stepDiff {k : ℕ} (x : ℝ) (u : Fin k → ℝ) (j : Fin (k + 1)) : ℝ :=
  (if h : j.val = k then x else u ⟨j.val, by omega⟩) -
    (if h : j.val = 0 then 0 else u ⟨j.val - 1, by omega⟩)

theorem stepDiff_def {k : ℕ} (x : ℝ) (u : Fin k → ℝ) (j : Fin (k + 1)) :
    stepDiff x u j =
      (if h : j.val = k then x else u ⟨j.val, by omega⟩) -
        (if h : j.val = 0 then 0 else u ⟨j.val - 1, by omega⟩) := rfl

@[simp] theorem stepDiff_zero_dim (x : ℝ) (u : Fin 0 → ℝ) (j : Fin 1) : stepDiff x u j = x := by
  dsimp only [stepDiff]; simp

lemma stepDiff_nonneg {k : ℕ} {x : ℝ} (hx : 0 ≤ x) {u : Fin k → ℝ}
    (hu : u ∈ orderedSimplex k x) (j : Fin (k + 1)) : 0 ≤ stepDiff x u j := by
  have hj := j.isLt
  cases k with
  | zero => simp [hx]
  | succ k =>
    dsimp only [stepDiff]; split_ifs with h1 h2 h3
    · omega
    · exact sub_nonneg.mpr (hu.2.2 _)
    · exact sub_nonneg.mpr (hu.1 _)
    · exact sub_nonneg.mpr (hu.2.1 (Fin.le_def.mpr (by dsimp only; omega)))

lemma stepDiff_le {k : ℕ} {x : ℝ} {u : Fin k → ℝ} (hu : u ∈ orderedSimplex k x)
    (j : Fin (k + 1)) : stepDiff x u j ≤ x := by
  have hj := j.isLt
  cases k with
  | zero => simp
  | succ k =>
    dsimp only [stepDiff]; split_ifs with h1 h2 h3
    · omega
    · have h0 : 0 ≤ u ⟨j.val - 1, by omega⟩ := hu.1 _; linarith
    · have hx' : u ⟨j.val, by omega⟩ ≤ x := hu.2.2 _; linarith
    · have hx' : u ⟨j.val, by omega⟩ ≤ x := hu.2.2 _
      have h0 : 0 ≤ u ⟨j.val - 1, by omega⟩ := hu.1 _; linarith

private lemma stepDiff_snoc_castSucc {k : ℕ} (x t : ℝ) (v : Fin k → ℝ) (i : Fin (k + 1)) :
    stepDiff x (Fin.snoc v t) i.castSucc = stepDiff t v i := by
  dsimp only [stepDiff]; simp only [Fin.val_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [Fin.val_last, Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceDIte]
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.snoc_last]
    split_ifs with hk; · rfl
    · rw [show (⟨k - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc from rfl,
        Fin.snoc_castSucc]
  · simp only [Fin.val_castSucc, Nat.ne_of_lt r.isLt, Nat.ne_of_lt (Nat.lt_succ_of_lt r.isLt),
      ↓reduceDIte]
    rw [show (⟨r.val, by omega⟩ : Fin (k + 1)) = r.castSucc from rfl, Fin.snoc_castSucc]
    split_ifs with hr; · rfl
    · rw [show (⟨r.val - 1, by omega⟩ : Fin (k + 1)) =
        (⟨r.val - 1, by omega⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc]

private lemma stepDiff_snoc_last {k : ℕ} (x t : ℝ) (v : Fin k → ℝ) :
    stepDiff x (Fin.snoc v t) (Fin.last (k + 1)) = x - t := by
  dsimp only [stepDiff]
  simp only [Fin.val_last, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [show (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp),
    Fin.snoc_last]

private lemma continuous_stepDiff {k : ℕ} (x : ℝ) (j : Fin (k + 1)) :
    Continuous fun u : Fin k → ℝ ↦ stepDiff x u j := by
  dsimp only [stepDiff]; split_ifs <;> continuity

private lemma integral_pow_mul_sub_pow (p q : ℕ) {x : ℝ} :
    (∫ t in (0 : ℝ)..x, t ^ p * (x - t) ^ q) =
      ((p.factorial * q.factorial : ℕ) : ℝ) / ((p + q + 1).factorial : ℝ) *
        x ^ (p + q + 1) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero p), sub_zero,
      Nat.factorial_zero, Nat.add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  | succ q ih =>
    let u : ℝ → ℝ := fun t ↦ (x - t) ^ (q + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((q + 1 : ℕ) : ℝ) * (x - t) ^ q)
    let v : ℝ → ℝ := fun t ↦ t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ p
    have hu : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt u (u' t) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun t ↦ x - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      convert hsub.pow (q + 1) using 1
      dsimp only [u']; push_cast; ring
    have hv : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt v (v' t) t := fun t _ ↦ by
      convert (hasDerivAt_pow (p + 1) t).div_const ((p + 1 : ℕ) : ℝ) using 1
      dsimp only [v']; have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    have hu'_int : IntervalIntegrable u' volume 0 x :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow q)).neg.intervalIntegrable 0 x
    have hv'_int : IntervalIntegrable v' volume 0 x := (continuous_id.pow p).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hrew1 : (∫ t in (0 : ℝ)..x, u t * v' t) =
        ∫ t in (0 : ℝ)..x, t ^ p * (x - t) ^ (q + 1) := by congr 1 with t; dsimp [u, v']; ring
    have hrew2 : (∫ t in (0 : ℝ)..x, u' t * v t) =
        -(((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..x, t ^ (p + 1) * (x - t) ^ q := by
      have hfn : ∀ t : ℝ, u' t * v t =
          -(((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * (t ^ (p + 1) * (x - t) ^ q) := fun t ↦ by
        dsimp [u', v]; ring
      simp_rw [hfn, intervalIntegral.integral_const_mul]
    rw [hrew1, hrew2] at hibp
    have hbdry : u x * v x - u 0 * v 0 = 0 := by
      dsimp [u, v]; simp [zero_pow (Nat.succ_ne_zero q), zero_pow (Nat.succ_ne_zero p)]
    rw [hbdry, zero_sub] at hibp
    rw [hibp, ih (p + 1), show p + 1 + q + 1 = p + (q + 1) + 1 by omega]
    have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_p : (((p + 1).factorial : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ p
    have hfac_q : (((q + 1).factorial : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ q
    push_cast; rw [hfac_p, hfac_q]; simp only [Nat.cast_add, Nat.cast_one]; field_simp

/-- Integration of ordinary successive-difference monomials on $\Delta^k_x$: for $k \in \mathbb{N}$,
$a \in \mathbb{N}^{k+1}$, and $x \ge 0$,
$\int_{\Delta^k_x} u_1^{a_1}(u_2 - u_1)^{a_2}\cdots(x - u_k)^{a_{k+1}}\,du =
\frac{a_1!\cdots a_{k+1}!}{(|a| + k)!} x^{|a|+k}$. -/
theorem integral_orderedSimplex_stepDiff_monomial (k : ℕ) (a : Fin (k + 1) → ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    (∫ u in orderedSimplex k x, ∏ j : Fin (k + 1), stepDiff x u j ^ a j) =
      ((∏ j, (a j).factorial : ℕ) : ℝ) / (((∑ j, a j) + k).factorial : ℝ) *
        x ^ ((∑ j, a j) + k) := by
  induction k generalizing x with
  | zero =>
    have h1 : (fun u : Fin 0 → ℝ ↦ ∏ j : Fin 1, stepDiff x u j ^ a j) = fun _ ↦ x ^ a 0 := by
      ext; simp
    have huniv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by ext; simp
      rw [hpi, MeasureTheory.volume_pi_pi]; simp
    have hsum0 : (∑ j : Fin (0 + 1), a j) = a 0 := by simp
    have hprod0 : (∏ j : Fin (0 + 1), (a j).factorial) = (a 0).factorial := by simp
    rw [h1, orderedSimplex_zero, MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.Measure.real, huniv, hsum0, hprod0]
    simp only [ENNReal.toReal_one, one_mul, add_zero]
    have hfac : ((a 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  | succ k ih =>
    let b : Fin (k + 1) → ℕ := Fin.init a
    let m : ℕ := a (Fin.last (k + 1))
    have ha : a = Fin.snoc b m := (Fin.snoc_init_self a).symm
    have hcont : Continuous fun u : Fin (k + 1) → ℝ ↦ ∏ j : Fin (k + 2), stepDiff x u j ^ a j :=
      continuous_prod_univ (fun j (u : Fin (k + 1) → ℝ) ↦ stepDiff x u j ^ a j) fun j ↦
        (continuous_stepDiff x j).pow (a j)
    rw [integral_orderedSimplex_succ k hx hcont]
    have hcongr : ∀ t ∈ Set.uIcc 0 x,
        (∫ v in orderedSimplex k t, ∏ j : Fin (k + 2), stepDiff x (Fin.snoc v t) j ^ a j) =
          (((∏ i : Fin (k + 1), (b i).factorial : ℕ) : ℝ) / (((∑ i, b i) + k).factorial : ℝ)) *
            (t ^ ((∑ i, b i) + k) * (x - t) ^ m) := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have hprod : ∀ v : Fin k → ℝ, (∏ j : Fin (k + 2), stepDiff x (Fin.snoc v t) j ^ a j) =
          (∏ i : Fin (k + 1), stepDiff t v i ^ b i) * (x - t) ^ m := fun v ↦ by
        rw [Fin.prod_univ_castSucc]; simp_rw [stepDiff_snoc_castSucc]
        rw [stepDiff_snoc_last]; simp only [b, m, Fin.init_def]
      simp_rw [hprod, MeasureTheory.integral_mul_const, ih b ht.1]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_pow_mul_sub_pow ((∑ i, b i) + k) m]
    have hprod_a : (∏ j, (a j).factorial) = (∏ i, (b i).factorial) * m.factorial := by
      rw [ha, Fin.prod_univ_castSucc]; simp
    have hsum_a : ∑ j, a j = (∑ i, b i) + m := by rw [ha, Fin.sum_univ_castSucc]; simp
    have hden1 : (((∑ i, b i) + k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden2 : (((∑ i, b i) + k + m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hprod_a, hsum_a, show (∑ i, b i) + m + (k + 1) = (∑ i, b i) + k + m + 1 by omega]
    push_cast; field_simp

/-- Integration of divided-power successive-difference monomials on $\Delta^k_x$: for
$k \in \mathbb{N}$, $a \in \mathbb{N}^{k+1}$, and $x \ge 0$,
$\int_{\Delta^k_x} u_1^{(a_1)}(u_2 - u_1)^{(a_2)}\cdots(x - u_k)^{(a_{k+1})}\,du = x^{(|a|+k)}$. -/
theorem integral_orderedSimplex_stepDiff_divPow (k : ℕ) (a : Fin (k + 1) → ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    (∫ u in orderedSimplex k x, ∏ j : Fin (k + 1), divPow (stepDiff x u j) (a j)) =
      divPow x ((∑ j, a j) + k) := by
  have hprod : (fun u : Fin k → ℝ ↦ ∏ j : Fin (k + 1), divPow (stepDiff x u j) (a j)) =
      fun u ↦ (∏ j : Fin (k + 1), ((a j).factorial : ℝ))⁻¹ *
        (∏ j : Fin (k + 1), stepDiff x u j ^ a j) := by
    ext u; simp only [divPow, div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hprod]; simp_rw [MeasureTheory.integral_const_mul,
    integral_orderedSimplex_stepDiff_monomial k a hx, divPow]
  have h1 : (∏ j : Fin (k + 1), ((a j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((∑ j, a j) + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp

/-! ### Theorem 6 and Example 7: Series and Products of Successive Differences -/

private lemma integral_norm_stepDiff_monomial_le {k : ℕ} {x : ℝ} (hx : 0 ≤ x) (c : ℝ)
    (a : Fin (k + 1) → ℕ) :
    (∫ u in orderedSimplex k x, ‖c * ∏ j : Fin (k + 1), stepDiff x u j ^ a j‖) ≤
      (|c| * x ^ totalDeg a) * MeasureTheory.volume.real (orderedSimplex k x) := by
  have hcont : Continuous fun u : Fin k → ℝ ↦ ‖c * ∏ j : Fin (k + 1), stepDiff x u j ^ a j‖ :=
    (continuous_const.mul (continuous_prod_univ (fun j (u : Fin k → ℝ) ↦ stepDiff x u j ^ a j)
      fun j ↦ (continuous_stepDiff x j).pow _)).norm
  calc
    (∫ u in orderedSimplex k x, ‖c * ∏ j : Fin (k + 1), stepDiff x u j ^ a j‖) ≤
        ∫ _ in orderedSimplex k x, (|c| * x ^ totalDeg a) := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_orderedSimplex_of_continuous x hcont)
        (integrableOn_orderedSimplex_of_continuous x continuous_const)
        (measurableSet_orderedSimplex k x) fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_prod_finset]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      calc (∏ j : Fin (k + 1), |stepDiff x u j ^ a j|) ≤ ∏ j : Fin (k + 1), x ^ a j :=
            prod_abs_le_prod Finset.univ _ _ fun j _ ↦ by
              rw [abs_of_nonneg (pow_nonneg (stepDiff_nonneg hx hu j) _)]
              exact pow_le_pow_left₀ (stepDiff_nonneg hx hu j) (stepDiff_le hu j) (a j)
        _ = x ^ totalDeg a := by rw [totalDeg, Finset.prod_pow_eq_pow_sum]
    _ = (|c| * x ^ totalDeg a) * MeasureTheory.volume.real (orderedSimplex k x) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-- Term-by-term integration of ordinary successive-difference series on $\Delta^k_x$: if
$x \ge 0$ and $\sum_{a \in \mathbb{N}^{k+1}} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^{k+1}} f_a \prod_{j=0}^k \Delta_j(u)^{a_j}\right) du
= \sum_{a \in \mathbb{N}^{k+1}} \frac{a_0!\cdots a_k!}{(|a|+k)!} f_a x^{|a|+k}$. -/
theorem hasSum_integral_orderedSimplex_stepDiff_series {k : ℕ} (f : (Fin (k + 1) → ℕ) → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hf : Summable (fun a : Fin (k + 1) → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun a : Fin (k + 1) → ℕ ↦
        ((∏ j, (a j).factorial : ℕ) : ℝ) / (((∑ j, a j) + k).factorial : ℝ) *
          f a * x ^ ((∑ j, a j) + k))
      (∫ u in orderedSimplex k x,
        ∑' a : Fin (k + 1) → ℕ, f a * ∏ j : Fin (k + 1), stepDiff x u j ^ a j) := by
  have hsum_int : HasSum
      (fun a : Fin (k + 1) → ℕ ↦
        ∫ u in orderedSimplex k x, f a * ∏ j : Fin (k + 1), stepDiff x u j ^ a j)
      (∫ u in orderedSimplex k x,
        ∑' a : Fin (k + 1) → ℕ, f a * ∏ j : Fin (k + 1), stepDiff x u j ^ a j) :=
    MeasureTheory.hasSum_integral_of_summable_integral_norm
      (fun a ↦ integrableOn_orderedSimplex_of_continuous x (continuous_const.mul
        (continuous_prod_univ (fun j (u : Fin k → ℝ) ↦ stepDiff x u j ^ a j) fun j ↦
          (continuous_stepDiff x j).pow _)))
      (Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun a ↦ integral_norm_stepDiff_monomial_le hx (f a) a)
        (hf.mul_right (MeasureTheory.volume.real (orderedSimplex k x))))
  refine hsum_int.congr_fun fun a ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_orderedSimplex_stepDiff_monomial k a hx]; ring

/-- Term-by-term integration of divided-power successive-difference series on $\Delta^k_x$: if
$x \ge 0$ and $\sum_{a \in \mathbb{N}^{k+1}} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^{k+1}} f_a \prod_{j=0}^k \Delta_j(u)^{(a_j)}\right)
du = \sum_{a \in \mathbb{N}^{k+1}} f_a x^{(|a|+k)}$. -/
theorem hasSum_integral_orderedSimplex_stepDiff_divPow_series {k : ℕ}
    (f : (Fin (k + 1) → ℕ) → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable (fun a : Fin (k + 1) → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum (fun a : Fin (k + 1) → ℕ ↦ f a * divPow x ((∑ j, a j) + k))
      (∫ u in orderedSimplex k x,
        ∑' a : Fin (k + 1) → ℕ, f a * ∏ j : Fin (k + 1), divPow (stepDiff x u j) (a j)) := by
  have hmain := hasSum_integral_orderedSimplex_stepDiff_series
    (fun a : Fin (k + 1) → ℕ ↦ f a / ∏ j : Fin (k + 1), ((a j).factorial : ℝ)) hx
    (summable_div_prod_factorial f hx hf)
  have heq_int : (∫ u in orderedSimplex k x, ∑' a : Fin (k + 1) → ℕ,
      (f a / ∏ j : Fin (k + 1), ((a j).factorial : ℝ)) *
        ∏ j : Fin (k + 1), stepDiff x u j ^ a j) =
      ∫ u in orderedSimplex k x, ∑' a : Fin (k + 1) → ℕ,
        f a * ∏ j : Fin (k + 1), divPow (stepDiff x u j) (a j) := by
    congr 1 with u; congr 1 with a; simp only [divPow, Finset.prod_div_distrib]; ring
  rw [heq_int] at hmain
  refine hmain.congr_fun fun a ↦ ?_
  have h1 : (∏ j : Fin (k + 1), ((a j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((∑ j, a j) + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [divPow]; push_cast; field_simp

/-- Term-by-term integration of ordinary successive-difference series on $\Delta^k_x$, grouped by
total degree $n \ge k$: if $x \ge 0$ and $\sum_{a \in \mathbb{N}^{k+1}} |f_a| x^{|a|} < \infty$,
then $\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^{k+1}} f_a \prod_{j=0}^k \Delta_j(u)^{a_j}
\right) du = \sum_{n=k}^{\infty} \left(\sum_{|a| = n - k} \frac{a_0!\cdots a_k!}{n!}
f_a\right) x^n$. -/
theorem hasSum_integral_orderedSimplex_stepDiff_series_grouped {k : ℕ}
    (f : (Fin (k + 1) → ℕ) → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable (fun a : Fin (k + 1) → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun n : ℕ ↦
        if k ≤ n then
          (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (n - k),
            ((∏ j, (a j).factorial : ℕ) : ℝ) / (n.factorial : ℝ) * f a) * x ^ n
        else 0)
      (∫ u in orderedSimplex k x,
        ∑' a : Fin (k + 1) → ℕ, f a * ∏ j : Fin (k + 1), stepDiff x u j ^ a j) := by
  refine hasSum_grouped_of_piAntidiag k _ _ _
    (hasSum_integral_orderedSimplex_stepDiff_series f hx hf)
    (fun d ↦ ?_) (fun n hn ↦ by simp [show ¬(k ≤ n) by omega])
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_deg : ∑ j : Fin (k + 1), a j = d := (Finset.mem_piAntidiag.mp ha).1
  rw [ha_deg, add_comm d k]

/-- Term-by-term integration of divided-power successive-difference series on $\Delta^k_x$,
grouped by total degree $n \ge k$: if $x \ge 0$ and
$\sum_{a \in \mathbb{N}^{k+1}} |f_a| x^{|a|} < \infty$, then
$\int_{\Delta^k_x} \left(\sum_{a \in \mathbb{N}^{k+1}} f_a \prod_{j=0}^k \Delta_j(u)^{(a_j)}\right)
du = \sum_{n=k}^{\infty} \left(\sum_{|a| = n - k} f_a\right) x^{(n)}$. -/
theorem hasSum_integral_orderedSimplex_stepDiff_divPow_series_grouped {k : ℕ}
    (f : (Fin (k + 1) → ℕ) → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable (fun a : Fin (k + 1) → ℕ ↦ |f a| * x ^ totalDeg a)) :
    HasSum
      (fun n : ℕ ↦
        if k ≤ n then
          (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (n - k), f a) *
            divPow x n
        else 0)
      (∫ u in orderedSimplex k x,
        ∑' a : Fin (k + 1) → ℕ, f a * ∏ j : Fin (k + 1), divPow (stepDiff x u j) (a j)) := by
  refine hasSum_grouped_of_piAntidiag k _ _ _
    (hasSum_integral_orderedSimplex_stepDiff_divPow_series f hx hf)
    (fun d ↦ ?_) (fun n hn ↦ by simp [show ¬(k ≤ n) by omega])
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_deg : ∑ j : Fin (k + 1), a j = d := (Finset.mem_piAntidiag.mp ha).1
  rw [ha_deg, add_comm d k]

/-- Discrete successive differences along a tuple $t \in \mathbb{N}^k$ with endpoints $0$ and $n$.
-/
@[expose] def natStepDiff {k : ℕ} (n : ℕ) (t : Fin k → ℕ) (j : Fin (k + 1)) : ℕ :=
  (if h : j.val = k then n else t ⟨j.val, by omega⟩) -
    (if h : j.val = 0 then 0 else t ⟨j.val - 1, by omega⟩)

/-- Discrete sums $U_{k,n} = \sum_{0 < n_1 < \dots < n_k < n} n_1(n_2 - n_1)\cdots(n - n_k)$. -/
@[expose] def discreteU (k n : ℕ) : ℕ :=
  ∑ t ∈ strictIntSimplex n k, ∏ j : Fin (k + 1), natStepDiff n t j

theorem discreteU_def (k n : ℕ) :
    discreteU k n = ∑ t ∈ strictIntSimplex n k, ∏ j : Fin (k + 1), natStepDiff n t j := rfl

private lemma two_mul_sum_icc (m : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith [show 2 * ((∑ i ∈ Finset.Icc 1 m, i) + (m + 1)) =
      2 * (∑ i ∈ Finset.Icc 1 m, i) + 2 * (m + 1) by ring,
      show m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 1 + 1) by ring]

private lemma sum_icc_mul_sub (n : ℕ) :
    6 * ∑ i ∈ Finset.Icc 1 (n - 1), i * (n - i) = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [show m + 1 - 1 = m by omega] at ih
      rw [show m + 1 + 1 - 1 = m + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hsplit : ∑ i ∈ Finset.Icc 1 m, i * (m + 1 + 1 - i) =
          (∑ i ∈ Finset.Icc 1 m, i * (m + 1 - i)) + ∑ i ∈ Finset.Icc 1 m, i := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := (Finset.mem_Icc.mp hi).2
        rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, mul_add, mul_one]
      rw [hsplit, show m + 1 + 1 - (m + 1) = 1 by omega, mul_one]
      calc 6 * ((∑ i ∈ Finset.Icc 1 m, i * (m + 1 - i)) + (∑ i ∈ Finset.Icc 1 m, i) + (m + 1))
          = 6 * (∑ i ∈ Finset.Icc 1 m, i * (m + 1 - i)) +
              3 * (2 * ∑ i ∈ Finset.Icc 1 m, i) + 6 * (m + 1) := by ring
        _ = m * (m + 1) * (m + 1 + 1) + 3 * (m * (m + 1)) + 6 * (m + 1) := by
            rw [ih, two_mul_sum_icc m]
        _ = (m + 1) * (m + 1 + 1) * (m + 1 + 1 + 1) := by ring

/-- Base case $U_{1,n} = (n - 1)n(n + 1) / 6$. -/
theorem discreteU_one (n : ℕ) : discreteU 1 n = (n - 1) * n * (n + 1) / 6 := by
  rw [discreteU_def]
  have hsum : (∑ t ∈ strictIntSimplex n 1, ∏ j : Fin 2, natStepDiff n t j) =
      ∑ i ∈ Finset.Icc 1 (n - 1), i * (n - i) := by
    refine Finset.sum_bij (fun t _ ↦ t 0) ?_ ?_ ?_ ?_
    · intro t ht; rcases mem_strictIntSimplex.mp ht with ⟨h0, _, hn⟩
      exact Finset.mem_Icc.mpr ⟨h0 0, by have := hn 0; omega⟩
    · intro t₁ _ t₂ _ h; ext i; fin_cases i; exact h
    · intro i hi; have hib := Finset.mem_Icc.mp hi
      refine ⟨fun _ ↦ i, mem_strictIntSimplex.mpr ⟨fun _ ↦ hib.1, ?_, fun _ ↦ by omega⟩, rfl⟩
      intro a b hab; fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
    · intro t _; rw [Fin.prod_univ_two]; simp [natStepDiff]
  rw [hsum, ← sum_icc_mul_sub n, Nat.mul_div_cancel_left _ (by omega)]

private lemma natStepDiff_snoc_castSucc {k : ℕ} (n i : ℕ) (s : Fin k → ℕ) (j : Fin (k + 1)) :
    natStepDiff n (Fin.snoc s i) j.castSucc = natStepDiff i s j := by
  dsimp only [natStepDiff]; simp only [Fin.val_castSucc]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · simp only [Fin.val_last, Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceDIte]
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.snoc_last]
    split_ifs with hk; · rfl
    · rw [show (⟨k - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc from rfl,
        Fin.snoc_castSucc]
  · simp only [Fin.val_castSucc, Nat.ne_of_lt r.isLt, Nat.ne_of_lt (Nat.lt_succ_of_lt r.isLt),
      ↓reduceDIte]
    rw [show (⟨r.val, by omega⟩ : Fin (k + 1)) = r.castSucc from rfl, Fin.snoc_castSucc]
    split_ifs with hr; · rfl
    · rw [show (⟨r.val - 1, by omega⟩ : Fin (k + 1)) =
        (⟨r.val - 1, by omega⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc]

private lemma natStepDiff_snoc_last {k : ℕ} (n i : ℕ) (s : Fin k → ℕ) :
    natStepDiff n (Fin.snoc s i) (Fin.last (k + 1)) = n - i := by
  dsimp only [natStepDiff]
  simp only [Fin.val_last, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [show (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp),
    Fin.snoc_last]

/-- Recursion $U_{k+1,n} = \sum_{i=k+1}^{n-1} (n - i)\, U_{k,i}$. -/
theorem discreteU_succ (k n : ℕ) :
    discreteU (k + 1) n = ∑ i ∈ Finset.Icc (k + 1) (n - 1), (n - i) * discreteU k i := by
  rw [discreteU_def]
  have hfiber : ∀ t ∈ strictIntSimplex n (k + 1),
      t (Fin.last k) ∈ Finset.Icc (k + 1) (n - 1) := fun t ht ↦ by
    rcases mem_strictIntSimplex.mp ht with ⟨h0, hmono, hn⟩
    have hlower : ∀ m (hm : m ≤ k), m + 1 ≤ t ⟨m, by omega⟩ := by
      intro m; induction m with
      | zero => intro _; exact h0 ⟨0, by omega⟩
      | succ m ih =>
        intro hm
        have hlt :=
          hmono (show (⟨m, by omega⟩ : Fin (k + 1)) < ⟨m + 1, by omega⟩ from Nat.lt_succ_self m)
        have := ih (by omega); omega
    exact Finset.mem_Icc.mpr ⟨hlower k le_rfl, by have := hn (Fin.last k); omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hfiber]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hib := Finset.mem_Icc.mp hi; rw [discreteU_def, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ ↦ Fin.init t) ?_ ?_ ?_ ?_
  · intro t ht; rcases Finset.mem_filter.mp ht with ⟨ht_mem, hlast⟩
    rcases mem_strictIntSimplex.mp ht_mem with ⟨h0, hmono, _⟩; rw [mem_strictIntSimplex]
    refine ⟨fun j ↦ h0 j.castSucc, fun _ _ hj ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hj),
      fun j ↦ ?_⟩
    rw [← hlast]; exact hmono (Fin.castSucc_lt_last j)
  · intro t₁ ht₁ t₂ ht₂ hinit
    have hl₁ := (Finset.mem_filter.mp ht₁).2; have hl₂ := (Finset.mem_filter.mp ht₂).2
    rw [← Fin.snoc_init_self t₁, ← Fin.snoc_init_self t₂, hinit, hl₁, hl₂]
  · intro s hs; rcases mem_strictIntSimplex.mp hs with ⟨hs0, hsmono, hsi⟩
    refine ⟨Fin.snoc s i, Finset.mem_filter.mpr ⟨mem_strictIntSimplex.mpr ⟨?_, ?_, ?_⟩, ?_⟩,
      by simp⟩
    · refine Fin.lastCases (by simp; omega) (fun j ↦ by simpa using hs0 j)
    · intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
        intro hab
      · exact absurd hab (lt_irrefl _)
      · exfalso; exact not_lt_of_gt (Fin.castSucc_lt_last b') hab
      · simpa using hsi a'
      · simpa using hsmono (Fin.castSucc_lt_castSucc_iff.mp hab)
    · refine Fin.lastCases (by simp; omega) (fun j ↦ by have := hsi j; simp; omega)
    · simp
  · intro t ht; have hlast := (Finset.mem_filter.mp ht).2
    have ht_eq : t = Fin.snoc (Fin.init t) i := by rw [← hlast]; exact (Fin.snoc_init_self t).symm
    conv_lhs => rw [ht_eq]
    rw [Fin.prod_univ_castSucc]; simp_rw [natStepDiff_snoc_castSucc]
    rw [natStepDiff_snoc_last, mul_comm]

/-- Continuous analogue $V_k(x) := \int_{\Delta^k_x} u_1(u_2 - u_1)\cdots(x - u_k)\,du$ of
$U_{k,n}$. -/
@[expose] noncomputable def continuousV (k : ℕ) (x : ℝ) : ℝ :=
  ∫ u in orderedSimplex k x, ∏ j : Fin (k + 1), stepDiff x u j

theorem continuousV_def (k : ℕ) (x : ℝ) :
    continuousV k x = ∫ u in orderedSimplex k x, ∏ j : Fin (k + 1), stepDiff x u j := rfl

private lemma continuousV_eq_all (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    continuousV k x = x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  rw [continuousV_def]
  have h1 : (fun u : Fin k → ℝ ↦ ∏ j : Fin (k + 1), stepDiff x u j) =
      fun u ↦ ∏ j : Fin (k + 1), stepDiff x u j ^ (1 : ℕ) := by ext u; simp
  rw [h1, integral_orderedSimplex_stepDiff_monomial k (fun _ ↦ 1) hx]
  have hsum : (∑ _ : Fin (k + 1), (1 : ℕ)) + k = 2 * k + 1 := by simp; omega
  have hprod : (∏ _ : Fin (k + 1), (1 : ℕ).factorial) = 1 := by simp
  rw [hsum, hprod]; simp [div_eq_mul_inv, mul_comm]

/-- Base case $V_1(x) = x^3 / 6$ for $x \ge 0$. -/
theorem continuousV_one {x : ℝ} (hx : 0 ≤ x) : continuousV 1 x = x ^ 3 / 6 := by
  rw [continuousV_eq_all 1 hx]; norm_num [Nat.factorial]

/-- Recursion $V_{k+1}(x) = \int_0^x (x - t)\,V_k(t)\,dt$ for $x \ge 0$. -/
theorem continuousV_succ (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    continuousV (k + 1) x = ∫ t in (0 : ℝ)..x, (x - t) * continuousV k t := by
  rw [continuousV_def]
  have hcont : Continuous fun u : Fin (k + 1) → ℝ ↦ ∏ j : Fin (k + 2), stepDiff x u j :=
    continuous_prod_univ (fun j (u : Fin (k + 1) → ℝ) ↦ stepDiff x u j) fun j ↦
      continuous_stepDiff x j
  rw [integral_orderedSimplex_succ k hx hcont]
  congr 1 with t
  have hprod : ∀ v : Fin k → ℝ, (∏ j : Fin (k + 2), stepDiff x (Fin.snoc v t) j) =
      (x - t) * (∏ i : Fin (k + 1), stepDiff t v i) := fun v ↦ by
    rw [Fin.prod_univ_castSucc]; simp_rw [stepDiff_snoc_castSucc]
    rw [stepDiff_snoc_last, mul_comm]
  simp_rw [hprod, MeasureTheory.integral_const_mul, continuousV_def]

/-- Closed form $V_k(x) = \frac{x^{2k+1}}{(2k+1)!}$ for all $k \in \mathbb{N}$ and $x \ge 0$. -/
theorem continuousV_eq (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    continuousV k x = x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
  continuousV_eq_all k hx

end Papers.arxiv_2507_14460
