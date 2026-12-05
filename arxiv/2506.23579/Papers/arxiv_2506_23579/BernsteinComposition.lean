module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Raşa, "Kernels for composition of positive linear operators",
   arXiv:2506.23579 (v1), https://arxiv.org/abs/2506.23579v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23579.Defs

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Diagonal Bernstein Representations for Composed Bernstein–Durrmeyer Kernels
(`arXiv:2506.23579v1`, Section 2)

Formalizes Section 2 of Abel, Acu, Heilmann, and Raşa (`arXiv:2506.23579v1`) on
explicit diagonal Bernstein-basis kernel formulas for composed Bernstein–Durrmeyer operators under
standard Lean axioms.

## Main declarations

* `bernsteinCompKernel_two_eq_sum_shiftedLegendre`,
  `bernsteinCompKernel_two_eq_double_sum_bernstein`: spectral and signed double-Bernstein formulas
  for $K_{m, n}(x, y)$.
* `sum_choose_mul_bernsteinPolynomial_Icc`, `sum_bernstein_descFactorial_mul`,
  `bernsteinCompKernel_two_eq`, `bernsteinDurrmeyer_comp_two_eq`, `bernsteinCompKernel_two_comm`:
  Theorem 1 diagonal Bernstein representation of $K_{m, n}$, operator integral formula, and
  symmetry.
* `bernsteinCompKernelTuple_eq_sum`, `bernsteinCompKernelTuple_two_eq_scaled_integral`,
  `unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel`: Remark 2 multi-index closed
  form, repaired $r = 2$ integral formula, and prefactor counterexample.
* `sum_bernstein_descFactorial_Icc`, `sum_choose_chu_vandermonde_Icc`,
  `bernsteinCompKernel_three_eq`, `bernsteinCompKernel_three_eq_factorial`,
  `bernsteinDurrmeyer_comp_three_eq`: Theorem 3 binomial and factorial kernel formulas for
  $K_{n_3, n_2, n_1}$ and operator consequence.

## Source correspondence

In `AAHR-Kernel-representations-arXiv.tex`, Section 2:
* Lines 211–229:
  `Polynomial.eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial`,
  `bernsteinCompKernel_two_eq_sum_shiftedLegendre`,
  `bernsteinCompKernel_two_eq_double_sum_bernstein`.
* Theorem 1 (`\label{P1}`, `\label{eq.w1}`–`\label{eq.w3}`, lines 236–314):
  `bernsteinPolynomial.sum`,
  `Polynomial.integral_eval_bernsteinPolynomial`, `Polynomial.bernsteinPolynomial_mul`,
  `sum_bernstein_descFactorial_mul`, `sum_choose_mul_bernsteinPolynomial_Icc`,
  `bernsteinCompKernel_two_eq`, `bernsteinDurrmeyer_comp_two_eq`, `bernsteinCompKernel_two_comm`.
* Remark 2 (lines 316–337): `bernsteinCompKernelTuple_eq_sum`,
  `bernsteinCompKernelTuple_two_eq_scaled_integral`,
  `unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel` (general-$r$ repair in
  `CoeffIdentities.lean`).
* Theorem 3 (lines 342–450): `sum_bernstein_descFactorial_Icc`, `sum_choose_chu_vandermonde_Icc`,
  `bernsteinCompKernel_three_eq`, `bernsteinCompKernel_three_eq_factorial`,
  `bernsteinDurrmeyer_comp_three_eq`.

## Formalization Notes

First display of Remark 2 (lines 319–323 of `arXiv:2506.23579v1`) omits $\prod_{i=1}^r (n_i + 1)$,
refuted at $r = 2, n_1 = n_2 = 1, x = y = 0$ by
`unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel` ($1 / 3 \ne 4 / 3$); the second
display (lines 328–335) includes this prefactor (`bernsteinCompKernelTuple_eq_sum`). See
`README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace Papers.arxiv_2506_23579

/-! ### 1. Spectral Bernstein-Basis Expansion of $K_{m, n}(x, y)$ (Lines 211–230) -/

/-- Spectral expansion of the two-operator composition kernel $K_{m, n}(x, y)$ in the orthonormal
Rodrigues shifted Legendre basis up to degree $\min \{m, n\}$. -/
theorem bernsteinCompKernel_two_eq_sum_shiftedLegendre (m n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [m, n] x y =
      ∑ k ∈ Finset.range (min m n + 1),
        bernsteinDurrmeyerEigenval m k * bernsteinDurrmeyerEigenval n k *
          (shiftedLegendreRodrigues k).eval x * (shiftedLegendreRodrigues k).eval y := by
  rw [bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues (by simp : [m, n] ≠ []) x y,
    bernsteinMinDeg_two]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- Signed double-Bernstein expansion of $K_{m, n}(x, y)$ over all pairs $p_{k, i}(x) p_{k, j}(y)$
with $0 \le i, j \le k \le \min \{m, n\}$. -/
theorem bernsteinCompKernel_two_eq_double_sum_bernstein (m n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [m, n] x y =
      ∑ k ∈ Finset.range (min m n + 1),
        ((m.descFactorial k : ℝ) / ((m + k + 1).descFactorial k : ℝ)) *
          ((n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ)) *
          (2 * (k : ℝ) + 1) *
          (∑ i ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * (bernsteinPolynomial ℝ k i).eval x) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * (bernsteinPolynomial ℝ k j).eval y) := by
  rw [bernsteinCompKernel_two_eq_sum_shiftedLegendre]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) = 2 * (k : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  rw [bernsteinDurrmeyerEigenval_apply, bernsteinDurrmeyerEigenval_apply,
    eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial k x,
    eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial k y]
  linear_combination ((m.descFactorial k : ℝ) / ((m + k + 1).descFactorial k : ℝ)) *
    ((n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ)) *
    (∑ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ i * (k.choose i : ℝ) * (bernsteinPolynomial ℝ k i).eval x) *
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * (bernsteinPolynomial ℝ k j).eval y) * hsq

/-! ### 2. Well-Known Basis Formulas (`eq.w1`–`eq.w3`) & Proof of Theorem 1 (Lines 236–314) -/

private lemma bernsteinPolynomial_eval_eq (R : Type*) [CommRing R] (n k : ℕ) (x : R) :
    (bernsteinPolynomial R n k).eval x = (n.choose k : R) * x ^ k * (1 - x) ^ (n - k) := by
  simp [bernsteinPolynomial]

private lemma setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma sum_bernsteinPolynomial_eval (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
  rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

private lemma setIntegral_bernsteinPolynomial_eval_mul {m n μ ν : ℕ} (hμ : μ ≤ m) (hν : ν ≤ n) :
    ∫ t in Set.Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ m μ).eval t * (bernsteinPolynomial ℝ n ν).eval t =
      ((m.choose μ : ℝ) * (n.choose ν : ℝ)) /
        (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ)) := by
  rw [setIntegral_Icc_eq_intervalIntegral, integral_eval_bernsteinPolynomial_mul hμ hν]

private lemma descFactorial_vandermonde_self (a b : ℕ) :
    ((a + b).descFactorial a : ℝ) =
      (a.factorial : ℝ) * ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * (b.choose i : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, add_comm a b,
    Nat.add_choose_eq b a a,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ b.choose i * a.choose j) a,
    Nat.cast_sum]
  refine congrArg ((a.factorial : ℝ) * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.cast_mul, mul_comm]

/-- Binomial-Bernstein index reduction identity: for $i + j \le m$ and all $x \in \mathbb{R}$,
$\sum_{\mu = i}^{m - j} \binom{\mu}{i} \binom{m - \mu}{j} p_{m, \mu}(x) =
\binom{m}{i + j} p_{i + j, i}(x)$. -/
theorem sum_choose_mul_bernsteinPolynomial_Icc (m i j : ℕ) (hij : i + j ≤ m) (x : ℝ) :
    ∑ μ ∈ Finset.Icc i (m - j),
        (μ.choose i : ℝ) * ((m - μ).choose j : ℝ) * (bernsteinPolynomial ℝ m μ).eval x =
      (m.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval x := by
  have hsplit : ∑ μ ∈ Finset.Icc i (m - j),
      (μ.choose i : ℝ) * ((m - μ).choose j : ℝ) * (bernsteinPolynomial ℝ m μ).eval x =
      ∑ r ∈ Finset.range (m - i - j + 1),
        (m.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval x *
          (bernsteinPolynomial ℝ (m - i - j) r).eval x := by
    symm
    refine Finset.sum_bij (fun r _ ↦ i + r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right i r,
        by have := Finset.mem_range.mp hr; omega⟩)
      (fun _ _ _ _ _ ↦ by omega)
      (fun μ hμ ↦ ⟨μ - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hμ; omega),
        by have := Finset.mem_Icc.mp hμ; omega⟩) fun r hr ↦ ?_
    have hr_le : i + j + r ≤ m := by have := Finset.mem_range.mp hr; omega
    have hcomb : m.choose (i + r) * (i + r).choose i * (m - (i + r)).choose j =
        m.choose (i + j) * (i + j).choose i * (m - i - j).choose r := by
      have hpos : 0 < i.factorial * j.factorial * r.factorial * (m - i - j - r).factorial := by
        positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : i + r ≤ m)
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i r)
      have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m - (i + r))
      have h4 := Nat.choose_mul_factorial_mul_factorial hij
      have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      have h6 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m - i - j)
      rw [Nat.add_sub_cancel_left] at h2 h5
      rw [show m - (i + r) - j = m - i - j - r by omega] at h3
      calc m.choose (i + r) * (i + r).choose i * (m - (i + r)).choose j *
            (i.factorial * j.factorial * r.factorial * (m - i - j - r).factorial)
        _ = m.choose (i + r) * ((i + r).choose i * i.factorial * r.factorial) *
              ((m - (i + r)).choose j * j.factorial * (m - i - j - r).factorial) := by ring
        _ = m.choose (i + r) * (i + r).factorial * (m - (i + r)).factorial := by rw [h2, h3]
        _ = m.factorial := h1
        _ = m.choose (i + j) * (i + j).factorial * (m - (i + j)).factorial := h4.symm
        _ = m.choose (i + j) * ((i + j).choose i * i.factorial * j.factorial) *
              ((m - i - j).choose r * r.factorial * (m - i - j - r).factorial) := by
              rw [Nat.sub_add_eq, h5, h6]
        _ = m.choose (i + j) * (i + j).choose i * (m - i - j).choose r *
              (i.factorial * j.factorial * r.factorial * (m - i - j - r).factorial) := by ring
    have hcombR : (m.choose (i + r) : ℝ) * ((i + r).choose i : ℝ) * ((m - (i + r)).choose j : ℝ) =
        (m.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * ((m - i - j).choose r : ℝ) := by
      exact_mod_cast hcomb
    have hpow1 : x ^ (i + r) = x ^ i * x ^ r := pow_add x i r
    have hpow2 : (1 - x) ^ (m - (i + r)) = (1 - x) ^ j * (1 - x) ^ (m - i - j - r) := by
      rw [show m - (i + r) = j + (m - i - j - r) by omega, pow_add]
    rw [bernsteinPolynomial_eval_eq, bernsteinPolynomial_eval_eq, bernsteinPolynomial_eval_eq,
      show i + j - i = j by omega, hpow1, hpow2]
    linear_combination (x ^ i * x ^ r * (1 - x) ^ j * (1 - x) ^ (m - i - j - r)) * hcombR.symm
  rw [hsplit, ← Finset.mul_sum, sum_bernsteinPolynomial_eval, mul_one]

private lemma sum_bernstein_choose_sub_choose (n i j : ℕ) (y : ℝ) :
    ∑ ν ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n ν).eval y * (ν.choose i : ℝ) * ((n - ν).choose j : ℝ) =
      (n.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval y := by
  by_cases hij : i + j ≤ n
  · rw [← sum_choose_mul_bernsteinPolynomial_Icc n i j hij y,
      Finset.sum_congr rfl (fun ν _ ↦ show (bernsteinPolynomial ℝ n ν).eval y *
          (ν.choose i : ℝ) * ((n - ν).choose j : ℝ) =
        (ν.choose i : ℝ) * ((n - ν).choose j : ℝ) *
          (bernsteinPolynomial ℝ n ν).eval y by ring)]
    symm
    refine Finset.sum_subset (fun ν hν ↦ Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hν; omega)) fun ν hν hnot ↦ ?_
    have hν_le : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - ν < j), Nat.cast_zero, mul_zero, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hij), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hν_le : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    by_cases hiν : i ≤ ν
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - ν < j), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hiν), Nat.cast_zero, mul_zero, zero_mul]

/-- Closed-form evaluation of the weighted Bernstein falling-factorial sum
$\sum_{\nu=0}^n p_{n, \nu}(y) (m + n - \mu - \nu)^{\underline{m - \mu}}
(\mu + \nu)^{\underline{\mu}}$ for $\mu \le m$ and $y \in \mathbb{R}$. -/
theorem sum_bernstein_descFactorial_mul (m n : ℕ) {μ : ℕ} (hμ : μ ≤ m) (y : ℝ) :
    ∑ ν ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n ν).eval y *
          ((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ) =
      ∑ i ∈ Finset.range (μ + 1), (μ.choose i : ℝ) *
        ∑ j ∈ Finset.range (m - μ + 1),
          ((m - μ).choose j : ℝ) * (n.choose (i + j) : ℝ) *
            (μ.factorial : ℝ) * ((m - μ).factorial : ℝ) *
            (bernsteinPolynomial ℝ (i + j) i).eval y := by
  have hterm (ν : ℕ) (hν : ν ∈ Finset.range (n + 1)) :
      (bernsteinPolynomial ℝ n ν).eval y *
          ((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ) =
        ∑ i ∈ Finset.range (μ + 1), ∑ j ∈ Finset.range (m - μ + 1),
          (μ.choose i : ℝ) * ((m - μ).choose j : ℝ) *
            (μ.factorial : ℝ) * ((m - μ).factorial : ℝ) *
            ((bernsteinPolynomial ℝ n ν).eval y * (ν.choose i : ℝ) * ((n - ν).choose j : ℝ)) := by
    have hνn : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [show m + n - μ - ν = (m - μ) + (n - ν) by omega,
      descFactorial_vandermonde_self (m - μ) (n - ν), descFactorial_vandermonde_self μ ν,
      show (bernsteinPolynomial ℝ n ν).eval y *
            (((m - μ).factorial : ℝ) * ∑ j ∈ Finset.range (m - μ + 1),
              ((m - μ).choose j : ℝ) * ((n - ν).choose j : ℝ)) *
            ((μ.factorial : ℝ) * ∑ i ∈ Finset.range (μ + 1),
              (μ.choose i : ℝ) * (ν.choose i : ℝ)) =
          ((bernsteinPolynomial ℝ n ν).eval y * (μ.factorial : ℝ) * ((m - μ).factorial : ℝ)) *
            ((∑ i ∈ Finset.range (μ + 1), (μ.choose i : ℝ) * (ν.choose i : ℝ)) *
              (∑ j ∈ Finset.range (m - μ + 1),
                ((m - μ).choose j : ℝ) * ((n - ν).choose j : ℝ))) by ring,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_bernstein_choose_sub_choose n i j y]
  ring

private lemma choose_integral_factor_eq {m n μ ν : ℕ} (hμ : μ ≤ m) (hν : ν ≤ n) :
    ((m : ℝ) + 1) * ((n : ℝ) + 1) *
        (((m.choose μ : ℝ) * (n.choose ν : ℝ)) /
          (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ))) =
      (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
        (1 / ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ))) *
        (((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ)) := by
  have hden1a : ((m + n : ℝ) + 1) ≠ 0 := by positivity
  have hden1b : ((m + n).choose (μ + ν) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : μ + ν ≤ m + n)).ne'
  have hden2 : ((m + n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden3 : ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hden4 : ((ν.factorial : ℝ) * ((n - ν).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hnat : (m + 1) * (n + 1) * (m.choose μ * n.choose ν) *
      (μ.factorial * (m - μ).factorial) * (m + n + 1).factorial *
      (ν.factorial * (n - ν).factorial) =
      (m + 1).factorial * (n + 1).factorial *
      ((m + n - μ - ν).descFactorial (m - μ) * (μ + ν).descFactorial μ) *
      ((m + n + 1) * (m + n).choose (μ + ν)) * (ν.factorial * (n - ν).factorial) := by
    have hm1 := Nat.choose_mul_factorial_mul_factorial hμ
    have hn1 := Nat.choose_mul_factorial_mul_factorial hν
    have hmn := Nat.choose_mul_factorial_mul_factorial (by omega : μ + ν ≤ m + n)
    have hd1 := Nat.descFactorial_eq_factorial_mul_choose (m + n - μ - ν) (m - μ)
    have hd2 := Nat.descFactorial_eq_factorial_mul_choose (μ + ν) μ
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : m - μ ≤ m + n - μ - ν)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : μ ≤ μ + ν)
    rw [show m + n - μ - ν - (m - μ) = n - ν by omega] at hc1
    rw [show μ + ν - μ = ν by omega] at hc2
    have hd2' : (μ + ν).descFactorial μ * ν.factorial = (μ + ν).factorial := by
      rw [hd2, mul_comm μ.factorial, hc2]
    have hd1' : (m + n - μ - ν).descFactorial (m - μ) * (n - ν).factorial =
        (m + n - μ - ν).factorial := by
      rw [hd1, mul_comm (m - μ).factorial, hc1]
    have hL : (m + 1) * (n + 1) * (m.choose μ * n.choose ν) *
        (μ.factorial * (m - μ).factorial) * (m + n + 1).factorial *
        (ν.factorial * (n - ν).factorial) =
        (m + 1).factorial * (n + 1).factorial * (m + n + 1).factorial := by
      calc (m + 1) * (n + 1) * (m.choose μ * n.choose ν) *
            (μ.factorial * (m - μ).factorial) * (m + n + 1).factorial *
            (ν.factorial * (n - ν).factorial)
        _ = ((m + 1) * (m.choose μ * μ.factorial * (m - μ).factorial)) *
              ((n + 1) * (n.choose ν * ν.factorial * (n - ν).factorial)) *
              (m + n + 1).factorial := by ring
        _ = ((m + 1) * m.factorial) * ((n + 1) * n.factorial) * (m + n + 1).factorial := by
              rw [hm1, hn1]
        _ = (m + 1).factorial * (n + 1).factorial * (m + n + 1).factorial := by
              rw [Nat.factorial_succ m, Nat.factorial_succ n]
    have hR : (m + 1).factorial * (n + 1).factorial *
        ((m + n - μ - ν).descFactorial (m - μ) * (μ + ν).descFactorial μ) *
        ((m + n + 1) * (m + n).choose (μ + ν)) * (ν.factorial * (n - ν).factorial) =
        (m + 1).factorial * (n + 1).factorial * (m + n + 1).factorial := by
      calc (m + 1).factorial * (n + 1).factorial *
            ((m + n - μ - ν).descFactorial (m - μ) * (μ + ν).descFactorial μ) *
            ((m + n + 1) * (m + n).choose (μ + ν)) * (ν.factorial * (n - ν).factorial)
        _ = (m + 1).factorial * (n + 1).factorial * (m + n + 1) *
              ((m + n).choose (μ + ν) *
                ((μ + ν).descFactorial μ * ν.factorial) *
                ((m + n - μ - ν).descFactorial (m - μ) * (n - ν).factorial)) := by ring
        _ = (m + 1).factorial * (n + 1).factorial * (m + n + 1) *
              ((m + n).choose (μ + ν) * (μ + ν).factorial * (m + n - μ - ν).factorial) := by
              rw [hd2', hd1']
        _ = (m + 1).factorial * (n + 1).factorial * ((m + n + 1) * (m + n).factorial) := by
              rw [show m + n - (μ + ν) = m + n - μ - ν by omega] at hmn; rw [hmn]; ring
        _ = (m + 1).factorial * (n + 1).factorial * (m + n + 1).factorial := by
              rw [Nat.factorial_succ (m + n)]
    exact hL.trans hR.symm
  have hreal : (((m + 1 : ℝ) * ((n : ℝ) + 1) * ((m.choose μ : ℝ) * (n.choose ν : ℝ))) *
      ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ)) * ((m + n + 1).factorial : ℝ)) *
      ((ν.factorial : ℝ) * ((n - ν).factorial : ℝ)) =
      ((((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) *
        (((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ)) *
        (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ))) *
      ((ν.factorial : ℝ) * ((n - ν).factorial : ℝ)) := by
    exact_mod_cast hnat
  have hreal' := mul_right_cancel₀ hden4 hreal
  field_simp [hden1a, hden1b, hden2, hden3]
  linear_combination hreal'

private lemma sum_triple_swap_Icc (m : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ μ ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (μ + 1),
        ∑ j ∈ Finset.range (m - μ + 1), F μ i j) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∑ μ ∈ Finset.Icc i (m - j), F μ i j := by
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p : ℕ × ℕ × ℕ ↦ p.2.1 ≤ p.1 ∧ p.1 + p.2.2 ≤ m)
  have h1 : (∑ μ ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (μ + 1),
      ∑ j ∈ Finset.range (m - μ + 1), F μ i j) = ∑ p ∈ S, F p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμm : μ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [Finset.sum_product]; dsimp only; symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : μ + 1 ≤ m + 1)) fun i hi hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiμ : i ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m - μ + 1 ≤ m + 1)) fun j hj hnot ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjμ : j ≤ m - μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hiμ, by omega⟩ h
      · simp only [Finset.mem_range, not_lt] at hj hnot
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
    · simp only [Finset.mem_range, not_lt] at hi hnot
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
  have h2 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
      ∑ μ ∈ Finset.Icc i (m - j), F μ i j) = ∑ p ∈ S, F p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Finset.sum_product]
    dsimp only
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.range (m - i + 1))
        (Finset.range_mono (by omega : m - i + 1 ≤ m + 1)) fun j hj hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc i (m - j)) (fun μ hμ ↦ Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hμ; omega)) fun μ hμ hnot ↦ ?_]
      · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμI : i ≤ μ ∧ μ ≤ m - j := Finset.mem_Icc.mp hμ
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hμI.1, by omega⟩ h).symm
      · simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hμ hnot
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hnot h.1) (by omega)
    · simp only [Finset.mem_range, not_lt] at hj hnot
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
  exact h1.trans h2.symm

private lemma sum_triangle_collect_diag (m : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), G (i + j) i) =
      ∑ k ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range (k + 1), G k ℓ := by
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m)
  have h1 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), G (i + j) i) =
      ∑ p ∈ S, G (p.1 + p.2) p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]; dsimp only
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m - i + 1 ≤ m + 1)) fun j hj hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    · simp only [Finset.mem_range, not_lt] at hj hnot
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [h1]
  let T := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun q : ℕ × ℕ ↦ q.2 ≤ q.1)
  have h2 : ∑ p ∈ S, G (p.1 + p.2) p.1 = ∑ q ∈ T, G q.1 q.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 + p.2, p.1))
      (fun p hp ↦ by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, Nat.le_add_right _ _⟩)
      (fun p₁ _ p₂ _ h ↦ by
        have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
        ext <;> (dsimp at h1' h2'; omega))
      (fun q hq ↦ ⟨(q.2, q.1 - q.2), by
        have h := Finset.mem_filter.mp hq
        have hq1 := Finset.mem_range.mp (Finset.mem_product.mp h.1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩,
        Prod.ext (by dsimp; have := (Finset.mem_filter.mp hq).2; omega) rfl⟩)
      fun _ _ ↦ rfl
  rw [h2, Finset.sum_filter, Finset.sum_product]; dsimp only
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  symm
  rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ m + 1)) fun ℓ hℓ hnot ↦ ?_]
  · exact Finset.sum_congr rfl fun ℓ hℓ ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) h).symm
  · simp only [Finset.mem_range, not_lt] at hℓ hnot
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Diagonal Bernstein-basis representation of the two-operator composition kernel
$K_{m, n}(x, y)$ of $M_m \circ M_n$ for all $m, n \in \mathbb{N}$ and $x, y \in \mathbb{R}$. -/
theorem bernsteinCompKernel_two_eq (m n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [m, n] x y =
      (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℝ) * (n.choose k : ℝ) *
          ∑ ℓ ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y := by
  rw [bernsteinCompKernel_two]
  have hint :
      ∫ t in Set.Icc (0 : ℝ) 1, bernsteinDurrmeyerKernel n t y * bernsteinDurrmeyerKernel m x t =
        (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
          ∑ μ ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m μ).eval x *
            (1 / ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ))) *
            ∑ ν ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n ν).eval y *
              ((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ) := by
    have hfun : (fun t : ℝ ↦ bernsteinDurrmeyerKernel n t y * bernsteinDurrmeyerKernel m x t) =
        fun t : ℝ ↦ ((m : ℝ) + 1) * ((n : ℝ) + 1) *
          ∑ μ ∈ Finset.range (m + 1), ∑ ν ∈ Finset.range (n + 1),
            ((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
              ((bernsteinPolynomial ℝ m μ).eval t * (bernsteinPolynomial ℝ n ν).eval t) := by
      ext t
      rw [bernsteinDurrmeyerKernel_apply, bernsteinDurrmeyerKernel_apply,
        show (((n : ℝ) + 1) * ∑ ν ∈ Finset.range (n + 1), _) *
              (((m : ℝ) + 1) * ∑ μ ∈ Finset.range (m + 1), _) =
            ((m : ℝ) + 1) * ((n : ℝ) + 1) *
              ((∑ μ ∈ Finset.range (m + 1), _) * (∑ ν ∈ Finset.range (n + 1), _)) by ring]
      refine congrArg (((m : ℝ) + 1) * ((n : ℝ) + 1) * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hfun, integral_const_mul,
      integral_finsetSum _ fun μ _ ↦
        (continuous_finsetSum _ fun ν _ ↦ by fun_prop).integrableOn_Icc]
    have hinner (μ : ℕ) (hμ : μ ∈ Finset.range (m + 1)) :
        ∫ t in Set.Icc (0 : ℝ) 1, ∑ ν ∈ Finset.range (n + 1),
            ((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
              ((bernsteinPolynomial ℝ m μ).eval t * (bernsteinPolynomial ℝ n ν).eval t) =
          ∑ ν ∈ Finset.range (n + 1),
            ((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
              (((m.choose μ : ℝ) * (n.choose ν : ℝ)) /
                (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ))) := by
      rw [integral_finsetSum _ fun ν _ ↦
        (by fun_prop : Continuous fun _ ↦ _).integrableOn_Icc]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [integral_const_mul, setIntegral_bernsteinPolynomial_eval_mul
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hν))]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [hinner μ hμ]
    simp only [Finset.mul_sum]
    have hμm : μ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hνn : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hfac := choose_integral_factor_eq hμm hνn
    calc ((m : ℝ) + 1) * ((n : ℝ) + 1) *
          (((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
            (((m.choose μ : ℝ) * (n.choose ν : ℝ)) /
              (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ))))
      _ = ((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
            (((m : ℝ) + 1) * ((n : ℝ) + 1) *
              (((m.choose μ : ℝ) * (n.choose ν : ℝ)) /
                (((m + n : ℝ) + 1) * ((m + n).choose (μ + ν) : ℝ)))) := by ring
      _ = ((bernsteinPolynomial ℝ m μ).eval x * (bernsteinPolynomial ℝ n ν).eval y) *
            ((((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
              (1 / ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ))) *
              (((m + n - μ - ν).descFactorial (m - μ) : ℝ) *
                ((μ + ν).descFactorial μ : ℝ))) := by rw [hfac]
      _ = _ := by ring
  rw [hint]
  refine congrArg
    ((((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) * ·) ?_
  have hstep1 :
      (∑ μ ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m μ).eval x *
          (1 / ((μ.factorial : ℝ) * ((m - μ).factorial : ℝ))) *
          ∑ ν ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n ν).eval y *
            ((m + n - μ - ν).descFactorial (m - μ) : ℝ) * ((μ + ν).descFactorial μ : ℝ)) =
        ∑ μ ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (μ + 1), ∑ j ∈ Finset.range (m - μ + 1),
          (n.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval y *
            ((μ.choose i : ℝ) * ((m - μ).choose j : ℝ) * (bernsteinPolynomial ℝ m μ).eval x) := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμm : μ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [sum_bernstein_descFactorial_mul m n hμm y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne1 : (μ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((m - μ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]
  rw [hstep1, sum_triple_swap_Icc]
  have hstep2 :
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
          ∑ μ ∈ Finset.Icc i (m - j),
            (n.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval y *
              ((μ.choose i : ℝ) * ((m - μ).choose j : ℝ) * (bernsteinPolynomial ℝ m μ).eval x)) =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
          (m.choose (i + j) : ℝ) * (n.choose (i + j) : ℝ) *
            (bernsteinPolynomial ℝ (i + j) i).eval x *
            (bernsteinPolynomial ℝ (i + j) i).eval y := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ m - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, sum_choose_mul_bernsteinPolynomial_Icc m i j (by omega) x]
    ring
  rw [hstep2, sum_triangle_collect_diag m fun k ℓ ↦
    (m.choose k : ℝ) * (n.choose k : ℝ) *
      (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y]
  have hfactor :
      (∑ k ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range (k + 1),
          (m.choose k : ℝ) * (n.choose k : ℝ) *
            (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n.choose k : ℝ) *
          ∑ ℓ ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left m n)))
    fun k hk hnot ↦ ?_
  have hnk : n < k := by simp only [Finset.mem_range, not_lt] at hk hnot; omega
  rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, mul_zero, zero_mul]

/-- Diagonal Bernstein-basis integral representation of $((M_m \circ M_n) f)(x)$ for all
$m, n \in \mathbb{N}$, $f$ integrable on $[0, 1]$, and $x \in \mathbb{R}$. -/
theorem bernsteinDurrmeyer_comp_two_eq (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer m (bernsteinDurrmeyer n f) x =
      (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℝ) * (n.choose k : ℝ) *
          ∑ ℓ ∈ Finset.range (k + 1), (bernsteinPolynomial ℝ k ℓ).eval x *
            ∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ k ℓ).eval y := by
  have hop := bernsteinCompOp_eq_integral (by simp : [m, n] ≠ []) hf x
  simp only [bernsteinCompOp_cons, bernsteinCompOp_nil] at hop
  rw [hop]
  simp_rw [bernsteinCompKernel_two_eq m n x]
  let P₂ : ℝ := ((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)
  rw [show (fun y ↦ f y * (P₂ * ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℝ) *
        (n.choose k : ℝ) * ∑ ℓ ∈ Finset.range (k + 1),
          (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y)) =
      fun y ↦ P₂ * ∑ k ∈ Finset.range (min m n + 1), ∑ ℓ ∈ Finset.range (k + 1),
        ((m.choose k : ℝ) * (n.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval x) *
          (f y * (bernsteinPolynomial ℝ k ℓ).eval y) by
      ext y
      rw [← mul_assoc, mul_comm (f y), mul_assoc, Finset.mul_sum]
      refine congrArg (P₂ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_const_mul, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun ℓ _ ↦
        (hf.mul_continuousOn (bernsteinPolynomial ℝ k ℓ).continuous.continuousOn
          isCompact_Icc).const_mul _]
  refine congrArg (P₂ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_finsetSum _ fun ℓ _ ↦
    (hf.mul_continuousOn (bernsteinPolynomial ℝ k ℓ).continuous.continuousOn
      isCompact_Icc).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_const_mul]; ring

/-- Degree-commutativity $K_{m, n}(x, y) = K_{n, m}(x, y)$ of the two-operator Bernstein–Durrmeyer
composition kernel for all $m, n \in \mathbb{N}$ and $x, y \in \mathbb{R}$. -/
theorem bernsteinCompKernel_two_comm (m n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [m, n] x y = bernsteinCompKernel [n, m] x y := by
  rw [bernsteinCompKernel_two_eq m n x y, bernsteinCompKernel_two_eq n m x y, min_comm m n]
  have hpre : (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) =
      (((n + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) / ((n + m + 1).factorial : ℝ)) := by
    rw [mul_comm (((m + 1).factorial : ℝ)), add_comm m n]
  rw [hpre]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mul_comm (m.choose k : ℝ)]

/-! ### 3. Remark 2: Multi-Index Closed Form & Prefactor Counterexample (Lines 316–337) -/

/-- Closed-form multi-index representation of `bernsteinCompKernelTuple ns x y` for all
`ns : Fin (d + 1) → ℕ` and $x, y \in \mathbb{R}$. -/
theorem bernsteinCompKernelTuple_eq_sum (d : ℕ) (ns : Fin (d + 1) → ℕ) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y =
      ((ns (Fin.last d) : ℝ) + 1) *
        (∏ i : Fin d, ((ns i.castSucc : ℝ) + 1) / ((ns i.castSucc + ns i.succ : ℝ) + 1)) *
        ∑ k ∈ Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.range (ns i + 1)),
          ((ns (Fin.last d)).choose (k (Fin.last d)) : ℝ) ^ 2 *
            (∏ i : Fin d,
              ((ns i.castSucc).choose (k i.castSucc) : ℝ) ^ 2 *
                (((ns i.castSucc + ns i.succ).choose (k i.castSucc + k i.succ) : ℝ))⁻¹) *
            (y ^ (k 0) * (1 - y) ^ (ns 0 - k 0)) *
            (x ^ (k (Fin.last d)) * (1 - x) ^ (ns (Fin.last d) - k (Fin.last d))) := by
  induction d generalizing x y with
  | zero =>
    have hlist : bernsteinCompList ns = [ns 0] := by simp [bernsteinCompList_def]
    rw [bernsteinCompKernelTuple_apply, hlist, bernsteinCompKernel_singleton,
      bernsteinDurrmeyerKernel_apply, Fin.prod_univ_zero, mul_one]
    refine congrArg (((ns 0 : ℝ) + 1) * ·) ?_
    refine Finset.sum_bij (fun k _ ↦ fun _ : Fin 1 ↦ k)
      (fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i; exact hk)
      (fun _ _ _ _ h ↦ congrFun h 0)
      (fun f hf ↦ ⟨f 0, Fintype.mem_piFinset.mp hf 0, by ext i; fin_cases i; rfl⟩)
      fun k _ ↦ ?_
    simp only [Fin.last_zero, Fin.prod_univ_zero, mul_one, bernsteinPolynomial_eval_eq, sq]
    ring
  | succ d ih =>
    have hlist : bernsteinCompList ns =
        ns (Fin.last (d + 1)) :: bernsteinCompList (Fin.init ns) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      cases i with
      | zero =>
        simp only [bernsteinCompList_def, List.getElem_ofFn, List.getElem_cons_zero]
        exact congrArg ns (Fin.ext (by simp [Fin.rev]))
      | succ j =>
        simp only [bernsteinCompList_def, List.getElem_ofFn, List.getElem_cons_succ, Fin.init]
        exact congrArg ns (Fin.ext (by simp [Fin.rev]))
    rw [bernsteinCompKernelTuple_apply, hlist,
      bernsteinCompKernel_cons_of_ne_nil _ (bernsteinCompList_ne_nil (by omega) _)]
    simp_rw [← bernsteinCompKernelTuple_apply, ih (Fin.init ns) _ y, bernsteinDurrmeyerKernel_apply]
    have hpi_equiv : ∀ F : (Fin (d + 2) → ℕ) → ℝ,
        (∑ k ∈ Fintype.piFinset (fun i : Fin (d + 2) ↦ Finset.range (ns i + 1)), F k) =
          ∑ k₀ ∈ Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1)),
            ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1), F (Fin.snoc k₀ kl) := by
      intro F
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ ↦ (Fin.init k, k (Fin.last (d + 1))))
        (fun k hk ↦ Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ by
            simpa [Fin.init] using Fintype.mem_piFinset.mp hk i.castSucc,
            Fintype.mem_piFinset.mp hk (Fin.last (d + 1))⟩)
        (fun k₁ _ k₂ _ h ↦ by
          have h1 := congrArg Prod.fst h
          have h2 : k₁ (Fin.last (d + 1)) = k₂ (Fin.last (d + 1)) := congrArg Prod.snd h
          ext i
          exact Fin.lastCases h2 (fun j ↦ congrFun h1 j) i)
        (fun p hp ↦ ⟨Fin.snoc p.1 p.2, Fintype.mem_piFinset.mpr fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [(Finset.mem_product.mp hp).2]
          · simpa [Fin.init] using Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 j,
          by ext <;> simp⟩)
        fun k _ ↦ by simp [Fin.snoc_init_self]
    let C₀ : ℝ := ((Fin.init ns (Fin.last d) : ℝ) + 1) * ∏ i : Fin d,
      ((Fin.init ns i.castSucc : ℝ) + 1) / ((Fin.init ns i.castSucc + Fin.init ns i.succ : ℝ) + 1)
    let C₁ : ℝ := (ns (Fin.last (d + 1)) : ℝ) + 1
    have hfun : (fun t : ℝ ↦
        (C₀ * ∑ k₀ ∈ Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1)),
          ((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ^ 2 *
            (∏ i : Fin d, ((Fin.init ns i.castSucc).choose (k₀ i.castSucc) : ℝ) ^ 2 *
              (((Fin.init ns i.castSucc + Fin.init ns i.succ).choose
                (k₀ i.castSucc + k₀ i.succ) : ℝ))⁻¹) *
            (y ^ (k₀ 0) * (1 - y) ^ (Fin.init ns 0 - k₀ 0)) *
            (t ^ (k₀ (Fin.last d)) * (1 - t) ^ (Fin.init ns (Fin.last d) - k₀ (Fin.last d)))) *
        (C₁ * ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
          (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval x *
            (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval t)) =
        fun t : ℝ ↦ (C₀ * C₁) *
          ∑ k₀ ∈ Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1)),
            ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
              (((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ^ 2 *
                (∏ i : Fin d, ((Fin.init ns i.castSucc).choose (k₀ i.castSucc) : ℝ) ^ 2 *
                  (((Fin.init ns i.castSucc + Fin.init ns i.succ).choose
                    (k₀ i.castSucc + k₀ i.succ) : ℝ))⁻¹) *
                (y ^ (k₀ 0) * (1 - y) ^ (Fin.init ns 0 - k₀ 0)) *
                (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval x) *
              (t ^ (k₀ (Fin.last d)) * (1 - t) ^ (Fin.init ns (Fin.last d) - k₀ (Fin.last d)) *
                (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval t) := by
      ext t
      rw [show (C₀ * ∑ k₀ ∈ Fintype.piFinset
              (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1)), _) *
            (C₁ * ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1), _) =
          (C₀ * C₁) * ((∑ k₀ ∈ Fintype.piFinset
              (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1)), _) *
            (∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1), _)) by ring]
      refine congrArg ((C₀ * C₁) * ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun kl _ ↦ by ring
    rw [hfun, integral_const_mul, integral_finsetSum _ fun _ _ ↦
      (continuous_finsetSum _ fun _ _ ↦ by fun_prop).integrableOn_Icc]
    have hterm_int (k₀ : Fin (d + 1) → ℕ)
        (hk₀ : k₀ ∈ Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.range (Fin.init ns i + 1))) :
        ∫ t in Set.Icc (0 : ℝ) 1,
          ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
            (((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ^ 2 *
              (∏ i : Fin d, ((Fin.init ns i.castSucc).choose (k₀ i.castSucc) : ℝ) ^ 2 *
                (((Fin.init ns i.castSucc + Fin.init ns i.succ).choose
                  (k₀ i.castSucc + k₀ i.succ) : ℝ))⁻¹) *
              (y ^ (k₀ 0) * (1 - y) ^ (Fin.init ns 0 - k₀ 0)) *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval x) *
            (t ^ (k₀ (Fin.last d)) * (1 - t) ^ (Fin.init ns (Fin.last d) - k₀ (Fin.last d)) *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval t) =
          ∑ kl ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
            (((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ^ 2 *
              (∏ i : Fin d, ((Fin.init ns i.castSucc).choose (k₀ i.castSucc) : ℝ) ^ 2 *
                (((Fin.init ns i.castSucc + Fin.init ns i.succ).choose
                  (k₀ i.castSucc + k₀ i.succ) : ℝ))⁻¹) *
              (y ^ (k₀ 0) * (1 - y) ^ (Fin.init ns 0 - k₀ 0)) *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval x) *
            (((ns (Fin.last (d + 1))).choose kl : ℝ) /
              (((Fin.init ns (Fin.last d) + ns (Fin.last (d + 1)) : ℝ) + 1) *
                ((Fin.init ns (Fin.last d) + ns (Fin.last (d + 1))).choose
                  (k₀ (Fin.last d) + kl) : ℝ))) := by
      rw [integral_finsetSum _ fun _ _ ↦ (by fun_prop : Continuous fun _ ↦ _).integrableOn_Icc]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hkd : k₀ (Fin.last d) ≤ Fin.init ns (Fin.last d) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk₀ (Fin.last d)))
      have hkld : kl ≤ ns (Fin.last (d + 1)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkl)
      have hc_ne : ((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
      have hb_eq : (fun t : ℝ ↦
            t ^ (k₀ (Fin.last d)) * (1 - t) ^ (Fin.init ns (Fin.last d) - k₀ (Fin.last d)) *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval t) =
          fun t : ℝ ↦ (((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ))⁻¹ *
            ((bernsteinPolynomial ℝ (Fin.init ns (Fin.last d)) (k₀ (Fin.last d))).eval t *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) kl).eval t) := by
        ext t
        rw [bernsteinPolynomial_eval_eq, bernsteinPolynomial_eval_eq]
        field_simp [hc_ne]
      rw [hb_eq, integral_const_mul, setIntegral_bernsteinPolynomial_eval_mul hkd hkld]
      field_simp [hc_ne]
    rw [hpi_equiv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
    rw [hterm_int k₀ hk₀, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    have h1 : Fin.init ns (Fin.last d) = ns (Fin.last d).castSucc := rfl
    have h2 : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext (by simp)
    have h3 : ∀ i : Fin d, Fin.init ns i.castSucc = ns i.castSucc.castSucc := fun _ ↦ rfl
    have h4 : ∀ i : Fin d, Fin.init ns i.succ = ns i.succ.castSucc := fun _ ↦ rfl
    have h5 : ∀ i : Fin d, i.succ.castSucc = i.castSucc.succ := fun i ↦ Fin.ext (by simp)
    have hprod_pre :
        C₀ * C₁ * (1 / ((Fin.init ns (Fin.last d) + ns (Fin.last (d + 1)) : ℝ) + 1)) =
          ((ns (Fin.last (d + 1)) : ℝ) + 1) * ∏ i : Fin (d + 1),
            ((ns i.castSucc : ℝ) + 1) / ((ns i.castSucc + ns i.succ : ℝ) + 1) := by
      dsimp only [C₀, C₁]
      rw [Fin.prod_univ_castSucc]
      simp only [h1, h2, h3, h4, h5]
      ring
    let ksnoc : Fin (d + 2) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) k₀ kl
    have hprod_coeff :
        ((Fin.init ns (Fin.last d)).choose (k₀ (Fin.last d)) : ℝ) ^ 2 *
          (∏ i : Fin d, ((Fin.init ns i.castSucc).choose (k₀ i.castSucc) : ℝ) ^ 2 *
            (((Fin.init ns i.castSucc + Fin.init ns i.succ).choose
              (k₀ i.castSucc + k₀ i.succ) : ℝ))⁻¹) *
          (((Fin.init ns (Fin.last d) + ns (Fin.last (d + 1))).choose
            (k₀ (Fin.last d) + kl) : ℝ))⁻¹ =
          ∏ i : Fin (d + 1),
            ((ns i.castSucc).choose (ksnoc i.castSucc) : ℝ) ^ 2 *
              (((ns i.castSucc + ns i.succ).choose
                (ksnoc i.castSucc + ksnoc i.succ) : ℝ))⁻¹ := by
      dsimp only [ksnoc]
      rw [Fin.prod_univ_castSucc]
      simp only [h1, h2, h3, h4, ← h5, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hsnoc0 : Fin.snoc (α := fun _ ↦ ℕ) k₀ kl 0 = k₀ 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℕ) kl k₀ 0
    have hinit0 : Fin.init ns 0 = ns 0 := rfl
    change _ = _ * (_ * (∏ i : Fin (d + 1), ((ns i.castSucc).choose (ksnoc i.castSucc) : ℝ) ^ 2 *
      (((ns i.castSucc + ns i.succ).choose (ksnoc i.castSucc + ksnoc i.succ) : ℝ))⁻¹) *
      (y ^ (Fin.snoc (α := fun _ ↦ ℕ) k₀ kl 0) *
        (1 - y) ^ (ns 0 - Fin.snoc (α := fun _ ↦ ℕ) k₀ kl 0)) * _)
    rw [hsnoc0, ← hinit0, Fin.snoc_last, bernsteinPolynomial_eval_eq, div_eq_mul_inv, mul_inv]
    rw [one_div] at hprod_pre
    have hcomb := congrArg₂ (· * ·) hprod_pre hprod_coeff
    linear_combination
      (((ns (Fin.last (d + 1))).choose kl : ℝ) ^ 2 *
        (y ^ (k₀ 0) * (1 - y) ^ (Fin.init ns 0 - k₀ 0)) *
        (x ^ kl * (1 - x) ^ (ns (Fin.last (d + 1)) - kl))) * hcomb

/-- For every pair of degrees `ns : Fin 2 → ℕ` and all $x, y \in \mathbb{R}$, the two-operator
composition kernel `bernsteinCompKernelTuple ns x y` equals $(n_0 + 1)(n_1 + 1)$ times the
integral over $[0, 1]$ of the unscaled double Bernstein product sum. -/
theorem bernsteinCompKernelTuple_two_eq_scaled_integral (ns : Fin 2 → ℕ) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y =
      ((ns 0 : ℝ) + 1) * ((ns 1 : ℝ) + 1) *
        ∫ t in Set.Icc (0 : ℝ) 1,
          ∑ k₁ ∈ Finset.range (ns 0 + 1), ∑ k₂ ∈ Finset.range (ns 1 + 1),
            (bernsteinPolynomial ℝ (ns 1) k₂).eval x * (bernsteinPolynomial ℝ (ns 1) k₂).eval t *
              (bernsteinPolynomial ℝ (ns 0) k₁).eval t *
              (bernsteinPolynomial ℝ (ns 0) k₁).eval y := by
  have hlist : bernsteinCompList ns = [ns 1, ns 0] := by simp [bernsteinCompList_def]
  rw [bernsteinCompKernelTuple_apply, hlist, bernsteinCompKernel_two]
  have hfun : (fun t : ℝ ↦
        bernsteinDurrmeyerKernel (ns 0) t y * bernsteinDurrmeyerKernel (ns 1) x t) =
      fun t : ℝ ↦ ((ns 0 : ℝ) + 1) * ((ns 1 : ℝ) + 1) *
        ∑ k₁ ∈ Finset.range (ns 0 + 1), ∑ k₂ ∈ Finset.range (ns 1 + 1),
          (bernsteinPolynomial ℝ (ns 1) k₂).eval x * (bernsteinPolynomial ℝ (ns 1) k₂).eval t *
            (bernsteinPolynomial ℝ (ns 0) k₁).eval t *
            (bernsteinPolynomial ℝ (ns 0) k₁).eval y := by
    ext t
    rw [bernsteinDurrmeyerKernel_apply, bernsteinDurrmeyerKernel_apply,
      show (((ns 0 : ℝ) + 1) * ∑ k₁ ∈ Finset.range (ns 0 + 1), _) *
            (((ns 1 : ℝ) + 1) * ∑ k₂ ∈ Finset.range (ns 1 + 1), _) =
          ((ns 0 : ℝ) + 1) * ((ns 1 : ℝ) + 1) *
            ((∑ k₁ ∈ Finset.range (ns 0 + 1), _) * (∑ k₂ ∈ Finset.range (ns 1 + 1), _)) by ring]
    refine congrArg (((ns 0 : ℝ) + 1) * ((ns 1 : ℝ) + 1) * ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hfun, integral_const_mul]

/-- At degrees $n_1 = n_2 = 1$ and $x = y = 0$, $K_{1, 1}(0, 0) = 4 / 3$, whereas the unscaled
integral over $[0, 1]$ without $(n_1 + 1)(n_2 + 1) = 4$ evaluates to $1 / 3 \ne 4 / 3$. -/
theorem unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel :
    bernsteinCompKernel [1, 1] 0 0 = 4 / 3 ∧
      (∫ t in Set.Icc (0 : ℝ) 1,
        ∑ k₁ ∈ Finset.range 2, ∑ k₂ ∈ Finset.range 2,
          (bernsteinPolynomial ℝ 1 k₂).eval 0 * (bernsteinPolynomial ℝ 1 k₂).eval t *
          (bernsteinPolynomial ℝ 1 k₁).eval t * (bernsteinPolynomial ℝ 1 k₁).eval 0) = 1 / 3 ∧
      (∫ t in Set.Icc (0 : ℝ) 1,
        ∑ k₁ ∈ Finset.range 2, ∑ k₂ ∈ Finset.range 2,
          (bernsteinPolynomial ℝ 1 k₂).eval 0 * (bernsteinPolynomial ℝ 1 k₂).eval t *
          (bernsteinPolynomial ℝ 1 k₁).eval t * (bernsteinPolynomial ℝ 1 k₁).eval 0) ≠
        bernsteinCompKernel [1, 1] 0 0 := by
  have hK : bernsteinCompKernel [1, 1] 0 0 = 4 / 3 := by
    rw [bernsteinCompKernel_two_eq 1 1 0 0]
    norm_num [Finset.sum_range_succ, bernsteinPolynomial]
  have hint : (∫ t in Set.Icc (0 : ℝ) 1,
        ∑ k₁ ∈ Finset.range 2, ∑ k₂ ∈ Finset.range 2,
          (bernsteinPolynomial ℝ 1 k₂).eval 0 * (bernsteinPolynomial ℝ 1 k₂).eval t *
          (bernsteinPolynomial ℝ 1 k₁).eval t * (bernsteinPolynomial ℝ 1 k₁).eval 0) = 1 / 3 := by
    have hfun : (fun t : ℝ ↦
        ∑ k₁ ∈ Finset.range 2, ∑ k₂ ∈ Finset.range 2,
          (bernsteinPolynomial ℝ 1 k₂).eval 0 * (bernsteinPolynomial ℝ 1 k₂).eval t *
          (bernsteinPolynomial ℝ 1 k₁).eval t * (bernsteinPolynomial ℝ 1 k₁).eval 0) =
        fun t : ℝ ↦ (bernsteinPolynomial ℝ 1 0).eval t * (bernsteinPolynomial ℝ 1 0).eval t := by
      ext t; simp [Finset.sum_range_succ, bernsteinPolynomial]
    rw [hfun, setIntegral_bernsteinPolynomial_eval_mul (m := 1) (n := 1) (μ := 0) (ν := 0)
      (by omega : 0 ≤ 1) (by omega : 0 ≤ 1)]
    norm_num
  exact ⟨hK, hint, by rw [hK, hint]; norm_num⟩

/-! ### 4. Theorem 3: Three-Operator Composition Kernel $K_{n_3, n_2, n_1}(x, y)$ (Lines 342–450) -/

/-- Falling-factorial Bernstein index reduction: for $i + j \le k$ and all $y \in \mathbb{R}$,
$\sum_{\ell = i}^{k - j} p_{k, \ell}(y)\, \ell^{\underline{i}}\, (k - \ell)^{\underline{j}} =
\binom{k}{i + j} i!\, j!\, p_{i + j, i}(y)$. -/
theorem sum_bernstein_descFactorial_Icc (k i j : ℕ) (hij : i + j ≤ k) (y : ℝ) :
    ∑ ℓ ∈ Finset.Icc i (k - j),
        (bernsteinPolynomial ℝ k ℓ).eval y *
          (ℓ.descFactorial i : ℝ) * ((k - ℓ).descFactorial j : ℝ) =
      (k.choose (i + j) : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) *
        (bernsteinPolynomial ℝ (i + j) i).eval y := by
  have hterm (ℓ : ℕ) :
      (bernsteinPolynomial ℝ k ℓ).eval y *
          (ℓ.descFactorial i : ℝ) * ((k - ℓ).descFactorial j : ℝ) =
        ((i.factorial : ℝ) * (j.factorial : ℝ)) *
          ((ℓ.choose i : ℝ) * ((k - ℓ).choose j : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_choose_mul_bernsteinPolynomial_Icc k i j hij y]
  ring

/-- Chu–Vandermonde factorial-binomial summation identity: for $\ell \le \min(n_1, n_2)$,
$\sum_{k = \ell}^{\min(n_1, n_2)} \binom{n_2}{k} \binom{n_1}{k} \frac{k!}{(k + n_3 + 1)!}
\binom{k}{\ell} = \frac{n_2!\, n_1!}{\ell!\, (n_1 - \ell)!\, (n_2 + n_3 + 1)!}
\binom{n_1 + n_2 + n_3 - \ell + 1}{n_2 - \ell}$. -/
theorem sum_choose_chu_vandermonde_Icc (n₁ n₂ n₃ ℓ : ℕ) (hℓ : ℓ ≤ min n₁ n₂) :
    ∑ k ∈ Finset.Icc ℓ (min n₁ n₂),
        (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
          ((k + n₃ + 1).factorial : ℝ) * (k.choose ℓ : ℝ) =
      ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) /
          ((ℓ.factorial : ℝ) * ((n₁ - ℓ).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
        ((n₁ + n₂ + n₃ - ℓ + 1).choose (n₂ - ℓ) : ℝ) := by
  have hℓ1 : ℓ ≤ n₁ := le_trans hℓ (min_le_left _ _)
  have hℓ2 : ℓ ≤ n₂ := le_trans hℓ (min_le_right _ _)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc ℓ (min n₁ n₂)) :
      (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
          ((k + n₃ + 1).factorial : ℝ) * (k.choose ℓ : ℝ) =
        ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) /
            ((ℓ.factorial : ℝ) * ((n₁ - ℓ).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
          (((n₁ - ℓ).choose (k - ℓ) : ℝ) * ((n₂ + n₃ + 1).choose (n₂ - k) : ℝ)) := by
    have hk_bounds := Finset.mem_Icc.mp hk
    have hk1 : k ≤ n₁ := le_trans hk_bounds.2 (min_le_left _ _)
    have hk2 : k ≤ n₂ := le_trans hk_bounds.2 (min_le_right _ _)
    have hden1 : ((k + n₃ + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden2 : ((ℓ.factorial : ℝ) * ((n₁ - ℓ).factorial : ℝ) *
        ((n₂ + n₃ + 1).factorial : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hden3 : (((n₂ - k).factorial : ℝ) * (k.factorial : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hnat : n₂.choose k * n₁.choose k * k.factorial * k.choose ℓ *
        (ℓ.factorial * (n₁ - ℓ).factorial * (n₂ + n₃ + 1).factorial) *
        ((n₂ - k).factorial * k.factorial) =
        n₂.factorial * n₁.factorial *
        ((n₁ - ℓ).choose (k - ℓ) * (n₂ + n₃ + 1).choose (n₂ - k)) *
        (k + n₃ + 1).factorial * ((n₂ - k).factorial * k.factorial) := by
      have hm1 : n₁.choose k * k.choose ℓ = n₁.choose ℓ * (n₁ - ℓ).choose (k - ℓ) := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n₁) (k := k) (s := ℓ) hk_bounds.1
      have hf1 := Nat.choose_mul_factorial_mul_factorial hℓ1
      have hf2 := Nat.choose_mul_factorial_mul_factorial hk2
      have hf3 := Nat.choose_mul_factorial_mul_factorial (by omega : n₂ - k ≤ n₂ + n₃ + 1)
      rw [show n₂ + n₃ + 1 - (n₂ - k) = k + n₃ + 1 by omega] at hf3
      calc n₂.choose k * n₁.choose k * k.factorial * k.choose ℓ *
            (ℓ.factorial * (n₁ - ℓ).factorial * (n₂ + n₃ + 1).factorial) *
            ((n₂ - k).factorial * k.factorial)
        _ = (n₂.choose k * k.factorial * (n₂ - k).factorial) *
              ((n₁.choose k * k.choose ℓ) * ℓ.factorial * (n₁ - ℓ).factorial) *
              (n₂ + n₃ + 1).factorial * k.factorial := by ring
        _ = n₂.factorial * (n₁.choose ℓ * ℓ.factorial * (n₁ - ℓ).factorial) *
              (n₁ - ℓ).choose (k - ℓ) *
              ((n₂ + n₃ + 1).choose (n₂ - k) * (n₂ - k).factorial * (k + n₃ + 1).factorial) *
              k.factorial := by rw [hf2, hm1, hf3]; ring
        _ = n₂.factorial * n₁.factorial *
              ((n₁ - ℓ).choose (k - ℓ) * (n₂ + n₃ + 1).choose (n₂ - k)) *
              (k + n₃ + 1).factorial * ((n₂ - k).factorial * k.factorial) := by rw [hf1]; ring
    have hreal : ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) * (k.choose ℓ : ℝ) *
        ((ℓ.factorial : ℝ) * ((n₁ - ℓ).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
        (((n₂ - k).factorial : ℝ) * (k.factorial : ℝ)) =
        ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) *
          (((n₁ - ℓ).choose (k - ℓ) : ℝ) * ((n₂ + n₃ + 1).choose (n₂ - k) : ℝ)) *
          ((k + n₃ + 1).factorial : ℝ)) *
        (((n₂ - k).factorial : ℝ) * (k.factorial : ℝ)) := by
      exact_mod_cast hnat
    have hreal' := mul_right_cancel₀ hden3 hreal
    field_simp [hden1, hden2]
    linarith
  have hsum_eq :
      (∑ k ∈ Finset.Icc ℓ (min n₁ n₂),
          (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
            ((k + n₃ + 1).factorial : ℝ) * (k.choose ℓ : ℝ)) =
        ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) /
            ((ℓ.factorial : ℝ) * ((n₁ - ℓ).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
          ∑ k ∈ Finset.Icc ℓ (min n₁ n₂),
            ((n₁ - ℓ).choose (k - ℓ) : ℝ) * ((n₂ + n₃ + 1).choose (n₂ - k) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hsum_eq]
  refine congrArg _ ?_
  have hvand :
      (∑ k ∈ Finset.Icc ℓ (min n₁ n₂),
          ((n₁ - ℓ).choose (k - ℓ) : ℝ) * ((n₂ + n₃ + 1).choose (n₂ - k) : ℝ)) =
        ∑ r ∈ Finset.range (n₂ - ℓ + 1),
          ((n₁ - ℓ).choose r : ℝ) * ((n₂ + n₃ + 1).choose ((n₂ - ℓ) - r) : ℝ) := by
    have hbij :
        (∑ k ∈ Finset.Icc ℓ (min n₁ n₂),
            ((n₁ - ℓ).choose (k - ℓ) : ℝ) * ((n₂ + n₃ + 1).choose (n₂ - k) : ℝ)) =
          ∑ r ∈ Finset.range (min n₁ n₂ - ℓ + 1),
            ((n₁ - ℓ).choose r : ℝ) * ((n₂ + n₃ + 1).choose ((n₂ - ℓ) - r) : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k - ℓ)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun r hr ↦ ⟨ℓ + r, Finset.mem_Icc.mpr
          ⟨Nat.le_add_right ℓ r, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
        fun k hk ↦ by
          have := Finset.mem_Icc.mp hk
          rw [show n₂ - ℓ - (k - ℓ) = n₂ - k by omega]
    rw [hbij]
    refine Finset.sum_subset (Finset.range_mono (by omega : min n₁ n₂ - ℓ + 1 ≤ n₂ - ℓ + 1))
      fun r hr hnot ↦ ?_
    have hgt : n₁ - ℓ < r := by
      simp only [Finset.mem_range, not_lt] at hr hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
  rw [hvand, show (∑ r ∈ Finset.range (n₂ - ℓ + 1),
      ((n₁ - ℓ).choose r : ℝ) * ((n₂ + n₃ + 1).choose ((n₂ - ℓ) - r) : ℝ)) =
      ((∑ r ∈ Finset.range (n₂ - ℓ + 1),
        (n₁ - ℓ).choose r * (n₂ + n₃ + 1).choose ((n₂ - ℓ) - r) : ℕ) : ℝ) by push_cast; rfl,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (n₁ - ℓ).choose a * (n₂ + n₃ + 1).choose b) (n₂ - ℓ),
    ← Nat.add_choose_eq (n₁ - ℓ) (n₂ + n₃ + 1) (n₂ - ℓ),
    show n₁ - ℓ + (n₂ + n₃ + 1) = n₁ + n₂ + n₃ - ℓ + 1 by omega]

private lemma three_coeff_simplify (n₃ n₂ n₁ r : ℕ) (hr : r ≤ min n₁ (min n₂ n₃)) :
    (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) /
        ((n₂ + n₁ + 1).factorial : ℝ)) *
      (n₃.choose r : ℝ) *
      (((n₂.factorial : ℝ) * (n₁.factorial : ℝ) /
          ((r.factorial : ℝ) * ((n₁ - r).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
        ((n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) : ℝ)) =
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
        ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
          ((n₂ + n₁ + 1).factorial : ℝ))) *
        ((n₃.choose r : ℝ) * (n₂.choose r : ℝ) * (n₁.choose r : ℝ) /
          ((n₃ + n₂ + n₁ + 1).choose r : ℝ)) := by
  have hr1 : r ≤ n₁ := le_trans hr (min_le_left _ _)
  have hr2 : r ≤ n₂ := le_trans hr (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr3 : r ≤ n₃ := le_trans hr (le_trans (min_le_right _ _) (min_le_right _ _))
  have hden1 : ((n₂ + n₁ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden2 : ((r.factorial : ℝ) * ((n₁ - r).factorial : ℝ) *
      ((n₂ + n₃ + 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hden3 : (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
      ((n₂ + n₁ + 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hden1
  have hden4 : (((n₃ + n₂ + n₁ + 1).choose r : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden5 : ((n₂ - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat : n₂.factorial * n₁.factorial * (n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) *
      ((n₃ + n₁ + 1).factorial * ((n₃ + n₂ + n₁ + 1).choose r)) * (n₂ - r).factorial =
      (n₃ + n₂ + n₁ + 1).factorial * (n₂.choose r * n₁.choose r) *
      (r.factorial * (n₁ - r).factorial) * (n₂ - r).factorial := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r) ?_
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : n₂ - r ≤ n₁ + n₂ + n₃ - r + 1)
    rw [show n₁ + n₂ + n₃ - r + 1 - (n₂ - r) = n₃ + n₁ + 1 by omega] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n₃ + n₂ + n₁ + 1)
    rw [show n₃ + n₂ + n₁ + 1 - r = n₁ + n₂ + n₃ - r + 1 by omega] at hc2
    have hf1 := Nat.choose_mul_factorial_mul_factorial hr1
    have hf2 := Nat.choose_mul_factorial_mul_factorial hr2
    have hL : n₂.factorial * n₁.factorial * (n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) *
        ((n₃ + n₁ + 1).factorial * ((n₃ + n₂ + n₁ + 1).choose r)) * (n₂ - r).factorial *
        r.factorial = n₂.factorial * n₁.factorial * (n₃ + n₂ + n₁ + 1).factorial := by
      calc n₂.factorial * n₁.factorial * (n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) *
            ((n₃ + n₁ + 1).factorial * ((n₃ + n₂ + n₁ + 1).choose r)) * (n₂ - r).factorial *
            r.factorial
        _ = n₂.factorial * n₁.factorial *
              (((n₃ + n₂ + n₁ + 1).choose r) * r.factorial *
                ((n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) * (n₂ - r).factorial *
                  (n₃ + n₁ + 1).factorial)) := by ring
        _ = n₂.factorial * n₁.factorial *
              (((n₃ + n₂ + n₁ + 1).choose r) * r.factorial *
                (n₁ + n₂ + n₃ - r + 1).factorial) := by rw [hc1]
        _ = n₂.factorial * n₁.factorial * (n₃ + n₂ + n₁ + 1).factorial := by rw [hc2]
    have hR : (n₃ + n₂ + n₁ + 1).factorial * (n₂.choose r * n₁.choose r) *
        (r.factorial * (n₁ - r).factorial) * (n₂ - r).factorial * r.factorial =
        n₂.factorial * n₁.factorial * (n₃ + n₂ + n₁ + 1).factorial := by
      calc (n₃ + n₂ + n₁ + 1).factorial * (n₂.choose r * n₁.choose r) *
            (r.factorial * (n₁ - r).factorial) * (n₂ - r).factorial * r.factorial
        _ = (n₂.choose r * r.factorial * (n₂ - r).factorial) *
              (n₁.choose r * r.factorial * (n₁ - r).factorial) *
              (n₃ + n₂ + n₁ + 1).factorial := by ring
        _ = n₂.factorial * n₁.factorial * (n₃ + n₂ + n₁ + 1).factorial := by rw [hf2, hf1]
    exact hL.trans hR.symm
  have hreal : ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) *
      ((n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) : ℝ) *
      (((n₃ + n₁ + 1).factorial : ℝ) * (((n₃ + n₂ + n₁ + 1).choose r : ℝ)))) *
      ((n₂ - r).factorial : ℝ) =
      (((n₃ + n₂ + n₁ + 1).factorial : ℝ) * ((n₂.choose r : ℝ) * (n₁.choose r : ℝ)) *
      ((r.factorial : ℝ) * ((n₁ - r).factorial : ℝ))) * ((n₂ - r).factorial : ℝ) := by
    exact_mod_cast hnat
  have hreal' := mul_right_cancel₀ hden5 hreal
  have hden3' : (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  suffices hcore :
      ((n₂.factorial : ℝ) * (n₁.factorial : ℝ) /
          ((r.factorial : ℝ) * ((n₁ - r).factorial : ℝ) * ((n₂ + n₃ + 1).factorial : ℝ))) *
        ((n₁ + n₂ + n₃ - r + 1).choose (n₂ - r) : ℝ) =
      (((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
          (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ))) *
        ((n₂.choose r : ℝ) * (n₁.choose r : ℝ) / ((n₃ + n₂ + n₁ + 1).choose r : ℝ)) by
    linear_combination
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) /
        ((n₂ + n₁ + 1).factorial : ℝ)) * (n₃.choose r : ℝ) * hcore
  have hden2' : ((r.factorial : ℝ) * ((n₁ - r).factorial : ℝ) *
      ((n₃ + n₂ + 1).factorial : ℝ)) ≠ 0 := by rw [add_comm n₃ n₂]; exact hden2
  rw [show n₂ + n₃ + 1 = n₃ + n₂ + 1 by omega]
  field_simp [hden2', hden3', hden4]
  linear_combination hreal'

private lemma sum_range_triangle_swap (M : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (k + 1), F k r) =
      ∑ r ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc r M, F k r := by
  let S := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p : ℕ × ℕ ↦ p.2 ≤ p.1)
  have h1 : (∑ k ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (k + 1), F k r) =
      ∑ p ∈ S, F p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]; dsimp only
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ M + 1)) fun r hr hnot ↦ ?_]
    · exact Finset.sum_congr rfl fun r hr ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h
    · simp only [Finset.mem_range, not_lt] at hr hnot
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have h2 : (∑ r ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc r M, F k r) =
      ∑ p ∈ S, F p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]; dsimp only
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc r M) (fun k hk ↦ Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp hk; omega)) fun k hk hnot ↦ ?_]
    · exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h
    · simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk hnot
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  exact h1.trans h2.symm

/-- Diagonal Bernstein-basis representation of the three-operator composition kernel
$K_{n_3, n_2, n_1}(x, y)$ of $M_{n_3} \circ M_{n_2} \circ M_{n_1}$ for all
$n_3, n_2, n_1 \in \mathbb{N}$ and $x, y \in \mathbb{R}$. -/
theorem bernsteinCompKernel_three_eq (n₃ n₂ n₁ : ℕ) (x y : ℝ) :
    bernsteinCompKernel [n₃, n₂, n₁] x y =
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
        ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
          ((n₂ + n₁ + 1).factorial : ℝ))) *
        ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          ((n₃.choose k : ℝ) * (n₂.choose k : ℝ) * (n₁.choose k : ℝ) /
            ((n₃ + n₂ + n₁ + 1).choose k : ℝ)) *
          ∑ ℓ ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y := by
  rw [bernsteinCompKernel_three]
  simp_rw [bernsteinCompKernel_two_eq n₂ n₁ _ y, bernsteinDurrmeyerKernel_apply n₃ x]
  let P₂₁ : ℝ := ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) /
    ((n₂ + n₁ + 1).factorial : ℝ)
  have hfun : (fun t : ℝ ↦
        (P₂₁ * ∑ k ∈ Finset.range (min n₂ n₁ + 1), (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
          ∑ ℓ ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ k ℓ).eval y) *
        (((n₃ : ℝ) + 1) * ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x * (bernsteinPolynomial ℝ n₃ μ).eval t)) =
      fun t : ℝ ↦ (P₂₁ * ((n₃ : ℝ) + 1)) *
        ∑ k ∈ Finset.range (min n₂ n₁ + 1), ∑ ℓ ∈ Finset.range (k + 1),
          ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
          ∑ μ ∈ Finset.range (n₃ + 1),
            (bernsteinPolynomial ℝ n₃ μ).eval x *
              ((bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ n₃ μ).eval t) := by
    ext t
    rw [show (P₂₁ * ∑ k ∈ Finset.range (min n₂ n₁ + 1), _) *
          (((n₃ : ℝ) + 1) * ∑ μ ∈ Finset.range (n₃ + 1), _) =
        (P₂₁ * ((n₃ : ℝ) + 1)) * ((∑ k ∈ Finset.range (min n₂ n₁ + 1), _) *
          (∑ μ ∈ Finset.range (n₃ + 1), _)) by ring]
    refine congrArg (fun z : ℝ ↦ (P₂₁ * ((n₃ : ℝ) + 1)) * z) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * ∑ ℓ ∈ Finset.range (k + 1),
          (bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ k ℓ).eval y) *
        ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x * (bernsteinPolynomial ℝ n₃ μ).eval t =
        (∑ ℓ ∈ Finset.range (k + 1),
          (bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ k ℓ).eval y) *
        (((n₂.choose k : ℝ) * (n₁.choose k : ℝ)) * ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x * (bernsteinPolynomial ℝ n₃ μ).eval t) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hfun, integral_const_mul,
    integral_finsetSum (f := fun k t ↦
      ∑ ℓ ∈ Finset.range (k + 1),
        ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
        ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x *
            ((bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ n₃ μ).eval t)) _ fun _ _ ↦
      (continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ by fun_prop)).integrableOn_Icc]
  have hinner_kl (k : ℕ) (ℓ : ℕ) (hℓk : ℓ ≤ k) :
      ∫ t in Set.Icc (0 : ℝ) 1,
        ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
        ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x *
            ((bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ n₃ μ).eval t) =
        ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
        ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x *
            (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
              (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ))) := by
    rw [integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ (by fun_prop : Continuous fun _ ↦ _).integrableOn_Icc]
    refine congrArg _ (Finset.sum_congr rfl fun μ hμ ↦ ?_)
    rw [integral_const_mul, setIntegral_bernsteinPolynomial_eval_mul hℓk
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ))]
  have houter_k (k : ℕ) :
      ∫ t in Set.Icc (0 : ℝ) 1, ∑ ℓ ∈ Finset.range (k + 1),
        ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
        ∑ μ ∈ Finset.range (n₃ + 1),
          (bernsteinPolynomial ℝ n₃ μ).eval x *
            ((bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ n₃ μ).eval t) =
        ∑ ℓ ∈ Finset.range (k + 1),
          ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
          ∑ μ ∈ Finset.range (n₃ + 1),
            (bernsteinPolynomial ℝ n₃ μ).eval x *
              (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ))) := by
    rw [integral_finsetSum (f := fun ℓ t ↦
      ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
      ∑ μ ∈ Finset.range (n₃ + 1),
        (bernsteinPolynomial ℝ n₃ μ).eval x *
          ((bernsteinPolynomial ℝ k ℓ).eval t * (bernsteinPolynomial ℝ n₃ μ).eval t)) _ fun _ _ ↦
      (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ by fun_prop)).integrableOn_Icc]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦
      hinner_kl k ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
  simp_rw [houter_k]
  have hstep1 :
      (P₂₁ * ((n₃ : ℝ) + 1)) * ∑ k ∈ Finset.range (min n₂ n₁ + 1), ∑ ℓ ∈ Finset.range (k + 1),
          ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
          ∑ μ ∈ Finset.range (n₃ + 1),
            (bernsteinPolynomial ℝ n₃ μ).eval x *
              (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ))) =
        (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) /
          ((n₂ + n₁ + 1).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min n₂ n₁ + 1),
          (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
            ((k.factorial : ℝ) / ((k + n₃ + 1).factorial : ℝ)) *
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_S1 :
        (∑ ℓ ∈ Finset.range (k + 1),
            ((n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (bernsteinPolynomial ℝ k ℓ).eval y) *
            ∑ μ ∈ Finset.range (n₃ + 1),
              (bernsteinPolynomial ℝ n₃ μ).eval x *
                (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                  (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ)))) =
          (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
          ((n₃.factorial : ℝ) * (k.factorial : ℝ) / ((k + n₃ + 1).factorial : ℝ)) *
          ∑ ℓ ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (k - ℓ + 1),
            (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
            (n₃.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval x *
              ((bernsteinPolynomial ℝ k ℓ).eval y *
                (ℓ.descFactorial i : ℝ) * ((k - ℓ).descFactorial j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      have hμ_rewrite :
          (∑ μ ∈ Finset.range (n₃ + 1),
              (bernsteinPolynomial ℝ n₃ μ).eval x *
                (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                  (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ)))) =
            ((n₃.factorial : ℝ) * (k.factorial : ℝ) / ((k + n₃ + 1).factorial : ℝ)) *
            (1 / ((ℓ.factorial : ℝ) * ((k - ℓ).factorial : ℝ))) *
            ∑ μ ∈ Finset.range (n₃ + 1),
              (bernsteinPolynomial ℝ n₃ μ).eval x *
                ((k + n₃ - ℓ - μ).descFactorial (k - ℓ) : ℝ) * ((ℓ + μ).descFactorial ℓ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμn : μ ≤ n₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
        have hfac := choose_integral_factor_eq hℓk hμn
        have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : ((n₃ : ℝ) + 1) ≠ 0 := by positivity
        have hfac_k : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ k
        have hfac_n3 : ((n₃ + 1).factorial : ℝ) = ((n₃ : ℝ) + 1) * (n₃.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ n₃
        rw [hfac_k, hfac_n3] at hfac
        calc (bernsteinPolynomial ℝ n₃ μ).eval x *
              (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ)))
          _ = (bernsteinPolynomial ℝ n₃ μ).eval x *
                ((((k : ℝ) + 1) * ((n₃ : ℝ) + 1) *
                  (((k.choose ℓ : ℝ) * (n₃.choose μ : ℝ)) /
                    (((k + n₃ : ℝ) + 1) * ((k + n₃).choose (ℓ + μ) : ℝ)))) /
                (((k : ℝ) + 1) * ((n₃ : ℝ) + 1))) := by field_simp [hne1, hne2]
          _ = _ := by rw [hfac]; field_simp [hne1, hne2]
      rw [hμ_rewrite, sum_bernstein_descFactorial_mul k n₃ hℓk x,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose ℓ i,
        Nat.descFactorial_eq_factorial_mul_choose (k - ℓ) j, Nat.cast_mul, Nat.cast_mul]
      have hne_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_l : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_kl : ((k - ℓ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne_i, hne_j, hne_l, hne_kl]
    rw [hk_S1, sum_triple_swap_Icc k]
    have hk_S2 :
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            ∑ ℓ ∈ Finset.Icc i (k - j),
              (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
              (n₃.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval x *
                ((bernsteinPolynomial ℝ k ℓ).eval y *
                  (ℓ.descFactorial i : ℝ) * ((k - ℓ).descFactorial j : ℝ))) =
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y := by
      have hS2_inner :
          (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
              ∑ ℓ ∈ Finset.Icc i (k - j),
                (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
                (n₃.choose (i + j) : ℝ) * (bernsteinPolynomial ℝ (i + j) i).eval x *
                  ((bernsteinPolynomial ℝ k ℓ).eval y *
                    (ℓ.descFactorial i : ℝ) * ((k - ℓ).descFactorial j : ℝ))) =
            ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
              (k.choose (i + j) : ℝ) * (n₃.choose (i + j) : ℝ) *
                (bernsteinPolynomial ℝ (i + j) i).eval x *
                (bernsteinPolynomial ℝ (i + j) i).eval y := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.mul_sum, sum_bernstein_descFactorial_Icc k i j (by omega) y]
        have hne_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne_j : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hne_i, hne_j]
      rw [hS2_inner, sum_triangle_collect_diag k fun r ν ↦
        (k.choose r : ℝ) * (n₃.choose r : ℝ) *
          (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hk_S2]
    have hfac_n3 : ((n₃ + 1).factorial : ℝ) = ((n₃ : ℝ) + 1) * (n₃.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n₃
    dsimp only [P₂₁]
    rw [hfac_n3]
    ring
  rw [hstep1]
  have hswap :
      (∑ k ∈ Finset.range (min n₂ n₁ + 1),
          (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
            ((k.factorial : ℝ) / ((k + n₃ + 1).factorial : ℝ)) *
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y) =
        ∑ r ∈ Finset.range (min n₂ n₁ + 1),
          ((n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y) *
          ∑ k ∈ Finset.Icc r (min n₁ n₂),
            (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
              ((k + n₃ + 1).factorial : ℝ) * (k.choose r : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _).trans ?_
    rw [sum_range_triangle_swap (min n₂ n₁) fun k r ↦
      (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
        ((k.factorial : ℝ) / ((k + n₃ + 1).factorial : ℝ)) *
        ((k.choose r : ℝ) * (n₃.choose r : ℝ) *
          ∑ ν ∈ Finset.range (r + 1),
            (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [min_comm n₂ n₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  have hrestrict :
      (∑ r ∈ Finset.range (min n₂ n₁ + 1),
          ((n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y) *
          ∑ k ∈ Finset.Icc r (min n₁ n₂),
            (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
              ((k + n₃ + 1).factorial : ℝ) * (k.choose r : ℝ)) =
        ∑ r ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          ((n₃.choose r : ℝ) *
            ∑ ν ∈ Finset.range (r + 1),
              (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y) *
          ∑ k ∈ Finset.Icc r (min n₁ n₂),
            (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * (k.factorial : ℝ) /
              ((k + n₃ + 1).factorial : ℝ) * (k.choose r : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : min n₁ (min n₂ n₃) + 1 ≤ min n₂ n₁ + 1))
      fun r hr hnot ↦ ?_
    have hn3r : n₃ < r := by simp only [Finset.mem_range, not_lt] at hr hnot; omega
    rw [Nat.choose_eq_zero_of_lt hn3r, Nat.cast_zero, zero_mul, zero_mul]
  rw [hrestrict, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ min n₁ (min n₂ n₃) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [sum_choose_chu_vandermonde_Icc n₁ n₂ n₃ r (by omega)]
  linear_combination
    (∑ ν ∈ Finset.range (r + 1),
      (bernsteinPolynomial ℝ r ν).eval x * (bernsteinPolynomial ℝ r ν).eval y) *
    three_coeff_simplify n₃ n₂ n₁ r hr_le

/-- Factorial-form diagonal Bernstein-basis representation of $K_{n_3, n_2, n_1}(x, y)$ expressing
the $k$-th summand weight via $(n_1 + n_2 + n_3 - k + 1)!\, k!$. -/
theorem bernsteinCompKernel_three_eq_factorial (n₃ n₂ n₁ : ℕ) (x y : ℝ) :
    bernsteinCompKernel [n₃, n₂, n₁] x y =
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
          ((n₂ + n₁ + 1).factorial : ℝ))) *
        ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          ((n₁ + n₂ + n₃ - k + 1).factorial : ℝ) * (k.factorial : ℝ) *
            (n₃.choose k : ℝ) * (n₂.choose k : ℝ) * (n₁.choose k : ℝ) *
            ∑ ℓ ∈ Finset.range (k + 1),
              (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y := by
  rw [bernsteinCompKernel_three_eq n₃ n₂ n₁ x y, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ min n₁ (min n₂ n₃) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hden1 : (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
      ((n₂ + n₁ + 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hden2 : (((n₃ + n₂ + n₁ + 1).choose k : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac : ((n₃ + n₂ + n₁ + 1).factorial : ℝ) =
      (((n₃ + n₂ + n₁ + 1).choose k : ℝ)) * (k.factorial : ℝ) *
        ((n₁ + n₂ + n₃ - k + 1).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n₃ + n₂ + n₁ + 1)
    rw [show n₃ + n₂ + n₁ + 1 - k = n₁ + n₂ + n₃ - k + 1 by omega] at h
    exact_mod_cast h.symm
  rw [hfac]
  field_simp [hden1, hden2]

/-- Diagonal Bernstein-basis integral representation of
$((M_{n_3} \circ M_{n_2} \circ M_{n_1}) f)(x)$ for all $n_3, n_2, n_1 \in \mathbb{N}$, $f$
integrable on $[0, 1]$, and $x \in \mathbb{R}$. -/
theorem bernsteinDurrmeyer_comp_three_eq (n₃ n₂ n₁ : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinDurrmeyer n₃ (bernsteinDurrmeyer n₂ (bernsteinDurrmeyer n₁ f)) x =
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
        ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
          ((n₂ + n₁ + 1).factorial : ℝ))) *
        ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          ((n₃.choose k : ℝ) * (n₂.choose k : ℝ) * (n₁.choose k : ℝ) /
            ((n₃ + n₂ + n₁ + 1).choose k : ℝ)) *
          ∑ ℓ ∈ Finset.range (k + 1), (bernsteinPolynomial ℝ k ℓ).eval x *
            ∫ y in Set.Icc (0 : ℝ) 1, f y * (bernsteinPolynomial ℝ k ℓ).eval y := by
  have hop := bernsteinCompOp_eq_integral (by simp : [n₃, n₂, n₁] ≠ []) hf x
  simp only [bernsteinCompOp_cons, bernsteinCompOp_nil] at hop
  rw [hop]
  simp_rw [bernsteinCompKernel_three_eq n₃ n₂ n₁ x]
  let P₃ : ℝ := ((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
    ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
    (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
      ((n₂ + n₁ + 1).factorial : ℝ))
  let c₃ (k : ℕ) : ℝ := (n₃.choose k : ℝ) * (n₂.choose k : ℝ) * (n₁.choose k : ℝ) /
    ((n₃ + n₂ + n₁ + 1).choose k : ℝ)
  rw [show (fun y ↦ f y * (P₃ * ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1), c₃ k *
        ∑ ℓ ∈ Finset.range (k + 1),
          (bernsteinPolynomial ℝ k ℓ).eval x * (bernsteinPolynomial ℝ k ℓ).eval y)) =
      fun y ↦ P₃ * ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1), ∑ ℓ ∈ Finset.range (k + 1),
        (c₃ k * (bernsteinPolynomial ℝ k ℓ).eval x) *
          (f y * (bernsteinPolynomial ℝ k ℓ).eval y) by
      ext y
      rw [← mul_assoc, mul_comm (f y), mul_assoc, Finset.mul_sum]
      refine congrArg (P₃ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_const_mul, integral_finsetSum (f := fun k y ↦ ∑ ℓ ∈ Finset.range (k + 1),
      (c₃ k * (bernsteinPolynomial ℝ k ℓ).eval x) *
        (f y * (bernsteinPolynomial ℝ k ℓ).eval y)) _ fun k _ ↦
      integrable_finsetSum _ fun ℓ _ ↦
        (hf.mul_continuousOn (bernsteinPolynomial ℝ k ℓ).continuous.continuousOn
          isCompact_Icc).const_mul _]
  refine congrArg (P₃ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_finsetSum _ fun ℓ _ ↦
    (hf.mul_continuousOn (bernsteinPolynomial ℝ k ℓ).continuous.continuousOn
      isCompact_Icc).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_const_mul]; ring

end Papers.arxiv_2506_23579
