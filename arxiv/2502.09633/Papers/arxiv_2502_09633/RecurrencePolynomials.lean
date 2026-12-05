module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.PartitionRecurrence
public import Mathlib.Algebra.Polynomial.Eval.SMul

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Recurrence Polynomials $q_l(X)$ and Sub-Diagonal Closed Forms

This module formalizes the sequence of recurrence polynomials $q_l(X)$, the extended rational
sequence $q_k(x)$ ($k \ge -1$), and the sub-diagonal closed forms in Thomas L. Curtright's preprint
*Bernoulli Partitions* (`arXiv:2502.09633`, lines 328–378) under standard Lean axioms:

* the sequence of polynomials $q_l(X) \in \mathbb{Q}[X]$ (`partitionRecurrencePoly`) of degree
  $\deg q_l = l$ (`natDegree_partitionRecurrencePoly`), together with the extended sequence
  $q_k(x)$ (`partitionRecurrenceExtended`) incorporating $q_{-1}(x) = \frac{1}{x - 1}$;
* the explicit forms $q_{-1}(x) = \frac{1}{x - 1}$, $q_0(X) = \frac{1}{6}$,
  $q_1(X) = \frac{7}{360} X - \frac{1}{45}$, and
  $q_2(X) = \frac{31}{15120} X^2 - \frac{89}{15120} X + \frac{1}{315}$ (`Equation (7)`);
* the falling-factorial recurrence valid for all $n \ge l + 3$
  (`partitionRecurrencePoly_descFactorial`) and the literal factorial identity on $n \ge 2l + 3$
  (`partitionRecurrencePoly_factorial`, `Equation (6)`);
* the exact closed-form representation `Equation (5)` both on strictly sub-diagonal entries
  $2 \le n < m$ (`partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly`,
  `bernoulliPartition_eq_mul_eval_partitionRecurrencePoly`) and unified across all $2 \le n \le m$
  including the diagonal $n = m$ via $q_{-1}(m) = \frac{1}{m - 1}$
  (`partitionMatrixInvEntry_eq_extended`, `bernoulliPartition_eq_extended`):
  $$\mathbf{M}_{m, n}^{-1} = (-1)^{m + 1} \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m),
  \qquad b_m(n) = \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m);$$
* exact closed-form formulas for the first sub-diagonal across all $m \ge 2$
  (`bernoulliPartition_subdiag_one`, `abs_partitionMatrixInvEntry_subdiag_one`) and the second
  sub-diagonal across all $m \ge 3$ (`bernoulliPartition_subdiag_two`,
  `bernoulliPartition_subdiag_two_factored`, `abs_partitionMatrixInvEntry_subdiag_two`).

## Main declarations

* `Papers.arxiv_2502_09633.fallingPoly`, `Papers.arxiv_2502_09633.partitionRecurrencePoly`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_def`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_zero`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_one`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_two`,
  `Papers.arxiv_2502_09633.partitionRecurrenceExtended`,
  `Papers.arxiv_2502_09633.partitionRecurrenceExtended_def`,
  `Papers.arxiv_2502_09633.partitionRecurrenceExtended_neg_one`,
  `Papers.arxiv_2502_09633.partitionRecurrenceExtended_natCast`: recurrence polynomials $q_l(X)$,
  extended sequence $q_k(x)$, and Equation `(7)`.
* `Papers.arxiv_2502_09633.natDegree_partitionRecurrencePoly`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_descFactorial`,
  `Papers.arxiv_2502_09633.partitionRecurrencePoly_factorial`: degree theorem $\deg q_l = l$ and
  Equation `(6)`.
* `Papers.arxiv_2502_09633.partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly`,
  `Papers.arxiv_2502_09633.bernoulliPartition_eq_mul_eval_partitionRecurrencePoly`,
  `Papers.arxiv_2502_09633.partitionMatrixInvEntry_eq_extended`,
  `Papers.arxiv_2502_09633.bernoulliPartition_eq_extended`: strict and unified Equation `(5)`
  across $2 \le n \le m$.
* `Papers.arxiv_2502_09633.bernoulliPartition_subdiag_one`,
  `Papers.arxiv_2502_09633.abs_partitionMatrixInvEntry_subdiag_one`,
  `Papers.arxiv_2502_09633.bernoulliPartition_subdiag_two`,
  `Papers.arxiv_2502_09633.bernoulliPartition_subdiag_two_factored`,
  `Papers.arxiv_2502_09633.abs_partitionMatrixInvEntry_subdiag_two`: exact first ($m \ge 2$)
  and second ($m \ge 3$) sub-diagonal closed forms.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 328–378):
  - First and second sub-diagonals (lines 328–334): `bernoulliPartition_subdiag_one`,
    `abs_partitionMatrixInvEntry_subdiag_one`, `bernoulliPartition_subdiag_two`,
    `bernoulliPartition_subdiag_two_factored`, `abs_partitionMatrixInvEntry_subdiag_two`.
  - Equation `(5)` and $q_{-1}(n) \equiv \frac{1}{n - 1}$ (lines 352–359):
    `partitionRecurrenceExtended`, `partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly`,
    `bernoulliPartition_eq_mul_eval_partitionRecurrencePoly`,
    `partitionMatrixInvEntry_eq_extended`, `bernoulliPartition_eq_extended`,
    `natDegree_partitionRecurrencePoly`.
  - Equation `(6)` (`\label{recursed}`, lines 362–368 and 376–377):
    `partitionRecurrencePoly_descFactorial`, `partitionRecurrencePoly_factorial`.
  - Equation `(7)` (lines 370–375): `partitionRecurrenceExtended_neg_one`,
    `partitionRecurrencePoly_zero`, `partitionRecurrencePoly_one`, `partitionRecurrencePoly_two`.

## Formalization Notes

None (see `README.md`). In Equation `(6)`,
`(n - l - 3)! / (n - 2l - 3)!` and `(n + j - l - 1)! / (n + 2j - 2l - 1)!` are understood via
reciprocal-Gamma continuation on `n ≥ l + 3` (`partitionRecurrencePoly_descFactorial`) and agree
with natural-number factorials on `n ≥ 2l + 3` (`partitionRecurrencePoly_factorial`).
-/

public section

namespace Papers.arxiv_2502_09633

open Finset Polynomial
open scoped Nat BigOperators

/-! ### Recurrence polynomials $q_l(X)$ and sub-diagonal closed forms -/

/-- Monic falling-factorial polynomial $\prod_{i=0}^{k-1} (X - (a + i)) \in \mathbb{Q}[X]$. -/
noncomputable def fallingPoly (a : ℚ) (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range k, (X - C (a + (i : ℚ)))

/-- Definitional expansion of `fallingPoly`. -/
theorem fallingPoly_def (a : ℚ) (k : ℕ) :
    fallingPoly a k = ∏ i ∈ Finset.range k, (X - C (a + (i : ℚ))) := by rfl

private lemma monic_fallingPoly (a : ℚ) (k : ℕ) : (fallingPoly a k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a + (i : ℚ))

private lemma natDegree_fallingPoly (a : ℚ) (k : ℕ) : (fallingPoly a k).natDegree = k := by
  induction k with
  | zero => simp [fallingPoly]
  | succ r ih =>
    rw [fallingPoly_def, Finset.prod_range_succ, ← fallingPoly_def,
      (monic_fallingPoly a r).natDegree_mul' (Polynomial.monic_X_sub_C (a + (r : ℚ))).ne_zero,
      ih, Polynomial.natDegree_X_sub_C]

private lemma coeff_fallingPoly_self (a : ℚ) (k : ℕ) : (fallingPoly a k).coeff k = 1 := by
  have h := (monic_fallingPoly a k).coeff_natDegree
  rwa [natDegree_fallingPoly] at h

private lemma fallingPoly_eval_nat {m a k : ℕ} (ham : a ≤ m) :
    (fallingPoly (a : ℚ) k).eval (m : ℚ) =
      (((m - a).descFactorial k : ℕ) : ℚ) := by
  by_cases hk : k ≤ m - a
  · induction k with
    | zero => simp [fallingPoly]
    | succ r ih =>
      rw [fallingPoly_def, Finset.prod_range_succ, Polynomial.eval_mul, ← fallingPoly_def,
        ih (by omega), Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      congr 1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
  · have hlt : m - a < k := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, fallingPoly_def,
      Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Nat.cast_sub ham]
    ring

/-- Recurrence polynomials $q_l(X) \in \mathbb{Q}[X]$ for $l \ge 0$, defined recursively by
falling-factorial combinations of shifted lower-order polynomials. -/
noncomputable def partitionRecurrencePoly : ℕ → ℚ[X]
  | l =>
    C ((-1 : ℚ) ^ l / (((2 * l + 3)! : ℕ) : ℚ)) * fallingPoly ((l : ℚ) + 3) l +
      ∑ j : Fin l,
        C ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
          fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1) *
            (partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))

/-- Definitional expansion of `partitionRecurrencePoly`. -/
theorem partitionRecurrencePoly_def (l : ℕ) :
    partitionRecurrencePoly l =
      C ((-1 : ℚ) ^ l / (((2 * l + 3)! : ℕ) : ℚ)) * fallingPoly ((l : ℚ) + 3) l +
        ∑ j : Fin l,
          C ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
            fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1) *
              (partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ))) := by
  rw [partitionRecurrencePoly]

/-- Explicit constant polynomial $q_0(X) = \frac{1}{6}$. -/
theorem partitionRecurrencePoly_zero :
    partitionRecurrencePoly 0 = C (1 / 6 : ℚ) := by
  rw [partitionRecurrencePoly_def]
  simp only [pow_zero, mul_zero, zero_add, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    fallingPoly_def, Finset.range_zero, Finset.prod_empty, mul_one,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num

/-- Explicit linear polynomial $q_1(X) = \frac{7}{360} X - \frac{1}{45}$. -/
theorem partitionRecurrencePoly_one :
    partitionRecurrencePoly 1 = C (7 / 360 : ℚ) * X - C (1 / 45 : ℚ) := by
  apply Polynomial.funext
  intro x
  rw [partitionRecurrencePoly_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_one, Nat.mul_one, Nat.cast_one, Nat.add_zero, Nat.sub_zero,
    Nat.mul_zero, Nat.cast_zero, fallingPoly_def, Finset.range_one,
    Finset.prod_singleton, partitionRecurrencePoly_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  ring

/-- Explicit quadratic polynomial $q_2(X) = \frac{31}{15120} X^2 - \frac{89}{15120} X +
\frac{1}{315}$. -/
theorem partitionRecurrencePoly_two :
    partitionRecurrencePoly 2 =
      C (31 / 15120 : ℚ) * X ^ 2 - C (89 / 15120 : ℚ) * X + C (1 / 315 : ℚ) := by
  apply Polynomial.funext
  intro x
  rw [partitionRecurrencePoly_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    fallingPoly_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    partitionRecurrencePoly_zero, partitionRecurrencePoly_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_comp]
  ring

/-- Extended recurrence sequence $q_k(x) \in \mathbb{Q}$ for $k \in \mathbb{Z}$, equal to
$\frac{1}{x - 1}$ at $k = -1$, $q_k(x)$ for $k \ge 0$, and $0$ for $k < -1$. -/
noncomputable def partitionRecurrenceExtended (k : ℤ) (x : ℚ) : ℚ :=
  if k = -1 then 1 / (x - 1) else if 0 ≤ k then (partitionRecurrencePoly k.toNat).eval x else 0

/-- Definitional expansion of `partitionRecurrenceExtended`. -/
theorem partitionRecurrenceExtended_def (k : ℤ) (x : ℚ) :
    partitionRecurrenceExtended k x = if k = -1 then 1 / (x - 1)
      else if 0 ≤ k then (partitionRecurrencePoly k.toNat).eval x else 0 := by rfl

/-- Evaluation of the extended recurrence sequence at $k = -1$: $q_{-1}(x) = \frac{1}{x - 1}$. -/
@[simp] theorem partitionRecurrenceExtended_neg_one (x : ℚ) :
    partitionRecurrenceExtended (-1) x = 1 / (x - 1) := by
  rw [partitionRecurrenceExtended_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of the extended recurrence sequence at $l \in \mathbb{N}$: $q_l(x)$ agrees with
evaluating `partitionRecurrencePoly l` at $x$. -/
@[simp] theorem partitionRecurrenceExtended_natCast (l : ℕ) (x : ℚ) :
    partitionRecurrenceExtended (l : ℤ) x = (partitionRecurrencePoly l).eval x := by
  rw [partitionRecurrenceExtended_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg l) h), Int.toNat_natCast]

/-- Falling-factorial recurrence for $q_l(n)$ valid on the full Bernoulli partition domain
$n \ge l + 3$:
$$q_l(n) = \frac{(-1)^l (n - l - 3)^{\underline{l}}}{(2l + 3)!} +
\sum_{j=0}^{l - 1} \frac{(-1)^{l + j + 1} (n + j - l - 1)^{\underline{l - j}}}{(2l + 1 - 2j)!}
q_j(n + j - l).$$ -/
theorem partitionRecurrencePoly_descFactorial (l n : ℕ) (hn : l + 3 ≤ n) :
    (partitionRecurrencePoly l).eval (n : ℚ) =
      (-1 : ℚ) ^ l * (((n - l - 3).descFactorial l : ℕ) : ℚ) / (((2 * l + 3)! : ℕ) : ℚ) +
        ∑ j ∈ Finset.range l,
          (-1 : ℚ) ^ (l + j + 1) *
            (((n + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
              (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
            (partitionRecurrencePoly j).eval ((n + j - l : ℕ) : ℚ) := by
  conv_lhs => rw [partitionRecurrencePoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hcast0 : ((l : ℚ) + 3) = (((l + 3 : ℕ) : ℚ)) := by push_cast; ring
  have hfirst : (fallingPoly ((l : ℚ) + 3) l).eval (n : ℚ) =
      (((n - l - 3).descFactorial l : ℕ) : ℚ) := by
    rw [hcast0, fallingPoly_eval_nat (by omega), show n - (l + 3) = n - l - 3 by omega]
  have hsum_ev :
      (∑ j : Fin l,
          ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
            (fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1)).eval (n : ℚ) *
            ((partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))).eval (n : ℚ)) =
        ∑ j ∈ Finset.range l,
          (-1 : ℚ) ^ (l + j + 1) *
            (((n + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
              (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
            (partitionRecurrencePoly j).eval ((n + j - l : ℕ) : ℚ) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < l := Finset.mem_range.mp hj
    rw [dite_eq_left hj', fallingPoly_eval_nat (by omega), Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have harg : (n : ℚ) + ((j : ℚ) - (l : ℚ)) = ((n + j - l : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
    rw [harg, show n - (l - j + 1) = n + j - l - 1 by omega]
    ring
  rw [hfirst, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hsum_ev]
  ring

/-- Literal factorial recurrence for $q_l(n)$ on the domain $n \ge 2l + 3$ where all factorial
denominators have nonnegative integer arguments:
$$q_l(n) = \frac{(-1)^l (n - l - 3)!}{(2l + 3)!\,(n - 2l - 3)!} +
\sum_{j=0}^{l - 1} \frac{(-1)^{l + j + 1} (n + j - l - 1)!}{(2l + 1 - 2j)!\,(n + 2j - 2l - 1)!}
q_j(n + j - l).$$ -/
theorem partitionRecurrencePoly_factorial (l n : ℕ) (hn : 2 * l + 3 ≤ n) :
    (partitionRecurrencePoly l).eval (n : ℚ) =
      (-1 : ℚ) ^ l * (((n - l - 3)! : ℕ) : ℚ) /
          ((((2 * l + 3)! : ℕ) : ℚ) * (((n - 2 * l - 3)! : ℕ) : ℚ)) +
        ∑ j ∈ Finset.range l,
          (-1 : ℚ) ^ (l + j + 1) * (((n + j - l - 1)! : ℕ) : ℚ) /
              ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((n + 2 * j - 2 * l - 1)! : ℕ) : ℚ)) *
            (partitionRecurrencePoly j).eval ((n + j - l : ℕ) : ℚ) := by
  rw [partitionRecurrencePoly_descFactorial l n (by omega)]
  congr 1
  · have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ n - l - 3)
    rw [show n - l - 3 - l = n - 2 * l - 3 by omega] at hch
    have hdesc : (n - l - 3).descFactorial l * (n - 2 * l - 3)! = (n - l - 3)! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      calc l ! * (n - l - 3).choose l * (n - 2 * l - 3)!
          = (n - l - 3).choose l * l ! * (n - 2 * l - 3)! := by ring
        _ = (n - l - 3)! := hch
    have hne : (((n - 2 * l - 3)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hdesc_q : (((n - l - 3).descFactorial l : ℕ) : ℚ) =
        (((n - l - 3)! : ℕ) : ℚ) / (((n - 2 * l - 3)! : ℕ) : ℚ) := by
      rw [eq_div_iff hne]; exact_mod_cast hdesc
    rw [hdesc_q]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < l := Finset.mem_range.mp hj
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l - j ≤ n + j - l - 1)
    rw [show n + j - l - 1 - (l - j) = n + 2 * j - 2 * l - 1 by omega] at hch
    have hdesc : (n + j - l - 1).descFactorial (l - j) * (n + 2 * j - 2 * l - 1)! =
        (n + j - l - 1)! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      calc (l - j)! * (n + j - l - 1).choose (l - j) * (n + 2 * j - 2 * l - 1)!
          = (n + j - l - 1).choose (l - j) * (l - j)! * (n + 2 * j - 2 * l - 1)! := by ring
        _ = (n + j - l - 1)! := hch
    have hne : (((n + 2 * j - 2 * l - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hdesc_q : (((n + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) =
        (((n + j - l - 1)! : ℕ) : ℚ) / (((n + 2 * j - 2 * l - 1)! : ℕ) : ℚ) := by
      rw [eq_div_iff hne]; exact_mod_cast hdesc
    rw [hdesc_q]; ring

private lemma bernoulli_even_pow_sub_two_sum (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1),
        (((2 * l + 3).choose (2 * j + 2) : ℕ) : ℚ) *
          ((2 : ℚ) ^ (2 * j + 2) - 2) * _root_.bernoulli (2 * j + 2) = 1 := by
  let N : ℕ := 2 * l + 3
  have heval := Polynomial.aeval_bernoulli_add N (1 / 2 : ℚ) (1 / 2 : ℚ)
  simp only [Polynomial.coe_aeval_eq_eval] at heval
  have h12 : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
  have hN1 : (Polynomial.bernoulli N).eval (1 : ℚ) = 0 := by
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by dsimp [N]; omega)]
    exact _root_.bernoulli_eq_zero_of_odd ⟨l + 1, by dsimp [N]; omega⟩ (by dsimp [N]; omega)
  rw [h12, hN1] at heval
  have hhalf : ∀ k ≤ N, (Polynomial.bernoulli k).eval (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (N - k) =
      (1 / 2 : ℚ) ^ N * ((2 - (2 : ℚ) ^ k) * _root_.bernoulli k) := by
    intro k hkN
    have h : (Polynomial.bernoulli k).eval (1 / 2 : ℚ) =
        (2 / (2 : ℚ) ^ k - 1) * _root_.bernoulli k := by
      apply Rat.cast_injective (α := ℝ)
      have hr := bernoulliFun_eval_half k
      rw [bernoulliFun_eq_aeval] at hr
      have haev := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ)
        (1 / 2 : ℚ) (Polynomial.bernoulli k)
      simp only [eq_ratCast] at haev
      push_cast at haev ⊢
      rw [one_div] at haev
      linarith
    rw [h, one_div_pow, one_div_pow]
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ k * (2 : ℚ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkN]
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h2nk : (2 : ℚ) ^ (N - k) ≠ 0 := by positivity
    have h2N : (2 : ℚ) ^ N ≠ 0 := by positivity
    rw [hpow]
    field_simp [h2k, h2nk]
  have hsum_zero :
      ∑ k ∈ Finset.range (N + 1),
        ((N.choose k : ℕ) : ℚ) * ((2 - (2 : ℚ) ^ k) * _root_.bernoulli k) = 0 := by
    have hpowN : (1 / 2 : ℚ) ^ N ≠ 0 := by positivity
    have hrewrite :
        (∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℕ) : ℚ) * (Polynomial.bernoulli k).eval (1 / 2 : ℚ) *
              (1 / 2 : ℚ) ^ (N - k)) =
          (1 / 2 : ℚ) ^ N *
            ∑ k ∈ Finset.range (N + 1),
              ((N.choose k : ℕ) : ℚ) * ((2 - (2 : ℚ) ^ k) * _root_.bernoulli k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_assoc, hhalf k hkN]
      ring
    rw [hrewrite, eq_comm, mul_eq_zero] at heval
    rcases heval with hz | hz
    · exact absurd hz hpowN
    · exact hz
  have hsplit :
      (∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℕ) : ℚ) * ((2 - (2 : ℚ) ^ k) * _root_.bernoulli k)) =
        (∑ r ∈ Finset.range (l + 2),
            ((N.choose (2 * r) : ℕ) : ℚ) *
              ((2 - (2 : ℚ) ^ (2 * r)) * _root_.bernoulli (2 * r))) +
          ∑ r ∈ Finset.range (l + 2),
            ((N.choose (2 * r + 1) : ℕ) : ℚ) *
              ((2 - (2 : ℚ) ^ (2 * r + 1)) * _root_.bernoulli (2 * r + 1)) := by
    have hN1_eq : N + 1 = 2 * (l + 2) := by dsimp [N]; omega
    rw [hN1_eq]
    have hind : ∀ m : ℕ, ∀ f : ℕ → ℚ,
        ∑ k ∈ Finset.range (2 * m), f k = ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) := by
      intro m f
      induction m with
      | zero => simp
      | succ s ih =>
        rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ f (2 * s), ih, Finset.sum_range_succ]
        ring
    rw [hind (l + 2) _, Finset.sum_add_distrib]
  have hodd_zero :
      (∑ r ∈ Finset.range (l + 2),
          ((N.choose (2 * r + 1) : ℕ) : ℚ) *
            ((2 - (2 : ℚ) ^ (2 * r + 1)) * _root_.bernoulli (2 * r + 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · norm_num
    · rw [_root_.bernoulli_eq_zero_of_odd ⟨r, rfl⟩ (by omega), mul_zero, mul_zero]
  rw [hsplit, hodd_zero, add_zero, Finset.sum_range_succ'] at hsum_zero
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, _root_.bernoulli_zero,
    one_mul] at hsum_zero
  have heven_rewrite :
      (∑ j ∈ Finset.range (l + 1),
          ((N.choose (2 * (j + 1)) : ℕ) : ℚ) *
            ((2 - (2 : ℚ) ^ (2 * (j + 1))) * _root_.bernoulli (2 * (j + 1)))) =
        - ∑ j ∈ Finset.range (l + 1),
            (((2 * l + 3).choose (2 * j + 2) : ℕ) : ℚ) *
              ((2 : ℚ) ^ (2 * j + 2) - 2) * _root_.bernoulli (2 * j + 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [hj_eq]
    dsimp [N]
    ring
  rw [heven_rewrite] at hsum_zero
  linarith

private lemma natDegree_and_top_coeff_partitionRecurrencePoly :
    ∀ l : ℕ, (partitionRecurrencePoly l).natDegree ≤ l ∧
      (partitionRecurrencePoly l).coeff l =
        (-1 : ℚ) ^ l * (((2 ^ (2 * l + 2) - 2 : ℕ) : ℚ) / (((2 * l + 2)! : ℕ) : ℚ)) *
          _root_.bernoulli (2 * l + 2) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    let T0 : ℚ[X] := C ((-1 : ℚ) ^ l / (((2 * l + 3)! : ℕ) : ℚ)) * fallingPoly ((l : ℚ) + 3) l
    let Tj : Fin l → ℚ[X] := fun j ↦
      C ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
        fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1) *
          (partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))
    have hT0_deg : T0.natDegree ≤ l := by
      calc T0.natDegree
          ≤ (C ((-1 : ℚ) ^ l / (((2 * l + 3)! : ℕ) : ℚ))).natDegree +
              (fallingPoly ((l : ℚ) + 3) l).natDegree := Polynomial.natDegree_mul_le
        _ = 0 + l := by rw [Polynomial.natDegree_C, natDegree_fallingPoly]
        _ = l := zero_add l
    have hT0_coeff : T0.coeff l = (-1 : ℚ) ^ l / (((2 * l + 3)! : ℕ) : ℚ) := by
      dsimp only [T0]
      rw [Polynomial.coeff_C_mul, coeff_fallingPoly_self, mul_one]
    have hTj_deg : ∀ j : Fin l, (Tj j).natDegree ≤ l := by
      intro j
      obtain ⟨hj_deg, _⟩ := ih j.1 j.2
      have hcomp_deg :
          ((partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))).natDegree ≤ j.1 := by
        calc ((partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))).natDegree
            ≤ (partitionRecurrencePoly j.1).natDegree *
                (X + C ((j.1 : ℚ) - (l : ℚ))).natDegree := Polynomial.natDegree_comp_le
          _ = (partitionRecurrencePoly j.1).natDegree * 1 := by
              rw [Polynomial.natDegree_X_add_C]
          _ ≤ j.1 := by simpa using hj_deg
      have hmul1_deg :
          (C ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
            fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1)).natDegree ≤ l - j.1 := by
        calc _ ≤ (C _).natDegree + (fallingPoly _ (l - j.1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = l - j.1 := by rw [Polynomial.natDegree_C, natDegree_fallingPoly, zero_add]
      calc (Tj j).natDegree
          ≤ _ + _ := Polynomial.natDegree_mul_le
        _ ≤ (l - j.1) + j.1 := add_le_add hmul1_deg hcomp_deg
        _ = l := Nat.sub_add_cancel j.2.le
    have hTj_coeff : ∀ j : Fin l,
        (Tj j).coeff l =
          ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
            (partitionRecurrencePoly j.1).coeff j.1 := by
      intro j
      obtain ⟨hj_deg, _⟩ := ih j.1 j.2
      let A1 : ℚ[X] := C ((-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ)) *
        fallingPoly (((l - j.1 + 1 : ℕ) : ℚ)) (l - j.1)
      let A2 : ℚ[X] := (partitionRecurrencePoly j.1).comp (X + C ((j.1 : ℚ) - (l : ℚ)))
      have hA1_deg : A1.natDegree ≤ l - j.1 := by
        calc A1.natDegree
            ≤ (C _).natDegree + (fallingPoly _ (l - j.1)).natDegree := Polynomial.natDegree_mul_le
          _ = l - j.1 := by rw [Polynomial.natDegree_C, natDegree_fallingPoly, zero_add]
      have hA2_deg : A2.natDegree ≤ j.1 := by
        calc A2.natDegree
            ≤ (partitionRecurrencePoly j.1).natDegree *
                (X + C ((j.1 : ℚ) - (l : ℚ))).natDegree := Polynomial.natDegree_comp_le
          _ = (partitionRecurrencePoly j.1).natDegree * 1 := by
              rw [Polynomial.natDegree_X_add_C]
          _ ≤ j.1 := by simpa using hj_deg
      have hmul_c : (A1 * A2).coeff ((l - j.1) + j.1) =
          A1.coeff (l - j.1) * A2.coeff j.1 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_single (l - j.1, j.1) ?_ ?_
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : l - j.1 < a
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA1_deg ha), zero_mul]
          · have hne' : a ≠ l - j.1 ∨ b ≠ j.1 := not_and_or.mp (fun h ↦ hne (Prod.ext h.1 h.2))
            have hb : j.1 < b := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA2_deg hb), mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_antidiagonal.mpr rfl)
      rw [Nat.sub_add_cancel j.2.le] at hmul_c
      have hA1_c : A1.coeff (l - j.1) =
          (-1 : ℚ) ^ (l + j.1 + 1) / (((2 * l + 1 - 2 * j.1)! : ℕ) : ℚ) := by
        dsimp only [A1]
        rw [Polynomial.coeff_C_mul, coeff_fallingPoly_self, mul_one]
      have hA2_c : A2.coeff j.1 = (partitionRecurrencePoly j.1).coeff j.1 := by
        dsimp only [A2]
        set p : ℚ[X] := partitionRecurrencePoly j.1
        set q : ℚ[X] := X + C ((j.1 : ℚ) - (l : ℚ))
        have hlc : q.leadingCoeff = 1 := Polynomial.monic_X_add_C _
        have hd1 : q.natDegree = 1 := Polynomial.natDegree_X_add_C _
        rcases eq_or_ne p 0 with h0 | _
        · simp [h0]
        · by_cases hdeg_eq : p.natDegree = j.1
          · rw [← hdeg_eq]
            have hcomp_deg' : (p.comp q).natDegree = p.natDegree := by
              rw [Polynomial.natDegree_comp, hd1, mul_one]
            calc (p.comp q).coeff p.natDegree
                = (p.comp q).leadingCoeff := by rw [← hcomp_deg', Polynomial.leadingCoeff]
              _ = p.leadingCoeff * q.leadingCoeff ^ p.natDegree :=
                    Polynomial.leadingCoeff_comp (by rw [hd1]; omega)
              _ = p.coeff p.natDegree := by rw [hlc, one_pow, mul_one, Polynomial.leadingCoeff]
          · have hlt_j : p.natDegree < j.1 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_j]
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [Polynomial.natDegree_comp, hd1, mul_one]
            exact hlt_j
      change (A1 * A2).coeff l = _
      rw [hmul_c, hA1_c, hA2_c]
    have hdeg_le : (partitionRecurrencePoly l).natDegree ≤ l := by
      rw [partitionRecurrencePoly_def]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hT0_deg ?_)
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ ↦ hTj_deg j)
    refine ⟨hdeg_le, ?_⟩
    have hsum_coeff : ∀ (s : Finset (Fin l)) (f : Fin l → ℚ[X]),
        (∑ j ∈ s, f j).coeff l = ∑ j ∈ s, (f j).coeff l :=
      fun s f ↦ Finset.induction_on s (by simp)
        (fun a s ha _ ↦ by simp [Finset.sum_insert ha])
    rw [partitionRecurrencePoly_def, Polynomial.coeff_add, hsum_coeff Finset.univ Tj, hT0_coeff]
    have hsum_j :
        (∑ j : Fin l, (Tj j).coeff l) =
          (-1 : ℚ) ^ l *
            ∑ j ∈ Finset.range l,
              -((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
                ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
                _root_.bernoulli (2 * j + 2)) := by
      rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < l := Finset.mem_range.mp hj
      rw [dite_eq_left hj', hTj_coeff ⟨j, hj'⟩, (ih j hj').2]
      have hsgn : (-1 : ℚ) ^ (l + j + 1) * (-1 : ℚ) ^ j = -((-1 : ℚ) ^ l) := by
        rw [← pow_add, show l + j + 1 + j = l + 2 * j + 1 by omega, pow_add, pow_add (-1 : ℚ) l,
          pow_mul (-1 : ℚ) 2 j, neg_one_sq, one_pow, mul_one, pow_one]
        ring
      calc ((-1 : ℚ) ^ (l + j + 1) / (((2 * l + 1 - 2 * j)! : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ j * (((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) / (((2 * j + 2)! : ℕ) : ℚ)) *
              _root_.bernoulli (2 * j + 2))
          = ((-1 : ℚ) ^ (l + j + 1) * (-1 : ℚ) ^ j) *
              ((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
                ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
                _root_.bernoulli (2 * j + 2)) := by ring
        _ = (-1 : ℚ) ^ l *
              -((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
                ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
                _root_.bernoulli (2 * j + 2)) := by rw [hsgn]; ring
    rw [hsum_j]
    have hbern := bernoulli_even_pow_sub_two_sum l
    rw [Finset.sum_range_succ] at hbern
    have hterm_ch : ∀ j ∈ Finset.range (l + 1),
        (((2 * l + 3).choose (2 * j + 2) : ℕ) : ℚ) *
          ((2 : ℚ) ^ (2 * j + 2) - 2) * _root_.bernoulli (2 * j + 2) =
        (((2 * l + 3)! : ℕ) : ℚ) *
          ((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
            ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
            _root_.bernoulli (2 * j + 2)) := by
      intro j hj
      have hj' : j < l + 1 := Finset.mem_range.mp hj
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j + 2 ≤ 2 * l + 3)
      rw [show 2 * l + 3 - (2 * j + 2) = 2 * l + 1 - 2 * j by omega] at hch
      have hch_q : (((2 * l + 3).choose (2 * j + 2) : ℕ) : ℚ) *
          ((((2 * j + 2)! : ℕ) : ℚ) * (((2 * l + 1 - 2 * j)! : ℕ) : ℚ)) =
          (((2 * l + 3)! : ℕ) : ℚ) := by
        exact_mod_cast (mul_assoc ((2 * l + 3).choose (2 * j + 2)) ((2 * j + 2)!)
          (2 * l + 1 - 2 * j)!).symm.trans hch
      have hpow_cast : (((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ)) = (2 : ℚ) ^ (2 * j + 2) - 2 := by
        have hle : 2 ≤ 2 ^ (2 * j + 2) := by
          have : 2 ^ 1 ≤ 2 ^ (2 * j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          linarith
        rw [Nat.cast_sub hle]; push_cast; ring
      have hne1 : (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (((2 * j + 2)! : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hpow_cast, ← hch_q]
      field_simp [hne1, hne2]
    have hdiv_sum :
        (∑ j ∈ Finset.range l,
            ((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
              ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
              _root_.bernoulli (2 * j + 2))) =
          1 / (((2 * l + 3)! : ℕ) : ℚ) -
            ((((2 ^ (2 * l + 2) - 2 : ℕ) : ℚ) / (((2 * l + 2)! : ℕ) : ℚ)) *
              _root_.bernoulli (2 * l + 2)) := by
      have h2l3_ne : (((2 * l + 3)! : ℕ) : ℚ) ≠ 0 := by positivity
      have hl_mem : l ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
      have hl_term := hterm_ch l hl_mem
      have hsub_eq : 2 * l + 1 - 2 * l = 1 := by omega
      rw [hsub_eq, Nat.factorial_one, Nat.cast_one, one_mul] at hl_term
      have hsum_congr :
          (∑ j ∈ Finset.range l,
              (((2 * l + 3).choose (2 * j + 2) : ℕ) : ℚ) *
                ((2 : ℚ) ^ (2 * j + 2) - 2) * _root_.bernoulli (2 * j + 2)) =
            (((2 * l + 3)! : ℕ) : ℚ) *
              ∑ j ∈ Finset.range l,
                ((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
                  ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
                  _root_.bernoulli (2 * j + 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦
          hterm_ch j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      rw [hsum_congr, hl_term, ← mul_add] at hbern
      have hadd_eq :
          (∑ j ∈ Finset.range l,
              ((((2 ^ (2 * j + 2) - 2 : ℕ) : ℚ) /
                ((((2 * l + 1 - 2 * j)! : ℕ) : ℚ) * (((2 * j + 2)! : ℕ) : ℚ))) *
                _root_.bernoulli (2 * j + 2))) +
            ((((2 ^ (2 * l + 2) - 2 : ℕ) : ℚ) / (((2 * l + 2)! : ℕ) : ℚ)) *
              _root_.bernoulli (2 * l + 2)) =
          1 / (((2 * l + 3)! : ℕ) : ℚ) :=
        (eq_div_iff h2l3_ne).mpr (by linarith)
      exact eq_sub_of_add_eq hadd_eq
    rw [Finset.sum_neg_distrib, hdiv_sum]
    ring

/-- Exact degree $\deg q_l = l$ for every $l \in \mathbb{N}$. -/
theorem natDegree_partitionRecurrencePoly (l : ℕ) :
    (partitionRecurrencePoly l).natDegree = l := by
  obtain ⟨hle, hcoeff⟩ := natDegree_and_top_coeff_partitionRecurrencePoly l
  have hne : (partitionRecurrencePoly l).coeff l ≠ 0 := by
    rw [hcoeff]
    have hsgn : (-1 : ℚ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
    have hnum : (((2 ^ (2 * l + 2) - 2 : ℕ) : ℚ)) ≠ 0 := by
      have hlt : 2 < 2 ^ (2 * l + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (2 * l + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        linarith
      exact_mod_cast (by omega : 2 ^ (2 * l + 2) - 2 ≠ 0)
    have hden : (((2 * l + 2)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hB : _root_.bernoulli (2 * l + 2) ≠ 0 := by
      have hpos := abs_bernoulli_even_pos (K := l + 1) (by omega)
      rw [show 2 * (l + 1) = 2 * l + 2 by omega, abs_pos] at hpos
      exact hpos
    exact mul_ne_zero (mul_ne_zero hsgn (div_ne_zero hnum hden)) hB
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private lemma recurrence_binomial_identity {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) :
    2 * (((2 * k - 1).choose m : ℕ) : ℚ) * (((2 * m + 1).choose (2 * k) : ℕ) : ℚ) *
        ((k ! : ℕ) : ℚ) * ((m ! : ℕ) : ℚ) / (((2 * m + 1)! : ℕ) : ℚ) =
      (((k - 1).descFactorial (m - k) : ℕ) : ℚ) / (((2 * m + 1 - 2 * k)! : ℕ) : ℚ) := by
  by_cases hm2k : 2 * k - 1 < m
  · rw [Nat.choose_eq_zero_of_lt hm2k,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k - 1 < m - k)]
    simp
  · have hm_le : m ≤ 2 * k - 1 := by omega
    have hk_le_2m1 : 2 * k ≤ 2 * m + 1 := by omega
    have hch1 := Nat.choose_mul_factorial_mul_factorial hm_le
    have hch2 := Nat.choose_mul_factorial_mul_factorial hk_le_2m1
    have hdesc := Nat.choose_mul_factorial_mul_factorial (by omega : m - k ≤ k - 1)
    rw [show k - 1 - (m - k) = 2 * k - 1 - m by omega] at hdesc
    have hdesc' : (k - 1).descFactorial (m - k) * (2 * k - 1 - m)! = (k - 1)! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      calc (m - k)! * (k - 1).choose (m - k) * (2 * k - 1 - m)!
          = (k - 1).choose (m - k) * (m - k)! * (2 * k - 1 - m)! := by ring
        _ = (k - 1)! := hdesc
    have hfac_k : ((k ! : ℕ) : ℚ) = (k : ℚ) * (((k - 1)! : ℕ) : ℚ) := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
    have hfac_2k : (((2 * k)! : ℕ) : ℚ) = 2 * (k : ℚ) * (((2 * k - 1)! : ℕ) : ℚ) := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
        show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hch1_q : (((2 * k - 1).choose m : ℕ) : ℚ) *
        (((m ! : ℕ) : ℚ) * (((2 * k - 1 - m)! : ℕ) : ℚ)) =
        (((2 * k - 1)! : ℕ) : ℚ) := by
      exact_mod_cast (mul_assoc ((2 * k - 1).choose m) (m !) (2 * k - 1 - m)!).symm.trans hch1
    have hch2_q : (((2 * m + 1).choose (2 * k) : ℕ) : ℚ) *
        ((((2 * k)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * k)! : ℕ) : ℚ)) =
        (((2 * m + 1)! : ℕ) : ℚ) := by
      exact_mod_cast (mul_assoc ((2 * m + 1).choose (2 * k)) ((2 * k)!)
        (2 * m + 1 - 2 * k)!).symm.trans hch2
    have hdesc_q : (((k - 1).descFactorial (m - k) : ℕ) : ℚ) * (((2 * k - 1 - m)! : ℕ) : ℚ) =
        (((k - 1)! : ℕ) : ℚ) := by
      exact_mod_cast hdesc'
    have hk_ne : (k : ℚ) ≠ 0 := by positivity
    have hm_ne : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
    have hrem1_ne : (((2 * k - 1 - m)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hrem2_ne : (((2 * m + 1 - 2 * k)! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2k1_ne : (((2 * k - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2k_ne : (((2 * k)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hc1 : (((2 * k - 1).choose m : ℕ) : ℚ) =
        (((2 * k - 1)! : ℕ) : ℚ) / (((m ! : ℕ) : ℚ) * (((2 * k - 1 - m)! : ℕ) : ℚ)) :=
      (eq_div_iff (mul_ne_zero hm_ne hrem1_ne)).mpr hch1_q
    have hc2 : (((2 * m + 1).choose (2 * k) : ℕ) : ℚ) =
        (((2 * m + 1)! : ℕ) : ℚ) / ((((2 * k)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * k)! : ℕ) : ℚ)) :=
      (eq_div_iff (mul_ne_zero h2k_ne hrem2_ne)).mpr hch2_q
    have hd1 : (((k - 1).descFactorial (m - k) : ℕ) : ℚ) =
        (((k - 1)! : ℕ) : ℚ) / (((2 * k - 1 - m)! : ℕ) : ℚ) :=
      (eq_div_iff hrem1_ne).mpr hdesc_q
    rw [hc1, hc2, hd1, hfac_k, hfac_2k]
    have h2m1_ne : (((2 * m + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hk_ne, hm_ne, hrem1_ne, hrem2_ne, h2k1_ne, h2m1_ne]

/-- Closed-form representation of strictly sub-diagonal entries of $\mathbf{M}^{-1}$ in terms of
$q_{m - 1 - n}(m)$ for all $2 \le n < m$:
$$\mathbf{M}_{m, n}^{-1} = (-1)^{m + 1} \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m).$$ -/
theorem partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly
    {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    partitionMatrixInvEntry m n =
      (-1 : ℚ) ^ (m + 1) * (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
        ((n : ℚ) - 1) * (partitionRecurrencePoly (m - 1 - n)).eval (m : ℚ) := by
  obtain ⟨l, hl⟩ : ∃ l, m - 1 - n = l := ⟨m - 1 - n, rfl⟩
  induction l using Nat.strong_induction_on generalizing m n with
  | _ l ih =>
    have hm_eq : m = n + l + 1 := by omega
    have hmul := partitionMatrix_mul_inv_eq_ite (by omega : 1 ≤ m) (by omega : 1 ≤ n)
    rw [ite_eq_right (by omega : m ≠ n), max_eq_left (by omega : n ≤ m)] at hmul
    have hshrink :
        (∑ k ∈ Finset.Icc 1 m, partitionMatrixEntry m k * partitionMatrixInvEntry k n) =
          ∑ k ∈ Finset.Icc n m, partitionMatrixEntry m k * partitionMatrixInvEntry k n := by
      symm
      refine Finset.sum_subset (fun k hk ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
        (fun k hk hnot ↦ ?_)
      have hk_lt : k < n := by
        by_contra hge
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩)
      rw [partitionMatrixInvEntry_eq_zero_of_lt hk_lt, mul_zero]
    rw [hshrink] at hmul
    have hsplit_top :
        (∑ k ∈ Finset.Icc n m, partitionMatrixEntry m k * partitionMatrixInvEntry k n) =
          partitionMatrixEntry m m * partitionMatrixInvEntry m n +
            ∑ k ∈ Finset.Icc n (m - 1),
              partitionMatrixEntry m k * partitionMatrixInvEntry k n := by
      have hIcc : Finset.Icc n m = insert m (Finset.Icc n (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hsplit_top, partitionMatrixEntry_diag (by omega : 1 ≤ m)] at hmul
    have hsplit_bot :
        (∑ k ∈ Finset.Icc n (m - 1),
            partitionMatrixEntry m k * partitionMatrixInvEntry k n) =
          partitionMatrixEntry m n * partitionMatrixInvEntry n n +
            ∑ k ∈ Finset.Icc (n + 1) (m - 1),
              partitionMatrixEntry m k * partitionMatrixInvEntry k n := by
      have hIcc : Finset.Icc n (m - 1) = insert n (Finset.Icc (n + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hsplit_bot, partitionMatrixInvEntry_diag (by omega : 1 ≤ n)] at hmul
    let pref : ℚ := (((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
      (((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) * ((n : ℚ) - 1)
    have hterm_bot :
        partitionMatrixEntry m n *
          ((-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ)) =
        pref *
          (-((-1 : ℚ) ^ l * (((m - l - 3).descFactorial l : ℕ) : ℚ) /
            (((2 * l + 3)! : ℕ) : ℚ))) := by
      rw [partitionMatrixEntry_def, ite_eq_right (by omega : ¬ (m = 0 ∨ n = 0))]
      have hbin := recurrence_binomial_identity hn hnm
      have hm_sub : m - n = l + 1 := by omega
      have h2m1_sub : 2 * m + 1 - 2 * n = 2 * l + 3 := by omega
      rw [hm_sub, h2m1_sub] at hbin
      have hdesc_eq : (n - 1).descFactorial (l + 1) =
          (n - 1) * (m - l - 3).descFactorial l := by
        have hstep := Nat.succ_descFactorial_succ (n - 2) l
        rw [show n - 2 + 1 = n - 1 by omega, show n - 2 = m - l - 3 by omega] at hstep
        exact hstep
      have hsgn : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ l) := by
        rw [← pow_add, show m + 1 + (n + 1) = l + 2 * n + 3 by omega, pow_add,
          pow_add (-1 : ℚ) l, pow_mul (-1 : ℚ) 2 n, neg_one_sq, one_pow, mul_one]
        norm_num
      have hn1_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      dsimp only [pref]
      have hn_ne : ((n ! : ℕ) : ℚ) ≠ 0 := by positivity
      have hm_ne : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2n1_ne : (((2 * n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2m1_ne : (((2 * m + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2l3_ne : (((2 * l + 3)! : ℕ) : ℚ) ≠ 0 := by positivity
      calc 2 * (-1 : ℚ) ^ (m + 1) * (((2 * n - 1).choose m : ℕ) : ℚ) *
            (((2 * m + 1).choose (2 * n) : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ))
          = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (n + 1)) *
              (2 * (((2 * n - 1).choose m : ℕ) : ℚ) * (((2 * m + 1).choose (2 * n) : ℕ) : ℚ) *
                ((n ! : ℕ) : ℚ) * ((m ! : ℕ) : ℚ) / (((2 * m + 1)! : ℕ) : ℚ)) *
              ((((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
                ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) := by
              field_simp [hm_ne, h2n1_ne, h2m1_ne]
        _ = (-((-1 : ℚ) ^ l)) *
              ((((n - 1).descFactorial (l + 1) : ℕ) : ℚ) / (((2 * l + 3)! : ℕ) : ℚ)) *
              ((((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
                ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) := by
              rw [hsgn, hbin]
        _ = (((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
              (((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) * ((n : ℚ) - 1) *
              (-((-1 : ℚ) ^ l * (((m - l - 3).descFactorial l : ℕ) : ℚ) /
                (((2 * l + 3)! : ℕ) : ℚ))) := by
              rw [hdesc_eq, Nat.cast_mul, hn1_cast]
              field_simp [hn_ne, hm_ne, h2n1_ne, h2m1_ne, h2l3_ne]
    have hterm_mid :
        (∑ k ∈ Finset.Icc (n + 1) (m - 1),
            partitionMatrixEntry m k * partitionMatrixInvEntry k n) =
          pref *
            - ∑ j ∈ Finset.range l,
                (-1 : ℚ) ^ (l + j + 1) *
                  (((m + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
                    (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
                  (partitionRecurrencePoly j).eval ((m + j - l : ℕ) : ℚ) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1 - n)
        (fun k hk ↦ Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hk
          omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁
          have := Finset.mem_Icc.mp hk₂
          omega)
        (fun j hj ↦ ⟨j + 1 + n, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hj
          omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      have hk' := Finset.mem_Icc.mp hk
      set j : ℕ := k - 1 - n
      have hj_lt : j < l := by omega
      have ihk := @ih j hj_lt k n hn (by omega : n < k) rfl
      rw [ihk, partitionMatrixEntry_def, ite_eq_right (by omega : ¬ (m = 0 ∨ k = 0))]
      have hbin := recurrence_binomial_identity (by omega : 2 ≤ k) (by omega : k < m)
      have hmk_sub : m - k = l - j := by omega
      have h2m2k_sub : 2 * m + 1 - 2 * k = 2 * l + 1 - 2 * j := by omega
      have hk_eq : k = m + j - l := by omega
      rw [hmk_sub, h2m2k_sub] at hbin
      have hsgn : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (k + 1) =
          -((-1 : ℚ) ^ (l + j + 1)) := by
        rw [← pow_add, show m + 1 + (k + 1) = (l + j + 1) + 2 * (m - l) + 1 by omega,
          pow_add, pow_add (-1 : ℚ) (l + j + 1), pow_mul (-1 : ℚ) 2 (m - l), neg_one_sq,
          one_pow, mul_one]
        norm_num
      dsimp only [pref]
      have hm_ne : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2n1_ne : (((2 * n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2m1_ne : (((2 * m + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2lj_ne : (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) ≠ 0 := by positivity
      calc 2 * (-1 : ℚ) ^ (m + 1) * (((2 * k - 1).choose m : ℕ) : ℚ) *
            (((2 * m + 1).choose (2 * k) : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (k + 1) *
              (((k ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
              ((n : ℚ) - 1) * (partitionRecurrencePoly (k - 1 - n)).eval (k : ℚ))
          = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (k + 1)) *
              (2 * (((2 * k - 1).choose m : ℕ) : ℚ) * (((2 * m + 1).choose (2 * k) : ℕ) : ℚ) *
                ((k ! : ℕ) : ℚ) * ((m ! : ℕ) : ℚ) / (((2 * m + 1)! : ℕ) : ℚ)) *
              ((((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
                ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
              ((n : ℚ) - 1) * (partitionRecurrencePoly (k - 1 - n)).eval (k : ℚ) := by
              field_simp [hm_ne, h2n1_ne, h2m1_ne]
        _ = (-((-1 : ℚ) ^ (l + j + 1))) *
              ((((k - 1).descFactorial (l - j) : ℕ) : ℚ) /
                (((2 * l + 1 - 2 * j)! : ℕ) : ℚ)) *
              ((((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
                ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
              ((n : ℚ) - 1) * (partitionRecurrencePoly j).eval (k : ℚ) := by
              rw [hsgn, hbin]
        _ = (((2 * m + 1)! : ℕ) : ℚ) / ((m ! : ℕ) : ℚ) *
              (((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) * ((n : ℚ) - 1) *
              -((-1 : ℚ) ^ (l + j + 1) *
                (((m + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
                  (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
                (partitionRecurrencePoly j).eval ((m + j - l : ℕ) : ℚ)) := by
              rw [show k - 1 = m + j - l - 1 by omega, hk_eq]
              field_simp [hm_ne, h2n1_ne, h2m1_ne, h2lj_ne]
    rw [hterm_bot, hterm_mid, ← mul_add] at hmul
    have hq_rec := partitionRecurrencePoly_descFactorial l m (by omega)
    rw [hl]
    have hsolve :
        partitionMatrixInvEntry m n =
          -((-1 : ℚ) ^ (m + 1) * ((m ! : ℕ) : ℚ) ^ 2 / (((2 * m + 1)! : ℕ) : ℚ)) *
            (pref *
              (-((-1 : ℚ) ^ l * (((m - l - 3).descFactorial l : ℕ) : ℚ) /
                  (((2 * l + 3)! : ℕ) : ℚ)) +
                - ∑ j ∈ Finset.range l,
                    (-1 : ℚ) ^ (l + j + 1) *
                      (((m + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
                        (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
                      (partitionRecurrencePoly j).eval ((m + j - l : ℕ) : ℚ))) := by
      have hm_ne : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2m1_ne : (((2 * m + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hm_sq : ((m ! : ℕ) : ℚ) ^ 2 ≠ 0 := by positivity
      have hmul' :
          (((-1 : ℚ) ^ (m + 1) * (((2 * m + 1)! : ℕ) : ℚ)) / ((m ! : ℕ) : ℚ) ^ 2) *
              partitionMatrixInvEntry m n +
            pref *
              (-((-1 : ℚ) ^ l * (((m - l - 3).descFactorial l : ℕ) : ℚ) /
                  (((2 * l + 3)! : ℕ) : ℚ)) +
                - ∑ j ∈ Finset.range l,
                    (-1 : ℚ) ^ (l + j + 1) *
                      (((m + j - l - 1).descFactorial (l - j) : ℕ) : ℚ) /
                        (((2 * l + 1 - 2 * j)! : ℕ) : ℚ) *
                      (partitionRecurrencePoly j).eval ((m + j - l : ℕ) : ℚ)) = 0 := by
        simpa only [div_mul_eq_mul_div] using hmul
      have hmul'' := congr_arg
        ((-1 : ℚ) ^ (m + 1) * ((m ! : ℕ) : ℚ) ^ 2 / (((2 * m + 1)! : ℕ) : ℚ) * ·) hmul'
      simp only [mul_add, mul_zero] at hmul''
      have hcancel :
          ((-1 : ℚ) ^ (m + 1) * ((m ! : ℕ) : ℚ) ^ 2 / (((2 * m + 1)! : ℕ) : ℚ)) *
            (((((-1 : ℚ) ^ (m + 1) * (((2 * m + 1)! : ℕ) : ℚ)) / ((m ! : ℕ) : ℚ) ^ 2)) *
              partitionMatrixInvEntry m n) =
          partitionMatrixInvEntry m n := by
        calc ((-1 : ℚ) ^ (m + 1) * ((m ! : ℕ) : ℚ) ^ 2 / (((2 * m + 1)! : ℕ) : ℚ)) *
              (((((-1 : ℚ) ^ (m + 1) * (((2 * m + 1)! : ℕ) : ℚ)) / ((m ! : ℕ) : ℚ) ^ 2)) *
                partitionMatrixInvEntry m n)
            = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1)) *
                ((((m ! : ℕ) : ℚ) ^ 2 / ((m ! : ℕ) : ℚ) ^ 2) *
                  ((((2 * m + 1)! : ℕ) : ℚ) / (((2 * m + 1)! : ℕ) : ℚ))) *
                partitionMatrixInvEntry m n := by
                ring
          _ = partitionMatrixInvEntry m n := by
                rw [hsq, div_self hm_sq, div_self h2m1_ne, one_mul, one_mul, one_mul]
      rw [hcancel] at hmul''
      linarith
    rw [hsolve]
    have hm_ne : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2m1_ne : (((2 * m + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2n1_ne : (((2 * n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    dsimp only [pref]
    rw [hq_rec]
    field_simp [hm_ne, h2m1_ne, h2n1_ne]
    ring

/-- Closed-form representation of strictly sub-diagonal unsigned Bernoulli partitions $b_m(n)$
in terms of $q_{m - 1 - n}(m)$ for all $2 \le n < m$:
$$b_m(n) = \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m).$$ -/
theorem bernoulliPartition_eq_mul_eval_partitionRecurrencePoly
    {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    bernoulliPartition m n =
      (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
        ((n : ℚ) - 1) * (partitionRecurrencePoly (m - 1 - n)).eval (m : ℚ) := by
  rw [signedPartition_eq_bernoulliPartition,
    partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly hn hnm]
  have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination
    (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) * ((n : ℚ) - 1) *
      (partitionRecurrencePoly (m - 1 - n)).eval (m : ℚ) * hsq

/-- Unified closed-form representation of $\mathbf{M}_{m, n}^{-1}$ across all $2 \le n \le m$,
including the main diagonal $n = m$ via $q_{-1}(m) = \frac{1}{m - 1}$:
$$\mathbf{M}_{m, n}^{-1} = (-1)^{m + 1} \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m).$$ -/
theorem partitionMatrixInvEntry_eq_extended {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    partitionMatrixInvEntry m n =
      (-1 : ℚ) ^ (m + 1) * (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
        ((n : ℚ) - 1) * partitionRecurrenceExtended ((m : ℤ) - 1 - (n : ℤ)) (m : ℚ) := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · rw [show (n : ℤ) - 1 - (n : ℤ) = -1 by ring, partitionRecurrenceExtended_neg_one,
      partitionMatrixInvEntry_diag (by omega : 1 ≤ n)]
    have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hn1_ne : (n : ℚ) - 1 ≠ 0 := by linarith
    have h2n1_ne : (((2 * n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hn1_ne, h2n1_ne]
  · have hsub : (m : ℤ) - 1 - (n : ℤ) = ((m - 1 - n : ℕ) : ℤ) := by omega
    rw [hsub, partitionRecurrenceExtended_natCast]
    exact partitionMatrixInvEntry_eq_mul_eval_partitionRecurrencePoly hn hlt

/-- Unified closed-form representation of the unsigned Bernoulli partition $b_m(n)$ across all
$2 \le n \le m$, including the main diagonal $n = m$ via $q_{-1}(m) = \frac{1}{m - 1}$:
$$b_m(n) = \frac{m!\,n!}{(2n + 1)!} (n - 1) q_{m - 1 - n}(m).$$ -/
theorem bernoulliPartition_eq_extended {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    bernoulliPartition m n =
      (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) *
        ((n : ℚ) - 1) * partitionRecurrenceExtended ((m : ℤ) - 1 - (n : ℤ)) (m : ℚ) := by
  rw [signedPartition_eq_bernoulliPartition, partitionMatrixInvEntry_eq_extended hn hnm]
  have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination
    (((m ! : ℕ) : ℚ) * ((n ! : ℕ) : ℚ) / (((2 * n + 1)! : ℕ) : ℚ)) * ((n : ℚ) - 1) *
      partitionRecurrenceExtended ((m : ℤ) - 1 - (n : ℤ)) (m : ℚ) * hsq

/-- Exact closed form for the first sub-diagonal $b_m(m - 1)$ for every $m \ge 2$:
$$b_m(m - 1) = \frac{m!\,(m - 1)!\,(m - 2)}{6\,(2m - 1)!}.$$ -/
theorem bernoulliPartition_subdiag_one {m : ℕ} (hm : 2 ≤ m) :
    bernoulliPartition m (m - 1) =
      ((m ! : ℕ) : ℚ) * (((m - 1)! : ℕ) : ℚ) * ((m : ℚ) - 2) /
        (6 * (((2 * m - 1)! : ℕ) : ℚ)) := by
  rcases eq_or_ne m 2 with rfl | hm3
  · rw [show (2 : ℕ) - 1 = 1 by rfl, bernoulliPartition_col_one_eq_zero (by omega)]
    norm_num
  · rw [bernoulliPartition_eq_mul_eval_partitionRecurrencePoly (by omega : 2 ≤ m - 1) (by omega),
      show m - 1 - (m - 1) = 0 by omega, partitionRecurrencePoly_zero, Polynomial.eval_C]
    have hm1_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h2m1_eq : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [hm1_cast, h2m1_eq]
    ring

/-- Factored closed form for $|\mathbf{M}_{m, m - 1}^{-1}|$ on the first sub-diagonal ($m \ge 2$):
$$|\mathbf{M}_{m, m - 1}^{-1}| = \frac{1}{6} (m - 2) \frac{m!\,(m - 1)!}{(2m - 1)!}.$$ -/
theorem abs_partitionMatrixInvEntry_subdiag_one {m : ℕ} (hm : 2 ≤ m) :
    |partitionMatrixInvEntry m (m - 1)| =
      (1 / 6 : ℚ) * ((m : ℚ) - 2) *
        (((m ! : ℕ) : ℚ) * (((m - 1)! : ℕ) : ℚ) / (((2 * m - 1)! : ℕ) : ℚ)) := by
  rw [← bernoulliPartition_def, bernoulliPartition_subdiag_one hm]
  have hne : (((2 * m - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact closed form for the second sub-diagonal $b_m(m - 2)$ for every $m \ge 3$:
$$b_m(m - 2) = \frac{m!\,(m - 2)!\,(m - 3)\,(7m - 8)}{360\,(2m - 3)!}.$$ -/
theorem bernoulliPartition_subdiag_two {m : ℕ} (hm : 3 ≤ m) :
    bernoulliPartition m (m - 2) =
      ((m ! : ℕ) : ℚ) * (((m - 2)! : ℕ) : ℚ) * ((m : ℚ) - 3) * (7 * (m : ℚ) - 8) /
        (360 * (((2 * m - 3)! : ℕ) : ℚ)) := by
  rcases eq_or_ne m 3 with rfl | hm4
  · rw [show (3 : ℕ) - 2 = 1 by rfl, bernoulliPartition_col_one_eq_zero (by omega)]
    norm_num
  · rw [bernoulliPartition_eq_mul_eval_partitionRecurrencePoly (by omega : 2 ≤ m - 2) (by omega),
      show m - 1 - (m - 2) = 1 by omega, partitionRecurrencePoly_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hm2_cast : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hm2_cast, show 2 * (m - 2) + 1 = 2 * m - 3 by omega]
    ring

/-- Factored closed form for the second sub-diagonal $b_m(m - 2)$ for every $m \ge 3$:
$$b_m(m - 2) = \frac{7}{360} \left(m - \frac{8}{7}\right) (m - 3)
\frac{m!\,(m - 2)!}{(2m - 3)!}.$$ -/
theorem bernoulliPartition_subdiag_two_factored {m : ℕ} (hm : 3 ≤ m) :
    bernoulliPartition m (m - 2) =
      (7 / 360 : ℚ) * ((m : ℚ) - 8 / 7) * ((m : ℚ) - 3) *
        (((m ! : ℕ) : ℚ) * (((m - 2)! : ℕ) : ℚ) / (((2 * m - 3)! : ℕ) : ℚ)) := by
  rw [bernoulliPartition_subdiag_two hm]
  have hne : (((2 * m - 3)! : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hne]

/-- Factored closed form for $|\mathbf{M}_{m, m - 2}^{-1}|$ on the second sub-diagonal ($m \ge 3$):
$$|\mathbf{M}_{m, m - 2}^{-1}| = \frac{7}{360} \left(m - \frac{8}{7}\right) (m - 3)
\frac{m!\,(m - 2)!}{(2m - 3)!}.$$ -/
theorem abs_partitionMatrixInvEntry_subdiag_two {m : ℕ} (hm : 3 ≤ m) :
    |partitionMatrixInvEntry m (m - 2)| =
      (7 / 360 : ℚ) * ((m : ℚ) - 8 / 7) * ((m : ℚ) - 3) *
        (((m ! : ℕ) : ℚ) * (((m - 2)! : ℕ) : ℚ) / (((2 * m - 3)! : ℕ) : ℚ)) := by
  rw [← bernoulliPartition_def, bernoulliPartition_subdiag_two_factored hm]

end Papers.arxiv_2502_09633
