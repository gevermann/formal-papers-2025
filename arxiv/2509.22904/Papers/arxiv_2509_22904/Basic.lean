module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Wunderlich, Kyungseon Joo, Victor
   I. Mokeev, "General integral-identities involving Legendre polynomials and their
   derivatives", arXiv:2509.22904 (v1), https://arxiv.org/abs/2509.22904v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shared Definitions and Integration-by-Parts Infrastructure for `arXiv:2509.22904v1`

Provides the right-continuous Heaviside step function `heaviside`, parity-filter simplifications,
Bonnet's three-term recurrence and derivative recurrence for real Legendre polynomials
`Polynomial.legendre`, parity and low-order endpoint evaluations of iterated derivatives
$P_n^{(k)}$, parity-vanishing and Legendre re-expansion vanishing lemmas on $[-1, 1]$, and
repeated integration-by-parts identities for $\int_{-1}^1 P_n^{(q)}(x) P_m^{(k)}(x)\,dx$.

## Main declarations

* `Papers.arxiv_2509_22904.heaviside`, `Papers.arxiv_2509_22904.heaviside_def`,
  `Papers.arxiv_2509_22904.heaviside_of_pos`, `Papers.arxiv_2509_22904.heaviside_of_nonpos`,
  `Papers.arxiv_2509_22904.heaviside_zero`, `Papers.arxiv_2509_22904.heaviside_intCast`,
  `Papers.arxiv_2509_22904.heaviside_sub_intCast_of_lt`,
  `Papers.arxiv_2509_22904.heaviside_sub_intCast_of_le`,
  `Papers.arxiv_2509_22904.one_sub_neg_one_pow_of_even`,
  `Papers.arxiv_2509_22904.one_sub_neg_one_pow_of_odd`.
* `Papers.arxiv_2509_22904.derivative_legendre_succ`,
  `Papers.arxiv_2509_22904.legendre_mul_add_two`,
  `Papers.arxiv_2509_22904.legendre_three`.
* `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_neg`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_neg_one`,
  `Papers.arxiv_2509_22904.derivative_legendre_eval_one`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_two`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_of_gt`.
* `Papers.arxiv_2509_22904.integral_iterDeriv_legendre_mul_eq_zero_of_odd`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterDeriv_eq_zero_of_le`,
  `Papers.arxiv_2509_22904.integral_iterDeriv_legendre_step_ibp`,
  `Papers.arxiv_2509_22904.integral_iterDeriv_legendre_iter_ibp`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterDeriv_iter_ibp`.

## Source correspondence

* `Note_on_LegendrePolynomials_arXiv.tex` (`arXiv:2509.22904v1`):
  - `\label{eq:LegPolynomialsBoundaryValues}`–`\label{eq:DerivGeneralReExp}`: boundary values,
    parity, and Legendre re-expansion vanishing.
  - `\label{eq:RightContStepFunct}`: `heaviside`.
  - `\label{eq:DerivLegPolEndpoint}`–`\label{eq:DerivBoundaryValueExampleIII}`: first and second
    derivative boundary values at $x = \pm 1$.
  - `\label{eq:IntByPartskthDerivProofI}`,
    `\label{eq:LegPolTwoQthKthIntRelationStepI}`: repeated integration by parts.
  - `\label{eq:PnDerivRec}`: derivative recurrence $P_{n+1}'(x) = (n + 1) P_n(x) + x P_n'(x)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22904

noncomputable section

open Polynomial MeasureTheory Set
open scoped Real

/-! ### Right-continuous Heaviside step function and parity filter -/

section HeavisideAndParity

/-- Right-continuous Heaviside step function $\theta(x) = 1$ for $x > 0$ and $0$ for
$x \le 0$. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
lemma heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 :=
  rfl

/-- `heaviside x = 1` when `0 < x`. -/
@[simp, grind =]
theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `heaviside x = 0` when `x ≤ 0`. -/
@[simp, grind =]
theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hx)

/-- `heaviside 0 = 0` (right-continuity convention excluding boundary cases). -/
@[grind =]
theorem heaviside_zero : heaviside 0 = 0 :=
  heaviside_of_nonpos le_rfl

/-- Evaluation of `heaviside` on an integer cast `(k : ℝ)`. -/
theorem heaviside_intCast (k : ℤ) : heaviside (k : ℝ) = if 0 < k then 1 else 0 := by
  rw [heaviside_def]
  split_ifs
  · rfl
  · exfalso; rename_i h1 h2; exact h2 (Int.cast_pos.mp h1)
  · exfalso; rename_i h1 h2; exact h1 (Int.cast_pos.mpr h2)
  · rfl

/-- `heaviside (b - a) = 1` for integers `a < b`. -/
theorem heaviside_sub_intCast_of_lt {a b : ℤ} (hab : a < b) :
    heaviside ((b : ℝ) - (a : ℝ)) = 1 :=
  heaviside_of_pos (sub_pos.mpr (Int.cast_lt.mpr hab))

/-- `heaviside (b - a) = 0` for integers `b ≤ a`. -/
theorem heaviside_sub_intCast_of_le {a b : ℤ} (hab : b ≤ a) :
    heaviside ((b : ℝ) - (a : ℝ)) = 0 :=
  heaviside_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr hab))

/-- Parity filter `1 - (-1)^m` vanishes when `m` is even. -/
theorem one_sub_neg_one_pow_of_even {m : ℕ} (hm : Even m) :
    1 - (-1 : ℝ) ^ m = 0 := by
  rw [hm.neg_one_pow, sub_self]

/-- Parity filter `1 - (-1)^m` equals `2` when `m` is odd. -/
theorem one_sub_neg_one_pow_of_odd {m : ℕ} (hm : Odd m) :
    1 - (-1 : ℝ) ^ m = 2 := by
  rw [hm.neg_one_pow]
  norm_num

end HeavisideAndParity

/-! ### Bonnet three-term recurrence and derivative recurrence for `Polynomial.legendre` -/

section LegendreRecurrences

/-- Derivative recurrence for real Legendre polynomials:
`P_{n+1}'(X) = (n + 1) P_n(X) + X P_n'(X)`. -/
theorem derivative_legendre_succ (n : ℕ) :
    derivative (legendre (n + 1)) =
      C ((n : ℝ) + 1) * legendre n + X * derivative (legendre n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiff := congr_arg derivative ih
    rw [derivative_add, derivative_C_mul, derivative_mul, derivative_X, one_mul,
      show derivative (derivative (legendre (n + 1))) = derivative^[2] (legendre (n + 1)) from rfl,
      show derivative (derivative (legendre n)) = derivative^[2] (legendre n) from rfl] at hdiff
    have hode1 := legendre_ode (n + 1)
    have hode0 := legendre_ode n
    have hrel : (-((n : ℝ) + 2)) •
        (X * derivative (legendre (n + 1)) - derivative (legendre n) -
          C ((n : ℝ) + 1) * legendre (n + 1)) = 0 := by
      have hid : (1 - X ^ 2) * derivative^[2] (legendre (n + 1)) =
          C ((n : ℝ) + 2) * ((1 - X ^ 2) * derivative (legendre n)) +
            X * ((1 - X ^ 2) * derivative^[2] (legendre n)) := by
        simp only [map_add, map_natCast, map_ofNat, map_one] at hdiff ⊢
        linear_combination (1 - X ^ 2) * hdiff
      have hsub : X * derivative (legendre n) =
          derivative (legendre (n + 1)) - C ((n : ℝ) + 1) * legendre n := by
        linear_combination -ih
      rw [Algebra.smul_def, ← C_eq_algebraMap]
      simp only [Nat.cast_add, Nat.cast_one, map_neg, map_add, map_mul, map_natCast, map_ofNat,
        map_one] at hode1 hode0 hid hsub ⊢
      linear_combination -hid + hode1 - X * hode0 + (n : ℝ[X]) * X * hsub
    have hzero : X * derivative (legendre (n + 1)) - derivative (legendre n) -
        C ((n : ℝ) + 1) * legendre (n + 1) = 0 :=
      (smul_eq_zero.mp hrel).resolve_left (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htel := derivative_legendre_succ_two_sub n
    rw [show n + 1 + 1 = n + 2 by rfl]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_ofNat,
      map_one] at htel hzero ⊢
    linear_combination htel - hzero

/-- Denominator-cleared Bonnet three-term recurrence for real Legendre polynomials:
`(n + 2) P_{n+2}(X) = (2n + 3) X P_{n+1}(X) - (n + 1) P_n(X)`. -/
theorem legendre_mul_add_two (n : ℕ) :
    C ((n : ℝ) + 2) * legendre (n + 2) =
      C (2 * (n : ℝ) + 3) * X * legendre (n + 1) - C ((n : ℝ) + 1) * legendre n := by
  let B : ℝ[X] :=
    C ((n : ℝ) + 2) * legendre (n + 2) -
      (C (2 * (n : ℝ) + 3) * X * legendre (n + 1) - C ((n : ℝ) + 1) * legendre n)
  suffices hB : B = 0 from sub_eq_zero.mp hB
  have hderiv : derivative B = 0 := by
    dsimp only [B]
    rw [derivative_sub, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_mul,
      derivative_C_mul, derivative_X, mul_one]
    have h1 := derivative_legendre_succ (n + 1)
    have h2 := derivative_legendre_succ_two_sub n
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_ofNat,
      map_one] at h1 h2 ⊢
    linear_combination (2 * (n : ℝ[X]) + 3) * h1 - ((n : ℝ[X]) + 1) * h2
  rw [eq_C_of_derivative_eq_zero hderiv]
  have hev := congr_arg (eval (1 : ℝ)) (eq_C_of_derivative_eq_zero hderiv)
  have hB1 : B.eval 1 = 0 := by
    dsimp only [B]
    simp only [eval_sub, eval_mul, eval_C, eval_X, legendre_eval_one]
    ring
  rw [eval_C, hB1] at hev
  rw [← hev, map_zero]

/-- Closed form for the degree-3 real Legendre polynomial:
`P_3(X) = (5 / 2) X^3 - (3 / 2) X`. -/
theorem legendre_three : legendre 3 = C (5 / 2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X := by
  have h := legendre_mul_add_two 1
  simp only [Nat.cast_one, legendre_one] at h
  have h1 : C ((1 : ℝ) + 2) = C (3 : ℝ) := by congr 1; norm_num
  have h2 : C (2 * (1 : ℝ) + 3) = C (5 : ℝ) := by congr 1; norm_num
  have h3 : C ((1 : ℝ) + 1) = C (2 : ℝ) := by congr 1; norm_num
  rw [h1, h2, h3, legendre_two] at h
  have hscale := congr_arg (C (1 / 3 : ℝ) * ·) h
  have hl : C (1 / 3 : ℝ) * (C (3 : ℝ) * legendre 3) = legendre 3 := by
    rw [← mul_assoc, ← C_mul]; norm_num
  have hr : C (1 / 3 : ℝ) * (C (5 : ℝ) * X * (C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ)) -
      C (2 : ℝ) * X) = C (5 / 2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X := by
    have c1 : C (1 / 3 : ℝ) * C (5 : ℝ) * C (3 / 2 : ℝ) = C (5 / 2 : ℝ) := by
      rw [← C_mul, ← C_mul]; norm_num
    have c2 : C (1 / 3 : ℝ) * C (5 : ℝ) * C (1 / 2 : ℝ) + C (1 / 3 : ℝ) * C (2 : ℝ) =
        C (3 / 2 : ℝ) := by
      rw [← C_mul, ← C_mul, ← C_mul, ← C_add]; norm_num
    linear_combination (X ^ 3) * c1 - X * c2
  rw [hl, hr] at hscale
  exact hscale

end LegendreRecurrences

/-! ### Parity and low-order boundary evaluations of $P_n^{(k)}$ -/

section ParityAndLowOrderEndpoints

/-- Reflection parity of the `k`-th derivative of `legendre n`:
`P_n^{(k)}(-x) = (-1)^{n + k} P_n^{(k)}(x)`. -/
theorem iterate_derivative_legendre_eval_neg (n k : ℕ) (x : ℝ) :
    ((derivative^[k]) (legendre n)).eval (-x) =
      (-1 : ℝ) ^ (n + k) * ((derivative^[k]) (legendre n)).eval x := by
  simpa [eval_comp] using congr_arg (eval x) (iterate_derivative_legendre_comp_neg n k)

/-- Left-endpoint evaluation of `P_n^{(k)}` in terms of the right-endpoint value:
`P_n^{(k)}(-1) = (-1)^{n + k} P_n^{(k)}(1)`. -/
theorem iterate_derivative_legendre_eval_neg_one (n k : ℕ) :
    ((derivative^[k]) (legendre n)).eval (-1) =
      (-1 : ℝ) ^ (n + k) * ((derivative^[k]) (legendre n)).eval 1 :=
  iterate_derivative_legendre_eval_neg n k 1

/-- First-derivative boundary evaluation `P_n'(1) = n (n + 1) / 2`. -/
theorem derivative_legendre_eval_one (n : ℕ) :
    (derivative (legendre n)).eval 1 = (n : ℝ) * (n + 1) / 2 := by
  have hode := congr_arg (eval (1 : ℝ)) (legendre_ode n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
    legendre_eval_one] at hode
  linarith

/-- Second-derivative boundary evaluation `P_n''(1) = (n - 1) n (n + 1) (n + 2) / 8`. -/
theorem iterate_derivative_legendre_eval_one_two (n : ℕ) :
    ((derivative^[2]) (legendre n)).eval 1 =
      ((n : ℝ) - 1) * n * (n + 1) * (n + 2) / 8 := by
  have hode := iterate_derivative_legendre_eval_ode n 1 1
  simp only [Function.iterate_one, one_pow, sub_self, zero_mul, Nat.cast_one,
    derivative_legendre_eval_one] at hode
  linarith

/-- Higher derivatives beyond the degree vanish at `x = 1`: `P_n^{(k)}(1) = 0` for `n < k`. -/
theorem iterate_derivative_legendre_eval_one_of_gt {n k : ℕ} (hk : n < k) :
    ((derivative^[k]) (legendre n)).eval 1 = 0 := by
  rw [iterate_derivative_eq_zero (by rwa [natDegree_legendre]), eval_zero]

end ParityAndLowOrderEndpoints

/-! ### Parity vanishing, Legendre re-expansion vanishing, and integration by parts -/

section IntegrationByParts

private lemma eval_sum_C_mul_local {n : ℕ} (c : ℕ → ℝ) (q : ℕ → ℝ[X]) (t : ℝ) :
    (∑ k ∈ Finset.range n, C (c k) * q k).eval t = ∑ k ∈ Finset.range n, c k * (q k).eval t := by
  simpa only [coe_evalRingHom, eval_mul, eval_C] using
    map_sum (evalRingHom t) (fun k ↦ C (c k) * q k) (Finset.range n)

private lemma natDegree_iterate_derivative_le_local (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] p).natDegree ≤ p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans ((Nat.sub_le_sub_right ih 1).trans_eq (by omega))

private lemma degree_lt_of_natDegree_lt_local {p : ℝ[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  rcases h with rfl | h <;> [simp; (by_cases hp0 : p = 0 <;> [simp [hp0];
    rwa [degree_eq_natDegree hp0, Nat.cast_lt]])]

/-- Parity vanishing on `[-1, 1]`: whenever `n + m + q + k` is odd, the integrand
`x ↦ P_n^{(q)}(x) P_m^{(k)}(x)` is odd and its integral over `[-1, 1]` vanishes. -/
theorem integral_iterDeriv_legendre_mul_eq_zero_of_odd {n m q k : ℕ}
    (hodd : Odd (n + m + q + k)) :
    ∫ x in (-1 : ℝ)..1,
      ((derivative^[q]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x = 0 := by
  let f : ℝ → ℝ := fun x ↦
    ((derivative^[q]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x
  have hf_neg : ∀ x : ℝ, f (-x) = -f x := fun x ↦ by
    dsimp only [f]
    rw [iterate_derivative_legendre_eval_neg, iterate_derivative_legendre_eval_neg]
    have hpow : (-1 : ℝ) ^ (n + q) * (-1 : ℝ) ^ (m + k) = -1 := by
      rw [← pow_add, show n + q + (m + k) = n + m + q + k by omega]
      exact hodd.neg_one_pow
    linear_combination (((derivative^[q]) (legendre n)).eval x *
      ((derivative^[k]) (legendre m)).eval x) * hpow
  have hcomp := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, hf_neg, intervalIntegral.integral_neg] at hcomp
  change ∫ x in (-1 : ℝ)..1, f x = 0
  linarith

/-- Legendre re-expansion vanishing on `[-1, 1]`: for any `k : ℕ`, when
`(m : ℤ) - (k - 1) ≤ n` (equivalently `m < k` or `m - k + 1 ≤ n`), expanding `P_m^{(k)}` in
Legendre polynomials of degree `< n` gives `∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx = 0`. -/
theorem integral_legendre_mul_iterDeriv_eq_zero_of_le {n m k : ℕ}
    (hdeg : (m : ℤ) - ((k : ℤ) - 1) ≤ (n : ℤ)) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x = 0 := by
  by_cases hmk : m < k
  · rw [iterate_derivative_eq_zero (by rwa [natDegree_legendre])]
    simp
  · have hlt : ((derivative^[k]) (legendre m)).degree < (n : WithBot ℕ) := by
      refine degree_lt_of_natDegree_lt_local (Or.inr ?_)
      have hd := (natDegree_iterate_derivative_le_local (legendre m) k).trans_eq
        (by rw [natDegree_legendre])
      omega
    obtain ⟨c, hc⟩ := exists_eq_sum_legendre hlt
    have hfun : (fun x ↦ (legendre n).eval x *
          (∑ j ∈ Finset.range n, C (c j) * legendre j).eval x) =
        fun x ↦ ∑ j ∈ Finset.range n, c j * ((legendre n).eval x * (legendre j).eval x) := by
      ext x
      rw [eval_sum_C_mul_local, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc, hfun,
      intervalIntegral.integral_finsetSum (f := fun j x ↦
        c j * ((legendre n).eval x * (legendre j).eval x)) fun j _ ↦
          (Continuous.mul continuous_const ((legendre n).continuous.mul
            (legendre j).continuous)).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj
      simp [show n ≠ j by omega]

/-- Single-step integration by parts on `[-1, 1]`:
`∫_{-1}^1 P_n^{(q+1)}(x) P_m^{(k)}(x) dx = [1 - (-1)^{n + m + q + k}] P_n^{(q)}(1) P_m^{(k)}(1) -
  ∫_{-1}^1 P_n^{(q)}(x) P_m^{(k+1)}(x) dx`. -/
theorem integral_iterDeriv_legendre_step_ibp (n m q k : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[q + 1]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x =
      (1 - (-1 : ℝ) ^ (n + m + q + k)) *
        ((derivative^[q]) (legendre n)).eval 1 * ((derivative^[k]) (legendre m)).eval 1 -
      ∫ x in (-1 : ℝ)..1,
        ((derivative^[q]) (legendre n)).eval x * ((derivative^[k + 1]) (legendre m)).eval x := by
  let u : ℝ → ℝ := fun x ↦ ((derivative^[q]) (legendre n)).eval x
  let u' : ℝ → ℝ := fun x ↦ ((derivative^[q + 1]) (legendre n)).eval x
  let v : ℝ → ℝ := fun x ↦ ((derivative^[k]) (legendre m)).eval x
  let v' : ℝ → ℝ := fun x ↦ ((derivative^[k + 1]) (legendre m)).eval x
  have hu : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
    dsimp only [u, u']
    rw [Function.iterate_succ_apply' derivative q]
    exact ((derivative^[q]) (legendre n)).hasDerivAt x
  have hv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
    dsimp only [v, v']
    rw [Function.iterate_succ_apply' derivative k]
    exact ((derivative^[k]) (legendre m)).hasDerivAt x
  have hu' : IntervalIntegrable u' volume (-1) 1 :=
    ((derivative^[q + 1]) (legendre n)).continuous.intervalIntegrable (-1) 1
  have hv' : IntervalIntegrable v' volume (-1) 1 :=
    ((derivative^[k + 1]) (legendre m)).continuous.intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbnd : u 1 * v 1 - u (-1) * v (-1) =
      (1 - (-1 : ℝ) ^ (n + m + q + k)) * u 1 * v 1 := by
    dsimp only [u, v]
    rw [iterate_derivative_legendre_eval_neg_one n q,
      iterate_derivative_legendre_eval_neg_one m k,
      show (-1 : ℝ) ^ (n + q) * ((derivative^[q]) (legendre n)).eval 1 *
        ((-1 : ℝ) ^ (m + k) * ((derivative^[k]) (legendre m)).eval 1) =
        ((-1 : ℝ) ^ (n + q) * (-1 : ℝ) ^ (m + k)) *
          ((derivative^[q]) (legendre n)).eval 1 * ((derivative^[k]) (legendre m)).eval 1 by ring,
      ← pow_add, show n + q + (m + k) = n + m + q + k by omega]
    ring
  change ∫ x in (-1 : ℝ)..1, u' x * v x =
    (1 - (-1 : ℝ) ^ (n + m + q + k)) * u 1 * v 1 - ∫ x in (-1 : ℝ)..1, u x * v' x
  linarith [hibp, hbnd]

/-- `q`-fold integration by parts shifting all `q` derivatives from `P_n` onto `P_m`:
`∫_{-1}^1 P_n^{(q)}(x) P_m^{(k)}(x) dx = [1 - (-1)^{n + m + q + k - 1}]
  ∑_{j=1}^q (-1)^{j - 1} P_n^{(q - j)}(1) P_m^{(k + j - 1)}(1) +
  (-1)^q ∫_{-1}^1 P_n(x) P_m^{(k + q)}(x) dx`. -/
theorem integral_iterDeriv_legendre_iter_ibp (n m q k : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[q]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x =
      (1 - (-1 : ℝ) ^ (n + m + q + k - 1)) *
        ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
          ((derivative^[q - j]) (legendre n)).eval 1 *
          ((derivative^[k + j - 1]) (legendre m)).eval 1 +
      (-1 : ℝ) ^ q *
        ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[k + q]) (legendre m)).eval x := by
  induction q generalizing k with
  | zero => simp
  | succ q ih =>
    rw [integral_iterDeriv_legendre_step_ibp n m q k, ih (k + 1)]
    have hsum : ∑ j ∈ Finset.Icc 1 (q + 1), (-1 : ℝ) ^ (j - 1) *
          ((derivative^[q + 1 - j]) (legendre n)).eval 1 *
          ((derivative^[k + j - 1]) (legendre m)).eval 1 =
        ((derivative^[q]) (legendre n)).eval 1 * ((derivative^[k]) (legendre m)).eval 1 -
        ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
          ((derivative^[q - j]) (legendre n)).eval 1 *
          ((derivative^[k + 1 + j - 1]) (legendre m)).eval 1 := by
      have hIcc : Finset.Icc 1 (q + 1) =
          insert 1 ((Finset.Icc 1 q).map ⟨(· + 1), add_left_injective 1⟩) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        rcases j with _ | j
        · omega
        · simp only [add_left_inj, exists_eq_right]
          omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_map]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel, Function.Embedding.coeFn_mk,
        Nat.add_sub_add_right]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      have hidx : k + (j + 1) - 1 = k + 1 + j - 1 := by omega
      rw [hpow, hidx]
      ring
    have hexp : n + m + (q + 1) + k - 1 = n + m + q + k := by omega
    have hexp2 : n + m + q + (k + 1) - 1 = n + m + q + k := by omega
    rw [hsum, hexp, hexp2, pow_succ (-1 : ℝ) q, show k + 1 + q = k + (q + 1) by omega]
    ring

/-- `k`-fold integration by parts shifting all `k` derivatives from `P_m` onto `P_n`:
`∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx = [1 - (-1)^{n + m + k - 1}]
  ∑_{j=1}^k (-1)^{j - 1} P_n^{(j - 1)}(1) P_m^{(k - j)}(1) +
  (-1)^k ∫_{-1}^1 P_n^{(k)}(x) P_m(x) dx`. -/
theorem integral_legendre_mul_iterDeriv_iter_ibp (n m k : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x =
      (1 - (-1 : ℝ) ^ (n + m + k - 1)) *
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
          ((derivative^[j - 1]) (legendre n)).eval 1 *
          ((derivative^[k - j]) (legendre m)).eval 1 +
      (-1 : ℝ) ^ k *
        ∫ x in (-1 : ℝ)..1, ((derivative^[k]) (legendre n)).eval x * (legendre m).eval x := by
  have h := integral_iterDeriv_legendre_iter_ibp m n k 0
  simp only [Function.iterate_zero_apply, zero_add, add_zero] at h
  have hcomm1 : ∫ x in (-1 : ℝ)..1,
      ((derivative^[k]) (legendre m)).eval x * (legendre n).eval x =
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x := by
    congr 1; ext x; ring
  have hcomm2 : ∫ x in (-1 : ℝ)..1,
      (legendre m).eval x * ((derivative^[k]) (legendre n)).eval x =
      ∫ x in (-1 : ℝ)..1, ((derivative^[k]) (legendre n)).eval x * (legendre m).eval x := by
    congr 1; ext x; ring
  rw [hcomm1, hcomm2, show m + n + k - 1 = n + m + k - 1 by omega] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end IntegrationByParts

end

end Papers.arxiv_2509_22904
