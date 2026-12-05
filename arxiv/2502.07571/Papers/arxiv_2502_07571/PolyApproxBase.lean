module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial

/-!
# Foundational Scalar Polynomial Approximations for QSVT

This module provides the foundational scalar polynomial approximation tools used by
`PolyApprox.lean`:

1. **Arcsine approximation (`arcsinPoly`, `arcsinPoly_approx`)**: odd polynomial of degree
   `2K + 1` bounded by `1` on `[-1, 1]` (GSLW Lemma 70).
2. **Binomial majority step (`binomialMajorityPoly`)**: algebraic Chernoff bounds on `[0, 1]`.
3. **Chebyshev truncation (`chebyshevTruncPoly`, `chebyshevTruncPoly_approx`)**: degree-`2D` even
   approximation to `(1 - x²)^k` with uniform error `≤ 2 exp(-D² / k)` on `[-1, 1]`.
4. **Threshold step polynomial (`stepPoly_exists`)**: even step polynomial separating `|x| ≤ 5/(9κ)`
   from `|x| ≥ 4/(5κ)` with degree `O(κ log(1/η))`.

## Main definitions

- `Papers.«arxiv-2502.07571».arcsinPoly`
- `Papers.«arxiv-2502.07571».binomialMajorityPoly`
- `Papers.«arxiv-2502.07571».chebyshevTruncPoly`

## Main results

- `Papers.«arxiv-2502.07571».arcsinPoly_approx`
- `Papers.«arxiv-2502.07571».chebyshevTruncPoly_approx`
- `Papers.«arxiv-2502.07571».stepPoly_exists`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Polynomial Finset

/-! ### Part 1: Elementary Analytic Inequalities -/

/-- Antitonicity on `[a, b]` from a nonpositive derivative on `(a, b)`. -/
theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    (fun t ht ↦
      (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Set.Ioo a b := by simpa [interior_Icc] using ht
      rw [(hderiv t ht').deriv]
      exact hnonpos t ht')

/-- Monotonicity on `[a, b]` from a nonnegative derivative on `(a, b)`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun t ht ↦
      (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Set.Ioo a b := by simpa [interior_Icc] using ht
      rw [(hderiv t ht').deriv]
      exact hnonneg t ht')

private theorem exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hbound := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) (n := 3)
    (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hbound
  simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add]
    at hbound
  have h1 := (abs_le.mp hbound).2
  have hcube : t ^ 3 ≤ t ^ 2 := by nlinarith
  have hdiv : |t| ^ 3 * (4 / (6 * 3 : ℝ)) ≤ t ^ 2 / 2 := by
    rw [abs_of_nonneg ht0]
    nlinarith
  nlinarith

private theorem cosh_le_exp_sq_div_two (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  wlog hu : 0 ≤ u generalizing u
  · have hneg := this (-u) (by linarith)
    simpa [add_comm, neg_sq] using hneg
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
  have hf_anti : AntitoneOn f (Set.Icc 0 u) := by
    have hsinh : ∀ t ≥ 0, Real.exp t - Real.exp (-t) ≤ t * (Real.exp t + Real.exp (-t)) := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
      have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
        refine monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦ s * (Real.exp s - Real.exp (-s)))
          (by fun_prop) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
        · have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
            have hc := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
            simpa [Function.comp_def] using hc
          have h2 := ((hasDerivAt_id s).mul ((Real.hasDerivAt_exp s).add h1)).sub
            ((Real.hasDerivAt_exp s).sub h1)
          have h2' : HasDerivAt g (1 * (Real.exp s + Real.exp (-s)) +
              s * (Real.exp s + -Real.exp (-s)) - (Real.exp s - -Real.exp (-s))) s := h2
          convert h2' using 1
          ring
        · have hge : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith [hs.1])
          exact mul_nonneg hs.1.le (sub_nonneg.mpr hge)
      have h0 : g 0 ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [g, zero_mul, neg_zero, sub_self] at h0
      linarith
    refine antitoneOn_of_hasDerivAt_nonpos
      (f' := fun t ↦ Real.exp (-(t ^ 2 / 2)) *
        ((Real.exp t - Real.exp (-t) - t * (Real.exp t + Real.exp (-t))) / 2))
      (by fun_prop) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have h1 : HasDerivAt (fun s ↦ -(s ^ 2 / 2)) (-t) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).neg
        convert this using 1; ring
      have h2 : HasDerivAt (fun s ↦ Real.exp (-(s ^ 2 / 2)))
          (Real.exp (-(t ^ 2 / 2)) * (-t)) t := (Real.hasDerivAt_exp _).comp t h1
      have h3 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using hc
      have h4 : HasDerivAt (fun s ↦ (Real.exp s + Real.exp (-s)) / 2)
          ((Real.exp t + -Real.exp (-t)) / 2) t :=
        ((Real.hasDerivAt_exp t).add h3).div_const 2
      convert h2.mul h4 using 1
      ring
    · have := hsinh t ht.1.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : f u ≤ f 0 := hf_anti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [f, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (u ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  linarith

/-- Elementary exponential upper bound `(1 - x)^k ≤ exp(-k x)` for `x ≤ 1`. -/
theorem one_sub_pow_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(k * x)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ k ≤ (Real.exp (-x)) ^ k :=
    pow_le_pow_left₀ (by linarith) h1 k
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_neg] using h2

/-- Bernoulli inequality `1 - k x ≤ (1 - x)^k` for `x ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    nlinarith [sq_nonneg x]

private theorem hasDerivAt_eval_poly (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x :=
  Polynomial.hasDerivAt p x

/-! ### Part 2: Arcsine Polynomial Approximation (GSLW Lemma 70) -/

/-- Recursive arcsine-derivative Taylor coefficient `a_k = C(2k, k) / 4^k`:
`a_0 = 1` and `a_{k+1} = ((2k + 1) / (2k + 2)) * a_k`. -/
def arcsinCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * arcsinCoeff k

private theorem arcsinCoeff_pos (k : ℕ) : 0 < arcsinCoeff k := by
  induction k with
  | zero => simp [arcsinCoeff]
  | succ k ih =>
    rw [arcsinCoeff]
    positivity

private theorem arcsinCoeff_le_one (k : ℕ) : arcsinCoeff k ≤ 1 := by
  induction k with
  | zero => simp [arcsinCoeff]
  | succ k ih =>
    rw [arcsinCoeff]
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by linarith)

/-- Truncated Maclaurin polynomial `Q_K(x) = ∑_{k=0}^K (arcsinCoeff k / (2k + 1)) x^(2k + 1)`
approximating `arcsin(x)` on `[-1, 1]`. -/
def arcsinRawPoly (K : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (K + 1), C (arcsinCoeff k / (2 * (k : ℝ) + 1)) * X ^ (2 * k + 1)

/-- Normalized odd arcsine polynomial `P_K(x) = (2 / π) Q_K(x)` bounded by `1` on `[-1, 1]` and
approximating `(2 / π) arcsin(x)` (GSLW Lemma 70). -/
def arcsinPoly (K : ℕ) : ℝ[X] :=
  C (2 / Real.pi) * arcsinRawPoly K

/-- Degree bound for `arcsinPoly K`. -/
theorem arcsinPoly_natDegree_le (K : ℕ) : (arcsinPoly K).natDegree ≤ 2 * K + 1 := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  have hk' := Finset.mem_range.mp hk
  have h1 : (C (arcsinCoeff k / (2 * (k : ℝ) + 1)) * X ^ (2 * k + 1)).natDegree ≤ 2 * k + 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  exact h1.trans (by omega)

/-- Odd parity of `arcsinPoly K`. -/
theorem arcsinPoly_odd (K : ℕ) :
    (arcsinPoly K).comp (-X) = (-1 : ℝ[X]) ^ (2 * K + 1) * arcsinPoly K := by
  have hodd_pow : (-1 : ℝ[X]) ^ (2 * K + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hodd_pow, neg_one_mul]
  simp only [arcsinPoly, arcsinRawPoly, mul_comp, C_comp, Polynomial.sum_comp, pow_comp, X_comp]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-X : ℝ[X]) ^ (2 * k + 1) = -(X ^ (2 * k + 1)) := by
    rw [neg_pow, show (-1 : ℝ[X]) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  rw [hneg, mul_neg]

private theorem arcsinRawPoly_deriv_eval (K : ℕ) (x : ℝ) :
    (arcsinRawPoly K).derivative.eval x =
      ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * x ^ (2 * k) := by
  have hderiv : (arcsinRawPoly K).derivative =
      ∑ k ∈ Finset.range (K + 1), C (arcsinCoeff k) * X ^ (2 * k) := by
    simp only [arcsinRawPoly, map_sum, derivative_C_mul_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    congr 2
    push_cast
    exact div_mul_cancel₀ _ hne
  rw [hderiv, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private theorem arcsin_deriv_tail (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) - ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * u ^ k ∧
      (1 - u) ^ (-(1 / 2 : ℝ)) - ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * u ^ k ≤
        ((2 * (K : ℝ) + 1) / (2 * (1 - u))) * u ^ (K + 1) := by
  have htele : ∀ t : ℝ,
      (1 - t) * (∑ k ∈ Finset.range K, arcsinCoeff (k + 1) * ((k : ℝ) + 1) * t ^ k) -
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), arcsinCoeff k * t ^ k) =
      -((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K := by
    intro t
    have hcoeff : ∀ k : ℕ, arcsinCoeff (k + 1) * ((k : ℝ) + 1) =
        ((2 * (k : ℝ) + 1) / 2) * arcsinCoeff k := by
      intro k
      rw [arcsinCoeff]
      have hne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
    induction K with
    | zero => simp [arcsinCoeff]
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
      have hcm := hcoeff m
      have hpow : t ^ (m + 1) = t * t ^ m := by rw [pow_succ']
      rw [hpow, mul_add]
      push_cast at ihm ⊢
      linear_combination ihm + t ^ m * hcm
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * t ^ k
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t) * S t
  have hS_deriv : ∀ t : ℝ, HasDerivAt S
      (∑ k ∈ Finset.range K, arcsinCoeff (k + 1) * ((k : ℝ) + 1) * t ^ k) t := by
    intro t
    have h1 : HasDerivAt S
        (∑ k ∈ Finset.range (K + 1), arcsinCoeff k * ((k : ℝ) * t ^ (k - 1))) t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (hasDerivAt_pow k t).const_mul (arcsinCoeff k)
    convert h1 using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt g
      (-((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K / Real.sqrt (1 - t)) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2, hu1]
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 - s))
        (-(1 / (2 * Real.sqrt (1 - t)))) t := by
      have h1 : HasDerivAt (fun s ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp t h1
      simpa [Function.comp_def, mul_neg, mul_one] using h2
    have hprod := hsqrt.mul (hS_deriv t)
    convert hprod using 1
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
    rw [hsq]
    have ht' := htele t
    dsimp only [S]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := by
    refine ContinuousOn.mul (by fun_prop) (by fun_prop)
  have hg_anti : AntitoneOn g (Set.Icc 0 u) :=
    antitoneOn_of_hasDerivAt_nonpos hg_cont hg_deriv fun t ht ↦ by
      have hpos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2, hu1])
      have ha := (arcsinCoeff_pos K).le
      have htK : 0 ≤ t ^ K := pow_nonneg ht.1.le K
      have hnum : -((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K ≤ 0 := by
        have : 0 ≤ ((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K := by positivity
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le
  have hg0 : g 0 = 1 := by
    simp only [g, S, sub_zero, Real.sqrt_one, one_mul]
    rw [Finset.sum_range_succ']
    simp [arcsinCoeff]
  have hgu_le1 : g u ≤ 1 := by
    rw [← hg0]; exact hg_anti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  -- Upper bound on `1 - g u` via auxiliary monotone function `g t + C * t^(K+1)`
  let M : ℝ := ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) / ((K : ℝ) + 1)
  have hgu_ge : 1 - ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * u ^ (K + 1) ≤ g u := by
    let F : ℝ → ℝ := fun t ↦ g t + ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * t ^ (K + 1)
    have hF_mono : MonotoneOn F (Set.Icc 0 u) := by
      refine monotoneOn_of_hasDerivAt_nonneg
        (f' := fun t ↦ -((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K / Real.sqrt (1 - t) +
          ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * (((K : ℝ) + 1) * t ^ K))
        (hg_cont.add (by fun_prop))
        (fun t ht ↦ (hg_deriv t ht).add
          (by simpa [Nat.cast_add] using (hasDerivAt_pow (K + 1) t).const_mul _))
        (fun t ht ↦ ?_)
      have hpos_u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
      have hpos_t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
      have hsqrt_le : Real.sqrt (1 - u) ≤ Real.sqrt (1 - t) :=
        Real.sqrt_le_sqrt (by linarith [ht.2])
      have h1 : arcsinCoeff K / Real.sqrt (1 - t) ≤ 1 / Real.sqrt (1 - u) :=
        div_le_div₀ zero_le_one (arcsinCoeff_le_one K) hpos_u hsqrt_le
      have h2 : ((2 * (K : ℝ) + 1) / 2) * (arcsinCoeff K / Real.sqrt (1 - t)) * t ^ K ≤
          ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * (((K : ℝ) + 1) * t ^ K) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
        have hbase : ((2 * (K : ℝ) + 1) / 2) * (arcsinCoeff K / Real.sqrt (1 - t)) ≤
            ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * ((K : ℝ) + 1) := by
          calc
            ((2 * (K : ℝ) + 1) / 2) * (arcsinCoeff K / Real.sqrt (1 - t))
                ≤ ((2 * (K : ℝ) + 1) / 2) * (1 / Real.sqrt (1 - u)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u)) := by ring
            _ ≤ ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * ((K : ℝ) + 1) :=
              le_mul_of_one_le_right (by positivity) hK1
        have := mul_le_mul_of_nonneg_right hbase (pow_nonneg ht.1.le K)
        linarith
      have hrew : -((2 * (K : ℝ) + 1) / 2) * arcsinCoeff K * t ^ K / Real.sqrt (1 - t) =
          -(((2 * (K : ℝ) + 1) / 2) * (arcsinCoeff K / Real.sqrt (1 - t)) * t ^ K) := by ring
      linarith
    have h0 : F 0 ≤ F u := hF_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [F, hg0, zero_pow (Nat.succ_ne_zero K), mul_zero, add_zero] at h0
    linarith
  have hpos_u : 0 < 1 - u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr hpos_u
  have hrpow : (1 - u) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - u))⁻¹ := by
    rw [Real.rpow_neg hpos_u.le, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hdiff : (Real.sqrt (1 - u))⁻¹ - S u = (1 - g u) / Real.sqrt (1 - u) := by
    simp only [g]
    field_simp [hsqrt_pos.ne']
  rw [hdiff]
  refine ⟨div_nonneg (by linarith) hsqrt_pos.le, ?_⟩
  rw [div_le_iff₀ hsqrt_pos]
  have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt hpos_u.le
  calc
    1 - g u ≤ ((2 * (K : ℝ) + 1) / (2 * Real.sqrt (1 - u))) * u ^ (K + 1) := by linarith
    _ = ((2 * (K : ℝ) + 1) / (2 * (1 - u))) * u ^ (K + 1) * Real.sqrt (1 - u) := by
      field_simp [hsqrt_pos.ne', hpos_u.ne']
      rw [hsq]

/-- `arcsinPoly K` is bounded in `[-1, 1]` on the entire interval `[-1, 1]`. -/
theorem arcsinPoly_abs_le_one (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(arcsinPoly K).eval x| ≤ 1 := by
  have hodd_eval : ∀ t : ℝ, (arcsinRawPoly K).eval (-t) = -(arcsinRawPoly K).eval t := by
    intro t
    simp only [arcsinRawPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  have hbound_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (arcsinRawPoly K).eval t ∧ (arcsinRawPoly K).eval t ≤ Real.arcsin t := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simp only [arcsinRawPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (div_nonneg (arcsinCoeff_pos k).le (by positivity)) (pow_nonneg ht.1 _)
    · let h : ℝ → ℝ := fun s ↦ Real.arcsin s - (arcsinRawPoly K).eval s
      have hh_mono : MonotoneOn h (Set.Icc 0 t) := by
        refine monotoneOn_of_hasDerivAt_nonneg
          (f' := fun s ↦ 1 / Real.sqrt (1 - s ^ 2) - (arcsinRawPoly K).derivative.eval s)
          (Real.continuous_arcsin.continuousOn.sub (arcsinRawPoly K).continuous.continuousOn)
          (fun s hs ↦ (Real.hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2, ht.2])).sub
            (hasDerivAt_eval_poly (arcsinRawPoly K) s))
          (fun s hs ↦ ?_)
        rw [arcsinRawPoly_deriv_eval]
        have hs2_lt : s ^ 2 < 1 := by nlinarith [hs.1, hs.2, ht.2]
        have htail := (arcsin_deriv_tail K (sq_nonneg s) hs2_lt).1
        have hrpow : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - s ^ 2) := by
          rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow, ← one_div]
        rw [hrpow] at htail
        have hsum_eq : ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * (s ^ 2) ^ k =
            ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * s ^ (2 * k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]
        linarith
      have h0 : h 0 ≤ h t := hh_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
      have hraw0 : (arcsinRawPoly K).eval 0 = 0 := by
        simp [arcsinRawPoly, eval_finsetSum]
      simp only [h, Real.arcsin_zero, hraw0, sub_self] at h0
      linarith
  have hraw_le : |(arcsinRawPoly K).eval x| ≤ Real.pi / 2 := by
    by_cases hx0 : 0 ≤ x
    · have hb := hbound_nonneg x ⟨hx0, hx.2⟩
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans (Real.arcsin_le_pi_div_two x)
    · have hxneg : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      have hb := hbound_nonneg (-x) hxneg
      rw [← abs_neg, ← hodd_eval x, abs_of_nonneg hb.1]
      exact hb.2.trans (Real.arcsin_le_pi_div_two (-x))
  simp only [arcsinPoly, eval_mul, eval_C, abs_mul]
  rw [abs_of_pos (div_pos two_pos Real.pi_pos)]
  calc
    2 / Real.pi * |(arcsinRawPoly K).eval x| ≤ 2 / Real.pi * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left hraw_le (div_nonneg zero_le_two Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_pos.ne']

/-- Pointwise approximation error of `arcsinPoly K` against `(2 / π) arcsin(x)` on `[-r, r]` for
any `r ∈ (0, 1)`. -/
theorem arcsinPoly_approx (K : ℕ) {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : |x| ≤ r) :
    |(arcsinPoly K).eval x - (2 / Real.pi) * Real.arcsin x| ≤
      (2 / Real.pi) * ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3) := by
  have hraw : ∀ t : ℝ, 0 ≤ t → t ≤ r →
      0 ≤ Real.arcsin t - (arcsinRawPoly K).eval t ∧
        Real.arcsin t - (arcsinRawPoly K).eval t ≤
          ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2) * t := by
    intro t ht0 htr
    let h : ℝ → ℝ := fun s ↦ Real.arcsin s - (arcsinRawPoly K).eval s
    let C : ℝ := ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2)
    have hderiv_bnd : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        0 ≤ 1 / Real.sqrt (1 - s ^ 2) - (arcsinRawPoly K).derivative.eval s ∧
          1 / Real.sqrt (1 - s ^ 2) - (arcsinRawPoly K).derivative.eval s ≤ C := by
      intro s hs
      rw [arcsinRawPoly_deriv_eval]
      have hs_lt : s ^ 2 < 1 := by nlinarith [hs.1, hs.2, htr, hr1]
      have htail := arcsin_deriv_tail K (sq_nonneg s) hs_lt
      have hrpow : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - s ^ 2) := by
        rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow, ← one_div]
      rw [hrpow] at htail
      have hsum_eq : ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * (s ^ 2) ^ k =
          ∑ k ∈ Finset.range (K + 1), arcsinCoeff k * s ^ (2 * k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]
      rw [hsum_eq] at htail
      refine ⟨htail.1, htail.2.trans ?_⟩
      have h1r : 0 < 1 - r ^ 2 := by nlinarith
      have h1s : 1 - r ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2, htr]
      have hdiv : (2 * (K : ℝ) + 1) / (2 * (1 - s ^ 2)) ≤ (2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hpow : (s ^ 2) ^ (K + 1) ≤ r ^ (2 * K + 2) := by
        rw [← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
        exact pow_le_pow_left₀ hs.1.le (hs.2.le.trans htr) _
      exact mul_le_mul hdiv hpow (by positivity) (by positivity)
    have hraw0 : (arcsinRawPoly K).eval 0 = 0 := by simp [arcsinRawPoly, eval_finsetSum]
    have hh0 : h 0 = 0 := by simp [h, hraw0]
    have hcont : ContinuousOn h (Set.Icc 0 t) :=
      Real.continuous_arcsin.continuousOn.sub (arcsinRawPoly K).continuous.continuousOn
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt h (1 / Real.sqrt (1 - s ^ 2) - (arcsinRawPoly K).derivative.eval s) s :=
      fun s hs ↦ (Real.hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2, htr, hr1])).sub
        (hasDerivAt_eval_poly (arcsinRawPoly K) s)
    have hmono := monotoneOn_of_hasDerivAt_nonneg hcont hderiv fun s hs ↦ (hderiv_bnd s hs).1
    have hanti := antitoneOn_of_hasDerivAt_nonpos
      (f := fun s ↦ h s - C * s)
      (f' := fun s ↦ (1 / Real.sqrt (1 - s ^ 2) - (arcsinRawPoly K).derivative.eval s) - C)
      (hcont.sub (by fun_prop))
      (fun s hs ↦ (hderiv s hs).sub (by simpa using (hasDerivAt_id s).const_mul C))
      (fun s hs ↦ by linarith [(hderiv_bnd s hs).2])
    have h1 : h 0 ≤ h t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have h2 : h t - C * t ≤ h 0 - C * 0 := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    simp only [hh0, mul_zero, sub_self] at h1 h2
    exact ⟨h1, by linarith⟩
  have hodd_raw : (arcsinRawPoly K).eval (-x) = -(arcsinRawPoly K).eval x := by
    simp only [arcsinRawPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  have hraw_abs : |(arcsinRawPoly K).eval x - Real.arcsin x| ≤
      ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3) := by
    have hpow3 : r ^ (2 * K + 2) * r = r ^ (2 * K + 3) := by rw [← pow_succ]
    by_cases hx0 : 0 ≤ x
    · have hxr : x ≤ r := by rwa [abs_of_nonneg hx0] at hx
      have hb := hraw x hx0 hxr
      rw [abs_sub_comm, abs_of_nonneg hb.1]
      calc
        Real.arcsin x - (arcsinRawPoly K).eval x
            ≤ ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2) * x := hb.2
        _ ≤ ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2) * r :=
          mul_le_mul_of_nonneg_left hxr (mul_nonneg
            (div_nonneg (by positivity) (by nlinarith)) (pow_nonneg hr0 _))
        _ = ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3) := by
          rw [mul_assoc, hpow3]
    · have hxr : -x ≤ r := by rw [abs_of_neg (not_le.mp hx0)] at hx; exact hx
      have hb := hraw (-x) (by linarith) hxr
      have heq : (arcsinRawPoly K).eval x - Real.arcsin x =
          Real.arcsin (-x) - (arcsinRawPoly K).eval (-x) := by
        rw [Real.arcsin_neg, hodd_raw]; ring
      rw [heq, abs_of_nonneg hb.1]
      calc
        Real.arcsin (-x) - (arcsinRawPoly K).eval (-x)
            ≤ ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2) * (-x) := hb.2
        _ ≤ ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 2) * r :=
          mul_le_mul_of_nonneg_left hxr (mul_nonneg
            (div_nonneg (by positivity) (by nlinarith)) (pow_nonneg hr0 _))
        _ = ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3) := by
          rw [mul_assoc, hpow3]
  have hfac : (arcsinPoly K).eval x - (2 / Real.pi) * Real.arcsin x =
      (2 / Real.pi) * ((arcsinRawPoly K).eval x - Real.arcsin x) := by
    simp only [arcsinPoly, eval_mul, eval_C]; ring
  rw [hfac, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  calc
    2 / Real.pi * |(arcsinRawPoly K).eval x - Real.arcsin x|
        ≤ 2 / Real.pi * (((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3)) :=
      mul_le_mul_of_nonneg_left hraw_abs (div_nonneg zero_le_two Real.pi_pos.le)
    _ = (2 / Real.pi) * ((2 * (K : ℝ) + 1) / (2 * (1 - r ^ 2))) * r ^ (2 * K + 3) := by ring

/-! ### Part 3: Binomial Majority Step and Chebyshev Truncation of `(1 - x²)^k` -/

/-- Binomial majority polynomial `B_{r, k₀}(u) = ∑_{j = k₀}^r C(r, j) u^j (1 - u)^(r - j)`. -/
def binomialMajorityPoly (r k₀ : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc k₀ r, C ((Nat.choose r j : ℕ) : ℝ) * X ^ j * (1 - X) ^ (r - j)

/-- Degree bound for `binomialMajorityPoly r k₀`. -/
theorem binomialMajorityPoly_natDegree_le (r k₀ : ℕ) :
    (binomialMajorityPoly r k₀).natDegree ≤ r := by
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
  have h1 : (C ((Nat.choose r j : ℕ) : ℝ) * X ^ j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans (by simp)
  have h2 : ((1 - X : ℝ[X]) ^ (r - j)).natDegree ≤ r - j := by
    refine (natDegree_pow_le).trans ?_
    have hlin : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
  exact (natDegree_mul_le).trans (by omega)

/-- On `[0, 1]`, `binomialMajorityPoly r k₀` takes values in `[0, 1]`. -/
theorem binomialMajorityPoly_mem_Icc (r k₀ : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (binomialMajorityPoly r k₀).eval u ∧ (binomialMajorityPoly r k₀).eval u ≤ 1 := by
  have hev : (binomialMajorityPoly r k₀).eval u =
      ∑ j ∈ Finset.Icc k₀ r, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := by
    simp only [binomialMajorityPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
      eval_one, eval_X]
  rw [hev]
  have hterm_nn : ∀ j : ℕ, 0 ≤ (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 j))
      (pow_nonneg (by linarith [hu.2]) _)
  refine ⟨Finset.sum_nonneg fun j _ ↦ hterm_nn j, ?_⟩
  have hsub : Finset.Icc k₀ r ⊆ Finset.range (r + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  calc
    ∑ j ∈ Finset.Icc k₀ r, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hterm_nn j
    _ = (u + (1 - u)) ^ r := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 1 := by ring

/-- Upper tail Chernoff bound for `binomialMajorityPoly r k₀` when `u ≤ p` and `p * r ≤ k₀`. -/
theorem binomialMajorityPoly_le_exp {r k₀ : ℕ} {u p : ℝ} (hu0 : 0 ≤ u) (hup : u ≤ p) (hp1 : p ≤ 1)
    (hk₀ : p * (r : ℝ) ≤ (k₀ : ℝ)) :
    (binomialMajorityPoly r k₀).eval u ≤ Real.exp (-((r : ℝ) * (p - u) ^ 2 / 4)) := by
  have hev : (binomialMajorityPoly r k₀).eval u =
      ∑ j ∈ Finset.Icc k₀ r, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := by
    simp only [binomialMajorityPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
      eval_one, eval_X]
  rw [hev]
  let t : ℝ := (p - u) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hterm_nn : ∀ j : ℕ, 0 ≤ (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 j)) (pow_nonneg (by linarith) _)
  have h1 : ∑ j ∈ Finset.Icc k₀ r, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) ≤
      Real.exp (-(t * (k₀ : ℝ))) *
        ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (u * Real.exp t) ^ j *
          (1 - u) ^ (r - j) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Icc k₀ r ⊆ Finset.range (r + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
        have : 0 ≤ u * Real.exp t := mul_nonneg hu0 (Real.exp_pos t).le
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg this j))
            (pow_nonneg (by linarith) _)))
    have hjk : (k₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hge1 : 1 ≤ Real.exp (-(t * (k₀ : ℝ))) * (Real.exp t) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc
      (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)
          ≤ (Real.exp (-(t * (k₀ : ℝ))) * (Real.exp t) ^ j) *
              ((Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)) :=
        le_mul_of_one_le_left (hterm_nn j) hge1
      _ = Real.exp (-(t * (k₀ : ℝ))) *
            ((Nat.choose r j : ℝ) * (u * Real.exp t) ^ j * (1 - u) ^ (r - j)) := by
        rw [mul_pow]; ring
  have hmgf : ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (u * Real.exp t) ^ j *
      (1 - u) ^ (r - j) = (1 + u * (Real.exp t - 1)) ^ r := by
    rw [show 1 + u * (Real.exp t - 1) = u * Real.exp t + (1 - u) by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmgf] at h1
  have hbase : 1 + u * (Real.exp t - 1) ≤ Real.exp (u * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (u * (Real.exp t - 1))]
  have hpow : (1 + u * (Real.exp t - 1)) ^ r ≤ Real.exp ((r : ℝ) * (u * (Real.exp t - 1))) := by
    have hnn : 0 ≤ 1 + u * (Real.exp t - 1) := by
      have : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      nlinarith
    exact (pow_le_pow_left₀ hnn hbase r).trans (by rw [← Real.exp_nat_mul])
  calc
    ∑ j ∈ Finset.Icc k₀ r, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)
        ≤ Real.exp (-(t * (k₀ : ℝ))) * Real.exp ((r : ℝ) * (u * (Real.exp t - 1))) :=
      h1.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
    _ = Real.exp ((r : ℝ) * (u * (Real.exp t - 1)) - t * (k₀ : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-((r : ℝ) * (p - u) ^ 2 / 4)) := by
      apply Real.exp_le_exp.mpr
      have hexp := exp_le_one_add_add_sq ht0 ht1
      have hquad : u * (Real.exp t - 1) - t * p ≤ -((p - u) ^ 2 / 4) := by
        have h1' : u * (Real.exp t - 1) ≤ u * (t + t ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hu0
        have h2' : u * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        dsimp only [t] at h1' h2' ⊢
        nlinarith
      have hkr : -(t * (k₀ : ℝ)) ≤ -(t * (p * (r : ℝ))) := by nlinarith
      nlinarith

/-- Lower tail Chernoff bound for `binomialMajorityPoly r k₀` when `q ≤ u` and `k₀ ≤ q * r + 1`. -/
theorem one_sub_binomialMajorityPoly_le_exp {r k₀ : ℕ} {u q : ℝ} (hq0 : 0 ≤ q) (hqu : q ≤ u)
    (hu1 : u ≤ 1) (hk₀ : (k₀ : ℝ) ≤ q * (r : ℝ) + 1) (hk_le : k₀ ≤ r + 1) :
    1 - (binomialMajorityPoly r k₀).eval u ≤ Real.exp (-((r : ℝ) * (u - q) ^ 2 / 4)) := by
  have hcomp : 1 - (binomialMajorityPoly r k₀).eval u =
      (binomialMajorityPoly r (r + 1 - k₀)).eval (1 - u) := by
    have hfull : (1 : ℝ) =
        ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := by
      have h1 : (u + (1 - u)) ^ r = 1 := by ring
      conv_lhs => rw [← h1, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit : ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) =
        (∑ j ∈ Finset.range (min k₀ (r + 1)),
            (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j)) +
          (binomialMajorityPoly r k₀).eval u := by
      simp only [binomialMajorityPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
        eval_one, eval_X]
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
        omega
    have hdiff : 1 - (binomialMajorityPoly r k₀).eval u =
        ∑ j ∈ Finset.range k₀, (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := by
      have hmin : min k₀ (r + 1) = k₀ := min_eq_left hk_le
      rw [hmin] at hsplit
      linarith
    rw [hdiff]
    simp only [binomialMajorityPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
      eval_one, eval_X, sub_sub_cancel]
    refine Finset.sum_nbij' (fun j ↦ r - j) (fun m ↦ r - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le r j⟩
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      omega
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hjr : j ≤ r := by omega
      rw [Nat.choose_symm hjr, Nat.sub_sub_self hjr]
      ring
  rw [hcomp]
  have h1 := binomialMajorityPoly_le_exp (r := r) (k₀ := r + 1 - k₀) (u := 1 - u) (p := 1 - q)
    (by linarith) (by linarith) (by linarith) (by
      have hcast : ((r + 1 - k₀ : ℕ) : ℝ) = (r : ℝ) + 1 - (k₀ : ℝ) := by
        rw [Nat.cast_sub hk_le]; push_cast; ring
      linarith)
  simpa [show (1 - q) - (1 - u) = u - q by ring] using h1

/-- Degree-`2D` even Chebyshev truncation of `(1 - X²)^k` on `[-1, 1]`:
`q_{k, D}(X) = 4^(-k) ∑_{j ≤ 2k, |j - k| ≤ D} (-1)^(k + j) C(2k, j) T_{2(j - k)}(X)`. -/
def chebyshevTruncPoly (k D : ℕ) : ℝ[X] :=
  C ((4 : ℝ)⁻¹ ^ k) *
    ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j : ℕ ↦ ((j : ℤ) - (k : ℤ)).natAbs ≤ D),
      C ((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ)) *
        Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))

/-- `chebyshevTruncPoly k D` has degree at most `2 * D`. -/
theorem chebyshevTruncPoly_natDegree_le (k D : ℕ) :
    (chebyshevTruncPoly k D).natDegree ≤ 2 * D := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  have hjD : ((j : ℤ) - (k : ℤ)).natAbs ≤ D := (Finset.mem_filter.mp hj).2
  have hdegT : (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).natDegree =
      (2 * ((j : ℤ) - (k : ℤ))).natAbs := Polynomial.Chebyshev.natDegree_T ℝ _
  have h1 : (C ((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ)) *
      Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).natDegree ≤
      (2 * ((j : ℤ) - (k : ℤ))).natAbs :=
    (natDegree_C_mul_le _ _).trans (by rw [hdegT])
  have h2 : (2 * ((j : ℤ) - (k : ℤ))).natAbs ≤ 2 * D := by
    rw [Int.natAbs_mul]; change 2 * ((j : ℤ) - (k : ℤ)).natAbs ≤ 2 * D; omega
  exact h1.trans h2

/-- `chebyshevTruncPoly k D` is an even polynomial (`q(-X) = q(X)`). -/
theorem chebyshevTruncPoly_even (k D : ℕ) :
    (chebyshevTruncPoly k D).comp (-X) = chebyshevTruncPoly k D := by
  have hTeven : ∀ m : ℤ, (Polynomial.Chebyshev.T ℝ (2 * m)).comp (-X) =
      Polynomial.Chebyshev.T ℝ (2 * m) := by
    intro m
    rw [mul_comm (2 : ℤ) m, Polynomial.Chebyshev.T_mul, Polynomial.comp_assoc,
      Polynomial.Chebyshev.T_two]
    simp [sub_comp, mul_comp, pow_comp]
  simp only [chebyshevTruncPoly, mul_comp, C_comp, Polynomial.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hTeven]

/-- Uniform approximation error of `chebyshevTruncPoly k D` to `(1 - x²)^k` on `[-1, 1]`
(Sachdeva–Vishnoi / GSLW Lemma 64): `|(1 - x²)^k - q_{k, D}(x)| ≤ 2 exp(-D² / k)` for `k ≥ 1`. -/
theorem chebyshevTruncPoly_approx {k D : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 - x ^ 2) ^ k - (chebyshevTruncPoly k D).eval x| ≤
      2 * Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) := by
  let θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hfull : (1 - x ^ 2) ^ k = (4 : ℝ)⁻¹ ^ k *
      ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) *
          (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).eval x := by
    let z : ℂ := Complex.exp (Complex.I * θ)
    have hsin : (z - Complex.exp (-(Complex.I * θ))) = 2 * Complex.I * (Real.sin θ : ℂ) := by
      have h1 : Complex.exp (Complex.I * θ) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h2 : Complex.exp (-(Complex.I * θ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [show z = Complex.exp (Complex.I * θ) from rfl, h1, h2]; ring
    have hpow_c : (((1 - x ^ 2) ^ k : ℝ) : ℂ) =
        ((4 : ℝ)⁻¹ ^ k : ℂ) *
          ((-1 : ℂ) ^ k * (z + (-Complex.exp (-(Complex.I * θ)))) ^ (2 * k)) := by
      have h1x : 1 - x ^ 2 = Real.sin θ ^ 2 := by
        rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1x,
        show z + -Complex.exp (-(Complex.I * θ)) = z - Complex.exp (-(Complex.I * θ)) by ring,
        hsin, pow_mul, mul_pow, mul_pow, mul_pow, Complex.I_sq]
      push_cast
      have h4 : ((4 : ℂ)⁻¹ * (-1 * (2 ^ 2 * -1))) = 1 := by norm_num
      calc
        (Complex.sin (θ : ℂ) ^ 2) ^ k
            = ((4 : ℂ)⁻¹ * (-1 * (2 ^ 2 * -1))) ^ k * (Complex.sin (θ : ℂ) ^ 2) ^ k := by
          rw [h4, one_pow, one_mul]
        _ = (4 : ℂ)⁻¹ ^ k *
              ((-1 : ℂ) ^ k * ((2 ^ 2 * -1) ^ k * (Complex.sin (θ : ℂ) ^ 2) ^ k)) := by
          rw [mul_pow, mul_pow]; ring
    have hexpand : (-1 : ℂ) ^ k * (z + (-Complex.exp (-(Complex.I * θ)))) ^ (2 * k) =
        ∑ j ∈ Finset.range (2 * k + 1),
          ((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * θ)) := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hz_pow : z ^ j = Complex.exp (Complex.I * (j : ℝ) * θ) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hneg_pow : (-Complex.exp (-(Complex.I * θ))) ^ (2 * k - j) =
          (-1 : ℂ) ^ (2 * k - j) *
            Complex.exp (-(Complex.I * ((2 * k - j : ℕ) : ℝ) * θ)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have hexp_comb : Complex.exp (Complex.I * (j : ℝ) * θ) *
          Complex.exp (-(Complex.I * ((2 * k - j : ℕ) : ℝ) * θ)) =
          Complex.exp (Complex.I * (((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * θ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hcast : ((2 * k - j : ℕ) : ℝ) = 2 * (k : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hj']; push_cast; ring
        rw [hcast]
        push_cast
        ring
      have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * k - j) = ((-1 : ℝ) ^ (k + j) : ℂ) := by
        rw [← pow_add]
        have hpar : (k + (2 * k - j)) + 2 * j = (k + j) + 2 * k := by omega
        have h1 : (-1 : ℂ) ^ (k + (2 * k - j)) * (-1 : ℂ) ^ (2 * j) =
            (-1 : ℂ) ^ (k + j) * (-1 : ℂ) ^ (2 * k) := by
          rw [← pow_add, ← pow_add, hpar]
        have hj2 : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
        have hk2 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
        rw [hj2, hk2, mul_one, mul_one] at h1
        push_cast; exact h1
      rw [hneg_pow, hz_pow]
      calc
        (-1 : ℂ) ^ k * (Complex.exp (Complex.I * (j : ℝ) * θ) * ((-1 : ℂ) ^ (2 * k - j) *
            Complex.exp (-(Complex.I * ((2 * k - j : ℕ) : ℝ) * θ))) * ↑(Nat.choose (2 * k) j))
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * k - j)) * ↑(Nat.choose (2 * k) j) *
                (Complex.exp (Complex.I * (j : ℝ) * θ) *
                  Complex.exp (-(Complex.I * ((2 * k - j : ℕ) : ℝ) * θ))) := by ring
        _ = ((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * θ)) := by
          rw [hsign, hexp_comb]; push_cast; ring
    have hre := congrArg Complex.re (hpow_c.trans (by rw [hexpand]))
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hcast4 : ((4 : ℝ)⁻¹ ^ k : ℂ) = (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast4, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcastc : ((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) : ℂ) =
        (((-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcastc, Complex.re_ofReal_mul]
    congr 1
    rw [← hcos, Polynomial.Chebyshev.T_real_cos]
    have harg : ((((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) : ℂ) * (θ : ℂ)) =
        ((((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * θ : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_comm Complex.I, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
  -- Subtract the kept terms (`|j - k| ≤ D`) to isolate the tail (`|j - k| > D`)
  have hdiff : (1 - x ^ 2) ^ k - (chebyshevTruncPoly k D).eval x = (4 : ℝ)⁻¹ ^ k *
      ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
        (-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) *
          (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).eval x := by
    rw [hfull]
    simp only [chebyshevTruncPoly, eval_mul, eval_C, eval_finsetSum]
    rw [← mul_sub]
    congr 1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1))
      (fun j : ℕ ↦ ((j : ℤ) - (k : ℤ)).natAbs ≤ D)
      (fun j : ℕ ↦ (-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).eval x)).symm
    linarith
  rw [hdiff, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)]
  have htri : |∑ j ∈ (Finset.range (2 * k + 1)).filter
        (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
      (-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).eval x| ≤
      ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
        (Nat.choose (2 * k) j : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), ← hcos, Polynomial.Chebyshev.T_real_cos]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
  -- Split tail into `j > k + D` and `j < k - D`, bound each by `4^k * exp(-D^2 / k)` via Chernoff
  let t : ℝ := 2 * (D : ℝ) / (k : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hmgf_pos : ∑ j ∈ Finset.range (2 * k + 1),
      (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((j : ℝ) - k)) ≤
      (4 : ℝ) ^ k * Real.exp ((k : ℝ) * t ^ 2 / 4) := by
    have hsum : ∑ j ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((j : ℝ) - k)) =
        (Real.exp (t / 2) + Real.exp (-(t / 2))) ^ (2 * k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm _ (Nat.choose _ _ : ℝ)]
      have hcast : ((2 * k - j : ℕ) : ℝ) = 2 * (k : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hj']; push_cast; ring
      rw [hcast]
      congr 2; ring
    rw [hsum]
    have hcosh : Real.exp (t / 2) + Real.exp (-(t / 2)) ≤ 2 * Real.exp (t ^ 2 / 8) := by
      have hc := cosh_le_exp_sq_div_two (t / 2)
      have hsq : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
      rw [hsq] at hc
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hcosh (2 * k)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have h2 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have hexp : ((2 * k : ℕ) : ℝ) * (t ^ 2 / 8) = (k : ℝ) * t ^ 2 / 4 := by push_cast; ring
    rw [h2, hexp] at hpow
    exact hpow
  have hmgf_neg : ∑ j ∈ Finset.range (2 * k + 1),
      (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((k : ℝ) - j)) ≤
      (4 : ℝ) ^ k * Real.exp ((k : ℝ) * t ^ 2 / 4) := by
    have hsum : ∑ j ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((k : ℝ) - j)) =
        (Real.exp (-(t / 2)) + Real.exp (t / 2)) ^ (2 * k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm _ (Nat.choose _ _ : ℝ)]
      have hcast : ((2 * k - j : ℕ) : ℝ) = 2 * (k : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hj']; push_cast; ring
      rw [hcast]
      congr 2; ring
    rw [hsum, add_comm]
    have hcosh : Real.exp (t / 2) + Real.exp (-(t / 2)) ≤ 2 * Real.exp (t ^ 2 / 8) := by
      have hc := cosh_le_exp_sq_div_two (t / 2)
      have hsq : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
      rw [hsq] at hc
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hcosh (2 * k)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have h2 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have hexp : ((2 * k : ℕ) : ℝ) * (t ^ 2 / 8) = (k : ℝ) * t ^ 2 / 4 := by push_cast; ring
    rw [h2, hexp] at hpow
    exact hpow
  have htail_sum : ∑ j ∈ (Finset.range (2 * k + 1)).filter
        (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
      (Nat.choose (2 * k) j : ℝ) ≤
      Real.exp (-(t * (D : ℝ))) *
        ((∑ j ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((j : ℝ) - k))) +
         (∑ j ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((k : ℝ) - j)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ by
        positivity)
    have hgt : D < ((j : ℤ) - (k : ℤ)).natAbs := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
    have hreal : (D : ℝ) ≤ |(j : ℝ) - k| := by
      have h1 : (D : ℝ) < (((j : ℤ) - (k : ℤ)).natAbs : ℝ) := by exact_mod_cast hgt
      have h2 : (((j : ℤ) - (k : ℤ)).natAbs : ℝ) = |(j : ℝ) - k| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
      linarith
    have hge1 : 1 ≤ Real.exp (-(t * (D : ℝ))) *
        (Real.exp (t * ((j : ℝ) - k)) + Real.exp (t * ((k : ℝ) - j))) := by
      rcases le_total (k : ℝ) (j : ℝ) with hkj | hjk
      · rw [abs_of_nonneg (sub_nonneg.mpr hkj)] at hreal
        have h1 : 1 ≤ Real.exp (-(t * (D : ℝ))) * Real.exp (t * ((j : ℝ) - k)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-(t * (D : ℝ))) * Real.exp (t * ((k : ℝ) - j)) := by positivity
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hjk)] at hreal
        have h1 : 1 ≤ Real.exp (-(t * (D : ℝ))) * Real.exp (t * ((k : ℝ) - j)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-(t * (D : ℝ))) * Real.exp (t * ((j : ℝ) - k)) := by positivity
        linarith
    calc
      (Nat.choose (2 * k) j : ℝ)
          ≤ (Real.exp (-(t * (D : ℝ))) *
              (Real.exp (t * ((j : ℝ) - k)) + Real.exp (t * ((k : ℝ) - j)))) *
              (Nat.choose (2 * k) j : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hge1
      _ = Real.exp (-(t * (D : ℝ))) *
            ((Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((j : ℝ) - k)) +
              (Nat.choose (2 * k) j : ℝ) * Real.exp (t * ((k : ℝ) - j))) := by ring
  have h4cancel : (4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hexp_eq : -(t * (D : ℝ)) + (k : ℝ) * t ^ 2 / 4 = -((D : ℝ) ^ 2 / (k : ℝ)) := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    dsimp only [t]; field_simp [hk_ne]; ring
  calc
    (4 : ℝ)⁻¹ ^ k * |∑ j ∈ (Finset.range (2 * k + 1)).filter
          (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
        (-1 : ℝ) ^ (k + j) * (Nat.choose (2 * k) j : ℝ) *
          (Polynomial.Chebyshev.T ℝ (2 * ((j : ℤ) - (k : ℤ)))).eval x|
        ≤ (4 : ℝ)⁻¹ ^ k * ∑ j ∈ (Finset.range (2 * k + 1)).filter
            (fun j : ℕ ↦ ¬((j : ℤ) - (k : ℤ)).natAbs ≤ D),
            (Nat.choose (2 * k) j : ℝ) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (4 : ℝ)⁻¹ ^ k * (Real.exp (-(t * (D : ℝ))) *
          ((4 : ℝ) ^ k * Real.exp ((k : ℝ) * t ^ 2 / 4) +
            (4 : ℝ) ^ k * Real.exp ((k : ℝ) * t ^ 2 / 4))) := by
      refine mul_le_mul_of_nonneg_left (htail_sum.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add hmgf_pos hmgf_neg) (Real.exp_pos _).le
    _ = 2 * ((4 : ℝ)⁻¹ ^ k * (4 : ℝ) ^ k) *
          (Real.exp (-(t * (D : ℝ))) * Real.exp ((k : ℝ) * t ^ 2 / 4)) := by ring
    _ = 2 * Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) := by
      rw [h4cancel, mul_one, ← Real.exp_add, hexp_eq]


/-! ### Part 4: Threshold Step Polynomial -/

/-- Helper step polynomial: given `β ∈ (0, 1]` and `η ∈ (0, 1/2]`, constructs an even real
polynomial `W ∈ ℝ[X]` of degree `≤ 2 * D * r = O(β⁻¹ log(1/η))` such that:
- `0 ≤ W(x) ≤ 1` for all `x ∈ [-1, 1]`,
- `W(x) ≤ η` for `|x| ≤ (5 / 9) * β`,
- `1 - W(x) ≤ η` for `|x| ∈ [4/5 * β, 1]`. -/
theorem stepPoly_exists {κ η : ℝ} (hκ : 1 ≤ κ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    let m : ℕ := Nat.ceil (5 * κ ^ 2)
    let D : ℕ := Nat.ceil (Real.sqrt ((m : ℝ) * Real.log 100))
    let r : ℕ := max 2 (Nat.ceil (20000 * Real.log (1 / η)))
    ∃ W : ℝ[X],
      W.natDegree ≤ 2 * D * r ∧
      W.comp (-X) = W ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W.eval x ∧ W.eval x ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |x| ≤ 5 / (9 * κ) → W.eval x ≤ η) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 4 / (5 * κ) ≤ |x| → 1 - W.eval x ≤ η) := by
  intro m D r
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ 5 * κ ^ 2 := by nlinarith
    exact Nat.le_ceil _ |> fun h ↦ by exact_mod_cast this.trans h
  have hm_ge : 5 * κ ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 6 * κ ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 5 * κ ^ 2)
    nlinarith
  -- `q(x) = chebyshevTruncPoly m D (x / 2)` approximates `(1 - x²/4)^m` to error `≤ 0.02`
  let q : ℝ[X] := (chebyshevTruncPoly m D).comp (C (1 / 2 : ℝ) * X)
  have hq_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(1 - (x / 2) ^ 2) ^ m - q.eval x| ≤ 1 / 50 := by
    intro x hx
    have hx2 : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := chebyshevTruncPoly_approx (k := m) (D := D) hm1 hx2
    have hq_eval : q.eval x = (chebyshevTruncPoly m D).eval (x / 2) := by
      simp [q, eval_comp]; ring_nf
    rw [hq_eval]
    refine h1.trans ?_
    have hlog100 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
    have hD_sq : (m : ℝ) * Real.log 100 ≤ (D : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _ : Real.sqrt _ ≤ (D : ℝ)) 2
      rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog100)] at hsq
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hdiv : Real.log 100 ≤ (D : ℝ) ^ 2 / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; linarith
    calc
      2 * Real.exp (-((D : ℝ) ^ 2 / (m : ℝ)))
          ≤ 2 * Real.exp (-Real.log 100) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = 1 / 50 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  -- Rescaled `ũ(x) = (1 - q(x) + 1/50) / (26/25)` lies in `[0, 1]` on `[-1, 1]`
  let utilde : ℝ[X] := C (25 / 26 : ℝ) * (1 - q + C (1 / 50 : ℝ))
  have hu_mem : ∀ x ∈ Set.Icc (-1 : ℝ) 1, utilde.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hv0 : 0 ≤ (1 - (x / 2) ^ 2) ^ m := pow_nonneg (by nlinarith [hx.1, hx.2]) m
    have hv1 : (1 - (x / 2) ^ 2) ^ m ≤ 1 :=
      pow_le_one₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [sq_nonneg x])
    have herr := abs_le.mp (hq_err x hx)
    simp only [utilde, eval_mul, eval_C, eval_add, eval_sub, eval_one, Set.mem_Icc]
    constructor <;> linarith
  -- Gap bounds: `|x| ≤ 5/(9κ) → utilde x ≤ 0.495`, `|x| ≥ 4/(5κ) → utilde x ≥ 0.525`
  have hu_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x| ≤ 5 / (9 * κ) → utilde.eval x ≤ 495 / 1000 := by
    intro x hx hle
    have hxsq : (x / 2) ^ 2 ≤ 25 / (324 * κ ^ 2) := by
      have h1 : x ^ 2 ≤ (5 / (9 * κ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hle 2
      have h2 : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
      have h3 : (5 / (9 * κ)) ^ 2 / 4 = 25 / (324 * κ ^ 2) := by ring
      linarith
    have hbern : 1 - (m : ℝ) * (x / 2) ^ 2 ≤ (1 - (x / 2) ^ 2) ^ m :=
      one_sub_mul_le_one_sub_pow (sq_nonneg _) (by nlinarith [hx.1, hx.2]) m
    have hmx : (m : ℝ) * (x / 2) ^ 2 ≤ 150 / 324 := by
      calc
        (m : ℝ) * (x / 2) ^ 2 ≤ (6 * κ ^ 2) * (25 / (324 * κ ^ 2)) :=
          mul_le_mul hm_le hxsq (sq_nonneg _) (by positivity)
        _ = 150 / 324 := by field_simp; ring
    have herr := (abs_le.mp (hq_err x hx)).2
    simp only [utilde, eval_mul, eval_C, eval_add, eval_sub, eval_one]
    linarith
  have hu_hi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 4 / (5 * κ) ≤ |x| → 525 / 1000 ≤ utilde.eval x := by
    intro x hx hge
    have hxsq : 4 / (25 * κ ^ 2) ≤ (x / 2) ^ 2 := by
      have h1 : (4 / (5 * κ)) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (by positivity) hge 2
      have h2 : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
      have h3 : (4 / (5 * κ)) ^ 2 / 4 = 4 / (25 * κ ^ 2) := by ring
      linarith
    have hexp : (1 - (x / 2) ^ 2) ^ m ≤ Real.exp (-(4 / 5 : ℝ)) := by
      have h1 := one_sub_pow_le_exp (sq_nonneg (x / 2)) (by nlinarith [hx.1, hx.2]) m
      have h2 : (4 / 5 : ℝ) ≤ (m : ℝ) * (x / 2) ^ 2 := by
        calc
          (4 / 5 : ℝ) = (5 * κ ^ 2) * (4 / (25 * κ ^ 2)) := by field_simp; ring
          _ ≤ (m : ℝ) * (x / 2) ^ 2 := mul_le_mul hm_ge hxsq (by positivity) (Nat.cast_nonneg _)
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hexp_num : Real.exp (-(4 / 5 : ℝ)) ≤ 454 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      simp only [Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one,
        zero_add] at hsum
      norm_num at hsum ⊢
      linarith
    have herr := (abs_le.mp (hq_err x hx)).1
    simp only [utilde, eval_mul, eval_C, eval_add, eval_sub, eval_one]
    linarith
  -- Apply `binomialMajorityPoly r k₀` with threshold `k₀ = ⌈0.51 * r⌉`!
  let k₀ : ℕ := Nat.ceil ((51 / 100 : ℝ) * (r : ℝ))
  have hr2 : 2 ≤ r := le_max_left _ _
  have hk₀_le : k₀ ≤ r := by
    refine Nat.ceil_le.mpr ?_
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  let W : ℝ[X] := (binomialMajorityPoly r k₀).comp utilde
  have hutilde_deg : utilde.natDegree ≤ 2 * D := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    have hq_deg : q.natDegree ≤ 2 * D := by
      refine (natDegree_comp_le).trans ?_
      have hlin : (C (1 / 2 : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
      exact (Nat.mul_le_mul (chebyshevTruncPoly_natDegree_le m D) hlin).trans (by omega)
    exact hq_deg
  have hutilde_even : utilde.comp (-X) = utilde := by
    have hq_even : q.comp (-X) = q := by
      simp only [q, Polynomial.comp_assoc, mul_comp, C_comp, X_comp, mul_neg]
      have hcomm : -(C (1 / 2 : ℝ) * X) = (-X).comp (C (1 / 2 : ℝ) * X) := by simp
      rw [hcomm, ← Polynomial.comp_assoc, chebyshevTruncPoly_even]
    simp only [utilde, mul_comp, C_comp, add_comp, sub_comp, one_comp, hq_even]
  have hr_ge : 20000 * Real.log (1 / η) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · refine (natDegree_comp_le).trans ?_
    calc
      (binomialMajorityPoly r k₀).natDegree * utilde.natDegree
          ≤ r * (2 * D) := Nat.mul_le_mul (binomialMajorityPoly_natDegree_le r k₀) hutilde_deg
      _ = 2 * D * r := by ring
  · simp only [W, Polynomial.comp_assoc, hutilde_even]
  · intro x hx
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (utilde.eval x) from eval_comp]
    exact binomialMajorityPoly_mem_Icc r k₀ (hu_mem x hx)
  · intro x hx hle
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (utilde.eval x) from eval_comp]
    have hb := binomialMajorityPoly_le_exp (r := r) (k₀ := k₀) (u := utilde.eval x)
      (p := 51 / 100) (hu_mem x hx).1 ((hu_lo x hx hle).trans (by norm_num)) (by norm_num)
      (Nat.le_ceil _)
    refine hb.trans ?_
    have hgap : (15 / 1000 : ℝ) ≤ 51 / 100 - utilde.eval x := by linarith [hu_lo x hx hle]
    have hsq : (15 / 1000 : ℝ) ^ 2 ≤ (51 / 100 - utilde.eval x) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hgap 2
    have hexp_le : Real.log (1 / η) ≤ (r : ℝ) * (51 / 100 - utilde.eval x) ^ 2 / 4 := by
      have : (r : ℝ) * (15 / 1000 : ℝ) ^ 2 / 4 ≤ (r : ℝ) * (51 / 100 - utilde.eval x) ^ 2 / 4 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith
    calc
      Real.exp (-((r : ℝ) * (51 / 100 - utilde.eval x) ^ 2 / 4))
          ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  · intro x hx hge
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (utilde.eval x) from eval_comp]
    -- Use `q = 51/100` (since `k₀ = ⌈0.51 r⌉ ≤ 0.51 r + 1`!)
    have hk₀_ub : (k₀ : ℝ) ≤ (51 / 100 : ℝ) * (r : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (51 / 100 : ℝ) * (r : ℝ))).le
    have hb := one_sub_binomialMajorityPoly_le_exp (r := r) (k₀ := k₀) (u := utilde.eval x)
      (q := 51 / 100) (by norm_num) ((by norm_num : (51 / 100 : ℝ) ≤ 525 / 1000).trans
        (hu_hi x hx hge)) (hu_mem x hx).2 hk₀_ub (hk₀_le.trans (Nat.le_succ r))
    refine hb.trans ?_
    have hgap : (15 / 1000 : ℝ) ≤ utilde.eval x - 51 / 100 := by linarith [hu_hi x hx hge]
    have hsq : (15 / 1000 : ℝ) ^ 2 ≤ (utilde.eval x - 51 / 100) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hgap 2
    have hexp_le : Real.log (1 / η) ≤ (r : ℝ) * (utilde.eval x - 51 / 100) ^ 2 / 4 := by
      have : (r : ℝ) * (15 / 1000 : ℝ) ^ 2 / 4 ≤ (r : ℝ) * (utilde.eval x - 51 / 100) ^ 2 / 4 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith
    calc
      Real.exp (-((r : ℝ) * (utilde.eval x - 51 / 100) ^ 2 / 4))
          ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]


end Papers.arxiv_2502_07571
