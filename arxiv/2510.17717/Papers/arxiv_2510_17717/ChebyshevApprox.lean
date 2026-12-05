module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Chebyshev Zero-Indicator Polynomial and Newton Basis Bounds

Provides the self-contained polynomial approximation tool used to prove the Larsen–Weinstein–Yu /
Larsen–Yu static-cache one-way simulation theorem (`thm:ly_simulation`, `main.tex:374-380, 605-611`)
unconditionally under standard Lean axioms.

For any integers `D ≥ 1` and `k ≥ 1`, we construct a real polynomial `Q` of degree
`d ≤ min(D, 141 * ⌈√(D * k)⌉)` with `Q(0) = 1`, `|Q(t)| ≤ exp(-k)` for all `t ∈ {1, ..., D}`,
and Newton-basis expansion `Q(t) = ∑_{y=0}^d a_y * C(t, y)` with `|a_y| ≤ 2 ^ y`.

## Main definitions

* `Papers.arxiv_2510_17717.newtonCoeff`: `y`-th forward-difference (Newton basis) coefficient
  `∑_{r=0}^y (-1)^{y - r} C(y, r) P(r)` of a real polynomial `P`.

## Main results

* `Papers.arxiv_2510_17717.eval_nat_eq_sum_newtonCoeff`: exact Newton forward-difference
  expansion `P(t) = ∑_{y=0}^{deg P} newtonCoeff P y * C(t, y)` for all `t : ℕ`.
* `Papers.arxiv_2510_17717.abs_newtonCoeff_le_two_pow`: `|P(r)| ≤ 1` for `r ≤ y` implies
  `|newtonCoeff P y| ≤ 2 ^ y`.
* `Papers.arxiv_2510_17717.exists_chebyshev_zero_approx`: dyadic shifted Chebyshev
  zero-indicator polynomial of degree `O(√(D k))` with exponential decay `e^(-k)` on `{1, ..., D}`.
-/

public section

namespace Papers.arxiv_2510_17717

open Polynomial Finset
open scoped BigOperators

/-! ### Newton Forward-Difference Expansion -/

/-- The `y`-th Newton forward-difference coefficient `Δ^y P(0)` of a real polynomial `P`. -/
@[expose] noncomputable def newtonCoeff (P : Polynomial ℝ) (y : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (y + 1), (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (r : ℝ)

private noncomputable def fwdDiff (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X + 1) - P

private theorem fwdDiff_add (P Q : Polynomial ℝ) :
    fwdDiff (P + Q) = fwdDiff P + fwdDiff Q := by
  simp only [fwdDiff, Polynomial.add_comp]; ring

private theorem fwdDiff_C_mul (c : ℝ) (P : Polynomial ℝ) :
    fwdDiff (Polynomial.C c * P) = Polynomial.C c * fwdDiff P := by
  simp only [fwdDiff, Polynomial.mul_comp, Polynomial.C_comp]; ring

private theorem fwdDiff_zero : fwdDiff 0 = 0 := by simp [fwdDiff]

private theorem fwdDiff_iterate_add (k : ℕ) (P Q : Polynomial ℝ) :
    fwdDiff^[k] (P + Q) = fwdDiff^[k] P + fwdDiff^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [fwdDiff_add, ih]

private theorem fwdDiff_iterate_C_mul (k : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    fwdDiff^[k] (Polynomial.C c * P) = Polynomial.C c * fwdDiff^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [fwdDiff_C_mul, ih]

private theorem fwdDiff_iterate_zero (k : ℕ) : fwdDiff^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, fwdDiff_zero, ih]

private theorem fwdDiff_iterate_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    fwdDiff^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff_iterate_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fwdDiff_iterate_add, ih]

private theorem fwdDiff_X_pow (n : ℕ) :
    fwdDiff (Polynomial.X ^ n) =
      ∑ k ∈ Finset.range n, Polynomial.C (Nat.choose n k : ℝ) * Polynomial.X ^ k := by
  dsimp only [fwdDiff]
  rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.C_eq_natCast]; ring

private theorem fwdDiff_iterate_X_pow_eq_zero :
    ∀ d k : ℕ, k ≤ d → fwdDiff^[d + 1] (Polynomial.X ^ k) = 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [fwdDiff]
  | succ d ih =>
    intro k hk
    rw [Function.iterate_succ_apply]
    rw [fwdDiff_X_pow, fwdDiff_iterate_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [fwdDiff_iterate_C_mul, ih j (by rw [Finset.mem_range] at hj; omega), mul_zero]

private theorem fwdDiff_iterate_eq_zero_of_natDegree_le (P : Polynomial ℝ) {N : ℕ}
    (hN : P.natDegree ≤ N) : fwdDiff^[N + 1] P = 0 := by
  have hsum : P = ∑ k ∈ Finset.range (N + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hN)
  conv_lhs => rw [hsum]
  rw [fwdDiff_iterate_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [fwdDiff_iterate_C_mul, fwdDiff_iterate_X_pow_eq_zero N k (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hk)), mul_zero]

private theorem fwdDiff_iterate_eval (P : Polynomial ℝ) (y : ℕ) (x : ℝ) :
    (fwdDiff^[y] P).eval x =
      ∑ r ∈ Finset.range (y + 1),
        (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (x + (r : ℝ)) := by
  induction y generalizing x with
  | zero => simp
  | succ y ih =>
    rw [Function.iterate_succ_apply', fwdDiff, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, ih (x + 1), ih x]
    -- Combine the shifted sum (`r ↦ r + 1`) and unshifted sum via Pascal's identity.
    have h1 : (∑ r ∈ Finset.range (y + 1),
          (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (x + 1 + (r : ℝ))) =
        (∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (x + ((r + 1 : ℕ) : ℝ))) +
        P.eval (x + ((y + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by ring_nf
      · ring_nf
    have h2 : (∑ r ∈ Finset.range (y + 1),
          (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (x + (r : ℝ))) =
        (-1 : ℝ) ^ y * P.eval x +
        ∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - (r + 1)) * (Nat.choose y (r + 1) : ℝ) *
            P.eval (x + ((r + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero]
      ring
    have hrhs : (∑ r ∈ Finset.range (y + 2),
          (-1 : ℝ) ^ (y + 1 - r) * (Nat.choose (y + 1) r : ℝ) * P.eval (x + (r : ℝ))) =
        (-1 : ℝ) ^ (y + 1) * P.eval x +
        (∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - r) * (Nat.choose (y + 1) (r + 1) : ℝ) *
            P.eval (x + ((r + 1 : ℕ) : ℝ))) +
        P.eval (x + ((y + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.choose_zero_right, mul_one, Nat.cast_zero, add_zero, Nat.add_sub_add_right]
      ring
    rw [h1, h2, hrhs]
    have hmid : (∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (x + ((r + 1 : ℕ) : ℝ))) -
        (∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - (r + 1)) * (Nat.choose y (r + 1) : ℝ) *
            P.eval (x + ((r + 1 : ℕ) : ℝ))) =
        ∑ r ∈ Finset.range y,
          (-1 : ℝ) ^ (y - r) * (Nat.choose (y + 1) (r + 1) : ℝ) *
            P.eval (x + ((r + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hpow : (-1 : ℝ) ^ (y - (r + 1)) = -((-1 : ℝ) ^ (y - r)) := by
        have hsub : y - r = (y - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hpow]
      push_cast [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      ring
    have hpow0 : -((-1 : ℝ) ^ y * P.eval x) = (-1 : ℝ) ^ (y + 1) * P.eval x := by
      rw [pow_succ]; ring
    linarith

private theorem newtonCoeff_eq_fwdDiff_eval_zero (P : Polynomial ℝ) (y : ℕ) :
    newtonCoeff P y = (fwdDiff^[y] P).eval 0 := by
  rw [fwdDiff_iterate_eval]
  simp only [newtonCoeff, zero_add]

/-- Exact Newton forward-difference expansion for any real polynomial `P` and natural `t`. -/
theorem eval_nat_eq_sum_newtonCoeff (P : Polynomial ℝ) (t : ℕ) :
    P.eval (t : ℝ) =
      ∑ y ∈ Finset.range (P.natDegree + 1), newtonCoeff P y * (Nat.choose t y : ℝ) := by
  suffices h : ∀ (N : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ N →
      Q.eval (t : ℝ) = ∑ y ∈ Finset.range (N + 1), newtonCoeff Q y * (Nat.choose t y : ℝ) from
    h P.natDegree P le_rfl
  intro N
  induction t with
  | zero =>
    intro Q _
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
    have h0 : ∑ y ∈ Finset.range N, newtonCoeff Q (y + 1) * (Nat.choose 0 (y + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [Nat.choose_zero_succ]
    rw [h0, zero_add]
    simp [newtonCoeff]
  | succ t ih =>
    intro Q hQ
    have hstep : Q.eval ((t + 1 : ℕ) : ℝ) = Q.eval (t : ℝ) + (fwdDiff Q).eval (t : ℝ) := by
      dsimp only [fwdDiff]
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
      ring
    have hdeg_diff : (fwdDiff Q).natDegree ≤ N := by
      dsimp only [fwdDiff]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hQ)
      calc (Q.comp (Polynomial.X + 1)).natDegree
          ≤ Q.natDegree * (Polynomial.X + 1 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_comp_le
        _ = Q.natDegree := by
            rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl,
              Polynomial.natDegree_X_add_C, mul_one]
        _ ≤ N := hQ
    rw [hstep, ih Q hQ, ih (fwdDiff Q) hdeg_diff]
    have hcoeff_shift (y : ℕ) : newtonCoeff (fwdDiff Q) y = newtonCoeff Q (y + 1) := by
      rw [newtonCoeff_eq_fwdDiff_eval_zero, newtonCoeff_eq_fwdDiff_eval_zero,
        Function.iterate_succ_apply]
    simp_rw [hcoeff_shift]
    have htop : newtonCoeff Q (N + 1) = 0 := by
      rw [newtonCoeff_eq_fwdDiff_eval_zero, fwdDiff_iterate_eq_zero_of_natDegree_le Q hQ,
        Polynomial.eval_zero]
    rw [Finset.sum_range_succ' (fun y => newtonCoeff Q y * (Nat.choose t y : ℝ)),
      Finset.sum_range_succ (fun y => newtonCoeff Q (y + 1) * (Nat.choose t y : ℝ)),
      Finset.sum_range_succ' (fun y => newtonCoeff Q y * (Nat.choose (t + 1) y : ℝ)),
      htop, zero_mul, add_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hmid : (∑ y ∈ Finset.range N, newtonCoeff Q (y + 1) * (Nat.choose t (y + 1) : ℝ)) +
        (∑ y ∈ Finset.range N, newtonCoeff Q (y + 1) * (Nat.choose t y : ℝ)) =
        ∑ y ∈ Finset.range N, newtonCoeff Q (y + 1) * (Nat.choose (t + 1) (y + 1) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

/-- If `|P(r)| ≤ 1` for all integers `0 ≤ r ≤ y`, then `|newtonCoeff P y| ≤ 2 ^ y`. -/
theorem abs_newtonCoeff_le_two_pow (P : Polynomial ℝ) (y : ℕ)
    (hbd : ∀ r ≤ y, |P.eval (r : ℝ)| ≤ 1) :
    |newtonCoeff P y| ≤ (2 : ℝ) ^ y := by
  calc |newtonCoeff P y|
      ≤ ∑ r ∈ Finset.range (y + 1),
          |(-1 : ℝ) ^ (y - r) * (Nat.choose y r : ℝ) * P.eval (r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (y + 1), (Nat.choose y r : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        calc (Nat.choose y r : ℝ) * |P.eval (r : ℝ)|
            ≤ (Nat.choose y r : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (hbd r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
                (Nat.cast_nonneg _)
          _ = (Nat.choose y r : ℝ) := mul_one _
    _ = (2 : ℝ) ^ y := by exact_mod_cast Nat.sum_range_choose y

/-! ### Elementary Analytic Bounds for Shifted Chebyshev Polynomials -/

private theorem cosh_le_one_add_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.cosh y ≤ 1 + y ^ 2 := by
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hem1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hmono1 : MonotoneOn (fun u : ℝ => 2 * u - Real.sinh u) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
    · intro u _
      exact ((differentiableAt_id.const_mul 2).sub
        Real.differentiableAt_sinh).differentiableWithinAt
    · intro u hu
      have hderiv : deriv (fun v : ℝ => 2 * v - Real.sinh v) u = 2 - Real.cosh u := by
        have h1 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        exact (h1.sub (Real.hasDerivAt_sinh u)).deriv
      rw [hderiv]
      rw [interior_Icc] at hu
      have hcu : Real.cosh u ≤ Real.cosh 1 :=
        Real.cosh_strictMonoOn.monotoneOn hu.1.le (by norm_num) hu.2.le
      linarith
  have hsinh_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * u - Real.sinh u := fun u hu => by
    have h0 := hmono1 ⟨le_rfl, zero_le_one⟩ hu hu.1
    simpa using h0
  have hmono2 : MonotoneOn (fun u : ℝ => 1 + u ^ 2 - Real.cosh u) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((continuous_const.add (continuous_pow 2)).sub Real.continuous_cosh).continuousOn
    · intro u _
      exact (((differentiableAt_const 1).add (differentiableAt_id.pow 2)).sub
        Real.differentiableAt_cosh).differentiableWithinAt
    · intro u hu
      have hderiv : deriv (fun v : ℝ => 1 + v ^ 2 - Real.cosh v) u = 2 * u - Real.sinh u := by
        have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
          have := (hasDerivAt_pow 2 u).const_add (1 : ℝ)
          simpa using this
        exact (h1.sub (Real.hasDerivAt_cosh u)).deriv
      rw [hderiv]
      rw [interior_Icc] at hu
      exact hsinh_le u ⟨hu.1.le, hu.2.le⟩
  have h0 := hmono2 ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy1⟩ hy0
  simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.cosh_zero, sub_self] at h0
  linarith

private theorem abs_chebyshev_T_le_one (m : ℕ) {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u| ≤ 1 := by
  have hcos : u = Real.cos (Real.arccos u) := (Real.cos_arccos hu1 hu2).symm
  rw [hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private theorem chebyshev_T_mono_ge_one (m : ℕ) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    1 ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u ∧
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v := by
  have hv : 1 ≤ v := hu.trans huv
  rw [← Real.cosh_arcosh hu, ← Real.cosh_arcosh hv, Polynomial.Chebyshev.T_real_cosh,
    Polynomial.Chebyshev.T_real_cosh]
  have hau : 0 ≤ Real.arcosh u := Real.arcosh_nonneg hu
  have hauv : Real.arcosh u ≤ Real.arcosh v :=
    (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr huv
  constructor
  · exact Real.one_le_cosh _
  · exact Real.cosh_strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) hau))
      (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) (Real.arcosh_nonneg hv)))
      (mul_le_mul_of_nonneg_left hauv (Nat.cast_nonneg m))

private theorem sum_weighted_three_fourths_le (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i) ≤ 28 := by
  let f : ℕ → ℝ := fun i => 4 * ((i : ℝ) + 7) * (3 / 4 : ℝ) ^ i
  have hstep (i : ℕ) : ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i = f i - f (i + 1) := by
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hsum : (∑ i ∈ Finset.range N, ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i) = f 0 - f N := by
    induction N with
    | zero => simp [f]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hstep n]
      ring
  rw [hsum]
  have hfN : 0 ≤ f N := by dsimp only [f]; positivity
  have hf0 : f 0 = 28 := by dsimp only [f]; norm_num
  linarith

/-! ### Dyadic Shifted Chebyshev Zero-Indicator Polynomial -/

/-- **Dyadic Chebyshev zero-indicator polynomial**: for any integers `D ≥ 1` and `k ≥ 1`, there
exists a real polynomial `Q` with `deg(Q) ≤ min(D, 141 * ⌈√(D * k)⌉)`, `Q(0) = 1`,
`|Q(t)| ≤ exp(-k)` for all integers `1 ≤ t ≤ D`, and `|newtonCoeff Q y| ≤ 2 ^ y` for all
`y ≤ deg(Q)`. -/
theorem exists_chebyshev_zero_approx {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    ∃ Q : Polynomial ℝ,
      Q.natDegree ≤ D ∧
      Q.natDegree ≤ 141 * Nat.ceil (Real.sqrt ((D : ℝ) * (k : ℝ))) ∧
      Q.eval 0 = 1 ∧
      (∀ t ∈ Finset.Icc 1 D, |Q.eval (t : ℝ)| ≤ Real.exp (-(k : ℝ))) ∧
      (∀ y ≤ Q.natDegree, |newtonCoeff Q y| ≤ (2 : ℝ) ^ y) := by
  -- Case 1: `D ≤ 141^2 * k` — use exact Lagrange zero-indicator `∏_{j=1}^D (1 - X / j)`.
  by_cases hsmall : D ≤ 141 ^ 2 * k
  · let Q : Polynomial ℝ :=
      ∏ j ∈ Finset.Icc 1 D, (1 - Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X)
    have hdeg_le : Q.natDegree ≤ D := by
      calc Q.natDegree
          ≤ ∑ j ∈ Finset.Icc 1 D,
              (1 - Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 D, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        _ = D := by simp
    have hdeg_sqrt : Q.natDegree ≤ 141 * Nat.ceil (Real.sqrt ((D : ℝ) * (k : ℝ))) := by
      have hD_le : (D : ℝ) ≤ 141 * Real.sqrt ((D : ℝ) * (k : ℝ)) := by
        have hsq : (D : ℝ) ^ 2 ≤ (141 * Real.sqrt ((D : ℝ) * (k : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : (D : ℝ) ≤ (141 ^ 2 : ℝ) * (k : ℝ) := by exact_mod_cast hsmall
          nlinarith
        nlinarith [Real.sqrt_nonneg ((D : ℝ) * (k : ℝ))]
      have hD_ceil : (D : ℝ) ≤ (141 * Nat.ceil (Real.sqrt ((D : ℝ) * (k : ℝ))) : ℕ) := by
        push_cast
        have hceil := Nat.le_ceil (Real.sqrt ((D : ℝ) * (k : ℝ)))
        linarith
      exact hdeg_le.trans (by exact_mod_cast hD_ceil)
    have heval0 : Q.eval 0 = 1 := by
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun j _ => by simp
    have heval_pos : ∀ t ∈ Finset.Icc 1 D, Q.eval (t : ℝ) = 0 := by
      intro t ht
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero ht ?_
      have ht_ne : (t : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp ht).1
        positivity
      simp [inv_mul_cancel₀ ht_ne]
    refine ⟨Q, hdeg_le, hdeg_sqrt, heval0, ?_, ?_⟩
    · intro t ht; rw [heval_pos t ht, abs_zero]; positivity
    · intro y hy
      apply abs_newtonCoeff_le_two_pow
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; simp [heval0]
      · rw [heval_pos r (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr.trans (hy.trans hdeg_le)⟩),
          abs_zero]
        exact zero_le_one
  -- Case 2: `141^2 * k < D` — dyadic shifted Chebyshev construction!
  · push Not at hsmall
    have hk_le_D : k ≤ D := by omega
    let D' : ℕ := 2 * D
    let L : ℕ := Nat.log 2 (D / k)
    let ki : ℕ → ℕ := fun i => 2 ^ i * k
    let mi : ℕ → ℕ := fun i => Nat.ceil (2 * Real.sqrt ((D' : ℝ) / (ki i : ℝ)))
    let ri : ℕ → ℕ := fun i => k * (i + 4)
    have hki_pos (i : ℕ) : 0 < ki i := Nat.mul_pos (Nat.two_pow_pos i) hk
    have hki_le_D {i : ℕ} (hi : i ≤ L) : ki i ≤ D := by
      have h1 : 2 ^ i ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 2 ^ L ≤ D / k := Nat.pow_log_le_self 2 (Nat.div_pos hk_le_D hk).ne'
      have h3 : 2 ^ i ≤ D / k := h1.trans h2
      calc 2 ^ i * k ≤ (D / k) * k := Nat.mul_le_mul_right k h3
        _ ≤ D := Nat.div_mul_le_self D k
    have hki_lt_D' {i : ℕ} (hi : i ≤ L) : ki i < D' := by
      have := hki_le_D hi; dsimp only [D']; omega
    -- Affine rescaling `u_i(X) = (D' + k_i - 2 X) / (D' - k_i)`.
    let ui (i : ℕ) : Polynomial ℝ :=
      Polynomial.C (((D' : ℝ) + (ki i : ℝ)) / ((D' : ℝ) - (ki i : ℝ))) -
        Polynomial.C (2 / ((D' : ℝ) - (ki i : ℝ))) * Polynomial.X
    let ui0 (i : ℕ) : ℝ := ((D' : ℝ) + (ki i : ℝ)) / ((D' : ℝ) - (ki i : ℝ))
    have hui_eval (i : ℕ) (x : ℝ) :
        (ui i).eval x = (((D' : ℝ) + (ki i : ℝ)) - 2 * x) / ((D' : ℝ) - (ki i : ℝ)) := by
      dsimp only [ui]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hui0_gt1 {i : ℕ} (hi : i ≤ L) : 1 < ui0 i := by
      dsimp only [ui0]
      have hden : 0 < (D' : ℝ) - (ki i : ℝ) := by
        have hlt : (ki i : ℝ) < (D' : ℝ) := by exact_mod_cast hki_lt_D' hi
        linarith
      rw [one_lt_div hden]
      have : (0 : ℝ) < (ki i : ℝ) := Nat.cast_pos.mpr (hki_pos i)
      linarith
    let normCheb (i : ℕ) : Polynomial ℝ :=
      (Polynomial.C (((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹) *
        (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).comp (ui i)) ^ ri i
    let Rpoly : Polynomial ℝ :=
      ∏ j ∈ Finset.Icc 1 (k - 1), (1 - Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X)
    let Q : Polynomial ℝ := Rpoly * ∏ i ∈ Finset.range (L + 1), normCheb i
    -- (1) Degree bound: `Q.natDegree ≤ 141 * ⌈√(D k)⌉` and `Q.natDegree ≤ D`.
    have hdeg_R : Rpoly.natDegree ≤ k - 1 := by
      calc Rpoly.natDegree
          ≤ ∑ j ∈ Finset.Icc 1 (k - 1),
              (1 - Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 (k - 1), 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        _ = k - 1 := by simp
    have hdeg_ui (i : ℕ) : (ui i).natDegree ≤ 1 := by
      dsimp only [ui]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hdeg_cheb (i : ℕ) : (normCheb i).natDegree ≤ mi i * ri i := by
      dsimp only [normCheb]
      refine (Polynomial.natDegree_pow_le).trans ?_
      rw [mul_comm]
      refine Nat.mul_le_mul_right _ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      calc ((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).comp (ui i)).natDegree
          ≤ (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).natDegree * (ui i).natDegree :=
            Polynomial.natDegree_comp_le
        _ = mi i * (ui i).natDegree := by rw [Polynomial.Chebyshev.natDegree_T]; simp
        _ ≤ mi i * 1 := Nat.mul_le_mul_left _ (hdeg_ui i)
        _ = mi i := mul_one _
    have hmi_bound {i : ℕ} (hi : i ≤ L) :
        (mi i : ℝ) ≤ 5 * Real.sqrt ((D : ℝ) / (k : ℝ)) * (3 / 4 : ℝ) ^ i := by
      have hge2 : (2 : ℝ) ≤ (D' : ℝ) / (ki i : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (hki_pos i))]
        have h1 : 2 * ki i ≤ D' := by have := hki_le_D hi; dsimp only [D']; omega
        exact_mod_cast h1
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((D' : ℝ) / (ki i : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hceil : (mi i : ℝ) ≤ 3 * Real.sqrt ((D' : ℝ) / (ki i : ℝ)) := by
        dsimp only [mi]
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt ((D' : ℝ) / (ki i : ℝ)))
        linarith
      have hsqrt_split : Real.sqrt ((D' : ℝ) / (ki i : ℝ)) =
          Real.sqrt 2 * Real.sqrt ((D : ℝ) / (k : ℝ)) * (Real.sqrt 2)⁻¹ ^ i := by
        have hrew : (D' : ℝ) / (ki i : ℝ) = 2 * ((D : ℝ) / (k : ℝ)) * ((2 : ℝ)⁻¹ ^ i) := by
          dsimp only [D', ki]; push_cast; rw [inv_pow]; field_simp
        have hsqrt_pow : ∀ (a : ℝ), 0 ≤ a → ∀ n : ℕ, Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := by
          intro a ha n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih]
        rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hsqrt_pow _ (by norm_num), Real.sqrt_inv]
      have hpow_le : (Real.sqrt 2)⁻¹ ^ i ≤ (3 / 4 : ℝ) ^ i := by
        refine pow_le_pow_left₀ (by positivity) ?_ i
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        have hsq : ((4 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have h3sqrt2 : 3 * Real.sqrt 2 ≤ 5 := by
        have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      calc (mi i : ℝ) ≤ (3 * Real.sqrt 2 * Real.sqrt ((D : ℝ) / (k : ℝ))) *
            (Real.sqrt 2)⁻¹ ^ i := by linarith [hsqrt_split ▸ hceil]
        _ ≤ (3 * Real.sqrt 2 * Real.sqrt ((D : ℝ) / (k : ℝ))) * (3 / 4 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ 5 * Real.sqrt ((D : ℝ) / (k : ℝ)) * (3 / 4 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3sqrt2 (Real.sqrt_nonneg _)) (by positivity)
    have hdeg_real : (Q.natDegree : ℝ) ≤ 141 * Real.sqrt ((D : ℝ) * (k : ℝ)) := by
      have hnat : Q.natDegree ≤ (k - 1) + ∑ i ∈ Finset.range (L + 1), mi i * ri i := by
        calc Q.natDegree
            ≤ Rpoly.natDegree + (∏ i ∈ Finset.range (L + 1), normCheb i).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (k - 1) + ∑ i ∈ Finset.range (L + 1), (normCheb i).natDegree :=
              Nat.add_le_add hdeg_R (Polynomial.natDegree_prod_le _ _)
          _ ≤ (k - 1) + ∑ i ∈ Finset.range (L + 1), mi i * ri i :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hdeg_cheb i) _
      have hnat_r : (Q.natDegree : ℝ) ≤
          (k : ℝ) + ∑ i ∈ Finset.range (L + 1), (mi i : ℝ) * (ri i : ℝ) := by
        have h1 : (Q.natDegree : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) + ∑ i ∈ Finset.range (L + 1), (mi i : ℝ) * (ri i : ℝ) := by
          exact_mod_cast hnat
        have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        linarith
      have hsum_le : (∑ i ∈ Finset.range (L + 1), (mi i : ℝ) * (ri i : ℝ)) ≤
          140 * Real.sqrt ((D : ℝ) * (k : ℝ)) := by
        have hsqrt_eq : Real.sqrt ((D : ℝ) / (k : ℝ)) * (k : ℝ) =
            Real.sqrt ((D : ℝ) * (k : ℝ)) := by
          calc Real.sqrt ((D : ℝ) / (k : ℝ)) * (k : ℝ)
              = Real.sqrt ((D : ℝ) / (k : ℝ)) * Real.sqrt ((k : ℝ) ^ 2) := by
                rw [Real.sqrt_sq (Nat.cast_nonneg k)]
            _ = Real.sqrt (((D : ℝ) / (k : ℝ)) * (k : ℝ) ^ 2) :=
                (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt ((D : ℝ) * (k : ℝ)) := by
                congr 1; field_simp
        calc ∑ i ∈ Finset.range (L + 1), (mi i : ℝ) * (ri i : ℝ)
            ≤ ∑ i ∈ Finset.range (L + 1),
                (5 * Real.sqrt ((D : ℝ) / (k : ℝ)) * (3 / 4 : ℝ) ^ i) *
                  ((k : ℝ) * ((i : ℝ) + 4)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hri : (ri i : ℝ) = (k : ℝ) * ((i : ℝ) + 4) := by dsimp only [ri]; push_cast; ring
              rw [hri]
              exact mul_le_mul_of_nonneg_right
                (hmi_bound (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (by positivity)
          _ = 5 * Real.sqrt ((D : ℝ) * (k : ℝ)) *
                ∑ i ∈ Finset.range (L + 1), ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← hsqrt_eq]; ring
          _ ≤ 5 * Real.sqrt ((D : ℝ) * (k : ℝ)) * 28 :=
              mul_le_mul_of_nonneg_left (sum_weighted_three_fourths_le _) (by positivity)
          _ = 140 * Real.sqrt ((D : ℝ) * (k : ℝ)) := by ring
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((D : ℝ) * (k : ℝ)) := by
        have h1 : (k : ℝ) * (k : ℝ) ≤ (D : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_D) (Nat.cast_nonneg k)
        calc (k : ℝ) = Real.sqrt ((k : ℝ) * (k : ℝ)) :=
              (Real.sqrt_mul_self (Nat.cast_nonneg k)).symm
          _ ≤ Real.sqrt ((D : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt h1
      linarith
    have hdeg_sqrt : Q.natDegree ≤ 141 * Nat.ceil (Real.sqrt ((D : ℝ) * (k : ℝ))) := by
      have hceil := Nat.le_ceil (Real.sqrt ((D : ℝ) * (k : ℝ)))
      have h1 : (Q.natDegree : ℝ) ≤ (141 * Nat.ceil (Real.sqrt ((D : ℝ) * (k : ℝ))) : ℕ) := by
        push_cast; linarith
      exact_mod_cast h1
    have hdeg_D : Q.natDegree ≤ D := by
      have h1 : 141 * Real.sqrt ((D : ℝ) * (k : ℝ)) ≤ (D : ℝ) := by
        have hsq : (141 * Real.sqrt ((D : ℝ) * (k : ℝ))) ^ 2 ≤ (D : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hlt : (141 ^ 2 : ℝ) * (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsmall.le
          nlinarith
        nlinarith [Real.sqrt_nonneg ((D : ℝ) * (k : ℝ))]
      exact_mod_cast (hdeg_real.trans h1)
    -- (2) `Q.eval 0 = 1`.
    have heval0 : Q.eval 0 = 1 := by
      have hR0 : Rpoly.eval 0 = 1 := by
        dsimp only [Rpoly]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one fun _ _ => by simp
      have hC0 : ∏ i ∈ Finset.range (L + 1), (normCheb i).eval 0 = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        dsimp only [normCheb]
        rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          hui_eval]
        have hu0_eq : ((D' : ℝ) + (ki i : ℝ) - 2 * 0) / ((D' : ℝ) - (ki i : ℝ)) = ui0 i := by
          dsimp only [ui0]; ring
        rw [hu0_eq]
        have hTge1 : 1 ≤ (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i) :=
          (chebyshev_T_mono_ge_one (mi i) (hui0_gt1 hiL).le le_rfl).1
        rw [inv_mul_cancel₀ (by linarith), one_pow]
      dsimp only [Q]
      rw [Polynomial.eval_mul, hR0, Polynomial.eval_prod, hC0, one_mul]
    -- (3) Value bound `|Q(t)| ≤ exp(-k)` for `1 ≤ t ≤ D`.
    have hbound : ∀ t ∈ Finset.Icc 1 D, |Q.eval (t : ℝ)| ≤ Real.exp (-(k : ℝ)) := by
      intro t ht
      obtain ⟨ht1, htD⟩ := Finset.mem_Icc.mp ht
      by_cases htk : t < k
      · have hR0 : Rpoly.eval (t : ℝ) = 0 := by
          dsimp only [Rpoly]; rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨ht1, by omega⟩) ?_
          have htne : (t : ℝ) ≠ 0 := by positivity
          simp [inv_mul_cancel₀ htne]
        dsimp only [Q]
        rw [Polynomial.eval_mul, hR0, zero_mul, abs_zero]
        positivity
      · push Not at htk
        -- Every Chebyshev factor has absolute value `≤ 1` on `[1, D]`.
        have hcheb_le1 (j : ℕ) (hj : j ≤ L) : |(normCheb j).eval (t : ℝ)| ≤ 1 := by
          dsimp only [normCheb]
          rw [Polynomial.eval_pow, abs_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, hui_eval]
          refine pow_le_one₀ (abs_nonneg _) ?_
          set u := ((D' : ℝ) + (ki j : ℝ) - 2 * (t : ℝ)) / ((D' : ℝ) - (ki j : ℝ))
          have hden : 0 < (D' : ℝ) - (ki j : ℝ) := by
            have hlt : (ki j : ℝ) < (D' : ℝ) := by exact_mod_cast hki_lt_D' hj
            linarith
          have hT0_ge1 : 1 ≤ (Polynomial.Chebyshev.T ℝ (mi j : ℤ)).eval (ui0 j) :=
            (chebyshev_T_mono_ge_one (mi j) (hui0_gt1 hj).le le_rfl).1
          rw [abs_mul, abs_inv,
            abs_of_pos (by linarith : 0 < (Polynomial.Chebyshev.T ℝ (mi j : ℤ)).eval (ui0 j)),
            inv_mul_le_iff₀ (by linarith), mul_one]
          have hu_ge0 : -1 ≤ u := by
            have hnum : 0 ≤ (D' : ℝ) + (ki j : ℝ) - 2 * (t : ℝ) := by
              have h1 : 2 * t ≤ D' := by dsimp only [D']; omega
              have h1r : 2 * (t : ℝ) ≤ (D' : ℝ) := by exact_mod_cast h1
              linarith [Nat.cast_nonneg (α := ℝ) (ki j)]
            linarith [div_nonneg hnum hden.le]
          have hu_le : u ≤ ui0 j := by
            dsimp only [u, ui0]
            apply div_le_div_of_nonneg_right _ hden.le
            linarith [Nat.cast_nonneg (α := ℝ) t]
          by_cases hu1 : u ≤ 1
          · exact (abs_chebyshev_T_le_one (mi j) hu_ge0 hu1).trans hT0_ge1
          · push Not at hu1
            have hmono := chebyshev_T_mono_ge_one (mi j) hu1.le hu_le
            rw [abs_of_pos (by linarith)]
            exact hmono.2
        -- Pick dyadic scale `i = Nat.log 2 (t / k) ≤ L`.
        let i : ℕ := Nat.log 2 (t / k)
        have hiL : i ≤ L := Nat.log_mono_right (Nat.div_le_div_right htD)
        have hki_le_t : ki i ≤ t := by
          have h1 : 2 ^ i ≤ t / k := Nat.pow_log_le_self 2 (Nat.div_pos htk hk).ne'
          calc 2 ^ i * k ≤ (t / k) * k := Nat.mul_le_mul_right k h1
            _ ≤ t := Nat.div_mul_le_self t k
        have ht_lt_2ki : t < 2 * ki i := by
          have h1 : t / k < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) (t / k)
          have h2 : t < (t / k + 1) * k := by
            have := Nat.lt_div_mul_add hk (a := t)
            linarith [Nat.add_mul (t / k) 1 k]
          have h3 : t / k + 1 ≤ 2 ^ (i + 1) := h1
          have h4 : (t / k + 1) * k ≤ 2 ^ (i + 1) * k := Nat.mul_le_mul_right k h3
          dsimp only [ki]
          rw [pow_succ', mul_assoc] at h4
          omega
        -- Upper bound `|Rpoly.eval t| ≤ exp(k * (i + 2))`.
        have hR_bd : |Rpoly.eval (t : ℝ)| ≤ Real.exp ((k : ℝ) * ((i : ℝ) + 2)) := by
          dsimp only [Rpoly]
          rw [Polynomial.eval_prod, Finset.abs_prod]
          have hprod_le :
              (∏ j ∈ Finset.Icc 1 (k - 1),
                |(1 - Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X).eval (t : ℝ)|) ≤
              (t : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
            have hfact : ((k - 1).factorial : ℝ) = ∏ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) := by
              have h1 : ∀ m : ℕ, ∏ j ∈ Finset.Icc 1 m, (j : ℝ) = (m.factorial : ℝ) := by
                intro m
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
                    mul_comm]
              exact (h1 (k - 1)).symm
            have htp : (t : ℝ) ^ (k - 1) = ∏ _j ∈ Finset.Icc 1 (k - 1), (t : ℝ) := by
              rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
            rw [hfact, htp, ← Finset.prod_div_distrib]
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
            obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
            have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
            have hjt : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show j ≤ t by omega)
            simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
            rw [inv_mul_eq_div, abs_sub_comm,
              abs_of_nonneg (by rw [sub_nonneg, one_le_div hj_pos]; exact hjt)]
            linarith
          refine hprod_le.trans ?_
          have hfact_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
            have := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
            have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
                ∑ n ∈ Finset.range (k + 1), (k : ℝ) ^ n / (n.factorial : ℝ) :=
              Finset.single_le_sum (f := fun n => (k : ℝ) ^ n / (n.factorial : ℝ))
                (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
            exact hterm.trans this
          have hkm1_fact : (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) =
              (k : ℝ) ^ k / (k.factorial : ℝ) := by
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
            conv_rhs => rw [hk_eq]
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hk_eq]
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            field_simp
          have ht_r : (t : ℝ) ≤ (2 : ℝ) ^ (i + 1) * (k : ℝ) := by
            have h1 : t ≤ 2 ^ (i + 1) * k := by
              dsimp only [ki] at ht_lt_2ki
              rw [pow_succ', mul_assoc]; omega
            exact_mod_cast h1
          have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (t : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)
              ≤ ((2 : ℝ) ^ (i + 1) * (k : ℝ)) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_r _)
                  (by positivity)
            _ = ((2 : ℝ) ^ (i + 1)) ^ (k - 1) * ((k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
                rw [mul_pow, mul_div_assoc]
            _ ≤ ((2 : ℝ) ^ (i + 1)) ^ k * Real.exp (k : ℝ) := by
                rw [hkm1_fact]
                refine mul_le_mul ?_ hfact_exp (by positivity) (by positivity)
                exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le k 1)
            _ ≤ (Real.exp ((i : ℝ) + 1)) ^ k * Real.exp (k : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                refine pow_le_pow_left₀ (by positivity) ?_ k
                calc (2 : ℝ) ^ (i + 1) ≤ (Real.exp 1) ^ (i + 1) :=
                      pow_le_pow_left₀ (by norm_num) h2_le_e _
                  _ = Real.exp ((i : ℝ) + 1) := by
                      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            _ = Real.exp ((k : ℝ) * ((i : ℝ) + 2)) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        -- Upper bound the `i`-th Chebyshev factor by `exp(-k * (i + 4))`.
        have hcheb_i : |(normCheb i).eval (t : ℝ)| ≤ Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) := by
          dsimp only [normCheb]
          rw [Polynomial.eval_pow, abs_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, hui_eval]
          set u := ((D' : ℝ) + (ki i : ℝ) - 2 * (t : ℝ)) / ((D' : ℝ) - (ki i : ℝ))
          have hden : 0 < (D' : ℝ) - (ki i : ℝ) := by
            have hlt : (ki i : ℝ) < (D' : ℝ) := by exact_mod_cast hki_lt_D' hiL
            linarith
          have hu_ge : -1 ≤ u := by
            have hnum : 0 ≤ (D' : ℝ) + (ki i : ℝ) - 2 * (t : ℝ) := by
              have h1 : 2 * t ≤ D' := by dsimp only [D']; omega
              have h1r : 2 * (t : ℝ) ≤ (D' : ℝ) := by exact_mod_cast h1
              linarith [Nat.cast_nonneg (α := ℝ) (ki i)]
            linarith [div_nonneg hnum hden.le]
          have hu_le : u ≤ 1 := by
            dsimp only [u]
            rw [div_le_one hden]
            have h1 : (ki i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hki_le_t
            linarith
          have hTu_le1 : |(Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval u| ≤ 1 :=
            abs_chebyshev_T_le_one (mi i) hu_ge hu_le
          -- Lower bound `T_{m_i}(u_i(0)) ≥ e` via `arcosh(u_i(0)) ≥ √(k_i / D')`.
          have hT0_ge_e : Real.exp 1 ≤ (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i) := by
            rw [← Real.cosh_arcosh (hui0_gt1 hiL).le, Polynomial.Chebyshev.T_real_cosh]
            set y := Real.sqrt ((ki i : ℝ) / (D' : ℝ))
            have hy0 : 0 ≤ y := Real.sqrt_nonneg _
            have hy1 : y ≤ 1 := by
              dsimp only [y]
              rw [Real.sqrt_le_one, div_le_one (by dsimp only [D']; positivity)]
              exact_mod_cast (hki_lt_D' hiL).le
            have hcosh_y : Real.cosh y ≤ ui0 i := by
              refine (cosh_le_one_add_sq hy0 hy1).trans ?_
              rw [Real.sq_sqrt (by positivity)]
              dsimp only [ui0]
              have hD'_pos : (0 : ℝ) < (D' : ℝ) := by dsimp only [D']; positivity
              have hki_nn : (0 : ℝ) ≤ (ki i : ℝ) := Nat.cast_nonneg _
              rw [le_div_iff₀ hden, add_mul, one_mul, div_mul_eq_mul_div]
              have hle : (ki i : ℝ) * ((D' : ℝ) - (ki i : ℝ)) / (D' : ℝ) ≤ (ki i : ℝ) := by
                rw [div_le_iff₀ hD'_pos]; nlinarith
              linarith
            have harcosh_ge : y ≤ Real.arcosh (ui0 i) := by
              rw [← Real.arcosh_cosh hy0]
              exact (Real.arcosh_le_arcosh (by linarith [Real.one_le_cosh y])
                (by linarith [hui0_gt1 hiL])).mpr hcosh_y
            have hprod_ge2 : (2 : ℝ) ≤ (mi i : ℝ) * Real.arcosh (ui0 i) := by
              have hmi_ge : 2 * Real.sqrt ((D' : ℝ) / (ki i : ℝ)) ≤ (mi i : ℝ) := Nat.le_ceil _
              have hinv : Real.sqrt ((D' : ℝ) / (ki i : ℝ)) * y = 1 := by
                dsimp only [y]
                rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ (by positivity),
                  div_self (by positivity), Real.sqrt_one]
              calc (2 : ℝ) = (2 * Real.sqrt ((D' : ℝ) / (ki i : ℝ))) * y := by
                    rw [mul_assoc, hinv, mul_one]
                _ ≤ (mi i : ℝ) * Real.arcosh (ui0 i) :=
                    mul_le_mul hmi_ge harcosh_ge hy0 (Nat.cast_nonneg _)
            have hcosh_lb : Real.exp 1 ≤ Real.cosh ((mi i : ℝ) * Real.arcosh (ui0 i)) := by
              rw [Real.cosh_eq]
              have hexp_ge : Real.exp 2 ≤ Real.exp ((mi i : ℝ) * Real.arcosh (ui0 i)) :=
                Real.exp_le_exp.mpr hprod_ge2
              have he2 : 2 * Real.exp 1 ≤ Real.exp 2 := by
                rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
                have := Real.exp_one_gt_d9
                nlinarith
              have hpos_neg : 0 ≤ Real.exp (-((mi i : ℝ) * Real.arcosh (ui0 i))) := by positivity
              linarith
            simpa only [Int.cast_natCast] using hcosh_lb
          have hbase_le : |((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹ *
              (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval u| ≤ Real.exp (-1) := by
            have hT0_pos : 0 < (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i) :=
              lt_of_lt_of_le (Real.exp_pos 1) hT0_ge_e
            rw [abs_mul, abs_inv, abs_of_pos hT0_pos, Real.exp_neg]
            calc ((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹ *
                  |(Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval u|
                ≤ ((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hTu_le1 (inv_nonneg.mpr hT0_pos.le)
              _ = ((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹ := mul_one _
              _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) hT0_ge_e
          calc |((Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval (ui0 i))⁻¹ *
                  (Polynomial.Chebyshev.T ℝ (mi i : ℤ)).eval u| ^ ri i
              ≤ (Real.exp (-1)) ^ ri i := pow_le_pow_left₀ (abs_nonneg _) hbase_le _
            _ = Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) := by
                rw [← Real.exp_nat_mul]; congr 1; dsimp only [ri]; push_cast; ring
        -- Combine `|Rpoly| * |normCheb i| * ∏_{j ≠ i} |normCheb j| ≤ exp(-2k) ≤ exp(-k)`!
        have hprod_cheb : |(∏ j ∈ Finset.range (L + 1), normCheb j).eval (t : ℝ)| ≤
            Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) := by
          rw [Polynomial.eval_prod, Finset.abs_prod,
            ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hiL))]
          have hrest_le1 :
              (∏ j ∈ (Finset.range (L + 1)).erase i, |(normCheb j).eval (t : ℝ)|) ≤ 1 := by
            calc ∏ j ∈ (Finset.range (L + 1)).erase i, |(normCheb j).eval (t : ℝ)|
                ≤ ∏ _j ∈ (Finset.range (L + 1)).erase i, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj =>
                    hcheb_le1 j
                      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))
              _ = 1 := by simp
          calc |(normCheb i).eval (t : ℝ)| *
                ∏ j ∈ (Finset.range (L + 1)).erase i, |(normCheb j).eval (t : ℝ)|
              ≤ Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) * 1 :=
                mul_le_mul hcheb_i hrest_le1
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
            _ = Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) := mul_one _
        dsimp only [Q]
        rw [Polynomial.eval_mul, abs_mul]
        calc |Rpoly.eval (t : ℝ)| * |(∏ j ∈ Finset.range (L + 1), normCheb j).eval (t : ℝ)|
            ≤ Real.exp ((k : ℝ) * ((i : ℝ) + 2)) * Real.exp (-((k : ℝ) * ((i : ℝ) + 4))) :=
              mul_le_mul hR_bd hprod_cheb (abs_nonneg _) (by positivity)
          _ = Real.exp (-(2 * (k : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine ⟨Q, hdeg_D, hdeg_sqrt, heval0, hbound, ?_⟩
    intro y hy
    apply abs_newtonCoeff_le_two_pow
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp [heval0]
    · exact (hbound r (Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hr0, hr.trans (hy.trans hdeg_D)⟩)).trans
        (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))

end Papers.arxiv_2510_17717
