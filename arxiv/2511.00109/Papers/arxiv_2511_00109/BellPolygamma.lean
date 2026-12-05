module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Bell Polynomial Identities and Polygamma Evaluations

This module formalizes the exponential Bell polynomial identities and integer-argument polygamma,
harmonic, and Riemann zeta evaluations used to treat arbitrary denominator powers in central
binomial series (`arXiv:2511.00109v1`), proved under standard Lean axioms.

## Main declarations

- **Complete Bell polynomials & low-degree expansions**: `completeBellSeries_eq_subst_exp`,
  `completeBellPoly_eq_factorial_mul_sum`, `completeBellPoly_eq_factorial_mul_sum_field`,
  `completeBellPoly_zero'`, `completeBellPoly_one'`, `completeBellPoly_two'`,
  `completeBellPoly_three'`, `completeBellPoly_four`, `completeBellPoly_five`,
  `derivative_completeBellPoly_update_X`, `hasDerivAt_completeBellPoly_x1`,
  `hasDerivAt_completeBellPoly_comp_x1`, `deriv_completeBellPoly_x1`.
- **Polygamma difference derivative `gDeriv`**: `gDeriv`, `gDeriv_def`, `gDeriv_zero`,
  `gDeriv_succ`, `gDeriv_one`, `analyticAt_gDeriv`, `differentiableAt_gDeriv`,
  `hasDerivAt_gDeriv`, `deriv_gDeriv`, `gDeriv_eq_hurwitzZetaNat`.
- **Integer-argument evaluations**: `digamma_nat_add_one_half`, `gDeriv_one_two_mul`,
  `gDeriv_one_two_mul_sub_one`, `gDeriv_one_nat_two_mul_sub_one`,
  `hurwitzZetaNat_one_eq_riemannZeta`, `hurwitzZetaNat_nat_add_one`, `hurwitzZetaNat_one_half`,
  `hurwitzZetaNat_nat_add_one_half`, `hurwitzZetaNat_add_one_half_sub_add_one`,
  `gDeriv_two_mul`, `gDeriv_two_mul_sub_one`, `gDeriv_nat_two_mul_sub_one`.
- **Special values at `0` and `1`, zeta values, and explicit Bell expansions**:
  `gDeriv_one_zero`, `gDeriv_zero_right`, `gDeriv_one_one`, `gDeriv_one_right`,
  `riemannZeta_two_eq`, `riemannZeta_four_eq`, `riemannZeta_six_eq`,
  `gDeriv_two_zero`–`gDeriv_four_zero`, `gDeriv_two_one`–`gDeriv_four_one`,
  `bell_gDeriv_zero_zero`–`bell_gDeriv_zero_four`, `bell_gDeriv_one_zero`–`bell_gDeriv_one_four`.

## Source correspondence

From `further6.tex` (Section 5, `arXiv:2511.00109v1`):

- Eq. `(5.1)`–`(5.3)` & Table 1: `completeBellSeries_eq_subst_exp`,
  `completeBellPoly_eq_factorial_mul_sum`, `completeBellPoly_eq_factorial_mul_sum_field`,
  `Combinatorics.completeBellPoly_succ_eq_sum_choose`, `completeBellPoly_zero'`–`five`.
- Eq. `(5.6)` & `(5.19)`: `gDeriv`, `analyticAt_gDeriv`, `hasDerivAt_gDeriv`,
  `gDeriv_eq_hurwitzZetaNat`.
- Lemma 5.2, `(5.13)`–`(5.16)` & `(5.20)`–`(5.23)`: `gDeriv_one_two_mul`,
  `gDeriv_one_two_mul_sub_one`, `gDeriv_two_mul`, `gDeriv_two_mul_sub_one`,
  `hurwitzZetaNat_nat_add_one`, `hurwitzZetaNat_nat_add_one_half`,
  `hurwitzZetaNat_add_one_half_sub_add_one`.
- Corollary 5.3, `(5.24)`–`(5.25)` & `(5.26)`: `gDeriv_one_zero`, `gDeriv_zero_right`,
  `gDeriv_one_one`, `gDeriv_one_right`, `riemannZeta_two_eq`, `riemannZeta_four_eq`,
  `riemannZeta_six_eq`.
- Corollaries 5.4 & 5.5 (`(5.28)`–`(5.29)`, `(5.31)`–`(5.32)` Bell right-hand sides):
  `bell_gDeriv_zero_three`, `bell_gDeriv_zero_four`, `bell_gDeriv_one_three`,
  `bell_gDeriv_one_four`.
- Eq. `(5.33)` (Bell polynomial derivative in the first argument):
  `derivative_completeBellPoly_update_X`, `hasDerivAt_completeBellPoly_x1`,
  `hasDerivAt_completeBellPoly_comp_x1`, `deriv_completeBellPoly_x1`.

## Formalization Notes

In `further6.tex` eq. `(5.12)` (following `(3.2)`), $H_0^{(k)}$ is printed as $1$ rather than $0$;
here we use the canonical generalized harmonic numbers `Harmonic.genHarmonic` (for which
$H_0^{(k)} = 0$), matching `(5.13)`, `(5.15)`, and `(5.20)` at $m = 0$. Similarly, eq. `(5.2)`
prints $j_1$ in place of $j_1!$ in the denominator.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_00109

open Complex Finset Real
open scoped Nat

/-! ### Complete Bell Polynomials, Comtet Form, Low Degrees, and Derivative in `x₁` -/

section BellIdentities

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating identity for complete exponential Bell polynomials over any
commutative $\mathbb{Q}$-algebra. -/
theorem completeBellSeries_eq_subst_exp (x : ℕ → R) :
    (PowerSeries.exp R).subst (PowerSeries.expGenSeries x) = PowerSeries.completeBellSeries x :=
  PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries x

private lemma le_div_of_mul_le_sum {n : ℕ} {i : Finset.Icc 1 n}
    (l : Finset.Icc 1 n → ℕ) (hsum : ∑ j : Finset.Icc 1 n, j.1 * l j = n) :
    l i ≤ n / i.1 := by
  have hi1 : 0 < i.1 := (Finset.mem_Icc.mp i.2).1
  have hle : i.1 * l i ≤ ∑ j : Finset.Icc 1 n, j.1 * l j :=
    Finset.single_le_sum (f := fun j : Finset.Icc 1 n ↦ j.1 * l j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  rw [hsum] at hle
  exact (Nat.le_div_iff_mul_le hi1).mpr (by simpa [Nat.mul_comm] using hle)

/-- Explicit Comtet multinomial expansion of the $n$-th complete exponential Bell polynomial over
any commutative $\mathbb{Q}$-algebra for $n \ge 1$. -/
theorem completeBellPoly_eq_factorial_mul_sum {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    Combinatorics.completeBellPoly n x =
      (n.factorial : R) *
        ∑ l ∈ (Fintype.piFinset fun i : Finset.Icc 1 n ↦ Finset.range (n / i.1 + 1)).filter
            (fun l ↦ ∑ i : Finset.Icc 1 n, i.1 * l i = n),
          ∏ i : Finset.Icc 1 n,
            algebraMap ℚ R (((l i).factorial : ℚ)⁻¹) *
              (algebraMap ℚ R ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i := by
  rw [Combinatorics.completeBellPoly_eq_sum_piAntidiag hn x, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun l _ ↦ ?_
  · ext l
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le (le_div_of_mul_le_sum l h2), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le
        ((Nat.lt_succ_iff.mp (h1 i)).trans (Nat.div_le_self n i.1)), h2⟩⟩
  · rw [Finset.prod_mul_distrib, ← map_prod (algebraMap ℚ R), ← mul_assoc,
      show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
      div_eq_mul_inv, ← Finset.prod_inv_distrib]

/-- Explicit Comtet multinomial expansion of the $n$-th complete exponential Bell polynomial over
any field of characteristic zero for $n \ge 1$. -/
theorem completeBellPoly_eq_factorial_mul_sum_field {K : Type*} [Field K] [Algebra ℚ K]
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ → K) :
    Combinatorics.completeBellPoly n x =
      (n.factorial : K) *
        ∑ l ∈ (Fintype.piFinset fun i : Finset.Icc 1 n ↦ Finset.range (n / i.1 + 1)).filter
            (fun l ↦ ∑ i : Finset.Icc 1 n, i.1 * l i = n),
          ∏ i : Finset.Icc 1 n,
            ((x i.1 / (i.1.factorial : K)) ^ l i / ((l i).factorial : K)) := by
  rw [completeBellPoly_eq_factorial_mul_sum hn x]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_inv₀, map_natCast, map_inv₀, map_natCast]
  ring

/-- Zeroth complete Bell polynomial: $B_0(x) = 1$. -/
theorem completeBellPoly_zero' (x : ℕ → R) : Combinatorics.completeBellPoly 0 x = 1 :=
  Combinatorics.completeBellPoly_zero x

/-- First complete Bell polynomial: $B_1(x) = x_1$. -/
theorem completeBellPoly_one' (x : ℕ → R) : Combinatorics.completeBellPoly 1 x = x 1 :=
  Combinatorics.completeBellPoly_one x

/-- Second complete Bell polynomial: $B_2(x) = x_1^2 + x_2$. -/
theorem completeBellPoly_two' (x : ℕ → R) :
    Combinatorics.completeBellPoly 2 x = x 1 ^ 2 + x 2 := by
  rw [Combinatorics.completeBellPoly_two, add_comm]

/-- Third complete Bell polynomial: $B_3(x) = x_1^3 + 3 x_1 x_2 + x_3$. -/
theorem completeBellPoly_three' (x : ℕ → R) :
    Combinatorics.completeBellPoly 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [Combinatorics.completeBellPoly_three]; ring

/-- Fourth complete Bell polynomial:
$B_4(x) = x_1^4 + 6 x_1^2 x_2 + 4 x_1 x_3 + 3 x_2^2 + x_4$. -/
theorem completeBellPoly_four (x : ℕ → R) :
    Combinatorics.completeBellPoly 4 x =
      x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 + 4 * x 1 * x 3 + 3 * x 2 ^ 2 + x 4 := by
  rw [Combinatorics.completeBellPoly_succ_eq_sum_choose 3 x,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_self,
    show Nat.choose 3 2 = 3 from rfl,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
    Combinatorics.completeBellPoly_two, Combinatorics.completeBellPoly_three]
  ring

/-- Fifth complete Bell polynomial:
$B_5(x) = x_1^5 + 10 x_1^3 x_2 + 15 x_1 x_2^2 + 10 x_1^2 x_3 + 10 x_2 x_3 + 5 x_1 x_4 + x_5$. -/
theorem completeBellPoly_five (x : ℕ → R) :
    Combinatorics.completeBellPoly 5 x =
      x 1 ^ 5 + 10 * x 1 ^ 3 * x 2 + 15 * x 1 * x 2 ^ 2 + 10 * x 1 ^ 2 * x 3 +
        10 * x 2 * x 3 + 5 * x 1 * x 4 + x 5 := by
  rw [Combinatorics.completeBellPoly_succ_eq_sum_choose 4 x,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_self,
    show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
    Combinatorics.completeBellPoly_two, Combinatorics.completeBellPoly_three,
    completeBellPoly_four]
  ring

private lemma succ_choose_mul_sub_eq (p j : ℕ) :
    (p + 1).choose (j + 1) * (p - j) = (p + 1) * p.choose (j + 1) := by
  apply Nat.mul_right_cancel (Nat.succ_pos j)
  calc
    (p + 1).choose (j + 1) * (p - j) * (j + 1)
      = ((p + 1).choose (j + 1) * (j + 1)) * (p - j) := by ring
    _ = ((p + 1) * p.choose j) * (p - j) := by rw [Nat.add_one_mul_choose_eq]
    _ = (p + 1) * (p.choose j * (p - j)) := by ring
    _ = (p + 1) * (p.choose (j + 1) * (j + 1)) := by rw [← Nat.choose_succ_right_eq]
    _ = (p + 1) * p.choose (j + 1) * (j + 1) := by ring

/-- Formal partial derivative of the $(p+1)$-st complete exponential Bell polynomial with respect
to the first indeterminate $x_1$:
$\frac{\partial}{\partial x_1} B_{p+1}(x_1, x_2, \dots) = (p + 1) B_p(x_1, x_2, \dots)$. -/
theorem derivative_completeBellPoly_update_X (p : ℕ) (x : ℕ → R) :
    Polynomial.derivative
        (Combinatorics.completeBellPoly (p + 1)
          (Function.update (fun i ↦ Polynomial.C (x i)) 1 Polynomial.X)) =
      ((p + 1 : ℕ) : Polynomial R) *
        Combinatorics.completeBellPoly p
          (Function.update (fun i ↦ Polynomial.C (x i)) 1 Polynomial.X) := by
  let y : ℕ → Polynomial R := Function.update (fun i ↦ Polynomial.C (x i)) 1 Polynomial.X
  change Polynomial.derivative (Combinatorics.completeBellPoly (p + 1) y) =
    ((p + 1 : ℕ) : Polynomial R) * Combinatorics.completeBellPoly p y
  have hy1 : y 1 = Polynomial.X := by simp [y]
  have hy_const : ∀ j : ℕ, 2 ≤ j → Polynomial.derivative (y j) = 0 := fun j hj ↦ by
    simp [y, show j ≠ 1 by omega]
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero =>
      rw [zero_add, Combinatorics.completeBellPoly_one, Combinatorics.completeBellPoly_zero, hy1]
      simp
    | succ q =>
      rw [Combinatorics.completeBellPoly_succ_eq_sum_choose (q + 1) y,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        zero_add, hy1, map_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        map_sum]
      have hih_top := ih q (Nat.lt_succ_self q)
      have hsum :
          (∑ j ∈ Finset.range (q + 1),
              Polynomial.derivative
                (((q + 1).choose (j + 1) : Polynomial R) * y (j + 2) *
                  Combinatorics.completeBellPoly (q + 1 - (j + 1)) y)) =
            ((q + 1 : ℕ) : Polynomial R) *
              ∑ j ∈ Finset.range (q + 1),
                ((q.choose (j + 1) : Polynomial R) * y (j + 2) *
                  Combinatorics.completeBellPoly (q - (j + 1)) y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjq : j < q + 1 := Finset.mem_range.mp hj
        have hderiv_c : Polynomial.derivative (((q + 1).choose (j + 1) : Polynomial R) *
            y (j + 2)) = 0 := by
          rw [← Polynomial.C_eq_natCast, Polynomial.derivative_C_mul, hy_const (j + 2) (by omega),
            mul_zero]
        rw [Polynomial.derivative_mul, hderiv_c, zero_mul, zero_add]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjq) with hj_eq | hlt
        · subst hj_eq
          simp
        · have hsub : q + 1 - (j + 1) = (q - 1 - j) + 1 := by omega
          have hsub' : q - (j + 1) = q - 1 - j := by omega
          rw [hsub, ih (q - 1 - j) (by omega), hsub']
          have hcoeffR : (((q + 1).choose (j + 1) : Polynomial R) *
              ((q - 1 - j + 1 : ℕ) : Polynomial R)) =
              ((q + 1 : ℕ) : Polynomial R) * (q.choose (j + 1) : Polynomial R) := by
            rw [show q - 1 - j + 1 = q - j by omega, ← Nat.cast_mul, succ_choose_mul_sub_eq,
              Nat.cast_mul]
          calc
            ((q + 1).choose (j + 1) : Polynomial R) * y (j + 2) *
                (((q - 1 - j + 1 : ℕ) : Polynomial R) *
                  Combinatorics.completeBellPoly (q - 1 - j) y)
              = (((q + 1).choose (j + 1) : Polynomial R) * ((q - 1 - j + 1 : ℕ) : Polynomial R)) *
                  (y (j + 2) * Combinatorics.completeBellPoly (q - 1 - j) y) := by ring
            _ = _ := by rw [hcoeffR]; ring
      rw [hih_top, hsum]
      have hbell_q : Combinatorics.completeBellPoly (q + 1) y =
          (∑ j ∈ Finset.range (q + 1),
              ((q.choose (j + 1) : Polynomial R) * y (j + 2) *
                Combinatorics.completeBellPoly (q - (j + 1)) y)) +
            Polynomial.X * Combinatorics.completeBellPoly q y := by
        rw [Combinatorics.completeBellPoly_succ_eq_sum_choose q y, Finset.sum_range_succ',
          Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, hy1,
          Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q),
          Nat.cast_zero, zero_mul, zero_mul, add_zero]
      rw [show ((q + 1 + 1 : ℕ) : Polynomial R) = ((q + 1 : ℕ) : Polynomial R) + 1 by
        push_cast; ring]
      linear_combination -(((q + 1 : ℕ) : Polynomial R) * hbell_q)

/-- Analytic derivative of the $(p+1)$-st complete exponential Bell polynomial with respect to its
first argument $x_1$ over any normed $\mathbb{Q}$-algebra field. -/
theorem hasDerivAt_completeBellPoly_x1 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (p : ℕ) (x : ℕ → 𝕜) (u : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ Combinatorics.completeBellPoly (p + 1) (Function.update x 1 t))
      (((p + 1 : ℕ) : 𝕜) * Combinatorics.completeBellPoly p (Function.update x 1 u)) u := by
  let P : Polynomial 𝕜 :=
    Combinatorics.completeBellPoly (p + 1)
      (Function.update (fun i ↦ Polynomial.C (x i)) 1 Polynomial.X)
  have hP_eval : ∀ t : 𝕜,
      Combinatorics.completeBellPoly (p + 1) (Function.update x 1 t) = P.eval t := fun t ↦ by
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom,
      Combinatorics.map_completeBellPoly (Polynomial.evalRingHom t)]
    refine Combinatorics.completeBellPoly_congr fun m _ _ ↦ ?_
    by_cases hm : m = 1 <;> simp [hm]
  have hd := P.hasDerivAt u
  have hd_val : P.derivative.eval u =
      ((p + 1 : ℕ) : 𝕜) * Combinatorics.completeBellPoly p (Function.update x 1 u) := by
    dsimp [P]
    rw [derivative_completeBellPoly_update_X, Polynomial.eval_mul, Polynomial.eval_natCast,
      ← Polynomial.coe_evalRingHom, Combinatorics.map_completeBellPoly (Polynomial.evalRingHom u)]
    congr 1
    refine Combinatorics.completeBellPoly_congr fun m _ _ ↦ ?_
    by_cases hm : m = 1 <;> simp [hm]
  rw [hd_val] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hP_eval)

/-- Chain-rule derivative of the $(p+1)$-st complete exponential Bell polynomial when the first
argument varies as a differentiable function `f t`. -/
theorem hasDerivAt_completeBellPoly_comp_x1 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (p : ℕ) (x : ℕ → 𝕜) {f : 𝕜 → 𝕜} {f' t₀ : 𝕜} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t : 𝕜 ↦ Combinatorics.completeBellPoly (p + 1) (Function.update x 1 (f t)))
      (((p + 1 : ℕ) : 𝕜) * Combinatorics.completeBellPoly p (Function.update x 1 (f t₀)) * f')
      t₀ :=
  (hasDerivAt_completeBellPoly_x1 p x (f t₀)).comp t₀ hf

/-- `deriv` form of `hasDerivAt_completeBellPoly_x1`. -/
theorem deriv_completeBellPoly_x1 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Algebra ℚ 𝕜] (p : ℕ) (x : ℕ → 𝕜) (u : 𝕜) :
    deriv (fun t : 𝕜 ↦ Combinatorics.completeBellPoly (p + 1) (Function.update x 1 t)) u =
      ((p + 1 : ℕ) : 𝕜) * Combinatorics.completeBellPoly p (Function.update x 1 u) :=
  (hasDerivAt_completeBellPoly_x1 p x u).deriv

end BellIdentities

/-! ### The Function `gDeriv k z`, Analyticity, and Hurwitz Bridge -/

section GDeriv

/-- Scaled polygamma difference
$g^{(k)}(z) = 2^{-k} (\psi^{(k-1)}(\frac{z+1}{2}) - \psi^{(k-1)}(\frac{z+2}{2}))$ for $k \ge 1$
(and $0$ at $k = 0$). -/
def gDeriv (k : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then 0
  else (2 : ℂ)⁻¹ ^ k *
    (Complex.polygamma (k - 1) ((z + 1) / 2) - Complex.polygamma (k - 1) ((z + 2) / 2))

/-- Definitional unfolding of `gDeriv`. -/
theorem gDeriv_def (k : ℕ) (z : ℂ) :
    gDeriv k z =
      if k = 0 then 0
      else (2 : ℂ)⁻¹ ^ k *
        (Complex.polygamma (k - 1) ((z + 1) / 2) - Complex.polygamma (k - 1) ((z + 2) / 2)) := by
  rfl

/-- Zeroth value `gDeriv 0 z = 0`. -/
@[simp, grind =]
theorem gDeriv_zero (z : ℂ) : gDeriv 0 z = 0 := by simp [gDeriv_def]

/-- Successor evaluation of `gDeriv`:
$g^{(k+1)}(z) = 2^{-(k+1)} (\psi^{(k)}(\frac{z+1}{2}) - \psi^{(k)}(\frac{z+2}{2}))$. -/
@[simp, grind =]
theorem gDeriv_succ (k : ℕ) (z : ℂ) :
    gDeriv (k + 1) z = (2 : ℂ)⁻¹ ^ (k + 1) *
      (Complex.polygamma k ((z + 1) / 2) - Complex.polygamma k ((z + 2) / 2)) := by
  simp [gDeriv_def]

/-- First-order digamma difference formula:
$g^{(1)}(z) = \frac{1}{2} (\psi(\frac{z+1}{2}) - \psi(\frac{z+2}{2}))$. -/
theorem gDeriv_one (z : ℂ) :
    gDeriv 1 z = (2 : ℂ)⁻¹ *
      (Complex.digamma ((z + 1) / 2) - Complex.digamma ((z + 2) / 2)) := by
  rw [gDeriv_def]
  simp [Complex.polygamma_zero]

private lemma half_add_one_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) (m : ℕ) :
    (z + 1) / 2 + (m : ℂ) ≠ 0 := by
  intro h; apply hz (2 * m); push_cast; linear_combination 2 * h

private lemma half_add_two_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) (m : ℕ) :
    (z + 2) / 2 + (m : ℂ) ≠ 0 := by
  intro h; apply hz (2 * m + 1); push_cast; linear_combination 2 * h

/-- Analyticity of `gDeriv k` away from negative integers. -/
theorem analyticAt_gDeriv (k : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) :
    AnalyticAt ℂ (gDeriv k) z := by
  cases k with
  | zero =>
    simpa [funext gDeriv_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z)
  | succ k =>
    have hlin1 : AnalyticAt ℂ (fun w : ℂ ↦ (w + 1) / 2) z := by fun_prop
    have hlin2 : AnalyticAt ℂ (fun w : ℂ ↦ (w + 2) / 2) z := by fun_prop
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.polygamma k ((w + 1) / 2)) z :=
      (Complex.analyticAt_polygamma k (half_add_one_ne_neg_nat hz)).comp
        (f := fun w : ℂ ↦ (w + 1) / 2) hlin1
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.polygamma k ((w + 2) / 2)) z :=
      (Complex.analyticAt_polygamma k (half_add_two_ne_neg_nat hz)).comp
        (f := fun w : ℂ ↦ (w + 2) / 2) hlin2
    have hcomb : AnalyticAt ℂ (fun w : ℂ ↦
        (2 : ℂ)⁻¹ ^ (k + 1) *
          (Complex.polygamma k ((w + 1) / 2) - Complex.polygamma k ((w + 2) / 2))) z :=
      analyticAt_const.mul (h1.sub h2)
    exact hcomb.congr (Filter.Eventually.of_forall fun w ↦ (gDeriv_succ k w).symm)

/-- Complex differentiability of `gDeriv k` away from negative integers. -/
theorem differentiableAt_gDeriv (k : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) :
    DifferentiableAt ℂ (gDeriv k) z :=
  (analyticAt_gDeriv k hz).differentiableAt

/-- Derivative shift relation $\frac{d}{dz} g^{(k+1)}(z) = g^{(k+2)}(z)$ away from negative
integers. -/
theorem hasDerivAt_gDeriv (k : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) :
    HasDerivAt (gDeriv (k + 1)) (gDeriv (k + 2) z) z := by
  have hl1 : HasDerivAt (fun w : ℂ ↦ (w + 1) / 2) (2 : ℂ)⁻¹ z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' z).add_const (1 : ℂ)).mul_const (2 : ℂ)⁻¹
  have hl2 : HasDerivAt (fun w : ℂ ↦ (w + 2) / 2) (2 : ℂ)⁻¹ z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' z).add_const (2 : ℂ)).mul_const (2 : ℂ)⁻¹
  have hp1 : HasDerivAt (Complex.polygamma k) (Complex.polygamma (k + 1) ((z + 1) / 2))
      ((z + 1) / 2) := by
    rw [Complex.polygamma_succ]
    exact (Complex.differentiableAt_polygamma k (half_add_one_ne_neg_nat hz)).hasDerivAt
  have hp2 : HasDerivAt (Complex.polygamma k) (Complex.polygamma (k + 1) ((z + 2) / 2))
      ((z + 2) / 2) := by
    rw [Complex.polygamma_succ]
    exact (Complex.differentiableAt_polygamma k (half_add_two_ne_neg_nat hz)).hasDerivAt
  have hdiff := ((hp1.comp z hl1).sub (hp2.comp z hl2)).const_mul ((2 : ℂ)⁻¹ ^ (k + 1))
  refine (hdiff.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (gDeriv_succ k w).symm)).congr_deriv ?_
  rw [gDeriv_succ, pow_succ]
  ring

/-- `deriv` form of `hasDerivAt_gDeriv`. -/
theorem deriv_gDeriv (k : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) :
    deriv (gDeriv (k + 1)) z = gDeriv (k + 2) z :=
  (hasDerivAt_gDeriv k hz).deriv

/-- Hurwitz zeta expression for `gDeriv k z` when $k \ge 2$ and $z$ avoids negative integers. -/
theorem gDeriv_eq_hurwitzZetaNat {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ∀ m : ℕ, z + (m : ℂ) + 1 ≠ 0) :
    gDeriv k z = ((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
      (SelbergClass.hurwitzZetaNat k ((z + 1) / 2) -
        SelbergClass.hurwitzZetaNat k ((z + 2) / 2)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hj1 : 1 ≤ j + 1 := by omega
  rw [gDeriv_succ, SelbergClass.polygamma_eq_hurwitzZetaNat hj1 (half_add_one_ne_neg_nat hz),
    SelbergClass.polygamma_eq_hurwitzZetaNat hj1 (half_add_two_ne_neg_nat hz)]
  have hpow : (-1 : ℂ) ^ (j + 2) * (2 : ℂ)⁻¹ ^ (j + 2) = ((-1 : ℂ) / 2) ^ (j + 2) := by
    rw [← mul_pow, neg_one_mul, inv_eq_one_div, neg_div]
  rw [show j + 1 + 1 = j + 2 from rfl, show j + 2 - 1 = j + 1 from rfl]
  calc
    (2 : ℂ)⁻¹ ^ (j + 2) *
        ((-1 : ℂ) ^ (j + 2) * ((j + 1).factorial : ℂ) *
            SelbergClass.hurwitzZetaNat (j + 2) ((z + 1) / 2) -
          (-1 : ℂ) ^ (j + 2) * ((j + 1).factorial : ℂ) *
            SelbergClass.hurwitzZetaNat (j + 2) ((z + 2) / 2))
      = ((-1 : ℂ) ^ (j + 2) * (2 : ℂ)⁻¹ ^ (j + 2)) * ((j + 1).factorial : ℂ) *
          (SelbergClass.hurwitzZetaNat (j + 2) ((z + 1) / 2) -
            SelbergClass.hurwitzZetaNat (j + 2) ((z + 2) / 2)) := by ring
    _ = _ := by rw [hpow]

end GDeriv

/-! ### Integer-Argument Digamma, Hurwitz Zeta, and `gDeriv` Evaluations -/

section IntegerEvaluations

private lemma two_mul_nat_add_half_ne_neg_nat (m k : ℕ) :
    2 * ((m : ℂ) + 1 / 2) ≠ -(k : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
    Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re, zero_mul, sub_zero,
    Complex.neg_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]

private lemma complex_log_two_eq_ofReal : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp

/-- Half-integer digamma formula:
$\psi(m + \frac{1}{2}) = 2 H_{2m} - H_m - 2 \log 2 - \gamma$ for all $m \in \mathbb{N}$. -/
theorem digamma_nat_add_one_half (m : ℕ) :
    Complex.digamma ((m : ℂ) + 1 / 2) =
      2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) -
        (Real.eulerMascheroniConstant : ℂ) := by
  have hdup := Complex.digamma_two_mul (two_mul_nat_add_half_ne_neg_nat m)
  rw [show 2 * ((m : ℂ) + 1 / 2) = ((2 * m : ℕ) : ℂ) + 1 by push_cast; ring,
    show ((m : ℂ) + 1 / 2) + 1 / 2 = (m : ℂ) + 1 by ring,
    Complex.digamma_nat_add_one (2 * m), Complex.digamma_nat_add_one m,
    complex_log_two_eq_ofReal] at hdup
  linear_combination -2 * hdup

/-- First-order `gDeriv` at even non-negative integers:
$g^{(1)}(2m) = H_{2m} - H_m - \log 2$. -/
theorem gDeriv_one_two_mul (m : ℕ) :
    gDeriv 1 (2 * m) = (harmonic (2 * m) - harmonic m - Real.log 2 : ℂ) := by
  rw [gDeriv_one, show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring,
    show (2 * (m : ℂ) + 2) / 2 = (m : ℂ) + 1 by ring,
    digamma_nat_add_one_half m, Complex.digamma_nat_add_one m]
  ring

/-- First-order `gDeriv` at positive odd integers (`2 * (m : ℂ) - 1`):
$g^{(1)}(2m - 1) = -(H_{2m} - H_m - \log 2) - \frac{1}{2m}$ for $m \ge 1$. -/
theorem gDeriv_one_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    gDeriv 1 (2 * m - 1) =
      -((harmonic (2 * m) - harmonic m - Real.log 2 : ℂ)) - 1 / (2 * (m : ℂ)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [gDeriv_one,
    show (2 * ((q + 1 : ℕ) : ℂ) - 1 + 1) / 2 = (q : ℂ) + 1 by push_cast; ring,
    show (2 * ((q + 1 : ℕ) : ℂ) - 1 + 2) / 2 = ((q + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    Complex.digamma_nat_add_one q, digamma_nat_add_one_half (q + 1)]
  have hh : (harmonic (q + 1) : ℂ) = (harmonic q : ℂ) + 1 / ((q : ℂ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  push_cast at hh ⊢
  rw [hh]
  field_simp
  ring

/-- First-order `gDeriv` at positive odd integers (`((2 * m - 1 : ℕ) : ℂ)` form). -/
theorem gDeriv_one_nat_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    gDeriv 1 ((2 * m - 1 : ℕ) : ℂ) =
      -((harmonic (2 * m) - harmonic m - Real.log 2 : ℂ)) - 1 / (2 * (m : ℂ)) := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  exact gDeriv_one_two_mul_sub_one hm

/-- Agreement of `SelbergClass.hurwitzZetaNat k 1` with `riemannZeta k` for $k \ge 2$. -/
theorem hurwitzZetaNat_one_eq_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    SelbergClass.hurwitzZetaNat k 1 = riemannZeta k := by
  have hre : (1 : ℝ) < ((k : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, SelbergClass.hurwitzZetaNat_def]
  exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]

/-- Integer-shift Hurwitz zeta identity:
$\zeta(k, m + 1) = \zeta(k) - H_m^{(k)}$ for $k \ge 2$ and $m \in \mathbb{N}$. -/
theorem hurwitzZetaNat_nat_add_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1) =
      riemannZeta k - (Harmonic.genHarmonic m k : ℂ) := by
  have hshift := SelbergClass.hurwitzZetaNat_add_nat hk 1 m
  rw [hurwitzZetaNat_one_eq_riemannZeta hk] at hshift
  have hsum : (∑ j ∈ Finset.range m, (1 : ℂ) / ((j : ℂ) + 1) ^ k) =
      (Harmonic.genHarmonic m k : ℂ) := by
    rw [Harmonic.genHarmonic_natCast_eq_sum_range]; push_cast; rfl
  rw [hsum, add_comm (1 : ℂ) (m : ℂ)] at hshift
  linear_combination -hshift

/-- Half-argument Hurwitz zeta identity $\zeta(k, \frac{1}{2}) = (2^k - 1)\zeta(k)$ for $k \ge 2$.
-/
theorem hurwitzZetaNat_one_half {k : ℕ} (hk : 2 ≤ k) :
    SelbergClass.hurwitzZetaNat k (1 / 2) = ((2 : ℂ) ^ k - 1) * riemannZeta k := by
  have hm1 : 1 ≤ k - 1 := by omega
  have hkm : k - 1 + 1 = k := by omega
  have hne : ∀ c : ℂ, 0 < c.re → ∀ n : ℕ, c + n ≠ 0 := fun c hc n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdup := Complex.two_pow_mul_polygamma_two_mul hm1
    (hne (2 * (1 / 2 : ℂ)) (by norm_num))
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    hkm, SelbergClass.polygamma_eq_hurwitzZetaNat hm1 (hne 1 one_pos),
    SelbergClass.polygamma_eq_hurwitzZetaNat hm1 (hne (1 / 2) (by norm_num)), hkm] at hdup
  have hfac : ((-1 : ℂ) ^ k * ((k - 1).factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hzeta : (2 : ℂ) ^ k * SelbergClass.hurwitzZetaNat k 1 =
      SelbergClass.hurwitzZetaNat k (1 / 2) + SelbergClass.hurwitzZetaNat k 1 :=
    mul_left_cancel₀ hfac (by linear_combination hdup)
  rw [hurwitzZetaNat_one_eq_riemannZeta hk] at hzeta
  linear_combination -hzeta

/-- Half-integer-shift Hurwitz zeta identity:
$\zeta(k, m + \frac{1}{2}) = (2^k - 1)\zeta(k) - (2^k H_{2m}^{(k)} - H_m^{(k)})$ for $k \ge 2$
and $m \in \mathbb{N}$. -/
theorem hurwitzZetaNat_nat_add_one_half {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2) =
      ((2 : ℂ) ^ k - 1) * riemannZeta k -
        ((2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ) -
          (Harmonic.genHarmonic m k : ℂ)) := by
  have hshift := SelbergClass.hurwitzZetaNat_add_nat hk (1 / 2 : ℂ) m
  rw [hurwitzZetaNat_one_half hk, add_comm (1 / 2 : ℂ) (m : ℂ)] at hshift
  have hsum : (∑ j ∈ Finset.range m, (1 : ℂ) / ((j : ℂ) + 1 / 2) ^ k) =
      (2 : ℂ) ^ k * (Harmonic.oddHarmonic m k : ℂ) := by
    rw [Harmonic.oddHarmonic_natCast_eq_sum_range]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) + 1 / 2 = (2 * (j : ℂ) + 1) / 2 by ring, div_pow, one_div_div, mul_one_div]
  have hdyad := congrArg (fun x : ℝ ↦ ((2 : ℂ) ^ k * (x : ℂ)))
    (Harmonic.genHarmonic_two_mul m (k : ℝ))
  have hpow2 : (2 : ℂ) ^ k * (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero k (by norm_num))
  have hdyad' : (2 : ℂ) ^ k * (Harmonic.oddHarmonic m k : ℂ) =
      (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ) - (Harmonic.genHarmonic m k : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul] at hdyad
    calc
      (2 : ℂ) ^ k * (Harmonic.oddHarmonic m k : ℂ)
        = (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ) -
            ((2 : ℂ) ^ k * (((2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ)) *
              (Harmonic.genHarmonic m k : ℂ) := by
          linear_combination -hdyad
      _ = (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ) -
            (Harmonic.genHarmonic m k : ℂ) := by rw [hpow2, one_mul]
  rw [hsum, hdyad'] at hshift
  linear_combination -hshift

/-- Difference of half-integer and integer Hurwitz zeta values for $k \ge 2$ and
$m \in \mathbb{N}$:
$\zeta(k, m + \frac{1}{2}) - \zeta(k, m + 1) =
(2^k - 2)\zeta(k) + 2 H_m^{(k)} - 2^k H_{2m}^{(k)}$. -/
theorem hurwitzZetaNat_add_one_half_sub_add_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2) -
        SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1) =
      ((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
        (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ) := by
  rw [hurwitzZetaNat_nat_add_one_half hk m, hurwitzZetaNat_nat_add_one hk m]
  ring

private lemma inv_two_pow_mul_two {k : ℕ} :
    (2 : ℂ)⁻¹ ^ k * 2 = (2 : ℂ) ^ (1 - (k : ℤ)) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℂ)⁻¹ k, inv_zpow, zpow_sub₀ h2, zpow_one, zpow_natCast]
  ring

/-- Even-integer evaluation of `gDeriv k` for $k \ge 2$ and $m \in \mathbb{N}$:
$\frac{(-1)^k g^{(k)}(2m)}{(k-1)!} =
(1 - 2^{1-k})\zeta(k) + 2^{1-k} H_m^{(k)} - H_{2m}^{(k)}$. -/
theorem gDeriv_two_mul {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (-1 : ℂ) ^ k * gDeriv k (2 * m) / ((k - 1).factorial : ℂ) =
      (1 - (2 : ℂ) ^ (1 - (k : ℤ))) * riemannZeta k +
        (2 : ℂ) ^ (1 - (k : ℤ)) * (Harmonic.genHarmonic m k : ℂ) -
        (Harmonic.genHarmonic (2 * m) k : ℂ) := by
  have hz : ∀ n : ℕ, (2 * (m : ℂ)) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  rw [gDeriv_eq_hurwitzZetaNat hk hz, show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring,
    show (2 * (m : ℂ) + 2) / 2 = (m : ℂ) + 1 by ring,
    hurwitzZetaNat_add_one_half_sub_add_one hk m]
  have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℂ) ^ k * ((-1 : ℂ) / 2) ^ k = (2 : ℂ)⁻¹ ^ k := by
    rw [← mul_pow, show (-1 : ℂ) * ((-1 : ℂ) / 2) = (2 : ℂ)⁻¹ by ring]
  have hcancel : (2 : ℂ)⁻¹ ^ k * (2 : ℂ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow]
  have h2pow : (2 : ℂ)⁻¹ ^ k * 2 = (2 : ℂ) ^ (1 - (k : ℤ)) := inv_two_pow_mul_two
  have h1 :
      (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
          (((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
            (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ))) / ((k - 1).factorial : ℂ) =
        (2 : ℂ)⁻¹ ^ k *
          (((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
            (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ)) := by
    calc
      (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
            (((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
              (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ))) / ((k - 1).factorial : ℂ)
        = ((-1 : ℂ) ^ k * ((-1 : ℂ) / 2) ^ k) *
            (((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
              (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ)) *
            (((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) := by ring
      _ = (2 : ℂ)⁻¹ ^ k *
            (((2 : ℂ) ^ k - 2) * riemannZeta k + 2 * (Harmonic.genHarmonic m k : ℂ) -
              (2 : ℂ) ^ k * (Harmonic.genHarmonic (2 * m) k : ℂ)) := by
          rw [hsign, div_self hfac, mul_one]
  rw [h1]
  linear_combination (riemannZeta k - (Harmonic.genHarmonic (2 * m) k : ℂ)) * hcancel +
    ((Harmonic.genHarmonic m k : ℂ) - riemannZeta k) * h2pow

/-- Odd-integer evaluation of `gDeriv k` (`2 * (m : ℂ) - 1` form) for $k \ge 2$ and $m \ge 1$:
$\frac{(-1)^k g^{(k)}(2m - 1)}{(k-1)!} =
(2^{1-k} - 1)\zeta(k) - 2^{1-k} H_m^{(k)} + H_{2m}^{(k)} + \frac{1}{(2m)^k}$. -/
theorem gDeriv_two_mul_sub_one {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℂ) ^ k * gDeriv k (2 * m - 1) / ((k - 1).factorial : ℂ) =
      ((2 : ℂ) ^ (1 - (k : ℤ)) - 1) * riemannZeta k -
        (2 : ℂ) ^ (1 - (k : ℤ)) * (Harmonic.genHarmonic m k : ℂ) +
        (Harmonic.genHarmonic (2 * m) k : ℂ) + 1 / (2 * (m : ℂ)) ^ k := by
  have hz : ∀ n : ℕ, (2 * (m : ℂ) - 1) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Complex.zero_re] at hr
    have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz2m : ∀ n : ℕ, (2 * (m : ℂ)) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, zero_mul, sub_zero, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hsum := gDeriv_two_mul hk m
  rw [gDeriv_eq_hurwitzZetaNat hk hz2m, show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring,
    show (2 * (m : ℂ) + 2) / 2 = (m : ℂ) + 1 by ring] at hsum
  rw [gDeriv_eq_hurwitzZetaNat hk hz, show (2 * (m : ℂ) - 1 + 1) / 2 = (m : ℂ) by ring,
    show (2 * (m : ℂ) - 1 + 2) / 2 = (m : ℂ) + 1 / 2 by ring,
    SelbergClass.hurwitzZetaNat_add_one hk (m : ℂ)]
  have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℂ) ^ k * ((-1 : ℂ) / 2) ^ k = (2 : ℂ)⁻¹ ^ k := by
    rw [← mul_pow, show (-1 : ℂ) * ((-1 : ℂ) / 2) = (2 : ℂ)⁻¹ by ring]
  have h2m_pow : (2 : ℂ)⁻¹ ^ k * (1 / (m : ℂ) ^ k) = 1 / (2 * (m : ℂ)) ^ k := by
    rw [mul_one_div, inv_eq_one_div, one_div_pow, div_div, ← mul_pow]
  have hred :
      (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
          (1 / (m : ℂ) ^ k + SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1) -
            SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2))) / ((k - 1).factorial : ℂ) =
        1 / (2 * (m : ℂ)) ^ k -
          (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
            (SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2) -
              SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1))) / ((k - 1).factorial : ℂ) := by
    calc
      (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
            (1 / (m : ℂ) ^ k + SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1) -
              SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2))) / ((k - 1).factorial : ℂ)
        = ((-1 : ℂ) ^ k * ((-1 : ℂ) / 2) ^ k) * (1 / (m : ℂ) ^ k) *
            (((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) -
            (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
              (SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2) -
                SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1))) / ((k - 1).factorial : ℂ) := by ring
      _ = 1 / (2 * (m : ℂ)) ^ k -
            (-1 : ℂ) ^ k * (((-1 : ℂ) / 2) ^ k * ((k - 1).factorial : ℂ) *
              (SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1 / 2) -
                SelbergClass.hurwitzZetaNat k ((m : ℂ) + 1))) / ((k - 1).factorial : ℂ) := by
          rw [hsign, h2m_pow, div_self hfac, mul_one]
  rw [hred, hsum]
  ring

/-- Odd-integer evaluation of `gDeriv k` (`((2 * m - 1 : ℕ) : ℂ)` form) for $k \ge 2$ and
$m \ge 1$. -/
theorem gDeriv_nat_two_mul_sub_one {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℂ) ^ k * gDeriv k ((2 * m - 1 : ℕ) : ℂ) / ((k - 1).factorial : ℂ) =
      ((2 : ℂ) ^ (1 - (k : ℤ)) - 1) * riemannZeta k -
        (2 : ℂ) ^ (1 - (k : ℤ)) * (Harmonic.genHarmonic m k : ℂ) +
        (Harmonic.genHarmonic (2 * m) k : ℂ) + 1 / (2 * (m : ℂ)) ^ k := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  exact gDeriv_two_mul_sub_one hk hm

end IntegerEvaluations

/-! ### Special Values at `0` and `1`, Zeta Values, and Bell Polynomial Expansions -/

section SmallCases

/-- Value $g^{(1)}(0) = -\log 2$. -/
theorem gDeriv_one_zero : gDeriv 1 0 = -(Real.log 2 : ℂ) := by
  simpa using gDeriv_one_two_mul 0

/-- Value $g^{(k)}(0) = (-1)^k (k-1)! (1 - 2^{1-k}) \zeta(k)$ for $k \ge 2$. -/
theorem gDeriv_zero_right {k : ℕ} (hk : 2 ≤ k) :
    gDeriv k 0 = (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
      (1 - (2 : ℂ) ^ (1 - (k : ℤ))) * riemannZeta k := by
  have h := gDeriv_two_mul hk 0
  simp only [Nat.cast_zero, mul_zero, Harmonic.genHarmonic_zero_left, Complex.ofReal_zero,
    add_zero, sub_zero] at h
  have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hmul := congrArg (fun u : ℂ ↦ (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) * u) h
  have hlhs : (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
      ((-1 : ℂ) ^ k * gDeriv k 0 / ((k - 1).factorial : ℂ)) = gDeriv k 0 := by
    calc
      (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
          ((-1 : ℂ) ^ k * gDeriv k 0 / ((k - 1).factorial : ℂ))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
            gDeriv k 0 := by ring
      _ = gDeriv k 0 := by rw [hsign, div_self hfac, mul_one, one_mul]
  rw [hlhs] at hmul
  rw [hmul]
  ring

/-- Value $g^{(1)}(1) = -1 + \log 2$. -/
theorem gDeriv_one_one : gDeriv 1 1 = -1 + (Real.log 2 : ℂ) := by
  have h := gDeriv_one_two_mul_sub_one (m := 1) le_rfl
  have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  simp only [Nat.cast_one, mul_one, show (2 : ℂ) - 1 = 1 by norm_num, hh1, hh2] at h
  push_cast at h
  linear_combination h

/-- Value $g^{(k)}(1) = (-1)^k (k-1)! (1 - (1 - 2^{1-k})\zeta(k))$ for $k \ge 2$. -/
theorem gDeriv_one_right {k : ℕ} (hk : 2 ≤ k) :
    gDeriv k 1 = (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
      (1 - (1 - (2 : ℂ) ^ (1 - (k : ℤ))) * riemannZeta k) := by
  have h := gDeriv_two_mul_sub_one hk (m := 1) le_rfl
  norm_num at h
  have h2 : (Harmonic.genHarmonic 2 (k : ℝ) : ℂ) = 1 + (2 : ℂ) ^ (-(k : ℤ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Harmonic.genHarmonic_succ, Harmonic.genHarmonic_one_left]
    push_cast
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    push_cast
    rw [← zpow_natCast, zpow_neg, inv_eq_one_div]
  have hcancel : -(2 : ℂ) ^ (1 - (k : ℤ)) + (2 : ℂ) ^ (-(k : ℤ)) + (2 : ℂ) ^ (-(k : ℤ)) = 0 := by
    rw [show (2 : ℂ) ^ (1 - (k : ℤ)) = 2 * (2 : ℂ) ^ (-(k : ℤ)) by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]]
    ring
  have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hinvpow : ((2 : ℂ) ^ k)⁻¹ = (2 : ℂ) ^ (-(k : ℤ)) := by rw [← zpow_natCast, zpow_neg]
  rw [h2, hinvpow] at h
  have hrhs : ((2 : ℂ) ^ (1 - (k : ℤ)) - 1) * riemannZeta k - (2 : ℂ) ^ (1 - (k : ℤ)) +
      (1 + (2 : ℂ) ^ (-(k : ℤ))) + (2 : ℂ) ^ (-(k : ℤ)) =
      1 - (1 - (2 : ℂ) ^ (1 - (k : ℤ))) * riemannZeta k := by
    linear_combination hcancel
  rw [hrhs] at h
  have hmul := congrArg (fun u : ℂ ↦ (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) * u) h
  have hlhs : (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
      ((-1 : ℂ) ^ k * gDeriv k 1 / ((k - 1).factorial : ℂ)) = gDeriv k 1 := by
    calc
      (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) *
          ((-1 : ℂ) ^ k * gDeriv k 1 / ((k - 1).factorial : ℂ))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
            gDeriv k 1 := by ring
      _ = gDeriv k 1 := by rw [hsign, div_self hfac, mul_one, one_mul]
  rw [hlhs] at hmul
  exact hmul

/-- Euler's evaluation $\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two_eq : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

/-- Euler's evaluation $\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four_eq : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : (6 : ℕ) ≠ 1), bernoulli'_def 6,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, h5,
    show Nat.choose 6 2 = 15 from rfl, show Nat.choose 6 4 = 15 from rfl]
  norm_num

/-- Euler's evaluation $\zeta(6) = \pi^6 / 945$. -/
theorem riemannZeta_six_eq : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have hz := riemannZeta_two_mul_nat (k := 3) (by decide)
  have hfac : (2 * 3).factorial = 720 := rfl
  rw [show (2 : ℂ) * (3 : ℕ) = 6 by norm_num, hfac, bernoulli_six_eq] at hz
  rw [hz]
  push_cast
  ring

/-- Concrete evaluation $g^{(2)}(0) = \pi^2 / 12$. -/
theorem gDeriv_two_zero : gDeriv 2 0 = (Real.pi : ℂ) ^ 2 / 12 := by
  rw [gDeriv_zero_right (by decide : 2 ≤ 2)]; norm_num [Nat.factorial]
  rw [riemannZeta_two_eq]; ring

/-- Concrete evaluation $g^{(3)}(0) = -\frac{3}{2} \zeta(3)$. -/
theorem gDeriv_three_zero : gDeriv 3 0 = -(3 / 2 : ℂ) * riemannZeta 3 := by
  rw [gDeriv_zero_right (by decide : 2 ≤ 3)]; norm_num [Nat.factorial, zpow_neg]

/-- Concrete evaluation $g^{(4)}(0) = \frac{7 \pi^4}{120}$. -/
theorem gDeriv_four_zero : gDeriv 4 0 = 7 * (Real.pi : ℂ) ^ 4 / 120 := by
  rw [gDeriv_zero_right (by decide : 2 ≤ 4)]; norm_num [Nat.factorial, zpow_neg]
  rw [riemannZeta_four_eq]; ring

/-- Concrete evaluation $g^{(2)}(1) = 1 - \frac{1}{2} \zeta(2)$. -/
theorem gDeriv_two_one : gDeriv 2 1 = 1 - (1 / 2 : ℂ) * riemannZeta 2 := by
  rw [gDeriv_one_right (by decide : 2 ≤ 2)]; norm_num [Nat.factorial]

/-- Concrete evaluation $g^{(3)}(1) = -2 + \frac{3}{2} \zeta(3)$. -/
theorem gDeriv_three_one : gDeriv 3 1 = -2 + (3 / 2 : ℂ) * riemannZeta 3 := by
  rw [gDeriv_one_right (by decide : 2 ≤ 3)]; norm_num [Nat.factorial, zpow_neg]; ring

/-- Concrete evaluation $g^{(4)}(1) = 6 - \frac{21}{4} \zeta(4)$. -/
theorem gDeriv_four_one : gDeriv 4 1 = 6 - (21 / 4 : ℂ) * riemannZeta 4 := by
  rw [gDeriv_one_right (by decide : 2 ≤ 4)]; norm_num [Nat.factorial, zpow_neg]; ring

/-- Degree-$0$ Bell right-hand side at $z = 0$: $\pi / 2$. -/
theorem bell_gDeriv_zero_zero :
    (-1 : ℂ) ^ 0 * (Real.pi : ℂ) / (2 * (Nat.factorial 0 : ℂ)) *
        Combinatorics.completeBellPoly 0 (fun k ↦ gDeriv k 0) =
      (Real.pi : ℂ) / 2 := by
  rw [Combinatorics.completeBellPoly_zero]; norm_num

/-- Degree-$1$ Bell right-hand side at $z = 0$: $\frac{1}{2} \pi \log 2$. -/
theorem bell_gDeriv_zero_one :
    (-1 : ℂ) ^ 1 * (Real.pi : ℂ) / (2 * (Nat.factorial 1 : ℂ)) *
        Combinatorics.completeBellPoly 1 (fun k ↦ gDeriv k 0) =
      (Real.pi : ℂ) * (Real.log 2 : ℂ) / 2 := by
  rw [Combinatorics.completeBellPoly_one, gDeriv_one_zero]; norm_num; ring

/-- Degree-$2$ Bell right-hand side at $z = 0$:
$\frac{\pi}{48}(\pi^2 + 12 \log^2 2)$. -/
theorem bell_gDeriv_zero_two :
    (-1 : ℂ) ^ 2 * (Real.pi : ℂ) / (2 * (Nat.factorial 2 : ℂ)) *
        Combinatorics.completeBellPoly 2 (fun k ↦ gDeriv k 0) =
      (Real.pi : ℂ) / 48 * ((Real.pi : ℂ) ^ 2 + 12 * (Real.log 2 : ℂ) ^ 2) := by
  rw [Combinatorics.completeBellPoly_two, gDeriv_one_zero, gDeriv_two_zero]
  norm_num [Nat.factorial]; ring

/-- Degree-$3$ Bell right-hand side at $z = 0$:
$\frac{\pi \log^3 2}{12} + \frac{\pi^3 \log 2}{48} + \frac{\pi \zeta(3)}{8}$. -/
theorem bell_gDeriv_zero_three :
    (-1 : ℂ) ^ 3 * (Real.pi : ℂ) / (2 * (Nat.factorial 3 : ℂ)) *
        Combinatorics.completeBellPoly 3 (fun k ↦ gDeriv k 0) =
      (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 3 / 12 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) / 48 +
        (Real.pi : ℂ) * riemannZeta 3 / 8 := by
  rw [Combinatorics.completeBellPoly_three, gDeriv_one_zero, gDeriv_two_zero, gDeriv_three_zero]
  norm_num [Nat.factorial]; ring

/-- Degree-$4$ Bell right-hand side at $z = 0$:
$\frac{\pi \log^4 2}{48} + \frac{\pi^3 \log^2 2}{96} + \frac{\pi \zeta(3) \log 2}{8} +
\frac{19 \pi^5}{11520}$. -/
theorem bell_gDeriv_zero_four :
    (-1 : ℂ) ^ 4 * (Real.pi : ℂ) / (2 * (Nat.factorial 4 : ℂ)) *
        Combinatorics.completeBellPoly 4 (fun k ↦ gDeriv k 0) =
      (Real.pi : ℂ) * (Real.log 2 : ℂ) ^ 4 / 48 +
        (Real.pi : ℂ) ^ 3 * (Real.log 2 : ℂ) ^ 2 / 96 +
        (Real.pi : ℂ) * riemannZeta 3 * (Real.log 2 : ℂ) / 8 +
        19 * (Real.pi : ℂ) ^ 5 / 11520 := by
  rw [completeBellPoly_four, gDeriv_one_zero, gDeriv_two_zero, gDeriv_three_zero,
    gDeriv_four_zero]
  norm_num [Nat.factorial]; ring

/-- Degree-$0$ Bell right-hand side at $z = 1$: $1$. -/
theorem bell_gDeriv_one_zero :
    (-1 : ℂ) ^ 0 / (Nat.factorial 0 : ℂ) *
        Combinatorics.completeBellPoly 0 (fun k ↦ gDeriv k 1) = 1 := by
  rw [Combinatorics.completeBellPoly_zero]; norm_num

/-- Degree-$1$ Bell right-hand side at $z = 1$: $1 - \log 2$. -/
theorem bell_gDeriv_one_one :
    (-1 : ℂ) ^ 1 / (Nat.factorial 1 : ℂ) *
        Combinatorics.completeBellPoly 1 (fun k ↦ gDeriv k 1) =
      1 - (Real.log 2 : ℂ) := by
  rw [Combinatorics.completeBellPoly_one, gDeriv_one_one]; norm_num; ring

/-- Degree-$2$ Bell right-hand side at $z = 1$:
$1 - \frac{\pi^2}{24} - \log 2 + \frac{\log^2 2}{2}$. -/
theorem bell_gDeriv_one_two :
    (-1 : ℂ) ^ 2 / (Nat.factorial 2 : ℂ) *
        Combinatorics.completeBellPoly 2 (fun k ↦ gDeriv k 1) =
      1 - (Real.pi : ℂ) ^ 2 / 24 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 := by
  rw [Combinatorics.completeBellPoly_two, gDeriv_one_one, gDeriv_two_one, riemannZeta_two_eq]
  norm_num [Nat.factorial]; ring

/-- Degree-$3$ Bell right-hand side at $z = 1$:
$(1 - \log 2 + \frac{\log^2 2}{2} - \frac{\log^3 2}{6}) - \frac{\zeta(2)}{4}(1 - \log 2) -
\frac{\zeta(3)}{4}$. -/
theorem bell_gDeriv_one_three :
    (-1 : ℂ) ^ 3 / (Nat.factorial 3 : ℂ) *
        Combinatorics.completeBellPoly 3 (fun k ↦ gDeriv k 1) =
      (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ)) - riemannZeta 3 / 4 := by
  rw [Combinatorics.completeBellPoly_three, gDeriv_one_one, gDeriv_two_one, gDeriv_three_one]
  norm_num [Nat.factorial]; ring

/-- Degree-$4$ Bell right-hand side at $z = 1$:
$(1 - \log 2 + \frac{\log^2 2}{2} - \frac{\log^3 2}{6} + \frac{\log^4 2}{24}) -
\frac{\zeta(2)}{4}(1 - \log 2 + \frac{\log^2 2}{2}) -
\frac{\zeta(3)}{4}(1 - \log 2) - \frac{7 \zeta(4)}{32} + \frac{\zeta(2)^2}{32}$. -/
theorem bell_gDeriv_one_four :
    (-1 : ℂ) ^ 4 / (Nat.factorial 4 : ℂ) *
        Combinatorics.completeBellPoly 4 (fun k ↦ gDeriv k 1) =
      (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2 - (Real.log 2 : ℂ) ^ 3 / 6 +
          (Real.log 2 : ℂ) ^ 4 / 24) -
        riemannZeta 2 / 4 * (1 - (Real.log 2 : ℂ) + (Real.log 2 : ℂ) ^ 2 / 2) -
        riemannZeta 3 / 4 * (1 - (Real.log 2 : ℂ)) - 7 * riemannZeta 4 / 32 +
        riemannZeta 2 ^ 2 / 32 := by
  rw [completeBellPoly_four, gDeriv_one_one, gDeriv_two_one, gDeriv_three_one, gDeriv_four_one]
  norm_num [Nat.factorial]; ring

end SmallCases

end Papers.arxiv_2511_00109

end

end
