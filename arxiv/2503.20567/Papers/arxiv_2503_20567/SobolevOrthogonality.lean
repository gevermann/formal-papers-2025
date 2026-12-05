module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren,
   "On computing the zeros of a class of Sobolev orthogonal polynomials",
   arXiv:2503.20567v1 (2025-03-26), https://arxiv.org/abs/2503.20567v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical definitions, theorems, and proofs formalized in Lean 4 with
   documented statement repairs; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Papers.arxiv_2503_20567.HypergeometricPoly

/-!
# Leibniz–Laguerre Operator, Higher-Order ODE, and Sobolev Orthogonality

This module formalizes the Leibniz–Laguerre differential operator
`P ↦ ∑ i ∈ Finset.range (κ + 1), C ((κ ! : K) / (i ! : K) * (κ.choose i : K)) * X ^ i *`
`derivative^[i] P` over a field `K`, identifies it with `derivative^[κ] (X ^ κ * P)`, proves
that its image on `sobolevHypergeometricPoly K α κ n` is a scalar multiple of
`genLaguerre K α n` and therefore satisfies the Laguerre differential equation (yielding a
`(κ + 2)`-th order differential equation for `sobolevHypergeometricPoly K α κ n`), establishes
the repaired rank-one Sobolev orthogonality identity on `(0, ∞)` against `exp (-x) * x ^ α`
for `-1 < α`, and gives explicit counterexamples to the literal diagonalized formula printed in
the source preprint.

## Main declarations

* `leibnizPowerDerivOp`, `leibnizPowerDerivOp_def`,
  `leibnizPowerDerivOp_zero`, `leibnizPowerDerivOp_eq_iterate_derivative`:
  Leibniz–Laguerre differential operator and its identification with `derivative^[κ] (X ^ κ * P)`.
* `leibnizPowerDerivOp_sobolevHypergeometricPoly_zero_right`,
  `leibnizPowerDerivOp_sobolevHypergeometricPoly`,
  `sobolevHypergeometricPoly_higher_ode`,
  `iterate_derivative_X_pow_mul_sobolevHypergeometricPoly_ode`: Laguerre reduction and
  `(κ + 2)`-th order differential equation for `sobolevHypergeometricPoly K α κ n`.
* `sobolevWeightDerivEval`, `sobolevWeightDerivEval_def`,
  `sobolevWeightDerivEval_zero`,
  `sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp`,
  `integrableOn_sobolevWeightDerivEval_mul`,
  `integral_sobolevWeightDerivEval_mul`,
  `integral_sobolevHypergeometricPoly_zero_kappa`: repaired rank-one Sobolev
  orthogonality theorem on `(0, ∞)` and its `κ = 0` specialization.
* `sobolevLiteralIntegrand`, `sobolevLiteralIntegrand_def`,
  `sobolevLiteralIntegrand_zero_kappa`,
  `integral_sobolevLiteralIntegrand_zero_kappa`,
  `sobolevLiteralIntegrand_offDiag_counterexample`,
  `sobolevLiteralIntegrand_diag_counterexample`: counterexamples showing that the
  literal diagonalized sum of squares in the source integrand fails both off-diagonal and
  on-diagonal when `κ ≥ 1`.
* `sobolevOrthogonality_witness_one`: non-vacuity witness at `α = 1`, `κ = 1`.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  212–237 and 264–280):
  - Lines 212, 237 (higher-order differential equation):
    `leibnizPowerDerivOp_sobolevHypergeometricPoly`, `sobolevHypergeometricPoly_higher_ode`,
    `iterate_derivative_X_pow_mul_sobolevHypergeometricPoly_ode`.
  - Lines 264–280 (Sobolev orthogonality condition): `sobolevWeightDerivEval` through
    `integral_sobolevHypergeometricPoly_zero_kappa` (repaired form), and
    `sobolevLiteralIntegrand` through `sobolevLiteralIntegrand_diag_counterexample`.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Leibniz–Laguerre Differential Operator and Higher-Order ODE -/

section DifferentialOperator

/-- The Leibniz–Laguerre differential operator of order `κ` on `K[X]`, sending `P` to
`∑ i ∈ range (κ + 1), C ((κ ! : K) / (i ! : K) * (κ.choose i : K)) * X ^ i * derivative^[i] P`,
which equals `derivative^[κ] (X ^ κ * P)`. -/
noncomputable def leibnizPowerDerivOp (K : Type*) [Field K] (κ : ℕ) (P : K[X]) : K[X] :=
  ∑ i ∈ range (κ + 1),
    C ((κ ! : K) / (i ! : K) * (κ.choose i : K)) * X ^ i * derivative^[i] P

/-- Definitional expansion of `leibnizPowerDerivOp`. -/
theorem leibnizPowerDerivOp_def (K : Type*) [Field K] (κ : ℕ) (P : K[X]) :
    leibnizPowerDerivOp K κ P =
      ∑ i ∈ range (κ + 1),
        C ((κ ! : K) / (i ! : K) * (κ.choose i : K)) * X ^ i * derivative^[i] P :=
  rfl

/-- At `κ = 0`, `leibnizPowerDerivOp K 0 P = P`. -/
@[simp, grind =]
theorem leibnizPowerDerivOp_zero {K : Type*} [Field K] (P : K[X]) :
    leibnizPowerDerivOp K 0 P = P := by
  rw [leibnizPowerDerivOp_def, range_one, sum_singleton]
  simp

private lemma iterate_derivative_eq_zero_of_factorial_eq_zero {K : Type*} [Field K]
    {i : ℕ} (hi : (i ! : K) = 0) (P : K[X]) : derivative^[i] P = 0 := by
  rw [iterate_derivative_eq_factorial_smul_sum, ← Nat.cast_smul_eq_nsmul K, hi, zero_smul]

private lemma descFactorial_sub_mul_factorial {κ i : ℕ} (hi : i ≤ κ) :
    κ.descFactorial (κ - i) * i ! = κ ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hi]
  calc ((κ - i)! * κ.choose i) * i !
      = κ.choose i * i ! * (κ - i)! := by ring
    _ = κ ! := Nat.choose_mul_factorial_mul_factorial hi

/-- Identification of the Leibniz–Laguerre differential operator with `derivative^[κ] (X ^ κ * P)`
over any field `K`. -/
theorem leibnizPowerDerivOp_eq_iterate_derivative {K : Type*} [Field K]
    (κ : ℕ) (P : K[X]) :
    leibnizPowerDerivOp K κ P = derivative^[κ] (X ^ κ * P) := by
  rw [leibnizPowerDerivOp_def, mul_comm (X ^ κ) P, iterate_derivative_mul_X_pow, min_self]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ κ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have href : κ + 1 - 1 - i = κ - i := by omega
  have hsub : κ - (κ - i) = i := Nat.sub_sub_self hik
  rw [href, hsub]
  by_cases hfac : (i ! : K) = 0
  · simp [iterate_derivative_eq_zero_of_factorial_eq_zero hfac P]
  · have hdesc : ((κ.descFactorial (κ - i) : ℕ) : K) = (κ ! : K) / (i ! : K) := by
      refine eq_div_of_mul_eq hfac ?_
      rw [← Nat.cast_mul, descFactorial_sub_mul_factorial hik]
    rw [nsmul_eq_mul, ← C_eq_natCast, Nat.cast_mul, Nat.choose_symm hik, hdesc,
      mul_comm (κ.choose i : K)]
    ring

private lemma factorial_add_eq_factorial_mul_ascPochhammer {K : Type*} [CommRing K]
    (κ i : ℕ) :
    ((i + κ)! : K) = (κ ! : K) * (ascPochhammer K i).eval ((κ : K) + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + κ = (i + κ) + 1 by ring, Nat.factorial_succ, Nat.cast_mul, ih,
      ascPochhammer_succ_eval]
    push_cast
    ring

private lemma descFactorial_add_mul_factorial (i κ : ℕ) :
    (i + κ).descFactorial κ * i ! = (i + κ)! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc (κ ! * (i + κ).choose κ) * i !
      = (i + κ).choose κ * κ ! * (i + κ - κ)! := by rw [Nat.add_sub_cancel_right]; ring
    _ = (i + κ)! := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left κ i)

/-- Over any characteristic-zero field `K`, applying `leibnizPowerDerivOp K κ` to
`sobolevHypergeometricPoly K α κ n` clears the `(κ + 1)` Pochhammer denominator and reduces to
`C (κ ! : K) * sobolevHypergeometricPoly K α 0 n`. -/
theorem leibnizPowerDerivOp_sobolevHypergeometricPoly_zero_right
    {K : Type*} [Field K] [CharZero K] (α : K) (κ n : ℕ) :
    leibnizPowerDerivOp K κ (sobolevHypergeometricPoly K α κ n) =
      C (κ ! : K) * sobolevHypergeometricPoly K α 0 n := by
  rw [leibnizPowerDerivOp_eq_iterate_derivative, sobolevHypergeometricPoly_def,
    sobolevHypergeometricPoly_def, mul_sum, mul_sum]
  have hmul : ∀ i : ℕ, X ^ κ *
      (C ((ascPochhammer K i).eval (-(n : K)) /
        ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval ((κ : K) + 1))) *
        X ^ i) =
      C ((ascPochhammer K i).eval (-(n : K)) /
        ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval ((κ : K) + 1))) *
        X ^ (i + κ) := fun i ↦ by
    rw [pow_add]; ring
  simp_rw [hmul, iterate_derivative_sum, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul, Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ ↦ ?_
  have hpoch_eq : (κ ! : K) * (ascPochhammer K i).eval ((κ : K) + 1) = ((i + κ)! : K) :=
    (factorial_add_eq_factorial_mul_ascPochhammer κ i).symm
  have hfac_ik : ((i + κ)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (i + κ).factorial_ne_zero
  have hpoch_ne : (ascPochhammer K i).eval ((κ : K) + 1) ≠ 0 := by
    rw [← hpoch_eq] at hfac_ik
    exact right_ne_zero_of_mul hfac_ik
  have hfac_i : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdesc : (((i + κ).descFactorial κ : ℕ) : K) =
      (κ ! : K) * (ascPochhammer K i).eval ((κ : K) + 1) / (i ! : K) := by
    refine eq_div_of_mul_eq hfac_i ?_
    rw [hpoch_eq]
    exact_mod_cast descFactorial_add_mul_factorial i κ
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, hdesc, zero_add, ascPochhammer_eval_one]
  congr 1
  have hcoeff :
      (ascPochhammer K i).eval (-(n : K)) /
          ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval ((κ : K) + 1)) *
        ((κ ! : K) * (ascPochhammer K i).eval ((κ : K) + 1) / (i ! : K)) =
        (κ ! : K) * ((ascPochhammer K i).eval (-(n : K)) /
          ((ascPochhammer K i).eval (α + 1) * (i ! : K))) := by
    calc (ascPochhammer K i).eval (-(n : K)) /
            ((ascPochhammer K i).eval (α + 1) * (ascPochhammer K i).eval ((κ : K) + 1)) *
          ((κ ! : K) * (ascPochhammer K i).eval ((κ : K) + 1) / (i ! : K))
        = (κ ! : K) * ((ascPochhammer K i).eval (-(n : K)) /
            ((ascPochhammer K i).eval (α + 1) * (i ! : K)) *
            ((ascPochhammer K i).eval ((κ : K) + 1) /
              (ascPochhammer K i).eval ((κ : K) + 1))) := by ring
      _ = (κ ! : K) * ((ascPochhammer K i).eval (-(n : K)) /
            ((ascPochhammer K i).eval (α + 1) * (i ! : K))) := by
          rw [div_self hpoch_ne, mul_one]
  rw [hcoeff]

/-- Laguerre reduction of `sobolevHypergeometricPoly K α κ n` under `leibnizPowerDerivOp K κ`:
whenever `α + 1 + k ≠ 0` for all `k < n`,
`leibnizPowerDerivOp K κ (sobolevHypergeometricPoly K α κ n) =`
`C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) * genLaguerre K α n`. -/
theorem leibnizPowerDerivOp_sobolevHypergeometricPoly
    {K : Type*} [Field K] [CharZero K] {α : K} {κ n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) :
    leibnizPowerDerivOp K κ (sobolevHypergeometricPoly K α κ n) =
      C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) * genLaguerre K α n := by
  rw [leibnizPowerDerivOp_sobolevHypergeometricPoly_zero_right,
    sobolevHypergeometricPoly_zero_right hα, ← mul_assoc, ← map_mul]

/-- **Higher-order differential equation** satisfied by `sobolevHypergeometricPoly K α κ n`:
letting `Q := leibnizPowerDerivOp K κ (sobolevHypergeometricPoly K α κ n)`, `Q` satisfies the
generalized Laguerre differential equation
`X * derivative^[2] Q + (C (α + 1) - X) * derivative Q + C (n : K) * Q = 0` whenever
`α + 1 + k ≠ 0` for all `k < n`. -/
theorem sobolevHypergeometricPoly_higher_ode
    {K : Type*} [Field K] [CharZero K] {α : K} {κ n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) :
    let Q := leibnizPowerDerivOp K κ (sobolevHypergeometricPoly K α κ n)
    X * derivative^[2] Q + (C (α + 1) - X) * derivative Q + C (n : K) * Q = 0 := by
  intro Q
  have hQ : Q = C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) * genLaguerre K α n :=
    leibnizPowerDerivOp_sobolevHypergeometricPoly hα
  have hQ1 : derivative Q =
      C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) * (genLaguerre K α n).derivative := by
    rw [hQ, derivative_C_mul]
  have hQ2 : derivative^[2] Q =
      C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) *
        (genLaguerre K α n).derivative.derivative := by
    rw [hQ, iterate_derivative_C_mul]
    rfl
  rw [hQ1, hQ2, hQ]
  have hode := genLaguerre_ode K α n
  linear_combination C ((κ ! : K) * (Ring.choose (α + n) n)⁻¹) * hode

/-- Explicit `(κ + 2)`-th order differential equation for
`X ^ κ * sobolevHypergeometricPoly K α κ n` when `α + 1 + k ≠ 0` for all `k < n`. -/
theorem iterate_derivative_X_pow_mul_sobolevHypergeometricPoly_ode
    {K : Type*} [Field K] [CharZero K] {α : K} {κ n : ℕ}
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) :
    let P := sobolevHypergeometricPoly K α κ n
    X * derivative^[κ + 2] (X ^ κ * P) + (C (α + 1) - X) * derivative^[κ + 1] (X ^ κ * P) +
      C (n : K) * derivative^[κ] (X ^ κ * P) = 0 := by
  intro P
  have hode := sobolevHypergeometricPoly_higher_ode (κ := κ) hα
  dsimp only at hode
  rw [leibnizPowerDerivOp_eq_iterate_derivative] at hode
  have h2 : derivative^[κ + 2] (X ^ κ * P) = derivative^[2] (derivative^[κ] (X ^ κ * P)) := by
    rw [← Function.iterate_add_apply, add_comm 2 κ]
  have h1 : derivative^[κ + 1] (X ^ κ * P) = derivative (derivative^[κ] (X ^ κ * P)) :=
    Function.iterate_succ_apply' derivative κ (X ^ κ * P)
  rw [h2, h1]
  exact hode

end DifferentialOperator

/-! ### Section 2: Repaired Sobolev Orthogonality Theorem -/

section RepairedOrthogonality

/-- The linear weighted-derivative evaluation operator associated with the rank-one Sobolev inner
product of order `κ`: `P ↦ x ↦ ∑ i ∈ range (κ + 1),`
`((κ ! : ℝ) / (i ! : ℝ) * (κ.choose i : ℝ) * x ^ i) * (derivative^[i] P).eval x`. -/
noncomputable def sobolevWeightDerivEval (κ : ℕ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  ∑ i ∈ range (κ + 1),
    ((κ ! : ℝ) / (i ! : ℝ) * (κ.choose i : ℝ) * x ^ i) * (derivative^[i] P).eval x

/-- Definitional expansion of `sobolevWeightDerivEval`. -/
theorem sobolevWeightDerivEval_def (κ : ℕ) (P : ℝ[X]) (x : ℝ) :
    sobolevWeightDerivEval κ P x =
      ∑ i ∈ range (κ + 1),
        ((κ ! : ℝ) / (i ! : ℝ) * (κ.choose i : ℝ) * x ^ i) * (derivative^[i] P).eval x :=
  rfl

/-- At `κ = 0`, `sobolevWeightDerivEval 0 P x = P.eval x`. -/
@[simp, grind =]
theorem sobolevWeightDerivEval_zero (P : ℝ[X]) (x : ℝ) :
    sobolevWeightDerivEval 0 P x = P.eval x := by
  rw [sobolevWeightDerivEval_def, range_one, sum_singleton]
  simp

/-- Pointwise identification `sobolevWeightDerivEval κ P x = (leibnizPowerDerivOp ℝ κ P).eval x`. -/
theorem sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp (κ : ℕ) (P : ℝ[X]) (x : ℝ) :
    sobolevWeightDerivEval κ P x = (leibnizPowerDerivOp ℝ κ P).eval x := by
  rw [sobolevWeightDerivEval_def, leibnizPowerDerivOp_def, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Integrability on `(0, ∞)` of `sobolevWeightDerivEval κ P x * sobolevWeightDerivEval κ Q x`
against the Laguerre weight `exp (-x) * x ^ α` whenever `-1 < α`. -/
theorem integrableOn_sobolevWeightDerivEval_mul {α : ℝ} (hα : -1 < α)
    (κ : ℕ) (P Q : ℝ[X]) :
    IntegrableOn
      (fun x : ℝ ↦ sobolevWeightDerivEval κ P x * sobolevWeightDerivEval κ Q x *
        (Real.exp (-x) * x ^ α))
      (Set.Ioi 0) := by
  refine (integrableOn_poly_mul_laguerreWeight hα
    (leibnizPowerDerivOp ℝ κ P * leibnizPowerDerivOp ℝ κ Q)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [eval_mul, sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp,
    sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp]
  ring

private lemma add_one_add_nat_ne_zero_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℕ) :
    α + 1 + (k : ℝ) ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Repaired Sobolev orthogonality theorem**: for `-1 < α` and `κ m n : ℕ`, the rank-one
Sobolev inner product of `sobolevHypergeometricPoly ℝ α κ n` and
`sobolevHypergeometricPoly ℝ α κ m` on `(0, ∞)` against `exp (-x) * x ^ α` satisfies
`∫ x in Set.Ioi 0, sobolevWeightDerivEval κ L_n x * sobolevWeightDerivEval κ L_m x *`
`(exp (-x) * x ^ α) = if m = n then (κ !)^2 * Γ(α + n + 1) / (choose (α + n) n ^ 2 * n!) else 0`. -/
theorem integral_sobolevWeightDerivEval_mul {α : ℝ} (hα : -1 < α) (κ m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ n) x *
        sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ m) x *
        (Real.exp (-x) * x ^ α) =
      if m = n then
        (κ ! : ℝ) ^ 2 * Real.Gamma (α + n + 1) / (Ring.choose (α + n) n ^ 2 * (n ! : ℝ))
      else 0 := by
  have hαn : ∀ k < n, α + 1 + (k : ℝ) ≠ 0 := fun k _ ↦
    add_one_add_nat_ne_zero_of_neg_one_lt hα k
  have hαm : ∀ k < m, α + 1 + (k : ℝ) ≠ 0 := fun k _ ↦
    add_one_add_nat_ne_zero_of_neg_one_lt hα k
  have hLn : ∀ x : ℝ,
      sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ n) x =
        ((κ ! : ℝ) * (Ring.choose (α + n) n)⁻¹) * (genLaguerre ℝ α n).eval x := fun x ↦ by
    rw [sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp,
      leibnizPowerDerivOp_sobolevHypergeometricPoly hαn, eval_mul, eval_C]
  have hLm : ∀ x : ℝ,
      sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ m) x =
        ((κ ! : ℝ) * (Ring.choose (α + m) m)⁻¹) * (genLaguerre ℝ α m).eval x := fun x ↦ by
    rw [sobolevWeightDerivEval_eq_eval_leibnizPowerDerivOp,
      leibnizPowerDerivOp_sobolevHypergeometricPoly hαm, eval_mul, eval_C]
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
        sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ n) x *
          sobolevWeightDerivEval κ (sobolevHypergeometricPoly ℝ α κ m) x *
          (Real.exp (-x) * x ^ α) =
      ((κ ! : ℝ) ^ 2 * (Ring.choose (α + n) n)⁻¹ * (Ring.choose (α + m) m)⁻¹) *
        ∫ x in Set.Ioi (0 : ℝ),
          (genLaguerre ℝ α n).eval x * (genLaguerre ℝ α m).eval x *
            (x ^ α * Real.exp (-x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [hLn x, hLm x]
    ring
  rw [hcongr, integral_genLaguerre_mul hα n m]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [mul_assoc ((κ ! : ℝ) ^ 2), ← sq, inv_pow]
    ring
  · have hnm : n ≠ m := fun h ↦ hmn h.symm
    simp [hmn, hnm]

/-- Specialization of `integral_sobolevWeightDerivEval_mul` at `κ = 0`, where the rank-one
Sobolev form reduces to ordinary polynomial evaluation. -/
theorem integral_sobolevHypergeometricPoly_zero_kappa {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (sobolevHypergeometricPoly ℝ α 0 n).eval x *
        (sobolevHypergeometricPoly ℝ α 0 m).eval x *
        (Real.exp (-x) * x ^ α) =
      if m = n then
        Real.Gamma (α + n + 1) / (Ring.choose (α + n) n ^ 2 * (n ! : ℝ))
      else 0 := by
  have h := integral_sobolevWeightDerivEval_mul hα 0 m n
  simp only [sobolevWeightDerivEval_zero, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one,
    one_pow, one_mul] at h
  exact h

end RepairedOrthogonality

/-! ### Section 3: Counterexamples to the Literal Diagonal Form -/

section Counterexamples

/-- The literal integrand printed in the source preprint's Sobolev orthogonality display,
`∑ i ≤ κ, ((κ ! / i !) * κ.choose i * x ^ i) ^ 2 * L_n^(i)(x) * L_m^(i)(x) * (exp (-x) * x ^ α)`. -/
noncomputable def sobolevLiteralIntegrand (α : ℝ) (κ n m : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ range (κ + 1),
    ((κ ! : ℝ) / (i ! : ℝ) * (κ.choose i : ℝ) * x ^ i) ^ 2 *
      (derivative^[i] (sobolevHypergeometricPoly ℝ α κ n)).eval x *
      (derivative^[i] (sobolevHypergeometricPoly ℝ α κ m)).eval x) *
    (Real.exp (-x) * x ^ α)

/-- Definitional expansion of `sobolevLiteralIntegrand`. -/
theorem sobolevLiteralIntegrand_def (α : ℝ) (κ n m : ℕ) (x : ℝ) :
    sobolevLiteralIntegrand α κ n m x =
      (∑ i ∈ range (κ + 1),
        ((κ ! : ℝ) / (i ! : ℝ) * (κ.choose i : ℝ) * x ^ i) ^ 2 *
          (derivative^[i] (sobolevHypergeometricPoly ℝ α κ n)).eval x *
          (derivative^[i] (sobolevHypergeometricPoly ℝ α κ m)).eval x) *
        (Real.exp (-x) * x ^ α) :=
  rfl

/-- At `κ = 0`, `sobolevLiteralIntegrand α 0 n m x` agrees with the repaired integrand. -/
@[simp, grind =]
theorem sobolevLiteralIntegrand_zero_kappa (α : ℝ) (n m : ℕ) (x : ℝ) :
    sobolevLiteralIntegrand α 0 n m x =
      (sobolevHypergeometricPoly ℝ α 0 n).eval x *
        (sobolevHypergeometricPoly ℝ α 0 m).eval x *
        (Real.exp (-x) * x ^ α) := by
  rw [sobolevLiteralIntegrand_def, range_one, sum_singleton]
  simp

/-- At `κ = 0`, the integral of `sobolevLiteralIntegrand α 0 n m` satisfies the orthogonality
relation for all `-1 < α` and `m n : ℕ`. -/
theorem integral_sobolevLiteralIntegrand_zero_kappa {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand α 0 n m x =
      if m = n then
        Real.Gamma (α + n + 1) / (Ring.choose (α + n) n ^ 2 * (n ! : ℝ))
      else 0 := by
  simp_rw [sobolevLiteralIntegrand_zero_kappa]
  exact integral_sobolevHypergeometricPoly_zero_kappa hα m n

private lemma integrableOn_pow_mul_exp_neg_mul_rpow {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * (Real.exp (-x) * x ^ α)) (Set.Ioi 0) := by
  refine (integrableOn_poly_mul_laguerreWeight hα (X ^ k)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [eval_pow, eval_X]
  ring

private lemma integral_pow_mul_exp_neg_mul_rpow {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * (Real.exp (-x) * x ^ α) = Real.Gamma (α + k + 1) := by
  rw [Real.Gamma_eq_integral (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
  ring

private lemma integral_fin_sum_pow_mul_laguerreWeight {α : ℝ} (hα : -1 < α)
    {N : ℕ} (c : Fin N → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (∑ k : Fin N, c k * x ^ (k : ℕ)) * (Real.exp (-x) * x ^ α) =
      ∑ k : Fin N, c k * Real.Gamma (α + k + 1) := by
  have hint : ∀ k ∈ (univ : Finset (Fin N)),
      IntegrableOn (fun x : ℝ ↦ c k * (x ^ (k : ℕ) * (Real.exp (-x) * x ^ α))) (Set.Ioi 0) :=
    fun k _ ↦ (integrableOn_pow_mul_exp_neg_mul_rpow hα k).const_mul (c k)
  calc ∫ x in Set.Ioi (0 : ℝ), (∑ k : Fin N, c k * x ^ (k : ℕ)) * (Real.exp (-x) * x ^ α)
      = ∫ x in Set.Ioi (0 : ℝ), ∑ k : Fin N, c k * (x ^ (k : ℕ) * (Real.exp (-x) * x ^ α)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin N, ∫ x in Set.Ioi (0 : ℝ), c k * (x ^ (k : ℕ) * (Real.exp (-x) * x ^ α)) :=
        integral_finsetSum _ hint
    _ = ∑ k : Fin N, c k * Real.Gamma (α + k + 1) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_pow_mul_exp_neg_mul_rpow hα k]

/-- **Off-diagonal counterexample** to the literal diagonal formula: at `α = 0`, `κ = 1`, `n = 0`,
`m = 1`, the literal diagonal integral on `(0, ∞)` equals `1 / 2` and hence is nonzero. -/
theorem sobolevLiteralIntegrand_offDiag_counterexample :
    ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 0 1 0 1 x = 1 / 2 ∧
      ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 0 1 0 1 x ≠ 0 := by
  have heq : ∀ x : ℝ, sobolevLiteralIntegrand 0 1 0 1 x =
      (∑ k : Fin 2, ![1, -(1 / 2 : ℝ)] k * x ^ (k : ℕ)) * (Real.exp (-x) * x ^ (0 : ℝ)) := by
    intro x
    rw [sobolevLiteralIntegrand_def, sum_range_succ, sum_range_one, Fin.sum_univ_two]
    simp only [Nat.cast_one, sobolevHypergeometricPoly_zero, sobolevHypergeometricPoly_one,
      Function.iterate_zero_apply, Function.iterate_one, derivative_one, eval_zero, mul_zero,
      eval_one, mul_one, Nat.factorial_zero, Nat.factorial_one, Nat.choose_zero_right, pow_zero,
      div_one, one_pow, eval_sub, eval_C, eval_mul, eval_X, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hval : ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 0 1 0 1 x = 1 / 2 := by
    simp_rw [heq]
    rw [integral_fin_sum_pow_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0) ![1, -(1 / 2 : ℝ)],
      Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Real.Gamma_one, Matrix.cons_val_zero,
      Fin.val_one, Nat.cast_one, Matrix.cons_val_one,
      show (1 + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Diagonal counterexample** to the literal diagonal formula: at `α = 1`, `κ = 1`, `n = 1`,
`m = 1`, the literal diagonal integral on `(0, ∞)` equals `3 / 4`, whereas the target right-hand
side `(1 !)^2 * Γ(1 + 1 + 1) / (choose (1 + 1) 1 ^ 2 * 1!)` equals `1 / 2`. -/
theorem sobolevLiteralIntegrand_diag_counterexample :
    ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 1 1 1 1 x = 3 / 4 ∧
      (1 ! : ℝ) ^ 2 * Real.Gamma (1 + 1 + 1) / (Ring.choose (1 + 1 : ℝ) 1 ^ 2 * (1 ! : ℝ)) =
        1 / 2 ∧
      ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 1 1 1 1 x ≠
        (1 ! : ℝ) ^ 2 * Real.Gamma (1 + 1 + 1) /
          (Ring.choose (1 + 1 : ℝ) 1 ^ 2 * (1 ! : ℝ)) := by
  have heq : ∀ x : ℝ, sobolevLiteralIntegrand 1 1 1 1 x =
      (∑ k : Fin 3, ![1, -(1 / 2 : ℝ), 1 / 8] k * x ^ (k : ℕ)) *
        (Real.exp (-x) * x ^ (1 : ℝ)) := by
    intro x
    rw [sobolevLiteralIntegrand_def]
    congr 1
    rw [sum_range_succ, sum_range_one, Fin.sum_univ_three]
    simp only [Nat.cast_one, Function.iterate_zero_apply, Function.iterate_one,
      sobolevHypergeometricPoly_one, derivative_sub, derivative_one, derivative_C_mul_X,
      Nat.factorial_zero, Nat.factorial_one, Nat.choose_zero_right, Nat.choose_self, div_one,
      pow_zero, pow_one, mul_one, one_mul, one_pow, eval_sub, eval_one, eval_mul, eval_C,
      eval_X, eval_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hval : ∫ x in Set.Ioi (0 : ℝ), sobolevLiteralIntegrand 1 1 1 1 x = 3 / 4 := by
    simp_rw [heq]
    rw [integral_fin_sum_pow_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 1)
        ![1, -(1 / 2 : ℝ), 1 / 8],
      Fin.sum_univ_three]
    change 1 * Real.Gamma (1 + (0 : ℕ) + 1) +
        -(1 / 2 : ℝ) * Real.Gamma (1 + (1 : ℕ) + 1) +
        (1 / 8 : ℝ) * Real.Gamma (1 + (2 : ℕ) + 1) = 3 / 4
    have hG2 : Real.Gamma (1 + (0 : ℕ) + 1 : ℝ) = 1 := by
      rw [show (1 + (0 : ℕ) + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG3 : Real.Gamma (1 + (1 : ℕ) + 1 : ℝ) = 2 := by
      rw [show (1 + (1 : ℕ) + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG4 : Real.Gamma (1 + (2 : ℕ) + 1 : ℝ) = 6 := by
      rw [show (1 + (2 : ℕ) + 1 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG2, hG3, hG4]
    norm_num
  have hrhs :
      (1 ! : ℝ) ^ 2 * Real.Gamma (1 + 1 + 1) / (Ring.choose (1 + 1 : ℝ) 1 ^ 2 * (1 ! : ℝ)) =
        1 / 2 := by
    rw [Ring.choose_one_right, show (1 + 1 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  exact ⟨hval, hrhs, by rw [hval, hrhs]; norm_num⟩

end Counterexamples

/-! ### Section 4: Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness at `α = 1`, `κ = 1`:
`leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 1) = 1 - C (1 / 2 : ℚ) * X`,
`leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 2)` satisfies the generalized
Laguerre differential equation, and the repaired Sobolev inner product at `α = 1, κ = 1` equals
`1 / 2` for `(m, n) = (1, 1)` and `0` for `(m, n) = (2, 1)`. -/
theorem sobolevOrthogonality_witness_one :
    leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 1) =
        1 - C (1 / 2 : ℚ) * X ∧
      (let Q := leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 2)
      X * derivative^[2] Q + (C (1 + 1 : ℚ) - X) * derivative Q + C (2 : ℚ) * Q = 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          (Real.exp (-x) * x ^ (1 : ℝ)) = 1 / 2) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 2) x *
          (Real.exp (-x) * x ^ (1 : ℝ)) = 0) := by
  have hαQ1 : ∀ k : ℕ, k < 1 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0 := fun k _ ↦ by
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    linarith
  have hαQ2 : ∀ k : ℕ, k < 2 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0 := fun k _ ↦ by
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    linarith
  have hQ1 : leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 1) =
      1 - C (1 / 2 : ℚ) * X := by
    nth_rw 3 [← Nat.cast_one]
    rw [leibnizPowerDerivOp_sobolevHypergeometricPoly hαQ1, genLaguerre_one, Ring.choose_one_right,
      mul_sub, ← map_mul]
    norm_num
  have hode :
      let Q := leibnizPowerDerivOp ℚ 1 (sobolevHypergeometricPoly ℚ 1 1 2)
      X * derivative^[2] Q + (C (1 + 1 : ℚ) - X) * derivative Q + C (2 : ℚ) * Q = 0 := by
    have h := sobolevHypergeometricPoly_higher_ode (K := ℚ) (α := 1) (κ := 1) (n := 2) hαQ2
    simpa only [Nat.cast_one, Nat.cast_ofNat] using h
  have hint11 :
      ∫ x in Set.Ioi (0 : ℝ),
        sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          (Real.exp (-x) * x ^ (1 : ℝ)) = 1 / 2 := by
    have h := integral_sobolevWeightDerivEval_mul (by norm_num : (-1 : ℝ) < 1) 1 1 1
    simp only [Nat.cast_one, ↓reduceIte, Ring.choose_one_right, Nat.factorial_one, one_pow,
      one_mul] at h
    rw [h, show (1 + 1 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hint21 :
      ∫ x in Set.Ioi (0 : ℝ),
        sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 1) x *
          sobolevWeightDerivEval 1 (sobolevHypergeometricPoly ℝ 1 1 2) x *
          (Real.exp (-x) * x ^ (1 : ℝ)) = 0 := by
    have h := integral_sobolevWeightDerivEval_mul (by norm_num : (-1 : ℝ) < 1) 1 2 1
    simpa only [Nat.cast_one, OfNat.ofNat_ne_one, ↓reduceIte] using h
  exact ⟨hQ1, hode, hint11, hint21⟩

end Witness

end Papers.«arxiv_2503_20567»
