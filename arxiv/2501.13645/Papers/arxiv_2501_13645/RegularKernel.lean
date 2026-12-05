module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13645.KernelMethod
public import Papers.arxiv_2501_13645.RegularAutomaton
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel Method and Closed-Form Generating Series for Regular Motzkin Paths

Algebraic kernel factorization, cancellation of the bad root factor `u - r_2`, boundary series
closed forms for `G(0)`, `H(0)`, and the excursion series `G(0) + H(0)`, and full bivariate
closed forms for `F(u)`, `G(u)`, and `H(u)` in terms of `R = r_2`, proved under standard Lean
axioms over any commutative ring `R` in which `2` is invertible.

## Main declarations

* `Papers.arxiv_2501_13645.regDiscriminantSq_eq`,
  `Papers.arxiv_2501_13645.constantCoeff_regDiscriminantSq`,
  `Papers.arxiv_2501_13645.regW_sq`, `Papers.arxiv_2501_13645.constantCoeff_regW`,
  `Papers.arxiv_2501_13645.coeff_one_regW`, `Papers.arxiv_2501_13645.two_mul_X_mul_regR2`,
  `Papers.arxiv_2501_13645.two_mul_regZR1`, `Papers.arxiv_2501_13645.constantCoeff_regR2`,
  `Papers.arxiv_2501_13645.regZR1_add_X_mul_regR2`,
  `Papers.arxiv_2501_13645.regZR1_mul_regR2`, `Papers.arxiv_2501_13645.regR2_quadratic`,
  `Papers.arxiv_2501_13645.regKernelDenom_eq_mul`: kernel root identities and denominator
  factorization.
* `Papers.arxiv_2501_13645.regReducedNumF`, `Papers.arxiv_2501_13645.regReducedNumG`,
  `Papers.arxiv_2501_13645.regReducedNumH`,
  `Papers.arxiv_2501_13645.regReducedDenom_mul_regFGen`,
  `Papers.arxiv_2501_13645.regReducedDenom_mul_regGGen`,
  `Papers.arxiv_2501_13645.regReducedDenom_mul_regHGen`: reduced bivariate identities after
  dividing out `u - r_2`.
* `Papers.arxiv_2501_13645.regG0_reduced_eq`, `Papers.arxiv_2501_13645.regH0_reduced_eq`,
  `Papers.arxiv_2501_13645.regG0_closed`, `Papers.arxiv_2501_13645.regH0_closed`,
  `Papers.arxiv_2501_13645.regExcursionSeries_eq_G0_add_H0`,
  `Papers.arxiv_2501_13645.regExcursionSeries_closed`: boundary equations at `u = 0` and
  closed forms for `G(0)`, `H(0)`, and the excursion generating series.
* `Papers.arxiv_2501_13645.regClosedDenom`, `Papers.arxiv_2501_13645.regClosedNumF`,
  `Papers.arxiv_2501_13645.regClosedNumG`, `Papers.arxiv_2501_13645.regClosedNumH`,
  `Papers.arxiv_2501_13645.regClosedDenom_mul_regFGen`,
  `Papers.arxiv_2501_13645.regClosedDenom_mul_regGGen`,
  `Papers.arxiv_2501_13645.regClosedDenom_mul_regHGen`: full bivariate closed forms in terms
  of the bad kernel root `r_2`.
-/

public section

namespace Papers.arxiv_2501_13645

open PowerSeries

/-! ## Kernel Root Identities and Factorization -/

/-- The squared discriminant equals `B(z)^2 - 4 z^2`. -/
theorem regDiscriminantSq_eq {R : Type*} [CommRing R] (σ τ : R) :
    regDiscriminantSq σ τ = regKernelB σ τ ^ 2 - 4 * X ^ 2 := by
  rw [regDiscriminantSq_def, regKernelB_def]
  ring

/-- The constant coefficient of the squared discriminant `W^2` is `1`. -/
theorem constantCoeff_regDiscriminantSq {R : Type*} [CommRing R] (σ τ : R) :
    constantCoeff (regDiscriminantSq σ τ) = 1 := by
  simp [regDiscriminantSq_def]

private theorem constantCoeff_regKernelB {R : Type*} [CommRing R] (σ τ : R) :
    constantCoeff (regKernelB σ τ) = 1 := by
  simp [regKernelB_def]

private theorem coeff_one_mul_X_pow_eq_zero {R : Type*} [CommSemiring R] (f : R⟦X⟧)
    {k : ℕ} (hk : 2 ≤ k) : coeff 1 (f * X ^ k) = 0 := by
  rw [mul_comm, coeff_X_pow_mul']
  simp [show ¬(k ≤ 1) by omega]

private theorem coeff_one_regKernelB {R : Type*} [CommRing R] (σ τ : R) :
    coeff 1 (regKernelB σ τ) = -1 := by
  simp only [regKernelB_def, map_add, map_sub, coeff_one, coeff_X,
    coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 2),
    coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 3)]
  simp

private theorem coeff_one_regDiscriminantSq {R : Type*} [CommRing R] (σ τ : R) :
    coeff 1 (regDiscriminantSq σ τ) = -2 := by
  rw [regDiscriminantSq_eq, map_sub, sq, coeff_mul,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_regKernelB, coeff_one_regKernelB,
    coeff_one_mul_X_pow_eq_zero _ (by decide : 2 ≤ 2)]
  norm_num

/-- The square-root series `W` satisfies `W^2 = regDiscriminantSq σ τ`. -/
theorem regW_sq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regW σ τ ^ 2 = regDiscriminantSq σ τ := by
  rw [regW_def]
  exact posSqrt_sq (constantCoeff_regDiscriminantSq σ τ)

/-- The constant coefficient of `W` is `1`. -/
theorem constantCoeff_regW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    constantCoeff (regW σ τ) = 1 := by
  rw [regW_def, constantCoeff_posSqrt]

/-- The linear coefficient of `W` is `-1`. -/
theorem coeff_one_regW {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    coeff 1 (regW σ τ) = -1 := by
  rw [regW_def, coeff_one_posSqrt, coeff_one_regDiscriminantSq]
  have hinv : ⅟(2 : R) * 2 = 1 := invOf_mul_self (2 : R)
  linear_combination -hinv

private theorem two_mul_C_invOf_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    (2 : R⟦X⟧) * C (⅟(2 : R)) = 1 := by
  rw [← map_ofNat (C : R →+* R⟦X⟧) 2, ← map_mul, mul_invOf_self, map_one]

/-- The bad kernel root satisfies `2 z r_2 = B(z) - W`. -/
theorem two_mul_X_mul_regR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * X * regR2 σ τ = regKernelB σ τ - regW σ τ := by
  rw [regR2_def]
  have hconst : constantCoeff (regKernelB σ τ - regW σ τ) = 0 := by
    rw [map_sub, constantCoeff_regKernelB, constantCoeff_regW, sub_self]
  calc
    2 * X * (C (⅟(2 : R)) * shift (regKernelB σ τ - regW σ τ))
        = (2 * C (⅟(2 : R))) * (X * shift (regKernelB σ τ - regW σ τ)) := by ring
    _ = 1 * (regKernelB σ τ - regW σ τ) := by
        rw [two_mul_C_invOf_two, X_mul_shift_of_constantCoeff_zero hconst]
    _ = regKernelB σ τ - regW σ τ := one_mul _

/-- The rescaled good kernel root satisfies `2 (z r_1) = B(z) + W`. -/
theorem two_mul_regZR1 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * regZR1 σ τ = regKernelB σ τ + regW σ τ := by
  rw [regZR1_def, ← mul_assoc, two_mul_C_invOf_two, one_mul]

/-- The bad kernel root `r_2` has constant coefficient `0`. -/
theorem constantCoeff_regR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    constantCoeff (regR2 σ τ) = 0 := by
  rw [regR2_def, map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_shift,
    map_sub, coeff_one_regKernelB, coeff_one_regW, sub_self, mul_zero]

/-- Sum of the kernel roots: `z r_1 + z r_2 = B(z)`. -/
theorem regZR1_add_X_mul_regR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regZR1 σ τ + X * regR2 σ τ = regKernelB σ τ := by
  have h2 : 2 * (regZR1 σ τ + X * regR2 σ τ) = 2 * regKernelB σ τ := by
    linear_combination two_mul_regZR1 σ τ + two_mul_X_mul_regR2 σ τ
  calc
    regZR1 σ τ + X * regR2 σ τ
        = C (⅟(2 : R)) * (2 * (regZR1 σ τ + X * regR2 σ τ)) := by
          rw [← mul_assoc, mul_comm (C (⅟(2 : R))) 2, two_mul_C_invOf_two, one_mul]
    _ = C (⅟(2 : R)) * (2 * regKernelB σ τ) := by rw [h2]
    _ = regKernelB σ τ := by
          rw [← mul_assoc, mul_comm (C (⅟(2 : R))) 2, two_mul_C_invOf_two, one_mul]

/-- Product of the kernel roots: `(z r_1) r_2 = z`. -/
theorem regZR1_mul_regR2 {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regZR1 σ τ * regR2 σ τ = X := by
  have h4 : 4 * (X * (regZR1 σ τ * regR2 σ τ)) = 4 * (X * X) := by
    have h1 := two_mul_regZR1 σ τ
    have h2 := two_mul_X_mul_regR2 σ τ
    have hW := regW_sq σ τ
    have hD := regDiscriminantSq_eq σ τ
    linear_combination
      (2 * X * regR2 σ τ) * h1 + (regKernelB σ τ + regW σ τ) * h2 - hW - hD
  have hX : X * (regZR1 σ τ * regR2 σ τ) = X * X := by
    have hinv4 : C (⅟(2 : R)) * C (⅟(2 : R)) * (4 : R⟦X⟧) = 1 := by
      have h2 := two_mul_C_invOf_two (R := R)
      linear_combination (2 * C (⅟(2 : R)) + 1) * h2
    calc
      X * (regZR1 σ τ * regR2 σ τ)
          = (C (⅟(2 : R)) * C (⅟(2 : R)) * 4) * (X * (regZR1 σ τ * regR2 σ τ)) := by
            rw [hinv4, one_mul]
      _ = C (⅟(2 : R)) * C (⅟(2 : R)) * (4 * (X * (regZR1 σ τ * regR2 σ τ))) := by ring
      _ = C (⅟(2 : R)) * C (⅟(2 : R)) * (4 * (X * X)) := by rw [h4]
      _ = (C (⅟(2 : R)) * C (⅟(2 : R)) * 4) * (X * X) := by ring
      _ = X * X := by rw [hinv4, one_mul]
  exact mul_left_cancel_X hX

/-- Quadratic kernel equation satisfied by the bad root `r_2`: `z r_2^2 - B(z) r_2 + z = 0`. -/
theorem regR2_quadratic {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    X * regR2 σ τ ^ 2 - regKernelB σ τ * regR2 σ τ + X = 0 := by
  have hsum := regZR1_add_X_mul_regR2 σ τ
  have hprod := regZR1_mul_regR2 σ τ
  linear_combination regR2 σ τ * hsum - hprod

/-- Factorization of the common kernel denominator as `(z u - z r_1) (u - r_2)`. -/
theorem regKernelDenom_eq_mul {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regKernelDenom σ τ = (C (X : R⟦X⟧) * X - C (regZR1 σ τ)) * (X - C (regR2 σ τ)) := by
  rw [regKernelDenom_def]
  have hsum : C (regZR1 σ τ + X * regR2 σ τ) = C (regKernelB σ τ) :=
    congrArg C (regZR1_add_X_mul_regR2 σ τ)
  have hprod : C (regZR1 σ τ * regR2 σ τ) = C (X : R⟦X⟧) :=
    congrArg C (regZR1_mul_regR2 σ τ)
  simp only [map_add, map_mul] at hsum hprod
  linear_combination X * hsum - hprod

/-! ## Dividing Out the Bad Factor `u - r_2` -/

/-- Reduced numerator for `F(u)` after dividing out the bad kernel factor `u - r_2`. -/
noncomputable def regReducedNumF {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -(C (regR2 σ τ) + X +
      C (X ^ 2 * C σ * regGSeries σ τ 0 + X ^ 2 * C σ * regHSeries σ τ 0 -
          X ^ 2 * regGSeries σ τ 0 - X ^ 2 * regHSeries σ τ 0 + C σ * X - X -
          X * C σ * regGSeries σ τ 0 - X * C σ * regHSeries σ τ 0)) *
    C (X : R⟦X⟧)

theorem regReducedNumF_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regReducedNumF σ τ =
      -(C (regR2 σ τ) + X +
          C (X ^ 2 * C σ * regGSeries σ τ 0 + X ^ 2 * C σ * regHSeries σ τ 0 -
              X ^ 2 * regGSeries σ τ 0 - X ^ 2 * regHSeries σ τ 0 + C σ * X - X -
              X * C σ * regGSeries σ τ 0 - X * C σ * regHSeries σ τ 0)) *
        C (X : R⟦X⟧) := by
  rfl

/-- Reduced numerator for `G(u)` after dividing out the bad kernel factor `u - r_2`. -/
noncomputable def regReducedNumG {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  C (regR2 σ τ * X + X ^ 3 * C σ * regGSeries σ τ 0 - X ^ 3 * regGSeries σ τ 0 +
      X ^ 3 * C σ * regHSeries σ τ 0 - X ^ 3 * regHSeries σ τ 0 +
      C (τ * σ) * X ^ 2 - X ^ 2 - 1) +
    C (X : R⟦X⟧) * X

theorem regReducedNumG_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regReducedNumG σ τ =
      C (regR2 σ τ * X + X ^ 3 * C σ * regGSeries σ τ 0 - X ^ 3 * regGSeries σ τ 0 +
          X ^ 3 * C σ * regHSeries σ τ 0 - X ^ 3 * regHSeries σ τ 0 +
          C (τ * σ) * X ^ 2 - X ^ 2 - 1) +
        C (X : R⟦X⟧) * X := by
  rfl

/-- Reduced numerator for `H(u)` after dividing out the bad kernel factor `u - r_2`. -/
noncomputable def regReducedNumH {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -C (X ^ 2 * (regHSeries σ τ 0 + C τ - 1 + regGSeries σ τ 0))

theorem regReducedNumH_def {R : Type*} [CommRing R] (σ τ : R) :
    regReducedNumH σ τ =
      -C (X ^ 2 * (regHSeries σ τ 0 + C τ - 1 + regGSeries σ τ 0)) := by
  rfl

/-- Reduced bivariate equation for `F(u)` after cancelling `u - r_2`. -/
theorem regReducedDenom_mul_regFGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (regZR1 σ τ)) * regFGen σ τ = regReducedNumF σ τ := by
  have h := regKernelDenom_mul_regFGen σ τ
  rw [regKernelDenom_eq_mul] at h
  let cF : R⟦X⟧ :=
    X ^ 2 * C σ * regGSeries σ τ 0 + X ^ 2 * C σ * regHSeries σ τ 0 -
      X ^ 2 * regGSeries σ τ 0 - X ^ 2 * regHSeries σ τ 0 + C σ * X - X -
      X * C σ * regGSeries σ τ 0 - X * C σ * regHSeries σ τ 0
  have hdiv :
      regNumF σ τ = (X - C (regR2 σ τ)) * regReducedNumF σ τ +
        C (-X * regR2 σ τ * (regR2 σ τ + cF)) := by
    rw [regNumF_def, regReducedNumF_def]
    simp only [cF, map_add, map_sub, map_mul, map_pow, map_neg]
    ring
  rw [hdiv] at h
  exact (cancel_bad_factor (constantCoeff_regR2 σ τ) h).2

/-- Reduced bivariate equation for `G(u)` after cancelling `u - r_2`. -/
theorem regReducedDenom_mul_regGGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (regZR1 σ τ)) * regGGen σ τ = regReducedNumG σ τ := by
  have h := regKernelDenom_mul_regGGen σ τ
  rw [regKernelDenom_eq_mul] at h
  let cG : R⟦X⟧ :=
    X ^ 3 * C σ * regGSeries σ τ 0 - X ^ 3 * regGSeries σ τ 0 +
      X ^ 3 * C σ * regHSeries σ τ 0 - X ^ 3 * regHSeries σ τ 0 +
      C (τ * σ) * X ^ 2 - X ^ 2 - 1
  have hdiv :
      regNumG σ τ = (X - C (regR2 σ τ)) * regReducedNumG σ τ +
        C (X ^ 2 * regGSeries σ τ 0 + X ^ 2 * regHSeries σ τ 0 + X +
            regR2 σ τ * (regR2 σ τ * X + cG)) := by
    rw [regNumG_def, regReducedNumG_def]
    simp only [cG, map_add, map_sub, map_mul, map_pow, map_one]
    ring
  rw [hdiv] at h
  exact (cancel_bad_factor (constantCoeff_regR2 σ τ) h).2

/-- Reduced bivariate equation for `H(u)` after cancelling `u - r_2`. -/
theorem regReducedDenom_mul_regHGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (regZR1 σ τ)) * regHGen σ τ = regReducedNumH σ τ := by
  have h := regKernelDenom_mul_regHGen σ τ
  rw [regKernelDenom_eq_mul] at h
  have hdiv :
      regNumH σ τ = (X - C (regR2 σ τ)) * regReducedNumH σ τ +
        C (-regR2 σ τ * X ^ 2 * (regHSeries σ τ 0 + C τ - 1 + regGSeries σ τ 0) -
            X * (1 - regGSeries σ τ 0 - regHSeries σ τ 0 +
              X * regGSeries σ τ 0 + X * regHSeries σ τ 0)) := by
    rw [regNumH_def, regReducedNumH_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hdiv] at h
  exact (cancel_bad_factor (constantCoeff_regR2 σ τ) h).2

/-! ## Boundary Equations at `u = 0` and Closed Forms for `G(0)`, `H(0)`, and `G(0) + H(0)` -/

/-- Setting `u = 0` in the reduced `G`-equation yields a linear relation for `g_0` and `h_0`. -/
theorem regG0_reduced_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    -regZR1 σ τ * regGSeries σ τ 0 =
      regR2 σ τ * X + X ^ 3 * C (σ - 1) * (regGSeries σ τ 0 + regHSeries σ τ 0) +
        C (τ * σ) * X ^ 2 - X ^ 2 - 1 := by
  have h0 := congrArg constantCoeff (regReducedDenom_mul_regGGen σ τ)
  rw [regReducedNumG_def] at h0
  simp only [map_mul, map_sub, map_add, constantCoeff_C, constantCoeff_X, mul_zero,
    zero_sub, add_zero] at h0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_regGGen] at h0
  rw [h0]
  simp only [map_sub, map_mul, map_one]
  ring

/-- Setting `u = 0` in the reduced `H`-equation yields a linear relation for `h_0` and `g_0`. -/
theorem regH0_reduced_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    -regZR1 σ τ * regHSeries σ τ 0 =
      -X ^ 2 * (regHSeries σ τ 0 + C τ - 1 + regGSeries σ τ 0) := by
  have h0 := congrArg constantCoeff (regReducedDenom_mul_regHGen σ τ)
  rw [regReducedNumH_def] at h0
  simp only [map_mul, map_sub, map_neg, constantCoeff_C, constantCoeff_X, mul_zero,
    zero_sub] at h0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_regHGen] at h0
  simpa [neg_mul] using h0

/-- The excursion generating series equals `G(0) + H(0)`. -/
theorem regExcursionSeries_eq_G0_add_H0 {R : Type*} [CommSemiring R] (σ τ : R) :
    regExcursionSeries σ τ = regGSeries σ τ 0 + regHSeries σ τ 0 :=
  regExcursionSeries_eq_add σ τ

private theorem regD2_mul_sum {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    (-1 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + X + regR2 σ τ * X) *
        (regGSeries σ τ 0 + regHSeries σ τ 0) =
      regR2 σ τ * X + C (τ * σ) * X ^ 2 - C τ * X ^ 2 - 1 := by
  have hG := regG0_reduced_eq σ τ
  have hH := regH0_reduced_eq σ τ
  have hsum := regZR1_add_X_mul_regR2 σ τ
  rw [regKernelB_def] at hsum
  simp only [map_add, map_sub, map_mul, map_one] at hG hH hsum ⊢
  linear_combination hG + hH + (regGSeries σ τ 0 + regHSeries σ τ 0) * hsum

/-- Closed form for the excursion generating series `G(0) + H(0)` in terms of `W`. -/
theorem regExcursionSeries_closed {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * X ^ 2 * (-X - C σ + X * C σ) * regExcursionSeries σ τ =
      -1 + regW σ τ - X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 +
        C τ * X ^ 3 + X + X ^ 2 - 2 * C σ * X ^ 2 + C σ * X ^ 3 := by
  rw [regExcursionSeries_eq_G0_add_H0]
  let D2 : R⟦X⟧ :=
    -1 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + X + regR2 σ τ * X
  have hD2_unit : IsUnit D2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hconst : constantCoeff D2 = -1 := by
      simp [D2, constantCoeff_regR2]
    rw [hconst]
    exact isUnit_one.neg
  have hmul :
      (2 * D2) * (2 * X ^ 2 * (-X - C σ + X * C σ) * (regGSeries σ τ 0 + regHSeries σ τ 0) -
        (-1 + regW σ τ - X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 +
          C τ * X ^ 3 + X + X ^ 2 - 2 * C σ * X ^ 2 + C σ * X ^ 3)) = 0 := by
    have hS := regD2_mul_sum σ τ
    have hR := two_mul_X_mul_regR2 σ τ
    have hW := regW_sq σ τ
    have hD := regDiscriminantSq_eq σ τ
    rw [regKernelB_def] at hR hD
    simp only [D2, map_add, map_sub, map_mul, map_one] at hS hR hD ⊢
    linear_combination
      4 * X ^ 2 * (-X - C σ + X * C σ) * hS +
      (2 * X ^ 2 * (-X - C σ + X * C σ) -
        (-1 + regW σ τ - X ^ 3 + C τ * C σ * X ^ 2 - C τ * C σ * X ^ 3 +
          C τ * X ^ 3 + X + X ^ 2 - 2 * C σ * X ^ 2 + C σ * X ^ 3)) * hR +
      hW + hD
  have h2D2_unit : IsUnit (2 * D2) := by
    refine IsUnit.mul ?_ hD2_unit
    rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
    exact isUnit_of_invertible (2 : R)
  exact sub_eq_zero.mp (h2D2_unit.mul_right_eq_zero.mp hmul)

/-- Closed form for `H(0)` in terms of `W`. -/
theorem regH0_closed {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    -2 * X ^ 2 * (-C σ + C σ * X - X) * regHSeries σ τ 0 =
      -C (τ * σ) * X ^ 2 + 2 * C (τ * σ) * X ^ 3 - C τ * X ^ 3 -
        C (τ * σ) * X ^ 4 + C τ * X ^ 4 + C σ * X ^ 4 - X ^ 4 - C σ * X ^ 3 +
        X * regW σ τ - 2 * X + 1 - regW σ τ := by
  have hunit : IsUnit (regKernelB σ τ + regW σ τ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, constantCoeff_regKernelB,
      constantCoeff_regW, ← two_mul, mul_one]
    exact isUnit_of_invertible (2 : R)
  have hmul :
      (regKernelB σ τ + regW σ τ) *
        (-2 * X ^ 2 * (-C σ + C σ * X - X) * regHSeries σ τ 0 -
          (-C (τ * σ) * X ^ 2 + 2 * C (τ * σ) * X ^ 3 - C τ * X ^ 3 -
            C (τ * σ) * X ^ 4 + C τ * X ^ 4 + C σ * X ^ 4 - X ^ 4 - C σ * X ^ 3 +
            X * regW σ τ - 2 * X + 1 - regW σ τ)) = 0 := by
    have hBH :
        (regKernelB σ τ + regW σ τ) * regHSeries σ τ 0 =
          2 * X ^ 2 * (regHSeries σ τ 0 + C τ - 1 + regGSeries σ τ 0) := by
      have hH := regH0_reduced_eq σ τ
      have hZR := two_mul_regZR1 σ τ
      linear_combination -2 * hH - regHSeries σ τ 0 * hZR
    have hS := regExcursionSeries_closed σ τ
    rw [regExcursionSeries_eq_G0_add_H0] at hS
    have hW := regW_sq σ τ
    have hD := regDiscriminantSq_eq σ τ
    rw [regKernelB_def] at hBH hD ⊢
    simp only [map_add, map_sub, map_mul, map_one] at hBH hS hD ⊢
    linear_combination
      (-2 * X ^ 2 * (-C σ + C σ * X - X)) * hBH -
      2 * X ^ 2 * hS +
      (1 - X) * hW + (1 - X) * hD
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

/-- Closed form for `G(0)` in terms of `W`. -/
theorem regG0_closed {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    2 * X * (-C σ + C σ * X - X) * regGSeries σ τ 0 =
      C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + C τ * X ^ 3 + C σ * X ^ 3 -
        X ^ 3 - X ^ 2 + X - 2 * C σ * X + regW σ τ - 1 := by
  apply mul_left_cancel_X
  have hS := regExcursionSeries_closed σ τ
  rw [regExcursionSeries_eq_G0_add_H0] at hS
  have hH := regH0_closed σ τ
  linear_combination hS + hH

/-! ## Full Bivariate Closed Forms in Terms of `R = r_2` -/

/-- Common denominator for the closed-form bivariate generating series `F(u)`, `G(u)`, `H(u)`
expressed in terms of `R = r_2`. -/
noncomputable def regClosedDenom {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  (C (regR2 σ τ * X - C (τ * σ) * X ^ 3 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - X ^ 2 - 1 + X -
      X ^ 3 + C σ * X ^ 3) + C (X : R⟦X⟧) * X) *
    C (-1 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + X + regR2 σ τ * X)

theorem regClosedDenom_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedDenom σ τ =
      (C (regR2 σ τ * X - C (τ * σ) * X ^ 3 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - X ^ 2 - 1 + X -
          X ^ 3 + C σ * X ^ 3) + C (X : R⟦X⟧) * X) *
        C (-1 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + X + regR2 σ τ * X) := by
  rfl

/-- Explicit closed-form numerator for `F(u)` over `regClosedDenom σ τ` in terms of `R = r_2`. -/
noncomputable def regClosedNumF {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -C (X : R⟦X⟧) *
    (C (regR2 σ τ ^ 2 * X - X ^ 3 * regR2 σ τ - C (τ * σ) * X ^ 3 * regR2 σ τ +
        C τ * X ^ 3 * regR2 σ τ + C σ * X ^ 3 * regR2 σ τ +
        regR2 σ τ * C (τ * σ) * X ^ 2 - regR2 σ τ * X ^ 2 + regR2 σ τ * X - regR2 σ τ + X) +
      C (regR2 σ τ * X - C (τ * σ) * X ^ 3 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 + X - 1) * X)

theorem regClosedNumF_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedNumF σ τ =
      -C (X : R⟦X⟧) *
        (C (regR2 σ τ ^ 2 * X - X ^ 3 * regR2 σ τ - C (τ * σ) * X ^ 3 * regR2 σ τ +
            C τ * X ^ 3 * regR2 σ τ + C σ * X ^ 3 * regR2 σ τ +
            regR2 σ τ * C (τ * σ) * X ^ 2 - regR2 σ τ * X ^ 2 +
            regR2 σ τ * X - regR2 σ τ + X) +
          C (regR2 σ τ * X - C (τ * σ) * X ^ 3 + C τ * X ^ 3 +
            C (τ * σ) * X ^ 2 + X - 1) * X) := by
  rfl

/-- Explicit closed-form numerator for `G(u)` over `regClosedDenom σ τ` in terms of `R = r_2`. -/
noncomputable def regClosedNumG {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  C (1 - 2 * C (τ * σ) * X ^ 2 + 2 * C (τ * σ) * X ^ 3 - C τ * X ^ 3 +
      2 * C (τ * σ) * X ^ 3 * regR2 σ τ - C (τ * σ) * X ^ 4 * regR2 σ τ -
      X ^ 3 * regR2 σ τ + regR2 σ τ * X ^ 2 - X ^ 4 * regR2 σ τ + regR2 σ τ ^ 2 * X ^ 2 -
      X + C τ * X ^ 4 * regR2 σ τ + C σ * X ^ 4 * regR2 σ τ - C (σ * τ) * X ^ 5 +
      X ^ 2 - C (τ ^ 2 * σ ^ 2) * X ^ 5 - C (τ * σ) * X ^ 4 + C (τ ^ 2 * σ) * X ^ 5 +
      C (τ ^ 2 * σ ^ 2) * X ^ 4 + C (τ * σ ^ 2) * X ^ 5 - 2 * regR2 σ τ * X - C σ * X ^ 3) +
    C (regR2 σ τ * X ^ 2 - C (τ * σ) * X ^ 4 + C τ * X ^ 4 + C (τ * σ) * X ^ 3 +
        X ^ 2 - X) * X

theorem regClosedNumG_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedNumG σ τ =
      C (1 - 2 * C (τ * σ) * X ^ 2 + 2 * C (τ * σ) * X ^ 3 - C τ * X ^ 3 +
          2 * C (τ * σ) * X ^ 3 * regR2 σ τ - C (τ * σ) * X ^ 4 * regR2 σ τ -
          X ^ 3 * regR2 σ τ + regR2 σ τ * X ^ 2 - X ^ 4 * regR2 σ τ + regR2 σ τ ^ 2 * X ^ 2 -
          X + C τ * X ^ 4 * regR2 σ τ + C σ * X ^ 4 * regR2 σ τ - C (σ * τ) * X ^ 5 +
          X ^ 2 - C (τ ^ 2 * σ ^ 2) * X ^ 5 - C (τ * σ) * X ^ 4 + C (τ ^ 2 * σ) * X ^ 5 +
          C (τ ^ 2 * σ ^ 2) * X ^ 4 + C (τ * σ ^ 2) * X ^ 5 - 2 * regR2 σ τ * X -
          C σ * X ^ 3) +
        C (regR2 σ τ * X ^ 2 - C (τ * σ) * X ^ 4 + C τ * X ^ 4 + C (τ * σ) * X ^ 3 +
            X ^ 2 - X) * X := by
  rfl

/-- Explicit closed-form numerator for `H(u)` over `regClosedDenom σ τ` in terms of `R = r_2`. -/
noncomputable def regClosedNumH {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -C (X ^ 2 * (-C τ + C (τ ^ 2) * X ^ 3 + C (τ ^ 2 * σ) * X ^ 2 - C (τ ^ 2 * σ) * X ^ 3 -
      C τ * X ^ 2 + C τ * X + regR2 σ τ * C τ * X - C τ * X ^ 3 + C (τ * σ) * X ^ 3 - X))

theorem regClosedNumH_def {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedNumH σ τ =
      -C (X ^ 2 * (-C τ + C (τ ^ 2) * X ^ 3 + C (τ ^ 2 * σ) * X ^ 2 - C (τ ^ 2 * σ) * X ^ 3 -
          C τ * X ^ 2 + C τ * X + regR2 σ τ * C τ * X - C τ * X ^ 3 +
          C (τ * σ) * X ^ 3 - X)) := by
  rfl

private theorem regClosedDenom_eq_reduced_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (σ τ : R) :
    regClosedDenom σ τ =
      C (-1 + C τ * X ^ 3 + C (τ * σ) * X ^ 2 - C (τ * σ) * X ^ 3 + X + regR2 σ τ * X) *
        (C (X : R⟦X⟧) * X - C (regZR1 σ τ)) := by
  rw [regClosedDenom_def]
  have hsum := congrArg C (regZR1_add_X_mul_regR2 σ τ)
  rw [regKernelB_def] at hsum
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one] at hsum ⊢
  linear_combination
    (-1 + C (C τ) * C (X : R⟦X⟧) ^ 3 + C (C τ) * C (C σ) * C (X : R⟦X⟧) ^ 2 -
      C (C τ) * C (C σ) * C (X : R⟦X⟧) ^ 3 + C (X : R⟦X⟧) +
      C (regR2 σ τ) * C (X : R⟦X⟧)) * hsum

/-- Full bivariate closed form for `F(u)` in terms of `R = r_2`. -/
theorem regClosedDenom_mul_regFGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedDenom σ τ * regFGen σ τ = regClosedNumF σ τ := by
  rw [regClosedDenom_eq_reduced_mul, mul_assoc, regReducedDenom_mul_regFGen,
    regReducedNumF_def, regClosedNumF_def]
  have hS := congrArg C (regD2_mul_sum σ τ)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one] at hS ⊢
  linear_combination
    -(C (X : R⟦X⟧) ^ 3 * C (C σ) - C (X : R⟦X⟧) ^ 3 - C (X : R⟦X⟧) ^ 2 * C (C σ)) * hS

/-- Full bivariate closed form for `G(u)` in terms of `R = r_2`. -/
theorem regClosedDenom_mul_regGGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedDenom σ τ * regGGen σ τ = regClosedNumG σ τ := by
  rw [regClosedDenom_eq_reduced_mul, mul_assoc, regReducedDenom_mul_regGGen,
    regReducedNumG_def, regClosedNumG_def]
  have hS := congrArg C (regD2_mul_sum σ τ)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one] at hS ⊢
  linear_combination (C (X : R⟦X⟧) ^ 3 * C (C σ) - C (X : R⟦X⟧) ^ 3) * hS

/-- Full bivariate closed form for `H(u)` in terms of `R = r_2`. -/
theorem regClosedDenom_mul_regHGen {R : Type*} [CommRing R] [Invertible (2 : R)] (σ τ : R) :
    regClosedDenom σ τ * regHGen σ τ = regClosedNumH σ τ := by
  rw [regClosedDenom_eq_reduced_mul, mul_assoc, regReducedDenom_mul_regHGen,
    regReducedNumH_def, regClosedNumH_def]
  have hS := congrArg C (regD2_mul_sum σ τ)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one] at hS ⊢
  linear_combination -C (X : R⟦X⟧) ^ 2 * hS

end Papers.arxiv_2501_13645
