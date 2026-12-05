module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2506_15336.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Algebraic Characterization via Characteristic Polynomial Resultants in `SL(n, ℂ)`

This module formalizes Section 4, Part 1 (`\label{sec:AC}`, Theorem `\label{RT}`, `main.tex`
lines 139–162 and 596–680) of Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate Reversibility
in Complex Special Linear Groups* (`arXiv:2506.15336`, `main.tex`).
All declarations are isolated inside `namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Resultant of the characteristic polynomial and its derivative**:
  - `charpolyDerivResultant`, `charpolyDerivResultant_def`,
    `charpolyDerivResultant_eq_resultant`, `charpolyDerivResultant_eq_sign_mul_discr`.
- **Pairwise eigenvalue-difference identities (`main.tex` lines 621–642)**:
  - `exp_sub_exp_neg_sq`, `exp_pair_diff_sq`, `exp_pair_diff_neg_sq`,
    `exp_pair_unit_diff_sq`, `exp_unit_sub_sq`.
- **Determinant phase cancellation and sign parity (`main.tex` lines 656–668)**:
  - `charpoly_roots_prod_eq_one`, `sign_parity_charpoly_discr`,
    `resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic`.
- **Algebraic characterization of regular $k$-loxodromic elements (Theorem `\label{RT}`)**:
  - `isRegular_even_isKLoxodromic_iff_resultant_pos` (Theorem `\label{RT}`(i)),
  - `isRegular_odd_isKLoxodromic_iff_resultant_neg` (Theorem `\label{RT}`(ii)),
  - `not_isRegular_iff_resultant_eq_zero` (Theorem `\label{RT}`(iii)).

## Source correspondence

- Section 1 (`Theorem \label{RT}`, `lines 139–162`) and Section 4 (`\label{sec:AC}`,
  `lines 596–680`):
  - Resultant $R(\chi_A, \chi_A')$: `charpolyDerivResultant`,
    `charpolyDerivResultant_eq_resultant`.
  - Pairwise root-difference factorizations (`lines 621–642`): `exp_sub_exp_neg_sq`,
    `exp_pair_diff_sq`, `exp_pair_diff_neg_sq`, `exp_pair_unit_diff_sq`, `exp_unit_sub_sq`.
  - Determinant phase cancellation and sign parity (`lines 656–668`):
    `charpoly_roots_prod_eq_one`, `sign_parity_charpoly_discr`,
    `resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic`.
  - Main characterization (`lines 147–161`, `671–679`):
    `isRegular_even_isKLoxodromic_iff_resultant_pos`,
    `isRegular_odd_isKLoxodromic_iff_resultant_neg`,
    `not_isRegular_iff_resultant_eq_zero`.

## Formalization Notes

None in the results formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups Polynomial

/-! ### Resultant of `χ_A` and `χ_A'` -/

/-- The resultant `R(χ_A, χ_A')` of the characteristic polynomial `χ_A` of `A : SL(n, ℂ)` and its
formal derivative `χ_A'`, evaluated at degree bounds `n` and `n - 1`. -/
noncomputable def charpolyDerivResultant {n : ℕ} (A : SL(n, ℂ)) : ℂ :=
  Polynomial.resultant
    (A : Matrix (Fin n) (Fin n) ℂ).charpoly
    (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative
    n (n - 1)

/-- Definitional unfolding of `charpolyDerivResultant`. -/
theorem charpolyDerivResultant_def {n : ℕ} (A : SL(n, ℂ)) :
    charpolyDerivResultant A =
      Polynomial.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative
        n (n - 1) :=
  rfl

/-- For `A : SL(n, ℂ)`, `charpolyDerivResultant A` agrees with `Polynomial.resultant χ_A χ_A'`
using natural degree bounds (in particular for all `1 ≤ n`). -/
theorem charpolyDerivResultant_eq_resultant {n : ℕ} (A : SL(n, ℂ)) :
    charpolyDerivResultant A =
      Polynomial.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative := by
  have hdeg : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [charpolyDerivResultant_def, Polynomial.natDegree_derivative, hdeg]

/-- Relation between `charpolyDerivResultant A` and the discriminant of `χ_A`. -/
theorem charpolyDerivResultant_eq_sign_mul_discr {n : ℕ} (A : SL(n, ℂ)) :
    charpolyDerivResultant A =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * (A : Matrix (Fin n) (Fin n) ℂ).charpoly.discr := by
  have hmon : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hbounds :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative n (n - 1) =
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree
        ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree - 1) := by
    congr 2 <;> omega
  rw [charpolyDerivResultant_def, hbounds, hmon.resultant_deriv, hdeg]

/-! ### Pairwise eigenvalue-difference identities -/

/-- Squared difference between a reciprocal-modulus complex pair `e^{ℓ + iθ}` and `e^{-ℓ + iθ}`. -/
theorem exp_sub_exp_neg_sq (ℓ θ : ℝ) :
    (Complex.exp ((ℓ : ℂ) + Complex.I * θ) - Complex.exp (-(ℓ : ℂ) + Complex.I * θ)) ^ 2 =
      Complex.exp (2 * Complex.I * θ) * ((2 * Real.sinh ℓ : ℝ) : ℂ) ^ 2 := by
  have h1 : Complex.exp ((ℓ : ℂ) + Complex.I * θ) =
      Complex.exp (Complex.I * θ) * Complex.exp (ℓ : ℂ) := by
    rw [Complex.exp_add, mul_comm]
  have h2 : Complex.exp (-(ℓ : ℂ) + Complex.I * θ) =
      Complex.exp (Complex.I * θ) * Complex.exp (-(ℓ : ℂ)) := by
    rw [Complex.exp_add, mul_comm]
  have hsinh : Complex.exp (ℓ : ℂ) - Complex.exp (-(ℓ : ℂ)) = ((2 * Real.sinh ℓ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Real.sinh_eq]
    push_cast
    ring
  rw [h1, h2, ← mul_sub, hsinh, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma exp_sub_mul_exp_neg_sub (ℓ₁ θ₁ ℓ₂ θ₂ : ℝ) :
    (Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) - Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂)) *
      (Complex.exp (-(ℓ₁ : ℂ) + Complex.I * θ₁) -
        Complex.exp (-(ℓ₂ : ℂ) + Complex.I * θ₂)) =
      -Complex.exp (Complex.I * θ₁ + Complex.I * θ₂) *
        ((2 * Real.cosh (ℓ₁ - ℓ₂) - 2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) := by
  set a₁ := Complex.exp (ℓ₁ : ℂ)
  set b₁ := Complex.exp (-(ℓ₁ : ℂ))
  set a₂ := Complex.exp (ℓ₂ : ℂ)
  set b₂ := Complex.exp (-(ℓ₂ : ℂ))
  set u₁ := Complex.exp (Complex.I * θ₁)
  set u₂ := Complex.exp (Complex.I * θ₂)
  have hab₁ : a₁ * b₁ = 1 := by
    simp only [a₁, b₁, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hab₂ : a₂ * b₂ = 1 := by
    simp only [a₂, b₂, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : u₁ ^ 2 + u₂ ^ 2 = (u₁ * u₂) * ((2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) := by
    have hcos_def :
        Complex.exp (Complex.I * (θ₁ - θ₂)) + Complex.exp (-(Complex.I * (θ₁ - θ₂))) =
          ((2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (θ₁ - θ₂)) =
          Complex.cos (θ₁ - θ₂) + Complex.sin (θ₁ - θ₂) * Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]
      have h2 : Complex.exp (-(Complex.I * (θ₁ - θ₂))) =
          Complex.cos (θ₁ - θ₂) - Complex.sin (θ₁ - θ₂) * Complex.I := by
        have hneg : -(Complex.I * ((θ₁ : ℂ) - θ₂)) = (-(θ₁ - θ₂) : ℝ) * Complex.I := by
          push_cast
          ring
        rw [hneg, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2]
      push_cast
      ring
    rw [← hcos_def, mul_add]
    congr 1
    · simp only [u₁, u₂, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · simp only [u₁, u₂, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
  have hcosh : a₁ * b₂ + a₂ * b₁ = ((2 * Real.cosh (ℓ₁ - ℓ₂) : ℝ) : ℂ) := by
    have h1 : a₁ * b₂ = ((Real.exp (ℓ₁ - ℓ₂) : ℝ) : ℂ) := by
      simp only [a₁, b₂, ← Complex.exp_add, ← sub_eq_add_neg, ← Complex.ofReal_sub,
        Complex.ofReal_exp]
    have h2 : a₂ * b₁ = ((Real.exp (-(ℓ₁ - ℓ₂)) : ℝ) : ℂ) := by
      simp only [a₂, b₁, ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_sub]
      congr 1
      ring
    rw [h1, h2, Real.cosh_eq]
    push_cast
    ring
  have hprod :
      (Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) - Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂)) *
        (Complex.exp (-(ℓ₁ : ℂ) + Complex.I * θ₁) -
          Complex.exp (-(ℓ₂ : ℂ) + Complex.I * θ₂)) =
        (u₁ ^ 2 + u₂ ^ 2) - (a₁ * b₂ + a₂ * b₁) * (u₁ * u₂) := by
    have he1 : Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) = a₁ * u₁ := Complex.exp_add _ _
    have he2 : Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂) = a₂ * u₂ := Complex.exp_add _ _
    have he3 : Complex.exp (-(ℓ₁ : ℂ) + Complex.I * θ₁) = b₁ * u₁ := Complex.exp_add _ _
    have he4 : Complex.exp (-(ℓ₂ : ℂ) + Complex.I * θ₂) = b₂ * u₂ := Complex.exp_add _ _
    rw [he1, he2, he3, he4]
    calc (a₁ * u₁ - a₂ * u₂) * (b₁ * u₁ - b₂ * u₂)
        = (a₁ * b₁) * u₁ ^ 2 + (a₂ * b₂) * u₂ ^ 2 - (a₁ * b₂ + a₂ * b₁) * (u₁ * u₂) := by ring
      _ = (u₁ ^ 2 + u₂ ^ 2) - (a₁ * b₂ + a₂ * b₁) * (u₁ * u₂) := by
          rw [hab₁, hab₂, one_mul, one_mul]
  rw [hprod, hcos, hcosh, ← Complex.exp_add]
  push_cast
  ring

/-- Product of squared differences between two same-sign non-unit eigenvalue pairs. -/
theorem exp_pair_diff_sq (ℓ₁ θ₁ ℓ₂ θ₂ : ℝ) :
    (Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) - Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂)) ^ 2 *
      (Complex.exp (-(ℓ₁ : ℂ) + Complex.I * θ₁) -
        Complex.exp (-(ℓ₂ : ℂ) + Complex.I * θ₂)) ^ 2 =
      Complex.exp (2 * Complex.I * θ₁ + 2 * Complex.I * θ₂) *
        ((2 * Real.cosh (ℓ₁ - ℓ₂) - 2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) ^ 2 := by
  have h := congrArg (fun z : ℂ ↦ z ^ 2) (exp_sub_mul_exp_neg_sub ℓ₁ θ₁ ℓ₂ θ₂)
  rw [mul_pow, neg_mul, neg_sq, mul_pow, ← Complex.exp_nat_mul] at h
  convert h using 3
  push_cast
  ring

/-- Product of squared cross-differences between two non-unit eigenvalue pairs. -/
theorem exp_pair_diff_neg_sq (ℓ₁ θ₁ ℓ₂ θ₂ : ℝ) :
    (Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) - Complex.exp (-(ℓ₂ : ℂ) + Complex.I * θ₂)) ^ 2 *
      (Complex.exp (-(ℓ₁ : ℂ) + Complex.I * θ₁) -
        Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂)) ^ 2 =
      Complex.exp (2 * Complex.I * θ₁ + 2 * Complex.I * θ₂) *
        ((2 * Real.cosh (ℓ₁ + ℓ₂) - 2 * Real.cos (θ₁ - θ₂) : ℝ) : ℂ) ^ 2 := by
  simpa [sub_neg_eq_add] using exp_pair_diff_sq ℓ₁ θ₁ (-ℓ₂) θ₂

/-- Product of squared differences between a non-unit pair `e^{±ℓ + iθ}` and `e^{iφ}`. -/
theorem exp_pair_unit_diff_sq (ℓ θ φ : ℝ) :
    (Complex.exp ((ℓ : ℂ) + Complex.I * θ) - Complex.exp (Complex.I * φ)) ^ 2 *
      (Complex.exp (-(ℓ : ℂ) + Complex.I * θ) - Complex.exp (Complex.I * φ)) ^ 2 =
      Complex.exp (2 * Complex.I * θ + 2 * Complex.I * φ) *
        ((2 * Real.cosh ℓ - 2 * Real.cos (θ - φ) : ℝ) : ℂ) ^ 2 := by
  simpa using exp_pair_diff_sq ℓ θ 0 φ

/-- Squared difference between two unit-modulus eigenvalues `e^{iφ₁}` and `e^{iφ₂}`. -/
theorem exp_unit_sub_sq (φ₁ φ₂ : ℝ) :
    (Complex.exp (Complex.I * φ₁) - Complex.exp (Complex.I * φ₂)) ^ 2 =
      -Complex.exp (Complex.I * φ₁ + Complex.I * φ₂) *
        ((2 - 2 * Real.cos (φ₁ - φ₂) : ℝ) : ℂ) := by
  have h := exp_sub_mul_exp_neg_sub 0 φ₁ 0 φ₂
  simpa [sq, Real.cosh_zero] using h

/-! ### Positivity of real trigonometric/hyperbolic factors -/

private lemma two_sinh_sq_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < (2 * Real.sinh ℓ) ^ 2 :=
  sq_pos_of_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hℓ))

private lemma two_cosh_add_sub_two_cos_sq_pos {ℓ₁ ℓ₂ θ₁ θ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    0 < (2 * Real.cosh (ℓ₁ + ℓ₂) - 2 * Real.cos (θ₁ - θ₂)) ^ 2 := by
  apply sq_pos_of_pos
  have hcosh : 1 < Real.cosh (ℓ₁ + ℓ₂) := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_pos]
    linarith
  have hcos : Real.cos (θ₁ - θ₂) ≤ 1 := Real.cos_le_one _
  linarith

private lemma two_cosh_sub_two_cos_sq_pos_of_pos {ℓ θ φ : ℝ} (hℓ : 0 < ℓ) :
    0 < (2 * Real.cosh ℓ - 2 * Real.cos (θ - φ)) ^ 2 := by
  apply sq_pos_of_pos
  have hcosh : 1 < Real.cosh ℓ := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_pos]
    exact hℓ.ne'
  have hcos : Real.cos (θ - φ) ≤ 1 := Real.cos_le_one _
  linarith

private lemma exp_I_eq_of_cos_eq_one {θ₁ θ₂ : ℝ} (hcos : Real.cos (θ₁ - θ₂) = 1) :
    Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) := by
  have hsin : Real.sin (θ₁ - θ₂) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
    rw [hcos] at hsq
    nlinarith
  have hdiff : Complex.exp (Complex.I * (θ₁ - θ₂)) = 1 := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_sub, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos, hsin]
    simp
  calc Complex.exp (Complex.I * θ₁)
      = Complex.exp (Complex.I * (θ₁ - θ₂) + Complex.I * θ₂) := by
          congr 1; ring
    _ = Complex.exp (Complex.I * (θ₁ - θ₂)) * Complex.exp (Complex.I * θ₂) :=
          Complex.exp_add _ _
    _ = Complex.exp (Complex.I * θ₂) := by rw [hdiff, one_mul]

private lemma two_cosh_sub_sub_two_cos_sq_pos {ℓ₁ ℓ₂ θ₁ θ₂ : ℝ}
    (hne : Complex.exp ((ℓ₁ : ℂ) + Complex.I * θ₁) ≠ Complex.exp ((ℓ₂ : ℂ) + Complex.I * θ₂)) :
    0 < (2 * Real.cosh (ℓ₁ - ℓ₂) - 2 * Real.cos (θ₁ - θ₂)) ^ 2 := by
  apply sq_pos_of_ne_zero
  intro hzero
  have hcosh1 : 1 ≤ Real.cosh (ℓ₁ - ℓ₂) := Real.one_le_cosh _
  have hcos1 : Real.cos (θ₁ - θ₂) ≤ 1 := Real.cos_le_one _
  have hcosh_eq : Real.cosh (ℓ₁ - ℓ₂) = 1 := by linarith
  have hcos_eq : Real.cos (θ₁ - θ₂) = 1 := by linarith
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    have hlt : ¬ |ℓ₁ - ℓ₂| > 0 := by
      intro hpos
      have : Real.cosh 0 < Real.cosh (ℓ₁ - ℓ₂) :=
        Real.cosh_lt_cosh.mpr (by simpa using hpos)
      rw [Real.cosh_zero] at this
      linarith
    have habs0 : |ℓ₁ - ℓ₂| = 0 := le_antisymm (not_lt.mp hlt) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  apply hne
  rw [Complex.exp_add, Complex.exp_add, hℓ_eq, exp_I_eq_of_cos_eq_one hcos_eq]

private lemma two_sub_two_cos_pos {φ₁ φ₂ : ℝ}
    (hne : Complex.exp (Complex.I * φ₁) ≠ Complex.exp (Complex.I * φ₂)) :
    0 < 2 - 2 * Real.cos (φ₁ - φ₂) := by
  have hcos1 : Real.cos (φ₁ - φ₂) ≤ 1 := Real.cos_le_one _
  have hne_cos : Real.cos (φ₁ - φ₂) ≠ 1 := fun hcos_eq ↦ hne (exp_I_eq_of_cos_eq_one hcos_eq)
  linarith [lt_of_le_of_ne hcos1 hne_cos]

/-! ### Determinant phase cancellation and sign parity -/

/-- For `A : SL(n, ℂ)`, the product of all eigenvalues (counted with multiplicity) equals `1`. -/
theorem charpoly_roots_prod_eq_one {n : ℕ} (A : SL(n, ℂ)) :
    (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.prod = 1 := by
  have hmon : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsp : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Splits := IsAlgClosed.splits _
  have hprod :
      ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map fun a ↦ X - C a).prod =
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly :=
    (hsp.eq_prod_roots_of_monic hmon).symm
  have hc0 :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.coeff 0 =
        (-1 : ℂ) ^ n * (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.prod := by
    rw [coeff_zero_eq_eval_zero]
    conv_lhs => rw [← hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub, Multiset.prod_map_neg,
      ← hsp.natDegree_eq_card_roots, hdeg]
  have hdet := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin n) (Fin n) ℂ)
  rw [A.det_coe, Fintype.card_fin, hc0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul] at hdet
  exact hdet.symm

/-- Sign parity identity `(-1)^(n*(n-1)/2) * (-1)^(s*(s-1)/2) = (-1)^r` for `n = 2 * r + s`
(`main.tex` line 667). -/
theorem sign_parity_charpoly_discr (r s : ℕ) :
    ((-1 : ℂ) ^ ((2 * r + s) * (2 * r + s - 1) / 2)) *
      ((-1 : ℂ) ^ (s * (s - 1) / 2)) = (-1 : ℂ) ^ r := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := r)]
  congr 1
  have hquad : (2 * r + s) * (2 * r + s - 1) =
      2 * (r * (2 * r + s - 1) + r * s) + s * (s - 1) := by
    cases s with
    | zero => simp; ring
    | succ s' =>
      have hsub : 2 * r + (s' + 1) - 1 = 2 * r + s' := by omega
      rw [hsub, Nat.add_sub_cancel]
      ring
  have hdiv : ((2 * r + s) * (2 * r + s - 1)) / 2 =
      r * (2 * r + s - 1) + r * s + s * (s - 1) / 2 := by
    rw [hquad, Nat.mul_add_div zero_lt_two]
  have hfactor : r * (2 * r + s - 1) + r * s = r * (2 * r + 2 * s - 1) := by
    cases s with
    | zero => simp
    | succ s' =>
      have hsub : 2 * r + (s' + 1) - 1 = 2 * r + s' := by omega
      have hsub2 : 2 * r + 2 * (s' + 1) - 1 = 2 * r + 2 * s' + 1 := by omega
      rw [hsub, hsub2]
      ring
  have hparity : (r * (2 * r + 2 * s - 1)) % 2 = r % 2 := by
    cases r with
    | zero => simp
    | succ r' =>
      have hlin : (r' + 1) * (2 * (r' + 1) + 2 * s - 1) =
          2 * ((r' + 1) * (r' + s)) + (r' + 1) := by
        have hsub : 2 * (r' + 1) + 2 * s - 1 = 2 * (r' + s) + 1 := by omega
        rw [hsub]; ring
      rw [hlin, Nat.mul_add_mod]
  rw [hdiv, hfactor, add_assoc, ← two_mul, Nat.add_mul_mod_self_left, hparity]

private lemma prod_Ioi_mul_eq_prod_pow {m : ℕ} (a : Fin m → ℂ) :
    (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (a j * a k)) = ∏ j : Fin m, a j ^ (m - 1) := by
  simp_rw [Finset.prod_mul_distrib]
  have hcomm :
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, a k) =
        ∏ k : Fin m, ∏ j ∈ Finset.Iio k, a k := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_nbij'
      (fun p : Σ j : Fin m, Fin m ↦ (⟨p.2, p.1⟩ : Σ k : Fin m, Fin m))
      (fun p : Σ k : Fin m, Fin m ↦ (⟨p.2, p.1⟩ : Σ j : Fin m, Fin m))
      ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp [hp]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp
      simp [hp]
  rw [hcomm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_const, Finset.prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  omega

private lemma prod_filter_lt_sum_equiv {α β : Type*} [Fintype α] [Fintype β]
    {m : ℕ} (e : α ⊕ β ≃ Fin m)
    (hlt : ∀ (a : α) (b : β), e (.inl a) < e (.inr b))
    (f : α ⊕ β → α ⊕ β → ℂ) :
    (∏ x : α ⊕ β, ∏ y ∈ Finset.univ.filter (fun y ↦ e x < e y), f x y) =
      (∏ a : α, ∏ a' ∈ Finset.univ.filter (fun a' ↦ e (.inl a) < e (.inl a')),
        f (.inl a) (.inl a')) *
      (∏ a : α, ∏ b : β, f (.inl a) (.inr b)) *
      (∏ b : β, ∏ b' ∈ Finset.univ.filter (fun b' ↦ e (.inr b) < e (.inr b')),
        f (.inr b) (.inr b')) := by
  classical
  rw [Fintype.prod_sum_type]
  have hinl : ∀ a : α,
      (∏ y ∈ Finset.univ.filter (fun y ↦ e (.inl a) < e y), f (.inl a) y) =
        (∏ a' ∈ Finset.univ.filter (fun a' ↦ e (.inl a) < e (.inl a')), f (.inl a) (.inl a')) *
          (∏ b : β, f (.inl a) (.inr b)) := by
    intro a
    have hdecomp :
        Finset.univ.filter (fun y : α ⊕ β ↦ e (.inl a) < e y) =
          (Finset.univ.filter (fun a' : α ↦ e (.inl a) < e (.inl a'))).map
              (Function.Embedding.inl : α ↪ α ⊕ β) ∪
            Finset.univ.map (Function.Embedding.inr : β ↪ α ⊕ β) := by
      ext y
      cases y with
      | inl a' => simp
      | inr b => simp [hlt a b]
    have hdisj : Disjoint
        ((Finset.univ.filter (fun a' : α ↦ e (.inl a) < e (.inl a'))).map
          (Function.Embedding.inl : α ↪ α ⊕ β))
        (Finset.univ.map (Function.Embedding.inr : β ↪ α ⊕ β)) := by
      rw [Finset.disjoint_left]
      intro y hyL hyR
      rcases Finset.mem_map.mp hyL with ⟨a', _, rfl⟩
      rcases Finset.mem_map.mp hyR with ⟨b, _, h⟩
      simp at h
    rw [hdecomp, Finset.prod_union hdisj,
      Finset.prod_map _ (Function.Embedding.inl : α ↪ α ⊕ β),
      Finset.prod_map _ (Function.Embedding.inr : β ↪ α ⊕ β)]
    rfl
  have hinr : ∀ b : β,
      (∏ y ∈ Finset.univ.filter (fun y ↦ e (.inr b) < e y), f (.inr b) y) =
        ∏ b' ∈ Finset.univ.filter (fun b' ↦ e (.inr b) < e (.inr b')), f (.inr b) (.inr b') := by
    intro b
    have hdecomp :
        Finset.univ.filter (fun y : α ⊕ β ↦ e (.inr b) < e y) =
          (Finset.univ.filter (fun b' : β ↦ e (.inr b) < e (.inr b'))).map
            (Function.Embedding.inr : β ↪ α ⊕ β) := by
      ext y
      cases y with
      | inl a => simp [not_lt.mpr (hlt a b).le]
      | inr b' => simp
    rw [hdecomp, Finset.prod_map _ (Function.Embedding.inr : β ↪ α ⊕ β)]
    rfl
  simp_rw [hinl, hinr, Finset.prod_mul_distrib]

/-- For a regular `r`-loxodromic element `A : SL(n, ℂ)`, `charpolyDerivResultant A` equals
`(-1) ^ r * R` for a strictly positive real number `R`. -/
theorem resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic {n r : ℕ} {A : SL(n, ℂ)}
    (hreg : IsRegular A) (hlox : IsKLoxodromic r A) :
    ∃ R : ℝ, 0 < R ∧ charpolyDerivResultant A = (-1 : ℂ) ^ r * (R : ℂ) := by
  classical
  rcases (isKLoxodromic_def r A).mp hlox with ⟨hr_le, rad, θ, μ, hrad, hμ, hroots⟩
  have hnodup : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.Nodup :=
    (isRegular_iff_nodup_roots A).mp hreg
  generalize hs : n - 2 * r = s at μ hμ hroots
  have hn : 2 * r + s = n := by omega
  let ℓ : Fin r → ℝ := fun j ↦ Real.log (rad j)
  let φ : Fin s → ℝ := fun k ↦ Complex.arg (μ k)
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j ↦ Real.log_pos (hrad j)
  have hrad_exp : ∀ j, ((rad j : ℂ) * Complex.exp (Complex.I * θ j)) =
      Complex.exp ((ℓ j : ℂ) + Complex.I * θ j) := by
    intro j
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans (hrad j))]
  have hrad_inv_exp : ∀ j, (((rad j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) =
      Complex.exp (-(ℓ j : ℂ) + Complex.I * θ j) := by
    intro j
    rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log (zero_lt_one.trans (hrad j)), Complex.ofReal_inv]
  have hμ_exp : ∀ k, μ k = Complex.exp (Complex.I * φ k) := by
    intro k
    have hpolar := Complex.norm_mul_exp_arg_mul_I (μ k)
    rw [hμ k, Complex.ofReal_one, one_mul] at hpolar
    rw [mul_comm Complex.I]
    exact hpolar.symm
  let lam : Fin r → ℂ := fun j ↦ Complex.exp ((ℓ j : ℂ) + Complex.I * θ j)
  let lam' : Fin r → ℂ := fun j ↦ Complex.exp (-(ℓ j : ℂ) + Complex.I * θ j)
  let unit : Fin s → ℂ := fun k ↦ Complex.exp (Complex.I * φ k)
  have hlam_inj : Function.Injective lam := by
    intro j k hjk
    by_contra hne
    have hcnt := Multiset.nodup_iff_count_le_one.mp hnodup (lam j)
    have hle1 : (Finset.univ.val.map fun i ↦ (rad i : ℂ) * Complex.exp (Complex.I * θ i)).count
        (lam j) ≤ (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.count (lam j) := by
      rw [hroots, Multiset.count_add, Multiset.count_add]; omega
    have hmap1 : (Finset.univ.val.map fun i ↦ (rad i : ℂ) * Complex.exp (Complex.I * θ i)) =
        Finset.univ.val.map lam := Multiset.map_congr rfl fun i _ ↦ hrad_exp i
    have hge2 : 2 ≤ (Finset.univ.val.map lam).count (lam j) := by
      rw [Multiset.count_map]
      have hsub : ({j, k} : Finset (Fin r)) ⊆ Finset.univ.filter (fun i ↦ lam j = lam i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hjk]
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle_card
      simpa [Finset.card_def] using hle_card
    rw [hmap1] at hle1
    have hle1' : (Finset.univ.val.map lam).count (lam j) ≤ 1 := hle1.trans hcnt
    omega
  have hunit_inj : Function.Injective unit := by
    intro j k hjk
    by_contra hne
    have hcnt := Multiset.nodup_iff_count_le_one.mp hnodup (unit j)
    have hle1 : (Finset.univ.val.map μ).count (unit j) ≤
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.count (unit j) := by
      rw [hroots, Multiset.count_add]; exact Nat.le_add_left _ _
    have hmap3 : Finset.univ.val.map μ = Finset.univ.val.map unit :=
      Multiset.map_congr rfl fun i _ ↦ hμ_exp i
    have hge2 : 2 ≤ (Finset.univ.val.map unit).count (unit j) := by
      rw [Multiset.count_map]
      have hsub : ({j, k} : Finset (Fin s)) ⊆ Finset.univ.filter (fun i ↦ unit j = unit i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hjk]
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle_card
      simpa [Finset.card_def] using hle_card
    rw [hmap3] at hle1
    have hle1' : (Finset.univ.val.map unit).count (unit j) ≤ 1 := hle1.trans hcnt
    omega
  let rootSum : (Fin r ⊕ Fin r) ⊕ Fin s → ℂ := fun x ↦
    match x with
    | .inl (.inl j) => lam j
    | .inl (.inr j) => lam' j
    | .inr k => unit k
  let eLeft : Fin r ⊕ Fin r ≃ Fin (r + r) := finSumFinEquiv
  let eSum : (Fin r ⊕ Fin r) ⊕ Fin s ≃ Fin n :=
    ((eLeft.sumCongr (Equiv.refl (Fin s))).trans finSumFinEquiv).trans (finCongr (by omega))
  have heSum_inl : ∀ u : Fin r ⊕ Fin r, (eSum (.inl u) : ℕ) = (eLeft u : ℕ) := fun u ↦ by
    simp [eSum]
  have heSum_inr : ∀ k : Fin s, (eSum (.inr k) : ℕ) = (r + r) + k.1 := fun k ↦ by
    simp [eSum]
  let ρ : Fin n → ℂ := fun i ↦ rootSum (eSum.symm i)
  have hroots_ρ : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots = Finset.univ.val.map ρ := by
    rw [hroots]
    have h1 : (Finset.univ.val.map fun j ↦ (rad j : ℂ) * Complex.exp (Complex.I * θ j)) =
        Finset.univ.val.map lam := Multiset.map_congr rfl fun j _ ↦ hrad_exp j
    have h2 : (Finset.univ.val.map fun j ↦ ((rad j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) =
        Finset.univ.val.map lam' := Multiset.map_congr rfl fun j _ ↦ hrad_inv_exp j
    have h3 : Finset.univ.val.map μ = Finset.univ.val.map unit :=
      Multiset.map_congr rfl fun k _ ↦ hμ_exp k
    rw [h1, h2, h3]
    have hmap_sum :
        Finset.univ.val.map rootSum =
          (Finset.univ.val.map lam) + (Finset.univ.val.map lam') + (Finset.univ.val.map unit) := by
      refine Multiset.ext.mpr fun x ↦ ?_
      simp only [Multiset.count_add, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
        Finset.card_filter, Fintype.sum_sum_type]
      rfl
    rw [← hmap_sum]
    have heq_univ : Finset.univ.val.map eSum.symm = Finset.univ.val :=
      congrArg Finset.val (by ext x; simp : Finset.univ.map eSum.symm.toEmbedding = Finset.univ)
    change Finset.univ.val.map rootSum = Finset.univ.val.map (rootSum ∘ eSum.symm)
    rw [← Multiset.map_map, heq_univ]
  have hmon : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Monic := Matrix.charpoly_monic _
  have hsp : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Splits := IsAlgClosed.splits _
  have hdiscr_fin :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.discr =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ i - ρ j) ^ 2 := by
    have hchar_eq : (A : Matrix (Fin n) (Fin n) ℂ).charpoly = ∏ i : Fin n, (X - C (ρ i)) := by
      calc (A : Matrix (Fin n) (Fin n) ℂ).charpoly
          = ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map fun a ↦ X - C a).prod :=
              hsp.eq_prod_roots_of_monic hmon
        _ = ((Finset.univ.val.map ρ).map fun a ↦ X - C a).prod := by rw [hroots_ρ]
        _ = ∏ i : Fin n, (X - C (ρ i)) := by
              rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
              rfl
    rw [hchar_eq, Polynomial.discr_prod_X_sub_C]
  have hdiscr_sum :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.discr =
        ∏ x : (Fin r ⊕ Fin r) ⊕ Fin s,
          ∏ y ∈ Finset.univ.filter (fun y ↦ eSum x < eSum y), (rootSum x - rootSum y) ^ 2 := by
    rw [hdiscr_fin, ← eSum.prod_comp]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hmap : Finset.Ioi (eSum x) =
        (Finset.univ.filter (fun y ↦ eSum x < eSum y)).map eSum.toEmbedding := by
      ext i
      obtain ⟨y, rfl⟩ := eSum.surjective i
      simp
    rw [hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    simp [ρ]
  rw [prod_filter_lt_sum_equiv eSum (fun y k ↦ by
    rw [Fin.lt_def, heSum_inl, heSum_inr]
    exact (eLeft y).2.trans_le (Nat.le_add_right _ _)) (fun x y ↦ (rootSum x - rootSum y) ^ 2)]
    at hdiscr_sum
  have hleft_lt : ∀ a b : Fin r, eLeft (.inl a) < eLeft (.inr b) := fun a b ↦ by
    simp only [eLeft, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hleft_eq :
      (∏ a : Fin r ⊕ Fin r,
        ∏ a' ∈ Finset.univ.filter (fun a' ↦ eSum (.inl a) < eSum (.inl a')),
          (rootSum (.inl a) - rootSum (.inl a')) ^ 2) =
      (∏ a : Fin r ⊕ Fin r,
        ∏ a' ∈ Finset.univ.filter (fun a' ↦ eLeft a < eLeft a'),
          (rootSum (.inl a) - rootSum (.inl a')) ^ 2) := by
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, heSum_inl]
  rw [hleft_eq, prod_filter_lt_sum_equiv eLeft hleft_lt
    (fun a a' ↦ (rootSum (.inl a) - rootSum (.inl a')) ^ 2), Fintype.prod_sum_type] at hdiscr_sum
  have hfilt_inl : ∀ j : Fin r,
      Finset.univ.filter (fun j' : Fin r ↦ eLeft (.inl j) < eLeft (.inl j')) = Finset.Ioi j := by
    intro j; ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, eLeft,
      finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]
  have hfilt_inr : ∀ j : Fin r,
      Finset.univ.filter (fun j' : Fin r ↦ eLeft (.inr j) < eLeft (.inr j')) = Finset.Ioi j := by
    intro j; ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, eLeft,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
    omega
  have hfilt_unit : ∀ j : Fin s,
      Finset.univ.filter (fun j' : Fin s ↦ eSum (.inr j) < eSum (.inr j')) = Finset.Ioi j := by
    intro j; ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def,
      heSum_inr]
    omega
  simp_rw [hfilt_inl, hfilt_inr, hfilt_unit] at hdiscr_sum
  dsimp only [rootSum] at hdiscr_sum
  have hcross_split :
      (∏ j : Fin r, ∏ k : Fin r, (lam j - lam' k) ^ 2) =
        (∏ j : Fin r, (lam j - lam' j) ^ 2) *
          (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, ((lam j - lam' k) ^ 2 * (lam' j - lam k) ^ 2)) := by
    have herase : ∀ j : Fin r,
        (∏ k : Fin r, (lam j - lam' k) ^ 2) =
          (lam j - lam' j) ^ 2 * (∏ k ∈ Finset.univ.erase j, (lam j - lam' k) ^ 2) := fun j ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp_rw [herase, Finset.prod_mul_distrib, ← Finset.compl_singleton]
    congr 1
    rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ (lam b - lam' a) ^ 2,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  have hP1 :
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam j - lam k) ^ 2) *
        (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam' j - lam' k) ^ 2) =
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * θ k)) *
        (((∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
          (2 * Real.cosh (ℓ j - ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    have h1 :
        (∏ j : Fin r, ((∏ k ∈ Finset.Ioi j, (lam j - lam k) ^ 2) *
          ∏ k ∈ Finset.Ioi j, (lam' j - lam' k) ^ 2)) =
        ∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
          (Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * θ k) *
            (((2 * Real.cosh (ℓ j - ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2 : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_pow]
      exact exp_pair_diff_sq (ℓ j) (θ j) (ℓ k) (θ k)
    rw [h1]
    simp_rw [Finset.prod_mul_distrib]
    rw [Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ (Complex.ofReal_prod _ _).symm
  have hP2_diag :
      (∏ j : Fin r, (lam j - lam' j) ^ 2) =
        (∏ j : Fin r, Complex.exp (2 * Complex.I * θ j)) *
          (((∏ j : Fin r, (2 * Real.sinh (ℓ j)) ^ 2) : ℝ) : ℂ) := by
    have h1 :
        (∏ j : Fin r, (lam j - lam' j) ^ 2) =
          ∏ j : Fin r,
            (Complex.exp (2 * Complex.I * θ j) * (((2 * Real.sinh (ℓ j)) ^ 2 : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_pow]
      exact exp_sub_exp_neg_sq (ℓ j) (θ j)
    rw [h1, Finset.prod_mul_distrib, Complex.ofReal_prod]
  have hP2_off :
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, ((lam j - lam' k) ^ 2 * (lam' j - lam k) ^ 2)) =
        (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * θ k)) *
          (((∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
            (2 * Real.cosh (ℓ j + ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2) : ℝ) : ℂ) := by
    have h1 :
        (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, ((lam j - lam' k) ^ 2 * (lam' j - lam k) ^ 2)) =
          ∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
            (Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * θ k) *
              (((2 * Real.cosh (ℓ j + ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2 : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_pow]
      exact exp_pair_diff_neg_sq (ℓ j) (θ j) (ℓ k) (θ k)
    rw [h1]
    simp_rw [Finset.prod_mul_distrib]
    rw [Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ (Complex.ofReal_prod _ _).symm
  have hP3 :
      (∏ j : Fin r, ∏ k : Fin s, (lam j - unit k) ^ 2) *
        (∏ j : Fin r, ∏ k : Fin s, (lam' j - unit k) ^ 2) =
      (∏ j : Fin r, ∏ k : Fin s, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * φ k)) *
        (((∏ j : Fin r, ∏ k : Fin s,
          (2 * Real.cosh (ℓ j) - 2 * Real.cos (θ j - φ k)) ^ 2) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    have h1 :
        (∏ j : Fin r, ((∏ k : Fin s, (lam j - unit k) ^ 2) *
          ∏ k : Fin s, (lam' j - unit k) ^ 2)) =
        ∏ j : Fin r, ∏ k : Fin s,
          (Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * φ k) *
            (((2 * Real.cosh (ℓ j) - 2 * Real.cos (θ j - φ k)) ^ 2 : ℝ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_pow]
      exact exp_pair_unit_diff_sq (ℓ j) (θ j) (φ k)
    rw [h1]
    simp_rw [Finset.prod_mul_distrib]
    rw [Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ (Complex.ofReal_prod _ _).symm
  have hP4 :
      (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (unit j - unit k) ^ 2) =
        (-1 : ℂ) ^ (s * (s - 1) / 2) *
          (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, Complex.exp (Complex.I * φ j + Complex.I * φ k)) *
          (((∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (2 - 2 * Real.cos (φ j - φ k))) : ℝ) : ℂ) := by
    have h1 :
        (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (unit j - unit k) ^ 2) =
          ∏ j : Fin s, ∏ k ∈ Finset.Ioi j,
            ((-1 : ℂ) * (Complex.exp (Complex.I * φ j + Complex.I * φ k) *
              ((2 - 2 * Real.cos (φ j - φ k) : ℝ) : ℂ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      rw [exp_unit_sub_sq, neg_eq_neg_one_mul, mul_assoc]
    rw [h1]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]
    have hcard : ∑ j : Fin s, (Finset.Ioi j).card = s * (s - 1) / 2 := by
      simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ s - 1 - i]
      rw [Finset.sum_range_reflect (fun i ↦ i) s, Finset.sum_range_id]
    have hreal_c :
        (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, ((2 - 2 * Real.cos (φ j - φ k) : ℝ) : ℂ)) =
          (((∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (2 - 2 * Real.cos (φ j - φ k))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j _ ↦ (Complex.ofReal_prod _ _).symm
    rw [hcard, hreal_c, mul_assoc]
  let R₁ : ℝ := ∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
    (2 * Real.cosh (ℓ j - ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2
  let R₂ : ℝ := ∏ j : Fin r, (2 * Real.sinh (ℓ j)) ^ 2
  let R₃ : ℝ := ∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
    (2 * Real.cosh (ℓ j + ℓ k) - 2 * Real.cos (θ j - θ k)) ^ 2
  let R₄ : ℝ := ∏ j : Fin r, ∏ k : Fin s,
    (2 * Real.cosh (ℓ j) - 2 * Real.cos (θ j - φ k)) ^ 2
  let R₅ : ℝ := ∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (2 - 2 * Real.cos (φ j - φ k))
  have hR_pos : 0 < R₁ * R₂ * R₃ * R₄ * R₅ := by
    refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
    · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ ?_
      exact two_cosh_sub_sub_two_cos_sq_pos
        (fun h ↦ (Finset.mem_Ioi.mp hk).ne (hlam_inj h))
    · exact Finset.prod_pos fun j _ ↦ two_sinh_sq_pos (hℓ_pos j)
    · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ ?_
      exact two_cosh_add_sub_two_cos_sq_pos (hℓ_pos j) (hℓ_pos k)
    · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ ?_
      exact two_cosh_sub_two_cos_sq_pos_of_pos (hℓ_pos j)
    · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ ?_
      exact two_sub_two_cos_pos (fun h ↦ (Finset.mem_Ioi.mp hk).ne (hunit_inj h))
  let Φθ := ∏ j : Fin r, Complex.exp (2 * Complex.I * θ j)
  let Φφ := ∏ k : Fin s, Complex.exp (Complex.I * φ k)
  have hphase_pairs :
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * θ k)) =
        Φθ ^ (r - 1) := by
    simp_rw [Complex.exp_add]
    rw [prod_Ioi_mul_eq_prod_pow, Finset.prod_pow]
  have hphase_unit_pairs :
      (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, Complex.exp (Complex.I * φ j + Complex.I * φ k)) =
        Φφ ^ (s - 1) := by
    simp_rw [Complex.exp_add]
    rw [prod_Ioi_mul_eq_prod_pow, Finset.prod_pow]
  have hphase_cross :
      (∏ j : Fin r, ∏ k : Fin s, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * φ k)) =
        Φθ ^ s * Φφ ^ (2 * r) := by
    have hsplit : ∀ (j : Fin r) (k : Fin s),
        Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * φ k) =
          Complex.exp (2 * Complex.I * θ j) * (Complex.exp (Complex.I * φ k)) ^ 2 := by
      intro j k
      rw [Complex.exp_add, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hinner : ∀ j : Fin r,
        (∏ k : Fin s, Complex.exp (2 * Complex.I * θ j + 2 * Complex.I * φ k)) =
          Complex.exp (2 * Complex.I * θ j) ^ s * Φφ ^ 2 := fun j ↦ by
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  have hphase_total :
      Φθ ^ (r - 1) * Φθ * Φθ ^ (r - 1) * (Φθ ^ s * Φφ ^ (2 * r)) * Φφ ^ (s - 1) =
        (Φθ * Φφ) ^ (n - 1) := by
    have hθ_pow : Φθ ^ (r - 1) * Φθ * Φθ ^ (r - 1) * Φθ ^ s = Φθ ^ (n - 1) := by
      rcases r with _ | r
      · simp [Φθ]
      · rw [← pow_succ, ← pow_add, ← pow_add]
        congr 1
        omega
    have hφ_pow : Φφ ^ (2 * r) * Φφ ^ (s - 1) = Φφ ^ (n - 1) := by
      rcases s with _ | s
      · simp [Φφ]
      · rw [← pow_add]
        congr 1
        omega
    calc Φθ ^ (r - 1) * Φθ * Φθ ^ (r - 1) * (Φθ ^ s * Φφ ^ (2 * r)) * Φφ ^ (s - 1)
        = (Φθ ^ (r - 1) * Φθ * Φθ ^ (r - 1) * Φθ ^ s) * (Φφ ^ (2 * r) * Φφ ^ (s - 1)) := by ring
      _ = Φθ ^ (n - 1) * Φφ ^ (n - 1) := by rw [hθ_pow, hφ_pow]
      _ = (Φθ * Φφ) ^ (n - 1) := (mul_pow Φθ Φφ (n - 1)).symm
  have hdet_phase : Φθ * Φφ = 1 := by
    have hprod := charpoly_roots_prod_eq_one A
    rw [hroots, Multiset.prod_add, Multiset.prod_add,
      ← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod,
      ← Finset.prod_eq_multiset_prod] at hprod
    have hpair :
        (∏ j : Fin r, (rad j : ℂ) * Complex.exp (Complex.I * θ j)) *
          (∏ j : Fin r, ((rad j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) = Φθ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hrad_ne : (rad j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (hrad j)).ne'
      calc ((rad j : ℂ) * Complex.exp (Complex.I * θ j)) *
              (((rad j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j))
          = ((rad j : ℂ) * (rad j : ℂ)⁻¹) *
              (Complex.exp (Complex.I * θ j) * Complex.exp (Complex.I * θ j)) := by ring
        _ = Complex.exp (2 * Complex.I * θ j) := by
            rw [mul_inv_cancel₀ hrad_ne, one_mul, ← Complex.exp_add]
            congr 1; ring
    have hunit_prod : (∏ k : Fin s, μ k) = Φφ := Finset.prod_congr rfl fun k _ ↦ hμ_exp k
    rw [hpair, hunit_prod] at hprod
    exact hprod
  have hdiscr_val :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.discr =
        (-1 : ℂ) ^ (s * (s - 1) / 2) * ((R₁ * R₂ * R₃ * R₄ * R₅ : ℝ) : ℂ) := by
    rw [hdiscr_sum, hcross_split]
    have hrearrange :
        (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam j - lam k) ^ 2) *
          ((∏ j : Fin r, (lam j - lam' j) ^ 2) *
            ∏ j : Fin r, ∏ k ∈ Finset.Ioi j, ((lam j - lam' k) ^ 2 * (lam' j - lam k) ^ 2)) *
          (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam' j - lam' k) ^ 2) *
          ((∏ j : Fin r, ∏ k : Fin s, (lam j - unit k) ^ 2) *
            ∏ j : Fin r, ∏ k : Fin s, (lam' j - unit k) ^ 2) *
          (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (unit j - unit k) ^ 2) =
        ((∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam j - lam k) ^ 2) *
            ∏ j : Fin r, ∏ k ∈ Finset.Ioi j, (lam' j - lam' k) ^ 2) *
          (∏ j : Fin r, (lam j - lam' j) ^ 2) *
          (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, ((lam j - lam' k) ^ 2 * (lam' j - lam k) ^ 2)) *
          ((∏ j : Fin r, ∏ k : Fin s, (lam j - unit k) ^ 2) *
            ∏ j : Fin r, ∏ k : Fin s, (lam' j - unit k) ^ 2) *
          (∏ j : Fin s, ∏ k ∈ Finset.Ioi j, (unit j - unit k) ^ 2) := by
      ring
    rw [hrearrange, hP1, hP2_diag, hP2_off, hP3, hP4, hphase_pairs, hphase_unit_pairs, hphase_cross]
    have hsplit_all :
        Φθ ^ (r - 1) * (R₁ : ℂ) * (Φθ * (R₂ : ℂ)) * (Φθ ^ (r - 1) * (R₃ : ℂ)) *
          (Φθ ^ s * Φφ ^ (2 * r) * (R₄ : ℂ)) *
          ((-1 : ℂ) ^ (s * (s - 1) / 2) * Φφ ^ (s - 1) * (R₅ : ℂ)) =
        (-1 : ℂ) ^ (s * (s - 1) / 2) *
          (Φθ ^ (r - 1) * Φθ * Φθ ^ (r - 1) * (Φθ ^ s * Φφ ^ (2 * r)) * Φφ ^ (s - 1)) *
          (((R₁ * R₂ * R₃ * R₄ * R₅ : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hsplit_all, hphase_total, hdet_phase, one_pow, mul_one]
  refine ⟨R₁ * R₂ * R₃ * R₄ * R₅, hR_pos, ?_⟩
  rw [charpolyDerivResultant_eq_sign_mul_discr, hdiscr_val, ← mul_assoc, ← hn,
    sign_parity_charpoly_discr]

/-! ### Theorem `\label{RT}`: Resultant characterization of regular `k`-loxodromic elements -/

/-- **Theorem `\label{RT}`(iii)** (`main.tex` lines 157–161): An element `A : SL(n, ℂ)` is not
regular if and only if the resultant `R(χ_A, χ_A')` vanishes. -/
theorem not_isRegular_iff_resultant_eq_zero {n : ℕ} (A : SL(n, ℂ)) :
    ¬ IsRegular A ↔ charpolyDerivResultant A = 0 := by
  have hmon : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hbounds :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative n (n - 1) =
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.resultant
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.derivative
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree
        ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree - 1) := by
    congr 2 <;> omega
  rw [charpolyDerivResultant_def, hbounds, hmon.resultant_deriv_eq_zero_iff,
    PerfectField.separable_iff_squarefree, isRegular_def]

/-- **Theorem `\label{RT}`(i)** (`main.tex` lines 147–151): Let `A : SL(n, ℂ)` have
`c`-reciprocal characteristic polynomial. Then `A` is regular `2m`-loxodromic for some `m : ℕ` if
and only if `R(χ_A, χ_A')` is a strictly positive real number. -/
theorem isRegular_even_isKLoxodromic_iff_resultant_pos {n : ℕ} {A : SL(n, ℂ)}
    (hrec : IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly) :
    (∃ m : ℕ, IsRegular A ∧ IsKLoxodromic (2 * m) A) ↔
      (charpolyDerivResultant A).im = 0 ∧ 0 < (charpolyDerivResultant A).re := by
  constructor
  · rintro ⟨m, hreg, hlox⟩
    obtain ⟨R, hR, hval⟩ :=
      resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic hreg hlox
    have heven : ((-1 : ℂ) ^ (2 * m)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hval, heven, one_mul]
    exact ⟨Complex.ofReal_im R, by simpa using hR⟩
  · rintro ⟨him, hre⟩
    have hne : charpolyDerivResultant A ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
    have hreg : IsRegular A := not_not.mp ((not_isRegular_iff_resultant_eq_zero A).not.mpr hne)
    set r := (Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖)
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots).card
    have hlox : IsKLoxodromic r A :=
      (isKLoxodromic_iff_isCReciprocal_and_card_gt_one r A).mpr ⟨hrec, rfl⟩
    obtain ⟨R, hR, hval⟩ :=
      resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic hreg hlox
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [← two_mul] at hm
      rw [hm] at hlox
      exact ⟨m, hreg, hlox⟩
    · exfalso
      rw [hm] at hval
      rw [hval, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
        neg_one_mul, Complex.neg_re, Complex.ofReal_re] at hre
      linarith

/-- **Theorem `\label{RT}`(ii)** (`main.tex` lines 152–156): Let `A : SL(n, ℂ)` have
`c`-reciprocal characteristic polynomial. Then `A` is regular `(2m + 1)`-loxodromic for some
`m : ℕ` if and only if `R(χ_A, χ_A')` is a strictly negative real number. -/
theorem isRegular_odd_isKLoxodromic_iff_resultant_neg {n : ℕ} {A : SL(n, ℂ)}
    (hrec : IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly) :
    (∃ m : ℕ, IsRegular A ∧ IsKLoxodromic (2 * m + 1) A) ↔
      (charpolyDerivResultant A).im = 0 ∧ (charpolyDerivResultant A).re < 0 := by
  constructor
  · rintro ⟨m, hreg, hlox⟩
    obtain ⟨R, hR, hval⟩ :=
      resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic hreg hlox
    have hodd : ((-1 : ℂ) ^ (2 * m + 1)) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hval, hodd, neg_one_mul]
    exact ⟨by simp, by simpa using hR⟩
  · rintro ⟨him, hre⟩
    have hne : charpolyDerivResultant A ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
    have hreg : IsRegular A := not_not.mp ((not_isRegular_iff_resultant_eq_zero A).not.mpr hne)
    set r := (Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖)
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots).card
    have hlox : IsKLoxodromic r A :=
      (isKLoxodromic_iff_isCReciprocal_and_card_gt_one r A).mpr ⟨hrec, rfl⟩
    obtain ⟨R, hR, hval⟩ :=
      resultant_eq_neg_one_pow_mul_pos_of_isRegular_isKLoxodromic hreg hlox
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      rw [← two_mul] at hm
      rw [hm] at hval
      rw [hval, pow_mul, neg_one_sq, one_pow, one_mul, Complex.ofReal_re] at hre
      linarith
    · rw [hm] at hlox
      exact ⟨m, hreg, hlox⟩

end Papers.arxiv_2506_15336
