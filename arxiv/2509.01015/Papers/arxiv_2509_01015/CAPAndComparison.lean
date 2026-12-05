module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2509_01015.ApproximationMethods
public import Papers.arxiv_2509_01015.BoydMossinghoffFamilies

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CAP Double-Integral Formulas and Variable-Switching Non-Invariance for `P_{2,3}`

This module formalizes the CAP double-integral approximation formulas (`\eqref{eq:doubleint}`,
`Cy`, and `Cx`) and the exact Boyd–Mossinghoff integral evaluation and comparison for `P_{2,3}`
from Dragan Stankov's *Approximation of the number of nonunimodular zeros of a self-reciprocal
polynomial* (`arXiv:2509.01015`), proved under standard Lean axioms:

* **CAP double-integral formulas**: `pderiv_one_switchVars`, `capDoubleIntegral`, `capApproxY`,
  `capApproxX`, `natDegree_toPolyY_polyPStankov`, and the exact equivalences
  `capDoubleIntegral_polyPStankov_eq_capApproxY` and
  `capDoubleIntegral_switchVars_polyPStankov_eq_capApproxX`.
* **Exact Boyd–Mossinghoff integral of `P_{2,3}`**: `P23C`, `natDegree_toPolyY_P23C`, exact
  external root counts on the unit circle (`externalRootCountAt_P23C_eq_zero_of_le` and
  `externalRootCountAt_P23C_eq_one_of_lt`), `bmIntegral_P23C`, `bmDelta_P23C`,
  `bmIntegral_P23C_bounds`, and `bmDelta_P23C_bounds`.
* **Non-invariance under variable switching**: `bmIntegral_P23C_lt_arccos_three_fourths_div_pi`
  and `bmIntegral_P23C_ne_arccos_three_fourths_div_pi`, showing strictly that
  `bmIntegral P23C < arccos(3 / 4) / π`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Abstract (lines 142–143) and Section 3 (lines 659–663): `P23C`, `bmIntegral_P23C`,
    `bmDelta_P23C`, `bmIntegral_P23C_lt_arccos_three_fourths_div_pi`,
    `bmIntegral_P23C_ne_arccos_three_fourths_div_pi`.
  * Section 2.4 (`\eqref{eq:doubleint}`, lines 410–421 and 454–467): `pderiv_one_switchVars`,
    `capDoubleIntegral`, `capApproxY`, `capApproxX`,
    `capDoubleIntegral_polyPStankov_eq_capApproxY`,
    `capDoubleIntegral_switchVars_polyPStankov_eq_capApproxX`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Finset Polynomial

section CAPDoubleIntegral

/-- Differentiating `P^×(x, y) = P(y, x)` with respect to `y` equals switching variables in the
`x`-partial derivative of `P`. -/
theorem pderiv_one_switchVars {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv 1 (switchVars P) = switchVars (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp =>
    fin_cases i
    · simp [ihp]
    · simp [MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), ihp]

/-- Mapping coefficients along an injective ring homomorphism preserves the `y`-degree of a
bivariate polynomial. -/
theorem natDegree_toPolyY_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (P : MvPolynomial (Fin 2) R) :
    (toPolyY (MvPolynomial.map f P)).natDegree = (toPolyY P).natDegree := by
  rw [← map_toPolyY]
  exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective f hf) _

private lemma toPolyY_polyPStankov (k m : ℕ) :
    toPolyY (polyPStankov k m) =
      Polynomial.C (∑ j ∈ range k, (Polynomial.X : ℤ[X]) ^ j) +
        Polynomial.X * Polynomial.C (∑ j ∈ Ico (k - 1) (k + m - 1), (Polynomial.X : ℤ[X]) ^ j) +
        Polynomial.X ^ 2 *
          Polynomial.C (∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), (Polynomial.X : ℤ[X]) ^ j) := by
  have hsum : ∀ s : Finset ℕ,
      toPolyY (∑ j ∈ s, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ j) =
        Polynomial.C (∑ j ∈ s, (Polynomial.X : ℤ[X]) ^ j) := fun s ↦ by
    rw [toPolyY_def, map_sum, map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [← toPolyY_def, toPolyY_pow, toPolyY_X_zero, map_pow]
  rw [polyPStankov_def, toPolyY_add, toPolyY_add, toPolyY_mul, toPolyY_mul, toPolyY_pow,
    toPolyY_X_one, hsum, hsum, hsum]

/-- For `1 ≤ k` and `1 ≤ m`, the `y`-degree of Stankov's shifted polynomial `polyPStankov k m`
is `2`. -/
theorem natDegree_toPolyY_polyPStankov {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (toPolyY (polyPStankov k m)).natDegree = 2 := by
  have hcoeff : ∀ d : ℕ, (toPolyY (polyPStankov k m)).coeff d =
      (if d = 0 then ∑ j ∈ range k, (Polynomial.X : ℤ[X]) ^ j else 0) +
      (if d = 1 then ∑ j ∈ Ico (k - 1) (k + m - 1), (Polynomial.X : ℤ[X]) ^ j else 0) +
      (if d = 2 then ∑ j ∈ Ico (k + m - 2) (2 * k + m - 2), (Polynomial.X : ℤ[X]) ^ j else 0) :=
    fun d ↦ by
      rw [toPolyY_polyPStankov]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, mul_comm (Polynomial.X : ℤ[X][X]),
        mul_comm ((Polynomial.X : ℤ[X][X]) ^ 2), Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm (a := d)]
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    have h2 : d ≠ 2 := by omega
    simp [hcoeff d, h0, h1, h2]
  · refine Polynomial.le_natDegree_of_ne_zero fun hzero ↦ ?_
    have hc := congr_arg (fun p : ℤ[X] ↦ p.coeff (2 * k + m - 3)) hzero
    rw [hcoeff 2] at hc
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, zero_add,
      Polynomial.coeff_zero] at hc
    rw [← Polynomial.lcoeff_apply, map_sum] at hc
    have hmem : 2 * k + m - 3 ∈ Ico (k + m - 2) (2 * k + m - 2) := by
      rw [mem_Ico]; omega
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Finset.sum_ite_eq, hmem,
      ↓reduceIte] at hc
    norm_num at hc

/-- The CAP double-integral approximation to the limit ratio `LC(P)` of a bivariate complex
polynomial `P(x, y)`. -/
noncomputable def capDoubleIntegral (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (2 / ((toPolyY P).natDegree : ℂ)) *
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
          (MvPolynomial.pderiv 1 P) * ((r : ℂ) ^ n * unitCircleParam s)) /
        MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s] P

/-- Unfolding identity for `capDoubleIntegral`. -/
theorem capDoubleIntegral_def (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℝ) :
    capDoubleIntegral P n r =
      (2 / ((toPolyY P).natDegree : ℂ)) *
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
              (MvPolynomial.pderiv 1 P) * ((r : ℂ) ^ n * unitCircleParam s)) /
            MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s] P := by
  rfl

/-- The explicit CAP double-integral formula `Cy(k, m, n, r)` approximating `LC(P_{k,m})`. -/
noncomputable def capApproxY (k m n : ℕ) (r : ℝ) : ℂ :=
  (2 / (2 : ℂ)) *
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
          (MvPolynomial.pderiv 1 (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))) *
          ((r : ℂ) ^ n * unitCircleParam s)) /
        MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
          (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))

/-- Unfolding identity for `capApproxY`. -/
theorem capApproxY_def (k m n : ℕ) (r : ℝ) :
    capApproxY k m n r =
      (2 / (2 : ℂ)) *
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
              (MvPolynomial.pderiv 1 (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))) *
              ((r : ℂ) ^ n * unitCircleParam s)) /
            MvPolynomial.eval ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam s]
              (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m)) := by
  rfl

/-- The explicit CAP double-integral formula `Cx(k, m, n, r)` approximating `LC(P^×_{k,m})`. -/
noncomputable def capApproxX (k m n : ℕ) (r : ℝ) : ℂ :=
  (2 / ((2 * k + m - 3 : ℕ) : ℂ)) *
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval ![(r : ℂ) ^ n * unitCircleParam s, r * unitCircleParam t]
          (MvPolynomial.pderiv 0 (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))) *
          ((r : ℂ) ^ n * unitCircleParam s)) /
        MvPolynomial.eval ![(r : ℂ) ^ n * unitCircleParam s, r * unitCircleParam t]
          (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))

/-- Unfolding identity for `capApproxX`. -/
theorem capApproxX_def (k m n : ℕ) (r : ℝ) :
    capApproxX k m n r =
      (2 / ((2 * k + m - 3 : ℕ) : ℂ)) *
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (MvPolynomial.eval ![(r : ℂ) ^ n * unitCircleParam s, r * unitCircleParam t]
              (MvPolynomial.pderiv 0 (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m))) *
              ((r : ℂ) ^ n * unitCircleParam s)) /
            MvPolynomial.eval ![(r : ℂ) ^ n * unitCircleParam s, r * unitCircleParam t]
              (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m)) := by
  rfl

/-- For `1 ≤ k` and `1 ≤ m`, the general CAP double integral applied to `polyPStankov k m`
coincides identically with `capApproxY k m n r`. -/
theorem capDoubleIntegral_polyPStankov_eq_capApproxY {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (n : ℕ) (r : ℝ) :
    capDoubleIntegral (MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov k m)) n r =
      capApproxY k m n r := by
  rw [capDoubleIntegral_def, capApproxY_def,
    natDegree_toPolyY_map_of_injective Int.cast_injective, natDegree_toPolyY_polyPStankov hk hm]
  norm_num

/-- For `1 ≤ k` and `1 ≤ m`, the general CAP double integral applied to the variable-switched
polynomial `switchVars (polyPStankov k m)` coincides identically with `capApproxX k m n r`. -/
theorem capDoubleIntegral_switchVars_polyPStankov_eq_capApproxX {k m : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (n : ℕ) (r : ℝ) :
    capDoubleIntegral (MvPolynomial.map (Int.castRingHom ℂ) (switchVars (polyPStankov k m))) n r =
      capApproxX k m n r := by
  rw [capDoubleIntegral_def, capApproxX_def,
    natDegree_toPolyY_map_of_injective Int.cast_injective,
    natDegree_toPolyY_switchVars_polyPStankov hk hm, map_switchVars, pderiv_one_switchVars]
  simp only [eval_switchVars]

end CAPDoubleIntegral

section ExactP23AndComparison

/-- Stankov's bivariate polynomial `P_{2,3}(x, y)` over `ℂ`. -/
noncomputable def P23C : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov 2 3)

/-- Unfolding identity for `P23C`. -/
theorem P23C_def : P23C = MvPolynomial.map (Int.castRingHom ℂ) (polyPStankov 2 3) := by rfl

/-- Evaluation formula for `P23C`. -/
@[simp]
theorem eval_P23C (x y : ℂ) :
    MvPolynomial.eval ![x, y] P23C =
      1 + x + y * x + y * x ^ 2 + y * x ^ 3 + y ^ 2 * x ^ 3 + y ^ 2 * x ^ 4 := by
  rw [P23C_def, polyPStankov_two_three]; simp

/-- Switching the variables of `P23C` yields `P23InvC`. -/
theorem switchVars_P23C : switchVars P23C = P23InvC := by
  rw [P23C_def, ← map_switchVars, switchVars_polyPStankov_two_three, P23InvC_def]

/-- The `y`-degree of `P23C` is `2`. -/
theorem natDegree_toPolyY_P23C : (toPolyY P23C).natDegree = 2 := by
  rw [P23C_def, natDegree_toPolyY_map_of_injective Int.cast_injective]
  exact natDegree_toPolyY_polyPStankov (by omega) (by omega)

private lemma externalRootCount_X_sub_C_of_one_lt {α : ℂ} (h : 1 < ‖α‖) :
    externalRootCount (Polynomial.X - Polynomial.C α) = 1 := by
  rw [externalRootCount_def, Polynomial.roots_X_sub_C]
  change @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) (α ::ₘ 0) = 1
  rw [Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ 1 < ‖z‖) _ h, Multiset.countP_zero]

private lemma externalRootCount_X_sub_C_of_le_one {α : ℂ} (h : ‖α‖ ≤ 1) :
    externalRootCount (Polynomial.X - Polynomial.C α) = 0 := by
  rw [externalRootCount_def, Polynomial.roots_X_sub_C]
  change @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) (α ::ₘ 0) = 0
  rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 1 < ‖z‖) _ (not_lt.mpr h),
    Multiset.countP_zero]

private lemma evalX_P23C (x : ℂ) :
    evalX P23C x =
      Polynomial.C (x ^ 4 + x ^ 3) * Polynomial.X ^ 2 +
        Polynomial.C (x ^ 3 + x ^ 2 + x) * Polynomial.X + Polynomial.C (x + 1) := by
  apply Polynomial.funext
  intro y
  rw [eval_evalX, eval_P23C]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma evalX_P23C_unitCircleParam_factor {t : ℝ} (hc : Real.cos (Real.pi * t) ≠ 0)
    {w₁ w₂ : ℂ} (hsum : w₁ + w₂ = -(((4 * Real.cos (Real.pi * t) ^ 2 - 1) /
      (2 * Real.cos (Real.pi * t)) : ℝ) : ℂ)) (hprod : w₁ * w₂ = 1) :
    let u : ℂ := Complex.exp (Real.pi * Complex.I * t)
    evalX P23C (unitCircleParam t) =
      Polynomial.C (2 * (Real.cos (Real.pi * t) : ℂ) * u ^ 7) *
        (Polynomial.X - Polynomial.C (u⁻¹ ^ 3 * w₁)) *
        (Polynomial.X - Polynomial.C (u⁻¹ ^ 3 * w₂)) := by
  intro u
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u ^ 2 = unitCircleParam t := by
    rw [unitCircleParam_def, sq, ← Complex.exp_add]; congr 1; ring
  have hcos : 2 * (Real.cos (Real.pi * t) : ℂ) = u + u⁻¹ := by
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
    have h1 : (Real.pi : ℂ) * (t : ℂ) * Complex.I = Real.pi * Complex.I * t := by ring
    rw [h1, ← Complex.exp_neg]
    simp only [u]; ring
  have hcC : (Real.cos (Real.pi * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h2c_sum : 2 * (Real.cos (Real.pi * t) : ℂ) * (w₁ + w₂) =
      -(4 * (Real.cos (Real.pi * t) : ℂ) ^ 2 - 1) := by
    rw [hsum]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp [hcC]
  apply Polynomial.funext
  intro y
  rw [evalX_P23C, ← hu2]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  have hquad : 2 * (Real.cos (Real.pi * t) : ℂ) * u ^ 7 *
      (y - u⁻¹ ^ 3 * w₁) * (y - u⁻¹ ^ 3 * w₂) =
      (2 * (Real.cos (Real.pi * t) : ℂ)) * u ^ 7 * y ^ 2 -
        (2 * (Real.cos (Real.pi * t) : ℂ) * (w₁ + w₂)) * (u ^ 7 * u⁻¹ ^ 3) * y +
        (2 * (Real.cos (Real.pi * t) : ℂ)) * (w₁ * w₂) * (u ^ 7 * u⁻¹ ^ 6) := by ring
  rw [hquad, h2c_sum, hprod, mul_one,
    show 4 * (Real.cos (Real.pi * t) : ℂ) ^ 2 = (2 * (Real.cos (Real.pi * t) : ℂ)) ^ 2 by ring,
    hcos]
  field_simp [hu]
  ring

private lemma norm_exp_pi_I_mul (t : ℝ) : ‖Complex.exp (Real.pi * Complex.I * t)‖ = 1 := by
  rw [show (Real.pi : ℂ) * Complex.I * t = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma externalRootCount_X_sub_C_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    externalRootCount (Polynomial.X - Polynomial.C (u * w)) =
      externalRootCount (Polynomial.X - Polynomial.C w) := by
  have hnorm : ‖u * w‖ = ‖w‖ := by rw [norm_mul, hu, one_mul]
  by_cases h : 1 < ‖w‖
  · rw [externalRootCount_X_sub_C_of_one_lt (by rwa [hnorm]),
      externalRootCount_X_sub_C_of_one_lt h]
  · have hle : ‖w‖ ≤ 1 := not_lt.mp h
    rw [externalRootCount_X_sub_C_of_le_one (by rwa [hnorm]),
      externalRootCount_X_sub_C_of_le_one hle]

private lemma externalRootCountAt_P23C_of_roots {t : ℝ} (hc : Real.cos (Real.pi * t) ≠ 0)
    {w₁ w₂ : ℂ} (hsum : w₁ + w₂ = -(((4 * Real.cos (Real.pi * t) ^ 2 - 1) /
      (2 * Real.cos (Real.pi * t)) : ℝ) : ℂ)) (hprod : w₁ * w₂ = 1) :
    externalRootCountAt P23C (unitCircleParam t) =
      externalRootCount (Polynomial.X - Polynomial.C w₁) +
        externalRootCount (Polynomial.X - Polynomial.C w₂) := by
  set u : ℂ := Complex.exp (Real.pi * Complex.I * t)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hu_norm : ‖u⁻¹ ^ 3‖ = 1 := by
    rw [norm_pow, norm_inv, norm_exp_pi_I_mul, inv_one, one_pow]
  have hlead : 2 * (Real.cos (Real.pi * t) : ℂ) * u ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc)) (pow_ne_zero 7 hu)
  have hfac := evalX_P23C_unitCircleParam_factor hc hsum hprod
  rw [externalRootCountAt_def, hfac, mul_assoc, externalRootCount_C_mul hlead,
    externalRootCount_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    externalRootCount_X_sub_C_unit_mul hu_norm w₁,
    externalRootCount_X_sub_C_unit_mul hu_norm w₂]

private lemma abs_trace_le_two_of_le {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≤ 1)
    (hge : (Real.sqrt 2 - 1) / 2 ≤ |c|) :
    |(4 * c ^ 2 - 1) / (2 * c)| ≤ 2 := by
  have habs_pos : 0 < |c| := abs_pos.mpr hc0
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by positivity : 0 < 2 * |c|)]
  have hsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  rw [hsq, abs_le]
  have hfac : 0 ≤ 4 * |c| ^ 2 + 4 * |c| - 1 := by
    have h1 : 4 * |c| ^ 2 + 4 * |c| - 1 =
        4 * (|c| - (Real.sqrt 2 - 1) / 2) * (|c| + (Real.sqrt 2 + 1) / 2) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; linarith
    rw [h1]
    have hpos : 0 < |c| + (Real.sqrt 2 + 1) / 2 := by positivity
    nlinarith
  have htop : 4 * |c| ^ 2 - 1 ≤ 2 * (2 * |c|) := by nlinarith
  exact ⟨by linarith, htop⟩

private lemma two_lt_abs_trace_of_lt {c : ℝ} (hc0 : c ≠ 0)
    (hlt : |c| < (Real.sqrt 2 - 1) / 2) :
    2 < |(4 * c ^ 2 - 1) / (2 * c)| := by
  have habs_pos : 0 < |c| := abs_pos.mpr hc0
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    lt_div_iff₀ (by positivity : 0 < 2 * |c|)]
  have hsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  rw [hsq]
  have hfac : 4 * |c| ^ 2 + 4 * |c| - 1 < 0 := by
    have h1 : 4 * |c| ^ 2 + 4 * |c| - 1 =
        4 * (|c| - (Real.sqrt 2 - 1) / 2) * (|c| + (Real.sqrt 2 + 1) / 2) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; linarith
    rw [h1]
    have hpos : 0 < |c| + (Real.sqrt 2 + 1) / 2 := by positivity
    nlinarith
  have hneg : 4 * |c| ^ 2 - 1 < 0 := by linarith
  rw [abs_of_neg hneg]; linarith

/-- When `(√2 - 1) / 2 ≤ |cos(π t)|`, both `y`-roots of `P_{2,3}(e^{2πit}, y)` are unimodular, so
`externalRootCountAt P23C (unitCircleParam t) = 0`. -/
theorem externalRootCountAt_P23C_eq_zero_of_le {t : ℝ}
    (hge : (Real.sqrt 2 - 1) / 2 ≤ |Real.cos (Real.pi * t)|) :
    externalRootCountAt P23C (unitCircleParam t) = 0 := by
  have hα_pos : 0 < (Real.sqrt 2 - 1) / 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc0 : Real.cos (Real.pi * t) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hge; linarith
  set c := Real.cos (Real.pi * t)
  set s : ℝ := -((4 * c ^ 2 - 1) / (2 * c))
  have hs_le : |s| ≤ 2 := by
    simpa [s] using abs_trace_le_two_of_le hc0 (Real.abs_cos_le_one _) hge
  have hs_sq : s ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (by simpa using hs_le : |s| ≤ |2|)
    linarith
  set b : ℝ := Real.sqrt (4 - s ^ 2) / 2
  set w₁ : ℂ := ((s / 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I
  set w₂ : ℂ := ((s / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I
  have hb_sq : b ^ 2 = (4 - s ^ 2) / 4 := by
    simp only [b, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 4 - s ^ 2)]; ring
  have hsum : w₁ + w₂ = -(((4 * c ^ 2 - 1) / (2 * c) : ℝ) : ℂ) := by
    simp only [w₁, w₂, s]; push_cast; ring
  have hprod : w₁ * w₂ = 1 := by
    have hre : (s / 2) ^ 2 + b ^ 2 = 1 := by rw [hb_sq]; ring
    have hC : ((s / 2 : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hre
    calc w₁ * w₂ = ((s / 2 : ℝ) : ℂ) ^ 2 - ((b : ℂ) * Complex.I) ^ 2 := by ring
      _ = ((s / 2 : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      _ = 1 := hC
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hns : Complex.normSq w₁ = 1 := by
      simp only [w₁, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
      nlinarith [hb_sq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hns : Complex.normSq w₂ = 1 := by
      simp only [w₂, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
      nlinarith [hb_sq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  rw [externalRootCountAt_P23C_of_roots hc0 hsum hprod,
    externalRootCount_X_sub_C_of_le_one hw₁_norm.le,
    externalRootCount_X_sub_C_of_le_one hw₂_norm.le]

/-- When `0 < |cos(π t)| < (√2 - 1) / 2`, `P_{2,3}(e^{2πit}, y)` has one external root and one
internal root, so `externalRootCountAt P23C (unitCircleParam t) = 1`. -/
theorem externalRootCountAt_P23C_eq_one_of_lt {t : ℝ} (hc0 : Real.cos (Real.pi * t) ≠ 0)
    (hlt : |Real.cos (Real.pi * t)| < (Real.sqrt 2 - 1) / 2) :
    externalRootCountAt P23C (unitCircleParam t) = 1 := by
  set c := Real.cos (Real.pi * t)
  set s : ℝ := -((4 * c ^ 2 - 1) / (2 * c))
  have hs_gt : 2 < |s| := by simpa [s] using two_lt_abs_trace_of_lt hc0 hlt
  have hs_sq : 4 < s ^ 2 := by
    have := sq_lt_sq.mpr (by simpa using hs_gt : |2| < |s|)
    linarith
  set d : ℝ := Real.sqrt (s ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by linarith)
  set r₁ : ℝ := (|s| + d) / 2
  set r₂ : ℝ := (|s| - d) / 2
  have hr₁_gt : 1 < r₁ := by simp only [r₁]; linarith
  have hr_prod : r₁ * r₂ = 1 := by
    have habs_sq : |s| ^ 2 = s ^ 2 := sq_abs s
    simp only [r₁, r₂]; nlinarith
  have hr₂_pos : 0 < r₂ := by nlinarith
  have hr₂_lt : r₂ < 1 := by nlinarith
  set ε : ℝ := if 0 ≤ s then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
  have hε_abs : |ε| = 1 := by simp only [ε]; split_ifs <;> norm_num
  have hε_mul : ε * |s| = s := by
    simp only [ε]
    split_ifs with hs0
    · rw [one_mul, abs_of_nonneg hs0]
    · rw [abs_of_neg (not_le.mp hs0)]; ring
  set w₁ : ℂ := ((ε * r₁ : ℝ) : ℂ)
  set w₂ : ℂ := ((ε * r₂ : ℝ) : ℂ)
  have hsum : w₁ + w₂ = -(((4 * c ^ 2 - 1) / (2 * c) : ℝ) : ℂ) := by
    have hR : ε * r₁ + ε * r₂ = s := by
      have : r₁ + r₂ = |s| := by simp only [r₁, r₂]; ring
      rw [← mul_add, this, hε_mul]
    have hC : w₁ + w₂ = (s : ℂ) := by
      simp only [w₁, w₂]; exact_mod_cast hR
    simpa [s] using hC
  have hprod : w₁ * w₂ = 1 := by
    have hR : (ε * r₁) * (ε * r₂) = 1 := by
      calc (ε * r₁) * (ε * r₂) = ε ^ 2 * (r₁ * r₂) := by ring
        _ = 1 := by rw [hε_sq, hr_prod, mul_one]
    simp only [w₁, w₂]; exact_mod_cast hR
  have hw₁_norm : 1 < ‖w₁‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε_abs, one_mul,
      abs_of_pos (lt_trans zero_lt_one hr₁_gt)]
    exact hr₁_gt
  have hw₂_norm : ‖w₂‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε_abs, one_mul, abs_of_pos hr₂_pos]
    exact hr₂_lt.le
  rw [externalRootCountAt_P23C_of_roots hc0 hsum hprod,
    externalRootCount_X_sub_C_of_one_lt hw₁_norm,
    externalRootCount_X_sub_C_of_le_one hw₂_norm]

private lemma strictMono_fin5 {a b c : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < 1) :
    StrictMono (![0, a, b, c, 1] : Fin 5 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Exact evaluation of the Boyd–Mossinghoff integral for `P_{2,3}`:
`bmIntegral P23C = 1 - (2 / π) * arccos((√2 - 1) / 2)`. -/
theorem bmIntegral_P23C :
    bmIntegral P23C = 1 - (2 / Real.pi) * Real.arccos ((Real.sqrt 2 - 1) / 2) := by
  set α : ℝ := (Real.sqrt 2 - 1) / 2
  have hα_pos : 0 < α := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [α]; linarith
  have hα_lt1 : α < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [α]; linarith
  set t0 : ℝ := Real.arccos α / Real.pi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harc_pos : 0 < Real.arccos α := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hα_lt1 le_rfl
  have harc_lt : Real.arccos α < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hα_pos hα_lt1.le
  have ht0_pos : 0 < t0 := div_pos harc_pos hpi_pos
  have ht0_lt : t0 < 1 / 2 := by rw [div_lt_iff₀ hpi_pos]; linarith
  have hcos_t0 : Real.cos (Real.pi * t0) = α := by
    have hmul : Real.pi * t0 = Real.arccos α := mul_div_cancel₀ _ hpi_pos.ne'
    rw [hmul, Real.cos_arccos (by linarith) hα_lt1.le]
  have hcos_sym : Real.cos (Real.pi * (1 - t0)) = -α := by
    rw [mul_sub, mul_one, Real.cos_pi_sub, hcos_t0]
  have h0 : ∀ x ∈ Set.Ioo 0 t0, externalRootCountAt P23C (unitCircleParam x) = 0 := by
    intro x hx
    have hlt := Real.strictAntiOn_cos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      ⟨by nlinarith, by nlinarith⟩ (mul_lt_mul_of_pos_left hx.2 hpi_pos)
    rw [hcos_t0] at hlt
    exact externalRootCountAt_P23C_eq_zero_of_le
      (by rw [abs_of_pos (lt_trans hα_pos hlt)]; exact hlt.le)
  have h1 : ∀ x ∈ Set.Ioo t0 (1 / 2), externalRootCountAt P23C (unitCircleParam x) = 1 := by
    intro x hx
    have hhi := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ (mul_lt_mul_of_pos_left hx.1 hpi_pos)
    have hlo := Real.strictAntiOn_cos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      ⟨by nlinarith, by nlinarith⟩ (mul_lt_mul_of_pos_left hx.2 hpi_pos)
    rw [hcos_t0] at hhi
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hlo
    exact externalRootCountAt_P23C_eq_one_of_lt hlo.ne' (by rwa [abs_of_pos hlo])
  have h2 : ∀ x ∈ Set.Ioo (1 / 2) (1 - t0),
      externalRootCountAt P23C (unitCircleParam x) = 1 := by
    intro x hx
    have hhi := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ (mul_lt_mul_of_pos_left hx.1 hpi_pos)
    have hlo := Real.strictAntiOn_cos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      ⟨by nlinarith, by nlinarith⟩ (mul_lt_mul_of_pos_left hx.2 hpi_pos)
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hhi
    rw [hcos_sym] at hlo
    exact externalRootCountAt_P23C_eq_one_of_lt hhi.ne
      (by rw [abs_of_neg hhi]; simp only [α] at hlo; linarith)
  have h3 : ∀ x ∈ Set.Ioo (1 - t0) 1, externalRootCountAt P23C (unitCircleParam x) = 0 := by
    intro x hx
    have hhi := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ (mul_lt_mul_of_pos_left hx.1 hpi_pos)
    rw [hcos_sym] at hhi
    exact externalRootCountAt_P23C_eq_zero_of_le
      (by rw [abs_of_neg (by linarith)]; simp only [α] at hhi; linarith)
  let τ : Fin 5 → ℝ := ![0, t0, 1 / 2, 1 - t0, 1]
  have hτ_mono : StrictMono τ :=
    strictMono_fin5 ht0_pos ht0_lt (by linarith) (by linarith)
  have hconst : ∀ i : Fin 4, ∀ x ∈ Set.Ioo (τ i.castSucc) (τ i.succ),
      externalRootCountAt P23C (unitCircleParam x) =
        externalRootCountAt P23C (unitCircleParam ((τ i.castSucc + τ i.succ) / 2)) := by
    intro i x hx
    fin_cases i
    · change x ∈ Set.Ioo 0 t0 at hx
      change externalRootCountAt P23C (unitCircleParam x) =
        externalRootCountAt P23C (unitCircleParam ((0 + t0) / 2))
      rw [h0 x hx, h0 _ ⟨by linarith, by linarith⟩]
    · change x ∈ Set.Ioo t0 (1 / 2) at hx
      change externalRootCountAt P23C (unitCircleParam x) =
        externalRootCountAt P23C (unitCircleParam ((t0 + 1 / 2) / 2))
      rw [h1 x hx, h1 _ ⟨by linarith, by linarith⟩]
    · change x ∈ Set.Ioo (1 / 2) (1 - t0) at hx
      change externalRootCountAt P23C (unitCircleParam x) =
        externalRootCountAt P23C (unitCircleParam ((1 / 2 + (1 - t0)) / 2))
      rw [h2 x hx, h2 _ ⟨by linarith, by linarith⟩]
    · change x ∈ Set.Ioo (1 - t0) 1 at hx
      change externalRootCountAt P23C (unitCircleParam x) =
        externalRootCountAt P23C (unitCircleParam ((1 - t0 + 1) / 2))
      rw [h3 x hx, h3 _ ⟨by linarith, by linarith⟩]
  rw [bmIntegral_eq_mbmSum P23C hτ_mono rfl rfl hconst, natDegree_toPolyY_P23C, Fin.sum_univ_four]
  change (2 / ((2 : ℕ) : ℝ)) *
      ((t0 - 0) * (externalRootCountAt P23C (unitCircleParam ((0 + t0) / 2)) : ℝ) +
        (1 / 2 - t0) * (externalRootCountAt P23C (unitCircleParam ((t0 + 1 / 2) / 2)) : ℝ) +
        (1 - t0 - 1 / 2) *
          (externalRootCountAt P23C (unitCircleParam ((1 / 2 + (1 - t0)) / 2)) : ℝ) +
        (1 - (1 - t0)) *
          (externalRootCountAt P23C (unitCircleParam ((1 - t0 + 1) / 2)) : ℝ)) =
    1 - (2 / Real.pi) * Real.arccos α
  rw [h0 _ ⟨by linarith, by linarith⟩, h1 _ ⟨by linarith, by linarith⟩,
    h2 _ ⟨by linarith, by linarith⟩, h3 _ ⟨by linarith, by linarith⟩]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, t0]
  ring

/-- Exact evaluation of `bmDelta P23C`:
`bmDelta P23C = (1 - (2 / π) * arccos((√2 - 1) / 2)) / 2`. -/
theorem bmDelta_P23C :
    bmDelta P23C = (1 - (2 / Real.pi) * Real.arccos ((Real.sqrt 2 - 1) / 2)) / 2 := by
  have h := bmIntegral_eq_two_mul_bmDelta P23C
  rw [bmIntegral_P23C] at h
  linarith

/-- Strict comparison separating `bmIntegral P23C` from `arccos(3 / 4) / π`:
`bmIntegral P23C < arccos(3 / 4) / π`, witnessing that the limit ratio is not invariant under
variable switching. -/
theorem bmIntegral_P23C_lt_arccos_three_fourths_div_pi :
    bmIntegral P23C < Real.arccos (3 / 4) / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos1 : (3 / 4 : ℝ) < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]; linarith
  have harc1 : Real.pi / 5 < Real.arccos (3 / 4) := by
    rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 5) (by linarith)]
    exact Real.arccos_lt_arccos (by norm_num) hcos1 (Real.cos_le_one _)
  have hlower : (1 / 5 : ℝ) < Real.arccos (3 / 4) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; linarith
  have hcos2_val : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; linarith
  have hcos2 : (Real.sqrt 2 - 1) / 2 < Real.cos (2 * Real.pi / 5) := by
    rw [hcos2_val]
    have hsq : (2 * Real.sqrt 2) ^ 2 < (Real.sqrt 5 + 1) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : 2 * Real.sqrt 2 < Real.sqrt 5 + 1 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    linarith
  have harc2 : 2 * Real.pi / 5 < Real.arccos ((Real.sqrt 2 - 1) / 2) := by
    rw [← Real.arccos_cos (by positivity : 0 ≤ 2 * Real.pi / 5) (by linarith)]
    have hα_ge : (-1 : ℝ) ≤ (Real.sqrt 2 - 1) / 2 := by linarith [Real.sqrt_nonneg 2]
    exact Real.arccos_lt_arccos hα_ge hcos2 (Real.cos_le_one _)
  have hupper : bmIntegral P23C < 1 / 5 := by
    rw [bmIntegral_P23C]
    have hmul : (4 / 5 : ℝ) < (2 / Real.pi) * Real.arccos ((Real.sqrt 2 - 1) / 2) := by
      have := mul_lt_mul_of_pos_left harc2 (by positivity : 0 < 2 / Real.pi)
      have heq : (2 / Real.pi) * (2 * Real.pi / 5) = 4 / 5 := by field_simp [hpi_pos.ne']; ring
      linarith
    linarith
  exact lt_trans hupper hlower

/-- Non-equality `bmIntegral P23C ≠ arccos(3 / 4) / π`: switching variables changes the
Boyd–Mossinghoff integral / limit ratio of `P_{2,3}` even though it preserves the Mahler
measure. -/
theorem bmIntegral_P23C_ne_arccos_three_fourths_div_pi :
    bmIntegral P23C ≠ Real.arccos (3 / 4) / Real.pi :=
  ne_of_lt bmIntegral_P23C_lt_arccos_three_fourths_div_pi

private lemma nonneg_of_deriv_nonneg_cap {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t).deriv]; exact hf' t (le_of_lt (by simpa using ht)))
  exact le_trans hf0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_ge_sub_cube_cap {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_cap
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 t).div_const 6
      exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub h1))
    (by simp) (fun t _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]) hx
  linarith

private lemma cos_le_taylor4_cap {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_cap
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        simpa [show (4 : ℝ) * t ^ 3 / 24 = t ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 t).div_const 24
      refine (((hasDerivAt_const t (1 : ℝ)).sub h1).add h2 |>.sub
        (Real.hasDerivAt_cos t)).congr_deriv ?_
      ring)
    (by simp) (fun t ht ↦ by linarith [sin_ge_sub_cube_cap ht]) hx
  linarith

private lemma sin_le_taylor5_cap {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_cap
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 t).div_const 6
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
        simpa [show (5 : ℝ) * t ^ 4 / 120 = t ^ 4 / 24 by ring] using
          (hasDerivAt_pow 5 t).div_const 120
      exact (((hasDerivAt_id t).sub h1).add h2).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht ↦ by linarith [cos_le_taylor4_cap ht]) hx
  linarith

/-- Certified numerical enclosure `0.132 < bmIntegral P23C < 0.133` confirming the value
`0.1328095098966884...` reported in Table 1 and Section 3 (line 659) of `arXiv:2509.01015`. -/
theorem bmIntegral_P23C_bounds :
    (0.132 : ℝ) < bmIntegral P23C ∧ bmIntegral P23C < (0.133 : ℝ) := by
  rw [bmIntegral_P23C]
  set α : ℝ := (Real.sqrt 2 - 1) / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  have hsqrt2_gt : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41421)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41422)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_gt : (0.207105 : ℝ) < α := by simp only [α]; linarith
  have hα_lt : α < (0.20711 : ℝ) := by simp only [α]; linarith
  constructor
  · have hs1 : 0.066 * Real.pi < (0.20735 : ℝ) := by linarith
    have hsin_lt : Real.sin (0.066 * Real.pi) < α := by
      have hmono : Real.sin (0.066 * Real.pi) ≤ Real.sin 0.20735 :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs1.le
      have htay := sin_le_taylor5_cap (x := (0.20735 : ℝ)) (by norm_num)
      have hnum : (0.20735 : ℝ) - (0.20735 : ℝ) ^ 3 / 6 + (0.20735 : ℝ) ^ 5 / 120 < 0.207105 := by
        norm_num
      linarith
    have hcos_lt : Real.cos (Real.pi / 2 - 0.066 * Real.pi) < α := by
      rwa [Real.cos_pi_div_two_sub]
    have harc_lt : Real.arccos α < Real.pi / 2 - 0.066 * Real.pi := by
      rw [← Real.arccos_cos (x := Real.pi / 2 - 0.066 * Real.pi) (by linarith) (by linarith)]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt (by linarith)
    have hmul := mul_lt_mul_of_pos_left harc_lt (by positivity : (0 : ℝ) < 2 / Real.pi)
    have heq : (2 / Real.pi) * (Real.pi / 2 - 0.066 * Real.pi) = 1 - 0.132 := by
      field_simp [hpi.ne']
      ring
    linarith
  · have hs2 : (0.2089 : ℝ) < 0.0665 * Real.pi := by linarith
    have hsin_gt : α < Real.sin (0.0665 * Real.pi) := by
      have hmono : Real.sin 0.2089 ≤ Real.sin (0.0665 * Real.pi) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs2.le
      have htay := sin_ge_sub_cube_cap (x := (0.2089 : ℝ)) (by norm_num)
      have hnum : (0.20711 : ℝ) < (0.2089 : ℝ) - (0.2089 : ℝ) ^ 3 / 6 := by norm_num
      linarith
    have hcos_gt : α < Real.cos (Real.pi / 2 - 0.0665 * Real.pi) := by
      rwa [Real.cos_pi_div_two_sub]
    have harc_gt : Real.pi / 2 - 0.0665 * Real.pi < Real.arccos α := by
      rw [← Real.arccos_cos (x := Real.pi / 2 - 0.0665 * Real.pi) (by linarith) (by linarith)]
      exact Real.arccos_lt_arccos (by linarith) hcos_gt (Real.cos_le_one _)
    have hmul := mul_lt_mul_of_pos_left harc_gt (by positivity : (0 : ℝ) < 2 / Real.pi)
    have heq : (2 / Real.pi) * (Real.pi / 2 - 0.0665 * Real.pi) = 1 - 0.133 := by
      field_simp [hpi.ne']
      ring
    linarith

/-- Certified numerical enclosure `0.066 < bmDelta P23C < 0.067` confirming Boyd and
Mossinghoff's `Δ_0 ≈ 0.06641` cited in Section 2.2 (line 339) of `arXiv:2509.01015`. -/
theorem bmDelta_P23C_bounds :
    (0.066 : ℝ) < bmDelta P23C ∧ bmDelta P23C < (0.067 : ℝ) := by
  have h := bmIntegral_eq_two_mul_bmDelta P23C
  obtain ⟨hlo, hhi⟩ := bmIntegral_P23C_bounds
  exact ⟨by linarith, by linarith⟩

end ExactP23AndComparison

end Papers.arxiv_2509_01015
