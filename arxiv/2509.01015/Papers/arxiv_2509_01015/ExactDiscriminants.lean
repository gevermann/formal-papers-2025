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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2509_01015.ApproximationMethods
public import Papers.arxiv_2509_01015.BoydMossinghoffFamilies

import PaperLib.Algebra.Polynomial.PalindromicDiscriminant
import PaperLib.Algebra.Polynomial.QuarticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Exact Discriminants and Jump Points for `P^×_{2,3}`, `P^×_{3,1}`, and `P^×_{3,2}`

Formalization of the three exact discriminant examples in Section 3.3 (lines 861–876) of Dragan
Stankov's *Approximation of the number of nonunimodular zeros of a self-reciprocal polynomial*
(`arXiv:2509.01015`), all proved under standard Lean axioms:

* **Switched polynomials**: `P31Inv`, `P32Inv` (with `ℝ`/`ℂ` lifts), `toPolyY` expansions,
  `y`-degrees, leading coefficients, and bivariate reciprocity.
* **Example 1 (`P^×_{2,3}`, lines 861–862)**: exact `discY P23Inv`, unimodular roots
  `(1 ± 3i√7) / 8`, and `arctan(3√7) / (2π) = arccos(3/4) / π`.
* **Example 2 (`P^×_{3,1}`, lines 864–869)**: exact `discY P31Inv`, quartic Chebyshev polynomial
  `chebPoly31`, monotonicity on `[-1, 1]`, and the four exact unimodular jump points.
* **Example 3 (`P^×_{3,2}`, lines 871–876)**: exact `discY P32Inv` via a 4-step resultant
  pseudo-division chain, strictly increasing cubic `chebPoly32`, and the two jump points.

## Formalization Notes

* Section 3.3, lines 861, 864, 871 (`arXiv:2509.01015`): the printed discriminant equalities omit
  `-x^3` (`P^×_{2,3}`), `x^2` (`P^×_{3,1}`), and `x^4 (x - 1)^2` (`P^×_{3,2}`); witnessed by
  `discY_P23Inv_ne_paper_formula`, `discY_P31Inv_ne_paper_formula`, and
  `discY_P32Inv_ne_paper_formula`.
-/

public section

namespace Papers.arxiv_2509_01015

open Finset Polynomial

section SharedHelpers

private lemma isBivarReciprocal_map_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) {P : MvPolynomial (Fin 2) R}
    (hrec : IsBivarReciprocal P) : IsBivarReciprocal (MvPolynomial.map f P) := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext α; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_ne_zero_iff f hf]
  have hd : ∀ i : Fin 2, (MvPolynomial.map f P).degreeOf i = P.degreeOf i := fun i ↦ by
    simp only [MvPolynomial.degreeOf_eq_sup, hsupp]
  rw [isBivarReciprocal_iff, hd 0, hd 1]
  intro i hi j hj; simp only [MvPolynomial.coeff_map]
  exact congr_arg f ((isBivarReciprocal_iff P).mp hrec i hi j hj)

private lemma natDegree_toPolyY_mapC (P : MvPolynomial (Fin 2) ℤ) :
    (toPolyY (MvPolynomial.map (Int.castRingHom ℂ) P)).natDegree = (toPolyY P).natDegree := by
  rw [← map_toPolyY]
  exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _

private lemma leadingCoeff_toPolyY_mapC (P : MvPolynomial (Fin 2) ℤ) :
    (toPolyY (MvPolynomial.map (Int.castRingHom ℂ) P)).leadingCoeff =
      (toPolyY P).leadingCoeff.map (Int.castRingHom ℂ) := by
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, natDegree_toPolyY_mapC, ← map_toPolyY,
    Polynomial.coeff_map]
  rfl

private lemma discY_mapC (P : MvPolynomial (Fin 2) ℤ) :
    discY (MvPolynomial.map (Int.castRingHom ℂ) P) = (discY P).map (Int.castRingHom ℂ) := by
  rw [discY_def, discY_def, ← map_toPolyY]
  exact Polynomial.discr_map_of_natDegree_eq _
    (Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _)

private lemma discr_quarticPoly_of_ne_zero {R : Type*} [CommRing R] {a₄ : R} (ha₄ : a₄ ≠ 0)
    (a₃ a₂ a₁ a₀ : R) :
    (Polynomial.quarticPoly a₄ a₃ a₂ a₁ a₀).discr = Polynomial.quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  have hnd : (Polynomial.quarticPoly a₄ a₃ a₂ a₁ a₀).natDegree = 4 :=
    Polynomial.natDegree_quarticPoly_of_ne_zero ha₄ a₃ a₂ a₁ a₀
  have hdeg : (Polynomial.quarticPoly a₄ a₃ a₂ a₁ a₀).degree = 4 := by
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]; rfl
  rw [Polynomial.discr_of_degree_eq_four_eq_quarticPolyDisc hdeg,
    Polynomial.quarticPolyDisc_quarticPoly]

private lemma cos_two_pi_eq_half_add_inv (t : ℝ) :
    (Real.cos (2 * Real.pi * t) : ℂ) = (unitCircleParam t + (unitCircleParam t)⁻¹) / 2 := by
  rw [inv_unitCircleParam, unitCircleParam_def, unitCircleParam_def]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (-t : ℝ) =
      ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cos_two_pi_mul_eq_iff {t c : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos (2 * Real.pi * t) = c ↔
      t = Real.arccos c / (2 * Real.pi) ∨ t = 1 - Real.arccos c / (2 * Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun hcos ↦ ?_, ?_⟩
  · by_cases hhalf : t ≤ 1 / 2
    · left
      have harc : Real.arccos c = 2 * Real.pi * t := by
        rw [← hcos, Real.arccos_cos (mul_nonneg (by positivity) ht.1) (by nlinarith)]
      rw [harc]; field_simp [h2pi]
    · right; push Not at hhalf
      have hcos' : Real.cos (2 * Real.pi * (1 - t)) = c := by
        rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
          Real.cos_two_pi_sub, hcos]
      have harc : Real.arccos c = 2 * Real.pi * (1 - t) := by
        rw [← hcos',
          Real.arccos_cos (mul_nonneg (by positivity) (by linarith [ht.2])) (by nlinarith)]
      rw [harc]; field_simp [h2pi]; ring
  · rintro (rfl | rfl)
    · rw [mul_div_cancel₀ _ h2pi, Real.cos_arccos hc.1 hc.2]
    · rw [show 2 * Real.pi * (1 - Real.arccos c / (2 * Real.pi)) =
        2 * Real.pi - Real.arccos c by field_simp [h2pi],
        Real.cos_two_pi_sub, Real.cos_arccos hc.1 hc.2]

private lemma unitCircleParam_ne_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    unitCircleParam t ≠ 1 := fun h ↦ by
  have hcos : Real.cos (2 * Real.pi * t) = 1 := by
    have hre := congr_arg Complex.re (cos_two_pi_eq_half_add_inv t)
    rw [h, inv_one, Complex.ofReal_re] at hre; norm_num at hre; exact hre
  have hsol := (cos_two_pi_mul_eq_iff ⟨ht.1.le, ht.2⟩ ⟨by norm_num, le_rfl⟩).mp hcos
  simp only [Real.arccos_one, zero_div, sub_zero] at hsol
  rcases hsol with rfl | rfl <;> linarith [ht.1, ht.2]

private lemma arccos_div_two_pi_mem_Ioo_left {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    0 < Real.arccos c / (2 * Real.pi) ∧ Real.arccos c / (2 * Real.pi) < 1 / 4 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : 0 < Real.arccos c := by
    rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) h1 le_rfl
  have hhi : Real.arccos c < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) h0 h1.le
  exact ⟨div_pos hlo hpi, (div_lt_iff₀ hpi).mpr (by linarith)⟩

private lemma arccos_div_two_pi_mem_Ioo_right {c : ℝ} (h0 : -1 < c) (h1 : c < 0) :
    1 / 4 < Real.arccos c / (2 * Real.pi) ∧ Real.arccos c / (2 * Real.pi) < 1 / 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : Real.pi / 2 < Real.arccos c := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos h0.le h1 (by norm_num)
  have hhi : Real.arccos c < Real.pi := by
    rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl h0 (by linarith)
  exact ⟨(lt_div_iff₀ hpi).mpr (by linarith), (div_lt_iff₀ hpi).mpr (by linarith)⟩

end SharedHelpers

section SwitchedPolynomials

/-- The switched bivariate polynomial `P^×_{3,1}(x, y)` over `ℤ`. -/
noncomputable def P31Inv : MvPolynomial (Fin 2) ℤ := switchVars (polyPStankov 3 1)
/-- Unfolding identity for `P31Inv`. -/
theorem P31Inv_def : P31Inv = switchVars (polyPStankov 3 1) := by rfl

/-- `P^×_{3,1}(x, y)` with real coefficients. -/
noncomputable def P31InvR : MvPolynomial (Fin 2) ℝ := MvPolynomial.map (Int.castRingHom ℝ) P31Inv
/-- Unfolding identity for `P31InvR`. -/
theorem P31InvR_def : P31InvR = MvPolynomial.map (Int.castRingHom ℝ) P31Inv := by rfl

/-- `P^×_{3,1}(x, y)` with complex coefficients. -/
noncomputable def P31InvC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (Int.castRingHom ℂ) P31Inv
/-- Unfolding identity for `P31InvC`. -/
theorem P31InvC_def : P31InvC = MvPolynomial.map (Int.castRingHom ℂ) P31Inv := by rfl

/-- The switched bivariate polynomial `P^×_{3,2}(x, y)` over `ℤ`. -/
noncomputable def P32Inv : MvPolynomial (Fin 2) ℤ := switchVars (polyPStankov 3 2)
/-- Unfolding identity for `P32Inv`. -/
theorem P32Inv_def : P32Inv = switchVars (polyPStankov 3 2) := by rfl

/-- `P^×_{3,2}(x, y)` with real coefficients. -/
noncomputable def P32InvR : MvPolynomial (Fin 2) ℝ := MvPolynomial.map (Int.castRingHom ℝ) P32Inv
/-- Unfolding identity for `P32InvR`. -/
theorem P32InvR_def : P32InvR = MvPolynomial.map (Int.castRingHom ℝ) P32Inv := by rfl

/-- `P^×_{3,2}(x, y)` with complex coefficients. -/
noncomputable def P32InvC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (Int.castRingHom ℂ) P32Inv
/-- Unfolding identity for `P32InvC`. -/
theorem P32InvC_def : P32InvC = MvPolynomial.map (Int.castRingHom ℂ) P32Inv := by rfl

/-- `P23InvC` viewed as a univariate polynomial in `y` has degree `4`. -/
theorem natDegree_toPolyY_P23InvC : (toPolyY P23InvC).natDegree = 4 := by
  rw [P23InvC_def, natDegree_toPolyY_mapC, ← switchVars_polyPStankov_two_three]
  exact natDegree_toPolyY_switchVars_polyPStankov (by omega) (by omega)

/-- The leading `y`-coefficient of `P23InvC` is `x^2`. -/
theorem leadingCoeff_toPolyY_P23InvC : (toPolyY P23InvC).leadingCoeff = X ^ 2 := by
  rw [P23InvC_def, leadingCoeff_toPolyY_mapC, Polynomial.leadingCoeff,
    ← switchVars_polyPStankov_two_three,
    natDegree_toPolyY_switchVars_polyPStankov (by omega) (by omega),
    switchVars_polyPStankov_two_three, toPolyY_P23Inv,
    show (C (X ^ 2 : ℤ[X]) * X ^ 4 + C (X ^ 2 + X) * X ^ 3 + C X * X ^ 2 + C (X + 1) * X + 1
      : ℤ[X][X]).coeff 4 = X ^ 2 by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]; simp]
  simp

/-- Explicit expansion of `P31Inv` as a univariate polynomial in `y` over `ℤ[X]`. -/
theorem toPolyY_P31Inv :
    toPolyY P31Inv =
      C (X ^ 2) * X ^ 4 + C (X ^ 2) * X ^ 3 + C (X ^ 2 + X + 1) * X ^ 2 + X + 1 := by
  rw [P31Inv_def, polyPStankov_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_range_zero, switchVars_add, switchVars_mul, switchVars_pow,
    switchVars_X_zero, switchVars_X_one, switchVars_zero, toPolyY_add, toPolyY_mul, toPolyY_pow,
    toPolyY_X_zero, toPolyY_X_one, toPolyY_zero, map_add, map_pow, map_one]
  ring

/-- `P31Inv` viewed as a univariate polynomial in `y` has degree `4`. -/
theorem natDegree_toPolyY_P31Inv : (toPolyY P31Inv).natDegree = 4 := by
  rw [P31Inv_def]; exact natDegree_toPolyY_switchVars_polyPStankov (by omega) (by omega)

/-- `P31InvC` viewed as a univariate polynomial in `y` has degree `4`. -/
theorem natDegree_toPolyY_P31InvC : (toPolyY P31InvC).natDegree = 4 := by
  rw [P31InvC_def, natDegree_toPolyY_mapC, natDegree_toPolyY_P31Inv]

/-- The leading `y`-coefficient of `P31InvC` is `x^2`. -/
theorem leadingCoeff_toPolyY_P31InvC : (toPolyY P31InvC).leadingCoeff = X ^ 2 := by
  rw [P31InvC_def, leadingCoeff_toPolyY_mapC, Polynomial.leadingCoeff, natDegree_toPolyY_P31Inv,
    toPolyY_P31Inv, show (C (X ^ 2 : ℤ[X]) * X ^ 4 + C (X ^ 2) * X ^ 3 +
      C (X ^ 2 + X + 1) * X ^ 2 + X + 1 : ℤ[X][X]).coeff 4 = X ^ 2 by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]; simp]
  simp

/-- `P31InvR` is a reciprocal bivariate polynomial over `ℝ`. -/
theorem isBivarReciprocal_P31InvR : IsBivarReciprocal P31InvR := by
  rw [P31InvR_def, P31Inv_def]
  exact isBivarReciprocal_map_injective Int.cast_injective
    (isBivarReciprocal_switchVars (isBivarReciprocal_polyPStankov (by omega) (by omega)))

/-- Explicit expansion of `P32Inv` as a univariate polynomial in `y` over `ℤ[X]`. -/
theorem toPolyY_P32Inv :
    toPolyY P32Inv =
      C (X ^ 2) * X ^ 5 + C (X ^ 2) * X ^ 4 + C (X ^ 2 + X) * X ^ 3 +
        C (X + 1) * X ^ 2 + X + 1 := by
  rw [P32Inv_def, polyPStankov_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_range_zero, switchVars_add, switchVars_mul, switchVars_pow,
    switchVars_X_zero, switchVars_X_one, switchVars_zero, toPolyY_add, toPolyY_mul, toPolyY_pow,
    toPolyY_X_zero, toPolyY_X_one, toPolyY_zero, map_add, map_pow, map_one]
  ring

/-- `P32Inv` viewed as a univariate polynomial in `y` has degree `5`. -/
theorem natDegree_toPolyY_P32Inv : (toPolyY P32Inv).natDegree = 5 := by
  rw [P32Inv_def]; exact natDegree_toPolyY_switchVars_polyPStankov (by omega) (by omega)

/-- `P32InvC` viewed as a univariate polynomial in `y` has degree `5`. -/
theorem natDegree_toPolyY_P32InvC : (toPolyY P32InvC).natDegree = 5 := by
  rw [P32InvC_def, natDegree_toPolyY_mapC, natDegree_toPolyY_P32Inv]

/-- The leading `y`-coefficient of `P32InvC` is `x^2`. -/
theorem leadingCoeff_toPolyY_P32InvC : (toPolyY P32InvC).leadingCoeff = X ^ 2 := by
  rw [P32InvC_def, leadingCoeff_toPolyY_mapC, Polynomial.leadingCoeff, natDegree_toPolyY_P32Inv,
    toPolyY_P32Inv, show (C (X ^ 2 : ℤ[X]) * X ^ 5 + C (X ^ 2) * X ^ 4 + C (X ^ 2 + X) * X ^ 3 +
      C (X + 1) * X ^ 2 + X + 1 : ℤ[X][X]).coeff 5 = X ^ 2 by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]; simp]
  simp

/-- `P32InvR` is a reciprocal bivariate polynomial over `ℝ`. -/
theorem isBivarReciprocal_P32InvR : IsBivarReciprocal P32InvR := by
  rw [P32InvR_def, P32Inv_def]
  exact isBivarReciprocal_map_injective Int.cast_injective
    (isBivarReciprocal_switchVars (isBivarReciprocal_polyPStankov (by omega) (by omega)))

end SwitchedPolynomials

section ExampleP23Inv

/-- Exact `y`-discriminant of `P^×_{2,3}` over `ℤ[X]`. -/
theorem discY_P23Inv :
    discY P23Inv = -(X ^ 3) * (4 * X ^ 2 - X + 4) * (X ^ 2 + 6 * X + 1) ^ 2 := by
  have hq : toPolyY P23Inv =
      Polynomial.quarticPoly (X ^ 2 : ℤ[X]) (X ^ 2 + X) X (X + 1) 1 := by
    rw [toPolyY_P23Inv, Polynomial.quarticPoly_def, map_one]
  rw [discY_def, hq, discr_quarticPoly_of_ne_zero (by simp), Polynomial.quarticDisc_def]; ring

/-- Exact `y`-discriminant of `P^×_{2,3}` over `ℂ[X]`. -/
theorem discY_P23InvC :
    discY P23InvC = -(X ^ 3) * (4 * X ^ 2 - X + 4) * (X ^ 2 + 6 * X + 1) ^ 2 := by
  rw [P23InvC_def, discY_mapC, discY_P23Inv]; simp

/-- The exact discriminant of `P^×_{2,3}` differs from the printed formula omitting `-x^3`. -/
theorem discY_P23Inv_ne_paper_formula :
    discY P23Inv ≠ (4 * X ^ 2 - X + 4) * (X ^ 2 + 6 * X + 1) ^ 2 := fun h ↦ by
  have hev := congr_arg (Polynomial.eval 0) h; rw [discY_P23Inv] at hev; norm_num at hev

private lemma cos_sin_two_arccos_three_fourths :
    Real.cos (2 * Real.arccos (3 / 4 : ℝ)) = 1 / 8 ∧
    Real.sin (2 * Real.arccos (3 / 4 : ℝ)) = 3 * Real.sqrt 7 / 8 := by
  refine ⟨by rw [Real.cos_two_mul, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num, ?_⟩
  rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (by norm_num) (by norm_num),
    show (1 - (3 / 4 : ℝ) ^ 2) = 7 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

private lemma two_mul_arccos_three_fourths :
    2 * Real.arccos (3 / 4 : ℝ) = Real.arccos (1 / 8 : ℝ) := by
  have h0 : 0 ≤ Real.arccos (3 / 4 : ℝ) := Real.arccos_nonneg _
  have hle : Real.arccos (3 / 4 : ℝ) ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (by norm_num)
  rw [← cos_sin_two_arccos_three_fourths.1, Real.arccos_cos (by linarith) (by linarith)]

/-- Unimodular zeros of `discY P23InvC` on `[0, 1)` occur precisely at `arccos(3/4)/π` and
`1 - arccos(3/4)/π`. -/
theorem discY_P23InvC_eval_unitCircleParam_eq_zero_iff {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (discY P23InvC).eval (unitCircleParam t) = 0 ↔
      t = Real.arccos (3 / 4) / Real.pi ∨ t = 1 - Real.arccos (3 / 4) / Real.pi := by
  set x : ℂ := unitCircleParam t
  have hx0 : x ≠ 0 := unitCircleParam_ne_zero t
  have hquad_ne : x ^ 2 + 6 * x + 1 ≠ 0 := fun h0 ↦ by
    have h6 : 6 * x = -(x ^ 2 + 1) := by linear_combination h0
    have hn1 : ‖6 * x‖ = 6 := by
      rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num, norm_unitCircleParam, mul_one]
    have hn2 : ‖-(x ^ 2 + 1)‖ ≤ 2 := by
      rw [norm_neg]
      calc ‖x ^ 2 + 1‖ ≤ ‖x ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_pow, norm_unitCircleParam, norm_one]; norm_num
    rw [h6] at hn1; linarith
  have hfactor : 4 * x ^ 2 - x + 4 = x * ((8 * Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
      cos_two_pi_eq_half_add_inv t]
    field_simp [hx0]; ring
  have hiff1 : (discY P23InvC).eval x = 0 ↔ Real.cos (2 * Real.pi * t) = 1 / 8 := by
    rw [show (discY P23InvC).eval x = -(x ^ 3) * (4 * x ^ 2 - x + 4) * (x ^ 2 + 6 * x + 1) ^ 2
      by rw [discY_P23InvC]; simp, hfactor]
    simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0),
      pow_eq_zero_iff (by norm_num : 2 ≠ 0), hx0, hquad_ne, false_or, or_false,
      Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hiff1, cos_two_pi_mul_eq_iff ht ⟨by norm_num, by norm_num⟩, ← two_mul_arccos_three_fourths,
    show 2 * Real.arccos (3 / 4 : ℝ) / (2 * Real.pi) = Real.arccos (3 / 4 : ℝ) / Real.pi by
      field_simp [hpi]]

/-- Explicit Cartesian coordinates `(1 ± 3i√7) / 8` of the two unimodular jump points of
`P^×_{2,3}`. -/
theorem unitCircleParam_jump23_eq :
    unitCircleParam (Real.arccos (3 / 4) / Real.pi) = (1 + 3 * Complex.I * Real.sqrt 7) / 8 ∧
    unitCircleParam (1 - Real.arccos (3 / 4) / Real.pi) =
      (1 - 3 * Complex.I * Real.sqrt 7) / 8 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set θ : ℝ := 2 * Real.arccos (3 / 4 : ℝ)
  have hpos : unitCircleParam (Real.arccos (3 / 4) / Real.pi) =
      (1 + 3 * Complex.I * Real.sqrt 7) / 8 := by
    rw [unitCircleParam_def, show (2 : ℂ) * Real.pi * Complex.I *
        ((Real.arccos (3 / 4) / Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I by
      push_cast [θ]; field_simp [hpi]]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_sin_two_arccos_three_fourths.1, cos_sin_two_arccos_three_fourths.2]
    push_cast; ring
  refine ⟨hpos, ?_⟩
  rw [show unitCircleParam (1 - Real.arccos (3 / 4) / Real.pi) =
      starRingEnd ℂ (unitCircleParam (Real.arccos (3 / 4) / Real.pi)) by
    rw [starRingEnd_unitCircleParam,
      ← unitCircleParam_add_one (-(Real.arccos (3 / 4) / Real.pi))]
    congr 1; ring, hpos]
  simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Equality `arctan(3√7) / (2π) = arccos(3/4) / π`. -/
theorem arctan_three_sqrt_seven_div_two_pi :
    Real.arctan (3 * Real.sqrt 7) / (2 * Real.pi) = Real.arccos (3 / 4) / Real.pi := by
  set θ : ℝ := 2 * Real.arccos (3 / 4 : ℝ)
  have hlt : Real.arccos (3 / 4 : ℝ) < Real.pi / 4 := by
    rw [show Real.pi / 4 = Real.arccos (Real.sqrt 2 / 2) by
      rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
    have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg 2]) (by linarith) (by norm_num)
  have htan : Real.tan θ = 3 * Real.sqrt 7 := by
    rw [Real.tan_eq_sin_div_cos, cos_sin_two_arccos_three_fourths.1,
      cos_sin_two_arccos_three_fourths.2]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show Real.arctan (3 * Real.sqrt 7) = θ by
    rw [← htan, Real.arctan_tan (by linarith [Real.arccos_nonneg (3 / 4 : ℝ), Real.pi_pos])
      (by linarith)]]
  simp only [θ]; field_simp [hpi]

end ExampleP23Inv

section ExampleP31Inv

/-- Exact `y`-discriminant of `P^×_{3,1}` over `ℤ[X]`. -/
theorem discY_P31Inv :
    discY P31Inv =
      X ^ 2 * (12 * X ^ 8 + 52 * X ^ 7 + 60 * X ^ 6 - 36 * X ^ 5 + 13 * X ^ 4 -
        36 * X ^ 3 + 60 * X ^ 2 + 52 * X + 12) := by
  have hq : toPolyY P31Inv =
      Polynomial.quarticPoly (X ^ 2 : ℤ[X]) (X ^ 2) (X ^ 2 + X + 1) 1 1 := by
    rw [toPolyY_P31Inv, Polynomial.quarticPoly_def, map_one, one_mul]
  rw [discY_def, hq, discr_quarticPoly_of_ne_zero (by simp), Polynomial.quarticDisc_def]; ring

/-- Exact `y`-discriminant of `P^×_{3,1}` over `ℂ[X]`. -/
theorem discY_P31InvC :
    discY P31InvC =
      X ^ 2 * (12 * X ^ 8 + 52 * X ^ 7 + 60 * X ^ 6 - 36 * X ^ 5 + 13 * X ^ 4 -
        36 * X ^ 3 + 60 * X ^ 2 + 52 * X + 12) := by
  rw [P31InvC_def, discY_mapC, discY_P31Inv]; simp

/-- The exact discriminant of `P^×_{3,1}` differs from the printed formula omitting `x^2`. -/
theorem discY_P31Inv_ne_paper_formula :
    discY P31Inv ≠
      12 * X ^ 8 + 52 * X ^ 7 + 60 * X ^ 6 - 36 * X ^ 5 + 13 * X ^ 4 -
        36 * X ^ 3 + 60 * X ^ 2 + 52 * X + 12 := fun h ↦ by
  have hev := congr_arg (Polynomial.eval 0) h; rw [discY_P31Inv] at hev; norm_num at hev

/-- The quartic Chebyshev polynomial obtained by evaluating `discY P31InvC` on the unit circle. -/
def chebPoly31 (u : ℝ) : ℝ := 192 * u ^ 4 + 416 * u ^ 3 + 48 * u ^ 2 - 384 * u - 83
/-- Unfolding identity for `chebPoly31`. -/
theorem chebPoly31_def (u : ℝ) :
    chebPoly31 u = 192 * u ^ 4 + 416 * u ^ 3 + 48 * u ^ 2 - 384 * u - 83 := by rfl

/-- Evaluating `discY P31InvC` at `unitCircleParam t` vanishes iff `chebPoly31 (cos(2πt)) = 0`. -/
theorem discY_P31InvC_eval_unitCircleParam_eq_zero_iff_chebPoly31 (t : ℝ) :
    (discY P31InvC).eval (unitCircleParam t) = 0 ↔
      chebPoly31 (Real.cos (2 * Real.pi * t)) = 0 := by
  set x : ℂ := unitCircleParam t
  have hx0 : x ≠ 0 := unitCircleParam_ne_zero t
  have heval : (discY P31InvC).eval x =
      x ^ 6 * ((chebPoly31 (Real.cos (2 * Real.pi * t)) : ℝ) : ℂ) := by
    rw [discY_P31InvC, chebPoly31_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, cos_two_pi_eq_half_add_inv t]
    field_simp [hx0]; ring
  rw [heval, mul_eq_zero, pow_eq_zero_iff (by norm_num : 6 ≠ 0)]; simp [hx0]

private noncomputable def uCrit31 : ℝ := (-5 + Real.sqrt 153) / 16

private lemma sqrt_153_bounds : (12 : ℝ) < Real.sqrt 153 ∧ Real.sqrt 153 < 13 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma uCrit31_bounds : (7 / 16 : ℝ) < uCrit31 ∧ uCrit31 < 1 / 2 := by
  obtain ⟨h1, h2⟩ := sqrt_153_bounds; simp only [uCrit31]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_chebPoly31 (u : ℝ) :
    HasDerivAt chebPoly31 (96 * (u + 1) * (8 * u ^ 2 + 5 * u - 4)) u := by
  have h := (((((hasDerivAt_pow 4 u).const_mul 192).add ((hasDerivAt_pow 3 u).const_mul 416)).add
    ((hasDerivAt_pow 2 u).const_mul 48)).sub ((hasDerivAt_id u).const_mul 384)).sub
    (hasDerivAt_const u 83)
  convert h using 1
  · ext x; simp [chebPoly31_def]
  · norm_num; ring

private lemma quad31_factor (u : ℝ) :
    8 * u ^ 2 + 5 * u - 4 = 8 * (u - (-5 - Real.sqrt 153) / 16) * (u - uCrit31) := by
  simp only [uCrit31]; linear_combination (1 / 32 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 153)

private lemma strictAntiOn_chebPoly31 : StrictAntiOn chebPoly31 (Set.Icc (-1 : ℝ) uCrit31) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chebPoly31 u).continuousAt).continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_chebPoly31 u).deriv, quad31_factor]
  have h12 : 0 < (u + 1) * (u - (-5 - Real.sqrt 153) / 16) :=
    mul_pos (by linarith [hu.1]) (by linarith [hu.1, sqrt_153_bounds.1])
  have h3 : u - uCrit31 < 0 := by linarith [hu.2]
  nlinarith

private lemma strictMonoOn_chebPoly31 : StrictMonoOn chebPoly31 (Set.Icc uCrit31 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_chebPoly31 u).continuousAt).continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_chebPoly31 u).deriv, quad31_factor]
  have h1 : 0 < u + 1 := by linarith [hu.1, uCrit31_bounds.1]
  have h2 : 0 < u - (-5 - Real.sqrt 153) / 16 := by
    linarith [hu.1, uCrit31_bounds.1, sqrt_153_bounds.1]
  have h3 : 0 < u - uCrit31 := by linarith [hu.1]
  positivity

/-- Unique root of `chebPoly31` in `(0.8671, 0.8673)`. -/
theorem existsUnique_root_chebPoly31_pos :
    ∃! u ∈ Set.Ioo (0.8671 : ℝ) 0.8673, chebPoly31 u = 0 := by
  have hlo : chebPoly31 0.8671 < 0 := by rw [chebPoly31_def]; norm_num
  have hhi : 0 < chebPoly31 0.8673 := by rw [chebPoly31_def]; norm_num
  obtain ⟨u, hu, hzu⟩ := intermediate_value_Icc (by norm_num : (0.8671 : ℝ) ≤ 0.8673)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_chebPoly31 x).continuousAt).continuousOn
    ⟨hlo.le, hhi.le⟩
  have hu_oo : u ∈ Set.Ioo (0.8671 : ℝ) 0.8673 :=
    ⟨lt_of_le_of_ne hu.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hu.2 (fun h ↦ by subst h; linarith)⟩
  refine ⟨u, ⟨hu_oo, hzu⟩, fun v ⟨hv, hzv⟩ ↦ strictMonoOn_chebPoly31.injOn
    ⟨by linarith [hv.1, uCrit31_bounds.2], by linarith [hv.2]⟩
    ⟨by linarith [hu_oo.1, uCrit31_bounds.2], by linarith [hu_oo.2]⟩ (hzv.trans hzu.symm)⟩

/-- Unique root of `chebPoly31` in `(-0.2206, -0.2204)`. -/
theorem existsUnique_root_chebPoly31_neg :
    ∃! u ∈ Set.Ioo (-0.2206 : ℝ) (-0.2204), chebPoly31 u = 0 := by
  have hlo : 0 < chebPoly31 (-0.2206) := by rw [chebPoly31_def]; norm_num
  have hhi : chebPoly31 (-0.2204) < 0 := by rw [chebPoly31_def]; norm_num
  obtain ⟨u, hu, hzu⟩ := intermediate_value_Icc' (by norm_num : (-0.2206 : ℝ) ≤ -0.2204)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_chebPoly31 x).continuousAt).continuousOn
    ⟨hhi.le, hlo.le⟩
  have hu_oo : u ∈ Set.Ioo (-0.2206 : ℝ) (-0.2204) :=
    ⟨lt_of_le_of_ne hu.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hu.2 (fun h ↦ by subst h; linarith)⟩
  refine ⟨u, ⟨hu_oo, hzu⟩, fun v ⟨hv, hzv⟩ ↦ strictAntiOn_chebPoly31.injOn
    ⟨by linarith [hv.1], by linarith [hv.2, uCrit31_bounds.1]⟩
    ⟨by linarith [hu_oo.1], by linarith [hu_oo.2, uCrit31_bounds.1]⟩ (hzv.trans hzu.symm)⟩

/-- The positive real root of `chebPoly31` in `(0.8671, 0.8673)`. -/
noncomputable def cos31Pos : ℝ := existsUnique_root_chebPoly31_pos.exists.choose
/-- Enclosure `cos31Pos ∈ (0.8671, 0.8673)`. -/
theorem cos31Pos_mem : cos31Pos ∈ Set.Ioo (0.8671 : ℝ) 0.8673 :=
  existsUnique_root_chebPoly31_pos.exists.choose_spec.1
/-- `cos31Pos` is a root of `chebPoly31`. -/
theorem cos31Pos_eq_zero : chebPoly31 cos31Pos = 0 :=
  existsUnique_root_chebPoly31_pos.exists.choose_spec.2

/-- The negative real root of `chebPoly31` in `(-0.2206, -0.2204)`. -/
noncomputable def cos31Neg : ℝ := existsUnique_root_chebPoly31_neg.exists.choose
/-- Enclosure `cos31Neg ∈ (-0.2206, -0.2204)`. -/
theorem cos31Neg_mem : cos31Neg ∈ Set.Ioo (-0.2206 : ℝ) (-0.2204) :=
  existsUnique_root_chebPoly31_neg.exists.choose_spec.1
/-- `cos31Neg` is a root of `chebPoly31`. -/
theorem cos31Neg_eq_zero : chebPoly31 cos31Neg = 0 :=
  existsUnique_root_chebPoly31_neg.exists.choose_spec.2

/-- Exact classification of roots of `chebPoly31` on `[-1, 1]`. -/
theorem chebPoly31_eq_zero_iff_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    chebPoly31 u = 0 ↔ u = cos31Pos ∨ u = cos31Neg := by
  refine ⟨fun hzu ↦ ?_, by rintro (rfl | rfl); exacts [cos31Pos_eq_zero, cos31Neg_eq_zero]⟩
  by_cases hle : u ≤ uCrit31
  · right
    exact strictAntiOn_chebPoly31.injOn ⟨hu.1, hle⟩
      ⟨by linarith [cos31Neg_mem.1], by linarith [cos31Neg_mem.2, uCrit31_bounds.1]⟩
      (hzu.trans cos31Neg_eq_zero.symm)
  · left; push Not at hle
    exact strictMonoOn_chebPoly31.injOn ⟨hle.le, hu.2⟩
      ⟨by linarith [cos31Pos_mem.1, uCrit31_bounds.2], by linarith [cos31Pos_mem.2]⟩
      (hzu.trans cos31Pos_eq_zero.symm)

/-- The first unimodular jump point of `P^×_{3,1}` in `(0, 1/4)`. -/
noncomputable def jump31First : ℝ := Real.arccos cos31Pos / (2 * Real.pi)
/-- Unfolding identity for `jump31First`. -/
theorem jump31First_def : jump31First = Real.arccos cos31Pos / (2 * Real.pi) := by rfl

/-- The second unimodular jump point of `P^×_{3,1}` in `(1/4, 1/2)`. -/
noncomputable def jump31Second : ℝ := Real.arccos cos31Neg / (2 * Real.pi)
/-- Unfolding identity for `jump31Second`. -/
theorem jump31Second_def : jump31Second = Real.arccos cos31Neg / (2 * Real.pi) := by rfl

/-- Positivity of `jump31First`. -/
theorem jump31First_pos : 0 < jump31First :=
  (arccos_div_two_pi_mem_Ioo_left (by linarith [cos31Pos_mem.1]) (by linarith [cos31Pos_mem.2])).1

/-- Upper bound `jump31First < 1 / 4`. -/
theorem jump31First_lt_quarter : jump31First < 1 / 4 :=
  (arccos_div_two_pi_mem_Ioo_left (by linarith [cos31Pos_mem.1]) (by linarith [cos31Pos_mem.2])).2

/-- Lower bound `1 / 4 < jump31Second`. -/
theorem quarter_lt_jump31Second : 1 / 4 < jump31Second :=
  (arccos_div_two_pi_mem_Ioo_right (by linarith [cos31Neg_mem.1]) (by linarith [cos31Neg_mem.2])).1

/-- Upper bound `jump31Second < 1 / 2`. -/
theorem jump31Second_lt_half : jump31Second < 1 / 2 :=
  (arccos_div_two_pi_mem_Ioo_right (by linarith [cos31Neg_mem.1]) (by linarith [cos31Neg_mem.2])).2

/-- Complete classification of unimodular zeros of `discY P31InvC` on `[0, 1)`. -/
theorem discY_P31InvC_eval_unitCircleParam_eq_zero_iff {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (discY P31InvC).eval (unitCircleParam t) = 0 ↔
      t = jump31First ∨ t = jump31Second ∨ t = 1 - jump31Second ∨ t = 1 - jump31First := by
  rw [discY_P31InvC_eval_unitCircleParam_eq_zero_iff_chebPoly31,
    chebPoly31_eq_zero_iff_of_mem_Icc ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
    cos_two_pi_mul_eq_iff ht ⟨by linarith [cos31Pos_mem.1], by linarith [cos31Pos_mem.2]⟩,
    cos_two_pi_mul_eq_iff ht ⟨by linarith [cos31Neg_mem.1], by linarith [cos31Neg_mem.2]⟩,
    ← jump31First_def, ← jump31Second_def]
  tauto

end ExampleP31Inv

section ExampleP32Inv

private lemma resultant_pseudo_step {R : Type*} [CommRing R]
    {f g r q : R[X]} {a b : R} {k n : ℕ}
    (hg : g.natDegree ≤ n) (hr : r.natDegree ≤ k) (hq : q.natDegree + n ≤ k + 2)
    (heq : C a * f = C b * r + g * q) :
    a ^ n * f.resultant g (k + 2) n =
      (-1) ^ ((k + 2) * n) * b ^ n * g.coeff n ^ 2 * g.resultant r n k := by
  calc a ^ n * f.resultant g (k + 2) n
      = (C a * f).resultant g (k + 2) n := (Polynomial.resultant_C_mul_left f g (k + 2) n a).symm
    _ = (C b * r + g * q).resultant g (k + 2) n := by rw [heq]
    _ = (C b * r).resultant g (k + 2) n := Polynomial.resultant_add_mul_left _ g q (k + 2) n hq hg
    _ = b ^ n * r.resultant g (k + 2) n := Polynomial.resultant_C_mul_left r g (k + 2) n b
    _ = b ^ n * ((-1) ^ (n * 2) * g.coeff n ^ 2 * r.resultant g k n) := by
          rw [Polynomial.resultant_add_left_deg r g k n 2 hr]
    _ = b ^ n * ((-1) ^ (n * 2) * g.coeff n ^ 2 * ((-1) ^ (k * n) * g.resultant r n k)) := by
          rw [Polynomial.resultant_comm r g k n]
    _ = (-1) ^ ((k + 2) * n) * b ^ n * g.coeff n ^ 2 * g.resultant r n k := by
          have hsign : (-1 : R) ^ (n * 2) * (-1 : R) ^ (k * n) = (-1 : R) ^ ((k + 2) * n) := by
            rw [← pow_add]; congr 1; ring
          linear_combination b ^ n * g.coeff n ^ 2 * g.resultant r n k * hsign

private lemma natDegree_linear_le {R : Type*} [CommRing R] (a b : R) :
    (C a * X + C b).natDegree ≤ 1 := by compute_degree!

/-- Exact `y`-discriminant of `P^×_{3,2}` over `ℤ[X]`, proved via a 4-step resultant
pseudo-division sequence. -/
theorem discY_P32Inv :
    discY P32Inv =
      X ^ 4 * (X - 1) ^ 2 *
        (81 * X ^ 6 + 66 * X ^ 5 + 1007 * X ^ 4 + 1788 * X ^ 3 +
          1007 * X ^ 2 + 66 * X + 81) := by
  let f0 : ℤ[X][X] := toPolyY P32Inv
  let f1 : ℤ[X][X] := f0.derivative
  let c3 : ℤ[X] := 9 * X ^ 4 - 14 * X ^ 2 + 24 * X + 45
  let c4 : ℤ[X] := 24 * X ^ 5 - 17 * X ^ 4 + 116 * X ^ 3 + 102 * X ^ 2 + 4 * X + 27
  let D32 : ℤ[X] :=
    81 * X ^ 6 + 66 * X ^ 5 + 1007 * X ^ 4 + 1788 * X ^ 3 + 1007 * X ^ 2 + 66 * X + 81
  let f2 : ℤ[X][X] :=
    C (6 * X ^ 2 + 10 * X) * X ^ 3 + C (-3 * X ^ 2 + 12 * X + 15) * X ^ 2 +
      C (18 - 2 * X) * X + C 24
  let f3 : ℤ[X][X] :=
    C c3 * X ^ 2 + C (6 * X ^ 3 - 46 * X ^ 2 - 22 * X + 62) * X + C (-36 * X ^ 2 + 24 * X + 76)
  let f4 : ℤ[X][X] :=
    C (2 * c4) * X + C (27 * X ^ 5 + 27 * X ^ 4 + 186 * X ^ 3 - 118 * X ^ 2 - 149 * X + 27)
  let q1 : ℤ[X][X] := C 5 * X + C 1
  let q2 : ℤ[X][X] := C (30 * X ^ 2 + 50 * X) * X + C (39 * X ^ 2 - 20 * X - 75)
  let q3 : ℤ[X][X] :=
    C (54 * X ^ 6 + 90 * X ^ 5 - 84 * X ^ 4 + 4 * X ^ 3 + 510 * X ^ 2 + 450 * X) * X +
      C (-27 * X ^ 6 + 72 * X ^ 5 + 393 * X ^ 4 + 352 * X ^ 3 - 209 * X ^ 2 + 280 * X + 675)
  let q4 : ℤ[X][X] :=
    C (432 * X ^ 9 - 306 * X ^ 8 + 1416 * X ^ 7 + 3464 * X ^ 6 - 1832 * X ^ 5 +
        1668 * X ^ 4 + 15224 * X ^ 3 + 8616 * X ^ 2 + 1656 * X + 2430) * X +
      C (-243 * X ^ 9 + 45 * X ^ 8 - 3708 * X ^ 7 + 2692 * X ^ 6 - 3642 * X ^ 5 -
        24122 * X ^ 4 + 2228 * X ^ 3 + 19252 * X ^ 2 + 5365 * X + 2133)
  have hf0_eq : f0 = C (X ^ 2) * X ^ 5 + C (X ^ 2) * X ^ 4 + C (X ^ 2 + X) * X ^ 3 +
      C (X + 1) * X ^ 2 + X + 1 := toPolyY_P32Inv
  have hf1_eq : f1 = C (5 * X ^ 2) * X ^ 4 + C (4 * X ^ 2) * X ^ 3 +
      C (3 * X ^ 2 + 3 * X) * X ^ 2 + C (2 * X + 2) * X + 1 := by
    simp only [f1, hf0_eq, derivative_add, derivative_C_mul_X_pow, derivative_X, derivative_one]
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]; ring
  have hf0_nd : f0.natDegree = 5 := natDegree_toPolyY_P32Inv
  have hf0_lc : f0.leadingCoeff = X ^ 2 := by
    rw [Polynomial.leadingCoeff, hf0_nd, hf0_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]; simp
  have hid1 : C (25 : ℤ[X]) * f0 = C 1 * f2 + f1 * q1 := by
    rw [hf0_eq, hf1_eq]; dsimp only [f2, q1]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  have hid2 : C (4 * (3 * X + 5) ^ 2 : ℤ[X]) * f1 = C 25 * f3 + f2 * q2 := by
    rw [hf1_eq]; dsimp only [f2, f3, q2, c3]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  have hid3 : C (c3 ^ 2) * f2 = C (4 * (X - 1) * (3 * X + 5) ^ 2) * f4 + f3 * q3 := by
    dsimp only [f2, f3, f4, q3, c3, c4]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  have hid4 : C (4 * c4 ^ 2) * f3 = C (c3 ^ 2 * D32) * 1 + f4 * q4 := by
    dsimp only [f3, f4, q4, c3, c4, D32]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  have hs1 := resultant_pseudo_step (by rw [hf1_eq]; compute_degree! : f1.natDegree ≤ 4)
    (by dsimp only [f2]; compute_degree! : f2.natDegree ≤ 3)
    (Nat.add_le_add_right (natDegree_linear_le _ _) 4) hid1
  have hs2 := resultant_pseudo_step (by dsimp only [f2]; compute_degree! : f2.natDegree ≤ 3)
    (by dsimp only [f3]; compute_degree! : f3.natDegree ≤ 2)
    (Nat.add_le_add_right (natDegree_linear_le _ _) 3) hid2
  have hs3 := resultant_pseudo_step (by dsimp only [f3]; compute_degree! : f3.natDegree ≤ 2)
    (natDegree_linear_le _ _) (Nat.add_le_add_right (natDegree_linear_le _ _) 2) hid3
  have hs4 := resultant_pseudo_step (natDegree_linear_le _ _)
    (by simp : (1 : ℤ[X][X]).natDegree ≤ 0)
    (Nat.add_le_add_right (natDegree_linear_le _ _) 1) hid4
  rw [show f1.coeff 4 = 5 * X ^ 2 by
    rw [hf1_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]; simp] at hs1
  rw [show f2.coeff 3 = 2 * X * (3 * X + 5) by
    dsimp only [f2]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; simp; ring] at hs2
  rw [show f3.coeff 2 = c3 by
    dsimp only [f3]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; simp] at hs3
  rw [show f4.coeff 1 = 2 * c4 by
    dsimp only [f4]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp,
    Polynomial.resultant_zero_right_deg, AddMonoidAlgebra.coeff_one_zero, one_pow, mul_one] at hs4
  have hc3_ne : c3 ≠ 0 := fun h ↦ by
    have := congr_arg (eval 0) h; dsimp [c3] at this; norm_num at this
  have hc4_ne : c4 ≠ 0 := fun h ↦ by
    have := congr_arg (eval 0) h; dsimp [c4] at this; norm_num at this
  have h35_ne : (3 * X + 5 : ℤ[X]) ≠ 0 := fun h ↦ by have := congr_arg (eval 0) h; norm_num at this
  have hr4 : f3.resultant f4 2 1 = c3 ^ 2 * D32 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℤ[X]) ≠ 0) (pow_ne_zero 2 hc4_ne))
    have h4 : 4 * c4 ^ 2 * f3.resultant f4 2 1 = c3 ^ 2 * D32 * (2 * c4) ^ 2 := by
      simpa only [pow_one, show (-1 : ℤ[X]) ^ ((0 + 2) * 1) = 1 by norm_num, one_mul] using hs4
    rw [h4, mul_pow, show (2 : ℤ[X]) ^ 2 = 4 by norm_num]; ac_rfl
  have hr3 : f2.resultant f3 3 2 = 16 * (X - 1) ^ 2 * (3 * X + 5) ^ 4 * D32 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hc3_ne)
    have h3 : (c3 ^ 2) ^ 2 * f2.resultant f3 3 2 =
        (4 * (X - 1) * (3 * X + 5) ^ 2) ^ 2 * c3 ^ 2 * (c3 ^ 2 * D32) := by
      rw [hr4] at hs3
      simpa only [show (-1 : ℤ[X]) ^ ((1 + 2) * 2) = 1 by norm_num, one_mul] using hs3
    rw [← pow_mul] at h3
    rw [h3, mul_pow, mul_pow, ← pow_mul, show (4 : ℤ[X]) ^ 2 = 16 by norm_num]
    calc 16 * (X - 1) ^ 2 * (3 * X + 5) ^ (2 * 2) * c3 ^ 2 * (c3 ^ 2 * D32)
        = (c3 ^ 2 * c3 ^ 2) * (16 * (X - 1) ^ 2 * (3 * X + 5) ^ 4 * D32) := by ac_rfl
      _ = c3 ^ 4 * (16 * (X - 1) ^ 2 * (3 * X + 5) ^ 4 * D32) := by rw [← pow_add]
  have hr2 : f1.resultant f2 4 3 = 25 ^ 3 * X ^ 2 * (X - 1) ^ 2 * D32 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (64 : ℤ[X]) ≠ 0) (pow_ne_zero 6 h35_ne))
    have h2 : (4 * (3 * X + 5) ^ 2) ^ 3 * f1.resultant f2 4 3 =
        25 ^ 3 * (2 * X * (3 * X + 5)) ^ 2 * (16 * (X - 1) ^ 2 * (3 * X + 5) ^ 4 * D32) := by
      rw [hr3] at hs2
      simpa only [show (-1 : ℤ[X]) ^ ((2 + 2) * 3) = 1 by norm_num, one_mul] using hs2
    rw [mul_pow, ← pow_mul, show (4 : ℤ[X]) ^ 3 = 64 by norm_num] at h2
    rw [h2, mul_pow, mul_pow, show (2 : ℤ[X]) ^ 2 = 4 by norm_num]
    calc 25 ^ 3 * (4 * X ^ 2 * (3 * X + 5) ^ 2) * (16 * (X - 1) ^ 2 * (3 * X + 5) ^ 4 * D32)
        = (4 * 16) * ((3 * X + 5) ^ 2 * (3 * X + 5) ^ 4) *
            (25 ^ 3 * X ^ 2 * (X - 1) ^ 2 * D32) := by ac_rfl
      _ = 64 * (3 * X + 5) ^ 6 * (25 ^ 3 * X ^ 2 * (X - 1) ^ 2 * D32) := by
            rw [← pow_add, show (4 : ℤ[X]) * 16 = 64 by norm_num]
  have hr1 : f0.resultant f1 5 4 = X ^ 6 * (X - 1) ^ 2 * D32 := by
    apply mul_left_cancel₀ (by norm_num : (25 ^ 4 : ℤ[X]) ≠ 0)
    have h1 : 25 ^ 4 * f0.resultant f1 5 4 =
        (5 * X ^ 2) ^ 2 * (25 ^ 3 * X ^ 2 * (X - 1) ^ 2 * D32) := by
      rw [hr2] at hs1
      simpa only [show (-1 : ℤ[X]) ^ ((3 + 2) * 4) = 1 by norm_num, one_pow, one_mul] using hs1
    rw [h1, mul_pow, ← pow_mul, show (5 : ℤ[X]) ^ 2 = 25 by norm_num]
    calc 25 * X ^ 4 * (25 ^ 3 * X ^ 2 * (X - 1) ^ 2 * D32)
        = (25 * 25 ^ 3) * (X ^ 4 * X ^ 2) * ((X - 1) ^ 2 * D32) := by ac_rfl
      _ = 25 ^ 4 * (X ^ 6 * (X - 1) ^ 2 * D32) := by
            rw [show (25 : ℤ[X]) * 25 ^ 3 = 25 ^ 4 by norm_num, ← pow_add]; ac_rfl
  have hf0_pos : (0 : WithBot ℕ) < f0.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hf0_nd), hf0_nd]
    exact WithBot.coe_lt_coe.mpr (by omega)
  have hres_deriv := Polynomial.resultant_deriv hf0_pos
  rw [hf0_nd, hf0_lc, show (-1 : ℤ[X]) ^ (5 * (5 - 1) / 2) = 1 by norm_num, one_mul] at hres_deriv
  rw [discY_def]
  apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℤ)))
  change X ^ 2 * f0.discr = X ^ 2 * (X ^ 4 * (X - 1) ^ 2 * D32)
  rw [← hres_deriv, hr1]; ring

/-- Exact `y`-discriminant of `P^×_{3,2}` over `ℂ[X]`. -/
theorem discY_P32InvC :
    discY P32InvC = X ^ 4 * (X - 1) ^ 2 *
      (81 * X ^ 6 + 66 * X ^ 5 + 1007 * X ^ 4 + 1788 * X ^ 3 + 1007 * X ^ 2 + 66 * X + 81) := by
  rw [P32InvC_def, discY_mapC, discY_P32Inv]; simp

/-- The exact discriminant of `P^×_{3,2}` differs from the printed formula omitting
`x^4 (x - 1)^2`. -/
theorem discY_P32Inv_ne_paper_formula :
    discY P32Inv ≠
      81 * X ^ 6 + 66 * X ^ 5 + 1007 * X ^ 4 + 1788 * X ^ 3 + 1007 * X ^ 2 + 66 * X + 81 :=
  fun h ↦ by have hev := congr_arg (Polynomial.eval 1) h; rw [discY_P32Inv] at hev; norm_num at hev

/-- The cubic Chebyshev polynomial obtained by evaluating `discY P32InvC` on the unit circle. -/
def chebPoly32 (u : ℝ) : ℝ := 81 * u ^ 3 + 33 * u ^ 2 + 191 * u + 207
/-- Unfolding identity for `chebPoly32`. -/
theorem chebPoly32_def (u : ℝ) :
    chebPoly32 u = 81 * u ^ 3 + 33 * u ^ 2 + 191 * u + 207 := by rfl

/-- On `(0, 1)`, `discY P32InvC` vanishes at `unitCircleParam t` iff
`chebPoly32 (cos(2πt)) = 0`. -/
theorem discY_P32InvC_eval_unitCircleParam_eq_zero_iff_chebPoly32 {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (discY P32InvC).eval (unitCircleParam t) = 0 ↔
      chebPoly32 (Real.cos (2 * Real.pi * t)) = 0 := by
  set x : ℂ := unitCircleParam t
  have hx0 : x ≠ 0 := unitCircleParam_ne_zero t
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (unitCircleParam_ne_one_of_mem_Ioo ht)
  have heval : (discY P32InvC).eval x =
      8 * x ^ 7 * (x - 1) ^ 2 * ((chebPoly32 (Real.cos (2 * Real.pi * t)) : ℝ) : ℂ) := by
    rw [discY_P32InvC, chebPoly32_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, cos_two_pi_eq_half_add_inv t]
    field_simp [hx0]; ring
  rw [heval]
  simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 7 ≠ 0),
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), hx0, hx1, false_or, OfNat.ofNat_ne_zero,
    Complex.ofReal_eq_zero]

private lemma hasDerivAt_chebPoly32 (u : ℝ) :
    HasDerivAt chebPoly32 (243 * u ^ 2 + 66 * u + 191) u := by
  have h := ((((hasDerivAt_pow 3 u).const_mul 81).add ((hasDerivAt_pow 2 u).const_mul 33)).add
    ((hasDerivAt_id u).const_mul 191)).add (hasDerivAt_const u 207)
  convert h using 1
  · ext x; simp [chebPoly32_def]
  · norm_num; ring

/-- `chebPoly32` is strictly increasing on all of `ℝ`. -/
theorem strictMono_chebPoly32 : StrictMono chebPoly32 :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_chebPoly32 u).deriv]; nlinarith [sq_nonneg (81 * u + 11)]

/-- `chebPoly32` has a unique real root. -/
theorem existsUnique_root_chebPoly32 : ∃! u : ℝ, chebPoly32 u = 0 := by
  have hlo : chebPoly32 (-0.9085) < 0 := by rw [chebPoly32_def]; norm_num
  have hhi : 0 < chebPoly32 (-0.9084) := by rw [chebPoly32_def]; norm_num
  obtain ⟨u, _, hzu⟩ := intermediate_value_Icc (by norm_num : (-0.9085 : ℝ) ≤ -0.9084)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_chebPoly32 x).continuousAt).continuousOn
    ⟨hlo.le, hhi.le⟩
  exact ⟨u, hzu, fun v hzv ↦ strictMono_chebPoly32.injective (hzv.trans hzu.symm)⟩

/-- The unique real root of `chebPoly32`. -/
noncomputable def cos32 : ℝ := existsUnique_root_chebPoly32.exists.choose
/-- `cos32` is a root of `chebPoly32`. -/
theorem cos32_eq_zero : chebPoly32 cos32 = 0 := existsUnique_root_chebPoly32.exists.choose_spec
/-- Enclosure `cos32 ∈ (-0.9085, -0.9084)`. -/
theorem cos32_mem : cos32 ∈ Set.Ioo (-0.9085 : ℝ) (-0.9084) :=
  ⟨strictMono_chebPoly32.lt_iff_lt.mp (by rw [cos32_eq_zero, chebPoly32_def]; norm_num),
   strictMono_chebPoly32.lt_iff_lt.mp (by rw [cos32_eq_zero, chebPoly32_def]; norm_num)⟩

/-- The unimodular jump point of `P^×_{3,2}` in `(1/4, 1/2)`. -/
noncomputable def jump32 : ℝ := Real.arccos cos32 / (2 * Real.pi)
/-- Unfolding identity for `jump32`. -/
theorem jump32_def : jump32 = Real.arccos cos32 / (2 * Real.pi) := by rfl

/-- Lower bound `1 / 4 < jump32`. -/
theorem quarter_lt_jump32 : 1 / 4 < jump32 :=
  (arccos_div_two_pi_mem_Ioo_right (by linarith [cos32_mem.1]) (by linarith [cos32_mem.2])).1

/-- Upper bound `jump32 < 1 / 2`. -/
theorem jump32_lt_half : jump32 < 1 / 2 :=
  (arccos_div_two_pi_mem_Ioo_right (by linarith [cos32_mem.1]) (by linarith [cos32_mem.2])).2

/-- Complete classification of unimodular zeros of `discY P32InvC` on `(0, 1)`. -/
theorem discY_P32InvC_eval_unitCircleParam_eq_zero_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (discY P32InvC).eval (unitCircleParam t) = 0 ↔ t = jump32 ∨ t = 1 - jump32 := by
  rw [discY_P32InvC_eval_unitCircleParam_eq_zero_iff_chebPoly32 ht,
    show (chebPoly32 (Real.cos (2 * Real.pi * t)) = 0 ↔ Real.cos (2 * Real.pi * t) = cos32) from
      ⟨fun h ↦ strictMono_chebPoly32.injective (h.trans cos32_eq_zero.symm),
       fun h ↦ h.symm ▸ cos32_eq_zero⟩,
    cos_two_pi_mul_eq_iff ⟨ht.1.le, ht.2⟩
      ⟨by linarith [cos32_mem.1], by linarith [cos32_mem.2]⟩, ← jump32_def]

end ExampleP32Inv

end Papers.arxiv_2509_01015
