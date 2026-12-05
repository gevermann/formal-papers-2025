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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2509_01015.RootCounts

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ComputeDegree

/-!
# Bivariate Polynomials, Variable Switching, Reciprocity, and the Target Polynomial

This module defines the bivariate polynomial operations on canonical `MvPolynomial (Fin 2) R`
used throughout Dragan Stankov's *Approximation of the number of nonunimodular zeros of a
self-reciprocal polynomial* (`arXiv:2509.01015`):

* Variable switching `switchVars` (`P^×(x, y) = P(y, x)`, `Definition \ref{def:switch}`).
* Monomial specialization `specializePow n P` (`P(x, x^n)`), limit ratio `HasLimitRatio` and
  `limitRatio` (`LC(P)`).
* Conversion to univariate polynomials in `y` over `R[X]` (`toPolyY`, `evalX`, `discY`).
* Bivariate reciprocity `IsBivarReciprocal` and its functional equation.
* The target quartic-in-`y` polynomial `P23Inv` (`P^×_{2,3}(x, y)`, `\eqref{P23inv}`).

## Main declarations

* `switchVars`, `specializePow`, `toPolyY`, `evalX`, `discY`, `bivarExp`, `IsBivarReciprocal`.
* `HasLimitRatio`, `limitRatio`.
* `P23Inv`, `P23InvC`, `P23InvR`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 1 (lines 257–275): `HasLimitRatio`, `limitRatio`, `P23Inv`, `P23InvC`, `P23InvR`.
  * Section 2.1, `\label{def:switch}` (lines 319–323): `switchVars`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Polynomial Topology

section Bivariate

variable {R : Type*} [CommRing R]

/-- The bivariate polynomial obtained by switching variables (`Definition \ref{def:switch}`):
`P^×(x, y) := P(y, x)`. -/
noncomputable def switchVars (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P

/-- Unfolding identity for `switchVars`. -/
theorem switchVars_def (P : MvPolynomial (Fin 2) R) :
    switchVars P = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P := by
  rfl

/-- Evaluating `P^×` at `(x, y)` equals evaluating `P` at `(y, x)`. -/
@[simp]
theorem eval_switchVars (P : MvPolynomial (Fin 2) R) (x y : R) :
    MvPolynomial.eval ![x, y] (switchVars P) = MvPolynomial.eval ![y, x] P := by
  rw [switchVars, MvPolynomial.eval_rename]
  have hvec : (![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, x] := by
    ext i; fin_cases i <;> simp
  rw [hvec]

/-- `switchVars` is an involution: `(P^×)^× = P`. -/
@[simp]
theorem switchVars_switchVars (P : MvPolynomial (Fin 2) R) :
    switchVars (switchVars P) = P := by
  rw [switchVars, switchVars, MvPolynomial.rename_rename]
  have hcomp : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
    ext i; fin_cases i <;> simp
  rw [hcomp, MvPolynomial.rename_id_apply]

@[simp]
theorem switchVars_zero : switchVars (0 : MvPolynomial (Fin 2) R) = 0 := map_zero _

@[simp]
theorem switchVars_one : switchVars (1 : MvPolynomial (Fin 2) R) = 1 := map_one _

@[simp]
theorem switchVars_X_zero : switchVars (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) =
    MvPolynomial.X 1 := by
  simp [switchVars]

@[simp]
theorem switchVars_X_one : switchVars (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
    MvPolynomial.X 0 := by
  simp [switchVars]

@[simp]
theorem switchVars_C (r : R) : switchVars (MvPolynomial.C r : MvPolynomial (Fin 2) R) =
    MvPolynomial.C r := by
  simp [switchVars]

@[simp]
theorem switchVars_add (P Q : MvPolynomial (Fin 2) R) :
    switchVars (P + Q) = switchVars P + switchVars Q := map_add _ P Q

@[simp]
theorem switchVars_sub (P Q : MvPolynomial (Fin 2) R) :
    switchVars (P - Q) = switchVars P - switchVars Q := map_sub _ P Q

@[simp]
theorem switchVars_mul (P Q : MvPolynomial (Fin 2) R) :
    switchVars (P * Q) = switchVars P * switchVars Q := map_mul _ P Q

@[simp]
theorem switchVars_pow (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    switchVars (P ^ k) = switchVars P ^ k := map_pow _ P k

/-- Mapping coefficients commutes with `switchVars`. -/
theorem map_switchVars {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (switchVars P) = switchVars (MvPolynomial.map f P) := by
  simp [switchVars, MvPolynomial.map_rename]

/-- Monomial specialization `P(x, x^n) ∈ R[X]` of a bivariate polynomial `P(x, y)`. -/
noncomputable def specializePow (n : ℕ) (P : MvPolynomial (Fin 2) R) : R[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] P

/-- Unfolding identity for `specializePow`. -/
theorem specializePow_def (n : ℕ) (P : MvPolynomial (Fin 2) R) :
    specializePow n P = MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] P := by
  rfl

@[simp]
theorem specializePow_zero (n : ℕ) :
    specializePow n (0 : MvPolynomial (Fin 2) R) = 0 := map_zero _

@[simp]
theorem specializePow_one (n : ℕ) :
    specializePow n (1 : MvPolynomial (Fin 2) R) = 1 := map_one _

@[simp]
theorem specializePow_X_zero (n : ℕ) :
    specializePow n (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [specializePow]

@[simp]
theorem specializePow_X_one (n : ℕ) :
    specializePow n (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = Polynomial.X ^ n := by
  simp [specializePow]

@[simp]
theorem specializePow_C (n : ℕ) (r : R) :
    specializePow n (MvPolynomial.C r : MvPolynomial (Fin 2) R) = Polynomial.C r := by
  simp [specializePow]

@[simp]
theorem specializePow_add (n : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    specializePow n (P + Q) = specializePow n P + specializePow n Q := map_add _ P Q

@[simp]
theorem specializePow_sub (n : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    specializePow n (P - Q) = specializePow n P - specializePow n Q := map_sub _ P Q

@[simp]
theorem specializePow_mul (n : ℕ) (P Q : MvPolynomial (Fin 2) R) :
    specializePow n (P * Q) = specializePow n P * specializePow n Q := map_mul _ P Q

@[simp]
theorem specializePow_pow (n : ℕ) (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    specializePow n (P ^ k) = specializePow n P ^ k := map_pow _ P k

/-- Evaluating `P(x, x^n)` at `z` equals evaluating `P` at `(z, z^n)`. -/
@[simp]
theorem eval_specializePow (n : ℕ) (P : MvPolynomial (Fin 2) R) (z : R) :
    (specializePow n P).eval z = MvPolynomial.eval ![z, z ^ n] P := by
  rw [specializePow]
  have h : (Polynomial.evalRingHom z).comp
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] :
        MvPolynomial (Fin 2) R →ₐ[R] R[X]).toRingHom =
      MvPolynomial.eval ![z, z ^ n] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h P

/-- Mapping coefficients commutes with `specializePow`. -/
theorem map_specializePow {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (P : MvPolynomial (Fin 2) R) :
    (specializePow n P).map f = specializePow n (MvPolynomial.map f P) := by
  rw [specializePow, specializePow]
  have h : (Polynomial.mapRingHom f).comp
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] :
        MvPolynomial (Fin 2) R →ₐ[R] R[X]).toRingHom =
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] :
        MvPolynomial (Fin 2) S →ₐ[S] S[X]).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h P

/-- Views a bivariate polynomial `P(x, y) ∈ MvPolynomial (Fin 2) R` as a univariate polynomial in
`y` with coefficients in `R[X]`. -/
noncomputable def toPolyY (P : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X] P

/-- Unfolding identity for `toPolyY`. -/
theorem toPolyY_def (P : MvPolynomial (Fin 2) R) :
    toPolyY P =
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X] P := by
  rfl

@[simp]
theorem toPolyY_zero : toPolyY (0 : MvPolynomial (Fin 2) R) = 0 := map_zero _

@[simp]
theorem toPolyY_one : toPolyY (1 : MvPolynomial (Fin 2) R) = 1 := map_one _

@[simp]
theorem toPolyY_X_zero :
    toPolyY (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = Polynomial.C Polynomial.X := by
  simp [toPolyY]

@[simp]
theorem toPolyY_X_one :
    toPolyY (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [toPolyY]

@[simp]
theorem toPolyY_C (r : R) :
    toPolyY (MvPolynomial.C r : MvPolynomial (Fin 2) R) = Polynomial.C (Polynomial.C r) := by
  simp [toPolyY]

@[simp]
theorem toPolyY_add (P Q : MvPolynomial (Fin 2) R) :
    toPolyY (P + Q) = toPolyY P + toPolyY Q := map_add _ P Q

@[simp]
theorem toPolyY_sub (P Q : MvPolynomial (Fin 2) R) :
    toPolyY (P - Q) = toPolyY P - toPolyY Q := map_sub _ P Q

@[simp]
theorem toPolyY_mul (P Q : MvPolynomial (Fin 2) R) :
    toPolyY (P * Q) = toPolyY P * toPolyY Q := map_mul _ P Q

@[simp]
theorem toPolyY_pow (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    toPolyY (P ^ k) = toPolyY P ^ k := map_pow _ P k

/-- Mapping coefficients commutes with `toPolyY`. -/
theorem map_toPolyY {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (toPolyY P).map (Polynomial.mapRingHom f) = toPolyY (MvPolynomial.map f P) := by
  rw [toPolyY, toPolyY]
  have h : (Polynomial.mapRingHom (Polynomial.mapRingHom f)).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X] : MvPolynomial (Fin 2) R →+* R[X][X]) =
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X] : MvPolynomial (Fin 2) S →+* S[X][X]).comp
        (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h P

/-- Specializing the first variable `x` to `x₀ : R` yields the univariate polynomial
`y ↦ P(x₀, y) ∈ R[X]`. -/
noncomputable def evalX (P : MvPolynomial (Fin 2) R) (x₀ : R) : R[X] :=
  (toPolyY P).map (Polynomial.evalRingHom x₀)

/-- Unfolding identity for `evalX`. -/
theorem evalX_def (P : MvPolynomial (Fin 2) R) (x₀ : R) :
    evalX P x₀ = (toPolyY P).map (Polynomial.evalRingHom x₀) := by
  rfl

/-- Evaluating `evalX P x₀` at `y₀` equals `MvPolynomial.eval ![x₀, y₀] P`. -/
@[simp]
theorem eval_evalX (P : MvPolynomial (Fin 2) R) (x₀ y₀ : R) :
    (evalX P x₀).eval y₀ = MvPolynomial.eval ![x₀, y₀] P := by
  rw [evalX, toPolyY]
  have h : (Polynomial.evalRingHom y₀).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom x₀)).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
          ![Polynomial.C Polynomial.X, Polynomial.X] : MvPolynomial (Fin 2) R →+* R[X][X])) =
      MvPolynomial.eval ![x₀, y₀] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h P

/-- The discriminant `disc_y P(x, y) ∈ R[X]` of a bivariate polynomial with respect to `y`. -/
noncomputable def discY (P : MvPolynomial (Fin 2) R) : R[X] :=
  (toPolyY P).discr

/-- Unfolding identity for `discY`. -/
theorem discY_def (P : MvPolynomial (Fin 2) R) : discY P = (toPolyY P).discr := by
  rfl

/-- The monomial exponent `x^i y^j` as a `Fin 2 →₀ ℕ`. -/
noncomputable def bivarExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- Unfolding identity for `bivarExp`. -/
theorem bivarExp_def (i j : ℕ) :
    bivarExp i j = Finsupp.single 0 i + Finsupp.single 1 j := by
  rfl

@[simp]
theorem bivarExp_zero (i j : ℕ) : bivarExp i j 0 = i := by
  simp [bivarExp]

@[simp]
theorem bivarExp_one (i j : ℕ) : bivarExp i j 1 = j := by
  simp [bivarExp]

/-- A bivariate polynomial `P(x, y)` is reciprocal (self-reciprocal) if its coefficients are
palindromic with respect to its bidegree `(dx, dy) = (P.degreeOf 0, P.degreeOf 1)`:
`coeff (i, j) = coeff (dx - i, dy - j)` for all `i ≤ dx, j ≤ dy`. -/
def IsBivarReciprocal (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ i ≤ P.degreeOf 0, ∀ j ≤ P.degreeOf 1,
    P.coeff (bivarExp i j) = P.coeff (bivarExp (P.degreeOf 0 - i) (P.degreeOf 1 - j))

/-- Unfolding characterization of `IsBivarReciprocal`. -/
theorem isBivarReciprocal_iff (P : MvPolynomial (Fin 2) R) :
    IsBivarReciprocal P ↔
      ∀ i ≤ P.degreeOf 0, ∀ j ≤ P.degreeOf 1,
        P.coeff (bivarExp i j) = P.coeff (bivarExp (P.degreeOf 0 - i) (P.degreeOf 1 - j)) :=
  Iff.rfl

/-- Helper: every monomial exponent `α : Fin 2 →₀ ℕ` equals `bivarExp (α 0) (α 1)`. -/
private lemma bivarExp_eta (α : Fin 2 →₀ ℕ) : bivarExp (α 0) (α 1) = α := by
  ext k; fin_cases k <;> simp [bivarExp]

/-- Over any field `K`, a reciprocal bivariate polynomial satisfies the functional equation
`P(x, y) = x^dx * y^dy * P(x⁻¹, y⁻¹)` for all nonzero `x, y : K`. -/
theorem IsBivarReciprocal.eval_inv_eq {K : Type*} [Field K] {P : MvPolynomial (Fin 2) K}
    (hP : IsBivarReciprocal P) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ P.degreeOf 0 * y ^ P.degreeOf 1 * MvPolynomial.eval ![x⁻¹, y⁻¹] P =
      MvPolynomial.eval ![x, y] P := by
  classical
  set dx := P.degreeOf 0
  set dy := P.degreeOf 1
  have hsum : ∀ u v : K, MvPolynomial.eval ![u, v] P =
      ∑ i ∈ Finset.range (dx + 1), ∑ j ∈ Finset.range (dy + 1),
        P.coeff (bivarExp i j) * u ^ i * v ^ j := by
    intro u v
    rw [MvPolynomial.eval_eq']
    have hsub : P.support ⊆
        (Finset.range (dx + 1) ×ˢ Finset.range (dy + 1)).image (fun p ↦ bivarExp p.1 p.2) := by
      intro α hα
      refine Finset.mem_image.mpr ⟨(α 0, α 1), Finset.mem_product.mpr ⟨?_, ?_⟩, bivarExp_eta α⟩
      · exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (MvPolynomial.le_degreeOf_of_mem_support 0 hα))
      · exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (MvPolynomial.le_degreeOf_of_mem_support 1 hα))
    rw [Finset.sum_subset hsub (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    rw [Finset.sum_image (fun p _ q _ hpq ↦ by
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq
      simp only [bivarExp_zero, bivarExp_one] at h0 h1
      exact Prod.ext h0 h1)]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : (∏ k : Fin 2, (![u, v] k) ^ bivarExp i j k) = u ^ i * v ^ j := by
      rw [Fin.prod_univ_two]; simp
    rw [hprod, mul_assoc]
  rw [hsum x⁻¹ y⁻¹, hsum x y, Finset.mul_sum]
  calc ∑ i ∈ Finset.range (dx + 1),
        x ^ dx * y ^ dy * ∑ j ∈ Finset.range (dy + 1),
          P.coeff (bivarExp i j) * (x⁻¹) ^ i * (y⁻¹) ^ j
      = ∑ i ∈ Finset.range (dx + 1), ∑ j ∈ Finset.range (dy + 1),
          P.coeff (bivarExp (dx - i) (dy - j)) * x ^ (dx - i) * y ^ (dy - j) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hi' : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : j ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hP i hi' j hj']
        have hxpow : x ^ dx * (x⁻¹) ^ i = x ^ (dx - i) := by
          rw [inv_pow]
          conv_lhs => rw [← Nat.sub_add_cancel hi', pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hx), mul_one]
        have hypow : y ^ dy * (y⁻¹) ^ j = y ^ (dy - j) := by
          rw [inv_pow]
          conv_lhs => rw [← Nat.sub_add_cancel hj', pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hy), mul_one]
        calc x ^ dx * y ^ dy *
              (P.coeff (bivarExp (dx - i) (dy - j)) * (x⁻¹) ^ i * (y⁻¹) ^ j)
            = P.coeff (bivarExp (dx - i) (dy - j)) * (x ^ dx * (x⁻¹) ^ i) *
                (y ^ dy * (y⁻¹) ^ j) := by ring
          _ = P.coeff (bivarExp (dx - i) (dy - j)) * x ^ (dx - i) * y ^ (dy - j) := by
              rw [hxpow, hypow]
    _ = ∑ i ∈ Finset.range (dx + 1), ∑ j ∈ Finset.range (dy + 1),
          P.coeff (bivarExp i j) * x ^ i * y ^ j := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hi' : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : j ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [Nat.sub_sub_self hi', Nat.sub_sub_self hj']

/-- Switching variables preserves bivariate reciprocity. -/
theorem isBivarReciprocal_switchVars {P : MvPolynomial (Fin 2) R} (hP : IsBivarReciprocal P) :
    IsBivarReciprocal (switchVars P) := by
  have hd0 : (switchVars P).degreeOf 0 = P.degreeOf 1 := by
    have h := MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1 (p := P)
    simpa [switchVars] using h
  have hd1 : (switchVars P).degreeOf 1 = P.degreeOf 0 := by
    have h := MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 0 (p := P)
    simpa [switchVars] using h
  have hcoeff : ∀ a b : ℕ, (switchVars P).coeff (bivarExp a b) = P.coeff (bivarExp b a) := by
    intro a b
    have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (bivarExp b a) = bivarExp a b := by
      simp [bivarExp, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]
    rw [← hmap, switchVars,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]
  rw [isBivarReciprocal_iff, hd0, hd1]
  intro i hi j hj
  rw [hcoeff, hcoeff]
  exact hP j hj i hi

/-- The limit ratio predicate: `HasLimitRatio P L` means `lim_{n → ∞} C(P(x, x^n)) = L`. -/
def HasLimitRatio (P : MvPolynomial (Fin 2) ℂ) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ nonunimodularRatio (specializePow n P)) atTop (𝓝 L)

/-- Unfolding equivalence for `HasLimitRatio`. -/
theorem hasLimitRatio_iff (P : MvPolynomial (Fin 2) ℂ) (L : ℝ) :
    HasLimitRatio P L ↔
      Tendsto (fun n : ℕ ↦ nonunimodularRatio (specializePow n P)) atTop (𝓝 L) :=
  Iff.rfl

/-- The limit ratio `LC(P) = lim_{n → ∞} C(P(x, x^n))` when it exists. -/
noncomputable def limitRatio (P : MvPolynomial (Fin 2) ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ nonunimodularRatio (specializePow n P))

/-- Whenever `HasLimitRatio P L`, we have `limitRatio P = L`. -/
theorem HasLimitRatio.limitRatio_eq {P : MvPolynomial (Fin 2) ℂ} {L : ℝ}
    (h : HasLimitRatio P L) : limitRatio P = L :=
  h.limUnder_eq

end Bivariate

section TargetPoly

/-- The target polynomial `P^×_{2,3}(x, y) = 1 + y + xy + xy^2 + xy^3 + x^2y^3 + x^2y^4` over `ℤ`
from `\eqref{P23inv}` of `arXiv:2509.01015`. -/
noncomputable def P23Inv : MvPolynomial (Fin 2) ℤ :=
  1 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4

/-- `P^×_{2,3}(x, y)` with complex coefficients. -/
noncomputable def P23InvC : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) P23Inv

/-- `P^×_{2,3}(x, y)` with real coefficients. -/
noncomputable def P23InvR : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) P23Inv

/-- Unfolding identity for `P23Inv`. -/
theorem P23Inv_def :
    P23Inv = 1 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 := by
  rfl

/-- Unfolding identity for `P23InvC`. -/
theorem P23InvC_def : P23InvC = MvPolynomial.map (Int.castRingHom ℂ) P23Inv := by
  rfl

/-- Unfolding identity for `P23InvR`. -/
theorem P23InvR_def : P23InvR = MvPolynomial.map (Int.castRingHom ℝ) P23Inv := by
  rfl

/-- Evaluation formula for `P23InvC`. -/
@[simp]
theorem eval_P23InvC (x y : ℂ) :
    MvPolynomial.eval ![x, y] P23InvC =
      1 + y + x * y + x * y ^ 2 + x * y ^ 3 + x ^ 2 * y ^ 3 + x ^ 2 * y ^ 4 := by
  simp [P23InvC, P23Inv]

/-- Explicit univariate specialization `P^×_{2,3}(x, x^n)` over `ℤ`. -/
theorem specializePow_P23Inv (n : ℕ) :
    specializePow n P23Inv =
      1 + X ^ n + X ^ (n + 1) + X ^ (2 * n + 1) + X ^ (3 * n + 1) +
        X ^ (3 * n + 2) + X ^ (4 * n + 2) := by
  simp only [P23Inv, specializePow_add, specializePow_mul, specializePow_pow,
    specializePow_X_zero, specializePow_X_one, specializePow_one]
  ring

/-- Explicit univariate specialization `P^×_{2,3}(x, x^n)` over `ℂ`. -/
theorem specializePow_P23InvC (n : ℕ) :
    specializePow n P23InvC =
      1 + X ^ n + X ^ (n + 1) + X ^ (2 * n + 1) + X ^ (3 * n + 1) +
        X ^ (3 * n + 2) + X ^ (4 * n + 2) := by
  rw [P23InvC, ← map_specializePow, specializePow_P23Inv]
  simp

/-- For every `n ≥ 1`, `P^×_{2,3}(x, x^n)` has degree `4 * n + 2` over `ℂ`. -/
theorem natDegree_specializePow_P23InvC {n : ℕ} (hn : 1 ≤ n) :
    (specializePow n P23InvC).natDegree = 4 * n + 2 := by
  rw [specializePow_P23InvC]
  compute_degree! <;> omega

/-- For every `n ≥ 1`, `P^×_{2,3}(x, x^n)` is monic over `ℂ`. -/
theorem monic_specializePow_P23InvC {n : ℕ} (hn : 1 ≤ n) :
    (specializePow n P23InvC).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_specializePow_P23InvC hn,
    specializePow_P23InvC]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h1 : 4 * n + 2 ≠ n := by omega
  have h2 : 4 * n + 2 ≠ n + 1 := by omega
  have h3 : 4 * n + 2 ≠ 2 * n + 1 := by omega
  have h4 : 4 * n + 2 ≠ 3 * n + 1 := by omega
  have hn0 : n ≠ 0 := by omega
  simp [h1, h2, h3, h4, hn0]

/-- For every `n ≥ 1`, `P^×_{2,3}(x, x^n)` is nonzero over `ℂ`. -/
theorem specializePow_P23InvC_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    specializePow n P23InvC ≠ 0 :=
  (monic_specializePow_P23InvC hn).ne_zero

/-- For every `n ≥ 1`, `P^×_{2,3}(x, x^n)` is self-reciprocal over `ℂ`. -/
theorem isSelfReciprocal_specializePow_P23InvC {n : ℕ} (hn : 1 ≤ n) :
    (specializePow n P23InvC).IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff_coeff, natDegree_specializePow_P23InvC hn]
  intro k hk
  rw [specializePow_P23InvC]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h0 : (k = 0 ↔ 4 * n + 2 - k = 4 * n + 2) := by omega
  have h1 : (k = n ↔ 4 * n + 2 - k = 3 * n + 2) := by omega
  have h2 : (k = n + 1 ↔ 4 * n + 2 - k = 3 * n + 1) := by omega
  have h3 : (k = 2 * n + 1 ↔ 4 * n + 2 - k = 2 * n + 1) := by omega
  have h4 : (k = 3 * n + 1 ↔ 4 * n + 2 - k = n + 1) := by omega
  have h5 : (k = 3 * n + 2 ↔ 4 * n + 2 - k = n) := by omega
  have h6 : (k = 4 * n + 2 ↔ 4 * n + 2 - k = 0) := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6]
  ring

/-- `P23Inv` written as a univariate polynomial in `y` with coefficients in `ℤ[X]`. -/
theorem toPolyY_P23Inv :
    toPolyY P23Inv =
      C (X ^ 2) * X ^ 4 + C (X ^ 2 + X) * X ^ 3 + C X * X ^ 2 + C (X + 1) * X + 1 := by
  simp only [P23Inv, toPolyY_add, toPolyY_mul, toPolyY_pow, toPolyY_X_zero, toPolyY_X_one,
    toPolyY_one, map_pow, map_add, map_one]
  ring

/-- `P23InvR` is a reciprocal bivariate polynomial over `ℝ`. -/
theorem isBivarReciprocal_P23InvR : IsBivarReciprocal P23InvR := by
  have hcoeff : ∀ i j : ℕ, P23InvR.coeff (bivarExp i j) =
      (if i = 0 ∧ j = 0 then 1 else 0) + (if i = 0 ∧ j = 1 then 1 else 0) +
      (if i = 1 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 2 then 1 else 0) +
      (if i = 1 ∧ j = 3 then 1 else 0) + (if i = 2 ∧ j = 3 then 1 else 0) +
      (if i = 2 ∧ j = 4 then 1 else 0) := by
    intro i j
    have hmon : ∀ a b : ℕ,
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
          MvPolynomial.monomial (bivarExp a b) 1 := by
      intro a b
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, bivarExp]
    have heq : P23InvR =
        MvPolynomial.monomial (bivarExp 0 0) 1 + MvPolynomial.monomial (bivarExp 0 1) 1 +
        MvPolynomial.monomial (bivarExp 1 1) 1 + MvPolynomial.monomial (bivarExp 1 2) 1 +
        MvPolynomial.monomial (bivarExp 1 3) 1 + MvPolynomial.monomial (bivarExp 2 3) 1 +
        MvPolynomial.monomial (bivarExp 2 4) 1 := by
      simp only [P23InvR, P23Inv, map_add, map_mul, map_pow, map_one, MvPolynomial.map_X]
      simp only [← hmon]
      ring
    rw [heq]
    have hadd : ∀ p q : MvPolynomial (Fin 2) ℝ,
        (p + q).coeff (bivarExp i j) = p.coeff (bivarExp i j) + q.coeff (bivarExp i j) := by
      intro p q
      exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) (bivarExp i j)
    simp only [hadd, MvPolynomial.coeff_monomial]
    have hiff : ∀ a b : ℕ, (bivarExp a b = bivarExp i j) ↔ (i = a ∧ j = b) := by
      intro a b
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [bivarExp_zero, bivarExp_one] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    simp only [hiff]
  have hd0 : P23InvR.degreeOf 0 = 2 := by
    apply le_antisymm
    · rw [MvPolynomial.degreeOf_le_iff]
      intro α hα
      rw [← bivarExp_eta α, MvPolynomial.mem_support_iff, hcoeff] at hα
      by_contra hlt
      push Not at hlt
      have : α 0 ≠ 0 ∧ α 0 ≠ 1 ∧ α 0 ≠ 2 := by omega
      simp [this.1, this.2.1, this.2.2] at hα
    · have hmem : bivarExp 2 4 ∈ P23InvR.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]; norm_num
      simpa using MvPolynomial.le_degreeOf_of_mem_support 0 hmem
  have hd1 : P23InvR.degreeOf 1 = 4 := by
    apply le_antisymm
    · rw [MvPolynomial.degreeOf_le_iff]
      intro α hα
      rw [← bivarExp_eta α, MvPolynomial.mem_support_iff, hcoeff] at hα
      by_contra hlt
      push Not at hlt
      have : α 1 ≠ 0 ∧ α 1 ≠ 1 ∧ α 1 ≠ 2 ∧ α 1 ≠ 3 ∧ α 1 ≠ 4 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2] at hα
    · have hmem : bivarExp 2 4 ∈ P23InvR.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]; norm_num
      simpa using MvPolynomial.le_degreeOf_of_mem_support 1 hmem
  rw [isBivarReciprocal_iff, hd0, hd1]
  intro i hi j hj
  rw [hcoeff i j, hcoeff (2 - i) (4 - j)]
  have h1 : (i = 0 ∧ j = 0) ↔ (2 - i = 2 ∧ 4 - j = 4) := by omega
  have h2 : (i = 0 ∧ j = 1) ↔ (2 - i = 2 ∧ 4 - j = 3) := by omega
  have h3 : (i = 1 ∧ j = 1) ↔ (2 - i = 1 ∧ 4 - j = 3) := by omega
  have h4 : (i = 1 ∧ j = 2) ↔ (2 - i = 1 ∧ 4 - j = 2) := by omega
  have h5 : (i = 1 ∧ j = 3) ↔ (2 - i = 1 ∧ 4 - j = 1) := by omega
  have h6 : (i = 2 ∧ j = 3) ↔ (2 - i = 0 ∧ 4 - j = 1) := by omega
  have h7 : (i = 2 ∧ j = 4) ↔ (2 - i = 0 ∧ 4 - j = 0) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7]
  ring

end TargetPoly

end Papers.arxiv_2509_01015
