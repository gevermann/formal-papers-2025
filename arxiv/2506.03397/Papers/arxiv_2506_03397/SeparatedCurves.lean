module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental
import Mathlib.Algebra.CharP.Lemmas

/-!
# Plane Curves Given by Separated Polynomials

This module formalizes Section 2.1 of V. Nourozi, *"Reinforcement Learning Enhanced Greedy
Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$"* (`arXiv:2506.03397v1`), covering
plane curves defined by separated polynomials $A(Y) = B(X)$ over an algebraically closed field $K$
of prime characteristic $p$ under standard Lean axioms. Section 2.2 (Algebraic Geometry codes and
Hermitian self-orthogonality) lives in `Papers.«arxiv-2506.03397».AlgebraicGeometryCodes`.

## Main declarations

- `additivePolyOfCoeffs`: $A(Y) = \sum_{j=0}^n a_j Y^{p^j} \in K[Y]$, with evaluation additivity,
  characteristic-$p$ derivative $A'(Y) = a_0$, degree $p^n$, and leading coefficient $a_n$.
- `IsSeparatedPolynomialCurve`: predicate for separated polynomial plane curves $A(Y) = B(X)$,
  with `separable_A`, `map`, `no_affine_singular_point`, `exists_unique_projective_infinity_line`,
  and `projective_nonsingular_of_natAbs_sub`.
- `finrank_ratFunc_of_aeval_additivePolynomial_eq_polynomial`,
  `irreducible_additivePolynomial_sub_polynomial`,
  `isIntegrallyClosedIn_of_aeval_additivePolynomial_eq_polynomial`,
  `two_mul_genus_of_aeval_additivePolynomial_eq_polynomial`,
  `genus_of_aeval_additivePolynomial_eq_polynomial`: extension degree, irreducibility, exact
  constants, and genus $g = \frac{(|V| - 1)(m - 1)}{2}$ for $a_V(y) = B(x)$.
- `IsSeparatedPolynomialCurve.rootAddSubgroup`, `ratFuncRootAddSubgroup`, `card_rootAddSubgroup`,
  `map_A_eq_C_leadingCoeff_mul_additivePolynomial`, `irreducible_over_ratFunc`,
  `irreducible_over_polynomial`, `finrank_ratFunc`, `isIntegrallyClosedIn`, `two_mul_genus_eq`,
  `genus_eq`, `exists_functionField_with_genus`: direct irreducibility of $A(Y) - B(X)$ over $K(X)$
  and in $K[X][Y]$ and genus $g = \frac{(p^n - 1)(m - 1)}{2}$ for
  `IsSeparatedPolynomialCurve K p n m A B` over algebraically closed $K$ of characteristic $p$.
- `IsSeparatedPlaneCoordinates`: function-field coordinates $y^q + y = x^m$, existence, degree $q$,
  irreducibility of $Y^q + Y - x^m$, exact constants, and genus $g = \frac{(q - 1)(m - 1)}{2}$
  (and $g = \frac{(q - 1)(q - 2)}{2}$ when $q - m = 1$).

## Source correspondence

- `new.tex` (`\label{sec:prelim}`, Section 2.1, lines 96–128):
  - Conditions (1)–(5) (lines 97–108): `additivePolyOfCoeffs`, `IsSeparatedPolynomialCurve`.
  - `\label{lemma:basicSeparated}` (Lemma 2.1(i)–(iii), lines 115–128): `separable_A`,
    `no_affine_singular_point`, `exists_unique_projective_infinity_line`,
    `projective_nonsingular_of_natAbs_sub`, `irreducible_over_ratFunc`,
    `irreducible_over_polynomial`, `two_mul_genus_eq`, `genus_eq`,
    `exists_functionField_with_genus`, `irreducible_additivePolynomial_sub_polynomial`,
    `genus_of_aeval_additivePolynomial_eq_polynomial`, `IsSeparatedPlaneCoordinates.genus_eq`,
    `IsSeparatedPlaneCoordinates.genus_eq_of_sub_eq_one`.

-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2506_03397

/-! ### Section 2.1: Additive polynomials and plane curves given by separated polynomials -/

section AdditivePolynomials

/-- The additive polynomial $A(Y) = \sum_{j=0}^n a_j Y^{p^j} \in K[Y]$. -/
noncomputable def additivePolyOfCoeffs (K : Type*) [Semiring K] (p n : ℕ) (a : ℕ → K) : K[X] :=
  ∑ j ∈ Finset.range (n + 1), C (a j) * X ^ (p ^ j)

/-- Definitional expansion of `additivePolyOfCoeffs`. -/
theorem additivePolyOfCoeffs_def (K : Type*) [Semiring K] (p n : ℕ) (a : ℕ → K) :
    additivePolyOfCoeffs K p n a = ∑ j ∈ Finset.range (n + 1), C (a j) * X ^ (p ^ j) := (rfl)

variable {K : Type*} [CommRing K]

/-- Evaluating `additivePolyOfCoeffs K p n a` at $y \in K$ yields $\sum_{j=0}^n a_j y^{p^j}$. -/
theorem eval_additivePolyOfCoeffs (p n : ℕ) (a : ℕ → K) (y : K) :
    (additivePolyOfCoeffs K p n a).eval y = ∑ j ∈ Finset.range (n + 1), a j * y ^ (p ^ j) := by
  rw [additivePolyOfCoeffs_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Every additive polynomial $A(Y) = \sum_{j=0}^n a_j Y^{p^j}$ with $p \ge 1$ vanishes at $0$. -/
@[simp, grind =]
theorem eval_additivePolyOfCoeffs_zero {p : ℕ} (hp : 0 < p) (n : ℕ) (a : ℕ → K) :
    (additivePolyOfCoeffs K p n a).eval 0 = 0 := by
  rw [eval_additivePolyOfCoeffs]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [zero_pow (Nat.pos_of_ne_zero (pow_ne_zero j hp.ne')).ne', mul_zero]

/-- In prime characteristic $p$, evaluation of `additivePolyOfCoeffs K p n a` is additive. -/
theorem eval_additivePolyOfCoeffs_add (p n : ℕ) [Fact p.Prime] [CharP K p]
    (a : ℕ → K) (y₁ y₂ : K) :
    (additivePolyOfCoeffs K p n a).eval (y₁ + y₂) =
      (additivePolyOfCoeffs K p n a).eval y₁ + (additivePolyOfCoeffs K p n a).eval y₂ := by
  simp only [eval_additivePolyOfCoeffs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_pow_char_pow, mul_add]

/-- In characteristic $p$, the formal derivative of $A(Y) = \sum_{j=0}^n a_j Y^{p^j}$ is $a_0$. -/
@[simp, grind =]
theorem derivative_additivePolyOfCoeffs (p n : ℕ) [CharP K p] (a : ℕ → K) :
    Polynomial.derivative (additivePolyOfCoeffs K p n a) = C (a 0) := by
  rw [additivePolyOfCoeffs_def, map_sum, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range n,
      Polynomial.derivative (C (a (k + 1)) * X ^ (p ^ (k + 1))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hp0 : ((p ^ (k + 1) : ℕ) : K) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero k)]
      rw [derivative_C_mul_X_pow]; simp [hp0]
  rw [htail, zero_add, pow_zero, pow_one, derivative_C_mul_X]

/-- Evaluating the formal derivative of $A(Y)$ at $y \in K$ in characteristic $p$ yields $a_0$. -/
theorem eval_derivative_additivePolyOfCoeffs (p n : ℕ) [CharP K p] (a : ℕ → K) (y : K) :
    (Polynomial.derivative (additivePolyOfCoeffs K p n a)).eval y = a 0 := by
  rw [derivative_additivePolyOfCoeffs, eval_C]

/-- For $p > 1$, the coefficient of $Y^{p^n}$ in $\sum_{j=0}^n a_j Y^{p^j}$ is $a_n$. -/
theorem coeff_additivePolyOfCoeffs_pow_self {p : ℕ} (hp : 1 < p) (n : ℕ) (a : ℕ → K) :
    (additivePolyOfCoeffs K p n a).coeff (p ^ n) = a n := by
  rw [additivePolyOfCoeffs_def, finsetSum_coeff, Finset.sum_range_succ]
  have hinit : ∑ x ∈ Finset.range n, (C (a x) * X ^ (p ^ x)).coeff (p ^ n) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_C_mul, coeff_X_pow,
        ite_eq_right (Nat.pow_lt_pow_right hp (Finset.mem_range.mp hj)).ne', mul_zero]
  rw [hinit, zero_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]

private theorem coeff_additivePolyOfCoeffs_eq_zero_of_lt {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (a : ℕ → K) {k : ℕ} (hk : p ^ n < k) :
    (additivePolyOfCoeffs K p n a).coeff k = 0 := by
  rw [additivePolyOfCoeffs_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hle : p ^ j ≤ p ^ n := Nat.pow_le_pow_right hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $p > 1$ and $a_n \neq 0$, $A(Y) = \sum_{j=0}^n a_j Y^{p^j}$ has degree $p^n$. -/
@[simp, grind =]
theorem natDegree_additivePolyOfCoeffs {p : ℕ} (hp : 1 < p) (n : ℕ) {a : ℕ → K} (han : a n ≠ 0) :
    (additivePolyOfCoeffs K p n a).natDegree = p ^ n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
      coeff_additivePolyOfCoeffs_eq_zero_of_lt (by omega) n a hk)
    (by rwa [coeff_additivePolyOfCoeffs_pow_self hp n a])

/-- For $p > 1$ and $a_n \neq 0$, the leading coefficient of $A(Y)$ is $a_n$. -/
@[simp, grind =]
theorem leadingCoeff_additivePolyOfCoeffs {p : ℕ} (hp : 1 < p) (n : ℕ) {a : ℕ → K}
    (han : a n ≠ 0) : (additivePolyOfCoeffs K p n a).leadingCoeff = a n := by
  rw [leadingCoeff, natDegree_additivePolyOfCoeffs hp n han,
    coeff_additivePolyOfCoeffs_pow_self hp n a]

end AdditivePolynomials

/-! ### Defining conditions for plane curves given by separated polynomials -/

section SeparatedCurveConditions

/-- A plane curve $\mathcal{X} : A(Y) = B(X)$ over a field $K$ is given by **separated
polynomials** with characteristic parameter $p$, additive exponent $n$, and degree $m$ if
$\max(p^n, m) \ge 4$, $A(Y) = \sum_{j=0}^n a_j Y^{p^j}$ with $a_0 \neq 0$ and $a_n \neq 0$,
$\deg(B) = m$ with $b_m \neq 0$, $p \nmid m$, $n \ge 1$, and $m \ge 2$. -/
structure IsSeparatedPolynomialCurve (K : Type*) [Field K] (p n m : ℕ) (A B : K[X]) : Prop where
  /-- The curve degree $\deg(\mathcal{X}) = \max(p^n, m)$ is at least $4$. -/
  four_le_max_deg : 4 ≤ max (p ^ n) m
  /-- $A(Y) = \sum_{j=0}^n a_j Y^{p^j}$ with $a_0 \neq 0$ and $a_n \neq 0$. -/
  exists_additive_coeffs : ∃ a : ℕ → K, A = additivePolyOfCoeffs K p n a ∧ a 0 ≠ 0 ∧ a n ≠ 0
  /-- $\deg(B) = m$. -/
  natDegree_B : B.natDegree = m
  /-- The leading coefficient $b_m$ of $B$ is non-zero. -/
  leadingCoeff_B_ne_zero : B.leadingCoeff ≠ 0
  /-- $m \not\equiv 0 \pmod p$. -/
  not_dvd_m : ¬ (p ∣ m)
  /-- $n \ge 1$. -/
  one_le_n : 1 ≤ n
  /-- $m \ge 2$. -/
  two_le_m : 2 ≤ m

namespace IsSeparatedPolynomialCurve
variable {K : Type*} [Field K] {p n m : ℕ} {A B : K[X]}
variable (h : IsSeparatedPolynomialCurve K p n m A B)
include h

/-- In a separated polynomial curve with $p > 1$, the polynomial $A(Y)$ has degree $p^n$. -/
theorem natDegree_A (hp : 1 < p) : A.natDegree = p ^ n := by
  obtain ⟨a, rfl, -, han⟩ := h.exists_additive_coeffs
  exact natDegree_additivePolyOfCoeffs hp n han

/-- In a separated polynomial curve with $p > 1$, the leading coefficient of $A(Y)$ is non-zero. -/
theorem leadingCoeff_A_ne_zero (hp : 1 < p) : A.leadingCoeff ≠ 0 := by
  obtain ⟨a, rfl, -, han⟩ := h.exists_additive_coeffs
  rwa [leadingCoeff_additivePolyOfCoeffs hp n han]

/-- The polynomial $A(Y)$ of a separated curve is non-zero when $p > 1$. -/
theorem A_ne_zero (hp : 1 < p) : A ≠ 0 := leadingCoeff_ne_zero.mp (h.leadingCoeff_A_ne_zero hp)

/-- The polynomial $B(X)$ of a separated curve is non-zero. -/
theorem B_ne_zero : B ≠ 0 := leadingCoeff_ne_zero.mp h.leadingCoeff_B_ne_zero

/-- When $p$ is prime, $\gcd(p^n, m) = 1$ since $p \nmid m$. -/
theorem coprime_pow_m (hp : p.Prime) : Nat.Coprime (p ^ n) m :=
  (hp.coprime_iff_not_dvd.mpr h.not_dvd_m).pow_left n

/-- Because $n \ge 1$ and $p \nmid m$, $p^n \neq m$. -/
theorem pow_ne_m : p ^ n ≠ m := fun heq ↦
  h.not_dvd_m (heq ▸ dvd_pow_self p (Nat.ne_of_gt h.one_le_n))

/-- In characteristic $p$, the formal derivative $A'(Y)$ is a non-zero constant polynomial. -/
theorem derivative_A_ne_zero [CharP K p] : Polynomial.derivative A ≠ 0 := by
  obtain ⟨a, rfl, ha0, -⟩ := h.exists_additive_coeffs
  rw [derivative_additivePolyOfCoeffs]; exact C_ne_zero.mpr ha0

/-- In characteristic $p$, $A'(y)$ evaluates to a non-zero constant at every $y \in K$. -/
theorem eval_derivative_A_ne_zero [CharP K p] (y : K) : (Polynomial.derivative A).eval y ≠ 0 := by
  obtain ⟨a, rfl, ha0, -⟩ := h.exists_additive_coeffs
  rwa [eval_derivative_additivePolyOfCoeffs]

/-- In characteristic $p$, $A(Y)$ is separable since $A'(Y) = a_0 \neq 0$ is a unit constant. -/
theorem separable_A [CharP K p] : A.Separable := by
  obtain ⟨a, rfl, ha0, -⟩ := h.exists_additive_coeffs
  rw [separable_def, derivative_additivePolyOfCoeffs]
  exact ⟨0, C (a 0)⁻¹, by simp [← C_mul, ha0]⟩

/-- In prime characteristic $p$, $A(0) = 0$. -/
theorem eval_A_zero [Fact p.Prime] : A.eval 0 = 0 := by
  obtain ⟨a, rfl, -, -⟩ := h.exists_additive_coeffs
  exact eval_additivePolyOfCoeffs_zero (Fact.out : p.Prime).pos n a

/-- In prime characteristic $p$, $A(y_1 + y_2) = A(y_1) + A(y_2)$ for all $y_1, y_2 \in K$. -/
theorem eval_A_add [Fact p.Prime] [CharP K p] (y₁ y₂ : K) :
    A.eval (y₁ + y₂) = A.eval y₁ + A.eval y₂ := by
  obtain ⟨a, rfl, -, -⟩ := h.exists_additive_coeffs
  exact eval_additivePolyOfCoeffs_add p n a y₁ y₂

/-- In prime characteristic $p$, $A(-y) = -A(y)$ for all $y \in K$. -/
theorem eval_A_neg [Fact p.Prime] [CharP K p] (y : K) : A.eval (-y) = -A.eval y :=
  eq_neg_of_add_eq_zero_right (by rw [← h.eval_A_add, add_neg_cancel, h.eval_A_zero])

/-- Base-changing $A(Y) = B(X)$ along any field homomorphism $\varphi : K \to+* L$ preserves
`IsSeparatedPolynomialCurve`. -/
theorem map {L : Type*} [Field L] (φ : K →+* L) :
    IsSeparatedPolynomialCurve L p n m (A.map φ) (B.map φ) where
  four_le_max_deg := h.four_le_max_deg
  exists_additive_coeffs := by
    obtain ⟨a, rfl, ha0, han⟩ := h.exists_additive_coeffs
    exact ⟨fun j ↦ φ (a j), by simp [additivePolyOfCoeffs_def, Polynomial.map_sum],
      (map_ne_zero φ).mpr ha0, (map_ne_zero φ).mpr han⟩
  natDegree_B := (B.natDegree_map_eq_of_injective φ.injective).trans h.natDegree_B
  leadingCoeff_B_ne_zero := by
    rw [leadingCoeff_map_of_injective φ.injective]
    exact (map_ne_zero φ).mpr h.leadingCoeff_B_ne_zero
  not_dvd_m := h.not_dvd_m
  one_le_n := h.one_le_n
  two_le_m := h.two_le_m

end IsSeparatedPolynomialCurve
end SeparatedCurveConditions

/-! ### Affine smoothness, projective closure, and projective non-singularity -/

section ProjectiveAndAffineGeometry
variable {K : Type*} [Field K]

/-- The affine defining polynomial evaluation $F_{\mathrm{aff}}(x, y) = A(y) - B(x)$. -/
def separatedAffineEval (A B : K[X]) (x y : K) : K := A.eval y - B.eval x

/-- Definitional expansion of `separatedAffineEval`. -/
theorem separatedAffineEval_def (A B : K[X]) (x y : K) :
    separatedAffineEval A B x y = A.eval y - B.eval x := (rfl)

/-- Zero locus characterization: $(x, y) \in K^2$ lies on $A(y) - B(x) = 0$ iff $A(y) = B(x)$. -/
@[simp, grind =]
theorem separatedAffineEval_eq_zero_iff (A B : K[X]) (x y : K) :
    separatedAffineEval A B x y = 0 ↔ A.eval y = B.eval x := sub_eq_zero

/-- Formal partial derivative $\partial_X (A(Y) - B(X))(x, y) = -B'(x)$. -/
noncomputable def separatedAffinePartialX (B : K[X]) (x : K) : K :=
  -(Polynomial.derivative B).eval x

/-- Formal partial derivative $\partial_Y (A(Y) - B(X))(x, y) = A'(y)$. -/
noncomputable def separatedAffinePartialY (A : K[X]) (y : K) : K :=
  (Polynomial.derivative A).eval y

/-- **Affine smoothness of separated polynomial curves**: in characteristic $p$,
$\partial_Y (A(Y) - B(X)) \neq 0$ everywhere on $K^2$, so $A(y) = B(x)$ has no affine singular
points. -/
theorem IsSeparatedPolynomialCurve.no_affine_singular_point {p n m : ℕ} {A B : K[X]}
    [CharP K p] (h : IsSeparatedPolynomialCurve K p n m A B) (x y : K) :
    ¬ (separatedAffineEval A B x y = 0 ∧
        separatedAffinePartialX B x = 0 ∧
        separatedAffinePartialY A y = 0) :=
  fun ⟨_, _, hY⟩ ↦ by rw [separatedAffinePartialY] at hY; exact h.eval_derivative_A_ne_zero y hY

/-- Degree-$d$ homogenization $P_{\hom, d}(t, z) = \sum_{i=0}^d P_i t^i z^{d-i}$. -/
def homogenizePoly (d : ℕ) (P : K[X]) (t z : K) : K :=
  ∑ i ∈ Finset.range (d + 1), P.coeff i * t ^ i * z ^ (d - i)

/-- Definitional expansion of `homogenizePoly`. -/
theorem homogenizePoly_def (d : ℕ) (P : K[X]) (t z : K) :
    homogenizePoly d P t z = ∑ i ∈ Finset.range (d + 1), P.coeff i * t ^ i * z ^ (d - i) := (rfl)

/-- De-homogenizing `homogenizePoly d P t 1` at $z = 1$ recovers `P.eval t` when $\deg P \le d$. -/
@[simp, grind =]
theorem homogenizePoly_one {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d) (t : K) :
    homogenizePoly d P t 1 = P.eval t := by
  rw [homogenizePoly_def, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]

/-- `homogenizePoly d P` is homogeneous of degree $d$. -/
theorem homogenizePoly_smul (d : ℕ) (P : K[X]) (c t z : K) :
    homogenizePoly d P (c * t) (c * z) = c ^ d * homogenizePoly d P t z := by
  rw [homogenizePoly_def, homogenizePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  calc P.coeff i * (c ^ i * t ^ i) * (c ^ (d - i) * z ^ (d - i))
      = (c ^ i * c ^ (d - i)) * (P.coeff i * t ^ i * z ^ (d - i)) := by ring
    _ = c ^ d * (P.coeff i * t ^ i * z ^ (d - i)) := by rw [← pow_add, Nat.add_sub_of_le hle]

/-- Evaluating `homogenizePoly d P t 0` at $z = 0$ yields `P.coeff d * t ^ d`. -/
@[simp, grind =]
theorem homogenizePoly_zero (d : ℕ) (P : K[X]) (t : K) :
    homogenizePoly d P t 0 = P.coeff d * t ^ d := by
  rw [homogenizePoly_def, Finset.sum_range_succ]
  have hinit : ∑ i ∈ Finset.range d, P.coeff i * t ^ i * (0 : K) ^ (d - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hlt : i < d := Finset.mem_range.mp hi
      rw [zero_pow (by omega), mul_zero]
  rw [hinit, zero_add, Nat.sub_self, pow_zero, mul_one]

/-- Partial derivative with respect to $t$ of `homogenizePoly d P`. -/
def homogenizePartialT (d : ℕ) (P : K[X]) (t z : K) : K :=
  ∑ i ∈ Finset.range d, ((i + 1 : ℕ) : K) * P.coeff (i + 1) * t ^ i * z ^ (d - (i + 1))

/-- At $z = 1$, `homogenizePartialT d P t 1` equals `(derivative P).eval t` when $\deg P \le d$. -/
@[simp, grind =]
theorem homogenizePartialT_one {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d) (t : K) :
    homogenizePartialT d P t 1 = (Polynomial.derivative P).eval t := by
  rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg0
  · rw [eq_C_of_natDegree_eq_zero hdeg0]; simp [homogenizePartialT]
  · have hderiv : (Polynomial.derivative P).natDegree < d :=
      lt_of_lt_of_le (natDegree_derivative_lt hdeg0) hP
    rw [homogenizePartialT, eval_eq_sum_range' hderiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, coeff_derivative]; push_cast; ring

/-- Partial derivative with respect to $z$ of `homogenizePoly d P`. -/
def homogenizePartialZ (d : ℕ) (P : K[X]) (t z : K) : K :=
  ∑ i ∈ Finset.range d, ((d - i : ℕ) : K) * P.coeff i * t ^ i * z ^ (d - 1 - i)

/-- At $z = 0$ ($d \ge 1$), `homogenizePartialZ d P t 0` equals `P.coeff (d - 1) * t ^ (d - 1)`. -/
@[simp, grind =]
theorem homogenizePartialZ_zero {d : ℕ} (hd : 1 ≤ d) (P : K[X]) (t : K) :
    homogenizePartialZ d P t 0 = P.coeff (d - 1) * t ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [homogenizePartialZ, Finset.sum_range_succ]
  have hinit : ∑ i ∈ Finset.range k,
      ((k + 1 - i : ℕ) : K) * P.coeff i * t ^ i * (0 : K) ^ (k + 1 - 1 - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hlt : i < k := Finset.mem_range.mp hi
      rw [zero_pow (by omega), mul_zero]
  have hsub : k + 1 - k = 1 := by omega
  have hsub2 : k + 1 - 1 - k = 0 := by omega
  rw [hinit, zero_add, hsub, hsub2, Nat.add_sub_cancel, Nat.cast_one, one_mul, pow_zero, mul_one]

/-- The homogenized projective equation $\widetilde{F}(x, y, z)$ of $A(Y) = B(X)$. -/
def separatedProjectiveEval (p n m : ℕ) (A B : K[X]) (x y z : K) : K :=
  homogenizePoly (max (p ^ n) m) A y z - homogenizePoly (max (p ^ n) m) B x z

/-- Partial derivative $\partial_Y \widetilde{F}(x, y, z)$ of the homogenized equation. -/
def separatedProjectivePartialY (p n m : ℕ) (A : K[X]) (y z : K) : K :=
  homogenizePartialT (max (p ^ n) m) A y z

/-- Partial derivative $\partial_Z \widetilde{F}(x, y, z)$ of the homogenized equation. -/
def separatedProjectivePartialZ (p n m : ℕ) (A B : K[X]) (x y z : K) : K :=
  homogenizePartialZ (max (p ^ n) m) A y z - homogenizePartialZ (max (p ^ n) m) B x z

namespace IsSeparatedPolynomialCurve
variable {p n m : ℕ} {A B : K[X]} (h : IsSeparatedPolynomialCurve K p n m A B)
include h

/-- On the affine chart $z = 1$, `separatedProjectiveEval` coincides with `separatedAffineEval`. -/
@[simp, grind =]
theorem separatedProjectiveEval_one (hp : 1 < p) (x y : K) :
    separatedProjectiveEval p n m A B x y 1 = separatedAffineEval A B x y := by
  have hA : A.natDegree ≤ max (p ^ n) m := by rw [h.natDegree_A hp]; exact le_max_left _ _
  have hB : B.natDegree ≤ max (p ^ n) m := by rw [h.natDegree_B]; exact le_max_right _ _
  rw [separatedProjectiveEval, homogenizePoly_one hA, homogenizePoly_one hB,
    separatedAffineEval_def]

/-- On $z = 1$, `separatedProjectivePartialY` is non-zero in characteristic $p$. -/
theorem separatedProjectivePartialY_one_ne_zero [Fact p.Prime] [CharP K p] (y : K) :
    separatedProjectivePartialY p n m A y 1 ≠ 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hA : A.natDegree ≤ max (p ^ n) m := by rw [h.natDegree_A hp]; exact le_max_left _ _
  rw [separatedProjectivePartialY, homogenizePartialT_one hA]; exact h.eval_derivative_A_ne_zero y

/-- When $m < p^n$, any point $(x, y, 0)$ at infinity on $A(Y) = B(X)$ satisfies $y = 0$. -/
theorem eq_zero_at_infinity_of_lt (hp : 1 < p) (hmlt : m < p ^ n) {x y : K}
    (hpt : separatedProjectiveEval p n m A B x y 0 = 0) : y = 0 := by
  rw [separatedProjectiveEval, max_eq_left hmlt.le,
    homogenizePoly_zero, homogenizePoly_zero] at hpt
  have hB0 : B.coeff (p ^ n) = 0 := coeff_eq_zero_of_natDegree_lt (h.natDegree_B ▸ hmlt)
  have hAlc : A.coeff (p ^ n) = A.leadingCoeff := by rw [leadingCoeff, h.natDegree_A hp]
  rw [hB0, zero_mul, sub_zero, hAlc, mul_eq_zero] at hpt
  exact eq_zero_of_pow_eq_zero (hpt.resolve_left (h.leadingCoeff_A_ne_zero hp))

/-- When $p^n < m$, any point $(x, y, 0)$ at infinity on $A(Y) = B(X)$ satisfies $x = 0$. -/
theorem eq_zero_at_infinity_of_gt (hp : 1 < p) (hgt : p ^ n < m) {x y : K}
    (hpt : separatedProjectiveEval p n m A B x y 0 = 0) : x = 0 := by
  rw [separatedProjectiveEval, max_eq_right hgt.le,
    homogenizePoly_zero, homogenizePoly_zero] at hpt
  have hA0 : A.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (h.natDegree_A hp ▸ hgt)
  have hBlc : B.coeff m = B.leadingCoeff := by rw [leadingCoeff, h.natDegree_B]
  rw [hA0, zero_mul, zero_sub, hBlc, neg_eq_zero, mul_eq_zero] at hpt
  exact eq_zero_of_pow_eq_zero (hpt.resolve_left h.leadingCoeff_B_ne_zero)

/-- **Uniqueness of the projective point at infinity**: any two non-zero points $(x_1, y_1, 0)$
and $(x_2, y_2, 0)$ on the curve at infinity differ by a non-zero scalar $c \in K^\times$. -/
theorem exists_unique_projective_infinity_line (hp : p.Prime)
    {x₁ y₁ x₂ y₂ : K} (hne₁ : x₁ ≠ 0 ∨ y₁ ≠ 0) (hne₂ : x₂ ≠ 0 ∨ y₂ ≠ 0)
    (hpt₁ : separatedProjectiveEval p n m A B x₁ y₁ 0 = 0)
    (hpt₂ : separatedProjectiveEval p n m A B x₂ y₂ 0 = 0) :
    ∃ c : K, c ≠ 0 ∧ x₂ = c * x₁ ∧ y₂ = c * y₁ := by
  rcases lt_trichotomy m (p ^ n) with hlt | heq | hgt
  · have hy₁ := h.eq_zero_at_infinity_of_lt hp.one_lt hlt hpt₁
    have hy₂ := h.eq_zero_at_infinity_of_lt hp.one_lt hlt hpt₂
    have hx₁ : x₁ ≠ 0 := hne₁.resolve_right (not_not.mpr hy₁)
    have hx₂ : x₂ ≠ 0 := hne₂.resolve_right (not_not.mpr hy₂)
    exact ⟨x₂ * x₁⁻¹, mul_ne_zero hx₂ (inv_ne_zero hx₁),
      by rw [mul_assoc, inv_mul_cancel₀ hx₁, mul_one], by rw [hy₁, hy₂, mul_zero]⟩
  · exact absurd heq.symm h.pow_ne_m
  · have hx₁ := h.eq_zero_at_infinity_of_gt hp.one_lt hgt hpt₁
    have hx₂ := h.eq_zero_at_infinity_of_gt hp.one_lt hgt hpt₂
    have hy₁ : y₁ ≠ 0 := hne₁.resolve_left (not_not.mpr hx₁)
    have hy₂ : y₂ ≠ 0 := hne₂.resolve_left (not_not.mpr hx₂)
    exact ⟨y₂ * y₁⁻¹, mul_ne_zero hy₂ (inv_ne_zero hy₁),
      by rw [hx₁, hx₂, mul_zero], by rw [mul_assoc, inv_mul_cancel₀ hy₁, mul_one]⟩

/-- **Non-singularity at infinity when $|m - p^n| = 1$**: $\partial_Z \widetilde{F}(x, y, 0) \neq 0$
at every non-zero point $(x, y, 0)$ at infinity on $A(Y) = B(X)$. -/
theorem separatedProjectivePartialZ_zero_ne_zero_of_natAbs_sub (hp : 1 < p)
    (hdiff : Int.natAbs ((m : ℤ) - ((p ^ n : ℕ) : ℤ)) = 1) {x y : K} (hne : x ≠ 0 ∨ y ≠ 0)
    (hpt : separatedProjectiveEval p n m A B x y 0 = 0) :
    separatedProjectivePartialZ p n m A B x y 0 ≠ 0 := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt (by linarith [h.two_le_m])
  have hd_pos : 1 ≤ max (p ^ n) m := le_trans (by linarith [h.two_le_m]) (le_max_right _ _)
  rcases (by omega : p ^ n = m + 1 ∨ m = p ^ n + 1) with hpm | hmp
  · have hlt : m < p ^ n := by omega
    have hy0 : y = 0 := h.eq_zero_at_infinity_of_lt hp hlt hpt
    have hx0 : x ≠ 0 := hne.resolve_right (not_not.mpr hy0)
    rw [separatedProjectivePartialZ, homogenizePartialZ_zero hd_pos,
      homogenizePartialZ_zero hd_pos, (max_eq_left hlt.le).trans hpm, Nat.add_sub_cancel, hy0,
      zero_pow hm_ne, mul_zero, zero_sub, neg_ne_zero,
      show B.coeff m = B.leadingCoeff by rw [leadingCoeff, h.natDegree_B]]
    exact mul_ne_zero h.leadingCoeff_B_ne_zero (pow_ne_zero m hx0)
  · have hgt : p ^ n < m := by omega
    have hx0 : x = 0 := h.eq_zero_at_infinity_of_gt hp hgt hpt
    have hy0 : y ≠ 0 := hne.resolve_left (not_not.mpr hx0)
    rw [separatedProjectivePartialZ, homogenizePartialZ_zero hd_pos,
      homogenizePartialZ_zero hd_pos, (max_eq_right hgt.le).trans hmp, Nat.add_sub_cancel, hx0,
      zero_pow (pow_ne_zero n (by omega)), mul_zero, sub_zero,
      show A.coeff (p ^ n) = A.leadingCoeff by rw [leadingCoeff, h.natDegree_A hp]]
    exact mul_ne_zero (h.leadingCoeff_A_ne_zero hp) (pow_ne_zero (p ^ n) hy0)

/-- **Full projective non-singularity when $|m - p^n| = 1$**: at every point $(x, y, z)$ on
$\mathcal{X}$ ($z = 1$ or $z = 0$ with $(x, y) \neq (0, 0)$), either
$\partial_Y \widetilde{F}(x, y, z) \neq 0$ or $\partial_Z \widetilde{F}(x, y, z) \neq 0$. -/
theorem projective_nonsingular_of_natAbs_sub [Fact p.Prime] [CharP K p]
    (hdiff : Int.natAbs ((m : ℤ) - ((p ^ n : ℕ) : ℤ)) = 1) {x y z : K}
    (hz : z = 1 ∨ (z = 0 ∧ (x ≠ 0 ∨ y ≠ 0)))
    (hpt : separatedProjectiveEval p n m A B x y z = 0) :
    separatedProjectivePartialY p n m A y z ≠ 0 ∨
      separatedProjectivePartialZ p n m A B x y z ≠ 0 := by
  rcases hz with rfl | ⟨rfl, hne⟩
  · exact Or.inl (h.separatedProjectivePartialY_one_ne_zero y)
  · exact Or.inr (h.separatedProjectivePartialZ_zero_ne_zero_of_natAbs_sub
      (Fact.out : p.Prime).one_lt hdiff hne hpt)

end IsSeparatedPolynomialCurve
end ProjectiveAndAffineGeometry

/-! ### Function fields of general separated additive polynomial curves $a_V(y) = B(x)$ -/

section SeparatedAdditiveFunctionField

variable {K F' : Type*} [Field K] [Field F'] [Algebra K F']
variable [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F']
variable (V : AddSubgroup (RatFunc K)) [Fintype V]

private theorem ord_infty_sub_aeval_zero_additivePolynomial (B : K[X]) :
    (Place.infty K).ord
      (algebraMap K[X] (RatFunc K) B - aeval (0 : RatFunc K) V.additivePolynomial) =
        -(B.natDegree : ℤ) := by
  have ha0 : aeval (0 : RatFunc K) V.additivePolynomial = 0 := by
    simpa using V.aeval_additivePolynomial_algebraMap (A := RatFunc K) V.zero_mem
  rw [ha0, sub_zero, Place.ord_infty, RatFunc.intDegree_polynomial]

private theorem sub_aeval_zero_mem_integers_of_ne_infty (B : K[X])
    {P : Place K (RatFunc K)} (hP : P ≠ Place.infty K) :
    algebraMap K[X] (RatFunc K) B - aeval (0 : RatFunc K) V.additivePolynomial ∈ P.integers := by
  have ha0 : aeval (0 : RatFunc K) V.additivePolynomial = 0 := by
    simpa using V.aeval_additivePolynomial_algebraMap (A := RatFunc K) V.zero_mem
  rw [ha0, sub_zero]
  obtain ⟨q, hq, rfl⟩ := (Place.eq_infty_or_exists_eq_adicOfIrreducible P).resolve_left hP
  exact (Place.adicOfIrreducible hq).algebraMap_polynomial_mem_integers
    (Place.X_mem_integers_adicOfIrreducible hq) RatFunc.algebraMap_X.symm B

/-- **Degree of a separated additive polynomial function field extension**: for a finite additive
subgroup $V \subset K(x)$ of constants and $B \in K[X]$ of degree $m > 0$ coprime to $|V|$, any
extension $F' = K(x)(y)$ with $a_V(y) = B(x)$ has degree $[F' : K(x)] = |V|$. -/
theorem finrank_ratFunc_of_aeval_additivePolynomial_eq_polynomial
    (hV : ∀ c ∈ V, IsAlgebraic K c) {y : F'} {B : K[X]} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y V.additivePolynomial = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B))
    (hm : 0 < B.natDegree) (hcop : (Fintype.card V).Coprime B.natDegree) :
    Module.finrank (RatFunc K) F' = Fintype.card V := by
  refine finrank_eq_card_of_exists_reduced_additivePolynomial_pole V (IsFunctionField.ratFunc K)
    hV hgen hy (Place.infty K) ⟨0, ?_, ?_⟩
  · rw [ord_infty_sub_aeval_zero_additivePolynomial]; omega
  · rw [ord_infty_sub_aeval_zero_additivePolynomial, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact hcop

/-- **Irreducibility of $a_V(Y) - B(x)$ over $K(x)$** when $V \subset K(x)$ is a finite additive
subgroup of constants and $B \in K[X]$ has degree $m > 0$ coprime to $|V|$. -/
theorem irreducible_additivePolynomial_sub_polynomial
    (hV : ∀ c ∈ V, IsAlgebraic K c) {y : F'} {B : K[X]} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y V.additivePolynomial = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B))
    (hm : 0 < B.natDegree) (hcop : (Fintype.card V).Coprime B.natDegree) :
    Irreducible (V.additivePolynomial - C (algebraMap K[X] (RatFunc K) B)) := by
  have hint : IsIntegral (RatFunc K) y := V.isIntegral_of_aeval_additivePolynomial_eq hy
  have hfin := finrank_ratFunc_of_aeval_additivePolynomial_eq_polynomial V hV hgen hy hm hcop
  have haev : aeval y (V.additivePolynomial - C (algebraMap K[X] (RatFunc K) B)) = 0 := by
    rw [map_sub, hy, aeval_C, sub_self]
  have hmin :
      minpoly (RatFunc K) y = V.additivePolynomial - C (algebraMap K[X] (RatFunc K) B) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (V.monic_additivePolynomial_sub_C _) (minpoly.dvd _ _ haev) ?_).symm
    rw [V.natDegree_additivePolynomial_sub_C, ← IntermediateField.adjoin.finrank hint,
      hgen, IntermediateField.finrank_top', hfin]
  exact hmin ▸ minpoly.irreducible hint

/-- **Exactness of the constant field for separated additive curves** $a_V(y) = B(x)$ when
$\deg B > 0$ and $\gcd(|V|, \deg B) = 1$. -/
theorem isIntegrallyClosedIn_of_aeval_additivePolynomial_eq_polynomial
    (hV : ∀ c ∈ V, IsAlgebraic K c) {y : F'} {B : K[X]} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y V.additivePolynomial = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B))
    (hm : 0 < B.natDegree) (hcop : (Fintype.card V).Coprime B.natDegree) :
    IsIntegrallyClosedIn K F' := by
  refine isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole V
    (IsFunctionField.ratFunc K) inferInstance hV hgen hy (Place.infty K) ⟨0, ?_, ?_⟩
  · rw [ord_infty_sub_aeval_zero_additivePolynomial]; omega
  · rw [ord_infty_sub_aeval_zero_additivePolynomial, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact hcop

/-- **Genus formula `2g = (|V| - 1)(m - 1)` for separated additive curves** $a_V(y) = B(x)$. -/
theorem two_mul_genus_of_aeval_additivePolynomial_eq_polynomial
    (hV : ∀ c ∈ V, IsAlgebraic K c) {y : F'} {B : K[X]} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y V.additivePolynomial = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B))
    (hm : 0 < B.natDegree) (hcop : (Fintype.card V).Coprime B.natDegree) :
    2 * genus K F' = (Fintype.card V - 1) * (B.natDegree - 1) := by
  classical
  have hg := two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles V
    (IsFunctionField.ratFunc K) inferInstance hV hgen hy {Place.infty K} (fun _ ↦ B.natDegree)
    (Finset.singleton_nonempty _)
    (fun P hP ↦ by
      rw [Finset.mem_singleton] at hP; subst hP
      exact ⟨0, ord_infty_sub_aeval_zero_additivePolynomial V B, hm, hcop⟩)
    (fun P hP ↦ by
      rw [Finset.mem_singleton] at hP
      exact ⟨0, sub_aeval_zero_mem_integers_of_ne_infty V B hP⟩)
  rw [genus_ratFunc, Nat.cast_zero, Finset.sum_singleton, Place.degree_infty, Nat.cast_one,
    mul_one] at hg
  have hgZ : (2 * genus K F' : ℤ) =
      ((Fintype.card V - 1 : ℕ) : ℤ) * ((B.natDegree - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_sub hm]; push_cast at hg ⊢; linear_combination hg
  exact_mod_cast hgZ

/-- **Genus formula $g = \frac{(|V| - 1)(m - 1)}{2}$ for separated additive curves**. -/
theorem genus_of_aeval_additivePolynomial_eq_polynomial
    (hV : ∀ c ∈ V, IsAlgebraic K c) {y : F'} {B : K[X]} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y V.additivePolynomial = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B))
    (hm : 0 < B.natDegree) (hcop : (Fintype.card V).Coprime B.natDegree) :
    genus K F' = (Fintype.card V - 1) * (B.natDegree - 1) / 2 := by
  have h2 := two_mul_genus_of_aeval_additivePolynomial_eq_polynomial V hV hgen hy hm hcop; omega

end SeparatedAdditiveFunctionField

/-! ### Direct irreducibility and genus of `IsSeparatedPolynomialCurve` over `IsAlgClosed K` -/

section SeparatedCurveFunctionFieldAndGenus
universe u

namespace IsSeparatedPolynomialCurve
variable {K : Type u} [Field K] {p n m : ℕ} {A B : K[X]}

/-- In prime characteristic $p$, the roots of $A(Y)$ in $K$ form an additive subgroup of $K$. -/
def rootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) : AddSubgroup K where
  carrier := {y : K | A.eval y = 0}
  zero_mem' := h.eval_A_zero
  add_mem' {y₁ y₂} hy₁ hy₂ := by change A.eval _ = 0 at *; rw [h.eval_A_add, hy₁, hy₂, add_zero]
  neg_mem' {y} hy := by change A.eval _ = 0 at *; rw [h.eval_A_neg, hy, neg_zero]

/-- Membership in `h.rootAddSubgroup` is equivalent to `A.eval y = 0`. -/
@[simp, grind =]
theorem mem_rootAddSubgroup_iff [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) {y : K} :
    y ∈ h.rootAddSubgroup ↔ A.eval y = 0 := Iff.rfl

/-- Finite type instance on `h.rootAddSubgroup`, realized as the root set of `A ≠ 0` in `K`. -/
noncomputable instance instFintypeRootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) : Fintype h.rootAddSubgroup := by
  classical
  exact Fintype.ofFinset A.roots.toFinset fun y ↦ by
    rw [Multiset.mem_toFinset, mem_roots (h.A_ne_zero (Fact.out : p.Prime).one_lt),
      IsRoot.def, SetLike.mem_coe, mem_rootAddSubgroup_iff]

/-- The image of `h.rootAddSubgroup` in `RatFunc K` under `algebraMap K (RatFunc K)`. -/
noncomputable def ratFuncRootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) : AddSubgroup (RatFunc K) :=
  h.rootAddSubgroup.map (algebraMap K (RatFunc K)).toAddMonoidHom

/-- Canonical bijection between `h.rootAddSubgroup` and `h.ratFuncRootAddSubgroup`. -/
noncomputable def rootAddSubgroupEquivRatFunc [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    h.rootAddSubgroup ≃ h.ratFuncRootAddSubgroup where
  toFun c := ⟨algebraMap K (RatFunc K) c.1, ⟨c.1, c.2, rfl⟩⟩
  invFun d := ⟨d.2.choose, d.2.choose_spec.1⟩
  left_inv c := Subtype.ext ((algebraMap K (RatFunc K)).injective
    (⟨algebraMap K (RatFunc K) c.1, ⟨c.1, c.2, rfl⟩⟩ : h.ratFuncRootAddSubgroup).2.choose_spec.2)
  right_inv d := Subtype.ext d.2.choose_spec.2

/-- Finite type instance on `h.ratFuncRootAddSubgroup`. -/
noncomputable instance instFintypeRatFuncRootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) : Fintype h.ratFuncRootAddSubgroup :=
  Fintype.ofEquiv h.rootAddSubgroup h.rootAddSubgroupEquivRatFunc

/-- Every element of `h.ratFuncRootAddSubgroup` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_ratFuncRootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    ∀ c ∈ h.ratFuncRootAddSubgroup, IsAlgebraic K c := by
  rintro _ ⟨c₀, _, rfl⟩; exact isAlgebraic_algebraMap c₀

/-- Over algebraically closed $K$ of prime characteristic $p$, `|h.rootAddSubgroup| = p^n`. -/
theorem card_rootAddSubgroup [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) : Fintype.card h.rootAddSubgroup = p ^ n := by
  classical
  have hp : p.Prime := Fact.out
  have hfin : Fintype.card h.rootAddSubgroup = A.roots.toFinset.card :=
    Fintype.card_ofFinset A.roots.toFinset fun y ↦ by
      rw [Multiset.mem_toFinset, mem_roots (h.A_ne_zero hp.one_lt), IsRoot.def,
        SetLike.mem_coe, mem_rootAddSubgroup_iff]
  rw [hfin, Multiset.toFinset_card_of_nodup (nodup_roots h.separable_A),
    ← (IsAlgClosed.splits A).natDegree_eq_card_roots, h.natDegree_A hp.one_lt]

/-- Over algebraically closed $K$ of characteristic $p$, `|h.ratFuncRootAddSubgroup| = p^n`. -/
theorem card_ratFuncRootAddSubgroup [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    Fintype.card h.ratFuncRootAddSubgroup = p ^ n := by
  rw [Fintype.card_congr h.rootAddSubgroupEquivRatFunc.symm, h.card_rootAddSubgroup]

/-- Over algebraically closed $K$ of prime characteristic $p$,
$A = C(A.\mathrm{leadingCoeff}) \cdot a_{V_0}$. -/
theorem eq_C_leadingCoeff_mul_additivePolynomial [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    A = C A.leadingCoeff * h.rootAddSubgroup.additivePolynomial := by
  have hp : p.Prime := Fact.out
  have han : A.leadingCoeff ≠ 0 := h.leadingCoeff_A_ne_zero hp.one_lt
  set P : K[X] := C A.leadingCoeff⁻¹ * A
  have hP_monic : P.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ han]
  have hP_deg : P.degree = Fintype.card h.rootAddSubgroup := by
    rw [degree_eq_natDegree hP_monic.ne_zero, natDegree_C_mul (inv_ne_zero han),
      h.natDegree_A hp.one_lt, h.card_rootAddSubgroup]
  have hPV : P = h.rootAddSubgroup.additivePolynomial := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
      (v := ((↑) : h.rootAddSubgroup → K)) Subtype.val_injective.injOn ?_ fun c _ ↦ ?_
    · rw [Finset.card_univ, ← hP_deg]
      exact degree_sub_lt_left (hP_deg.trans h.rootAddSubgroup.degree_additivePolynomial.symm)
        hP_monic.ne_zero
        (hP_monic.leadingCoeff.trans h.rootAddSubgroup.monic_additivePolynomial.leadingCoeff.symm)
    · have hVc : h.rootAddSubgroup.additivePolynomial.eval (c : K) = 0 := by
        simpa using h.rootAddSubgroup.aeval_additivePolynomial_algebraMap (A := K) c.2
      simp [P, show A.eval (c : K) = 0 from c.2, hVc]
  calc A = C A.leadingCoeff * P := by simp [P, ← mul_assoc, ← C_mul, mul_inv_cancel₀ han]
    _ = C A.leadingCoeff * h.rootAddSubgroup.additivePolynomial := by rw [hPV]

/-- Mapping `h.rootAddSubgroup.additivePolynomial` to `(RatFunc K)[X]` yields
`h.ratFuncRootAddSubgroup.additivePolynomial`. -/
theorem map_additivePolynomial_rootAddSubgroup [Fact p.Prime] [CharP K p]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    h.rootAddSubgroup.additivePolynomial.map (algebraMap K (RatFunc K)) =
      h.ratFuncRootAddSubgroup.additivePolynomial := by
  rw [AddSubgroup.additivePolynomial_eq_prod, AddSubgroup.additivePolynomial_eq_prod,
    Polynomial.map_prod]
  have hmap : ∀ c : h.rootAddSubgroup, (X - C (c : K)).map (algebraMap K (RatFunc K)) =
      X - C (algebraMap K (RatFunc K) (c : K)) := fun _ ↦ by simp
  simp only [hmap]
  exact Fintype.prod_equiv h.rootAddSubgroupEquivRatFunc
    (fun c : h.rootAddSubgroup ↦ (X - C (algebraMap K (RatFunc K) (c : K)) : (RatFunc K)[X]))
    (fun d : h.ratFuncRootAddSubgroup ↦ (X - C (d : RatFunc K) : (RatFunc K)[X])) fun _ ↦ rfl

/-- Over algebraically closed $K$ of prime characteristic $p$, mapping $A(Y)$ to `(RatFunc K)[X]`
yields `C (algebraMap K (RatFunc K) A.leadingCoeff) * V.additivePolynomial`. -/
theorem map_A_eq_C_leadingCoeff_mul_additivePolynomial
    [Fact p.Prime] [CharP K p] [IsAlgClosed K] (h : IsSeparatedPolynomialCurve K p n m A B) :
    A.map (algebraMap K (RatFunc K)) =
      C (algebraMap K (RatFunc K) A.leadingCoeff) *
        h.ratFuncRootAddSubgroup.additivePolynomial := by
  conv_lhs => rw [h.eq_C_leadingCoeff_mul_additivePolynomial]
  rw [Polynomial.map_mul, Polynomial.map_C, h.map_additivePolynomial_rootAddSubgroup]

private theorem scaledB_props [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    (C A.leadingCoeff⁻¹ * B).natDegree = m ∧ 0 < (C A.leadingCoeff⁻¹ * B).natDegree ∧
      (Fintype.card h.ratFuncRootAddSubgroup).Coprime (C A.leadingCoeff⁻¹ * B).natDegree := by
  have hp : p.Prime := Fact.out
  have hdeg : (C A.leadingCoeff⁻¹ * B).natDegree = m := by
    rw [natDegree_C_mul (inv_ne_zero (h.leadingCoeff_A_ne_zero hp.one_lt)), h.natDegree_B]
  exact ⟨hdeg, by rw [hdeg]; linarith [h.two_le_m],
    by rw [h.card_ratFuncRootAddSubgroup, hdeg]; exact h.coprime_pow_m hp⟩

section OverFieldExtension
variable [Fact p.Prime] [CharP K p] [IsAlgClosed K]
variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra (RatFunc K) F']
variable [IsScalarTower K (RatFunc K) F']

private theorem aeval_ratFuncRootAddSubgroup_eq_of_aeval_A
    (h : IsSeparatedPolynomialCurve K p n m A B) {y : F'}
    (hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B)) :
    aeval y h.ratFuncRootAddSubgroup.additivePolynomial =
      algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) (C A.leadingCoeff⁻¹ * B)) := by
  have han : A.leadingCoeff ≠ 0 := h.leadingCoeff_A_ne_zero (Fact.out : p.Prime).one_lt
  have hanF' : algebraMap (RatFunc K) F' (algebraMap K (RatFunc K) A.leadingCoeff) ≠ 0 :=
    (map_ne_zero (algebraMap (RatFunc K) F')).mpr ((map_ne_zero (algebraMap K (RatFunc K))).mpr han)
  have hy_map : aeval y (A.map (algebraMap K (RatFunc K))) =
      algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B) := by
    rwa [aeval_map_algebraMap (RatFunc K) y A]
  rw [h.map_A_eq_C_leadingCoeff_mul_additivePolynomial, map_mul, aeval_C] at hy_map
  have hB' : algebraMap K[X] (RatFunc K) (C A.leadingCoeff⁻¹ * B) =
      (algebraMap K (RatFunc K) A.leadingCoeff)⁻¹ * algebraMap K[X] (RatFunc K) B := by
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_inv₀]
  rw [hB', map_mul, map_inv₀, ← hy_map, inv_mul_cancel_left₀ hanF']

/-- **Extension degree $[F' : K(X)] = p^n$** for $F' = K(X)(y)$ with $A(y) = B(X)$. -/
theorem finrank_ratFunc (h : IsSeparatedPolynomialCurve K p n m A B) {y : F'}
    (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B)) :
    Module.finrank (RatFunc K) F' = p ^ n :=
  (finrank_ratFunc_of_aeval_additivePolynomial_eq_polynomial h.ratFuncRootAddSubgroup
    h.isAlgebraic_of_mem_ratFuncRootAddSubgroup hgen
    (h.aeval_ratFuncRootAddSubgroup_eq_of_aeval_A hy) h.scaledB_props.2.1
    h.scaledB_props.2.2).trans h.card_ratFuncRootAddSubgroup

/-- **Exactness of the constant field** for $F' = K(X)(y)$ generated by $A(y) = B(X)$. -/
theorem isIntegrallyClosedIn (h : IsSeparatedPolynomialCurve K p n m A B) {y : F'}
    (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B)) :
    IsIntegrallyClosedIn K F' :=
  isIntegrallyClosedIn_of_aeval_additivePolynomial_eq_polynomial h.ratFuncRootAddSubgroup
    h.isAlgebraic_of_mem_ratFuncRootAddSubgroup hgen
    (h.aeval_ratFuncRootAddSubgroup_eq_of_aeval_A hy) h.scaledB_props.2.1 h.scaledB_props.2.2

/-- **Genus formula `2g = (p^n - 1)(m - 1)`** for $F' = K(X)(y)$ generated by $A(y) = B(X)$. -/
theorem two_mul_genus_eq (h : IsSeparatedPolynomialCurve K p n m A B) {y : F'}
    (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B)) :
    2 * genus K F' = (p ^ n - 1) * (m - 1) := by
  have h2g := two_mul_genus_of_aeval_additivePolynomial_eq_polynomial h.ratFuncRootAddSubgroup
    h.isAlgebraic_of_mem_ratFuncRootAddSubgroup hgen
    (h.aeval_ratFuncRootAddSubgroup_eq_of_aeval_A hy) h.scaledB_props.2.1 h.scaledB_props.2.2
  rwa [h.card_ratFuncRootAddSubgroup, h.scaledB_props.1] at h2g

/-- **Genus formula $g = \frac{(p^n - 1)(m - 1)}{2}$** for $F' = K(X)(y)$ with $A(y) = B(X)$. -/
theorem genus_eq (h : IsSeparatedPolynomialCurve K p n m A B) {y : F'}
    (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B)) :
    genus K F' = (p ^ n - 1) * (m - 1) / 2 := by
  have h2 := h.two_mul_genus_eq hgen hy; omega

end OverFieldExtension

/-- **Existence of the function field of a separated polynomial curve with genus
$g = \frac{(p^n - 1)(m - 1)}{2}$** over algebraically closed $K$ of prime characteristic $p$. -/
theorem exists_functionField_with_genus [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    ∃ (F' : Type u) (_ : Field F') (_ : Algebra K F') (_ : Algebra (RatFunc K) F')
      (_ : IsScalarTower K (RatFunc K) F') (y : F'),
      (RatFunc K)⟮y⟯ = ⊤ ∧
      aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B) ∧
      Module.finrank (RatFunc K) F' = p ^ n ∧
      IsIntegrallyClosedIn K F' ∧
      genus K F' = (p ^ n - 1) * (m - 1) / 2 := by
  classical
  have hp : p.Prime := Fact.out
  have han : A.leadingCoeff ≠ 0 := h.leadingCoeff_A_ne_zero hp.one_lt
  let L := AlgebraicClosure (RatFunc K)
  let B' : K[X] := C A.leadingCoeff⁻¹ * B
  let f : (RatFunc K)[X] :=
    h.ratFuncRootAddSubgroup.additivePolynomial - C (algebraMap K[X] (RatFunc K) B')
  have hf_deg : f.degree ≠ 0 := by
    have hmon := h.ratFuncRootAddSubgroup.monic_additivePolynomial_sub_C
      (algebraMap K[X] (RatFunc K) B')
    rw [degree_eq_natDegree hmon.ne_zero,
      h.ratFuncRootAddSubgroup.natDegree_additivePolynomial_sub_C, h.card_ratFuncRootAddSubgroup]
    exact_mod_cast (pow_ne_zero n hp.ne_zero)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L f hf_deg
  let F' := (RatFunc K)⟮b⟯
  let instAlgKF' : Algebra K F' :=
    RingHom.toAlgebra ((algebraMap (RatFunc K) F').comp (algebraMap K (RatFunc K)))
  let _ : Algebra K F' := instAlgKF'
  have instTowerKF' : IsScalarTower K (RatFunc K) F' := IsScalarTower.of_algebraMap_eq' rfl
  let y : F' := IntermediateField.AdjoinSimple.gen (RatFunc K) b
  have hgen : (RatFunc K)⟮y⟯ = (⊤ : IntermediateField (RatFunc K) F') := by
    apply IntermediateField.map_injective F'.val
    rw [IntermediateField.adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]; rfl
  have hy_add : aeval y h.ratFuncRootAddSubgroup.additivePolynomial =
      algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B') := by
    apply Subtype.ext
    have hb' : aeval b h.ratFuncRootAddSubgroup.additivePolynomial -
        algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) B') = 0 := by simpa [f] using hb
    have hval :=
      (Polynomial.aeval_algHom_apply F'.val y h.ratFuncRootAddSubgroup.additivePolynomial).symm
    exact hval.trans (sub_eq_zero.mp hb')
  have hy : aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B) := by
    rw [← aeval_map_algebraMap (RatFunc K) y A, h.map_A_eq_C_leadingCoeff_mul_additivePolynomial,
      map_mul, aeval_C, hy_add, ← map_mul]
    congr 1; dsimp [B']
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ han, map_one, one_mul]
  exact ⟨F', inferInstance, instAlgKF', inferInstance, instTowerKF', y, hgen, hy,
    h.finrank_ratFunc hgen hy, h.isIntegrallyClosedIn hgen hy, h.genus_eq hgen hy⟩

/-- **Irreducibility of $A(Y) - B(X)$ over $K(X)$** over algebraically closed $K$ of prime
characteristic $p$. -/
theorem irreducible_over_ratFunc [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    Irreducible (A.map (algebraMap K (RatFunc K)) - C (algebraMap K[X] (RatFunc K) B)) := by
  have han : A.leadingCoeff ≠ 0 := h.leadingCoeff_A_ne_zero (Fact.out : p.Prime).one_lt
  obtain ⟨F', hField, hAlgK, hAlgR, hTower, y, hgen, hy, -, -, -⟩ :=
    h.exists_functionField_with_genus
  let B' : K[X] := C A.leadingCoeff⁻¹ * B
  have hirrB' : Irreducible
      (h.ratFuncRootAddSubgroup.additivePolynomial - C (algebraMap K[X] (RatFunc K) B')) :=
    irreducible_additivePolynomial_sub_polynomial h.ratFuncRootAddSubgroup
      h.isAlgebraic_of_mem_ratFuncRootAddSubgroup hgen
      (h.aeval_ratFuncRootAddSubgroup_eq_of_aeval_A hy) h.scaledB_props.2.1 h.scaledB_props.2.2
  have hBB' : B = C A.leadingCoeff * B' := by simp [B', ← mul_assoc, ← C_mul, mul_inv_cancel₀ han]
  have hfac : A.map (algebraMap K (RatFunc K)) - C (algebraMap K[X] (RatFunc K) B) =
      C (algebraMap K (RatFunc K) A.leadingCoeff) *
        (h.ratFuncRootAddSubgroup.additivePolynomial - C (algebraMap K[X] (RatFunc K) B')) := by
    rw [h.map_A_eq_C_leadingCoeff_mul_additivePolynomial]
    conv_lhs => rhs; rw [hBB']
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, C_mul, mul_sub]
  have hu : IsUnit (C (algebraMap K (RatFunc K) A.leadingCoeff)) :=
    isUnit_C.mpr ((map_ne_zero (algebraMap K (RatFunc K))).mpr han).isUnit
  exact hfac ▸ (associated_unit_mul_left _ _ hu).symm.irreducible hirrB'

/-- **Irreducibility of the plane curve polynomial $A(Y) - B(X)$ in $K[X][Y]$**: over an
algebraically closed field $K$ of prime characteristic $p$, $A(Y) - B(X)$ is irreducible in
$(K[X])[Y]$ (proved from `irreducible_over_ratFunc` by Gauss's lemma, since the leading coefficient
$C(a_n)$ in $K[X]$ is a unit). -/
theorem irreducible_over_polynomial [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (h : IsSeparatedPolynomialCurve K p n m A B) :
    Irreducible (A.map (Polynomial.C : K →+* K[X]) - C B) := by
  have hp : p.Prime := Fact.out
  have hdegA : (A.map (Polynomial.C : K →+* K[X])).natDegree = p ^ n := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, h.natDegree_A hp.one_lt]
  have hdeg_lt : (C B : (K[X])[X]).degree < (A.map (Polynomial.C : K →+* K[X])).degree := by
    have hA_ne : A.map (Polynomial.C : K →+* K[X]) ≠ 0 := by
      intro h0
      have h1 := congrArg Polynomial.natDegree h0
      rw [hdegA, natDegree_zero] at h1
      exact (pow_ne_zero n hp.ne_zero) h1
    rw [degree_eq_natDegree hA_ne, hdegA]
    exact (degree_C_le).trans_lt (by exact_mod_cast pow_pos hp.pos n)
  have hlc : (A.map (Polynomial.C : K →+* K[X]) - C B).leadingCoeff = C A.leadingCoeff := by
    rw [sub_eq_add_neg, add_comm,
      Polynomial.leadingCoeff_add_of_degree_lt (by simpa [degree_neg] using hdeg_lt),
      Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective]
  have hprim : (A.map (Polynomial.C : K →+* K[X]) - C B).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨Q, hQ⟩
    have hr' : r ∣ (A.map (Polynomial.C : K →+* K[X]) - C B).leadingCoeff := by
      refine ⟨Q.coeff (A.map (Polynomial.C : K →+* K[X]) - C B).natDegree, ?_⟩
      rw [leadingCoeff, hQ, coeff_C_mul]
    rw [hlc] at hr'
    exact isUnit_of_dvd_unit hr' (isUnit_C.mpr (h.leadingCoeff_A_ne_zero hp.one_lt).isUnit)
  rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)]
  have hmap : (A.map (Polynomial.C : K →+* K[X]) - C B).map (algebraMap K[X] (RatFunc K)) =
      A.map (algebraMap K (RatFunc K)) - C (algebraMap K[X] (RatFunc K) B) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
    rfl
  rw [hmap]
  exact h.irreducible_over_ratFunc

end IsSeparatedPolynomialCurve
end SeparatedCurveFunctionFieldAndGenus

/-! ### Separated plane curve coordinates $y^q + y = x^m$ and the focus family $q - m = 1$ -/

section SeparatedPlaneCoordinates
universe u

/-- **Separated plane curve coordinates** with parameters $(q, m)$: $x$ is transcendental over $K$,
$x$ and $y$ generate $F$ over $K$, and $y^q + y = x^m$. -/
structure IsSeparatedPlaneCoordinates (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    (q m : ℕ) (x y : F) : Prop where
  /-- `x` is transcendental over `K`. -/
  transcendental_x : Transcendental K x
  /-- `x` and `y` generate `F` over `K`. -/
  adjoin_eq_top : K⟮x, y⟯ = ⊤
  /-- The separated plane curve equation $y^q + y = x^m$. -/
  equation : y ^ q + y = x ^ m

/-- Existence of a function field generated by separated plane coordinates $y^q + y = x^m$ over
any field $K$ for $q > 1$. -/
theorem exists_isSeparatedPlaneCoordinates (K : Type u) [Field K] {q m : ℕ} (hq : 1 < q) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F),
      ∃ x y : F, IsSeparatedPlaneCoordinates K q m x y := by
  classical
  let L := AlgebraicClosure (RatFunc K)
  let a : L := algebraMap (RatFunc K) L RatFunc.X
  let f : (RatFunc K)[X] := X ^ q + X - C (RatFunc.X ^ m)
  have hdeg : f.degree = q := by
    dsimp [f]; rw [add_sub_assoc, degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]; exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast hq)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L f
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  let E := IntermediateField.adjoin K {a, b}
  let x : E := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)⟩
  let y : E := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨E, inferInstance, inferInstance, x, y, ?_, ?_, ?_⟩
  · have ha : Transcendental K a :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc K) L).injective).mpr
        RatFunc.transcendental_X
    exact fun hx ↦ ha ((isAlgebraic_algHom_iff E.val E.val.injective).mpr hx)
  · apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, Set.image_pair,
      ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]; rfl
  · exact Subtype.ext (sub_eq_zero.mp (by simpa [f, a] using hb))

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- When $m = q + 1$, `IsSeparatedPlaneCoordinates K q (q + 1) x y` is equivalent to
`TauCeti.IsHermitianCoordinates K q x y`. -/
theorem isSeparatedPlaneCoordinates_succ_iff_isHermitianCoordinates (q : ℕ) (x y : F) :
    IsSeparatedPlaneCoordinates K q (q + 1) x y ↔ IsHermitianCoordinates K q x y :=
  ⟨fun h ↦ ⟨h.transcendental_x, h.adjoin_eq_top, h.equation⟩,
    fun h ↦ ⟨h.transcendental_x, h.adjoin_eq_top, h.equation⟩⟩

namespace IsSeparatedPlaneCoordinates
variable {q m : ℕ} {x y : F} (h : IsSeparatedPlaneCoordinates K q m x y)
include h

/-- For $m > 0$, the second coordinate $y$ of $y^q + y = x^m$ is transcendental over $K$. -/
theorem transcendental_y (hm : 0 < m) : Transcendental K y := fun hy ↦
  h.transcendental_x ((h.equation ▸ (hy.pow q).add hy).of_pow hm)

/-- `y` generates `F` over `K(x)`. -/
theorem adjoin_adjoin_eq_top : K⟮x⟯⟮y⟯ = ⊤ :=
  IntermediateField.restrictScalars_injective K <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, h.adjoin_eq_top,
      IntermediateField.restrictScalars_top]

omit h in
private theorem monic_poly (hq : 1 < q) :
    (X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ m)).Monic := by
  rw [add_sub_assoc]; exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by exact_mod_cast hq))

omit h in
private theorem natDegree_poly (hq : 1 < q) :
    (X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ m)).natDegree = q := by
  rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast hq)

private theorem aeval_poly :
    aeval y (X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ m)) = 0 := by
  simp [h.equation]

/-- For $q > 1$, $y$ is integral over $K(x)$. -/
theorem isIntegral_adjoin_x (hq : 1 < q) : IsIntegral K⟮x⟯ y :=
  ⟨_, monic_poly hq, by rw [← aeval_def]; exact h.aeval_poly⟩

/-- For $q > 1$, $F$ is finite-dimensional over $K(x)$. -/
theorem finiteDimensional_adjoin_x (hq : 1 < q) : FiniteDimensional K⟮x⟯ F := by
  have := IntermediateField.adjoin.finiteDimensional (h.isIntegral_adjoin_x hq)
  rw [h.adjoin_adjoin_eq_top] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- For $q > 1$, $F$ is an algebraic function field over $K$. -/
theorem isFunctionField (hq : 1 < q) : IsFunctionField K F :=
  have := h.finiteDimensional_adjoin_x hq
  h.transcendental_x.isFunctionField_adjoin.finite_extension

/-- At any pole $P$ of $x$, $q \cdot \mathrm{ord}_P(y) = m \cdot \mathrm{ord}_P(x)$. -/
theorem mul_ord_y_eq (hq : 1 < q) (hm : 0 < m) {P : Place K F} (hP : P.ord x < 0) :
    (q : ℤ) * P.ord y = (m : ℤ) * P.ord x := by
  have hrhs : P.ord (y ^ q + y) = (m : ℤ) * P.ord x := by rw [h.equation, P.ord_pow]
  have hy : P.ord y < 0 := by
    by_contra hy
    have hy' : y ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hy)
    have := P.mem_integers_iff_ord_nonneg.mp (add_mem (pow_mem hy' q) hy')
    rw [hrhs] at this; have : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hlt : P.ord (y ^ q) < P.ord y := by
    rw [P.ord_pow]; have : (1 : ℤ) < q := by exact_mod_cast hq
    nlinarith
  rw [← hrhs, P.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) hy0 hlt.ne, min_eq_left hlt.le,
    P.ord_pow]

private theorem dvd_ord_x (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m) (P : Place K F) :
    (q : ℤ) ∣ -P.ord x ⊔ 0 := by
  by_cases hP : P.ord x < 0
  · rw [max_eq_left (by omega), dvd_neg]
    exact (hcop.isCoprime : IsCoprime (q : ℤ) (m : ℤ)).dvd_of_dvd_mul_left
      ⟨P.ord y, (h.mul_ord_y_eq hq hm hP).symm⟩
  · rw [max_eq_right (by omega)]; exact dvd_zero _

/-- **Extension degree $[F : K(x)] = q$** when $q > 1$, $m > 0$, and $\gcd(q, m) = 1$. -/
theorem finrank_adjoin_x (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m) :
    Module.finrank K⟮x⟯ F = q := by
  classical
  have hF := h.isFunctionField hq; have := h.finiteDimensional_adjoin_x hq
  have hdeg := Divisor.degree_poles hF (Units.mk0 x h.transcendental_x.ne_zero) h.transcendental_x
  rw [Units.val_mk0] at hdeg
  have hdvd : (q : ℤ) ∣ Module.finrank K⟮x⟯ F := by
    rw [← hdeg, Divisor.degree_apply]
    refine Finset.dvd_sum fun P _ ↦ Dvd.dvd.mul_right ?_ _
    rw [← WeilDivisor.coeff, Divisor.coeff_poles]; exact h.dvd_ord_x hq hm hcop P
  have hge : q ≤ Module.finrank K⟮x⟯ F :=
    Nat.le_of_dvd Module.finrank_pos (by exact_mod_cast hdvd)
  have hle : Module.finrank K⟮x⟯ F ≤ q := by
    rw [← IntermediateField.finrank_top', ← h.adjoin_adjoin_eq_top,
      IntermediateField.adjoin.finrank (h.isIntegral_adjoin_x hq),
      ← natDegree_poly (K := K) (x := x) (m := m) hq]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ h.aeval_poly)
      (monic_poly (K := K) (x := x) (m := m) hq).ne_zero
  omega

/-- **Minimal polynomial of $y$ over $K(x)$** when $q > 1$, $m > 0$, and $\gcd(q, m) = 1$. -/
theorem minpoly_adjoin_x (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m) :
    minpoly K⟮x⟯ y = X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ m) := by
  have hint := h.isIntegral_adjoin_x hq
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_poly hq)
    (minpoly.dvd _ _ h.aeval_poly) ?_).symm
  rw [natDegree_poly hq, ← IntermediateField.adjoin.finrank hint, h.adjoin_adjoin_eq_top,
    IntermediateField.finrank_top', h.finrank_adjoin_x hq hm hcop]

/-- **Irreducibility of $T^q + T - x^m$ over $K(x)$** when $q > 1$, $m > 0$, $\gcd(q, m) = 1$. -/
theorem irreducible_poly_adjoin_x (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m) :
    Irreducible (X ^ q + X - C (IntermediateField.AdjoinSimple.gen K x ^ m)) :=
  h.minpoly_adjoin_x hq hm hcop ▸ minpoly.irreducible (h.isIntegral_adjoin_x hq)

omit h in
private theorem radicand_degree (hq : 1 < q) : (X ^ q + X : K[X]).natDegree = q := by
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]; simpa using hq

omit h in
private theorem radicand_squarefree (hchar : (q : K) = 0) : Squarefree (X ^ q + X : K[X]) := by
  simpa using (separable_C_mul_X_pow_add_C_mul_X_add_C (1 : K) 1 0 hchar isUnit_one).squarefree

private theorem rational_equation (hm : 0 < m) :
    let := ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
    x ^ m = algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (X ^ q + X)) := by
  let := ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
  simpa [map_add, map_pow, RatFunc.algebraMap_X] using h.equation.symm

omit h in
private theorem radicand_gcd_ord_infty (hq : 1 < q) (hcop : Nat.Coprime q m) :
    Int.gcd m ((Place.infty K).ord (algebraMap K[X] (RatFunc K) (X ^ q + X))) = 1 := by
  rw [Place.ord_infty, RatFunc.intDegree_polynomial, radicand_degree hq, Int.gcd_neg,
    Int.gcd_natCast_natCast]; exact hcop.symm

/-- **Exactness of the constant field for $y^q + y = x^m$** when $\gcd(q, m) = 1$ and
$(m : K) \neq 0$. -/
theorem isIntegrallyClosedIn (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m)
    (hmK : (m : K) ≠ 0) : IsIntegrallyClosedIn K F := by
  let := ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
  let := isScalarTower_ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
  exact isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one (IsFunctionField.ratFunc K) inferInstance
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top (h.transcendental_y hm) h.adjoin_eq_top)
    (h.rational_equation hm) hmK (Place.infty K) (radicand_gcd_ord_infty hq hcop)

/-- **Genus formula `2g = (q - 1)(m - 1)` for $y^q + y = x^m$**. -/
theorem two_mul_genus_eq (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m)
    (hchar : (q : K) = 0) (hmK : (m : K) ≠ 0) :
    2 * genus K F = (q - 1) * (m - 1) := by
  let := ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
  let := isScalarTower_ratFuncAlgebraOfTranscendental (h.transcendental_y hm)
  have hg := two_mul_genus_eq_of_pow_eq_of_squarefree
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top (h.transcendental_y hm) h.adjoin_eq_top)
    (h.rational_equation hm) hmK (radicand_squarefree hchar)
    (by rw [radicand_degree hq]; omega)
  rw [radicand_degree hq, show Nat.gcd m q = 1 from hcop.symm] at hg
  have hg' : (2 * genus K F : ℤ) = ((q - 1 : ℕ) : ℤ) * ((m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast at hg ⊢; linear_combination hg
  exact_mod_cast hg'

/-- **Genus formula $g = \frac{(q - 1)(m - 1)}{2}$ for $y^q + y = x^m$**. -/
theorem genus_eq (hq : 1 < q) (hm : 0 < m) (hcop : Nat.Coprime q m)
    (hchar : (q : K) = 0) (hmK : (m : K) ≠ 0) : genus K F = (q - 1) * (m - 1) / 2 := by
  have h2 := h.two_mul_genus_eq hq hm hcop hchar hmK; omega

/-- **Exactness of constants for the focus curve $y^q + y = x^m$ with $q - m = 1$**. -/
theorem isIntegrallyClosedIn_of_sub_eq_one (hq : 1 < q) (hqm : q = m + 1)
    (hchar : (q : K) = 0) : IsIntegrallyClosedIn K F := by
  have hmK : (m : K) ≠ 0 := fun hm0 ↦ by
    have hqK : ((m + 1 : ℕ) : K) = 0 := hqm ▸ hchar
    rw [Nat.cast_add, Nat.cast_one, hm0, zero_add] at hqK; exact one_ne_zero hqK
  exact h.isIntegrallyClosedIn hq (by omega) (by rw [hqm]; simp) hmK

/-- **Genus formula $2g = (q - 1)(q - 2)$ for $y^q + y = x^m$ with $q - m = 1$**. -/
theorem two_mul_genus_eq_of_sub_eq_one (hq : 1 < q) (hqm : q = m + 1) (hchar : (q : K) = 0) :
    2 * genus K F = (q - 1) * (q - 2) := by
  have hmK : (m : K) ≠ 0 := fun hm0 ↦ by
    have hqK : ((m + 1 : ℕ) : K) = 0 := hqm ▸ hchar
    rw [Nat.cast_add, Nat.cast_one, hm0, zero_add] at hqK; exact one_ne_zero hqK
  have h2 := h.two_mul_genus_eq hq (by omega) (by rw [hqm]; simp) hchar hmK
  rwa [show m - 1 = q - 2 by omega] at h2

/-- **Genus formula $g = \frac{(q - 1)(q - 2)}{2}$ for $y^q + y = x^m$ with $q - m = 1$**. -/
theorem genus_eq_of_sub_eq_one (hq : 1 < q) (hqm : q = m + 1) (hchar : (q : K) = 0) :
    genus K F = (q - 1) * (q - 2) / 2 := by
  have h2 := h.two_mul_genus_eq_of_sub_eq_one hq hqm hchar; omega

end IsSeparatedPlaneCoordinates
end SeparatedPlaneCoordinates

/-! ### Concrete intended-domain witnesses in characteristic 3 -/

section ConcreteWitnesses

/-- Primality of `3` for concrete characteristic-`3` witnesses. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The additive polynomial $A(Y) = Y^9 + Y \in \mathbb{F}_3[Y]$ for $p = 3, n = 2$ ($q = 9$). -/
noncomputable def witnessAdditivePolyF3_q9 : (ZMod 3)[X] :=
  additivePolyOfCoeffs (ZMod 3) 3 2 (fun j ↦ if j = 0 ∨ j = 2 then 1 else 0)

/-- The monomial $B(X) = X^8 \in \mathbb{F}_3[X]$ for $m = q - 1 = 8$. -/
noncomputable def witnessMonomialB_m8 : (ZMod 3)[X] := X ^ 8

/-- **Concrete witness for `IsSeparatedPolynomialCurve`**: $Y^9 + Y = X^8$ over $\mathbb{F}_3$
($p = 3, n = 2, m = 8, q - m = 1$) satisfies all separated curve conditions. -/
theorem isSeparatedPolynomialCurve_witness_q9_m8 :
    IsSeparatedPolynomialCurve (ZMod 3) 3 2 8 witnessAdditivePolyF3_q9 witnessMonomialB_m8 ∧
      Int.natAbs ((8 : ℤ) - (3 ^ 2 : ℤ)) = 1 := by
  refine ⟨⟨by decide, ⟨fun j ↦ if j = 0 ∨ j = 2 then 1 else 0, rfl, by simp, by simp⟩,
    ?_, ?_, by decide, by decide, by decide⟩, by decide⟩
  · rw [witnessMonomialB_m8, natDegree_X_pow]
  · rw [witnessMonomialB_m8, (monic_X_pow 8).leadingCoeff]; exact one_ne_zero

/-- **Concrete witness over `AlgebraicClosure (ZMod 3)` for `IsSeparatedPolynomialCurve`
irreducibility and genus**: base-changing $Y^9 + Y = X^8$ to $K = \overline{\mathbb{F}_3}$ yields
an irreducible polynomial $A(Y) - B(X)$ over $K(X)$ and a function field $F' = K(X)(y)$ of degree
$9$, exact constant field $K$, and genus $28$. -/
theorem exists_separatedPolynomialCurve_functionField_witness_q9_m8 :
    let K := AlgebraicClosure (ZMod 3)
    let A := witnessAdditivePolyF3_q9.map (algebraMap (ZMod 3) K)
    let B := witnessMonomialB_m8.map (algebraMap (ZMod 3) K)
    IsSeparatedPolynomialCurve K 3 2 8 A B ∧
      Irreducible (A.map (algebraMap K (RatFunc K)) - C (algebraMap K[X] (RatFunc K) B)) ∧
      ∃ (F' : Type) (_ : Field F') (_ : Algebra K F') (_ : Algebra (RatFunc K) F')
        (_ : IsScalarTower K (RatFunc K) F') (y : F'),
        (RatFunc K)⟮y⟯ = ⊤ ∧
        aeval y A = algebraMap (RatFunc K) F' (algebraMap K[X] (RatFunc K) B) ∧
        Module.finrank (RatFunc K) F' = 9 ∧ IsIntegrallyClosedIn K F' ∧ genus K F' = 28 := by
  let K := AlgebraicClosure (ZMod 3)
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have hK := isSeparatedPolynomialCurve_witness_q9_m8.1.map (algebraMap (ZMod 3) K)
  obtain ⟨F', hField, hAlgK, hAlgR, hTower, y, hgen, hy, hfin, hex, hgen_eq⟩ :=
    hK.exists_functionField_with_genus
  exact ⟨hK, hK.irreducible_over_ratFunc, F', hField, hAlgK, hAlgR, hTower, y, hgen, hy,
    by simpa using hfin, hex, by simpa using hgen_eq⟩

/-- The additive polynomial $A(Y) = Y^3 + Y \in \mathbb{F}_3[Y]$ for $p = 3, n = 1$ ($q = 3$). -/
noncomputable def witnessAdditivePolyF3_q3 : (ZMod 3)[X] :=
  additivePolyOfCoeffs (ZMod 3) 3 1 (fun _ ↦ 1)

/-- The monomial $B(X) = X^4 \in \mathbb{F}_3[X]$ for the Hermitian curve $y^3 + y = x^4$. -/
noncomputable def witnessMonomialB_m4 : (ZMod 3)[X] := X ^ 4

/-- **Concrete witness for the Hermitian curve $Y^3 + Y = X^4$ over $\mathbb{F}_3$**. -/
theorem isSeparatedPolynomialCurve_witness_q3_m4 :
    IsSeparatedPolynomialCurve (ZMod 3) 3 1 4 witnessAdditivePolyF3_q3 witnessMonomialB_m4 ∧
      Int.natAbs ((4 : ℤ) - (3 ^ 1 : ℤ)) = 1 := by
  refine ⟨⟨by decide, ⟨fun _ ↦ 1, rfl, one_ne_zero, one_ne_zero⟩, ?_, ?_,
    by decide, by decide, by decide⟩, by decide⟩
  · rw [witnessMonomialB_m4, natDegree_X_pow]
  · rw [witnessMonomialB_m4, (monic_X_pow 4).leadingCoeff]; exact one_ne_zero

/-- **Concrete function-field witness for $y^3 + y = x^2$ ($q = 3, m = 2$) over $\mathbb{F}_3$**:
degree $[F : \mathbb{F}_3(x)] = 3$, exact constant field $\mathbb{F}_3$, and genus $1$. -/
theorem exists_separatedPlaneCoordinates_witness_q3_m2 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod 3) F) (x y : F),
      IsSeparatedPlaneCoordinates (ZMod 3) 3 2 x y ∧ Module.finrank (ZMod 3)⟮x⟯ F = 3 ∧
      IsIntegrallyClosedIn (ZMod 3) F ∧ genus (ZMod 3) F = 1 := by
  obtain ⟨F, hField, hAlg, x, y, h⟩ :=
    exists_isSeparatedPlaneCoordinates (ZMod 3) (q := 3) (m := 2) (by decide)
  have hchar : ((3 : ℕ) : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
  refine ⟨F, hField, hAlg, x, y, h,
    h.finrank_adjoin_x (by decide) (by decide) (by decide),
    h.isIntegrallyClosedIn_of_sub_eq_one (by decide) rfl hchar, ?_⟩
  rw [h.genus_eq_of_sub_eq_one (by decide) rfl hchar]

end ConcreteWitnesses

end Papers.arxiv_2506_03397
