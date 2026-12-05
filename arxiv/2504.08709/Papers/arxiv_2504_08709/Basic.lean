module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import Mathlib.Data.Nat.Squarefree

import PaperLib.NumberTheory.ClassFieldHecke.HurwitzPrimeShell
import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion

/-!
# Arithmetic of the Hurwitz Order, Left-Associate Classes, and Metacommutation

This module develops the arithmetic of `HurwitzQuaternion` and the metacommutation map
`τ_{ξ,p}` on left-associate Hurwitz prime classes above a prime `p` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.tr`, `Papers.arxiv_2504_08709.IsLipschitz`,
  `Papers.arxiv_2504_08709.lipschitzToHurwitz`, `Papers.arxiv_2504_08709.twoCoord`,
  `Papers.arxiv_2504_08709.scaledCoord`: integer reduced trace, the Lipschitz suborder `ℍ[ℤ]`
  inside `HurwitzQuaternion`, and scaled integer coordinates for type `(I)` and type `(II)`
  elements.
* `Papers.arxiv_2504_08709.IsPrimitive`, `Papers.arxiv_2504_08709.IsHurwitzPrime`,
  `Papers.arxiv_2504_08709.isHurwitzPrime_iff_exists_prime_normSq`,
  `Papers.arxiv_2504_08709.CongruentToIntMod`, `Papers.arxiv_2504_08709.IsPureMod`:
  primitive Hurwitz quaternions, characterization of irreducible Hurwitz quaternions by prime
  reduced norm, and modulo-`p` scalar and pure-imaginary congruences.
* `Papers.arxiv_2504_08709.HurwitzPrimeAbove`, `Papers.arxiv_2504_08709.leftAssocSetoid`,
  `Papers.arxiv_2504_08709.HurwitzPrimeClass`,
  `Papers.arxiv_2504_08709.card_hurwitzPrimeClass_two`,
  `Papers.arxiv_2504_08709.card_hurwitzPrimeClass_of_odd_prime`,
  `Papers.arxiv_2504_08709.exists_metacommutation_factorization`,
  `Papers.arxiv_2504_08709.metacommutationPerm`: left-associate classes `Π_p` of Hurwitz primes
  above `p`, their cardinalities `1` (for `p = 2`) and `p + 1` (for odd prime `p`), unique
  metacommutation factorization up to unit migration, and the induced permutation `τ_{ξ,p}`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 84–162): Hurwitz quaternion order, reduced
  norm and trace, Hurwitz primes above `p`, metacommutation factorization, left-associate prime
  classes `Π_p`, and the metacommutation permutation `τ_{ξ,p}`.
* Section 3 (`MetaCycleStructure_08042025.tex`, lines 487–518): primitive Hurwitz quaternions and
  type `(I)` / type `(II)` scaled integer coordinates `a_i'`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2504_08709

/-! ### Part 1: Hurwitz trace, Lipschitz suborder, scaled coordinates, primitivity, and primes -/

/-- The integer reduced trace `2 * x.a + x.d = x + star x` of a Hurwitz quaternion `x`. -/
def tr (x : HurwitzQuaternion) : ℤ :=
  2 * x.a + x.d

/-- Defining formula for `tr`. -/
theorem tr_def (x : HurwitzQuaternion) : tr x = 2 * x.a + x.d := rfl

/-- The reduced trace of `0` is `0`. -/
@[simp, grind =] theorem tr_zero : tr 0 = 0 := rfl

/-- The reduced trace of `1` is `2`. -/
@[simp, grind =] theorem tr_one : tr 1 = 2 := rfl

/-- Addition of Hurwitz quaternions commutes with `tr`. -/
@[simp, grind =] theorem tr_add (x y : HurwitzQuaternion) : tr (x + y) = tr x + tr y := by
  simp only [tr_def, HurwitzQuaternion.a_add, HurwitzQuaternion.d_add]; ring

/-- Negation of Hurwitz quaternions commutes with `tr`. -/
@[simp, grind =] theorem tr_neg (x : HurwitzQuaternion) : tr (-x) = -tr x := by
  simp only [tr_def, HurwitzQuaternion.a_neg, HurwitzQuaternion.d_neg]; ring

/-- Subtraction of Hurwitz quaternions commutes with `tr`. -/
@[simp, grind =] theorem tr_sub (x y : HurwitzQuaternion) : tr (x - y) = tr x - tr y := by
  simp only [tr_def, HurwitzQuaternion.a_sub, HurwitzQuaternion.d_sub]; ring

/-- Quaternion conjugation preserves `tr`. -/
@[simp, grind =] theorem tr_star (x : HurwitzQuaternion) : tr (star x) = tr x := by
  simp only [tr_def, HurwitzQuaternion.a_star, HurwitzQuaternion.d_star]; ring

/-- The reduced trace of an integer cast `(m : HurwitzQuaternion)` is `2 * m`. -/
@[simp, grind =] theorem tr_intCast (m : ℤ) : tr (m : HurwitzQuaternion) = 2 * m := by
  simp [tr_def]

/-- The reduced trace of a natural cast `(n : HurwitzQuaternion)` is `2 * n`. -/
@[simp, grind =] theorem tr_natCast (n : ℕ) : tr (n : HurwitzQuaternion) = 2 * (n : ℤ) := by
  simpa using tr_intCast (n : ℤ)

/-- Cyclic symmetry `tr (x * y) = tr (y * x)` of the Hurwitz reduced trace. -/
theorem tr_mul_comm (x y : HurwitzQuaternion) : tr (x * y) = tr (y * x) := by
  simp only [tr_def, HurwitzQuaternion.a_mul, HurwitzQuaternion.d_mul]; ring

/-- Compatibility of `tr` with twice the rational real part under `toRatQuaternion`. -/
@[simp, grind =] theorem ratCast_tr (x : HurwitzQuaternion) :
    (tr x : ℚ) = 2 * (HurwitzQuaternion.toRatQuaternion x).re := by
  simp only [tr_def, HurwitzQuaternion.re_toRatQuaternion]; push_cast; ring

/-- Trace identity `x + star x = (tr x : HurwitzQuaternion)` in `HurwitzQuaternion`. -/
theorem add_star_self (x : HurwitzQuaternion) : x + star x = (tr x : HurwitzQuaternion) := by
  ext <;> simp only [tr_def, HurwitzQuaternion.a_add, HurwitzQuaternion.b_add,
    HurwitzQuaternion.c_add, HurwitzQuaternion.d_add, HurwitzQuaternion.a_star,
    HurwitzQuaternion.b_star, HurwitzQuaternion.c_star, HurwitzQuaternion.d_star,
    HurwitzQuaternion.a_intCast, HurwitzQuaternion.b_intCast, HurwitzQuaternion.c_intCast,
    HurwitzQuaternion.d_intCast] <;> ring

/-- Trace identity `star x + x = (tr x : HurwitzQuaternion)` in `HurwitzQuaternion`. -/
theorem star_add_self (x : HurwitzQuaternion) : star x + x = (tr x : HurwitzQuaternion) := by
  rw [add_comm, add_star_self]

/-- Characteristic quadratic identity `x ^ 2 - tr x * x + x.normSq = 0` in `HurwitzQuaternion`. -/
theorem sq_sub_tr_mul_add_normSq (x : HurwitzQuaternion) :
    x ^ 2 - (tr x : HurwitzQuaternion) * x + (x.normSq : HurwitzQuaternion) = 0 := by
  rw [sq, ← add_star_self, add_mul, sub_add_eq_sub_sub, sub_self, zero_sub,
    HurwitzQuaternion.star_mul_self, neg_add_cancel]

/-- Predicate expressing that `x : HurwitzQuaternion` lies in the Lipschitz suborder `ℍ[ℤ]`
(type `(I)`), i.e. its half-integer shift coordinate `x.d` is even. -/
def IsLipschitz (x : HurwitzQuaternion) : Prop :=
  Even x.d

/-- Defining equivalence for `IsLipschitz`. -/
theorem isLipschitz_iff_even_d {x : HurwitzQuaternion} : IsLipschitz x ↔ Even x.d := Iff.rfl

/-- Decidability of membership in the Lipschitz suborder `IsLipschitz`. -/
instance instDecidablePredIsLipschitz : DecidablePred IsLipschitz :=
  fun x ↦ inferInstanceAs (Decidable (Even x.d))

/-- Canonical ring embedding `ℍ[ℤ] →+* HurwitzQuaternion` of Lipschitz integer quaternions into
the Hurwitz maximal order. -/
def lipschitzToHurwitz : ℍ[ℤ] →+* HurwitzQuaternion where
  toFun q := ⟨q.re - q.imK, q.imI - q.imK, q.imJ - q.imK, 2 * q.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

/-- Defining formula for `lipschitzToHurwitz`. -/
theorem lipschitzToHurwitz_def (q : ℍ[ℤ]) :
    lipschitzToHurwitz q = ⟨q.re - q.imK, q.imI - q.imK, q.imJ - q.imK, 2 * q.imK⟩ := rfl

/-- Coordinate `a` of `lipschitzToHurwitz q`. -/
@[simp, grind =] theorem a_lipschitzToHurwitz (q : ℍ[ℤ]) :
    (lipschitzToHurwitz q).a = q.re - q.imK := rfl

/-- Coordinate `b` of `lipschitzToHurwitz q`. -/
@[simp, grind =] theorem b_lipschitzToHurwitz (q : ℍ[ℤ]) :
    (lipschitzToHurwitz q).b = q.imI - q.imK := rfl

/-- Coordinate `c` of `lipschitzToHurwitz q`. -/
@[simp, grind =] theorem c_lipschitzToHurwitz (q : ℍ[ℤ]) :
    (lipschitzToHurwitz q).c = q.imJ - q.imK := rfl

/-- Coordinate `d` of `lipschitzToHurwitz q`. -/
@[simp, grind =] theorem d_lipschitzToHurwitz (q : ℍ[ℤ]) :
    (lipschitzToHurwitz q).d = 2 * q.imK := rfl

/-- The Lipschitz-to-Hurwitz ring embedding is injective. -/
theorem lipschitzToHurwitz_injective : Function.Injective lipschitzToHurwitz := by
  intro p q h
  have ha := congrArg HurwitzQuaternion.a h; have hb := congrArg HurwitzQuaternion.b h
  have hc := congrArg HurwitzQuaternion.c h; have hd := congrArg HurwitzQuaternion.d h
  simp only [a_lipschitzToHurwitz, b_lipschitzToHurwitz, c_lipschitzToHurwitz,
    d_lipschitzToHurwitz] at ha hb hc hd
  ext <;> omega

/-- `lipschitzToHurwitz` commutes with quaternion conjugation `star`. -/
@[simp, grind =] theorem lipschitzToHurwitz_star (q : ℍ[ℤ]) :
    lipschitzToHurwitz (star q) = star (lipschitzToHurwitz q) := by
  ext <;> simp <;> ring

/-- `lipschitzToHurwitz` preserves the integer reduced norm `normSq`. -/
@[simp, grind =] theorem normSq_lipschitzToHurwitz (q : ℍ[ℤ]) :
    (lipschitzToHurwitz q).normSq = q.normSq := by
  rw [HurwitzQuaternion.normSq_def, Quaternion.normSq_def']
  simp only [a_lipschitzToHurwitz, b_lipschitzToHurwitz, c_lipschitzToHurwitz,
    d_lipschitzToHurwitz]
  ring

/-- `lipschitzToHurwitz` sends `q` to an element of reduced trace `2 * q.re`. -/
@[simp, grind =] theorem tr_lipschitzToHurwitz (q : ℍ[ℤ]) :
    tr (lipschitzToHurwitz q) = 2 * q.re := by
  simp only [tr_def, a_lipschitzToHurwitz, d_lipschitzToHurwitz]; ring

/-- Compatibility of `lipschitzToHurwitz` with `HurwitzQuaternion.toRatQuaternion`. -/
@[simp, grind =] theorem toRatQuaternion_lipschitzToHurwitz (q : ℍ[ℤ]) :
    HurwitzQuaternion.toRatQuaternion (lipschitzToHurwitz q) =
      ⟨(q.re : ℚ), (q.imI : ℚ), (q.imJ : ℚ), (q.imK : ℚ)⟩ := by
  ext <;> simp

/-- Every image of `lipschitzToHurwitz` belongs to `IsLipschitz`. -/
@[simp] theorem isLipschitz_lipschitzToHurwitz (q : ℍ[ℤ]) :
    IsLipschitz (lipschitzToHurwitz q) :=
  ⟨q.imK, by simp [two_mul]⟩

/-- A Hurwitz quaternion satisfies `IsLipschitz` if and only if it lies in the range of
`lipschitzToHurwitz`. -/
theorem isLipschitz_iff_exists_lipschitzToHurwitz {x : HurwitzQuaternion} :
    IsLipschitz x ↔ ∃ q : ℍ[ℤ], lipschitzToHurwitz q = x := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨x.a + k, x.b + k, x.c + k, k⟩, ?_⟩, ?_⟩
  · ext
    · simp only [a_lipschitzToHurwitz]; ring
    · simp only [b_lipschitzToHurwitz]; ring
    · simp only [c_lipschitzToHurwitz]; ring
    · simp only [d_lipschitzToHurwitz]; omega
  · rintro ⟨q, rfl⟩; exact isLipschitz_lipschitzToHurwitz q

/-- `0` is a Lipschitz quaternion. -/
@[simp] theorem isLipschitz_zero : IsLipschitz 0 := ⟨0, rfl⟩

/-- `1` is a Lipschitz quaternion. -/
@[simp] theorem isLipschitz_one : IsLipschitz 1 := ⟨0, rfl⟩

/-- `IsLipschitz` is closed under addition. -/
theorem isLipschitz_add {x y : HurwitzQuaternion} (hx : IsLipschitz x) (hy : IsLipschitz y) :
    IsLipschitz (x + y) := hx.add hy

/-- `IsLipschitz` is closed under negation. -/
@[simp] theorem isLipschitz_neg {x : HurwitzQuaternion} : IsLipschitz (-x) ↔ IsLipschitz x :=
  even_neg

/-- `IsLipschitz` is preserved under quaternion conjugation. -/
@[simp] theorem isLipschitz_star {x : HurwitzQuaternion} :
    IsLipschitz (star x) ↔ IsLipschitz x := even_neg

/-- `IsLipschitz` is closed under multiplication. -/
theorem isLipschitz_mul {x y : HurwitzQuaternion} (hx : IsLipschitz x) (hy : IsLipschitz y) :
    IsLipschitz (x * y) := by
  obtain ⟨p, rfl⟩ := isLipschitz_iff_exists_lipschitzToHurwitz.mp hx
  obtain ⟨q, rfl⟩ := isLipschitz_iff_exists_lipschitzToHurwitz.mp hy
  rw [← map_mul]; exact isLipschitz_lipschitzToHurwitz (p * q)

/-- Every Hurwitz quaternion is left-associated to an element of the Lipschitz suborder `ℍ[ℤ]`. -/
theorem exists_unit_mul_isLipschitz (x : HurwitzQuaternion) :
    ∃ u : HurwitzQuaternion, IsUnit u ∧ IsLipschitz (u * x) := by
  by_cases hd : Even x.d
  · exact ⟨1, isUnit_one, by simpa [isLipschitz_iff_even_d] using hd⟩
  · rw [Int.not_even_iff_odd] at hd
    by_cases hs : Even (x.a - x.b + x.c)
    · refine ⟨⟨1, 0, 0, -1⟩, ?_, ?_⟩
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one]; decide
      · rw [isLipschitz_iff_even_d]
        obtain ⟨k₂, hk₂⟩ := hs
        refine ⟨-k₂, ?_⟩
        simp only [HurwitzQuaternion.d_mul]
        linarith
    · rw [Int.not_even_iff_odd] at hs
      refine ⟨⟨0, 0, 0, 1⟩, ?_, ?_⟩
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one]; decide
      · rw [isLipschitz_iff_even_d]
        obtain ⟨k₁, hk₁⟩ := hd; obtain ⟨k₂, hk₂⟩ := hs
        refine ⟨k₁ + k₂ + 1, ?_⟩
        simp only [HurwitzQuaternion.d_mul]
        linarith

/-- Twice the rational Hamilton coordinates `![2a + d, 2b + d, 2c + d, d]` of a Hurwitz
quaternion `x`. -/
def twoCoord (x : HurwitzQuaternion) : Fin 4 → ℤ :=
  ![2 * x.a + x.d, 2 * x.b + x.d, 2 * x.c + x.d, x.d]

/-- Defining formula for `twoCoord`. -/
theorem twoCoord_def (x : HurwitzQuaternion) :
    twoCoord x = ![2 * x.a + x.d, 2 * x.b + x.d, 2 * x.c + x.d, x.d] := rfl

/-- Coordinate `0` of `twoCoord x` equals `tr x = 2 * x.a + x.d`. -/
@[simp, grind =] theorem twoCoord_zero (x : HurwitzQuaternion) : twoCoord x 0 = tr x := rfl
/-- Coordinate `1` of `twoCoord x` equals `2 * x.b + x.d`. -/
@[simp, grind =] theorem twoCoord_one (x : HurwitzQuaternion) : twoCoord x 1 = 2 * x.b + x.d := rfl
/-- Coordinate `2` of `twoCoord x` equals `2 * x.c + x.d`. -/
@[simp, grind =] theorem twoCoord_two (x : HurwitzQuaternion) : twoCoord x 2 = 2 * x.c + x.d := rfl
/-- Coordinate `3` of `twoCoord x` equals `x.d`. -/
@[simp, grind =] theorem twoCoord_three (x : HurwitzQuaternion) : twoCoord x 3 = x.d := rfl

/-- Sum-of-four-squares identity `4 * x.normSq = ∑ i, (twoCoord x i) ^ 2`. -/
theorem four_mul_normSq_eq_sum_twoCoord_sq (x : HurwitzQuaternion) :
    4 * x.normSq = ∑ i : Fin 4, (twoCoord x i) ^ 2 := by
  rw [Fin.sum_univ_four, HurwitzQuaternion.four_mul_normSq]; rfl

/-- Compatibility of `twoCoord` with twice the rational Hamilton coordinates of `x`. -/
theorem two_mul_equivTuple_toRatQuaternion (x : HurwitzQuaternion) (i : Fin 4) :
    2 * Quaternion.equivTuple ℚ (HurwitzQuaternion.toRatQuaternion x) i = (twoCoord x i : ℚ) := by
  fin_cases i <;> simp <;> ring

/-- Scaled integer Hamilton coordinates `a_i'` of a Hurwitz quaternion `x`: equal to `(a_0, a_1,
a_2, a_3)` when `x` has type `(I)` (`IsLipschitz x`) and `(2 a_0, 2 a_1, 2 a_2, 2 a_3)` when `x`
has type `(II)`. -/
def scaledCoord (x : HurwitzQuaternion) : Fin 4 → ℤ :=
  if Even x.d then ![x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2]
  else twoCoord x

/-- Defining formula for `scaledCoord`. -/
theorem scaledCoord_def (x : HurwitzQuaternion) :
    scaledCoord x =
      if Even x.d then ![x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2]
      else ![2 * x.a + x.d, 2 * x.b + x.d, 2 * x.c + x.d, x.d] := rfl

/-- On Lipschitz integer quaternions `q : ℍ[ℤ]`, `scaledCoord` recovers the four integer
coordinates `![q.re, q.imI, q.imJ, q.imK]`. -/
@[simp, grind =] theorem scaledCoord_lipschitzToHurwitz (q : ℍ[ℤ]) :
    scaledCoord (lipschitzToHurwitz q) = ![q.re, q.imI, q.imJ, q.imK] := by
  have hev : Even (lipschitzToHurwitz q).d := isLipschitz_lipschitzToHurwitz q
  rw [scaledCoord, ite_eq_left_iff.mpr fun h ↦ absurd hev h]
  ext i; fin_cases i <;> simp

/-- Relationship `twoCoord x i = (if IsLipschitz x then 2 else 1) * scaledCoord x i` between
`twoCoord` and `scaledCoord`. -/
theorem twoCoord_eq_mul_scaledCoord (x : HurwitzQuaternion) (i : Fin 4) :
    twoCoord x i = (if IsLipschitz x then 2 else 1) * scaledCoord x i := by
  change twoCoord x i = (if Even x.d then 2 else 1) * scaledCoord x i
  rw [scaledCoord]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have hdiv : (k + k) / 2 = k := by omega
    fin_cases i <;> simp [twoCoord, hk, hdiv] <;> ring
  · simp

/-- Rational coordinate formula relating `HurwitzQuaternion.toRatQuaternion x` to `scaledCoord x`
for both type `(I)` and type `(II)` Hurwitz quaternions. -/
theorem mul_equivTuple_toRatQuaternion_eq_scaledCoord (x : HurwitzQuaternion) (i : Fin 4) :
    (if IsLipschitz x then (1 : ℚ) else 2) *
        Quaternion.equivTuple ℚ (HurwitzQuaternion.toRatQuaternion x) i =
      (scaledCoord x i : ℚ) := by
  have h2 := two_mul_equivTuple_toRatQuaternion x i
  have hrel := twoCoord_eq_mul_scaledCoord x i
  by_cases hx : IsLipschitz x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hrel ⊢
    have hq : (twoCoord x i : ℚ) = 2 * (scaledCoord x i : ℚ) := by exact_mod_cast hrel
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hrel ⊢
    have hq : (twoCoord x i : ℚ) = (scaledCoord x i : ℚ) := by exact_mod_cast (by simpa using hrel)
    linarith

/-- Integer casts commute with every element of `HurwitzQuaternion`. -/
lemma intCast_mul_comm (m : ℤ) (x : HurwitzQuaternion) :
    (m : HurwitzQuaternion) * x = x * (m : HurwitzQuaternion) := by
  ext <;> simp [mul_comm]

private lemma star_intCast (m : ℤ) : star (m : HurwitzQuaternion) = m := by
  ext <;> simp

/-- Divisibility of a Hurwitz quaternion `x` by an integer cast `(m : HurwitzQuaternion)` is
equivalent to `m` dividing all four integer basis coordinates `x.a, x.b, x.c, x.d`. -/
lemma dvd_of_intCast_iff_coord (m : ℤ) (x : HurwitzQuaternion) :
    (m : HurwitzQuaternion) ∣ x ↔ m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d := by
  refine ⟨?_, fun ⟨⟨qa, ha⟩, ⟨qb, hb⟩, ⟨qc, hc⟩, ⟨qd, hd⟩⟩ ↦
    ⟨⟨qa, qb, qc, qd⟩, by ext <;> simp [ha, hb, hc, hd]⟩⟩
  rintro ⟨q, rfl⟩
  exact ⟨⟨q.a, by simp⟩, ⟨q.b, by simp⟩, ⟨q.c, by simp⟩, ⟨q.d, by simp⟩⟩

/-- A Hurwitz quaternion `α` is primitive if it is nonzero and not divisible by any rational
integer `n > 1`. -/
def IsPrimitive (α : HurwitzQuaternion) : Prop :=
  α ≠ 0 ∧ ∀ n : ℕ, 1 < n → ¬ (((n : ℤ) : HurwitzQuaternion) ∣ α)

/-- Defining equivalence for `IsPrimitive`. -/
theorem isPrimitive_def {α : HurwitzQuaternion} :
    IsPrimitive α ↔ α ≠ 0 ∧ ∀ n : ℕ, 1 < n → ¬ (((n : ℤ) : HurwitzQuaternion) ∣ α) := Iff.rfl

/-- Any Hurwitz quaternion whose reduced norm is a squarefree natural number `m` is primitive. -/
theorem isPrimitive_of_squarefree_normSq {α : HurwitzQuaternion} {m : ℕ}
    (hα : α.normSq = (m : ℤ)) (hm : Squarefree m) : IsPrimitive α := by
  have hm0 : m ≠ 0 := hm.ne_zero
  refine ⟨fun h0 ↦ hm0 (by simpa [h0] using hα.symm), fun n hn ⟨β, hβ⟩ ↦ ?_⟩
  have hnorm : (m : ℤ) = (n : ℤ) ^ 2 * β.normSq := by
    calc (m : ℤ) = α.normSq := hα.symm
      _ = (((n : ℤ) : HurwitzQuaternion) * β).normSq := by rw [hβ]
      _ = (n : ℤ) ^ 2 * β.normSq := by
            rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast]
  have hβ_nn : 0 ≤ β.normSq := HurwitzQuaternion.normSq_nonneg β
  have hdvd : n * n ∣ m := ⟨β.normSq.toNat, by zify [Int.toNat_of_nonneg hβ_nn]; linarith⟩
  have hn_unit : IsUnit n := hm n hdvd
  rw [Nat.isUnit_iff] at hn_unit; omega

/-- Any Hurwitz quaternion whose reduced norm is the product `p * q` of two distinct rational
primes `p ≠ q` is primitive. -/
theorem isPrimitive_of_normSq_eq_prime_mul_prime {α : HurwitzQuaternion} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα : α.normSq = (p : ℤ) * (q : ℤ)) :
    IsPrimitive α := by
  refine isPrimitive_of_squarefree_normSq (m := p * q) (by exact_mod_cast hα) ?_
  rw [Nat.squarefree_mul_iff]
  exact ⟨(Nat.coprime_primes hp hq).mpr hpq, hp.squarefree, hq.squarefree⟩

/-- Right cancellation by a nonzero element in `HurwitzQuaternion`. -/
lemma mul_right_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : x * a = y * a) : x = y := by
  apply HurwitzQuaternion.toRatQuaternion_injective
  have ha' : HurwitzQuaternion.toRatQuaternion a ≠ 0 :=
    fun h0 ↦ ha (HurwitzQuaternion.toRatQuaternion_injective (by simpa using h0))
  exact mul_right_cancel₀ ha' (by rw [← map_mul, ← map_mul, h])

private lemma exists_right_gcd_bezout (x y : HurwitzQuaternion) :
    ∃ d u v : HurwitzQuaternion, u * x + v * y = d ∧
      (∃ x', x = x' * d) ∧ ∃ y', y = y' * d := by
  suffices ∀ n : ℕ, ∀ a b : HurwitzQuaternion, b.normSq.natAbs = n →
      ∃ d u v : HurwitzQuaternion, u * a + v * b = d ∧
        (∃ a', a = a' * d) ∧ ∃ b', b = b' * d from this y.normSq.natAbs x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn
    by_cases hb : b = 0
    · subst hb; exact ⟨a, 1, 0, by simp, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · obtain ⟨q, hq⟩ := HurwitzQuaternion.exists_normSq_sub_mul_lt a hb
      set r := a - q * b
      have hr_nn := HurwitzQuaternion.normSq_nonneg r
      have hb_nn := HurwitzQuaternion.normSq_nonneg b
      obtain ⟨d, u, v, hbez, ⟨b', hb'⟩, ⟨r', hr'⟩⟩ := ih r.normSq.natAbs (by omega) b r rfl
      refine ⟨d, v, u - v * q, ?_, ⟨q * b' + r', ?_⟩, ⟨b', hb'⟩⟩
      · rw [sub_mul, mul_assoc, ← hbez]; ext <;> simp [r] <;> ring
      · have har : a = q * b + r := by simp [r]
        rw [har, hb', hr', add_mul, mul_assoc]

/-- Existence and uniqueness up to left unit multiplication of a right Hurwitz divisor of prime
norm `p` for any `v : HurwitzQuaternion` with `p ∣ v.normSq` and `¬ (p : HurwitzQuaternion) ∣ v`. -/
lemma exists_right_factor_of_prime_dvd_normSq {p : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hdvd : (p : ℤ) ∣ v.normSq)
    (hndvd : ¬ (((p : ℤ) : HurwitzQuaternion) ∣ v)) :
    ∃ (v' d : HurwitzQuaternion), d.normSq = (p : ℤ) ∧ v = v' * d ∧
      ∀ (v'' d' : HurwitzQuaternion), d'.normSq = (p : ℤ) → v = v'' * d' →
        ∃ u : HurwitzQuaternion, IsUnit u ∧ d' = u * d := by
  obtain ⟨d, u₀, w₀, hbez, ⟨v', hv'⟩, ⟨p', hp'⟩⟩ :=
    exists_right_gcd_bezout v ((p : ℤ) : HurwitzQuaternion)
  have hdp : p'.normSq * d.normSq = (p : ℤ) ^ 2 := by
    have h := congrArg HurwitzQuaternion.normSq hp'
    rw [HurwitzQuaternion.normSq_intCast, HurwitzQuaternion.normSq_mul] at h; exact h.symm
  have hd_pos : 0 < d.normSq := by
    by_contra hle
    have hd0 : d = 0 := HurwitzQuaternion.normSq_eq_zero_iff.mp
      (by have := HurwitzQuaternion.normSq_nonneg d; omega)
    rw [hd0, mul_zero] at hp'
    have ha0 : ((p : ℤ) : HurwitzQuaternion).a = 0 := by rw [hp']; simp
    rw [HurwitzQuaternion.a_intCast] at ha0
    exact hp.ne_zero (Int.ofNat.inj ha0)
  have hd_dvd : d.normSq.toNat ∣ p ^ 2 := by
    refine ⟨p'.normSq.toNat, ?_⟩
    have hp'_nn := HurwitzQuaternion.normSq_nonneg p'
    zify [Int.toNat_of_nonneg hd_pos.le, Int.toNat_of_nonneg hp'_nn]; linarith
  have hd_eq : d.normSq = (p : ℤ) := by
    rcases (Nat.dvd_prime_pow hp).mp hd_dvd with ⟨k, hk_le, hk_eq⟩
    have hk_int : d.normSq = (p : ℤ) ^ k := by
      have := Int.toNat_of_nonneg hd_pos.le; rw [hk_eq] at this; exact_mod_cast this.symm
    rcases eq_or_ne k 0 with rfl | hk0
    · exfalso; simp only [pow_zero] at hk_int
      obtain ⟨m, hm⟩ := hdvd
      have h1 : d * star v =
          u₀ * (v * star v) + w₀ * (((p : ℤ) : HurwitzQuaternion) * star v) := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, hbez]
      have hp_dstar : ((p : ℤ) : HurwitzQuaternion) ∣ d * star v := by
        rw [h1, HurwitzQuaternion.mul_star_self, hm, Int.cast_mul]
        refine dvd_add ?_ ?_
        · refine ⟨u₀ * (m : HurwitzQuaternion), ?_⟩
          calc u₀ * (((p : ℤ) : HurwitzQuaternion) * (m : HurwitzQuaternion))
              = (u₀ * ((p : ℤ) : HurwitzQuaternion)) * (m : HurwitzQuaternion) :=
                  (mul_assoc _ _ _).symm
            _ = (((p : ℤ) : HurwitzQuaternion) * u₀) * (m : HurwitzQuaternion) := by
                  rw [intCast_mul_comm]
            _ = ((p : ℤ) : HurwitzQuaternion) * (u₀ * (m : HurwitzQuaternion)) :=
                  mul_assoc _ _ _
        · refine ⟨w₀ * star v, ?_⟩
          calc w₀ * (((p : ℤ) : HurwitzQuaternion) * star v)
              = (w₀ * ((p : ℤ) : HurwitzQuaternion)) * star v := (mul_assoc _ _ _).symm
            _ = (((p : ℤ) : HurwitzQuaternion) * w₀) * star v := by rw [intCast_mul_comm]
            _ = ((p : ℤ) : HurwitzQuaternion) * (w₀ * star v) := mul_assoc _ _ _
      have hstar : star v = star d * (d * star v) := by
        rw [← mul_assoc, HurwitzQuaternion.star_mul_self, hk_int, Int.cast_one, one_mul]
      obtain ⟨γ, hγ⟩ := hp_dstar
      have hv_eq : v = ((p : ℤ) : HurwitzQuaternion) * (star γ * d) := by
        have hs := congrArg star (hstar.trans (by rw [hγ]))
        rw [star_star, star_mul, star_mul, star_star, star_intCast,
          ← intCast_mul_comm (p : ℤ) (star γ), mul_assoc] at hs
        exact hs
      exact hndvd ⟨star γ * d, hv_eq⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · simpa using hk_int
      · have hk2 : k = 2 := by omega
        subst hk2; exfalso
        simp only [pow_two] at hk_int
        have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
        have hp'_one : p'.normSq = 1 := by nlinarith
        have hd_p : d = ((p : ℤ) : HurwitzQuaternion) * star p' := by
          calc d = (star p' * p') * d := by
                rw [HurwitzQuaternion.star_mul_self, hp'_one, Int.cast_one, one_mul]
            _ = star p' * ((p : ℤ) : HurwitzQuaternion) := by rw [mul_assoc, ← hp']
            _ = ((p : ℤ) : HurwitzQuaternion) * star p' := (intCast_mul_comm _ _).symm
        exact hndvd ⟨v' * star p', by
          rw [hv', hd_p, ← mul_assoc v', ← intCast_mul_comm (p : ℤ) v', mul_assoc]⟩
  refine ⟨v', d, hd_eq, hv', fun v'' d' hd'_eq hv'' ↦ ?_⟩
  let u' : HurwitzQuaternion := u₀ * v'' + w₀ * star d'
  have hprod : d * star d' = ((p : ℤ) : HurwitzQuaternion) * u' := by
    calc d * star d' = (u₀ * (v'' * d') + w₀ * ((p : ℤ) : HurwitzQuaternion)) * star d' := by
          rw [← hv'', hbez]
      _ = u₀ * (v'' * (d' * star d')) + (w₀ * ((p : ℤ) : HurwitzQuaternion)) * star d' := by
          rw [add_mul, mul_assoc, mul_assoc]
      _ = (u₀ * v'') * ((p : ℤ) : HurwitzQuaternion) +
            (w₀ * ((p : ℤ) : HurwitzQuaternion)) * star d' := by
          rw [HurwitzQuaternion.mul_star_self, hd'_eq, ← mul_assoc]
      _ = ((p : ℤ) : HurwitzQuaternion) * u' := by
          rw [← intCast_mul_comm (p : ℤ) (u₀ * v''), ← intCast_mul_comm (p : ℤ) w₀,
            mul_assoc ((p : ℤ) : HurwitzQuaternion) w₀, ← mul_add]
  have hu'_one : u'.normSq = 1 := by
    have h := congrArg HurwitzQuaternion.normSq hprod
    rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_star, hd_eq, hd'_eq,
      HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast] at h
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
  refine ⟨star u', (HurwitzQuaternion.isUnit_iff_normSq_eq_one _).mpr
    (by rw [HurwitzQuaternion.normSq_star, hu'_one]), ?_⟩
  have hmul : ((p : ℤ) : HurwitzQuaternion) * d' =
      ((p : ℤ) : HurwitzQuaternion) * (star u' * d) := by
    calc ((p : ℤ) : HurwitzQuaternion) * d'
        = d' * (star d * d) := by rw [HurwitzQuaternion.star_mul_self, hd_eq, intCast_mul_comm]
      _ = star (d * star d') * d := by simp [mul_assoc]
      _ = star (((p : ℤ) : HurwitzQuaternion) * u') * d := by rw [hprod]
      _ = ((p : ℤ) : HurwitzQuaternion) * (star u' * d) := by
            rw [star_mul, star_intCast, ← mul_assoc, ← intCast_mul_comm (p : ℤ) (star u'),
              mul_assoc]
  exact TauCeti.GaussThreeSquares.mul_left_cancel_hurwitz
    (TauCeti.GaussThreeSquares.intCast_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)) hmul

private lemma exists_normSq_eq_prime (p : ℕ) (hp : p.Prime) :
    ∃ π : HurwitzQuaternion, π.normSq = (p : ℤ) := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨⟨1, 1, 0, 0⟩, by decide⟩
  · have hcard := TauCeti.GaussThreeSquares.card_normShell_of_odd_prime hp hp2
    obtain ⟨π, hπ⟩ := Finset.card_pos.mp (by omega : 0 < (HurwitzQuaternion.normShell p).card)
    exact ⟨π, HurwitzQuaternion.mem_normShell_iff.mp hπ⟩

/-- A Hurwitz quaternion `π` is a Hurwitz prime if it is irreducible in `HurwitzQuaternion`. -/
def IsHurwitzPrime (π : HurwitzQuaternion) : Prop :=
  Irreducible π

/-- Defining equivalence for `IsHurwitzPrime`. -/
theorem isHurwitzPrime_def {π : HurwitzQuaternion} : IsHurwitzPrime π ↔ Irreducible π := Iff.rfl

/-- A Hurwitz quaternion is irreducible if and only if its reduced norm is a rational prime `p`. -/
theorem isHurwitzPrime_iff_exists_prime_normSq {π : HurwitzQuaternion} :
    IsHurwitzPrime π ↔ ∃ p : ℕ, p.Prime ∧ π.normSq = (p : ℤ) := by
  rw [isHurwitzPrime_def]
  constructor
  · intro hπ
    have hpos : 0 < π.normSq := HurwitzQuaternion.normSq_pos_iff.mpr hπ.ne_zero
    have hne1 : π.normSq ≠ 1 := fun h1 ↦
      hπ.not_isUnit ((HurwitzQuaternion.isUnit_iff_normSq_eq_one π).mpr h1)
    set n := π.normSq.toNat
    have hn_eq : (n : ℤ) = π.normSq := Int.toNat_of_nonneg hpos.le
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : (p : ℤ) ∣ π.normSq := by rw [← hn_eq]; exact_mod_cast Nat.minFac_dvd n
    by_cases hdvd : ((p : ℤ) : HurwitzQuaternion) ∣ π
    · exfalso
      obtain ⟨β, hβ⟩ := hdvd
      obtain ⟨π₀, hπ₀⟩ := exists_normSq_eq_prime p hp
      have hp_fact : ((p : ℤ) : HurwitzQuaternion) = π₀ * star π₀ := by
        rw [HurwitzQuaternion.mul_star_self, hπ₀]
      rw [hp_fact, mul_assoc] at hβ
      rcases hπ.isUnit_or_isUnit hβ with hu | hu
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one, hπ₀] at hu
        exact absurd hu (by have := hp.two_le; omega)
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one, HurwitzQuaternion.normSq_mul,
          HurwitzQuaternion.normSq_star, hπ₀] at hu
        have hβ_nn := HurwitzQuaternion.normSq_nonneg β
        have hp_le : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
        have h1 : (p : ℤ) * β.normSq ≥ 2 * 0 := by nlinarith
        by_cases hβ0 : β.normSq = 0
        · rw [hβ0, mul_zero] at hu; exact one_ne_zero hu.symm
        · have : 1 ≤ β.normSq := by omega
          nlinarith
    · obtain ⟨α, d, hd_eq, hα, _⟩ := exists_right_factor_of_prime_dvd_normSq hp hpn hdvd
      rcases hπ.isUnit_or_isUnit hα with hu | hu
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one] at hu
        exact ⟨p, hp, by rw [hα, HurwitzQuaternion.normSq_mul, hu, one_mul, hd_eq]⟩
      · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one] at hu
        exact absurd (hd_eq.symm.trans hu) (by have := hp.two_le; omega)
  · rintro ⟨p, hp, hnorm⟩
    refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one, hnorm] at hu
      exact absurd hu (by have := hp.two_le; omega)
    · have hmul : a.normSq * b.normSq = (p : ℤ) := by
        rw [← HurwitzQuaternion.normSq_mul, ← hab, hnorm]
      have ha_nn := HurwitzQuaternion.normSq_nonneg a
      have hb_nn := HurwitzQuaternion.normSq_nonneg b
      have hdvd : a.normSq.toNat ∣ p := ⟨b.normSq.toNat, by
        zify [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]; linarith⟩
      rcases hp.eq_one_or_self_of_dvd _ hdvd with ha1 | hap
      · exact Or.inl ((HurwitzQuaternion.isUnit_iff_normSq_eq_one a).mpr (by omega))
      · right; rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one]
        have ha_eq : a.normSq = (p : ℤ) := by
          have := Int.toNat_of_nonneg ha_nn; rw [hap] at this; exact_mod_cast this.symm
        have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
        nlinarith

/-- Predicate expressing that `ξ` is congruent to a rational integer modulo `p` in
`HurwitzQuaternion`. -/
def CongruentToIntMod (p : ℕ) (ξ : HurwitzQuaternion) : Prop :=
  ∃ n : ℤ, ((p : ℤ) : HurwitzQuaternion) ∣ (ξ - (n : HurwitzQuaternion))

/-- Defining equivalence for `CongruentToIntMod`. -/
theorem congruentToIntMod_def {p : ℕ} {ξ : HurwitzQuaternion} :
    CongruentToIntMod p ξ ↔
      ∃ n : ℤ, ((p : ℤ) : HurwitzQuaternion) ∣ (ξ - (n : HurwitzQuaternion)) := Iff.rfl

/-- Predicate expressing that `ξ` is pure imaginary modulo `p` (`p ∣ tr ξ`). -/
def IsPureMod (p : ℕ) (ξ : HurwitzQuaternion) : Prop :=
  (p : ℤ) ∣ tr ξ

/-- Defining equivalence for `IsPureMod`. -/
theorem isPureMod_def {p : ℕ} {ξ : HurwitzQuaternion} :
    IsPureMod p ξ ↔ (p : ℤ) ∣ tr ξ := Iff.rfl

/-- Decidability of `IsPureMod p`. -/
instance instDecidablePredIsPureMod (p : ℕ) : DecidablePred (IsPureMod p) :=
  fun ξ ↦ inferInstanceAs (Decidable ((p : ℤ) ∣ tr ξ))

/-! ### Part 2: Left-associate prime classes `Π_p` and metacommutation permutation `τ_{ξ,p}` -/

/-- The type of Hurwitz quaternions `π` of reduced norm `p` (Hurwitz primes above `p` when `p` is
a rational prime). -/
def HurwitzPrimeAbove (p : ℕ) : Type :=
  {π : HurwitzQuaternion // π.normSq = (p : ℤ)}

/-- Coercion from `HurwitzPrimeAbove p` to `HurwitzQuaternion`. -/
instance instCoeHurwitzPrimeAbove (p : ℕ) : CoeOut (HurwitzPrimeAbove p) HurwitzQuaternion :=
  ⟨Subtype.val⟩

/-- Extensionality for `HurwitzPrimeAbove p`. -/
@[ext] theorem HurwitzPrimeAbove.ext {p : ℕ} {π₁ π₂ : HurwitzPrimeAbove p}
    (h : (π₁ : HurwitzQuaternion) = (π₂ : HurwitzQuaternion)) : π₁ = π₂ :=
  Subtype.ext h

/-- The underlying quaternion of `π : HurwitzPrimeAbove p` has reduced norm `p`. -/
@[simp, grind =] theorem HurwitzPrimeAbove.normSq_coe {p : ℕ} (π : HurwitzPrimeAbove p) :
    (π : HurwitzQuaternion).normSq = (p : ℤ) := π.property

/-- Coercion of `⟨π, hπ⟩ : HurwitzPrimeAbove p` to `HurwitzQuaternion`. -/
@[simp] theorem HurwitzPrimeAbove.coe_mk (p : ℕ) (π : HurwitzQuaternion)
    (hπ : π.normSq = (p : ℤ)) :
    ((⟨π, hπ⟩ : HurwitzPrimeAbove p) : HurwitzQuaternion) = π := rfl

/-- When `p ≠ 0`, every `π : HurwitzPrimeAbove p` is nonzero. -/
theorem HurwitzPrimeAbove.coe_ne_zero {p : ℕ} (hp : p ≠ 0) (π : HurwitzPrimeAbove p) :
    (π : HurwitzQuaternion) ≠ 0 :=
  HurwitzQuaternion.normSq_pos_iff.mp (by simp [Nat.pos_of_ne_zero hp])

/-- Decidable equality on `HurwitzPrimeAbove p`. -/
instance instDecidableEqHurwitzPrimeAbove (p : ℕ) : DecidableEq (HurwitzPrimeAbove p) :=
  inferInstanceAs (DecidableEq {π : HurwitzQuaternion // π.normSq = (p : ℤ)})

/-- Finite-type structure on `HurwitzPrimeAbove p` inherited from `HurwitzQuaternion.normShell`. -/
instance instFintypeHurwitzPrimeAbove (p : ℕ) : Fintype (HurwitzPrimeAbove p) :=
  Fintype.ofEquiv {π : HurwitzQuaternion // π ∈ HurwitzQuaternion.normShell p}
    ⟨fun π ↦ ⟨π.1, HurwitzQuaternion.mem_normShell_iff.mp π.2⟩,
      fun π ↦ ⟨π.1, HurwitzQuaternion.mem_normShell_iff.mpr π.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cardinality of `HurwitzPrimeAbove p` equals `(HurwitzQuaternion.normShell p).card`. -/
theorem card_hurwitzPrimeAbove (p : ℕ) :
    Fintype.card (HurwitzPrimeAbove p) = (HurwitzQuaternion.normShell p).card := by
  classical
  have hsub : Fintype.card (HurwitzPrimeAbove p) =
      Fintype.card {π : HurwitzQuaternion // π ∈ HurwitzQuaternion.normShell p} :=
    Fintype.card_congr ⟨fun π ↦ ⟨π.1, HurwitzQuaternion.mem_normShell_iff.mpr π.2⟩,
      fun π ↦ ⟨π.1, HurwitzQuaternion.mem_normShell_iff.mp π.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hsub, Fintype.card_coe]

/-- Left-associate equivalence relation on `HurwitzPrimeAbove p`: `π₁ ~ π₂` if and only if
`π₂ = u * π₁` for some unit `u : HurwitzQuaternion`. -/
@[instance_reducible]
def leftAssocSetoid (p : ℕ) : Setoid (HurwitzPrimeAbove p) where
  r π₁ π₂ := ∃ u : HurwitzQuaternion, IsUnit u ∧
    (π₂ : HurwitzQuaternion) = u * (π₁ : HurwitzQuaternion)
  iseqv := {
    refl π := ⟨1, isUnit_one, (one_mul _).symm⟩
    symm := by
      rintro π₁ π₂ ⟨u, hu, h⟩
      have hu1 : u.normSq = 1 := (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mp hu
      refine ⟨star u, (HurwitzQuaternion.isUnit_iff_normSq_eq_one _).mpr
        (by rw [HurwitzQuaternion.normSq_star, hu1]), ?_⟩
      rw [h, ← mul_assoc, HurwitzQuaternion.star_mul_self, hu1, Int.cast_one, one_mul]
    trans := by
      rintro π₁ π₂ π₃ ⟨u, hu, h₁⟩ ⟨v, hv, h₂⟩
      exact ⟨v * u, hv.mul hu, by rw [h₂, h₁, mul_assoc]⟩
  }

attribute [instance] leftAssocSetoid

/-- Defining criterion for the left-associate relation `(leftAssocSetoid p).r`. -/
theorem leftAssocSetoid_r_iff {p : ℕ} {π₁ π₂ : HurwitzPrimeAbove p} :
    (leftAssocSetoid p).r π₁ π₂ ↔
      ∃ u : HurwitzQuaternion, IsUnit u ∧
        (π₂ : HurwitzQuaternion) = u * (π₁ : HurwitzQuaternion) := Iff.rfl

private lemma leftAssocSetoid_iff_mem_normShell_one {p : ℕ} (π₁ π₂ : HurwitzPrimeAbove p) :
    (leftAssocSetoid p).r π₁ π₂ ↔
      ∃ u ∈ HurwitzQuaternion.normShell 1,
        (π₂ : HurwitzQuaternion) = u * (π₁ : HurwitzQuaternion) := by
  simp only [leftAssocSetoid_r_iff, HurwitzQuaternion.isUnit_iff_normSq_eq_one,
    HurwitzQuaternion.mem_normShell_iff, Nat.cast_one]

/-- Constructive decidability of the left-associate relation `(leftAssocSetoid p).r`. -/
instance instDecidableRelLeftAssocSetoid (p : ℕ) : DecidableRel (leftAssocSetoid p).r :=
  fun π₁ π₂ ↦ decidable_of_iff
    (∃ u ∈ HurwitzQuaternion.normShell 1,
      (π₂ : HurwitzQuaternion) = u * (π₁ : HurwitzQuaternion))
    (by exact (leftAssocSetoid_iff_mem_normShell_one π₁ π₂).symm)

/-- The quotient `Π_p` of `HurwitzPrimeAbove p` by left multiplication by Hurwitz units. -/
abbrev HurwitzPrimeClass (p : ℕ) : Type :=
  Quotient (leftAssocSetoid p)

/-- Quotient equality criterion for `HurwitzPrimeClass p`. -/
theorem HurwitzPrimeClass.mk_eq_mk_iff {p : ℕ} {π₁ π₂ : HurwitzPrimeAbove p} :
    (⟦π₁⟧ : HurwitzPrimeClass p) = ⟦π₂⟧ ↔
      ∃ u : HurwitzQuaternion, IsUnit u ∧
        (π₂ : HurwitzQuaternion) = u * (π₁ : HurwitzQuaternion) :=
  Quotient.eq

/-- Every left-associate prime class in `HurwitzPrimeClass p` admits a representative lying in the
Lipschitz suborder `ℍ[ℤ]`. -/
theorem exists_lipschitz_rep_hurwitzPrimeClass {p : ℕ} (c : HurwitzPrimeClass p) :
    ∃ π : HurwitzPrimeAbove p, (⟦π⟧ : HurwitzPrimeClass p) = c ∧
      IsLipschitz (π : HurwitzQuaternion) := by
  refine Quotient.inductionOn c fun π₀ ↦ ?_
  obtain ⟨u, hu, hlip⟩ := exists_unit_mul_isLipschitz (π₀ : HurwitzQuaternion)
  have hu1 : u.normSq = 1 := (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mp hu
  refine ⟨⟨u * π₀, by simp [hu1]⟩, Quotient.sound ?_, hlip⟩
  have hsu : IsUnit (star u) := (HurwitzQuaternion.isUnit_iff_normSq_eq_one _).mpr
    (by rw [HurwitzQuaternion.normSq_star, hu1])
  exact ⟨star u, hsu, by simp [← mul_assoc, HurwitzQuaternion.star_mul_self, hu1]⟩

/-- Above the dyadic prime `2`, there is a unique left-associate class of Hurwitz primes:
`Fintype.card (HurwitzPrimeClass 2) = 1`. -/
@[simp, grind =] theorem card_hurwitzPrimeClass_two : Fintype.card (HurwitzPrimeClass 2) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let π₀ : HurwitzPrimeAbove 2 := ⟨⟨1, 1, 0, 0⟩, by decide⟩
  refine ⟨⟦π₀⟧, fun c ↦ Quotient.inductionOn c fun π ↦ ?_⟩
  symm; rw [HurwitzPrimeClass.mk_eq_mk_iff]
  set x : HurwitzQuaternion := (π : HurwitzQuaternion)
  have hx : x.normSq = 2 := π.property
  obtain ⟨ka, hka⟩ := Int.even_mul_succ_self x.a
  obtain ⟨kb, hkb⟩ := Int.even_mul_succ_self x.b
  obtain ⟨kc, hkc⟩ := Int.even_mul_succ_self x.c
  have heven_d : Even x.d := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨kd, hkd⟩ := hodd
    have hmod : x.normSq = 2 * (ka + kb + kc + kd * (x.a + x.b + x.c + 2 * kd + 2)) + 1 := by
      rw [HurwitzQuaternion.normSq_def, hkd]; linarith
    omega
  obtain ⟨kd, hkd⟩ := heven_d
  have heven_abc : Even (x.a + x.b - x.c) := by
    refine ⟨ka + kb + kc - x.c + 2 * kd ^ 2 + kd * (x.a + x.b + x.c) - 1, ?_⟩
    have hnorm := HurwitzQuaternion.normSq_def x; rw [hx, hkd] at hnorm; linarith
  obtain ⟨ua, hua⟩ := heven_abc
  let u : HurwitzQuaternion := ⟨ua, ua - x.a - kd, -kd, x.c + 2 * kd⟩
  have hmul : x * star (π₀ : HurwitzQuaternion) = ((2 : ℤ) : HurwitzQuaternion) * u := by
    ext <;> simp only [π₀, u, HurwitzQuaternion.a_mul, HurwitzQuaternion.b_mul,
      HurwitzQuaternion.c_mul, HurwitzQuaternion.d_mul, HurwitzQuaternion.a_star,
      HurwitzQuaternion.b_star, HurwitzQuaternion.c_star, HurwitzQuaternion.d_star,
      HurwitzQuaternion.a_intCast, HurwitzQuaternion.b_intCast, HurwitzQuaternion.c_intCast,
      HurwitzQuaternion.d_intCast]
    all_goals linarith
  have hu1 : u.normSq = 1 := by
    have h := congrArg HurwitzQuaternion.normSq hmul
    rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_star, hx, π₀.property,
      HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast] at h
    omega
  refine ⟨u, (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mpr hu1, ?_⟩
  have h2 : ((2 : ℤ) : HurwitzQuaternion) * x =
      ((2 : ℤ) : HurwitzQuaternion) * (u * (π₀ : HurwitzQuaternion)) := by
    calc ((2 : ℤ) : HurwitzQuaternion) * x
        = x * ((2 : ℤ) : HurwitzQuaternion) := intCast_mul_comm 2 x
      _ = x * (star (π₀ : HurwitzQuaternion) * π₀) := by
            rw [HurwitzQuaternion.star_mul_self, π₀.property]; rfl
      _ = (x * star (π₀ : HurwitzQuaternion)) * π₀ := (mul_assoc _ _ _).symm
      _ = ((2 : ℤ) : HurwitzQuaternion) * (u * π₀) := by rw [hmul, mul_assoc]
  exact TauCeti.GaussThreeSquares.mul_left_cancel_hurwitz (by decide) h2

/-- Above any odd prime `p`, there are exactly `p + 1` left-associate classes of Hurwitz primes:
`Fintype.card (HurwitzPrimeClass p) = p + 1`. -/
theorem card_hurwitzPrimeClass_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Fintype.card (HurwitzPrimeClass p) = p + 1 := by
  classical
  have hshell : Fintype.card (HurwitzPrimeAbove p) = 24 * (p + 1) := by
    rw [card_hurwitzPrimeAbove, TauCeti.GaussThreeSquares.card_normShell_of_odd_prime hp hp2]
  have hfib : ∀ c : HurwitzPrimeClass p,
      (Finset.univ.filter fun π : HurwitzPrimeAbove p ↦
        (⟦π⟧ : HurwitzPrimeClass p) = c).card = 24 := by
    intro c
    refine Quotient.inductionOn c fun π₀ ↦ ?_
    let f : {u : HurwitzQuaternion // u ∈ HurwitzQuaternion.normShell 1} → HurwitzPrimeAbove p :=
      fun u ↦ ⟨u.1 * π₀, by
        rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.mem_normShell_iff.mp u.2,
          Nat.cast_one, one_mul, π₀.property]⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ Subtype.ext <|
      mul_right_cancel_hurwitz (HurwitzPrimeAbove.coe_ne_zero hp.ne_zero π₀)
        (congrArg Subtype.val h)
    have hset : (Finset.univ.filter fun π : HurwitzPrimeAbove p ↦
        (⟦π⟧ : HurwitzPrimeClass p) = ⟦π₀⟧) = Finset.univ.image f := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [eq_comm, Quotient.eq, leftAssocSetoid_iff_mem_normShell_one]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, HurwitzPrimeAbove.ext h.symm⟩,
        fun ⟨u, h⟩ ↦ ⟨u.1, u.2, (congrArg Subtype.val h).symm⟩⟩
    rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
      HurwitzQuaternion.card_normShell_one]
  have hsum : Fintype.card (HurwitzPrimeAbove p) =
      ∑ c : HurwitzPrimeClass p,
        (Finset.univ.filter fun π : HurwitzPrimeAbove p ↦
          (⟦π⟧ : HurwitzPrimeClass p) = c).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun π _ ↦ Finset.mem_univ (⟦π⟧ : HurwitzPrimeClass p)
  simp_rw [hfib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- Metacommutation factorization in `HurwitzQuaternion`: for distinct rational primes `p ≠ q`,
any `π : HurwitzPrimeAbove p`, and any `ξ` of reduced norm `q`, the product `π * ξ` factors as
`ξ' * π'` with `ξ'.normSq = q` and `π' : HurwitzPrimeAbove p`, uniquely up to unit migration. -/
theorem exists_metacommutation_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (π : HurwitzPrimeAbove p) {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ)) :
    ∃ (ξ' : HurwitzQuaternion) (π' : HurwitzPrimeAbove p),
      ξ'.normSq = (q : ℤ) ∧ (π : HurwitzQuaternion) * ξ = ξ' * (π' : HurwitzQuaternion) ∧
      ∀ (ξ'' : HurwitzQuaternion) (π'' : HurwitzPrimeAbove p),
        (π : HurwitzQuaternion) * ξ = ξ'' * (π'' : HurwitzQuaternion) →
        ∃ u : HurwitzQuaternion, IsUnit u ∧
          (π'' : HurwitzQuaternion) = u * (π' : HurwitzQuaternion) ∧ ξ'' = ξ' * star u := by
  set γ : HurwitzQuaternion := (π : HurwitzQuaternion) * ξ
  have hγ_norm : γ.normSq = (p : ℤ) * (q : ℤ) := by
    rw [HurwitzQuaternion.normSq_mul, π.property, hξ]
  have hprim : IsPrimitive γ := isPrimitive_of_normSq_eq_prime_mul_prime hp hq hpq hγ_norm
  obtain ⟨ξ', d, hd_eq, hfact, huniq⟩ := exists_right_factor_of_prime_dvd_normSq hp
    ⟨q, hγ_norm⟩ (hprim.2 p hp.one_lt)
  let π' : HurwitzPrimeAbove p := ⟨d, hd_eq⟩
  have hξ'_norm : ξ'.normSq = (q : ℤ) := by
    have h := congrArg HurwitzQuaternion.normSq hfact
    rw [hγ_norm, HurwitzQuaternion.normSq_mul, hd_eq] at h
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
  refine ⟨ξ', π', hξ'_norm, hfact, fun ξ'' π'' hfact'' ↦ ?_⟩
  obtain ⟨u, hu, hu_eq⟩ := huniq ξ'' π'' π''.property hfact''
  have hu1 : u.normSq = 1 := (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mp hu
  refine ⟨u, hu, hu_eq, ?_⟩
  have hmul : ξ'' * (π'' : HurwitzQuaternion) = (ξ' * star u) * (π'' : HurwitzQuaternion) := by
    rw [← hfact'', hfact, hu_eq, mul_assoc, ← mul_assoc (star u),
      HurwitzQuaternion.star_mul_self, hu1, Int.cast_one, one_mul]
  exact mul_right_cancel_hurwitz (HurwitzPrimeAbove.coe_ne_zero hp.ne_zero π'') hmul

/-- Underlying quotient-lifted map sending `⟦π⟧ : HurwitzPrimeClass p` to `⟦π'⟧` where
`π * ξ = ξ' * π'`. -/
noncomputable def metacommutationMap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    HurwitzPrimeClass p → HurwitzPrimeClass p :=
  Quotient.lift
    (fun π ↦ (⟦(exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose⟧ :
      HurwitzPrimeClass p))
    (by
      rintro π₁ π₂ ⟨u, hu, hu_eq⟩
      set ξ₁ := (exists_metacommutation_factorization hp hq hpq π₁ hξ).choose
      set π₁' := (exists_metacommutation_factorization hp hq hpq π₁ hξ).choose_spec.choose
      obtain ⟨_, hfact₁, _⟩ :=
        (exists_metacommutation_factorization hp hq hpq π₁ hξ).choose_spec.choose_spec
      set π₂' := (exists_metacommutation_factorization hp hq hpq π₂ hξ).choose_spec.choose
      obtain ⟨_, _, huniq₂⟩ :=
        (exists_metacommutation_factorization hp hq hpq π₂ hξ).choose_spec.choose_spec
      have hcross : (π₂ : HurwitzQuaternion) * ξ = (u * ξ₁) * (π₁' : HurwitzQuaternion) := by
        calc (π₂ : HurwitzQuaternion) * ξ
            = (u * (π₁ : HurwitzQuaternion)) * ξ := by rw [hu_eq]
          _ = u * ((π₁ : HurwitzQuaternion) * ξ) := mul_assoc _ _ _
          _ = u * (ξ₁ * (π₁' : HurwitzQuaternion)) := by rw [hfact₁]
          _ = (u * ξ₁) * (π₁' : HurwitzQuaternion) := (mul_assoc _ _ _).symm
      obtain ⟨v, hv, hv_eq, _⟩ := huniq₂ (u * ξ₁) π₁' hcross
      exact eq_comm.mp (Quotient.sound ⟨v, hv, hv_eq⟩))

private lemma metacommutationMap_mk_eq_mk_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (π π' : HurwitzPrimeAbove p) :
    metacommutationMap hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ ↔
      ∃ ξ' : HurwitzQuaternion, (π : HurwitzQuaternion) * ξ = ξ' * (π' : HurwitzQuaternion) := by
  change (⟦(exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose⟧ :
      HurwitzPrimeClass p) = ⟦π'⟧ ↔ _
  set ξ₀ := (exists_metacommutation_factorization hp hq hpq π hξ).choose
  set π₀ := (exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose
  obtain ⟨_, hfact₀, huniq₀⟩ :=
    (exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose_spec
  rw [HurwitzPrimeClass.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have hu1 : u.normSq = 1 := (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mp hu
    refine ⟨ξ₀ * star u, ?_⟩
    rw [hfact₀, hu_eq, mul_assoc, ← mul_assoc (star u), HurwitzQuaternion.star_mul_self,
      hu1, Int.cast_one, one_mul]
  · rintro ⟨ξ', hfact'⟩
    obtain ⟨u, hu, hu_eq, _⟩ := huniq₀ ξ' π' hfact'
    exact ⟨u, hu, hu_eq⟩

private lemma metacommutationMap_star_left_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (c : HurwitzPrimeClass p) :
    metacommutationMap hp hq hpq (star ξ) (by simpa using hξ)
      (metacommutationMap hp hq hpq ξ hξ c) = c := by
  refine Quotient.inductionOn c fun π ↦ ?_
  set π' := (exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose
  set ξ' := (exists_metacommutation_factorization hp hq hpq π hξ).choose
  obtain ⟨hξ'_norm, hfact, _⟩ :=
    (exists_metacommutation_factorization hp hq hpq π hξ).choose_spec.choose_spec
  change metacommutationMap hp hq hpq (star ξ) (by simpa using hξ) ⟦π'⟧ = ⟦π⟧
  rw [metacommutationMap_mk_eq_mk_iff]
  refine ⟨star ξ', ?_⟩
  have hξ'_ne : ξ' ≠ 0 := HurwitzQuaternion.normSq_pos_iff.mp
    (by rw [hξ'_norm]; exact Int.natCast_pos.mpr hq.pos)
  apply TauCeti.GaussThreeSquares.mul_left_cancel_hurwitz hξ'_ne
  calc ξ' * ((π' : HurwitzQuaternion) * star ξ)
      = ((π : HurwitzQuaternion) * ξ) * star ξ := by rw [← mul_assoc, ← hfact]
    _ = (π : HurwitzQuaternion) * ((q : ℤ) : HurwitzQuaternion) := by
          rw [mul_assoc, HurwitzQuaternion.mul_star_self, hξ]
    _ = (ξ' * star ξ') * (π : HurwitzQuaternion) := by
          rw [← intCast_mul_comm, ← hξ'_norm, HurwitzQuaternion.mul_star_self]
    _ = ξ' * (star ξ' * (π : HurwitzQuaternion)) := mul_assoc _ _ _

/-- The metacommutation permutation `τ_{ξ,p} : Equiv.Perm (HurwitzPrimeClass p)` induced on
left-associate Hurwitz prime classes above `p` by a Hurwitz prime `ξ` of reduced norm `q`
(`p ≠ q`). -/
noncomputable def metacommutationPerm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) : Equiv.Perm (HurwitzPrimeClass p) where
  toFun := metacommutationMap hp hq hpq ξ hξ
  invFun := metacommutationMap hp hq hpq (star ξ) (by simpa using hξ)
  left_inv c := by exact metacommutationMap_star_left_inv hp hq hpq ξ hξ c
  right_inv c := by
    have h := metacommutationMap_star_left_inv hp hq hpq (star ξ) (by simpa using hξ) c
    simpa only [star_star] using h

/-- Characterization of `metacommutationPerm` on quotient classes with explicit norm bound on the
swapped factor `ξ'`. -/
theorem metacommutationPerm_mk_eq_mk_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) (π π' : HurwitzPrimeAbove p) :
    metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ ↔
      ∃ ξ' : HurwitzQuaternion,
        ξ'.normSq = (q : ℤ) ∧ (π : HurwitzQuaternion) * ξ = ξ' * (π' : HurwitzQuaternion) := by
  change metacommutationMap hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ ↔ _
  rw [metacommutationMap_mk_eq_mk_iff]
  refine ⟨fun ⟨ξ', h⟩ ↦ ⟨ξ', ?_, h⟩, fun ⟨ξ', _, h⟩ ↦ ⟨ξ', h⟩⟩
  have hn := congrArg HurwitzQuaternion.normSq h
  rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_mul, π.property, hξ, π'.property] at hn
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  nlinarith

/-- Characterization of `metacommutationPerm` on quotient classes without repeating the norm
condition on `ξ'`. -/
theorem metacommutationPerm_mk_eq_mk_iff' {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) (π π' : HurwitzPrimeAbove p) :
    metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ ↔
      ∃ ξ' : HurwitzQuaternion, (π : HurwitzQuaternion) * ξ = ξ' * (π' : HurwitzQuaternion) :=
  metacommutationMap_mk_eq_mk_iff hp hq hpq ξ hξ π π'

/-- The inverse of `metacommutationPerm` for `ξ` is `metacommutationPerm` for `star ξ`. -/
@[simp, grind =] theorem metacommutationPerm_symm {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    (metacommutationPerm hp hq hpq ξ hξ).symm =
      metacommutationPerm hp hq hpq (star ξ) (by simpa using hξ) := by
  ext c; rfl

/-- Fixed-point criterion for `metacommutationPerm` on a prime representative `π`: `⟦π⟧` is fixed
by `τ_{ξ,p}` if and only if `(π : HurwitzQuaternion) * ξ = ξ' * (π : HurwitzQuaternion)` for some
`ξ' : HurwitzQuaternion`. -/
theorem metacommutationPerm_mk_eq_self_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) (π : HurwitzPrimeAbove p) :
    metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π⟧ ↔
      ∃ ξ' : HurwitzQuaternion, (π : HurwitzQuaternion) * ξ = ξ' * (π : HurwitzQuaternion) :=
  metacommutationPerm_mk_eq_mk_iff' hp hq hpq ξ hξ π π

end Papers.arxiv_2504_08709
