module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, "On
   gcd-graphs over finite rings", arXiv:2503.04086, https://arxiv.org/abs/2503.04086. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot


/-!
# Section 4 (Part 1): Finite Symmetric `Z/n`-Algebras and Character Duality

This module formalizes the foundational theory of finite symmetric `ZMod n`-algebras (also known
as Frobenius rings) from Section 4 (lines 470–524) of Tung T. Nguyen and Nguyễn Duy Tân,
"On gcd-graphs over finite rings" (`arXiv:2503.04086`).

## Main declarations

- `IsNonDegenerateFunctional`, `isNonDegenerateFunctional_def`,
  `isNonDegenerateFunctional_iff_forall_mul_eq_zero`,
  `isNonDegenerateFunctional_iff_isSymmetricFrobeniusFunctional`: non-degenerate `ZMod n`-linear
  functionals `ψ : R →ₗ[ZMod n] ZMod n` whose kernel contains no nonzero ideal, and equivalence
  with `LinearMap.IsSymmetricFrobeniusFunctional`.
- `IsSymmetricZModAlgebra`, `isSymmetricZModAlgebra_def`, `isNonDegenerateFunctional_id`,
  `isSymmetricZModAlgebra_zmod`: symmetric `ZMod n`-algebras and the canonical structure on
  `ZMod n` itself.
- `addCharOfFunctional`, `addCharOfFunctional_apply`, `bijective_addCharOfFunctional`: bijection
  `r ↦ (t ↦ ζ ^ (ψ (r * t)).val)` from `R` onto `AddChar R ℂ` for finite symmetric `R`.
- `char_sum_eq_zero_of_ne_zero`, `char_sum_eq_zero_of_exists_ne_one`: vanishing of the sum of a
  nontrivial complex additive character over a finite abelian group.
- `quotientFunctional`, `quotientFunctional_mk`, `isNonDegenerateFunctional_quotientFunctional`,
  `isSymmetricZModAlgebra_quotient_annihilator`: induced non-degenerate functional on
  `R ⧸ (Ideal.span {x}).annihilator`.
- `finite_mvPolynomial_quot_sq`, `isSymmetricZModAlgebra_mvPolynomial_quot_sq`,
  `mvPolynomial_sq_le_max_sq`, `not_isSymmetricZModAlgebra_mvPolynomial_quot_max_sq`: counterexample
  showing quotients of finite symmetric `ZMod p`-algebras need not be symmetric.
- `finite_adjoinRoot_of_monic`, `isSymmetricZModAlgebra_adjoinRoot`,
  `isSymmetricZModAlgebra_galoisRing`: closure under adjoining roots of monic polynomials and
  application to Galois rings `(ZMod (p ^ k))[X] ⧸ (f)`.
- `exists_symmetricZModAlgebra_surjective`: every finite commutative ring is a quotient of a
  finite symmetric `ZMod n`-algebra.

## Source correspondence

Formalized from `generalized_gcd_graphs_new.tex` (lines 470–524,
`arXiv:2503.04086`):

- `\label{sec:spectrum}` (Definition 4.1): `IsNonDegenerateFunctional`, `IsSymmetricZModAlgebra`,
  `isNonDegenerateFunctional_id`, `isSymmetricZModAlgebra_zmod`.
- Character parametrization and `\label{lem:char_sum_standard}` (Lemma 4.2):
  `addCharOfFunctional`, `bijective_addCharOfFunctional`, `char_sum_eq_zero_of_ne_zero`,
  `char_sum_eq_zero_of_exists_ne_one`.
- `\label{lem:symmetric-quotient}` (Lemma 4.3): `quotientFunctional`,
  `isNonDegenerateFunctional_quotientFunctional`, `isSymmetricZModAlgebra_quotient_annihilator`.
- `\label{rem:construction}` (Remark 4.4): `finite_mvPolynomial_quot_sq`,
  `isSymmetricZModAlgebra_mvPolynomial_quot_sq`, `mvPolynomial_sq_le_max_sq`,
  `not_isSymmetricZModAlgebra_mvPolynomial_quot_max_sq`.
- `\label{prop:construction_symmetric}` (Proposition 4.4 & Remark 4.5):
  `finite_adjoinRoot_of_monic`, `isSymmetricZModAlgebra_adjoinRoot`,
  `isSymmetricZModAlgebra_galoisRing`.
- `\label{cor:quotient_symmetric}` (Corollary 4.6): `exists_symmetricZModAlgebra_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04086

/-! ### Symmetric `ZMod n`-algebras (Definition 4.1) -/

section Definition

/-- A `ZMod n`-linear functional `ψ : R →ₗ[ZMod n] ZMod n` on a commutative `ZMod n`-algebra
`R` is **non-degenerate** if its kernel contains no nonzero ideal of `R`. -/
def IsNonDegenerateFunctional {n : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) : Prop :=
  ∀ I : Ideal R, (∀ x ∈ I, ψ x = 0) → I = ⊥

/-- Unfolding lemma for `IsNonDegenerateFunctional`. -/
theorem isNonDegenerateFunctional_def {n : ℕ} {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) :
    IsNonDegenerateFunctional ψ ↔ ∀ I : Ideal R, (∀ x ∈ I, ψ x = 0) → I = ⊥ :=
  Iff.rfl

/-- A `ZMod n`-linear functional `ψ` on a commutative `ZMod n`-algebra `R` is non-degenerate
if and only if `ψ (r * x) = 0` for all `r : R` implies `x = 0`. -/
theorem isNonDegenerateFunctional_iff_forall_mul_eq_zero {n : ℕ} {R : Type*}
    [CommRing R] [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) :
    IsNonDegenerateFunctional ψ ↔ ∀ x : R, (∀ r : R, ψ (r * x) = 0) → x = 0 := by
  constructor
  · intro hψ x hx
    have hI : Ideal.span {x} = ⊥ := hψ (Ideal.span {x}) fun y hy => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [mul_comm]
      exact hx r
    have hmem : x ∈ (⊥ : Ideal R) := hI ▸ Ideal.subset_span (Set.mem_singleton x)
    exact Ideal.mem_bot.mp hmem
  · intro h I hI
    rw [eq_bot_iff]
    intro x hx
    exact Ideal.mem_bot.mpr <| h x fun r => hI (r * x) (I.mul_mem_left r hx)

/-- On a commutative `ZMod n`-algebra `R`, non-degeneracy of a `ZMod n`-linear functional `ψ` is
equivalent to `ψ` being a symmetric Frobenius functional in the sense of `TauCeti`. -/
theorem isNonDegenerateFunctional_iff_isSymmetricFrobeniusFunctional {n : ℕ}
    {R : Type*} [CommRing R] [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) :
    IsNonDegenerateFunctional ψ ↔ ψ.IsSymmetricFrobeniusFunctional := by
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero]
  constructor
  · intro h
    refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha => h a fun r => ?_, h⟩,
      fun a b => by rw [mul_comm]⟩
    rw [mul_comm]
    exact ha r
  · intro h x hx
    exact h.isFrobeniusFunctional.eq_zero_of_forall_right hx

/-- A commutative `ZMod n`-algebra `R` is **symmetric** if it admits a non-degenerate
`ZMod n`-linear functional `ψ : R →ₗ[ZMod n] ZMod n`. -/
def IsSymmetricZModAlgebra (n : ℕ) (R : Type*) [CommRing R]
    [Algebra (ZMod n) R] : Prop :=
  ∃ ψ : R →ₗ[ZMod n] ZMod n, IsNonDegenerateFunctional ψ

/-- Unfolding lemma for `IsSymmetricZModAlgebra`. -/
theorem isSymmetricZModAlgebra_def (n : ℕ) (R : Type*) [CommRing R]
    [Algebra (ZMod n) R] :
    IsSymmetricZModAlgebra n R ↔ ∃ ψ : R →ₗ[ZMod n] ZMod n, IsNonDegenerateFunctional ψ :=
  Iff.rfl

/-- The identity linear map on `ZMod n` is non-degenerate. -/
theorem isNonDegenerateFunctional_id (n : ℕ) :
    IsNonDegenerateFunctional (LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n) := by
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero]
  intro x hx
  simpa using hx 1

/-- `ZMod n` is a symmetric `ZMod n`-algebra. -/
theorem isSymmetricZModAlgebra_zmod (n : ℕ) : IsSymmetricZModAlgebra n (ZMod n) :=
  ⟨LinearMap.id, isNonDegenerateFunctional_id n⟩

end Definition

/-! ### Additive Character Parametrization and Character Sum Vanishing (Lemma 4.2) -/

section Characters

/-- Given a primitive `n`-th root of unity `ζ : ℂ` and a `ZMod n`-linear functional
`ψ : R →ₗ[ZMod n] ZMod n`, send `r : R` to the additive character `t ↦ ζ ^ (ψ (r * t)).val`. -/
noncomputable def addCharOfFunctional {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) :
    R →+ AddChar R ℂ where
  toFun r :=
    { toFun := fun t => ζ ^ (ψ (r * t)).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by
        have hz : AddChar.zmodChar n hζ.pow_eq_one (ψ (r * (a + b))) =
            AddChar.zmodChar n hζ.pow_eq_one (ψ (r * a)) *
              AddChar.zmodChar n hζ.pow_eq_one (ψ (r * b)) := by
          rw [mul_add, map_add, AddChar.map_add_eq_mul]
        simpa only [AddChar.zmodChar_apply] using hz }
  map_zero' := by
    ext t
    simp
  map_add' r₁ r₂ := by
    ext t
    have hz : AddChar.zmodChar n hζ.pow_eq_one (ψ ((r₁ + r₂) * t)) =
        AddChar.zmodChar n hζ.pow_eq_one (ψ (r₁ * t)) *
          AddChar.zmodChar n hζ.pow_eq_one (ψ (r₂ * t)) := by
      rw [add_mul, map_add, AddChar.map_add_eq_mul]
    simpa only [AddChar.add_apply, AddChar.coe_mk, AddChar.zmodChar_apply] using hz

@[simp]
theorem addCharOfFunctional_apply {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) (r t : R) :
    addCharOfFunctional hζ ψ r t = ζ ^ (ψ (r * t)).val :=
  rfl

/-- For a finite commutative `ZMod n`-algebra `R` equipped with a non-degenerate functional `ψ`
and a primitive `n`-th root of unity `ζ : ℂ`, the map `r ↦ (t ↦ ζ ^ (ψ (r * t)).val)` is a
bijection from `R` onto `AddChar R ℂ`. -/
theorem bijective_addCharOfFunctional {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n}
    (hψ : IsNonDegenerateFunctional ψ) :
    Function.Bijective (addCharOfFunctional hζ ψ) := by
  classical
  have := Fintype.ofFinite R
  set Φ := addCharOfFunctional hζ ψ
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    refine (isNonDegenerateFunctional_iff_forall_mul_eq_zero ψ).mp hψ r fun t => ?_
    have h1 : Φ r t = 1 := by
      rw [hr]
      rfl
    rw [addCharOfFunctional_apply, mul_comm, hζ.pow_eq_one_iff_dvd] at h1
    have hval : (ψ (t * r)).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
    rw [← ZMod.natCast_zmod_val (ψ (t * r)), hval, Nat.cast_zero]
  refine ⟨hinj, fun χ => ?_⟩
  by_contra hnot
  push Not at hnot
  have hzero : ∑ r : R, ∑ t : R, (χ - Φ r) t = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (hnot r)))
  have hswap : ∑ r : R, ∑ t : R, (χ - Φ r) t = (Fintype.card R : ℂ) := by
    calc ∑ r : R, ∑ t : R, (χ - Φ r) t
        = ∑ r : R, ∑ t : R, χ t * Φ (-t) r := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
            rw [AddChar.sub_apply]
            congr 1
            simp only [Φ, addCharOfFunctional_apply, mul_neg, neg_mul, mul_comm r t]
      _ = ∑ t : R, ∑ r : R, χ t * Φ (-t) r := Finset.sum_comm
      _ = ∑ t : R, χ t * ∑ r : R, Φ (-t) r := by
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : R, χ t * (if t = 0 then (Fintype.card R : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [AddChar.sum_eq_ite]
            have hiff : Φ (-t) = 0 ↔ t = 0 := by
              rw [← Φ.map_zero, hinj.eq_iff, neg_eq_zero]
            simp only [hiff]
      _ = ∑ t : R, (if t = 0 then χ t * (Fintype.card R : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      _ = (Fintype.card R : ℂ) := by
            simp [Finset.sum_ite_eq']
  have hcard : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact hcard (hswap.symm.trans hzero)

/-- The sum of a nontrivial complex additive character over a finite abelian group is zero. -/
theorem char_sum_eq_zero_of_ne_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) : ∑ g : G, χ g = 0 :=
  AddChar.sum_eq_zero_iff_ne_zero.mpr hχ

/-- If a complex additive character on a finite abelian group takes a value different from `1`,
then its sum over the group is zero. -/
theorem char_sum_eq_zero_of_exists_ne_one {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (hχ : ∃ g : G, χ g ≠ 1) : ∑ g : G, χ g = 0 :=
  char_sum_eq_zero_of_ne_zero χ (AddChar.ne_zero_iff.mpr hχ)

end Characters

/-! ### Quotients by Annihilators (Lemma 4.3) -/

section AnnihilatorQuotient

/-- The `ZMod n`-linear functional `ψ_x` on `R ⧸ (Ideal.span {x}).annihilator` induced by
`a ↦ ψ (a * x)`. -/
def quotientFunctional {n : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) (x : R) :
    (R ⧸ (Ideal.span {x}).annihilator) →ₗ[ZMod n] ZMod n :=
  ((Ideal.span {x}).annihilator.restrictScalars (ZMod n)).liftQ
    (ψ ∘ₗ LinearMap.mulRight (ZMod n) x) (by
      intro a ha
      rw [Submodule.restrictScalars_mem, Submodule.mem_annihilator_span_singleton,
        smul_eq_mul] at ha
      simp [LinearMap.mem_ker, ha])

@[simp]
theorem quotientFunctional_mk {n : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod n) R]
    (ψ : R →ₗ[ZMod n] ZMod n) (x a : R) :
    quotientFunctional ψ x (Ideal.Quotient.mk _ a) = ψ (a * x) :=
  rfl

/-- If `ψ` is a non-degenerate `ZMod n`-linear functional on `R`, then `quotientFunctional ψ x`
is a non-degenerate `ZMod n`-linear functional on `R ⧸ (Ideal.span {x}).annihilator`. -/
theorem isNonDegenerateFunctional_quotientFunctional {n : ℕ} {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNonDegenerateFunctional ψ) (x : R) :
    IsNonDegenerateFunctional (quotientFunctional ψ x) := by
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero] at hψ ⊢
  intro b' hb'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  have hbx : b * x = 0 := hψ (b * x) fun r => by
    have h := hb' (Ideal.Quotient.mk _ r)
    rw [← map_mul, quotientFunctional_mk, mul_assoc] at h
    exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_annihilator_span_singleton, smul_eq_mul]
  exact hbx

/-- If `R` is a symmetric `ZMod n`-algebra and `x : R`, then the quotient
`R ⧸ (Ideal.span {x}).annihilator` is also a symmetric `ZMod n`-algebra. -/
theorem isSymmetricZModAlgebra_quotient_annihilator {n : ℕ} {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (hR : IsSymmetricZModAlgebra n R) (x : R) :
    IsSymmetricZModAlgebra n (R ⧸ (Ideal.span {x}).annihilator) := by
  obtain ⟨ψ, hψ⟩ := hR
  exact ⟨quotientFunctional ψ x, isNonDegenerateFunctional_quotientFunctional hψ x⟩

end AnnihilatorQuotient

/-! ### Non-Heredity Under Arbitrary Quotients (Remark 4.4) -/

section Counterexample

open MvPolynomial

private noncomputable abbrev mvExp01 : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

private theorem mvExp01_zero : mvExp01 0 = 1 := by simp [mvExp01]

private theorem mvExp01_one : mvExp01 1 = 1 := by simp [mvExp01]

private theorem C_mul_X_eq_monomial {R : Type*} [CommRing R] (a : R) (i : Fin 2) :
    C a * X i = monomial (Finsupp.single i 1) a := by
  rw [← monomial_zero', X, monomial_mul_monomial, zero_add, mul_one]

private theorem C_mul_X01_eq_monomial {R : Type*} [CommRing R] (a : R) :
    C a * (X 0 * X 1) = monomial mvExp01 a := by
  rw [← monomial_zero', X, X, monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one,
    mul_one, mvExp01]

private theorem coeff_mul_X_pow_two_eq_zero {R : Type*} [CommRing R] (a : MvPolynomial (Fin 2) R)
    (i : Fin 2) : (a * X i ^ 2).coeff mvExp01 = 0 := by
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  have hnot : ¬ Finsupp.single i 2 ≤ mvExp01 := by
    rw [Finsupp.single_le_iff]
    fin_cases i <;> simp [mvExp01]
  simp [hnot]

private theorem mem_sqIdeal_of_ge_two {R : Type*} [CommRing R] {m : Fin 2 →₀ ℕ} {c : R}
    (hm : 2 ≤ m 0 ∨ 2 ≤ m 1) :
    monomial m c ∈ Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) R)) := by
  rcases hm with h0 | h1
  · have hsub : (m - Finsupp.single 0 2) + Finsupp.single 0 2 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h0)
    have hmul : monomial m c = monomial (m - Finsupp.single 0 2) c * X 0 ^ 2 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hsub]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have hsub : (m - Finsupp.single 1 2) + Finsupp.single 1 2 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    have hmul : monomial m c = monomial (m - Finsupp.single 1 2) c * X 1 ^ 2 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hsub]
    rw [hmul]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (X 1 ^ 2))))

private theorem mvPoly_mod_sq_repr {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f - (C (f.coeff 0) + C (f.coeff (Finsupp.single 0 1)) * X 0 +
      C (f.coeff (Finsupp.single 1 1)) * X 1 + C (f.coeff mvExp01) * (X 0 * X 1)) ∈
      Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) R)) := by
  classical
  let e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set r : MvPolynomial (Fin 2) R := C (f.coeff 0) + C (f.coeff e10) * X 0 +
    C (f.coeff e01) * X 1 + C (f.coeff mvExp01) * (X 0 * X 1)
  have hr_eq : r = monomial 0 (f.coeff 0) + monomial e10 (f.coeff e10) +
      monomial e01 (f.coeff e01) + monomial mvExp01 (f.coeff mvExp01) := by
    rw [show r = C (f.coeff 0) + C (f.coeff e10) * X 0 + C (f.coeff e01) * X 1 +
      C (f.coeff mvExp01) * (X 0 * X 1) from rfl,
      C_apply, C_mul_X_eq_monomial, C_mul_X_eq_monomial, C_mul_X01_eq_monomial]
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ e10 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp [e10] at this
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ e01 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp [e01] at this
  have hne03 : (0 : Fin 2 →₀ ℕ) ≠ mvExp01 := by
    intro h; have := Finsupp.ext_iff.mp h 0; rw [mvExp01_zero] at this; simp at this
  have hne12 : e10 ≠ e01 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp [e10, e01] at this
  have hne13 : e10 ≠ mvExp01 := by
    intro h; have := Finsupp.ext_iff.mp h 1; rw [mvExp01_one] at this; simp [e10] at this
  have hne23 : e01 ≠ mvExp01 := by
    intro h; have := Finsupp.ext_iff.mp h 0; rw [mvExp01_zero] at this; simp [e01] at this
  have h00 : (f - r).coeff 0 = 0 := by
    rw [coeff_sub, hr_eq]
    simp [coeff_monomial, hne01.symm, hne02.symm, hne03.symm]
  have h10 : (f - r).coeff e10 = 0 := by
    rw [coeff_sub, hr_eq]
    simp [coeff_monomial, hne01, hne12.symm, hne13.symm]
  have h01 : (f - r).coeff e01 = 0 := by
    rw [coeff_sub, hr_eq]
    simp [coeff_monomial, hne02, hne12, hne23.symm]
  have h11 : (f - r).coeff mvExp01 = 0 := by
    rw [coeff_sub, hr_eq]
    simp [coeff_monomial, hne03, hne13, hne23]
  rw [as_sum (f - r)]
  refine Ideal.sum_mem _ fun m hm => mem_sqIdeal_of_ge_two ?_
  rw [mem_support_iff] at hm
  by_contra hlt
  push Not at hlt
  rcases hlt with ⟨hm0, hm1⟩
  have hcases : m = 0 ∨ m = e10 ∨ m = e01 ∨ m = mvExp01 := by
    have hle0 : m 0 = 0 ∨ m 0 = 1 := by omega
    have hle1 : m 1 = 0 ∨ m 1 = 1 := by omega
    rcases hle0 with h0 | h0 <;> rcases hle1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [e01, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [e10, h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [mvExp01, h0, h1]
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hm h00
  · exact hm h10
  · exact hm h01
  · exact hm h11

/-- The quotient `MvPolynomial (Fin 2) (ZMod p) ⧸ (X 0 ^ 2, X 1 ^ 2)` is finite. -/
theorem finite_mvPolynomial_quot_sq (p : ℕ) [Fact p.Prime] :
    Finite (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) (ZMod p)))) := by
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set _)
  let q : ZMod p × ZMod p × ZMod p × ZMod p → MvPolynomial (Fin 2) (ZMod p) ⧸ I :=
    fun ⟨a₀, a₁, a₂, a₃⟩ =>
      Ideal.Quotient.mk I (C a₀ + C a₁ * X 0 + C a₂ * X 1 + C a₃ * (X 0 * X 1))
  refine Finite.of_surjective q fun z => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨⟨f.coeff 0, f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 1 1),
    f.coeff mvExp01⟩, ?_⟩
  exact (Ideal.Quotient.eq.mpr (mvPoly_mod_sq_repr f)).symm

/-- For every prime `p`, `MvPolynomial (Fin 2) (ZMod p) ⧸ (X 0 ^ 2, X 1 ^ 2)` is a symmetric
`ZMod p`-algebra, witnessed by extracting the coefficient of `X 0 * X 1`. -/
theorem isSymmetricZModAlgebra_mvPolynomial_quot_sq (p : ℕ) [Fact p.Prime] :
    IsSymmetricZModAlgebra p (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) (ZMod p)))) := by
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set _)
  let ψ : (MvPolynomial (Fin 2) (ZMod p) ⧸ I) →ₗ[ZMod p] ZMod p :=
    (I.restrictScalars (ZMod p)).liftQ (lcoeff (ZMod p) mvExp01) (by
      intro f hf
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_pair] at hf
      obtain ⟨a, b, rfl⟩ := hf
      simp [LinearMap.mem_ker, coeff_mul_X_pow_two_eq_zero])
  refine ⟨ψ, ?_⟩
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero]
  intro z hz
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  set a₀ := f.coeff 0
  set a₁ := f.coeff (Finsupp.single 0 1)
  set a₂ := f.coeff (Finsupp.single 1 1)
  set a₃ := f.coeff mvExp01
  have hz_eq : Ideal.Quotient.mk I f =
      Ideal.Quotient.mk I (C a₀ + C a₁ * X 0 + C a₂ * X 1 + C a₃ * (X 0 * X 1)) :=
    Ideal.Quotient.eq.mpr (mvPoly_mod_sq_repr f)
  rw [hz_eq] at hz ⊢
  have hψ_mk : ∀ g : MvPolynomial (Fin 2) (ZMod p),
      ψ (Ideal.Quotient.mk I g) = g.coeff mvExp01 := fun _ => rfl
  have ha₀ : a₀ = 0 := by
    have h := hz (Ideal.Quotient.mk I (X 0 * X 1))
    rw [← map_mul, hψ_mk] at h
    have hmul : X 0 * X 1 * (C a₀ + C a₁ * X 0 + C a₂ * X 1 + C a₃ * (X 0 * X 1)) =
        monomial mvExp01 a₀ + (C a₁ * X 1) * X 0 ^ 2 + (C a₂ * X 0) * X 1 ^ 2 +
          (C a₃ * X 1 ^ 2) * X 0 ^ 2 := by
      rw [← C_mul_X01_eq_monomial]
      ring
    rw [hmul] at h
    simpa [coeff_mul_X_pow_two_eq_zero, coeff_monomial] using h
  have ha₁ : a₁ = 0 := by
    have h := hz (Ideal.Quotient.mk I (X 1))
    rw [← map_mul, hψ_mk, ha₀, map_zero, zero_add] at h
    have hmul : X 1 * (C a₁ * X 0 + C a₂ * X 1 + C a₃ * (X 0 * X 1)) =
        monomial mvExp01 a₁ + C a₂ * X 1 ^ 2 + (C a₃ * X 0) * X 1 ^ 2 := by
      rw [← C_mul_X01_eq_monomial]
      ring
    rw [hmul, ← lcoeff_apply, map_add, map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply,
      coeff_mul_X_pow_two_eq_zero, coeff_mul_X_pow_two_eq_zero, coeff_monomial] at h
    simpa using h
  have ha₂ : a₂ = 0 := by
    have h := hz (Ideal.Quotient.mk I (X 0))
    rw [← map_mul, hψ_mk] at h
    simp only [ha₀, ha₁, map_zero, zero_mul, zero_add] at h
    have hmul : X 0 * (C a₂ * X 1 + C a₃ * (X 0 * X 1)) =
        monomial mvExp01 a₂ + (C a₃ * X 1) * X 0 ^ 2 := by
      rw [← C_mul_X01_eq_monomial]
      ring
    rw [hmul, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply,
      coeff_mul_X_pow_two_eq_zero, coeff_monomial] at h
    simpa using h
  have ha₃ : a₃ = 0 := by
    have h := hz 1
    rw [one_mul, hψ_mk] at h
    simp only [ha₀, ha₁, ha₂, map_zero, zero_mul, zero_add, C_mul_X01_eq_monomial] at h
    simpa [coeff_monomial] using h
  simp [ha₀, ha₁, ha₂, ha₃]

/-- The ideal `(X 0 ^ 2, X 1 ^ 2)` is contained in `(X 0, X 1) ^ 2`. -/
theorem mvPolynomial_sq_le_max_sq (p : ℕ) :
    Ideal.span ({X 0 ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) (ZMod p))) ≤
      (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) (ZMod p)))) ^ 2 := by
  rw [Ideal.span_le]
  intro f hf
  rw [pow_two]
  rcases hf with rfl | rfl
  · rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

private theorem coeff_zero_of_mem_maxIdeal {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R}
    (hf : f ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) R))) : f.coeff 0 = 0 := by
  rw [Ideal.mem_span_pair] at hf
  obtain ⟨a, b, rfl⟩ := hf
  have hc : ∀ (g : MvPolynomial (Fin 2) R) (i : Fin 2), (g * X i).coeff 0 = 0 := by
    intro g i
    rw [X, coeff_mul_monomial']
    have hnot : ¬ Finsupp.single i 1 ≤ 0 := by
      rw [Finsupp.single_le_iff]
      simp
    simp [hnot]
  simp [hc]

private theorem coeff_single_of_mem_maxIdeal_sq {R : Type*} [CommRing R]
    {h : MvPolynomial (Fin 2) R}
    (hh : h ∈ (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) R))) ^ 2)
    (i : Fin 2) : h.coeff (Finsupp.single i 1) = 0 := by
  classical
  rw [pow_two] at hh
  refine Submodule.mul_induction_on hh (fun f hf g hg => ?_) (fun x y hx hy => by simp [hx, hy])
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hsum : x.1 0 + x.1 1 + (x.2 0 + x.2 1) = 1 := by
    have h0 : x.1 0 + x.2 0 = (Finsupp.single i 1) 0 := by rw [← hx]; rfl
    have h1 : x.1 1 + x.2 1 = (Finsupp.single i 1) 1 := by rw [← hx]; rfl
    fin_cases i
    · simp at h0 h1; omega
    · simp at h0 h1; omega
  by_cases hx1 : x.1 0 + x.1 1 = 0
  · have hzero : x.1 = 0 := by
      ext j
      fin_cases j <;> simp <;> omega
    rw [hzero, coeff_zero_of_mem_maxIdeal hf, zero_mul]
  · have hx2 : x.2 0 + x.2 1 = 0 := by omega
    have hzero : x.2 = 0 := by
      ext j
      fin_cases j <;> simp <;> omega
    rw [hzero, coeff_zero_of_mem_maxIdeal hg, mul_zero]

private theorem sub_coeff_zero_mem_maxIdeal {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) :
    f - C (f.coeff 0) ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) R)) := by
  classical
  rw [as_sum (f - C (f.coeff 0))]
  refine Ideal.sum_mem _ fun m hm => ?_
  rw [mem_support_iff] at hm
  have hne : m ≠ 0 := by
    intro h0
    subst h0
    simp [coeff_C] at hm
  have hpos : 1 ≤ m 0 ∨ 1 ≤ m 1 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext j
    fin_cases j <;> simp <;> omega
  rcases hpos with h0 | h1
  · have hsub : (m - Finsupp.single 0 1) + Finsupp.single 0 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h0)
    have hmul : monomial m ((f - C (f.coeff 0)).coeff m) =
        monomial (m - Finsupp.single 0 1) ((f - C (f.coeff 0)).coeff m) * X 0 := by
      rw [X, monomial_mul_monomial, mul_one, hsub]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have hsub : (m - Finsupp.single 1 1) + Finsupp.single 1 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    have hmul : monomial m ((f - C (f.coeff 0)).coeff m) =
        monomial (m - Finsupp.single 1 1) ((f - C (f.coeff 0)).coeff m) * X 1 := by
      rw [X, monomial_mul_monomial, mul_one, hsub]
    rw [hmul]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (X 1))))

/-- For every prime `p`, the quotient `MvPolynomial (Fin 2) (ZMod p) ⧸ (X 0, X 1) ^ 2` is not
a symmetric `ZMod p`-algebra. -/
theorem not_isSymmetricZModAlgebra_mvPolynomial_quot_max_sq (p : ℕ) [Fact p.Prime] :
    ¬ IsSymmetricZModAlgebra p (MvPolynomial (Fin 2) (ZMod p) ⧸
      (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) (ZMod p)))) ^ 2) := by
  rintro ⟨σ, hσ⟩
  let M : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span ({X 0, X 1} : Set _)
  let J : Ideal (MvPolynomial (Fin 2) (ZMod p)) := M ^ 2
  let xbar : MvPolynomial (Fin 2) (ZMod p) ⧸ J := Ideal.Quotient.mk J (X 0)
  let ybar : MvPolynomial (Fin 2) (ZMod p) ⧸ J := Ideal.Quotient.mk J (X 1)
  have hlin : ∀ c₀ c₁ : ZMod p, c₀ • xbar + c₁ • ybar = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ h
    have hmem : (C c₀ * X 0 + C c₁ * X 1 : MvPolynomial (Fin 2) (ZMod p)) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [Algebra.smul_def, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap,
        ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at h
      simpa only [xbar, ybar, map_mul, map_add] using h
    have hc0 : (C c₀ * X 0 + C c₁ * X 1 : MvPolynomial (Fin 2) (ZMod p)).coeff
        (Finsupp.single 0 1) = 0 :=
      coeff_single_of_mem_maxIdeal_sq hmem 0
    have hc1 : (C c₀ * X 0 + C c₁ * X 1 : MvPolynomial (Fin 2) (ZMod p)).coeff
        (Finsupp.single 1 1) = 0 :=
      coeff_single_of_mem_maxIdeal_sq hmem 1
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
      intro heq; have := Finsupp.ext_iff.mp heq 0; simp at this
    rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial, ← lcoeff_apply, map_add, lcoeff_apply,
      lcoeff_apply, coeff_monomial, coeff_monomial] at hc0 hc1
    exact ⟨by simpa [hne01.symm] using hc0, by simpa [hne01] using hc1⟩
  have hmul_const : ∀ u : MvPolynomial (Fin 2) (ZMod p) ⧸ J,
      ∃ a : ZMod p, u * xbar = a • xbar ∧ u * ybar = a • ybar := by
    intro u
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨f.coeff 0, ?_, ?_⟩
    · rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
        ← map_mul, ← map_mul]
      refine Ideal.Quotient.eq.mpr ?_
      have hx0 : X 0 ∈ M := Ideal.subset_span (Set.mem_insert _ _)
      have hsub : f * X 0 - C (f.coeff 0) * X 0 = (f - C (f.coeff 0)) * X 0 := by ring
      dsimp only [J]
      rw [hsub, pow_two]
      exact Ideal.mul_mem_mul (sub_coeff_zero_mem_maxIdeal f) hx0
    · rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
        ← map_mul, ← map_mul]
      refine Ideal.Quotient.eq.mpr ?_
      have hx1 : X 1 ∈ M := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (X 1)))
      have hsub : f * X 1 - C (f.coeff 0) * X 1 = (f - C (f.coeff 0)) * X 1 := by ring
      dsimp only [J]
      rw [hsub, pow_two]
      exact Ideal.mul_mem_mul (sub_coeff_zero_mem_maxIdeal f) hx1
  by_cases hzero : σ xbar = 0 ∧ σ ybar = 0
  · have hI : Ideal.span ({xbar, ybar} : Set (MvPolynomial (Fin 2) (ZMod p) ⧸ J)) = ⊥ := by
      refine hσ _ fun z hz => ?_
      rw [Ideal.mem_span_pair] at hz
      obtain ⟨u, v, rfl⟩ := hz
      obtain ⟨a, hax, _⟩ := hmul_const u
      obtain ⟨b, _, hby⟩ := hmul_const v
      rw [hax, hby, map_add, map_smul, map_smul, hzero.1, hzero.2, smul_zero, smul_zero,
        add_zero]
    have hx_bot : xbar = 0 := Ideal.mem_bot.mp (hI ▸ Ideal.subset_span (Set.mem_insert _ _))
    have h10 : (1 : ZMod p) • xbar + (0 : ZMod p) • ybar = 0 := by
      simp [hx_bot]
    exact one_ne_zero (hlin 1 0 h10).1
  · let w : MvPolynomial (Fin 2) (ZMod p) ⧸ J := (σ xbar) • ybar - (σ ybar) • xbar
    have hI : Ideal.span {w} = ⊥ := by
      refine hσ _ fun z hz => ?_
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [mul_comm]
      obtain ⟨a, hax, hay⟩ := hmul_const u
      have huw : u * w = a • w := by
        calc u * ((σ xbar) • ybar - (σ ybar) • xbar)
            = (σ xbar) • (u * ybar) - (σ ybar) • (u * xbar) := by
                rw [mul_sub, mul_smul_comm, mul_smul_comm]
          _ = (σ xbar) • (a • ybar) - (σ ybar) • (a • xbar) := by rw [hay, hax]
          _ = a • ((σ xbar) • ybar - (σ ybar) • xbar) := by
                rw [smul_sub, smul_comm (σ xbar) a, smul_comm (σ ybar) a]
      rw [huw, map_smul]
      have hσw : σ w = 0 := by
        dsimp [w]
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      rw [hσw, smul_zero]
    have hw_bot : w = 0 := Ideal.mem_bot.mp (hI ▸ Ideal.subset_span (Set.mem_singleton w))
    have hcomb : (-σ ybar) • xbar + (σ xbar) • ybar = 0 := by
      rw [add_comm, neg_smul, ← sub_eq_add_neg]
      exact hw_bot
    have hxy := hlin (-σ ybar) (σ xbar) hcomb
    exact hzero ⟨hxy.2, neg_eq_zero.mp hxy.1⟩

end Counterexample

/-! ### Monic Polynomial Quotients, Galois Rings, and Universal Quotient Theorem -/

section Extensions

open Polynomial

/-- If `R` is a finite commutative ring and `f : R[X]` is monic, then `AdjoinRoot f` is
finite. -/
theorem finite_adjoinRoot_of_monic {R : Type*} [CommRing R] [Finite R] {f : R[X]}
    (hf : f.Monic) : Finite (AdjoinRoot f) := by
  have := hf.finite_adjoinRoot
  exact Module.finite_of_finite R

/-- If `R` is a symmetric `ZMod n`-algebra and `f : R[X]` is monic, then `AdjoinRoot f` is a
symmetric `ZMod n`-algebra. -/
theorem isSymmetricZModAlgebra_adjoinRoot {n : ℕ} {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (hR : IsSymmetricZModAlgebra n R) {f : R[X]} (hf : f.Monic) :
    IsSymmetricZModAlgebra n (AdjoinRoot f) := by
  obtain ⟨ψ, hψ⟩ := hR
  refine ⟨ψ.comp ((AdjoinRoot.lastCoeff hf).restrictScalars (ZMod n)), ?_⟩
  rw [isNonDegenerateFunctional_iff_forall_mul_eq_zero] at hψ ⊢
  intro a ha
  have hlast : ∀ c : AdjoinRoot f, AdjoinRoot.lastCoeff hf (c * a) = 0 := by
    intro c
    refine hψ _ fun r => ?_
    have h := ha (AdjoinRoot.of f r * c)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars] at h
    rw [mul_assoc, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul,
      smul_eq_mul] at h
    exact h
  exact (AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff hf).isFrobeniusFunctional
    |>.eq_zero_of_forall_right hlast

/-- For a prime `p`, positive `k`, and monic polynomial `f : (ZMod (p ^ k))[X]`, the Galois ring
`AdjoinRoot f` is a finite symmetric `ZMod (p ^ k)`-algebra. -/
theorem isSymmetricZModAlgebra_galoisRing {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {f : (ZMod (p ^ k))[X]} (hf : f.Monic) :
    Finite (AdjoinRoot f) ∧ IsSymmetricZModAlgebra (p ^ k) (AdjoinRoot f) := by
  have : NeZero (p ^ k) :=
    ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (Nat.one_lt_pow hk.ne' hp.one_lt))⟩
  exact ⟨finite_adjoinRoot_of_monic hf,
    isSymmetricZModAlgebra_adjoinRoot (isSymmetricZModAlgebra_zmod (p ^ k)) hf⟩

private lemma exists_symmetricZModAlgebra_surjective_aux (n : ℕ) [NeZero n] {T : Type*}
    [CommRing T] [Finite T] [Algebra (ZMod n) T] :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (_ : Algebra (ZMod n) R),
      IsSymmetricZModAlgebra n R ∧ ∃ π : R →+* T, Function.Surjective π := by
  classical
  have := Fintype.ofFinite T
  have hind : ∀ s : Finset T,
      ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (_ : Algebra (ZMod n) R),
        IsSymmetricZModAlgebra n R ∧
        ∃ φ : R →ₐ[ZMod n] T, φ.range = Algebra.adjoin (ZMod n) (s : Set T) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨ZMod n, inferInstance, inferInstance, inferInstance,
        isSymmetricZModAlgebra_zmod n, Algebra.ofId (ZMod n) T, ?_⟩
      simp
    | @insert t s _ ih =>
      obtain ⟨R, hCR, hFin, hAlg, hsym, φ, hrange⟩ := ih
      have hcard_lt : Fintype.card T < Fintype.card (Fin (Fintype.card T + 1)) := by
        simp
      obtain ⟨a, b, hab, hpow⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (Fintype.card T + 1) => t ^ (j : ℕ))
          hcard_lt
      have hlt : (a : ℕ) < (b : ℕ) ∨ (b : ℕ) < (a : ℕ) := lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
      obtain ⟨i, j, hij, ht_eq⟩ : ∃ i j : ℕ, i < j ∧ t ^ j = t ^ i := by
        rcases hlt with h | h
        · exact ⟨a, b, h, hpow.symm⟩
        · exact ⟨b, a, h, hpow⟩
      let f : R[X] := X ^ j - X ^ i
      have hf_monic : f.Monic :=
        monic_X_pow_sub ((degree_X_pow_le i).trans_lt (Nat.cast_lt.mpr hij))
      have heval : f.eval₂ φ t = 0 := by
        simp [f, eval₂_sub, eval₂_X_pow, ht_eq]
      let φ' : AdjoinRoot f →ₐ[ZMod n] T := AdjoinRoot.liftAlgHom f φ t heval
      have hrange' : φ'.range = Algebra.adjoin (ZMod n) ((insert t s : Finset T) : Set T) := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          change φ' z ∈ Algebra.adjoin (ZMod n) ((insert t s : Finset T) : Set T)
          induction z using AdjoinRoot.induction_on with
          | ih p =>
            rw [AdjoinRoot.liftAlgHom_mk]
            induction p using Polynomial.induction_on with
            | C r =>
              rw [eval₂_C]
              have hmem : φ r ∈ φ.range := ⟨r, rfl⟩
              rw [hrange] at hmem
              exact Algebra.adjoin_mono (Finset.coe_subset.mpr (Finset.subset_insert t s)) hmem
            | add p q ihp ihq =>
              rw [eval₂_add]
              exact Subalgebra.add_mem _ ihp ihq
            | monomial k r _ =>
              rw [eval₂_mul, eval₂_C, eval₂_X_pow]
              have hr_mem : φ r ∈ φ.range := ⟨r, rfl⟩
              rw [hrange] at hr_mem
              have h1 : φ r ∈ Algebra.adjoin (ZMod n) ((insert t s : Finset T) : Set T) :=
                Algebra.adjoin_mono (Finset.coe_subset.mpr (Finset.subset_insert t s)) hr_mem
              have ht_mem : t ∈ Algebra.adjoin (ZMod n) ((insert t s : Finset T) : Set T) :=
                Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self t s))
              exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ ht_mem (k + 1))
        · rw [Algebra.adjoin_le_iff]
          intro x hx
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hxs
          · exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
          · have hx_mem : x ∈ φ.range := by
              rw [hrange]
              exact Algebra.subset_adjoin hxs
            obtain ⟨r, rfl⟩ := hx_mem
            exact ⟨AdjoinRoot.of f r, AdjoinRoot.liftAlgHom_of _ _ _ _ _⟩
      exact ⟨AdjoinRoot f, inferInstance, finite_adjoinRoot_of_monic hf_monic, inferInstance,
        isSymmetricZModAlgebra_adjoinRoot hsym hf_monic, φ', hrange'⟩
  obtain ⟨R, _, _, _, hsym, φ, hrange⟩ := hind Finset.univ
  refine ⟨R, inferInstance, inferInstance, inferInstance, hsym, φ.toRingHom, ?_⟩
  rw [Finset.coe_univ, Algebra.adjoin_univ] at hrange
  intro y
  have hy : y ∈ φ.range := hrange ▸ Algebra.mem_top
  exact hy

/-- Every finite commutative ring `T` is a quotient of a finite symmetric `ZMod n`-algebra for
some `n > 0`. -/
theorem exists_symmetricZModAlgebra_surjective {T : Type*} [CommRing T] [Finite T] :
    ∃ (n : ℕ) (_ : 0 < n) (_ : NeZero n) (R : Type) (_ : CommRing R) (_ : Finite R)
      (_ : Algebra (ZMod n) R), IsSymmetricZModAlgebra n R ∧
      ∃ π : R →+* T, Function.Surjective π := by
  have := Fintype.ofFinite T
  let n : ℕ := Nat.card T
  have hn_pos : 0 < n := Nat.card_pos
  have hn_nz : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hcard : (n : T) = 0 := by
    simp [n, Nat.card_eq_fintype_card]
  have _ : Algebra (ZMod n) T := ZMod.algebra' T (ringChar T) (ringChar.dvd hcard)
  obtain ⟨R, _, _, _, hsym, π, hsurj⟩ := exists_symmetricZModAlgebra_surjective_aux n (T := T)
  exact ⟨n, hn_pos, hn_nz, R, inferInstance, inferInstance, inferInstance, hsym, π, hsurj⟩

end Extensions

end Papers.arxiv_2503_04086
