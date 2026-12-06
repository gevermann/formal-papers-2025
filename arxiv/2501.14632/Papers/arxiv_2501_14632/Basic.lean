/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Javan, Ahmad Moussavi, Peter Danchev,
   "Generalizing Semi-$n$-Potent Rings", arXiv:2501.14632v1, https://arxiv.org/abs/2501.14632.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Idempotents.UniquelyClean
public import PaperLib.RingTheory.Jacobson.DeltaSubring

/-!
# Strongly Δ-Tripotent Rings: Foundations and Basic Properties (`arXiv:2501.14632v1`)

This module formalizes Sections 1 and 2 (excluding skew-polynomial extensions) of Arash Javan,
Ahmad Moussavi, and Peter Danchev, *Generalizing Semi-$n$-Potent Rings* (`arXiv:2501.14632v1`).

For an associative unital ring `R` (not assumed commutative), an element `e : R` is *tripotent*
(`IsTripotentElem e`) if `e ^ 3 = e`. An element `a : R` admits a *strongly Δ-tripotent* (SDT)
representation (`Ring.IsSDTRep a e d`) if `a = e + d` with `e` tripotent, `d ∈ Ring.deltaSubring R`,
and `Commute e d`. Replacing tripotent with idempotent (`IsIdempotentElem e`) yields *strongly
Δ-idempotent* (SDI) representations (`Ring.IsSDIRep`) and SDI rings (`Ring.IsSDIRing`). We also
record strongly `2`-nil-clean (`Ring.IsStronglyTwoNilClean`) and semi-tripotent
(`Ring.IsSemiTripotent`) rings as introduced in Section 1.

## Main declarations

* `IsTripotentElem`, `isTripotentElem_def`, `isTripotentElem_iff`, `IsTripotentElem.zero`,
  `IsTripotentElem.one`, `IsTripotentElem.neg`, `IsTripotentElem.of_isIdempotentElem`,
  `IsTripotentElem.isIdempotentElem_sq`, `IsTripotentElem.isIdempotentElem_mul_self`,
  `IsTripotentElem.mul_sq`, `IsTripotentElem.sq_mul`, `IsTripotentElem.map`:
  tripotent elements in monoids and rings.
* `Ring.IsSDTRep`, `Ring.IsSDTElem`, `Ring.IsSDTRing`, `Ring.IsSDIRep`, `Ring.IsSDIElem`,
  `Ring.IsSDIRing`, `Ring.IsSDIRing.toIsSDTRing`, `Ring.IsStronglyTwoNilClean`,
  `Ring.IsSemiTripotent`, together with `_def`/`_iff` characterizations and isomorphism/product
  transfers (`RingEquiv.isSDTRing_iff`, `Prod.isSDTRing_iff`, `Pi.isSDTRing_iff`,
  `RingEquiv.isSDIRing_iff`, `Prod.isSDIRing_iff`, `Pi.isSDIRing_iff`).
* `Ring.IsSDTRing.quotient_of_le_jacobson`, `Int.not_isSDTRing`,
  `Int.lemma_zero_part_two_counterexample`: quotient permanence under ideals in `Ring.jacobson`
  and counterexample when the ambient SDT assumption is omitted.
* `IsTripotentElem.isUnit_one_sub_sq_add`, `IsTripotentElem.isUnit_one_sub_sq_sub`,
  `IsTripotentElem.mem_deltaSubring_lemma_one`, `Ring.IsSDTRing.mem_deltaSubring_of_sq_mem`,
  `Ring.IsSDTRing.sub_pow_three_mem_deltaSubring`, `Polynomial.not_isSDTRing`,
  `Polynomial.subsingleton_counterexample`:
  Δ-closure properties of tripotents, square-root closure in `Δ(R)`, `a - a ^ 3 ∈ Δ(R)`, and
  non-SDT witness `Polynomial R` (with `ZMod 1` subsingleton counterexample).
* `Ring.IsSDTRing.isReduced_quotient_jacobson`, `Ring.IsSDTRing.six_mem_jacobson`,
  `Ring.IsSDTRing.isUnit_two_iff_three_mem_jacobson`,
  `Ring.IsSDTRing.isUnit_three_iff_two_mem_jacobson`,
  `Ring.IsSDTRing.isUnit_two_three_jacobson_iff`,
  `Ring.IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two`,
  `Ring.IsSDTRing.isSDIElem_of_isUnit_three`, `Ring.IsSDTRing.isSDIRing_of_isUnit_three`:
  reducedness of `R ⧸ Ring.jacobson R`, `(6 : R) ∈ Ring.jacobson R`, `2`-and-`3` unit/Jacobson
  equivalences, `Δ(R) = J(R)` when `2` is a unit, and SDI reduction when `3` is a unit.
* `Ring.IsSDIRing.toIsDeltaURing`, `Ring.isDeltaURing_iff_sum_units_and_eq`,
  `Ring.isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral`:
  ΔU property of SDI rings, sum-of-units characterization, and uniquely clean equivalence.
* `ZMod.isSDTRing_two`, `ZMod.isSDTRing_three`, `ZMod.isSDTRing_four`, `ZMod.isSDTRing_nine`,
  `ZMod.isSDTRing_six`, `ZMod.not_isSDIRing_three`, `ZMod.not_isSDIRing_nine`:
  concrete non-vacuity and separation witnesses.

## Source correspondence

In `main.tex` (Sections 1 and 2):

* Main definition (`main.tex:243`): `IsTripotentElem`, `Ring.IsSDTRep`, `Ring.IsSDTElem`,
  `Ring.IsSDTRing`, `Ring.IsStronglyTwoNilClean`, `Ring.IsSemiTripotent`.
* Lemma 2.1(1) (`main.tex:254`): `Pi.isSDTRing_iff`, `Pi.instIsSDTRing`.
* Lemma 2.1(2) (`main.tex:256`, repaired): `Ring.IsSDTRing.quotient_of_le_jacobson`,
  `Int.not_isSDTRing`, `Int.lemma_zero_part_two_counterexample`.
* Lemma 2.2 (`main.tex:261–263`): `IsTripotentElem.isUnit_one_sub_sq_add`,
  `IsTripotentElem.isUnit_one_sub_sq_sub`, `IsTripotentElem.mem_deltaSubring_lemma_one` (and
  component dot-lemmas).
* Lemma 2.3 (`main.tex:269–271`): `Ring.IsSDTElem.mem_deltaSubring_of_sq_mem`,
  `Ring.IsSDTRing.mem_deltaSubring_of_sq_mem`.
* Lemma 2.4 (`main.tex:277–279`): `Ring.IsSDTRing.sub_pow_three_mem_deltaSubring`.
* Example 2.5 (`main.tex:321–323`): `Polynomial.not_isSDTRing`,
  `Polynomial.subsingleton_counterexample`.
* Lemma 2.9 (`main.tex:380–382`): `Ring.IsSDTRing.isReduced_quotient_jacobson`.
* Lemma 2.10 (`main.tex:425–427`): `Ring.IsSDTRing.six_mem_jacobson`.
* Corollary 2.11 (`main.tex:443–449`): `Ring.IsSDTRing.isUnit_two_iff_three_mem_jacobson`,
  `Ring.IsSDTRing.isUnit_three_iff_two_mem_jacobson`,
  `Ring.IsSDTRing.isUnit_two_three_jacobson_iff`.
* Proposition 2.12 (`main.tex:457–459`): `Ring.IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two`.
* Proposition 2.13 (`main.tex:470–472`): `Ring.IsSDTRing.isSDIElem_of_isUnit_three`,
  `Ring.IsSDTRing.isSDIRing_of_isUnit_three`.
* SDI definition & Lemma 2.14 (`main.tex:480–492`): `Ring.IsSDIRep`, `Ring.IsSDIElem`,
  `Ring.IsSDIRing`, `Ring.IsSDIRing.toIsSDTRing`, `Ring.IsSDIRing.toIsDeltaURing`.
* Lemma 2.15 (`main.tex:494–496`): `Ring.isDeltaURing_iff_sum_units_and_eq`.
* Corollary 2.16 (`main.tex:504–510`):
  `Ring.isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral`.
-/

public section

namespace Papers.arxiv_2501_14632

open Ring Polynomial

/-! ### 1. Tripotent Elements -/

section Tripotent

/-- An element `e` of a monoid `M` is *tripotent* if `e ^ 3 = e`. -/
@[expose] def IsTripotentElem {M : Type*} [Monoid M] (e : M) : Prop :=
  e ^ 3 = e

/-- Definitional equality for `IsTripotentElem`. -/
theorem isTripotentElem_def {M : Type*} [Monoid M] (e : M) :
    IsTripotentElem e = (e ^ 3 = e) :=
  rfl

/-- Unfolding characterization of `IsTripotentElem`. -/
@[simp, grind =]
theorem isTripotentElem_iff {M : Type*} [Monoid M] {e : M} :
    IsTripotentElem e ↔ e ^ 3 = e :=
  Iff.rfl

namespace IsTripotentElem

/-- Equational form `e ^ 3 = e` of `IsTripotentElem e`. -/
theorem eq {M : Type*} [Monoid M] {e : M} (he : IsTripotentElem e) : e ^ 3 = e :=
  he

/-- `0` is tripotent in any monoid with zero. -/
theorem zero {M : Type*} [MonoidWithZero M] : IsTripotentElem (0 : M) := by
  rw [isTripotentElem_iff, zero_pow (by decide : 3 ≠ 0)]

/-- `1` is tripotent in any monoid. -/
theorem one {M : Type*} [Monoid M] : IsTripotentElem (1 : M) := by
  rw [isTripotentElem_iff, one_pow]

/-- Negation preserves tripotent elements in any monoid with distributive negation. -/
theorem neg {M : Type*} [Monoid M] [HasDistribNeg M] {e : M} (he : IsTripotentElem e) :
    IsTripotentElem (-e) := by
  rw [isTripotentElem_iff, Odd.neg_pow (by decide : Odd 3), he.eq]

/-- Every idempotent element is tripotent. -/
theorem of_isIdempotentElem {M : Type*} [Monoid M] {e : M} (he : IsIdempotentElem e) :
    IsTripotentElem e :=
  he.pow_succ_eq 2

/-- The square `e ^ 2` of a tripotent element `e` is idempotent. -/
theorem isIdempotentElem_sq {M : Type*} [Monoid M] {e : M} (he : IsTripotentElem e) :
    IsIdempotentElem (e ^ 2) := by
  rw [IsIdempotentElem, ← pow_add, show (2 : ℕ) + 2 = 3 + 1 by decide, pow_succ', he.eq, ← sq]

/-- The product `e * e` of a tripotent element `e` with itself is idempotent. -/
theorem isIdempotentElem_mul_self {M : Type*} [Monoid M] {e : M} (he : IsTripotentElem e) :
    IsIdempotentElem (e * e) := by
  simpa only [← sq] using he.isIdempotentElem_sq

/-- Left multiplication of `e ^ 2` by a tripotent element `e` returns `e`. -/
theorem mul_sq {M : Type*} [Monoid M] {e : M} (he : IsTripotentElem e) : e * e ^ 2 = e := by
  rw [← pow_succ', he.eq]

/-- Right multiplication of `e ^ 2` by a tripotent element `e` returns `e`. -/
theorem sq_mul {M : Type*} [Monoid M] {e : M} (he : IsTripotentElem e) : e ^ 2 * e = e := by
  rw [← pow_succ, he.eq]

/-- Monoid homomorphisms preserve tripotent elements. -/
theorem map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    {e : M} (he : IsTripotentElem e) (f : F) : IsTripotentElem (f e) := by
  rw [isTripotentElem_iff, ← map_pow, he.eq]

/-- Injective monoid homomorphisms preserve and reflect tripotent elements. -/
theorem map_iff {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    {f : F} (hf : Function.Injective f) {e : M} : IsTripotentElem (f e) ↔ IsTripotentElem e := by
  simp only [isTripotentElem_iff, ← map_pow, hf.eq_iff]

end IsTripotentElem

end Tripotent

namespace Prod

/-- An element of `M × N` is tripotent if and only if both coordinates are tripotent. -/
theorem isTripotentElem_iff {M N : Type*} [Monoid M] [Monoid N] {e : M × N} :
    IsTripotentElem e ↔ IsTripotentElem e.1 ∧ IsTripotentElem e.2 := by
  simp only [Papers.arxiv_2501_14632.isTripotentElem_iff, Prod.ext_iff]
  rfl

end Prod

namespace Pi

/-- A dependent tuple `e : ∀ i, M i` is tripotent if and only if every coordinate is tripotent. -/
theorem isTripotentElem_iff {I : Type*} {M : I → Type*} [∀ i, Monoid (M i)] {e : ∀ i, M i} :
    IsTripotentElem e ↔ ∀ i, IsTripotentElem (e i) := by
  simp only [Papers.arxiv_2501_14632.isTripotentElem_iff, funext_iff, Pi.pow_apply]

end Pi

/-! ### 2. SDT, SDI, Strongly 2-Nil-Clean, and Semi-Tripotent Definitions -/

namespace Ring

section Definitions

variable {R : Type*} [Ring R]

/-- A pair `(e, d)` gives a *strongly Δ-tripotent* (SDT) representation of `a : R` if `e` is
tripotent, `d ∈ Ring.deltaSubring R`, `Commute e d`, and `a = e + d`. -/
@[expose] def IsSDTRep (a e d : R) : Prop :=
  IsTripotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d

/-- Definitional equality for `Ring.IsSDTRep`. -/
theorem isSDTRep_def (a e d : R) :
    IsSDTRep a e d = (IsTripotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d) :=
  rfl

/-- Unfolding characterization of `Ring.IsSDTRep`. -/
@[grind =]
theorem isSDTRep_iff {a e d : R} :
    IsSDTRep a e d ↔ IsTripotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d :=
  Iff.rfl

/-- An element `a : R` is *strongly Δ-tripotent* (an SDT element) if it admits an SDT
representation `a = e + d`. -/
@[expose] def IsSDTElem (a : R) : Prop :=
  ∃ e d : R, IsSDTRep a e d

/-- Definitional equality for `Ring.IsSDTElem`. -/
theorem isSDTElem_def (a : R) : IsSDTElem a = (∃ e d : R, IsSDTRep a e d) :=
  rfl

/-- Unfolding characterization of `Ring.IsSDTElem`. -/
@[grind =]
theorem isSDTElem_iff {a : R} : IsSDTElem a ↔ ∃ e d : R, IsSDTRep a e d :=
  Iff.rfl

variable (R) in
/-- An associative unital ring `R` is a *strongly Δ-tripotent* (SDT) ring if every element of `R`
admits an SDT representation. -/
class IsSDTRing : Prop where
  /-- Every element of `R` admits an SDT representation. -/
  isSDTElem : ∀ a : R, IsSDTElem a

variable (R) in
/-- Definitional characterization of `Ring.IsSDTRing`. -/
theorem isSDTRing_def : IsSDTRing R ↔ ∀ a : R, IsSDTElem a :=
  ⟨fun h ↦ h.isSDTElem, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsSDTRing`. -/
@[grind =]
theorem isSDTRing_iff : IsSDTRing R ↔ ∀ a : R, IsSDTElem a :=
  ⟨fun h ↦ h.isSDTElem, fun h ↦ ⟨h⟩⟩

/-- A pair `(e, d)` gives a *strongly Δ-idempotent* (SDI) representation of `a : R` if `e` is
idempotent, `d ∈ Ring.deltaSubring R`, `Commute e d`, and `a = e + d`. -/
@[expose] def IsSDIRep (a e d : R) : Prop :=
  IsIdempotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d

/-- Definitional equality for `Ring.IsSDIRep`. -/
theorem isSDIRep_def (a e d : R) :
    IsSDIRep a e d = (IsIdempotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d) :=
  rfl

/-- Unfolding characterization of `Ring.IsSDIRep`. -/
@[grind =]
theorem isSDIRep_iff {a e d : R} :
    IsSDIRep a e d ↔ IsIdempotentElem e ∧ d ∈ deltaSubring R ∧ Commute e d ∧ a = e + d :=
  Iff.rfl

/-- An element `a : R` is *strongly Δ-idempotent* (an SDI element) if it admits an SDI
representation `a = e + d`. -/
@[expose] def IsSDIElem (a : R) : Prop :=
  ∃ e d : R, IsSDIRep a e d

/-- Definitional equality for `Ring.IsSDIElem`. -/
theorem isSDIElem_def (a : R) : IsSDIElem a = (∃ e d : R, IsSDIRep a e d) :=
  rfl

/-- Unfolding characterization of `Ring.IsSDIElem`. -/
@[grind =]
theorem isSDIElem_iff {a : R} : IsSDIElem a ↔ ∃ e d : R, IsSDIRep a e d :=
  Iff.rfl

variable (R) in
/-- An associative unital ring `R` is a *strongly Δ-idempotent* (SDI) ring if every element of `R`
admits an SDI representation. -/
class IsSDIRing : Prop where
  /-- Every element of `R` admits an SDI representation. -/
  isSDIElem : ∀ a : R, IsSDIElem a

variable (R) in
/-- Definitional characterization of `Ring.IsSDIRing`. -/
theorem isSDIRing_def : IsSDIRing R ↔ ∀ a : R, IsSDIElem a :=
  ⟨fun h ↦ h.isSDIElem, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsSDIRing`. -/
@[grind =]
theorem isSDIRing_iff : IsSDIRing R ↔ ∀ a : R, IsSDIElem a :=
  ⟨fun h ↦ h.isSDIElem, fun h ↦ ⟨h⟩⟩

/-- Every SDI representation is an SDT representation. -/
theorem IsSDIRep.isSDTRep {a e d : R} (h : IsSDIRep a e d) : IsSDTRep a e d :=
  ⟨IsTripotentElem.of_isIdempotentElem h.1, h.2⟩

/-- Every SDI element is an SDT element. -/
theorem IsSDIElem.isSDTElem {a : R} (h : IsSDIElem a) : IsSDTElem a :=
  let ⟨e, d, hed⟩ := h
  ⟨e, d, hed.isSDTRep⟩

/-- Every SDI ring is an SDT ring. -/
instance (priority := 100) IsSDIRing.toIsSDTRing [IsSDIRing R] : IsSDTRing R where
  isSDTElem a := (IsSDIRing.isSDIElem a).isSDTElem

variable (R) in
/-- A ring `R` is *strongly 2-nil-clean* if every element of `R` can be written as `e + n` where
`e` is tripotent, `n` is nilpotent, and `Commute e n`. -/
class IsStronglyTwoNilClean : Prop where
  /-- Every element of `R` decomposes as a commuting sum of a tripotent and a nilpotent. -/
  exists_decomp :
    ∀ a : R, ∃ e n : R, IsTripotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ a = e + n

variable (R) in
/-- Definitional characterization of `Ring.IsStronglyTwoNilClean`. -/
theorem isStronglyTwoNilClean_def :
    IsStronglyTwoNilClean R ↔
      ∀ a : R, ∃ e n : R, IsTripotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ a = e + n :=
  ⟨fun h ↦ h.exists_decomp, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsStronglyTwoNilClean`. -/
@[grind =]
theorem isStronglyTwoNilClean_iff :
    IsStronglyTwoNilClean R ↔
      ∀ a : R, ∃ e n : R, IsTripotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ a = e + n :=
  ⟨fun h ↦ h.exists_decomp, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *semi-tripotent* if every element of `R` can be written as `e + j` where `e` is
tripotent and `j ∈ Ring.jacobson R`. -/
class IsSemiTripotent : Prop where
  /-- Every element of `R` decomposes as a sum of a tripotent and an element of
  `Ring.jacobson R`. -/
  exists_decomp : ∀ a : R, ∃ e j : R, IsTripotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j

variable (R) in
/-- Definitional characterization of `Ring.IsSemiTripotent`. -/
theorem isSemiTripotent_def :
    IsSemiTripotent R ↔
      ∀ a : R, ∃ e j : R, IsTripotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j :=
  ⟨fun h ↦ h.exists_decomp, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsSemiTripotent`. -/
@[grind =]
theorem isSemiTripotent_iff :
    IsSemiTripotent R ↔
      ∀ a : R, ∃ e j : R, IsTripotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j :=
  ⟨fun h ↦ h.exists_decomp, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton ring is vacuously an SDI ring. -/
instance instIsSDIRingOfSubsingleton [Subsingleton R] : IsSDIRing R where
  isSDIElem _ :=
    ⟨0, 0, IsIdempotentElem.zero, (deltaSubring R).zero_mem, Commute.zero_left 0,
      Subsingleton.elim _ _⟩

/-- Every subsingleton ring is vacuously strongly `2`-nil-clean. -/
instance instIsStronglyTwoNilCleanOfSubsingleton [Subsingleton R] : IsStronglyTwoNilClean R where
  exists_decomp _ :=
    ⟨0, 0, IsTripotentElem.zero, IsNilpotent.zero, Commute.zero_left 0, Subsingleton.elim _ _⟩

/-- Every subsingleton ring is vacuously semi-tripotent. -/
instance instIsSemiTripotentOfSubsingleton [Subsingleton R] : IsSemiTripotent R where
  exists_decomp _ :=
    ⟨0, 0, IsTripotentElem.zero, (Ring.jacobson R).zero_mem, Subsingleton.elim _ _⟩

end Definitions

end Ring

/-! ### 3. Isomorphism and Product Transfers -/

namespace RingEquiv

variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect `Ring.IsSDTRep`. -/
theorem isSDTRep_iff (σ : R ≃+* S) {a e d : R} :
    Ring.IsSDTRep (σ a) (σ e) (σ d) ↔ Ring.IsSDTRep a e d := by
  simp only [Ring.isSDTRep_iff, σ.mem_deltaSubring_iff]
  refine ⟨fun ⟨he, hd, hcomm, ha⟩ ↦ ⟨?_, hd, ?_, ?_⟩, fun ⟨he, hd, hcomm, ha⟩ ↦
      ⟨he.map σ, hd, hcomm.map σ, by rw [ha, map_add]⟩⟩
  · exact (IsTripotentElem.map_iff σ.injective).mp he
  · exact σ.injective (by simpa only [map_mul] using hcomm.eq)
  · exact σ.injective (by simpa only [map_add] using ha)

/-- Ring isomorphisms preserve and reflect `Ring.IsSDTElem`. -/
theorem isSDTElem_iff (σ : R ≃+* S) {a : R} :
    Ring.IsSDTElem (σ a) ↔ Ring.IsSDTElem a := by
  simp only [Ring.isSDTElem_iff]
  refine ⟨fun ⟨e, d, h⟩ ↦ ⟨σ.symm e, σ.symm d, ?_⟩, fun ⟨e, d, h⟩ ↦
      ⟨σ e, σ d, (RingEquiv.isSDTRep_iff σ).mpr h⟩⟩
  rw [← RingEquiv.isSDTRep_iff σ, σ.apply_symm_apply, σ.apply_symm_apply]
  exact h

/-- Ring isomorphisms preserve and reflect `Ring.IsSDTRing`. -/
theorem isSDTRing_iff (σ : R ≃+* S) :
    Ring.IsSDTRing R ↔ Ring.IsSDTRing S := by
  simp only [Ring.isSDTRing_iff]
  exact ⟨fun h y ↦ σ.apply_symm_apply y ▸ (RingEquiv.isSDTElem_iff σ).mpr (h (σ.symm y)),
    fun h x ↦ (RingEquiv.isSDTElem_iff σ).mp (h (σ x))⟩

/-- Ring isomorphisms preserve and reflect `Ring.IsSDIRep`. -/
theorem isSDIRep_iff (σ : R ≃+* S) {a e d : R} :
    Ring.IsSDIRep (σ a) (σ e) (σ d) ↔ Ring.IsSDIRep a e d := by
  simp only [Ring.isSDIRep_iff, σ.mem_deltaSubring_iff]
  refine ⟨fun ⟨he, hd, hcomm, ha⟩ ↦ ⟨?_, hd, ?_, ?_⟩, fun ⟨he, hd, hcomm, ha⟩ ↦
      ⟨he.map σ, hd, hcomm.map σ, by rw [ha, map_add]⟩⟩
  · exact σ.injective (by simpa only [map_mul] using he.eq)
  · exact σ.injective (by simpa only [map_mul] using hcomm.eq)
  · exact σ.injective (by simpa only [map_add] using ha)

/-- Ring isomorphisms preserve and reflect `Ring.IsSDIElem`. -/
theorem isSDIElem_iff (σ : R ≃+* S) {a : R} :
    Ring.IsSDIElem (σ a) ↔ Ring.IsSDIElem a := by
  simp only [Ring.isSDIElem_iff]
  refine ⟨fun ⟨e, d, h⟩ ↦ ⟨σ.symm e, σ.symm d, ?_⟩, fun ⟨e, d, h⟩ ↦
      ⟨σ e, σ d, (RingEquiv.isSDIRep_iff σ).mpr h⟩⟩
  rw [← RingEquiv.isSDIRep_iff σ, σ.apply_symm_apply, σ.apply_symm_apply]
  exact h

/-- Ring isomorphisms preserve and reflect `Ring.IsSDIRing`. -/
theorem isSDIRing_iff (σ : R ≃+* S) :
    Ring.IsSDIRing R ↔ Ring.IsSDIRing S := by
  simp only [Ring.isSDIRing_iff]
  exact ⟨fun h y ↦ σ.apply_symm_apply y ▸ (RingEquiv.isSDIElem_iff σ).mpr (h (σ.symm y)),
    fun h x ↦ (RingEquiv.isSDIElem_iff σ).mp (h (σ x))⟩

end RingEquiv

namespace Prod

variable {R S : Type*} [Ring R] [Ring S]

/-- Coordinatewise characterization of `Ring.IsSDTRep` on `R × S`. -/
theorem isSDTRep_iff {a e d : R × S} :
    Ring.IsSDTRep a e d ↔ Ring.IsSDTRep a.1 e.1 d.1 ∧ Ring.IsSDTRep a.2 e.2 d.2 := by
  simp only [Ring.isSDTRep_iff, Prod.isTripotentElem_iff, Prod.mem_deltaSubring_iff,
    Commute, SemiconjBy, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add]
  tauto

/-- Coordinatewise characterization of `Ring.IsSDTElem` on `R × S`. -/
theorem isSDTElem_iff {a : R × S} :
    Ring.IsSDTElem a ↔ Ring.IsSDTElem a.1 ∧ Ring.IsSDTElem a.2 := by
  simp only [Ring.isSDTElem_iff, Prod.isSDTRep_iff]
  refine ⟨fun ⟨e, d, h1, h2⟩ ↦ ⟨⟨e.1, d.1, h1⟩, ⟨e.2, d.2, h2⟩⟩,
    fun ⟨⟨e₁, d₁, h1⟩, ⟨e₂, d₂, h2⟩⟩ ↦ ⟨(e₁, e₂), (d₁, d₂), h1, h2⟩⟩

/-- Binary products of SDT rings are SDT rings. -/
instance instIsSDTRing [Ring.IsSDTRing R] [Ring.IsSDTRing S] : Ring.IsSDTRing (R × S) where
  isSDTElem a := Prod.isSDTElem_iff.mpr
    ⟨Ring.IsSDTRing.isSDTElem a.1, Ring.IsSDTRing.isSDTElem a.2⟩

/-- A binary product `R × S` is an SDT ring if and only if both `R` and `S` are SDT rings. -/
@[simp, grind =]
theorem isSDTRing_iff :
    Ring.IsSDTRing (R × S) ↔ Ring.IsSDTRing R ∧ Ring.IsSDTRing S := by
  refine ⟨fun h ↦ ⟨Ring.isSDTRing_iff.mpr fun r ↦ ?_, Ring.isSDTRing_iff.mpr fun s ↦ ?_⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact (Prod.isSDTElem_iff.mp (h.isSDTElem (r, (0 : S)))).1
  · exact (Prod.isSDTElem_iff.mp (h.isSDTElem ((0 : R), s))).2

/-- Coordinatewise characterization of `Ring.IsSDIRep` on `R × S`. -/
theorem isSDIRep_iff {a e d : R × S} :
    Ring.IsSDIRep a e d ↔ Ring.IsSDIRep a.1 e.1 d.1 ∧ Ring.IsSDIRep a.2 e.2 d.2 := by
  simp only [Ring.isSDIRep_iff, IsIdempotentElem, Prod.mem_deltaSubring_iff,
    Commute, SemiconjBy, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add]
  tauto

/-- Coordinatewise characterization of `Ring.IsSDIElem` on `R × S`. -/
theorem isSDIElem_iff {a : R × S} :
    Ring.IsSDIElem a ↔ Ring.IsSDIElem a.1 ∧ Ring.IsSDIElem a.2 := by
  simp only [Ring.isSDIElem_iff, Prod.isSDIRep_iff]
  refine ⟨fun ⟨e, d, h1, h2⟩ ↦ ⟨⟨e.1, d.1, h1⟩, ⟨e.2, d.2, h2⟩⟩,
    fun ⟨⟨e₁, d₁, h1⟩, ⟨e₂, d₂, h2⟩⟩ ↦ ⟨(e₁, e₂), (d₁, d₂), h1, h2⟩⟩

/-- Binary products of SDI rings are SDI rings. -/
instance instIsSDIRing [Ring.IsSDIRing R] [Ring.IsSDIRing S] : Ring.IsSDIRing (R × S) where
  isSDIElem a := Prod.isSDIElem_iff.mpr
    ⟨Ring.IsSDIRing.isSDIElem a.1, Ring.IsSDIRing.isSDIElem a.2⟩

/-- A binary product `R × S` is an SDI ring if and only if both `R` and `S` are SDI rings. -/
@[simp, grind =]
theorem isSDIRing_iff :
    Ring.IsSDIRing (R × S) ↔ Ring.IsSDIRing R ∧ Ring.IsSDIRing S := by
  refine ⟨fun h ↦ ⟨Ring.isSDIRing_iff.mpr fun r ↦ ?_, Ring.isSDIRing_iff.mpr fun s ↦ ?_⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact (Prod.isSDIElem_iff.mp (h.isSDIElem (r, (0 : S)))).1
  · exact (Prod.isSDIElem_iff.mp (h.isSDIElem ((0 : R), s))).2

end Prod

namespace Pi

section SDTAndSDI

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]

/-- Coordinatewise characterization of `Ring.IsSDTRep` on an indexed product `∀ i, R i`. -/
theorem isSDTRep_iff {a e d : ∀ i, R i} :
    Ring.IsSDTRep a e d ↔ ∀ i, Ring.IsSDTRep (a i) (e i) (d i) := by
  simp only [Ring.isSDTRep_iff, Pi.isTripotentElem_iff, Pi.mem_deltaSubring_iff,
    Commute, SemiconjBy, funext_iff, Pi.mul_apply, Pi.add_apply]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ i ↦ ⟨h1 i, h2 i, h3 i, h4 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2⟩⟩

/-- Coordinatewise characterization of `Ring.IsSDTElem` on an indexed product `∀ i, R i`. -/
theorem isSDTElem_iff {a : ∀ i, R i} :
    Ring.IsSDTElem a ↔ ∀ i, Ring.IsSDTElem (a i) := by
  simp only [Ring.isSDTElem_iff, Pi.isSDTRep_iff]
  refine ⟨fun ⟨e, d, h⟩ i ↦ ⟨e i, d i, h i⟩, fun h ↦ ?_⟩
  choose e d hed using h
  exact ⟨e, d, hed⟩

/-- Arbitrary direct products of SDT rings are SDT rings. -/
instance instIsSDTRing [∀ i, Ring.IsSDTRing (R i)] : Ring.IsSDTRing (∀ i, R i) where
  isSDTElem a := Pi.isSDTElem_iff.mpr fun i ↦ Ring.IsSDTRing.isSDTElem (a i)

/-- A direct product `∀ i, R i` is an SDT ring if and only if each factor `R i` is an SDT ring. -/
@[simp]
theorem isSDTRing_iff :
    Ring.IsSDTRing (∀ i, R i) ↔ ∀ i, Ring.IsSDTRing (R i) := by
  classical
  refine ⟨fun h i ↦ Ring.isSDTRing_iff.mpr fun x ↦ ?_, fun _ ↦ inferInstance⟩
  have hx := Pi.isSDTElem_iff.mp (h.isSDTElem (Pi.single i x)) i
  simpa only [Pi.single_eq_same] using hx

/-- Coordinatewise characterization of `Ring.IsSDIRep` on an indexed product `∀ i, R i`. -/
theorem isSDIRep_iff {a e d : ∀ i, R i} :
    Ring.IsSDIRep a e d ↔ ∀ i, Ring.IsSDIRep (a i) (e i) (d i) := by
  simp only [Ring.isSDIRep_iff, Pi.isIdempotentElem_iff, Pi.mem_deltaSubring_iff,
    Commute, SemiconjBy, funext_iff, Pi.mul_apply, Pi.add_apply]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ i ↦ ⟨h1 i, h2 i, h3 i, h4 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2⟩⟩

/-- Coordinatewise characterization of `Ring.IsSDIElem` on an indexed product `∀ i, R i`. -/
theorem isSDIElem_iff {a : ∀ i, R i} :
    Ring.IsSDIElem a ↔ ∀ i, Ring.IsSDIElem (a i) := by
  simp only [Ring.isSDIElem_iff, Pi.isSDIRep_iff]
  refine ⟨fun ⟨e, d, h⟩ i ↦ ⟨e i, d i, h i⟩, fun h ↦ ?_⟩
  choose e d hed using h
  exact ⟨e, d, hed⟩

/-- Arbitrary direct products of SDI rings are SDI rings. -/
instance instIsSDIRing [∀ i, Ring.IsSDIRing (R i)] : Ring.IsSDIRing (∀ i, R i) where
  isSDIElem a := Pi.isSDIElem_iff.mpr fun i ↦ Ring.IsSDIRing.isSDIElem (a i)

/-- A direct product `∀ i, R i` is an SDI ring if and only if each factor `R i` is an SDI ring. -/
@[simp]
theorem isSDIRing_iff :
    Ring.IsSDIRing (∀ i, R i) ↔ ∀ i, Ring.IsSDIRing (R i) := by
  classical
  refine ⟨fun h i ↦ Ring.isSDIRing_iff.mpr fun x ↦ ?_, fun _ ↦ inferInstance⟩
  have hx := Pi.isSDIElem_iff.mp (h.isSDIElem (Pi.single i x)) i
  simpa only [Pi.single_eq_same] using hx

end SDTAndSDI

end Pi

/-! ### 4. Quotient Permanence and Counterexample -/

namespace Ring

/-- Any quotient `R ⧸ I` of an SDT ring `R` by a two-sided ideal `I ≤ Ring.jacobson R` is an SDT
ring. -/
theorem IsSDTRing.quotient_of_le_jacobson {R : Type*} [Ring R] [IsSDTRing R]
    {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) :
    IsSDTRing (R ⧸ I) where
  isSDTElem q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨e, d, he, hd, hcomm, ha⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem a)
    let π := Ideal.Quotient.mk I
    refine ⟨π e, π d, he.map π, (mem_deltaSubring_quotient_mk_iff_of_le_jacobson hI).mpr hd,
      hcomm.map π, ?_⟩
    rw [← map_add, ← ha]

end Ring

namespace Int

/-- The ring of integers `ℤ` is not an SDT ring (`2` has no SDT representation since
`Ring.deltaSubring ℤ = ⊥`). -/
theorem not_isSDTRing : ¬ Ring.IsSDTRing ℤ := fun h ↦ by
  obtain ⟨e, d, he, hd, _, h2⟩ := Ring.isSDTElem_iff.mp (h.isSDTElem (2 : ℤ))
  rw [Int.deltaSubring_eq_bot, NonUnitalSubring.mem_bot] at hd
  rw [hd, add_zero] at h2
  have he3 : (2 : ℤ) ^ 3 = 2 := by rw [h2, he.eq]
  omega

/-- Counterexample showing that the ambient SDT assumption cannot be dropped from quotient
permanence: `(⊥ : Ideal ℤ) ≤ Ring.jacobson ℤ`, yet `ℤ ⧸ (⊥ : Ideal ℤ)` is not an SDT ring. -/
theorem lemma_zero_part_two_counterexample :
    (⊥ : Ideal ℤ) ≤ Ring.jacobson ℤ ∧ ¬ Ring.IsSDTRing (ℤ ⧸ (⊥ : Ideal ℤ)) := by
  refine ⟨bot_le, fun hq ↦ not_isSDTRing ?_⟩
  let e : ℤ ≃+* (ℤ ⧸ (⊥ : Ideal ℤ)) :=
    RingEquiv.ofBijective (Ideal.Quotient.mk (⊥ : Ideal ℤ))
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
  exact (RingEquiv.isSDTRing_iff e).mpr hq

end Int

/-! ### 5. Technical Δ-Subring Lemmas and Polynomial Counterexample -/

namespace IsTripotentElem

section DeltaLemmas

variable {R : Type*} [Ring R]

/-- For a tripotent element `e : R`, `1 - e ^ 2 + e` is a unit (in fact an involution). -/
theorem isUnit_one_sub_sq_add {e : R} (he : IsTripotentElem e) : IsUnit (1 - e ^ 2 + e) := by
  have he3 : e * (e * e) = e := by rw [← sq, he.mul_sq]
  have hsq : (1 - e ^ 2 + e) * (1 - e ^ 2 + e) = 1 := by
    calc (1 - e ^ 2 + e) * (1 - e ^ 2 + e)
        = 1 + (-1 • (e * e) + (2 • e + (e * (e * (e * e)) + -2 • (e * (e * e))))) := by
            noncomm_ring
      _ = 1 + (-1 • (e * e) + (2 • e + (e * e + -2 • e))) := by rw [he3]
      _ = 1 := by abel
  exact isUnit_iff_exists.mpr ⟨1 - e ^ 2 + e, hsq, hsq⟩

/-- For a tripotent element `e : R`, `1 - e ^ 2 - e` is a unit (in fact an involution). -/
theorem isUnit_one_sub_sq_sub {e : R} (he : IsTripotentElem e) : IsUnit (1 - e ^ 2 - e) := by
  have he3 : e * (e * e) = e := by rw [← sq, he.mul_sq]
  have hsq : (1 - e ^ 2 - e) * (1 - e ^ 2 - e) = 1 := by
    calc (1 - e ^ 2 - e) * (1 - e ^ 2 - e)
        = 1 + (-1 • (e * e) + (-2 • e + (e * (e * (e * e)) + 2 • (e * (e * e))))) := by
            noncomm_ring
      _ = 1 + (-1 • (e * e) + (-2 • e + (e * e + 2 • e))) := by rw [he3]
      _ = 1 := by abel
  exact isUnit_iff_exists.mpr ⟨1 - e ^ 2 - e, hsq, hsq⟩

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `(e + e ^ 2) * d ∈ Ring.deltaSubring R`. -/
theorem add_sq_mul_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : (e + e ^ 2) * d ∈ Ring.deltaSubring R := by
  have hmul : (1 - e ^ 2 - e) * d ∈ Ring.deltaSubring R :=
    Ring.mul_mem_deltaSubring_of_isUnit_left he.isUnit_one_sub_sq_sub hd
  have heq : d - (1 - e ^ 2 - e) * d = (e + e ^ 2) * d := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem hd hmul

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `(e - e ^ 2) * d ∈ Ring.deltaSubring R`. -/
theorem sub_sq_mul_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : (e - e ^ 2) * d ∈ Ring.deltaSubring R := by
  have hmul : (1 - e ^ 2 + e) * d ∈ Ring.deltaSubring R :=
    Ring.mul_mem_deltaSubring_of_isUnit_left he.isUnit_one_sub_sq_add hd
  have heq : (1 - e ^ 2 + e) * d - d = (e - e ^ 2) * d := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem hmul hd

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `d * (e + e ^ 2) ∈ Ring.deltaSubring R`. -/
theorem mul_add_sq_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : d * (e + e ^ 2) ∈ Ring.deltaSubring R := by
  have hmul : d * (1 - e ^ 2 - e) ∈ Ring.deltaSubring R :=
    Ring.mul_mem_deltaSubring_of_isUnit_right hd he.isUnit_one_sub_sq_sub
  have heq : d - d * (1 - e ^ 2 - e) = d * (e + e ^ 2) := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem hd hmul

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `d * (e - e ^ 2) ∈ Ring.deltaSubring R`. -/
theorem mul_sub_sq_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : d * (e - e ^ 2) ∈ Ring.deltaSubring R := by
  have hmul : d * (1 - e ^ 2 + e) ∈ Ring.deltaSubring R :=
    Ring.mul_mem_deltaSubring_of_isUnit_right hd he.isUnit_one_sub_sq_add
  have heq : d * (1 - e ^ 2 + e) - d = d * (e - e ^ 2) := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem hmul hd

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `2 * e ^ 2 * d ∈ Ring.deltaSubring R`. -/
theorem two_mul_sq_mul_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : 2 * e ^ 2 * d ∈ Ring.deltaSubring R := by
  have heq : (e + e ^ 2) * d - (e - e ^ 2) * d = 2 * e ^ 2 * d := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem
    (he.add_sq_mul_mem_deltaSubring hd) (he.sub_sq_mul_mem_deltaSubring hd)

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `d * (2 * e ^ 2) ∈ Ring.deltaSubring R`. -/
theorem mul_two_mul_sq_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : d * (2 * e ^ 2) ∈ Ring.deltaSubring R := by
  have heq : d * (e + e ^ 2) - d * (e - e ^ 2) = d * (2 * e ^ 2) := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).sub_mem
    (he.mul_add_sq_mem_deltaSubring hd) (he.mul_sub_sq_mem_deltaSubring hd)

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `2 * (d * e ^ 2) ∈ Ring.deltaSubring R`. -/
theorem two_mul_mul_sq_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : 2 * (d * e ^ 2) ∈ Ring.deltaSubring R := by
  have heq : d * (2 * e ^ 2) = 2 * (d * e ^ 2) := by noncomm_ring
  exact heq ▸ he.mul_two_mul_sq_mem_deltaSubring hd

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `2 * e * d ∈ Ring.deltaSubring R`. -/
theorem two_mul_mul_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : 2 * e * d ∈ Ring.deltaSubring R := by
  have heq : (e + e ^ 2) * d + (e - e ^ 2) * d = 2 * e * d := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).add_mem
    (he.add_sq_mul_mem_deltaSubring hd) (he.sub_sq_mul_mem_deltaSubring hd)

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `d * (2 * e) ∈ Ring.deltaSubring R`. -/
theorem mul_two_mul_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : d * (2 * e) ∈ Ring.deltaSubring R := by
  have heq : d * (e + e ^ 2) + d * (e - e ^ 2) = d * (2 * e) := by noncomm_ring
  exact heq ▸ (Ring.deltaSubring R).add_mem
    (he.mul_add_sq_mem_deltaSubring hd) (he.mul_sub_sq_mem_deltaSubring hd)

/-- For `e` tripotent and `d ∈ Ring.deltaSubring R`, `2 * (d * e) ∈ Ring.deltaSubring R`. -/
theorem two_mul_mul_right_mem_deltaSubring {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) : 2 * (d * e) ∈ Ring.deltaSubring R := by
  have heq : d * (2 * e) = 2 * (d * e) := by noncomm_ring
  exact heq ▸ he.mul_two_mul_mem_deltaSubring hd

/-- Bundled Δ-subring closure properties for a tripotent element `e` and `d ∈ Ring.deltaSubring R`:
`(e ± e ^ 2) * d`, `d * (e ± e ^ 2)`, `2 * e ^ 2 * d`, and `2 * e * d` all lie in
`Ring.deltaSubring R`. -/
theorem mem_deltaSubring_lemma_one {e d : R} (he : IsTripotentElem e)
    (hd : d ∈ Ring.deltaSubring R) :
    (e + e ^ 2) * d ∈ Ring.deltaSubring R ∧
    (e - e ^ 2) * d ∈ Ring.deltaSubring R ∧
    d * (e + e ^ 2) ∈ Ring.deltaSubring R ∧
    d * (e - e ^ 2) ∈ Ring.deltaSubring R ∧
    2 * e ^ 2 * d ∈ Ring.deltaSubring R ∧
    2 * e * d ∈ Ring.deltaSubring R :=
  ⟨he.add_sq_mul_mem_deltaSubring hd,
   he.sub_sq_mul_mem_deltaSubring hd,
   he.mul_add_sq_mem_deltaSubring hd,
   he.mul_sub_sq_mem_deltaSubring hd,
   he.two_mul_sq_mul_mem_deltaSubring hd,
   he.two_mul_mul_mem_deltaSubring hd⟩

end DeltaLemmas

end IsTripotentElem

namespace Ring

section SquareAndCubicDelta

variable {R : Type*} [Ring R]

/-- If an SDT element `a : R` satisfies `a ^ 2 ∈ Ring.deltaSubring R`, then
`a ∈ Ring.deltaSubring R`. -/
theorem IsSDTElem.mem_deltaSubring_of_sq_mem {a : R} (ha_sdt : IsSDTElem a)
    (ha : a ^ 2 ∈ deltaSubring R) : a ∈ deltaSubring R := by
  obtain ⟨e, d, he, hd, hcomm, ha_eq⟩ := isSDTElem_iff.mp ha_sdt
  have he2 : e ^ 2 = a ^ 2 - 2 * e * d - d ^ 2 := by
    rw [ha_eq]
    have hsq : (e + d) ^ 2 = e ^ 2 + 2 * e * d + d ^ 2 := by
      calc (e + d) ^ 2 = e ^ 2 + e * d + d * e + d ^ 2 := by rw [sq]; noncomm_ring
        _ = e ^ 2 + 2 * e * d + d ^ 2 := by rw [← hcomm.eq]; noncomm_ring
    rw [hsq]
    abel
  have hd2 : d ^ 2 ∈ deltaSubring R := sq d ▸ (deltaSubring R).mul_mem hd hd
  have he2_mem : e ^ 2 ∈ deltaSubring R :=
    he2 ▸ (deltaSubring R).sub_mem
      ((deltaSubring R).sub_mem ha (he.two_mul_mul_mem_deltaSubring hd)) hd2
  have he2_zero : e ^ 2 = 0 := he.isIdempotentElem_sq.eq_zero_of_mem_deltaSubring he2_mem
  have he_zero : e = 0 := by rw [← he.mul_sq, he2_zero, mul_zero]
  rw [ha_eq, he_zero, zero_add]
  exact hd

/-- In an SDT ring `R`, if `a ^ 2 ∈ Ring.deltaSubring R`, then `a ∈ Ring.deltaSubring R`. -/
theorem IsSDTRing.mem_deltaSubring_of_sq_mem [IsSDTRing R] {a : R}
    (ha : a ^ 2 ∈ deltaSubring R) : a ∈ deltaSubring R :=
  (IsSDTRing.isSDTElem a).mem_deltaSubring_of_sq_mem ha

/-- In any SDT ring `R`, `a - a ^ 3 ∈ Ring.deltaSubring R` for every `a : R`. -/
theorem IsSDTRing.sub_pow_three_mem_deltaSubring [IsSDTRing R] (a : R) :
    a - a ^ 3 ∈ deltaSubring R := by
  obtain ⟨e, d, he, hd, hcomm, ha⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem a)
  have hd2 : d ^ 2 ∈ deltaSubring R := sq d ▸ (deltaSubring R).mul_mem hd hd
  have hd3 : d ^ 3 ∈ deltaSubring R := pow_succ d 2 ▸ (deltaSubring R).mul_mem hd2 hd
  have hcomm2 : Commute (e ^ 2) d := hcomm.pow_left 2
  have hcomm_d2 : Commute e (d ^ 2) := hcomm.pow_right 2
  have ha3 : a ^ 3 = e + 3 * e ^ 2 * d + 3 * e * d ^ 2 + d ^ 3 := by
    rw [ha, pow_succ (e + d) 2, sq]
    calc (e + d) * (e + d) * (e + d)
        = e ^ 3 + e ^ 2 * d + e * (d * e) + d * e ^ 2 +
            (e * d ^ 2 + d * (e * d) + d ^ 2 * e) + d ^ 3 := by noncomm_ring
      _ = e + e ^ 2 * d + e * (e * d) + e ^ 2 * d +
            (e * d ^ 2 + d * (d * e) + e * d ^ 2) + d ^ 3 := by
            rw [he.eq, ← hcomm.eq, hcomm2.eq, hcomm_d2.eq]
      _ = e + 3 * e ^ 2 * d + 3 * e * d ^ 2 + d ^ 3 := by
            rw [← mul_assoc e e d, ← sq, ← mul_assoc d d e, ← sq, ← hcomm_d2.eq]
            noncomm_ring
  have hsub : a - a ^ 3 =
      (d - d ^ 3) - (2 * e ^ 2 * d + 2 * e * d ^ 2) - (e ^ 2 * d + e * d ^ 2) := by
    rw [ha3, ha]
    noncomm_ring
  have h_ed_sq : e * d + e ^ 2 * d ^ 2 ∈ deltaSubring R := by
    obtain ⟨f, b, hf, hb, hfb, hed⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem (e * d))
    have hb2 : b ^ 2 ∈ deltaSubring R := sq b ▸ (deltaSubring R).mul_mem hb hb
    have hfb2 : 2 * f * b ∈ deltaSubring R := hf.two_mul_mul_mem_deltaSubring hb
    have hed2 : e ^ 2 * d ^ 2 = f ^ 2 + 2 * f * b + b ^ 2 := by
      have hlhs : (e * d) ^ 2 = e ^ 2 * d ^ 2 := hcomm.mul_pow 2
      have hrhs : (f + b) ^ 2 = f ^ 2 + 2 * f * b + b ^ 2 := by
        calc (f + b) ^ 2 = f ^ 2 + f * b + b * f + b ^ 2 := by rw [sq]; noncomm_ring
          _ = f ^ 2 + 2 * f * b + b ^ 2 := by rw [← hfb.eq]; noncomm_ring
      rw [← hlhs, hed, hrhs]
    have hsum : e * d + e ^ 2 * d ^ 2 = (f + f ^ 2) + (b + 2 * f * b + b ^ 2) := by
      rw [hed, hed2]
      abel
    have hc : b + 2 * f * b + b ^ 2 ∈ deltaSubring R :=
      (deltaSubring R).add_mem ((deltaSubring R).add_mem hb hfb2) hb2
    have hmul_d : e * d ^ 2 + e ^ 2 * d ^ 3 ∈ deltaSubring R := by
      have heq : (e * d + e ^ 2 * d ^ 2) * d = e * d ^ 2 + e ^ 2 * d ^ 3 := by
        calc (e * d + e ^ 2 * d ^ 2) * d
            = e * (d * d) + e ^ 2 * (d ^ 2 * d) := by noncomm_ring
          _ = e * d ^ 2 + e ^ 2 * d ^ 3 := by rw [← sq, ← pow_succ]
      rw [← heq, hsum, add_mul]
      exact (deltaSubring R).add_mem
        (hf.add_sq_mul_mem_deltaSubring hd) ((deltaSubring R).mul_mem hc hd)
    have hmul_d2 : e * d ^ 3 + e ^ 2 * d ^ 4 ∈ deltaSubring R := by
      have heq : (e * d ^ 2 + e ^ 2 * d ^ 3) * d = e * d ^ 3 + e ^ 2 * d ^ 4 := by
        calc (e * d ^ 2 + e ^ 2 * d ^ 3) * d
            = e * (d ^ 2 * d) + e ^ 2 * (d ^ 3 * d) := by noncomm_ring
          _ = e * d ^ 3 + e ^ 2 * d ^ 4 := by rw [← pow_succ, ← pow_succ]
      exact heq ▸ (deltaSubring R).mul_mem hmul_d hd
    have h_shift : e ^ 2 * d ^ 2 + e * d ^ 3 ∈ deltaSubring R := by
      have heq : e ^ 2 * d ^ 2 + e * d ^ 3 =
          (e * d ^ 2 + e ^ 2 * d ^ 3) + (e - e ^ 2) * d ^ 3 - (e - e ^ 2) * d ^ 2 := by
        noncomm_ring
      rw [heq]
      exact (deltaSubring R).sub_mem
        ((deltaSubring R).add_mem hmul_d (he.sub_sq_mul_mem_deltaSubring hd3))
        (he.sub_sq_mul_mem_deltaSubring hd2)
    have hsq_mem : (e * d + e ^ 2 * d ^ 2) ^ 2 ∈ deltaSubring R := by
      have hcomm_e2d2 : Commute (e ^ 2) (d ^ 2) := hcomm2.pow_right 2
      have hsq_eq : (e * d + e ^ 2 * d ^ 2) ^ 2 =
          (e ^ 2 * d ^ 2 + e * d ^ 3) + (e * d ^ 3 + e ^ 2 * d ^ 4) := by
        calc (e * d + e ^ 2 * d ^ 2) ^ 2
            = (e * d) * (e * d) + (e * d) * (e ^ 2 * d ^ 2) +
                (e ^ 2 * d ^ 2) * (e * d) + (e ^ 2 * d ^ 2) * (e ^ 2 * d ^ 2) := by
                  rw [sq]; noncomm_ring
          _ = e ^ 2 * d ^ 2 + e * d ^ 3 + e * d ^ 3 + e ^ 2 * d ^ 4 := by
              have t1 : (e * d) * (e * d) = e ^ 2 * d ^ 2 := by
                rw [← sq, hcomm.mul_pow 2]
              have t2 : (e * d) * (e ^ 2 * d ^ 2) = e * d ^ 3 := by
                calc (e * d) * (e ^ 2 * d ^ 2)
                    = e * (d * e ^ 2) * d ^ 2 := by noncomm_ring
                  _ = e * (e ^ 2 * d) * d ^ 2 := by rw [hcomm2.eq]
                  _ = (e * e ^ 2) * (d * d ^ 2) := by noncomm_ring
                  _ = e * d ^ 3 := by rw [he.mul_sq, ← pow_succ']
              have t3 : (e ^ 2 * d ^ 2) * (e * d) = e * d ^ 3 := by
                calc (e ^ 2 * d ^ 2) * (e * d)
                    = e ^ 2 * (d ^ 2 * e) * d := by noncomm_ring
                  _ = e ^ 2 * (e * d ^ 2) * d := by rw [hcomm_d2.eq]
                  _ = (e ^ 2 * e) * (d ^ 2 * d) := by noncomm_ring
                  _ = e * d ^ 3 := by rw [he.sq_mul, ← pow_succ]
              have t4 : (e ^ 2 * d ^ 2) * (e ^ 2 * d ^ 2) = e ^ 2 * d ^ 4 := by
                calc (e ^ 2 * d ^ 2) * (e ^ 2 * d ^ 2)
                    = e ^ 2 * (d ^ 2 * e ^ 2) * d ^ 2 := by simp only [mul_assoc]
                  _ = e ^ 2 * (e ^ 2 * d ^ 2) * d ^ 2 := by rw [hcomm_e2d2.eq]
                  _ = (e ^ 2 * e ^ 2) * (d ^ 2 * d ^ 2) := by simp only [mul_assoc]
                  _ = e ^ 2 * d ^ 4 := by
                      rw [he.isIdempotentElem_sq.eq, ← pow_add]
              rw [t1, t2, t3, t4]
          _ = (e ^ 2 * d ^ 2 + e * d ^ 3) + (e * d ^ 3 + e ^ 2 * d ^ 4) := by abel
      rw [hsq_eq]
      exact (deltaSubring R).add_mem h_shift hmul_d2
    exact IsSDTRing.mem_deltaSubring_of_sq_mem hsq_mem
  have h_cross : e ^ 2 * d + e * d ^ 2 ∈ deltaSubring R := by
    have heq : e ^ 2 * d + e * d ^ 2 =
        (e * d + e ^ 2 * d ^ 2) - (e - e ^ 2) * d + (e - e ^ 2) * d ^ 2 := by
      noncomm_ring
    rw [heq]
    exact (deltaSubring R).add_mem
      ((deltaSubring R).sub_mem h_ed_sq (he.sub_sq_mul_mem_deltaSubring hd))
      (he.sub_sq_mul_mem_deltaSubring hd2)
  rw [hsub]
  exact (deltaSubring R).sub_mem
    ((deltaSubring R).sub_mem
      ((deltaSubring R).sub_mem hd hd3)
      ((deltaSubring R).add_mem
        (he.two_mul_sq_mul_mem_deltaSubring hd)
        (he.two_mul_mul_mem_deltaSubring hd2)))
    h_cross

end SquareAndCubicDelta

end Ring

namespace Polynomial

/-- For any nontrivial ring `R`, the polynomial ring `Polynomial R` is not an SDT ring
(`X - X ^ 3 ∉ Ring.deltaSubring (Polynomial R)`). -/
theorem not_isSDTRing {R : Type*} [Ring R] [Nontrivial R] :
    ¬ Ring.IsSDTRing (Polynomial R) := fun h ↦ by
  have hmem : (X - X ^ 3 : Polynomial R) ∈ Ring.deltaSubring (Polynomial R) :=
    Ring.IsSDTRing.sub_pow_three_mem_deltaSubring X
  have hu : IsUnit (1 + (X - X ^ 3) : Polynomial R) :=
    Ring.isUnit_one_add_of_mem_deltaSubring hmem
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at hg
    exact zero_ne_one hg
  let m : ℕ := g.natDegree
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff (m + 3)) hg
  have hlhs : (g * (1 + (X - X ^ 3))).coeff (m + 3) = -g.coeff m := by
    have hsplit : g * (1 + (X - X ^ 3)) = g + g * X - g * X ^ 3 := by noncomm_ring
    rw [hsplit, coeff_sub, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
      coeff_mul_X_pow, zero_sub]
  have hrhs : (1 : Polynomial R).coeff (m + 3) = 0 := by
    simp [coeff_one]
  rw [hlhs, hrhs, neg_eq_zero] at hc
  exact hg_ne (leadingCoeff_eq_zero.mp hc)

/-- Necessity of `[Nontrivial R]` in `Polynomial.not_isSDTRing` (Example 2.5, `main.tex:321–323`):
on the subsingleton ring `ZMod 1`, `Polynomial (ZMod 1)` is also subsingleton and hence vacuously
an SDT ring. -/
theorem subsingleton_counterexample : Ring.IsSDTRing (Polynomial (ZMod 1)) :=
  inferInstance

end Polynomial

/-! ### 6. Reducedness Modulo `J(R)`, `6 ∈ J(R)`, and `2`/`3` Dichotomy -/

namespace Ring

section QuotientAndTwoThree

variable {R : Type*} [Ring R]

variable (R) in
/-- For any SDT ring `R`, the quotient `R ⧸ Ring.jacobson R` is reduced. -/
theorem IsSDTRing.isReduced_quotient_jacobson [IsSDTRing R] :
    IsReduced (R ⧸ Ring.jacobson R) := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx2 : x ^ 2 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hq
  have hx_delta : x ∈ deltaSubring R :=
    IsSDTRing.mem_deltaSubring_of_sq_mem (mem_deltaSubring_of_mem_jacobson hx2)
  have hcomm_delta : ∀ r : R, x * r - r * x ∈ deltaSubring R := by
    intro r
    obtain ⟨e, d, he, hd, _, hr⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem r)
    have hxd_dx : x * d - d * x ∈ deltaSubring R :=
      (deltaSubring R).sub_mem
        ((deltaSubring R).mul_mem hx_delta hd)
        ((deltaSubring R).mul_mem hd hx_delta)
    have he2_idem : IsIdempotentElem (e ^ 2) := he.isIdempotentElem_sq
    have h1_mem : e ^ 2 * x * (1 - e ^ 2) ∈ deltaSubring R := by
      refine IsSDTRing.mem_deltaSubring_of_sq_mem ?_
      have hsq : (e ^ 2 * x * (1 - e ^ 2)) ^ 2 = 0 := by
        rw [sq]
        calc (e ^ 2 * x * (1 - e ^ 2)) * (e ^ 2 * x * (1 - e ^ 2))
            = e ^ 2 * x * ((1 - e ^ 2) * e ^ 2) * x * (1 - e ^ 2) := by
                simp only [mul_assoc]
          _ = 0 := by rw [he2_idem.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
      rw [hsq]
      exact (deltaSubring R).zero_mem
    have h2_mem : (1 - e ^ 2) * x * e ^ 2 ∈ deltaSubring R := by
      refine IsSDTRing.mem_deltaSubring_of_sq_mem ?_
      have hsq : ((1 - e ^ 2) * x * e ^ 2) ^ 2 = 0 := by
        rw [sq]
        calc ((1 - e ^ 2) * x * e ^ 2) * ((1 - e ^ 2) * x * e ^ 2)
            = (1 - e ^ 2) * x * (e ^ 2 * (1 - e ^ 2)) * x * e ^ 2 := by
                simp only [mul_assoc]
          _ = 0 := by rw [he2_idem.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
      rw [hsq]
      exact (deltaSubring R).zero_mem
    have he2x_xe2 : e ^ 2 * x - x * e ^ 2 ∈ deltaSubring R := by
      have heq : e ^ 2 * x - x * e ^ 2 =
          e ^ 2 * x * (1 - e ^ 2) - (1 - e ^ 2) * x * e ^ 2 := by
        noncomm_ring
      exact heq ▸ (deltaSubring R).sub_mem h1_mem h2_mem
    have hxe_ex : x * e - e * x ∈ deltaSubring R := by
      have heq : x * e - e * x =
          (e ^ 2 * x - x * e ^ 2) + x * (e + e ^ 2) - (e + e ^ 2) * x := by
        noncomm_ring
      exact heq ▸ (deltaSubring R).sub_mem
        ((deltaSubring R).add_mem he2x_xe2 (he.mul_add_sq_mem_deltaSubring hx_delta))
        (he.add_sq_mul_mem_deltaSubring hx_delta)
    have hxr_rx : x * r - r * x = (x * e - e * x) + (x * d - d * x) := by
      rw [hr]
      noncomm_ring
    exact hxr_rx ▸ (deltaSubring R).add_mem hxe_ex hxd_dx
  have hx_jac : x ∈ Ring.jacobson R := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    have hsub_unit : ∀ s : R, IsUnit (1 - s * x) := fun s ↦ by
      have hu_right : IsUnit (1 - s * x ^ 2 * s) := by
        have hmem : -(s * x ^ 2) ∈ Ring.jacobson R :=
          (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left s hx2)
        have h1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hmem s
        simpa [sub_eq_add_neg, neg_mul, mul_assoc] using h1
      have hu_left : IsUnit (1 - x * s ^ 2 * x) := by
        have hmem : -(s ^ 2 * x ^ 2) ∈ Ring.jacobson R :=
          (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left (s ^ 2) hx2)
        have h1 : IsUnit (1 - s ^ 2 * x * x) := by
          simpa [sub_eq_add_neg, neg_mul, sq, mul_assoc] using
            TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
        have h2 := TauCeti.isUnit_one_sub_mul_comm.mpr h1
        simpa [mul_assoc] using h2
      have hprod1 : IsUnit ((1 - s * x) * (1 + x * s)) := by
        have heq : (1 - s * x) * (1 + x * s) = (x * s - s * x) + (1 - s * x ^ 2 * s) := by
          rw [sq]
          noncomm_ring
        exact heq ▸ isUnit_add_of_mem_deltaSubring (hcomm_delta s) hu_right
      have hprod2 : IsUnit ((1 + x * s) * (1 - s * x)) := by
        have heq : (1 + x * s) * (1 - s * x) = (x * s - s * x) + (1 - x * s ^ 2 * x) := by
          rw [sq]
          noncomm_ring
        exact heq ▸ isUnit_add_of_mem_deltaSubring (hcomm_delta s) hu_left
      obtain ⟨u, hu⟩ := hprod1
      obtain ⟨v, hv⟩ := hprod2
      exact isUnit_iff_exists_and_exists.mpr
        ⟨⟨(1 + x * s) * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
         ⟨↑v⁻¹ * (1 + x * s), by rw [mul_assoc, ← hv, Units.inv_mul]⟩⟩
    have heq : 1 + r * x = 1 - (-r) * x := by noncomm_ring
    exact heq ▸ hsub_unit (-r)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_jac

variable (R) in
/-- In any SDT ring `R`, `(6 : R) ∈ Ring.jacobson R`. -/
theorem IsSDTRing.six_mem_jacobson [IsSDTRing R] :
    (6 : R) ∈ Ring.jacobson R := by
  have h6_delta : (6 : R) ∈ deltaSubring R := by
    have h2 : (2 : R) - (2 : R) ^ 3 ∈ deltaSubring R :=
      IsSDTRing.sub_pow_three_mem_deltaSubring (2 : R)
    have heq : (6 : R) = -((2 : R) - (2 : R) ^ 3) := by norm_num
    exact heq ▸ (deltaSubring R).neg_mem h2
  have h12_delta : (12 : R) ∈ deltaSubring R := by
    have heq : (12 : R) = 6 + 6 := by norm_num
    exact heq ▸ (deltaSubring R).add_mem h6_delta h6_delta
  have h12_jac : (12 : R) ∈ Ring.jacobson R := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    obtain ⟨e, d, he, hd, _, hr⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem r)
    have h12e : (12 : R) * e ∈ deltaSubring R := by
      have heq : (12 : R) * e = 2 * e * 6 := by
        calc (12 : R) * e = (2 * 6 : R) * e := by norm_num
          _ = 2 * (6 * e) := mul_assoc _ _ _
          _ = 2 * (e * 6) := by rw [(Commute.ofNat_left 6 e).eq]
          _ = 2 * e * 6 := (mul_assoc _ _ _).symm
      exact heq ▸ he.two_mul_mul_mem_deltaSubring h6_delta
    have h12d : (12 : R) * d ∈ deltaSubring R := (deltaSubring R).mul_mem h12_delta hd
    have h12r : r * 12 ∈ deltaSubring R := by
      have heq : r * 12 = (12 : R) * e + (12 : R) * d := by
        rw [← (Commute.ofNat_left 12 r).eq, hr, mul_add]
      exact heq ▸ (deltaSubring R).add_mem h12e h12d
    exact isUnit_one_add_of_mem_deltaSubring h12r
  have h36_jac : (6 : R) ^ 2 ∈ Ring.jacobson R := by
    have heq : (6 : R) ^ 2 = 3 * 12 := by norm_num
    exact heq ▸ (Ring.jacobson R).mul_mem_left 3 h12_jac
  have hred : IsReduced (R ⧸ Ring.jacobson R) := IsSDTRing.isReduced_quotient_jacobson R
  have hq2 : (Ideal.Quotient.mk (Ring.jacobson R) (6 : R)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact h36_jac
  exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ ⟨2, hq2⟩)

/-- In an SDT ring `R`, `2` is a unit if and only if `(3 : R) ∈ Ring.jacobson R`. -/
theorem IsSDTRing.isUnit_two_iff_three_mem_jacobson [IsSDTRing R] :
    IsUnit (2 : R) ↔ (3 : R) ∈ Ring.jacobson R := by
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h2
    have h6 : (6 : R) ∈ Ring.jacobson R := IsSDTRing.six_mem_jacobson R
    have heq : (3 : R) = ↑u⁻¹ * 6 := by
      calc (3 : R) = (↑u⁻¹ * (u : R)) * 3 := by rw [u.inv_mul, one_mul]
        _ = ↑u⁻¹ * (2 * 3) := by rw [hu, mul_assoc]
        _ = ↑u⁻¹ * 6 := by norm_num
    exact heq ▸ (Ring.jacobson R).mul_mem_left (↑u⁻¹) h6
  · have h4 : IsUnit (4 : R) := by
      have h1 : IsUnit (1 + 1 * (3 : R)) :=
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h3 1
      simpa only [one_mul, show (1 + 3 : R) = 4 by norm_num] using h1
    have h22 : IsUnit ((2 : R) * 2) := by simpa only [show (2 : R) * 2 = 4 by norm_num] using h4
    exact ((Commute.refl (2 : R)).isUnit_mul_iff.mp h22).1

/-- In an SDT ring `R`, `3` is a unit if and only if `(2 : R) ∈ Ring.jacobson R`. -/
theorem IsSDTRing.isUnit_three_iff_two_mem_jacobson [IsSDTRing R] :
    IsUnit (3 : R) ↔ (2 : R) ∈ Ring.jacobson R := by
  refine ⟨fun h3 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h3
    have h6 : (6 : R) ∈ Ring.jacobson R := IsSDTRing.six_mem_jacobson R
    have heq : (2 : R) = ↑u⁻¹ * 6 := by
      calc (2 : R) = (↑u⁻¹ * (u : R)) * 2 := by rw [u.inv_mul, one_mul]
        _ = ↑u⁻¹ * (3 * 2) := by rw [hu, mul_assoc]
        _ = ↑u⁻¹ * 6 := by norm_num
    exact heq ▸ (Ring.jacobson R).mul_mem_left (↑u⁻¹) h6
  · have h3_unit : IsUnit (1 + 1 * (2 : R)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h2 1
    simpa only [one_mul, show (1 + 2 : R) = 3 by norm_num] using h3_unit

variable (R) in
/-- In an SDT ring `R`, `IsUnit (2 : R) ↔ (3 : R) ∈ Ring.jacobson R` and
`IsUnit (3 : R) ↔ (2 : R) ∈ Ring.jacobson R`. -/
theorem IsSDTRing.isUnit_two_three_jacobson_iff [IsSDTRing R] :
    (IsUnit (2 : R) ↔ (3 : R) ∈ Ring.jacobson R) ∧
    (IsUnit (3 : R) ↔ (2 : R) ∈ Ring.jacobson R) :=
  ⟨IsSDTRing.isUnit_two_iff_three_mem_jacobson, IsSDTRing.isUnit_three_iff_two_mem_jacobson⟩

/-- In an SDT ring `R` with `2` invertible, `Ring.deltaSubring R` is a two-sided ideal and
coincides with `(Ring.jacobson R).toNonUnitalSubring`. -/
theorem IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two [IsSDTRing R]
    (h2 : IsUnit (2 : R)) :
    (∀ r : R, ∀ d ∈ deltaSubring R, r * d ∈ deltaSubring R ∧ d * r ∈ deltaSubring R) ∧
      deltaSubring R = (Ring.jacobson R).toNonUnitalSubring := by
  obtain ⟨u2, hu2⟩ := h2
  have hideal : ∀ r : R, ∀ d ∈ deltaSubring R, r * d ∈ deltaSubring R ∧ d * r ∈ deltaSubring R := by
    intro r d hd
    obtain ⟨f, b', hf, hb', _, hr⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem r)
    refine ⟨?_, ?_⟩
    · obtain ⟨e, b, he, hb, _, hrd⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem (r * d))
      have hfd : f * d ∈ deltaSubring R := by
        have h2fd : 2 * f * d ∈ deltaSubring R := hf.two_mul_mul_mem_deltaSubring hd
        have heq : ↑u2⁻¹ * (2 * f * d) = f * d := by
          rw [← mul_assoc, ← mul_assoc, ← hu2, u2.inv_mul, one_mul]
        exact heq ▸ mul_mem_deltaSubring_of_isUnit_left u2⁻¹.isUnit h2fd
      have he_sub : e - f * d ∈ deltaSubring R := by
        have heq : e - f * d = b' * d - b := by
          have hrs : e + b = f * d + b' * d := by rw [← hrd, hr, add_mul]
          exact sub_eq_iff_eq_add.mpr (eq_sub_iff_add_eq.mpr hrs |> fun h ↦ by
            rw [h]; abel)
        exact heq ▸ (deltaSubring R).sub_mem ((deltaSubring R).mul_mem hb' hd) hb
      have he_mem : e ∈ deltaSubring R := by
        have heq : e = (e - f * d) + f * d := (sub_add_cancel e (f * d)).symm
        exact heq ▸ (deltaSubring R).add_mem he_sub hfd
      have he2_mem : e ^ 2 ∈ deltaSubring R := sq e ▸ (deltaSubring R).mul_mem he_mem he_mem
      have he2_zero : e ^ 2 = 0 := he.isIdempotentElem_sq.eq_zero_of_mem_deltaSubring he2_mem
      have he_zero : e = 0 := by rw [← he.mul_sq, he2_zero, mul_zero]
      rw [hrd, he_zero, zero_add]
      exact hb
    · obtain ⟨e, b, he, hb, _, hdr⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem (d * r))
      have hdf : d * f ∈ deltaSubring R := by
        have h2df : 2 * (d * f) ∈ deltaSubring R := hf.two_mul_mul_right_mem_deltaSubring hd
        have heq : ↑u2⁻¹ * (2 * (d * f)) = d * f := by
          rw [← mul_assoc, ← hu2, u2.inv_mul, one_mul]
        exact heq ▸ mul_mem_deltaSubring_of_isUnit_left u2⁻¹.isUnit h2df
      have he_sub : e - d * f ∈ deltaSubring R := by
        have heq : e - d * f = d * b' - b := by
          have hrs : e + b = d * f + d * b' := by rw [← hdr, hr, mul_add]
          exact sub_eq_iff_eq_add.mpr (eq_sub_iff_add_eq.mpr hrs |> fun h ↦ by
            rw [h]; abel)
        exact heq ▸ (deltaSubring R).sub_mem ((deltaSubring R).mul_mem hd hb') hb
      have he_mem : e ∈ deltaSubring R := by
        have heq : e = (e - d * f) + d * f := (sub_add_cancel e (d * f)).symm
        exact heq ▸ (deltaSubring R).add_mem he_sub hdf
      have he2_mem : e ^ 2 ∈ deltaSubring R := sq e ▸ (deltaSubring R).mul_mem he_mem he_mem
      have he2_zero : e ^ 2 = 0 := he.isIdempotentElem_sq.eq_zero_of_mem_deltaSubring he2_mem
      have he_zero : e = 0 := by rw [← he.mul_sq, he2_zero, mul_zero]
      rw [hdr, he_zero, zero_add]
      exact hb
  exact ⟨hideal, deltaSubring_eq_jacobson_iff_two_sided_ideal.mp hideal⟩

/-- In an SDT ring `R` with `3` invertible, every element `a : R` is an SDI element. -/
theorem IsSDTRing.isSDIElem_of_isUnit_three [IsSDTRing R] (h3 : IsUnit (3 : R)) (a : R) :
    IsSDIElem a := by
  have h2_jac : (2 : R) ∈ Ring.jacobson R := IsSDTRing.isUnit_three_iff_two_mem_jacobson.mp h3
  obtain ⟨f, d, hf, hd, hcomm, ha⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem a)
  have hf_sub_sq : (f - f ^ 2) ^ 2 ∈ Ring.jacobson R := by
    have he4 : f ^ 4 = f ^ 2 := by rw [pow_succ, hf.eq, ← sq]
    have hsq : (f - f ^ 2) ^ 2 = -(2 * (f - f ^ 2)) := by
      calc (f - f ^ 2) ^ 2 = f ^ 2 - 2 * f ^ 3 + f ^ 4 := by
              rw [sq]; noncomm_ring
        _ = -(2 * (f - f ^ 2)) := by
            rw [hf.eq, he4]
            noncomm_ring
    rw [hsq]
    exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_right (f - f ^ 2) h2_jac)
  have hf_sub_jac : f - f ^ 2 ∈ Ring.jacobson R := by
    have hred : IsReduced (R ⧸ Ring.jacobson R) := IsSDTRing.isReduced_quotient_jacobson R
    have hq2 : (Ideal.Quotient.mk (Ring.jacobson R) (f - f ^ 2)) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hf_sub_sq
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ ⟨2, hq2⟩)
  have hb_mem : (f - f ^ 2) + d ∈ deltaSubring R :=
    (deltaSubring R).add_mem (mem_deltaSubring_of_mem_jacobson hf_sub_jac) hd
  have hcomm_f2 : Commute (f ^ 2) ((f - f ^ 2) + d) := by
    refine Commute.add_right ?_ (hcomm.pow_left 2)
    rw [Commute, SemiconjBy, sq]
    noncomm_ring
  refine ⟨f ^ 2, (f - f ^ 2) + d, hf.isIdempotentElem_sq, hb_mem, hcomm_f2, ?_⟩
  rw [ha]
  abel

/-- Every SDT ring `R` with `3` invertible is an SDI ring. -/
theorem IsSDTRing.isSDIRing_of_isUnit_three [IsSDTRing R] (h3 : IsUnit (3 : R)) :
    IsSDIRing R where
  isSDIElem a := IsSDTRing.isSDIElem_of_isUnit_three h3 a

end QuotientAndTwoThree

end Ring

/-! ### 7. SDI Rings, ΔU-Rings, and Uniquely Clean Rings -/

namespace Ring

section SDIAndUniquelyClean

variable {R : Type*} [Ring R]

variable (R) in
/-- Every SDI ring is a ΔU-ring (`u - 1 ∈ Ring.deltaSubring R` for every unit `u : R`). -/
instance (priority := 100) IsSDIRing.toIsDeltaURing [IsSDIRing R] : IsDeltaURing R where
  sub_one_mem_deltaSubring {u} hu := by
    obtain ⟨e, d, he, hd, _, hu_eq⟩ := isSDIElem_iff.mp (IsSDIRing.isSDIElem u)
    have he_unit : IsUnit e := by
      have heq : (-d) + u = e := by rw [hu_eq]; abel
      exact heq ▸ isUnit_add_of_mem_deltaSubring ((deltaSubring R).neg_mem hd) hu
    have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    have hsub : u - 1 = d := by rw [hu_eq, he1, add_sub_cancel_left]
    exact hsub ▸ hd

/-- Sum-of-units characterization of `Ring.IsDeltaURing`: `R` is a ΔU-ring if and only if
`u + v ∈ Ring.deltaSubring R` for all units `u, v : R`, and in that case
`Ring.deltaSubring R` coincides with `{x : R | ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x}`. -/
theorem isDeltaURing_iff_sum_units_and_eq :
    (IsDeltaURing R ↔ ∀ u v : R, IsUnit u → IsUnit v → u + v ∈ deltaSubring R) ∧
      (IsDeltaURing R → (deltaSubring R : Set R) =
        {x : R | ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x}) :=
  ⟨⟨fun h _ _ hu hv ↦ isDeltaURing_iff_forall_unit_add_unit_mem.mp h hu hv,
    fun h ↦ isDeltaURing_iff_forall_unit_add_unit_mem.mpr fun _ _ hu hv ↦ h _ _ hu hv⟩,
   fun h ↦ @deltaSubring_eq_set_add_units R _ h⟩

/-- A ring `R` is uniquely clean if and only if it is an SDI ring and every idempotent in `R` is
central (`Ring.IsIdempotentCentral R`). -/
theorem isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral :
    IsUniquelyCleanRing R ↔ IsSDIRing R ∧ IsIdempotentCentral R := by
  refine ⟨fun huc ↦ ⟨⟨fun a ↦ ?_⟩, inferInstance⟩, fun ⟨hsdi, hcent⟩ ↦ ?_⟩
  · obtain ⟨_, hjac⟩ :=
      isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson.mp huc
    obtain ⟨e, he, hae⟩ := hjac a
    exact ⟨e, a - e, he, mem_deltaSubring_of_mem_jacobson hae,
      IsIdempotentCentral.commute_of_isIdempotentElem he (a - e), (add_sub_cancel e a).symm⟩
  · refine isUniquelyCleanRing_iff.mpr fun a ↦ isUniquelyCleanElem_iff.mpr ?_
    obtain ⟨e₀, d₀, he₀, hd₀, _, ha1⟩ := isSDIElem_iff.mp (hsdi.isSDIElem (a + 1))
    have hu₀ : IsUnit (a - e₀) := by
      have heq : a - e₀ = -(1 - d₀) := by
        have h1 : a - e₀ = d₀ - 1 :=
          sub_eq_iff_eq_add.mpr (by rw [← add_sub_cancel_right a 1, ha1]; abel)
        rw [h1, neg_sub]
      exact heq ▸ (isUnit_one_sub_of_mem_deltaSubring hd₀).neg
    refine ⟨e₀, ⟨he₀, hu₀⟩, fun f ⟨hf, huf⟩ ↦ ?_⟩
    have hdu : IsDeltaURing R := IsSDIRing.toIsDeltaURing R
    have hef_delta : f - e₀ ∈ deltaSubring R := by
      have heq : (a - e₀) + -(a - f) = f - e₀ := by abel
      exact heq ▸ (isDeltaURing_iff_sum_units_and_eq.1.mp hdu) (a - e₀) (-(a - f)) hu₀ huf.neg
    have hcomm_fe : Commute f e₀ := IsIdempotentCentral.commute_of_isIdempotentElem hf e₀
    have htri : IsTripotentElem (f - e₀) := by
      have hsq : (f - e₀) ^ 2 = f + e₀ - 2 * (f * e₀) := by
        calc (f - e₀) ^ 2 = f * f - f * e₀ - e₀ * f + e₀ * e₀ := by rw [sq]; noncomm_ring
          _ = f + e₀ - 2 * (f * e₀) := by
              rw [hf.eq, he₀.eq, ← hcomm_fe.eq]
              noncomm_ring
      rw [isTripotentElem_iff, pow_succ, hsq]
      have hfe_f : f * e₀ * f = f * e₀ := by
        rw [mul_assoc f e₀ f, ← hcomm_fe.eq, ← mul_assoc, hf.eq]
      have hfe_e : f * e₀ * e₀ = f * e₀ := by rw [mul_assoc, he₀.eq]
      calc (f + e₀ - 2 * (f * e₀)) * (f - e₀)
          = f * f - f * e₀ + e₀ * f - e₀ * e₀ - 2 * (f * e₀ * f) + 2 * (f * e₀ * e₀) := by
              noncomm_ring
        _ = f - f * e₀ + f * e₀ - e₀ - 2 * (f * e₀) + 2 * (f * e₀) := by
            rw [hf.eq, he₀.eq, ← hcomm_fe.eq, hfe_f, hfe_e]
        _ = f - e₀ := by abel
    have hsq_mem : (f - e₀) ^ 2 ∈ deltaSubring R :=
      sq (f - e₀) ▸ (deltaSubring R).mul_mem hef_delta hef_delta
    have hsq_zero : (f - e₀) ^ 2 = 0 :=
      htri.isIdempotentElem_sq.eq_zero_of_mem_deltaSubring hsq_mem
    exact sub_eq_zero.mp (by rw [← htri.mul_sq, hsq_zero, mul_zero])

end SDIAndUniquelyClean

end Ring

/-! ### 8. Concrete Non-Vacuity and Separation Witnesses -/

namespace ZMod

/-- `ZMod 2` is a nontrivial SDI ring. -/
instance isSDIRing_two : Ring.IsSDIRing (ZMod 2) where
  isSDIElem x :=
    ⟨x, 0, by rw [IsIdempotentElem]; revert x; decide, (Ring.deltaSubring (ZMod 2)).zero_mem,
      Commute.zero_right x, (add_zero x).symm⟩

/-- `ZMod 2` is a nontrivial SDT ring. -/
instance isSDTRing_two : Ring.IsSDTRing (ZMod 2) :=
  inferInstance

/-- `ZMod 2` is a nontrivial strongly `2`-nil-clean ring. -/
instance isStronglyTwoNilClean_two : Ring.IsStronglyTwoNilClean (ZMod 2) where
  exists_decomp x :=
    ⟨x, 0, IsTripotentElem.of_isIdempotentElem (by rw [IsIdempotentElem]; revert x; decide),
      IsNilpotent.zero, Commute.zero_right x, (add_zero x).symm⟩

/-- `ZMod 2` is a nontrivial semi-tripotent ring. -/
instance isSemiTripotent_two : Ring.IsSemiTripotent (ZMod 2) where
  exists_decomp x :=
    ⟨x, 0, IsTripotentElem.of_isIdempotentElem (by rw [IsIdempotentElem]; revert x; decide),
      (Ring.jacobson (ZMod 2)).zero_mem, (add_zero x).symm⟩

/-- `ZMod 3` is a nontrivial SDT ring (`x ^ 3 = x` for every `x : ZMod 3`). -/
instance isSDTRing_three : Ring.IsSDTRing (ZMod 3) where
  isSDTElem x :=
    ⟨x, 0, by rw [isTripotentElem_iff]; revert x; decide, (Ring.deltaSubring (ZMod 3)).zero_mem,
      Commute.zero_right x, (add_zero x).symm⟩

/-- `ZMod 3` is a nontrivial strongly `2`-nil-clean ring. -/
instance isStronglyTwoNilClean_three : Ring.IsStronglyTwoNilClean (ZMod 3) where
  exists_decomp x :=
    ⟨x, 0, by rw [isTripotentElem_iff]; revert x; decide, IsNilpotent.zero,
      Commute.zero_right x, (add_zero x).symm⟩

/-- `ZMod 3` is a nontrivial semi-tripotent ring. -/
instance isSemiTripotent_three : Ring.IsSemiTripotent (ZMod 3) where
  exists_decomp x :=
    ⟨x, 0, by rw [isTripotentElem_iff]; revert x; decide, (Ring.jacobson (ZMod 3)).zero_mem,
      (add_zero x).symm⟩

/-- `ZMod 3` is an SDT ring that is not an SDI ring (`Ring.IsSDIRing` implies `Ring.IsDeltaURing`,
which fails on `ZMod 3`). -/
theorem not_isSDIRing_three : ¬ Ring.IsSDIRing (ZMod 3) := fun _ ↦
  ZMod.not_isDeltaURing_three (Ring.IsSDIRing.toIsDeltaURing (ZMod 3))

/-- `ZMod 4` is a nontrivial SDI ring (`(2 : ZMod 4) ∈ Ring.jacobson (ZMod 4)` and `3` is a
unit). -/
instance isSDIRing_four : Ring.IsSDIRing (ZMod 4) :=
  (Ring.isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral.mp
    ZMod.isUniquelyCleanRing_four).1

/-- `ZMod 4` is a nontrivial SDT ring. -/
instance isSDTRing_four : Ring.IsSDTRing (ZMod 4) :=
  inferInstance

/-- `ZMod 4` is a nontrivial strongly `2`-nil-clean ring. -/
instance isStronglyTwoNilClean_four : Ring.IsStronglyTwoNilClean (ZMod 4) where
  exists_decomp x := by
    have h2nil : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, IsTripotentElem.zero, IsNilpotent.zero, Commute.zero_right 0, rfl⟩
    · exact ⟨1, 0, IsTripotentElem.one, IsNilpotent.zero, Commute.zero_right 1, by decide⟩
    · exact ⟨0, 2, IsTripotentElem.zero, h2nil, Commute.zero_left 2, by decide⟩
    · exact ⟨1, 2, IsTripotentElem.one, h2nil, Commute.one_left 2, by decide⟩

/-- `ZMod 4` is a nontrivial semi-tripotent ring. -/
instance isSemiTripotent_four : Ring.IsSemiTripotent (ZMod 4) where
  exists_decomp x := by
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, IsTripotentElem.zero, (Ring.jacobson (ZMod 4)).zero_mem, rfl⟩
    · exact ⟨1, 0, IsTripotentElem.one, (Ring.jacobson (ZMod 4)).zero_mem, by decide⟩
    · exact ⟨0, 2, IsTripotentElem.zero, Ring.two_mem_jacobson_zmod_four, by decide⟩
    · exact ⟨1, 2, IsTripotentElem.one, Ring.two_mem_jacobson_zmod_four, by decide⟩

/-- In `ZMod 9`, `(3 : ZMod 9)` belongs to the Jacobson radical `Ring.jacobson (ZMod 9)`. -/
theorem three_mem_jacobson_nine : (3 : ZMod 9) ∈ Ring.jacobson (ZMod 9) :=
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    ⟨2, by
      calc (y * (3 : ZMod 9)) ^ 2 = y ^ 2 * (3 : ZMod 9) ^ 2 := by ring
        _ = 0 := by rw [show (3 : ZMod 9) ^ 2 = 0 by decide, mul_zero]⟩

private lemma zmod_nine_decomp (x : ZMod 9) :
    ∃ e d : ZMod 9, IsTripotentElem e ∧ (d = 0 ∨ d = 3 ∨ d = 6) ∧ x = e + d := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
    revert x; decide
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, IsTripotentElem.zero, Or.inl rfl, rfl⟩
  · exact ⟨1, 0, IsTripotentElem.one, Or.inl rfl, by decide⟩
  · exact ⟨-1, 3, IsTripotentElem.one.neg, Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨0, 3, IsTripotentElem.zero, Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨1, 3, IsTripotentElem.one, Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨-1, 6, IsTripotentElem.one.neg, Or.inr (Or.inr rfl), by decide⟩
  · exact ⟨0, 6, IsTripotentElem.zero, Or.inr (Or.inr rfl), by decide⟩
  · exact ⟨1, 6, IsTripotentElem.one, Or.inr (Or.inr rfl), by decide⟩
  · exact ⟨-1, 0, IsTripotentElem.one.neg, Or.inl rfl, by decide⟩

/-- `ZMod 9` is a nontrivial SDT ring (`(3 : ZMod 9) ∈ Ring.jacobson (ZMod 9)` and `2` is a
unit). -/
instance isSDTRing_nine : Ring.IsSDTRing (ZMod 9) where
  isSDTElem x := by
    obtain ⟨e, d, he, hd, hx⟩ := zmod_nine_decomp x
    have h3 : (3 : ZMod 9) ∈ Ring.deltaSubring (ZMod 9) :=
      Ring.mem_deltaSubring_of_mem_jacobson three_mem_jacobson_nine
    have h6 : (6 : ZMod 9) ∈ Ring.deltaSubring (ZMod 9) := by
      rw [show (6 : ZMod 9) = 3 + 3 by decide]
      exact (Ring.deltaSubring (ZMod 9)).add_mem h3 h3
    have hd_delta : d ∈ Ring.deltaSubring (ZMod 9) := by
      rcases hd with rfl | rfl | rfl
      · exact (Ring.deltaSubring (ZMod 9)).zero_mem
      · exact h3
      · exact h6
    exact ⟨e, d, he, hd_delta, Commute.all e d, hx⟩

/-- `ZMod 9` is a nontrivial strongly `2`-nil-clean ring. -/
instance isStronglyTwoNilClean_nine : Ring.IsStronglyTwoNilClean (ZMod 9) where
  exists_decomp x := by
    obtain ⟨e, d, he, hd, hx⟩ := zmod_nine_decomp x
    have hd_nil : IsNilpotent d := by
      rcases hd with rfl | rfl | rfl
      · exact IsNilpotent.zero
      · exact ⟨2, by decide⟩
      · exact ⟨2, by decide⟩
    exact ⟨e, d, he, hd_nil, Commute.all e d, hx⟩

/-- `ZMod 9` is a nontrivial semi-tripotent ring. -/
instance isSemiTripotent_nine : Ring.IsSemiTripotent (ZMod 9) where
  exists_decomp x := by
    obtain ⟨e, d, he, hd, hx⟩ := zmod_nine_decomp x
    have h6 : (6 : ZMod 9) ∈ Ring.jacobson (ZMod 9) := by
      rw [show (6 : ZMod 9) = 3 + 3 by decide]
      exact (Ring.jacobson (ZMod 9)).add_mem three_mem_jacobson_nine three_mem_jacobson_nine
    have hd_jac : d ∈ Ring.jacobson (ZMod 9) := by
      rcases hd with rfl | rfl | rfl
      · exact (Ring.jacobson (ZMod 9)).zero_mem
      · exact three_mem_jacobson_nine
      · exact h6
    exact ⟨e, d, he, hd_jac, hx⟩

/-- In `ZMod 9`, `2` is a unit, so `Ring.deltaSubring (ZMod 9)` equals
`(Ring.jacobson (ZMod 9)).toNonUnitalSubring`. -/
theorem deltaSubring_eq_jacobson_nine :
    Ring.deltaSubring (ZMod 9) = (Ring.jacobson (ZMod 9)).toNonUnitalSubring :=
  (Ring.IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two
    (⟨⟨2, 5, by decide, by decide⟩, rfl⟩ : IsUnit (2 : ZMod 9))).2

/-- `ZMod 9` is an SDT ring with `Δ = J` that is not an SDI ring (`IsUnit (2 : ZMod 9)` yet
`2 - 1 = 1 ∉ Ring.deltaSubring (ZMod 9)`). -/
theorem not_isSDIRing_nine : ¬ Ring.IsSDIRing (ZMod 9) := fun _ ↦ by
  have _ : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have hdu : Ring.IsDeltaURing (ZMod 9) := Ring.IsSDIRing.toIsDeltaURing (ZMod 9)
  have hu2 : IsUnit (2 : ZMod 9) := ⟨⟨2, 5, by decide, by decide⟩, rfl⟩
  have hmem : (2 : ZMod 9) - 1 ∈ Ring.deltaSubring (ZMod 9) :=
    hdu.sub_one_mem_deltaSubring hu2
  rw [show (2 : ZMod 9) - 1 = 1 by decide] at hmem
  exact Ring.one_notMem_deltaSubring hmem

/-- `ZMod 6` is a nontrivial SDT ring (via `ZMod 6 ≃+* ZMod 2 × ZMod 3`). -/
instance isSDTRing_six : Ring.IsSDTRing (ZMod 6) :=
  (RingEquiv.isSDTRing_iff (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3))).mpr inferInstance

/-- `ZMod 6` is an SDT ring that is not an SDI ring (via `ZMod 6 ≃+* ZMod 2 × ZMod 3`). -/
theorem not_isSDIRing_six : ¬ Ring.IsSDIRing (ZMod 6) := fun h6 ↦ by
  have hprod : Ring.IsSDIRing (ZMod 2 × ZMod 3) :=
    (RingEquiv.isSDIRing_iff (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3))).mp h6
  exact not_isSDIRing_three (Prod.isSDIRing_iff.mp hprod).2

end ZMod

end Papers.arxiv_2501_14632
