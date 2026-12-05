/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Javan, Ahmad Moussavi, Peter Danchev,
   "Generalizing Semi-$n$-Potent Rings", arXiv:2501.14632, https://arxiv.org/abs/2501.14632.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Papers.arxiv_2501_14632.Basic

import TauCeti.RingTheory.LocalRing.Residue

/-!
# Structure Theory and Main Characterization of Strongly Δ-Tripotent Rings (`arXiv:2501.14632`)

This module formalizes Section 3 (*The Main Characterization*, lines 518–593) of Arash Javan,
Ahmad Moussavi, and Peter Danchev, *Generalizing Semi-$n$-Potent Rings* (`arXiv:2501.14632`).

We introduce tripotent rings (`Ring.IsTripotentRing`), subdirect products of copies of `ZMod 3`
(`Ring.IsSubdirectProductOfZModThree`), and Yaqub rings (`Ring.IsYaqubRing`), proving Jacobson's
commutativity theorem for tripotent rings (`Ring.IsTripotentRing.mul_comm`) and the Chen–Sheibani
characterization of Yaqub rings
(`Ring.isYaqubRing_iff_nontrivial_and_isTripotentRing_and_isNilpotent_three`).
We establish locality of SDT domains, SDT permanence of local strongly `2`-nil-clean and local
semi-tripotent rings, the Chinese Remainder structure decomposition of `R ⧸ Ring.jacobson R` into
a Boolean ring and a `ZMod 3`-subdirect factor (together with a counterexample on `ZMod 2` to the
literal non-zero second-factor requirement), the residue field dichotomy `ZMod 2` or `ZMod 3` for
local SDT rings, annihilator inclusions for SDT representations, and descent of SDT elements and
the SDT ring property to idempotent corner rings `he.Corner`.

## Main declarations

* `Ring.IsTripotentRing`, `Ring.isTripotentRing_def`, `Ring.isTripotentRing_iff`,
  `Ring.IsTripotentRing.toIsReduced`, `Ring.IsTripotentRing.toIsSDTRing`,
  `Ring.IsTripotentRing.isIdempotentCentral`, `Ring.IsTripotentRing.mul_comm`,
  `Ring.IsTripotentRing.toCommRing`, `Ring.mul_comm_of_isTripotentRing_of_three_eq_zero`,
  `RingEquiv.isTripotentRing_iff`, `Prod.isTripotentRing_iff`, `Pi.isTripotentRing_iff`:
  tripotent rings, reducedness, commutativity, and isomorphism/product transfers.
* `Ring.IsSubdirectProductOfZModThree`, `Ring.IsYaqubRing`,
  `Ring.isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero`,
  `Ring.isSubdirectProductOfZModThree_iff_isTripotentRing_and_isNilpotent_three`,
  `Ring.isYaqubRing_iff_nontrivial_and_isTripotentRing_and_isNilpotent_three`,
  `Ring.isYaqubRing_iff_nontrivial_and_isTripotentRing_and_three_eq_zero`:
  subdirect products of `ZMod 3` and Yaqub rings.
* `IsTripotentElem.eq_zero_or_eq_one_or_eq_neg_one`,
  `Ring.IsSDTRing.isLocalRing_of_isDomain`,
  `Ring.IsStronglyTwoNilClean.toIsSDTRing_of_isLocalRing`,
  `Ring.IsSemiTripotent.toIsSDTRing_of_isLocalRing`:
  locality of SDT domains and SDT property of local strongly `2`-nil-clean and local
  semi-tripotent rings.
* `Ring.IsSDTRing.quotientJacobsonProdEquiv`, `Ring.IsSDTRing.booleanRingQuotientTwo`,
  `Ring.IsSDTRing.isTripotentRing_quotient_three`,
  `Ring.IsSDTRing.isSubdirectProductOfZModThree_quotient_three`,
  `Ring.IsSDTRing.subsingleton_or_isYaqubRing_quotient_three`,
  `Ring.IsSDTRing.isYaqubRing_quotient_three_iff_two_notMem_jacobson`,
  `Ring.IsSDTRing.isTripotentRing_quotient_jacobson`,
  `Ring.IsSDTRing.mul_comm_quotient_jacobson`,
  `Ring.IsSDTRing.quotient_jacobson_equiv_prod_boolean_yaqub`,
  `ZMod.boolean_and_yaqub_non_zero_counterexample`:
  main structure theorem splitting `R ⧸ Ring.jacobson R` into Boolean and `3`-torsion tripotent
  factors, together with the `ZMod 2` counterexample to unconditional non-triviality of `R₂`.
* `Ring.IsSDTRing.quotientJacobsonEquivZModTwo`,
  `Ring.IsSDTRing.quotientJacobsonEquivZModThree`,
  `Ring.IsSDTRing.quotient_jacobson_equiv_zmod_two_or_three`:
  residue division ring classification (`ZMod 2` or `ZMod 3`) for local SDT rings.
* `Ring.IsSDTRep.leftAnnihilator_le`, `Ring.IsSDTRep.rightAnnihilator_le`,
  `Ring.IsSDTRep.leftAnnihilator_subset`, `Ring.IsSDTRep.rightAnnihilator_subset`,
  `Ring.IsSDTRep.annihilator_subset`,
  `IsIdempotentElem.isSDTElem_corner_of_isSDTElem`, `IsIdempotentElem.isSDTRing_corner`:
  annihilator inclusions for SDT representations and permanence of SDT elements and SDT rings on
  idempotent corners `eRe`.

## Source correspondence

In `main.tex` (Section 3, lines 518–593):

* Proposition (`main.tex`, line 522, `\label{local}`): `Ring.IsSDTRing.isLocalRing_of_isDomain`.
* Unlabeled Corollary (`main.tex`, line 530):
  `Ring.IsStronglyTwoNilClean.toIsSDTRing_of_isLocalRing`.
* `\label{semitrip}` (`main.tex`, line 538): `Ring.IsSemiTripotent.toIsSDTRing_of_isLocalRing`.
* Tripotent and Yaqub ring definitions & Chen–Sheibani characterization (`main.tex`, line 544):
  `Ring.IsTripotentRing`, `Ring.IsSubdirectProductOfZModThree`, `Ring.IsYaqubRing`,
  `Ring.isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero`,
  `Ring.isYaqubRing_iff_nontrivial_and_isTripotentRing_and_isNilpotent_three`.
* `\label{boolean and yaqub}` (`main.tex`, line 550, repaired):
  `Ring.IsSDTRing.quotientJacobsonProdEquiv`, `Ring.IsSDTRing.isTripotentRing_quotient_jacobson`,
  `Ring.IsSDTRing.quotient_jacobson_equiv_prod_boolean_yaqub`,
  `ZMod.boolean_and_yaqub_non_zero_counterexample`.
* Element annihilators (`main.tex`, line 564): `Ring.elemLeftAnnihilator`,
  `Ring.elemRightAnnihilator`.
* `\label{ann}` (`main.tex`, line 570): `Ring.IsSDTRep.leftAnnihilator_subset`,
  `Ring.IsSDTRep.rightAnnihilator_subset`, `Ring.IsSDTRep.annihilator_subset`.
* Unlabeled corner-element lemma (`main.tex`, line 578):
  `IsIdempotentElem.isSDTElem_corner_of_isSDTElem`.
* `\label{corner ring}` (`main.tex`, line 590): `IsIdempotentElem.isSDTRing_corner`.
-/

public section

namespace Papers.arxiv_2501_14632

open _root_.Ring _root_.ZMod

universe u v

/-! ### 1. Tripotent Rings, Commutativity, and Permanence -/

namespace Ring

section TripotentSemiring

variable (R : Type*) [Semiring R]

/-- A semiring `R` is a *tripotent ring* if every element of `R` satisfies `x ^ 3 = x`. -/
class IsTripotentRing : Prop where
  /-- Every element of `R` is tripotent. -/
  isTripotentElem : ∀ x : R, IsTripotentElem x

/-- Definitional characterization of `Ring.IsTripotentRing`. -/
theorem isTripotentRing_def : IsTripotentRing R ↔ ∀ x : R, IsTripotentElem x :=
  ⟨fun h ↦ h.isTripotentElem, fun h ↦ ⟨h⟩⟩

variable {R} in
/-- Unfolding characterization of `Ring.IsTripotentRing`. -/
@[grind =]
theorem isTripotentRing_iff : IsTripotentRing R ↔ ∀ x : R, IsTripotentElem x :=
  ⟨fun h ↦ h.isTripotentElem, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton semiring is vacuously a tripotent ring. -/
instance instIsTripotentRingOfSubsingleton [Subsingleton R] : IsTripotentRing R where
  isTripotentElem _ := Subsingleton.elim _ _

/-- Every tripotent semiring is reduced (`x ^ n = 0 → x = 0`). -/
instance (priority := 100) IsTripotentRing.toIsReduced [IsTripotentRing R] : IsReduced R := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro x hx
  rw [← (IsTripotentRing.isTripotentElem x).mul_sq, hx, mul_zero]

variable {R} in
/-- In any tripotent semiring, if `(3 : R)` is nilpotent, then `(3 : R) = 0`. -/
theorem IsTripotentRing.three_eq_zero_of_isNilpotent [IsTripotentRing R]
    (h3 : IsNilpotent (3 : R)) : (3 : R) = 0 :=
  IsReduced.eq_zero (3 : R) h3

variable {R} in
/-- Any surjective ring homomorphism out of a tripotent semiring preserves
`Ring.IsTripotentRing`. -/
theorem IsTripotentRing.of_surjective {S : Type*} [Semiring S] [IsTripotentRing R]
    {f : R →+* S} (hf : Function.Surjective f) : IsTripotentRing S where
  isTripotentElem s := by
    obtain ⟨r, rfl⟩ := hf s
    exact (IsTripotentRing.isTripotentElem r).map f

end TripotentSemiring

end Ring

namespace BooleanRing

/-- Every Boolean ring is a tripotent ring. -/
instance (priority := 100) toIsTripotentRing {B : Type*} [BooleanRing B] :
    Ring.IsTripotentRing B where
  isTripotentElem x := IsTripotentElem.of_isIdempotentElem (BooleanRing.isIdempotentElem x)

end BooleanRing

namespace RingEquiv

/-- Semiring isomorphisms preserve and reflect `Ring.IsTripotentRing`. -/
theorem isTripotentRing_iff {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    Ring.IsTripotentRing R ↔ Ring.IsTripotentRing S :=
  ⟨fun _ ↦ Ring.IsTripotentRing.of_surjective (f := (σ : R →+* S)) σ.surjective,
   fun _ ↦ Ring.IsTripotentRing.of_surjective (f := (σ.symm : S →+* R)) σ.symm.surjective⟩

end RingEquiv

namespace Prod

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Binary products of tripotent semirings are tripotent semirings. -/
instance instIsTripotentRing [Ring.IsTripotentRing R] [Ring.IsTripotentRing S] :
    Ring.IsTripotentRing (R × S) where
  isTripotentElem x := Prod.isTripotentElem_iff.mpr
    ⟨Ring.IsTripotentRing.isTripotentElem x.1, Ring.IsTripotentRing.isTripotentElem x.2⟩

/-- A binary product `R × S` is a tripotent semiring if and only if both factors are tripotent. -/
@[simp, grind =]
theorem isTripotentRing_iff :
    Ring.IsTripotentRing (R × S) ↔ Ring.IsTripotentRing R ∧ Ring.IsTripotentRing S :=
  ⟨fun _ ↦ ⟨Ring.IsTripotentRing.of_surjective (f := RingHom.fst R S) Prod.fst_surjective,
      Ring.IsTripotentRing.of_surjective (f := RingHom.snd R S) Prod.snd_surjective⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

end Prod

namespace Pi

variable {I : Type*} {R : I → Type*} [∀ i, Semiring (R i)]

/-- Indexed products of tripotent semirings are tripotent semirings. -/
instance instIsTripotentRing [∀ i, Ring.IsTripotentRing (R i)] :
    Ring.IsTripotentRing (∀ i, R i) where
  isTripotentElem x := Pi.isTripotentElem_iff.mpr fun i ↦ Ring.IsTripotentRing.isTripotentElem (x i)

/-- An indexed product `∀ i, R i` is a tripotent semiring if and only if every factor is
tripotent. -/
@[simp]
theorem isTripotentRing_iff :
    Ring.IsTripotentRing (∀ i, R i) ↔ ∀ i, Ring.IsTripotentRing (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hx := Pi.isTripotentElem_iff.mp (h.isTripotentElem (Pi.single i x)) i
  simpa only [Pi.single_eq_same] using hx

end Pi

namespace Ring

section TripotentRing

variable {R : Type*} [Ring R]

/-- Every quotient of a tripotent ring by a two-sided ideal is a tripotent ring. -/
instance IsTripotentRing.quotient [IsTripotentRing R] (I : Ideal R) [I.IsTwoSided] :
    IsTripotentRing (R ⧸ I) :=
  IsTripotentRing.of_surjective Ideal.Quotient.mk_surjective

/-- Every tripotent ring is an SDT ring (`a = a + 0`). -/
instance (priority := 100) IsTripotentRing.toIsSDTRing [IsTripotentRing R] : IsSDTRing R where
  isSDTElem a := ⟨a, 0, IsTripotentRing.isTripotentElem a, (deltaSubring R).zero_mem,
    Commute.zero_right a, (add_zero a).symm⟩

/-- In any tripotent ring `R`, `(6 : R) = 0` (`2 ^ 3 = 2`). -/
theorem IsTripotentRing.six_eq_zero [IsTripotentRing R] : (6 : R) = 0 := by
  have h2 : (2 : R) ^ 3 = 2 := (IsTripotentRing.isTripotentElem (2 : R)).eq
  calc (6 : R) = (2 : R) ^ 3 - 2 := by norm_num
    _ = 0 := sub_eq_zero.mpr h2

/-- Every tripotent ring has trivial Jacobson radical `Ring.jacobson R = ⊥`. -/
theorem IsTripotentRing.jacobson_eq_bot [IsTripotentRing R] : Ring.jacobson R = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
  have hx2_mem : x ^ 2 ∈ deltaSubring R :=
    mem_deltaSubring_of_mem_jacobson (sq x ▸ (Ring.jacobson R).mul_mem_left x hx)
  have hx2 : x ^ 2 = 0 :=
    (IsTripotentRing.isTripotentElem x).isIdempotentElem_sq.eq_zero_of_mem_deltaSubring hx2_mem
  rw [← (IsTripotentRing.isTripotentElem x).mul_sq, hx2, mul_zero]

private lemma isIdempotentCentral_of_isReduced [IsReduced R] : IsIdempotentCentral R where
  mem_center_of_isIdempotentElem e he := Subsemiring.mem_center_iff.mpr fun r ↦ by
    have h1 : e * r * (1 - e) = 0 := by
      refine IsReduced.eq_zero _ ⟨2, ?_⟩
      calc (e * r * (1 - e)) ^ 2
          = e * r * ((1 - e) * e) * r * (1 - e) := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
    have h2 : (1 - e) * r * e = 0 := by
      refine IsReduced.eq_zero _ ⟨2, ?_⟩
      calc ((1 - e) * r * e) ^ 2
          = (1 - e) * r * (e * (1 - e)) * r * e := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
    have hdiff : r * e - e * r = (1 - e) * r * e - e * r * (1 - e) := by noncomm_ring
    exact sub_eq_zero.mp (by rw [hdiff, h1, h2, sub_zero])

/-- In any tripotent ring, every idempotent element is central. -/
instance (priority := 100) IsTripotentRing.isIdempotentCentral [IsTripotentRing R] :
    IsIdempotentCentral R :=
  isIdempotentCentral_of_isReduced

private lemma sq_commute_of_isTripotentRing [IsTripotentRing R] (z r : R) :
    z ^ 2 * r = r * z ^ 2 :=
  (IsIdempotentCentral.commute_of_isIdempotentElem
    (IsTripotentRing.isTripotentElem z).isIdempotentElem_sq r).eq

private lemma two_mul_comm_of_isTripotentRing [IsTripotentRing R] (x y : R) :
    2 * (x * y) = 2 * (y * x) := by
  have hx1 := sq_commute_of_isTripotentRing (x + 1) y
  have hx := sq_commute_of_isTripotentRing x y
  have hexp1 : (x + 1) ^ 2 * y = x ^ 2 * y + 2 * (x * y) + y := by noncomm_ring
  have hexp2 : y * (x + 1) ^ 2 = y * x ^ 2 + 2 * (y * x) + y := by noncomm_ring
  rw [hexp1, hexp2, hx] at hx1
  have hcancel := add_right_cancel hx1
  exact add_left_cancel hcancel

private lemma mul_sq_eq_of_isTripotentRing [IsTripotentRing R] (x y : R) :
    (x * y) ^ 2 = (y * x) ^ 2 := by
  have hle : ∀ a b : R, (a * b) ^ 2 = (b * a) ^ 2 * (a * b) ^ 2 := fun a b ↦ by
    calc (a * b) ^ 2
        = (a * b) ^ 2 * (a * b) ^ 2 :=
            ((IsTripotentRing.isTripotentElem (a * b)).isIdempotentElem_sq.eq).symm
      _ = a * ((b * a) ^ 2) * (b * a * b) := by noncomm_ring
      _ = ((b * a) ^ 2 * a) * (b * a * b) := by rw [sq_commute_of_isTripotentRing (b * a) a]
      _ = (b * a) ^ 2 * (a * b) ^ 2 := by noncomm_ring
  calc (x * y) ^ 2 = (y * x) ^ 2 * (x * y) ^ 2 := hle x y
    _ = (x * y) ^ 2 * (y * x) ^ 2 := (sq_commute_of_isTripotentRing (x * y) ((y * x) ^ 2)).symm
    _ = (y * x) ^ 2 := (hle y x).symm

/-- **Jacobson's commutativity theorem for tripotent rings**: every ring satisfying `x ^ 3 = x`
for all `x` is commutative. -/
theorem IsTripotentRing.mul_comm [IsTripotentRing R] (x y : R) : x * y = y * x := by
  have hxy3 : (x + y) ^ 3 - x ^ 3 - y ^ 3 = 0 := by
    rw [(IsTripotentRing.isTripotentElem (x + y)).eq,
      (IsTripotentRing.isTripotentElem x).eq,
      (IsTripotentRing.isTripotentElem y).eq]
    abel
  have hsum : 2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y = 0 := by
    have hexp : (x + y) ^ 3 - x ^ 3 - y ^ 3 =
        x ^ 2 * y + y * x ^ 2 + x * y * x + (x * y ^ 2 + y ^ 2 * x) + y * x * y := by
      noncomm_ring
    rw [hexp, ← sq_commute_of_isTripotentRing x y, sq_commute_of_isTripotentRing y x] at hxy3
    calc 2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y
        = x ^ 2 * y + x ^ 2 * y + x * y * x + (x * y ^ 2 + x * y ^ 2) + y * x * y := by
            noncomm_ring
      _ = 0 := hxy3
  have hdiff : (2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y) * x -
      x * (2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y) = 0 := by
    rw [hsum, zero_mul, mul_zero, sub_self]
  have ht1 : 2 * (x ^ 2 * y) * x = 2 * (x * y) := by
    calc 2 * (x ^ 2 * y) * x
        = 2 * ((x ^ 2 * y) * x) := by noncomm_ring
      _ = 2 * (y * (x ^ 2 * x)) := by
          rw [sq_commute_of_isTripotentRing x y, mul_assoc]
      _ = 2 * (y * x) := by rw [(IsTripotentRing.isTripotentElem x).sq_mul]
      _ = 2 * (x * y) := (two_mul_comm_of_isTripotentRing x y).symm
  have ht1' : x * (2 * (x ^ 2 * y)) = 2 * (x * y) := by
    calc x * (2 * (x ^ 2 * y))
        = 2 * ((x * x ^ 2) * y) := by noncomm_ring
      _ = 2 * (x * y) := by rw [(IsTripotentRing.isTripotentElem x).mul_sq]
  have ht2 : x * y * x * x = x * y := by
    calc x * y * x * x
        = (x * y) * x ^ 2 := by noncomm_ring
      _ = x ^ 2 * (x * y) := (sq_commute_of_isTripotentRing x (x * y)).symm
      _ = (x ^ 2 * x) * y := (mul_assoc _ _ _).symm
      _ = x * y := by rw [(IsTripotentRing.isTripotentElem x).sq_mul]
  have ht2' : x * (x * y * x) = y * x := by
    calc x * (x * y * x)
        = x ^ 2 * (y * x) := by noncomm_ring
      _ = (y * x) * x ^ 2 := sq_commute_of_isTripotentRing x (y * x)
      _ = y * (x * x ^ 2) := mul_assoc _ _ _
      _ = y * x := by rw [(IsTripotentRing.isTripotentElem x).mul_sq]
  have ht3 : 2 * (x * y ^ 2) * x = 2 * (x ^ 2 * y ^ 2) := by
    calc 2 * (x * y ^ 2) * x
        = 2 * (x * (y ^ 2 * x)) := by noncomm_ring
      _ = 2 * (x * (x * y ^ 2)) := by rw [sq_commute_of_isTripotentRing y x]
      _ = 2 * (x ^ 2 * y ^ 2) := by noncomm_ring
  have ht3' : x * (2 * (x * y ^ 2)) = 2 * (x ^ 2 * y ^ 2) := by noncomm_ring
  have ht4 : y * x * y * x = (y * x) ^ 2 := by noncomm_ring
  have ht4' : x * (y * x * y) = (x * y) ^ 2 := by noncomm_ring
  have hexp :
      (2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y) * x -
        x * (2 * (x ^ 2 * y) + x * y * x + 2 * (x * y ^ 2) + y * x * y) =
        (2 * (x ^ 2 * y) * x - x * (2 * (x ^ 2 * y))) +
          (x * y * x * x - x * (x * y * x)) +
          (2 * (x * y ^ 2) * x - x * (2 * (x * y ^ 2))) +
          (y * x * y * x - x * (y * x * y)) := by
    noncomm_ring
  rw [hexp, ht1, ht1', ht2, ht2', ht3, ht3', ht4, ht4',
    mul_sq_eq_of_isTripotentRing x y, sub_self, sub_self, sub_self, zero_add, add_zero,
    add_zero] at hdiff
  exact sub_eq_zero.mp hdiff

variable (R) in
/-- Construct a `CommRing` structure on any tripotent ring `R`. -/
@[instance_reducible]
def IsTripotentRing.toCommRing [IsTripotentRing R] : CommRing R :=
  { ‹Ring R› with mul_comm := IsTripotentRing.mul_comm }

/-- Commutativity of characteristic-`3` tripotent rings (`(3 : R) = 0`). -/
theorem mul_comm_of_isTripotentRing_of_three_eq_zero [IsTripotentRing R] (h3 : (3 : R) = 0)
    (x y : R) : x * y = y * x := by
  have h2 := two_mul_comm_of_isTripotentRing x y
  calc x * y = (3 : R) * (x * y) - 2 * (x * y) := by noncomm_ring
    _ = (3 : R) * (y * x) - 2 * (y * x) := by rw [h3, zero_mul, zero_mul, h2]
    _ = y * x := by noncomm_ring

end TripotentRing

end Ring

/-! ### 2. Subdirect Products of `ZMod 3` and Yaqub Rings -/

namespace IsTripotentElem

/-- In any ring without zero divisors, every tripotent element equals `0`, `1`, or `-1`. -/
theorem eq_zero_or_eq_one_or_eq_neg_one {R : Type*} [Ring R] [NoZeroDivisors R] {e : R}
    (he : IsTripotentElem e) : e = 0 ∨ e = 1 ∨ e = -1 := by
  have hprod : e * (e - 1) * (e + 1) = 0 := by
    calc e * (e - 1) * (e + 1) = e ^ 3 - e := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr he.eq
  rcases mul_eq_zero.mp hprod with h1 | h2
  · rcases mul_eq_zero.mp h1 with rfl | h1'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))

end IsTripotentElem

namespace ZMod

/-- `ZMod 2` is a tripotent ring. -/
instance instIsTripotentRingTwo : Ring.IsTripotentRing (ZMod 2) where
  isTripotentElem x := by rw [isTripotentElem_iff]; revert x; decide

/-- `ZMod 3` is a tripotent ring. -/
instance instIsTripotentRingThree : Ring.IsTripotentRing (ZMod 3) where
  isTripotentElem x := by rw [isTripotentElem_iff]; revert x; decide

/-- `ZMod 6` is a tripotent ring. -/
instance instIsTripotentRingSix : Ring.IsTripotentRing (ZMod 6) where
  isTripotentElem x := by rw [isTripotentElem_iff]; revert x; decide

end ZMod

namespace Ring

section SubdirectAndYaqub

private lemma charP_three_of_three_eq_zero {S : Type*} [Ring S] [Nontrivial S]
    (h3 : (3 : S) = 0) : CharP S 3 where
  cast_eq_zero_iff n := by
    have hsplit : (n : S) = (3 : S) * (n / 3 : ℕ) + (n % 3 : ℕ) := by
      conv_lhs => rw [(Nat.div_add_mod n 3).symm]
      push_cast
      rfl
    rw [hsplit, h3, zero_mul, zero_add]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hmod | hmod | hmod
    · rw [hmod, Nat.cast_zero]
      exact ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero hmod, fun _ ↦ rfl⟩
    · rw [hmod, Nat.cast_one]
      exact ⟨fun h10 ↦ False.elim (one_ne_zero h10), fun hdvd ↦ by omega⟩
    · rw [hmod, Nat.cast_ofNat]
      refine ⟨fun h20 ↦ False.elim ?_, fun hdvd ↦ by omega⟩
      have h10 : (1 : S) = 0 := by
        calc (1 : S) = (3 : S) - (2 : S) := by norm_num
          _ = 0 := by rw [h3, h20, sub_self]
      exact one_ne_zero h10

private lemma charP_two_of_two_eq_zero {S : Type*} [Ring S] [Nontrivial S]
    (h2 : (2 : S) = 0) : CharP S 2 where
  cast_eq_zero_iff n := by
    have hsplit : (n : S) = (2 : S) * (n / 2 : ℕ) + (n % 2 : ℕ) := by
      conv_lhs => rw [(Nat.div_add_mod n 2).symm]
      push_cast
      rfl
    rw [hsplit, h2, zero_mul, zero_add]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hmod | hmod
    · rw [hmod, Nat.cast_zero]
      exact ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero hmod, fun _ ↦ rfl⟩
    · rw [hmod, Nat.cast_one]
      exact ⟨fun h10 ↦ False.elim (one_ne_zero h10), fun hdvd ↦ by omega⟩

private noncomputable def zmodThreeEquivOfTripotentDomain {D : Type u} [Ring D] [Nontrivial D]
    [NoZeroDivisors D] [IsTripotentRing D] (h3 : (3 : D) = 0) : D ≃+* ZMod 3 := by
  let _ : CharP D 3 := charP_three_of_three_eq_zero h3
  let φ : ZMod 3 →+* D := ZMod.castHom (dvd_refl 3) D
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases (by decide : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1) x with rfl | rfl | rfl
    · rfl
    · exact False.elim (one_ne_zero (map_one φ ▸ hx))
    · rw [map_neg, map_one, neg_eq_zero] at hx
      exact False.elim (one_ne_zero hx)
  have hsurj : Function.Surjective φ := fun z ↦ by
    rcases (IsTripotentRing.isTripotentElem z).eq_zero_or_eq_one_or_eq_neg_one with rfl | rfl | rfl
    · exact ⟨0, map_zero φ⟩
    · exact ⟨1, map_one φ⟩
    · exact ⟨-1, map_neg φ 1 ▸ congrArg Neg.neg (map_one φ)⟩
  exact (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

private noncomputable def zmodTwoEquivOfTripotentDomain {D : Type u} [Ring D] [Nontrivial D]
    [NoZeroDivisors D] [IsTripotentRing D] (h2 : (2 : D) = 0) : D ≃+* ZMod 2 := by
  let _ : CharP D 2 := charP_two_of_two_eq_zero h2
  let φ : ZMod 2 →+* D := ZMod.castHom (dvd_refl 2) D
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
    · rfl
    · exact False.elim (one_ne_zero (map_one φ ▸ hx))
  have hsurj : Function.Surjective φ := fun z ↦ by
    rcases (IsTripotentRing.isTripotentElem z).eq_zero_or_eq_one_or_eq_neg_one with rfl | rfl | rfl
    · exact ⟨0, map_zero φ⟩
    · exact ⟨1, map_one φ⟩
    · refine ⟨1, ?_⟩
      rw [map_one]
      exact eq_neg_of_add_eq_zero_right (by rwa [one_add_one_eq_two])
  exact (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- A ring `R` is a *subdirect product of copies of `ZMod 3`* if there exist an index type `I`
in the same universe and an injective ring homomorphism `f : R →+* (I → ZMod 3)` whose coordinate
projections `r ↦ f r i` are all surjective. -/
@[expose]
def IsSubdirectProductOfZModThree (R : Type u) [Ring R] : Prop :=
  ∃ (I : Type u) (f : R →+* (I → ZMod 3)),
    Function.Injective f ∧ ∀ i : I, Function.Surjective (fun r ↦ f r i)

/-- Definitional equality for `Ring.IsSubdirectProductOfZModThree`. -/
theorem isSubdirectProductOfZModThree_def (R : Type u) [Ring R] :
    IsSubdirectProductOfZModThree R =
      (∃ (I : Type u) (f : R →+* (I → ZMod 3)),
        Function.Injective f ∧ ∀ i : I, Function.Surjective (fun r ↦ f r i)) :=
  rfl

/-- Unfolding characterization of `Ring.IsSubdirectProductOfZModThree`. -/
@[grind =]
theorem isSubdirectProductOfZModThree_iff {R : Type u} [Ring R] :
    IsSubdirectProductOfZModThree R ↔
      ∃ (I : Type u) (f : R →+* (I → ZMod 3)),
        Function.Injective f ∧ ∀ i : I, Function.Surjective (fun r ↦ f r i) :=
  Iff.rfl

/-- A ring `R` is a subdirect product of copies of `ZMod 3` if and only if `R` is a tripotent ring
and `(3 : R) = 0`. -/
theorem isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero
    {R : Type u} [Ring R] :
    IsSubdirectProductOfZModThree R ↔ IsTripotentRing R ∧ (3 : R) = 0 := by
  refine ⟨fun ⟨I, f, hfinj, _⟩ ↦ ⟨⟨fun r ↦ ?_⟩, ?_⟩, fun ⟨htri, h3⟩ ↦ ?_⟩
  · exact (IsTripotentElem.map_iff hfinj).mp (IsTripotentRing.isTripotentElem (f r))
  · refine hfinj ?_
    rw [map_ofNat, map_zero]
    ext i
    change (3 : ZMod 3) = 0
    decide
  · let _ : CommRing R := IsTripotentRing.toCommRing R
    let I : Type u := { M : Ideal R // M.IsMaximal }
    let π : ∀ m : I, R →+* ZMod 3 := fun m ↦ by
      have _ : m.1.IsMaximal := m.2
      have _ : m.1.IsPrime := m.2.isPrime
      have h3q : (3 : R ⧸ m.1) = 0 := by
        rw [← map_ofNat (Ideal.Quotient.mk m.1) 3, h3, map_zero]
      exact (zmodThreeEquivOfTripotentDomain (D := R ⧸ m.1) h3q : R ⧸ m.1 →+* ZMod 3).comp
        (Ideal.Quotient.mk m.1)
    let f : R →+* (I → ZMod 3) := RingHom.pi π
    refine ⟨I, f, (RingHom.injective_iff_ker_eq_bot f).mpr ?_, fun m ↦ ?_⟩
    · refine eq_bot_iff.mpr fun r hr ↦ Ideal.mem_bot.mpr ?_
      rw [RingHom.mem_ker] at hr
      by_cases htop : Ideal.span ({1 - r ^ 2} : Set R) = ⊤
      · have h1 : (1 : R) ∈ Ideal.span ({1 - r ^ 2} : Set R) := htop ▸ Submodule.mem_top
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
        calc r = 1 * r := (one_mul r).symm
          _ = u * (1 - r ^ 2) * r := by rw [hu]
          _ = u * (r - r ^ 3) := by noncomm_ring
          _ = 0 := by rw [(IsTripotentRing.isTripotentElem r).eq, sub_self, mul_zero]
      · obtain ⟨M, hM, hle⟩ := (Ideal.span ({1 - r ^ 2} : Set R)).exists_le_maximal htop
        have hπ0 : π ⟨M, hM⟩ r = 0 := congrFun hr ⟨M, hM⟩
        have hrM : r ∈ M := by
          have _ : M.IsMaximal := hM
          have _ : M.IsPrime := hM.isPrime
          have h3q : (3 : R ⧸ M) = 0 := by
            rw [← map_ofNat (Ideal.Quotient.mk M) 3, h3, map_zero]
          have hmk0 : Ideal.Quotient.mk M r = 0 :=
            (zmodThreeEquivOfTripotentDomain (D := R ⧸ M) h3q).injective
              (by simpa [π] using hπ0)
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have h1mr2 : 1 - r ^ 2 ∈ M := hle (Ideal.mem_span_singleton_self _)
        have hr2 : r ^ 2 ∈ M := sq r ▸ M.mul_mem_left r hrM
        have h1M : (1 : R) ∈ M := by
          have hsum := M.add_mem h1mr2 hr2
          rwa [sub_add_cancel] at hsum
        exact False.elim (hM.ne_top (M.eq_top_iff_one.mpr h1M))
    · change Function.Surjective (π m)
      have _ : m.1.IsMaximal := m.2
      have _ : m.1.IsPrime := m.2.isPrime
      have h3q : (3 : R ⧸ m.1) = 0 := by
        rw [← map_ofNat (Ideal.Quotient.mk m.1) 3, h3, map_zero]
      exact (zmodThreeEquivOfTripotentDomain (D := R ⧸ m.1) h3q).surjective.comp
        Ideal.Quotient.mk_surjective

/-- A ring `R` is a subdirect product of copies of `ZMod 3` if and only if `R` is a tripotent ring
and `(3 : R)` is nilpotent. -/
theorem isSubdirectProductOfZModThree_iff_isTripotentRing_and_isNilpotent_three
    {R : Type u} [Ring R] :
    IsSubdirectProductOfZModThree R ↔ IsTripotentRing R ∧ IsNilpotent (3 : R) := by
  rw [isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero]
  exact ⟨fun ⟨htri, h3⟩ ↦ ⟨htri, h3 ▸ IsNilpotent.zero⟩,
    fun ⟨htri, hnil⟩ ↦ ⟨htri, @IsTripotentRing.three_eq_zero_of_isNilpotent R _ htri hnil⟩⟩

/-- Following Chen and Sheibani, a nonzero ring `R` is a *Yaqub ring* if it is a subdirect product
of copies of `ZMod 3`. -/
class IsYaqubRing (R : Type u) [Ring R] : Prop where
  /-- A Yaqub ring is nonzero. -/
  nontrivial : Nontrivial R
  /-- A Yaqub ring embeds as a subdirect product of copies of `ZMod 3`. -/
  isSubdirectProductOfZModThree : IsSubdirectProductOfZModThree R

/-- Definitional characterization of `Ring.IsYaqubRing`. -/
theorem isYaqubRing_def (R : Type u) [Ring R] :
    IsYaqubRing R ↔ Nontrivial R ∧ IsSubdirectProductOfZModThree R :=
  ⟨fun h ↦ ⟨h.nontrivial, h.isSubdirectProductOfZModThree⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unfolding characterization of `Ring.IsYaqubRing`. -/
@[grind =]
theorem isYaqubRing_iff {R : Type u} [Ring R] :
    IsYaqubRing R ↔ Nontrivial R ∧ IsSubdirectProductOfZModThree R :=
  ⟨fun h ↦ ⟨h.nontrivial, h.isSubdirectProductOfZModThree⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every Yaqub ring is nontrivial. -/
instance (priority := 100) IsYaqubRing.toNontrivial {R : Type u} [Ring R] [IsYaqubRing R] :
    Nontrivial R :=
  IsYaqubRing.nontrivial

/-- Every Yaqub ring is a tripotent ring. -/
instance (priority := 100) IsYaqubRing.toIsTripotentRing {R : Type u} [Ring R] [IsYaqubRing R] :
    IsTripotentRing R :=
  (isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero.mp
    IsYaqubRing.isSubdirectProductOfZModThree).1

/-- Every Yaqub ring has `(3 : R) = 0`. -/
theorem IsYaqubRing.three_eq_zero {R : Type u} [Ring R] [IsYaqubRing R] : (3 : R) = 0 :=
  (isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero.mp
    IsYaqubRing.isSubdirectProductOfZModThree).2

/-- **Chen–Sheibani Yaqub ring characterization**: a ring `R` is a Yaqub ring if and only if `R`
is nontrivial, tripotent, and `(3 : R)` is nilpotent. -/
theorem isYaqubRing_iff_nontrivial_and_isTripotentRing_and_isNilpotent_three
    {R : Type u} [Ring R] :
    IsYaqubRing R ↔ Nontrivial R ∧ IsTripotentRing R ∧ IsNilpotent (3 : R) := by
  rw [isYaqubRing_iff, isSubdirectProductOfZModThree_iff_isTripotentRing_and_isNilpotent_three]

/-- A ring `R` is a Yaqub ring if and only if `R` is nontrivial, tripotent, and `(3 : R) = 0`. -/
theorem isYaqubRing_iff_nontrivial_and_isTripotentRing_and_three_eq_zero
    {R : Type u} [Ring R] :
    IsYaqubRing R ↔ Nontrivial R ∧ IsTripotentRing R ∧ (3 : R) = 0 := by
  rw [isYaqubRing_iff, isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero]

end SubdirectAndYaqub

end Ring

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `Ring.IsSubdirectProductOfZModThree`. -/
theorem isSubdirectProductOfZModThree_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (σ : R ≃+* S) :
    Ring.IsSubdirectProductOfZModThree R ↔ Ring.IsSubdirectProductOfZModThree S := by
  rw [Ring.isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero,
    Ring.isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero,
    RingEquiv.isTripotentRing_iff σ]
  refine and_congr_right fun _ ↦ ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [← map_ofNat σ 3, h3, map_zero]
  · exact σ.injective (by rw [map_ofNat, h3, map_zero])

/-- Ring isomorphisms preserve and reflect `Ring.IsYaqubRing`. -/
theorem isYaqubRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsYaqubRing R ↔ Ring.IsYaqubRing S := by
  rw [Ring.isYaqubRing_iff, Ring.isYaqubRing_iff, RingEquiv.isSubdirectProductOfZModThree_iff σ]
  exact and_congr_left' ⟨fun _ ↦ σ.symm.toEquiv.nontrivial, fun _ ↦ σ.toEquiv.nontrivial⟩

end RingEquiv

namespace ZMod

/-- `ZMod 3` is a Yaqub ring. -/
instance instIsYaqubRingThree : Ring.IsYaqubRing (ZMod 3) :=
  Ring.isYaqubRing_iff_nontrivial_and_isTripotentRing_and_three_eq_zero.mpr
    ⟨inferInstance, inferInstance, by decide⟩

/-- `ZMod 2` is not a Yaqub ring (`(3 : ZMod 2) = 1 ≠ 0`). -/
theorem not_isYaqubRing_two : ¬ Ring.IsYaqubRing (ZMod 2) := fun h ↦
  (by decide : (3 : ZMod 2) ≠ 0) h.three_eq_zero

end ZMod

/-! ### 3. Domains, Strongly 2-Nil-Clean Local Rings, and Semi-Tripotent Local Rings -/

namespace Ring

/-- Every (not necessarily commutative) domain that is an SDT ring is a local ring. -/
theorem IsSDTRing.isLocalRing_of_isDomain (R : Type*) [Ring R] [IsDomain R] [IsSDTRing R] :
    IsLocalRing R := by
  refine isLocalRing_iff_forall_isUnit_or_mem_deltaSubring.mpr ⟨inferInstance, fun a ↦ ?_⟩
  obtain ⟨e, d, he, hd, _, rfl⟩ := isSDTElem_iff.mp (IsSDTRing.isSDTElem a)
  rcases he.eq_zero_or_eq_one_or_eq_neg_one with rfl | rfl | rfl
  · rw [zero_add]
    exact Or.inr hd
  · exact Or.inl (isUnit_one_add_of_mem_deltaSubring hd)
  · refine Or.inl ?_
    rw [add_comm]
    exact isUnit_add_of_mem_deltaSubring hd isUnit_one.neg

/-- Every local strongly `2`-nil-clean ring is an SDT ring. -/
theorem IsStronglyTwoNilClean.toIsSDTRing_of_isLocalRing (R : Type*) [Ring R]
    [IsStronglyTwoNilClean R] [IsLocalRing R] : IsSDTRing R where
  isSDTElem a := by
    obtain ⟨e, n, he, hn, hcomm, ha⟩ := IsStronglyTwoNilClean.exists_decomp a
    have hn_nu : ¬ IsUnit n := fun hu ↦ by
      obtain ⟨k, hk⟩ := hn
      exact not_isUnit_zero (hk ▸ hu.pow k)
    have hn_jac : n ∈ Ring.jacobson R :=
      TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hn_nu
    exact ⟨e, n, he, mem_deltaSubring_of_mem_jacobson hn_jac, hcomm, ha⟩

/-- Every local semi-tripotent ring is an SDT ring. -/
theorem IsSemiTripotent.toIsSDTRing_of_isLocalRing (R : Type*) [Ring R]
    [IsSemiTripotent R] [IsLocalRing R] : IsSDTRing R where
  isSDTElem a := by
    let π := Ideal.Quotient.mk (Ring.jacobson R)
    obtain ⟨e, j, he, hj, ha⟩ := IsSemiTripotent.exists_decomp a
    have hπa : π a = π e := by
      rw [ha, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, add_zero]
    have htri : IsTripotentElem (π a) := hπa ▸ he.map π
    rcases htri.eq_zero_or_eq_one_or_eq_neg_one with h0 | h1 | hm1
    · have ha_jac : a ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact ⟨0, a, IsTripotentElem.zero, mem_deltaSubring_of_mem_jacobson ha_jac,
        Commute.zero_left a, (zero_add a).symm⟩
    · have ha1_jac : a - 1 ∈ Ring.jacobson R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
      exact ⟨1, a - 1, IsTripotentElem.one, mem_deltaSubring_of_mem_jacobson ha1_jac,
        Commute.one_left (a - 1), (add_sub_cancel 1 a).symm⟩
    · have ha1_jac : a + 1 ∈ Ring.jacobson R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, hm1, neg_add_cancel]
      exact ⟨-1, a + 1, IsTripotentElem.one.neg, mem_deltaSubring_of_mem_jacobson ha1_jac,
        (Commute.one_left (a + 1)).neg_left, by abel⟩

end Ring

/-! ### 4. Main Characterization: Boolean × Yaqub Decomposition and Counterexample -/

/-- For any natural number `n`, the left ideal `Ideal.span {(n : S)}` generated by the central
cast `(n : S)` in a semiring `S` is a two-sided ideal. -/
instance Ideal.instIsTwoSidedSpanSingletonNatCast {S : Type*} [Semiring S] (n : ℕ) :
    (Ideal.span {(n : S)}).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr
      ⟨r * b, by rw [mul_assoc, ← (Nat.cast_commute n b).eq, ← mul_assoc]⟩

/-- For any numeric literal `n ≥ 2`, `Ideal.span {(OfNat.ofNat n : S)}` is a two-sided ideal in
any semiring `S`. -/
instance Ideal.instIsTwoSidedSpanSingletonOfNat {S : Type*} [Semiring S] (n : ℕ) [n.AtLeastTwo] :
    (Ideal.span {(no_index (OfNat.ofNat n) : S)}).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr
      ⟨r * b, by rw [mul_assoc, ← (Commute.ofNat_left n b).eq, ← mul_assoc]⟩

namespace Ring

section MainCharacterization

private noncomputable def sixZeroProdEquiv {S : Type u} [Ring S] (h6 : (6 : S) = 0) :
    S ≃+* (S ⧸ Ideal.span {(2 : S)}) × (S ⧸ Ideal.span {(3 : S)}) := by
  let φ : S →+* (S ⧸ Ideal.span {(2 : S)}) × (S ⧸ Ideal.span {(3 : S)}) :=
    (Ideal.Quotient.mk (Ideal.span {(2 : S)})).prod (Ideal.Quotient.mk (Ideal.span {(3 : S)}))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨hx2, hx3⟩ := Prod.ext_iff.mp hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx2)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx3)
    calc x = 3 * x - 2 * x := by noncomm_ring
      _ = 3 * (r * 2) - 2 * (t * 3) := by rw [hr, ht]
      _ = r * 6 - t * 6 := by noncomm_ring
      _ = 0 := by rw [h6, mul_zero, mul_zero, sub_self]
  have hsurj : Function.Surjective φ := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    refine ⟨3 * a - 2 * b, Prod.ext ?_ ?_⟩
    · change Ideal.Quotient.mk (Ideal.span {(2 : S)}) (3 * a - 2 * b) =
          Ideal.Quotient.mk (Ideal.span {(2 : S)}) a
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.mpr ⟨a - b, by noncomm_ring⟩
    · change Ideal.Quotient.mk (Ideal.span {(3 : S)}) (3 * a - 2 * b) =
          Ideal.Quotient.mk (Ideal.span {(3 : S)}) b
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.mpr ⟨a - b, by noncomm_ring⟩
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

private lemma jacobson_quotient_jacobson_eq_bot (R : Type*) [Ring R] :
    Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := by
  refine eq_bot_iff.mpr fun q hq ↦ Ideal.mem_bot.mpr ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine Ideal.Quotient.eq_zero_iff_mem.mpr
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_)
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hq
    (Ideal.Quotient.mk (Ring.jacobson R) y)
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ring.jacobson R)), ← map_add] at hu
  exact isUnit_quotient_jacobson_iff.mp hu

private lemma jacobson_eq_bot_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (σ : A ≃+* B)
    (hA : Ring.jacobson A = ⊥) : Ring.jacobson B = ⊥ := by
  refine eq_bot_iff.mpr fun b hb ↦ Ideal.mem_bot.mpr ?_
  have hmem : σ.symm b ∈ Ring.jacobson A := by
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun a ↦ ?_
    have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hb (σ a)
    have hmap := hu.map σ.symm
    rwa [map_add, map_one, map_mul, σ.symm_apply_apply] at hmap
  rw [hA, Ideal.mem_bot] at hmem
  exact σ.symm.injective (hmem.trans (map_zero σ.symm).symm)

private lemma prod_jacobson_eq_bot {A B : Type*} [Ring A] [Ring B]
    (h : Ring.jacobson (A × B) = ⊥) :
    Ring.jacobson A = ⊥ ∧ Ring.jacobson B = ⊥ := by
  refine ⟨eq_bot_iff.mpr fun a ha ↦ Ideal.mem_bot.mpr ?_,
    eq_bot_iff.mpr fun b hb ↦ Ideal.mem_bot.mpr ?_⟩
  · have hmem : (a, (0 : B)) ∈ Ring.jacobson (A × B) := by
      refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun w ↦
        Prod.isUnit_iff.mpr ⟨?_, by simp⟩
      exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha w.1
    exact congrArg Prod.fst (Ideal.mem_bot.mp (h ▸ hmem))
  · have hmem : ((0 : A), b) ∈ Ring.jacobson (A × B) := by
      refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun w ↦
        Prod.isUnit_iff.mpr ⟨by simp, ?_⟩
      exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hb w.2
    exact congrArg Prod.snd (Ideal.mem_bot.mp (h ▸ hmem))

private lemma isReduced_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B] (σ : A ≃+* B)
    [IsReduced A] : IsReduced B where
  eq_zero b := by
    rintro ⟨n, hn⟩
    have h0 : (σ.symm b) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact σ.symm.injective ((IsReduced.eq_zero _ ⟨n, h0⟩).trans (map_zero σ.symm).symm)

private lemma prod_isReduced {A B : Type*} [Semiring A] [Semiring B] [IsReduced (A × B)] :
    IsReduced A ∧ IsReduced B := by
  refine ⟨⟨fun a ⟨n, hn⟩ ↦ ?_⟩, ⟨fun b ⟨n, hn⟩ ↦ ?_⟩⟩
  · by_cases hn0 : n = 0
    · subst hn0
      have ha1 : (1 : A) = 0 := by simpa using hn
      have _ : Subsingleton A := subsingleton_of_zero_eq_one ha1.symm
      exact Subsingleton.elim a 0
    · have hp : ((a, (0 : B))) ^ n = 0 := Prod.ext hn (zero_pow hn0)
      exact congrArg Prod.fst (IsReduced.eq_zero _ ⟨n, hp⟩)
  · by_cases hn0 : n = 0
    · subst hn0
      have hb1 : (1 : B) = 0 := by simpa using hn
      have _ : Subsingleton B := subsingleton_of_zero_eq_one hb1.symm
      exact Subsingleton.elim b 0
    · have hp : (((0 : A), b)) ^ n = 0 := Prod.ext (zero_pow hn0) hn
      exact congrArg Prod.snd (IsReduced.eq_zero _ ⟨n, hp⟩)

/-- For any SDT ring `R`, the Chinese Remainder isomorphism splitting `R̄ = R ⧸ Ring.jacobson R`
into `(R̄ ⧸ Ideal.span {2}) × (R̄ ⧸ Ideal.span {3})`. -/
noncomputable def IsSDTRing.quotientJacobsonProdEquiv (R : Type u) [Ring R] [IsSDTRing R] :
    (R ⧸ Ring.jacobson R) ≃+*
      ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(2 : R ⧸ Ring.jacobson R)}) ×
        ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) :=
  sixZeroProdEquiv <| by
    rw [← map_ofNat (Ideal.Quotient.mk (Ring.jacobson R)) 6, Ideal.Quotient.eq_zero_iff_mem]
    exact IsSDTRing.six_mem_jacobson R

/-- Evaluation of `Ring.IsSDTRing.quotientJacobsonProdEquiv` on a class `q` in
`R ⧸ Ring.jacobson R`. -/
@[simp, grind =]
theorem IsSDTRing.quotientJacobsonProdEquiv_apply {R : Type u} [Ring R] [IsSDTRing R]
    (q : R ⧸ Ring.jacobson R) :
    IsSDTRing.quotientJacobsonProdEquiv R q =
      (Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ Ring.jacobson R)}) q,
       Ideal.Quotient.mk (Ideal.span {(3 : R ⧸ Ring.jacobson R)}) q) := by
  rfl

/-- For any SDT ring `R`, the `2`-torsion radical quotient
`(R ⧸ Ring.jacobson R) ⧸ Ideal.span {2}` is a Boolean ring. -/
@[instance_reducible]
noncomputable def IsSDTRing.booleanRingQuotientTwo (R : Type u) [Ring R] [IsSDTRing R] :
    BooleanRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(2 : R ⧸ Ring.jacobson R)}) := by
  let Rbar := R ⧸ Ring.jacobson R
  let R₁ := Rbar ⧸ Ideal.span {(2 : Rbar)}
  let R₂ := Rbar ⧸ Ideal.span {(3 : Rbar)}
  have _ : IsSDTRing Rbar := IsSDTRing.quotient_of_le_jacobson (le_refl (Ring.jacobson R))
  have _ : IsReduced Rbar := IsSDTRing.isReduced_quotient_jacobson R
  let σ : Rbar ≃+* R₁ × R₂ := IsSDTRing.quotientJacobsonProdEquiv R
  have _ : IsSDTRing (R₁ × R₂) := (RingEquiv.isSDTRing_iff σ).mp ‹_›
  have _ : IsSDTRing R₁ := (Prod.isSDTRing_iff.mp ‹_›).1
  have _ : IsReduced (R₁ × R₂) := isReduced_of_ringEquiv σ
  have _ : IsReduced R₁ := (prod_isReduced (A := R₁) (B := R₂)).1
  have _ : IsIdempotentCentral R₁ := isIdempotentCentral_of_isReduced
  have h2_zero : (2 : R₁) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(2 : Rbar)})) 2,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h3_unit : IsUnit (3 : R₁) := by
    have h31 : (3 : R₁) = 1 := by
      calc (3 : R₁) = (2 : R₁) + 1 := by norm_num
        _ = 1 := by rw [h2_zero, zero_add]
    exact h31 ▸ isUnit_one
  have _ : IsSDIRing R₁ := IsSDTRing.isSDIRing_of_isUnit_three h3_unit
  have _ : IsUniquelyCleanRing R₁ :=
    isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral.mpr ⟨‹_›, ‹_›⟩
  have hjac_prod : Ring.jacobson (R₁ × R₂) = ⊥ :=
    jacobson_eq_bot_of_ringEquiv σ (jacobson_quotient_jacobson_eq_bot R)
  have hjac₁ : Ring.jacobson R₁ = ⊥ := (prod_jacobson_eq_bot hjac_prod).1
  exact BooleanRing.ofIsIdempotentElem R₁
    (isUniquelyCleanRing_and_jacobson_eq_bot_iff_forall_isIdempotentElem.mp ⟨‹_›, hjac₁⟩)

/-- For any SDT ring `R`, the `3`-torsion radical quotient
`(R ⧸ Ring.jacobson R) ⧸ Ideal.span {3}` is a tripotent ring. -/
theorem IsSDTRing.isTripotentRing_quotient_three (R : Type u) [Ring R] [IsSDTRing R] :
    IsTripotentRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) := by
  let Rbar := R ⧸ Ring.jacobson R
  let R₁ := Rbar ⧸ Ideal.span {(2 : Rbar)}
  let R₂ := Rbar ⧸ Ideal.span {(3 : Rbar)}
  have _ : IsSDTRing Rbar := IsSDTRing.quotient_of_le_jacobson (le_refl (Ring.jacobson R))
  let σ : Rbar ≃+* R₁ × R₂ := IsSDTRing.quotientJacobsonProdEquiv R
  have _ : IsSDTRing (R₁ × R₂) := (RingEquiv.isSDTRing_iff σ).mp ‹_›
  have _ : IsSDTRing R₂ := (Prod.isSDTRing_iff.mp ‹_›).2
  have h3_zero : (3 : R₂) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(3 : Rbar)})) 3,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h2_unit : IsUnit (2 : R₂) := by
    have hmul : (2 : R₂) * (-1 : R₂) = 1 := by
      calc (2 : R₂) * (-1 : R₂) = 1 - (3 : R₂) := by norm_num
        _ = 1 := by rw [h3_zero, sub_zero]
    have hmul' : (-1 : R₂) * (2 : R₂) = 1 := by
      calc (-1 : R₂) * (2 : R₂) = 1 - (3 : R₂) := by norm_num
        _ = 1 := by rw [h3_zero, sub_zero]
    exact isUnit_iff_exists.mpr ⟨-1, hmul, hmul'⟩
  have hdelta : deltaSubring R₂ = (Ring.jacobson R₂).toNonUnitalSubring :=
    (IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two h2_unit).2
  have hjac_prod : Ring.jacobson (R₁ × R₂) = ⊥ :=
    jacobson_eq_bot_of_ringEquiv σ (jacobson_quotient_jacobson_eq_bot R)
  have hjac₂ : Ring.jacobson R₂ = ⊥ := (prod_jacobson_eq_bot hjac_prod).2
  refine ⟨fun a ↦ isTripotentElem_iff.mpr ?_⟩
  have hmem : a - a ^ 3 ∈ deltaSubring R₂ := IsSDTRing.sub_pow_three_mem_deltaSubring a
  rw [hdelta, Ideal.mem_toNonUnitalSubring, hjac₂, Ideal.mem_bot] at hmem
  exact (sub_eq_zero.mp hmem).symm

/-- For any SDT ring `R`, `(R ⧸ Ring.jacobson R) ⧸ Ideal.span {3}` is a subdirect product of copies
of `ZMod 3`. -/
theorem IsSDTRing.isSubdirectProductOfZModThree_quotient_three (R : Type u) [Ring R]
    [IsSDTRing R] :
    IsSubdirectProductOfZModThree
      ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) := by
  refine isSubdirectProductOfZModThree_iff_isTripotentRing_and_three_eq_zero.mpr
    ⟨IsSDTRing.isTripotentRing_quotient_three R, ?_⟩
  rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(3 : R ⧸ Ring.jacobson R)})) 3,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- For any SDT ring `R`, the `3`-torsion factor `(R ⧸ Ring.jacobson R) ⧸ Ideal.span {3}` is either
subsingleton or a Yaqub ring. -/
theorem IsSDTRing.subsingleton_or_isYaqubRing_quotient_three (R : Type u) [Ring R] [IsSDTRing R] :
    Subsingleton ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) ∨
      IsYaqubRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) := by
  by_cases hnt : Nontrivial ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)})
  · exact Or.inr ⟨hnt, IsSDTRing.isSubdirectProductOfZModThree_quotient_three R⟩
  · exact Or.inl (not_nontrivial_iff_subsingleton.mp hnt)

/-- For any SDT ring `R`, the `3`-torsion factor `(R ⧸ Ring.jacobson R) ⧸ Ideal.span {3}` is a
Yaqub ring if and only if `(2 : R) ∉ Ring.jacobson R`. -/
theorem IsSDTRing.isYaqubRing_quotient_three_iff_two_notMem_jacobson {R : Type u} [Ring R]
    [IsSDTRing R] :
    IsYaqubRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) ↔
      (2 : R) ∉ Ring.jacobson R := by
  let Rbar := R ⧸ Ring.jacobson R
  let I₃ : Ideal Rbar := Ideal.span {(3 : Rbar)}
  rw [isYaqubRing_iff]
  refine ⟨fun ⟨hnt, _⟩ h2jac ↦ ?_, fun h2nmem ↦
    ⟨?_, IsSDTRing.isSubdirectProductOfZModThree_quotient_three R⟩⟩
  · have h3u : IsUnit (3 : R) := IsSDTRing.isUnit_three_iff_two_mem_jacobson.mpr h2jac
    have h3u_bar : IsUnit (3 : Rbar) :=
      (map_ofNat (Ideal.Quotient.mk (Ring.jacobson R)) 3) ▸
        h3u.map (Ideal.Quotient.mk (Ring.jacobson R))
    have htop : I₃ = ⊤ := I₃.eq_top_of_isUnit_mem (Ideal.mem_span_singleton_self _) h3u_bar
    exact (Ideal.Quotient.nontrivial_iff.mp hnt) htop
  · refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ h2nmem ?_
    have h1 : (1 : Rbar) ∈ Ideal.span {(3 : Rbar)} := htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
    have hcomm : q * (3 : Rbar) = (3 : Rbar) * q := (Commute.ofNat_left 3 q).symm.eq
    have hu3_bar : IsUnit (3 : Rbar) := isUnit_iff_exists.mpr ⟨q, hcomm ▸ hq, hq⟩
    have hu3 : IsUnit (3 : R) :=
      isUnit_quotient_jacobson_iff.mp
        (by simpa only [map_ofNat] using hu3_bar)
    exact IsSDTRing.isUnit_three_iff_two_mem_jacobson.mp hu3

/-- For any SDT ring `R`, the Jacobson radical quotient `R ⧸ Ring.jacobson R` is a tripotent
ring. -/
instance IsSDTRing.isTripotentRing_quotient_jacobson (R : Type u) [Ring R] [IsSDTRing R] :
    IsTripotentRing (R ⧸ Ring.jacobson R) := by
  let _ : BooleanRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(2 : R ⧸ Ring.jacobson R)}) :=
    IsSDTRing.booleanRingQuotientTwo R
  have _ : IsTripotentRing ((R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)}) :=
    IsSDTRing.isTripotentRing_quotient_three R
  exact (RingEquiv.isTripotentRing_iff (IsSDTRing.quotientJacobsonProdEquiv R)).mpr inferInstance

/-- For any SDT ring `R`, `R ⧸ Ring.jacobson R` is commutative. -/
theorem IsSDTRing.mul_comm_quotient_jacobson {R : Type u} [Ring R] [IsSDTRing R]
    (x y : R ⧸ Ring.jacobson R) : x * y = y * x :=
  IsTripotentRing.mul_comm x y

/-- **Main structure theorem for SDT rings** (repaired): for every SDT ring `R : Type u`,
`R ⧸ Ring.jacobson R` is ring-isomorphic to a product `R₁ × R₂` in `Type u` where `R₁` is a
Boolean ring and `R₂` is a subdirect product of copies of `ZMod 3` (hence either subsingleton or a
Yaqub ring). -/
theorem IsSDTRing.quotient_jacobson_equiv_prod_boolean_yaqub (R : Type u) [Ring R] [IsSDTRing R] :
    ∃ (R₁ R₂ : Type u) (_ : BooleanRing R₁) (_ : Ring R₂),
      (Subsingleton R₂ ∨ IsYaqubRing R₂) ∧
      IsSubdirectProductOfZModThree R₂ ∧
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* R₁ × R₂) :=
  ⟨(R ⧸ Ring.jacobson R) ⧸ Ideal.span {(2 : R ⧸ Ring.jacobson R)},
   (R ⧸ Ring.jacobson R) ⧸ Ideal.span {(3 : R ⧸ Ring.jacobson R)},
   IsSDTRing.booleanRingQuotientTwo R,
   inferInstance,
   IsSDTRing.subsingleton_or_isYaqubRing_quotient_three R,
   IsSDTRing.isSubdirectProductOfZModThree_quotient_three R,
   ⟨IsSDTRing.quotientJacobsonProdEquiv R⟩⟩

end MainCharacterization

end Ring

namespace ZMod

/-- Counterexample on `ZMod 2` showing that the second direct factor `R₂` in the decomposition
`R ⧸ Ring.jacobson R ≃+* R₁ × R₂` of an SDT ring cannot unconditionally be required to be a
non-zero Yaqub ring: `ZMod 2` is an SDT ring, yet no product `R₁ × R₂` with `R₂` a Yaqub ring is
isomorphic to `ZMod 2 ⧸ Ring.jacobson (ZMod 2)`. -/
theorem boolean_and_yaqub_non_zero_counterexample :
    Ring.IsSDTRing (ZMod 2) ∧
      ¬ ∃ (R₁ : Type u) (R₂ : Type v) (_ : BooleanRing R₁) (_ : Ring R₂),
          Ring.IsYaqubRing R₂ ∧ Nonempty ((ZMod 2 ⧸ Ring.jacobson (ZMod 2)) ≃+* R₁ × R₂) := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨R₁, R₂, _, _, hY, ⟨σ⟩⟩
  have _ : Nontrivial R₂ := hY.nontrivial
  have h3 : (3 : R₂) = 0 := hY.three_eq_zero
  have h2q : (2 : ZMod 2 ⧸ Ring.jacobson (ZMod 2)) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (Ring.jacobson (ZMod 2))) 2,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  have h2 : (2 : R₂) = 0 := by
    have hmap := congrArg Prod.snd (map_ofNat σ 2)
    rw [h2q, map_zero] at hmap
    exact hmap.symm
  have h1 : (1 : R₂) = 0 := by
    calc (1 : R₂) = (3 : R₂) - (2 : R₂) := by norm_num
      _ = 0 := by rw [h3, h2, sub_self]
  exact one_ne_zero h1

end ZMod

/-! ### 5. Residue Classification of Local SDT Rings -/

namespace Ring

section LocalSDTResidue

/-- For a local SDT ring `R` with `(2 : R) ∈ Ring.jacobson R`, the residue division ring
`R ⧸ Ring.jacobson R` is isomorphic to `ZMod 2`. -/
noncomputable def IsSDTRing.quotientJacobsonEquivZModTwo {R : Type u} [Ring R] [IsLocalRing R]
    [IsSDTRing R] (h2 : (2 : R) ∈ Ring.jacobson R) :
    (R ⧸ Ring.jacobson R) ≃+* ZMod 2 :=
  zmodTwoEquivOfTripotentDomain <| by
    rw [← map_ofNat (Ideal.Quotient.mk (Ring.jacobson R)) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact h2

/-- For a local SDT ring `R` with `IsUnit (2 : R)`, the residue division ring
`R ⧸ Ring.jacobson R` is isomorphic to `ZMod 3`. -/
noncomputable def IsSDTRing.quotientJacobsonEquivZModThree {R : Type u} [Ring R] [IsLocalRing R]
    [IsSDTRing R] (h2 : IsUnit (2 : R)) :
    (R ⧸ Ring.jacobson R) ≃+* ZMod 3 :=
  zmodThreeEquivOfTripotentDomain <| by
    rw [← map_ofNat (Ideal.Quotient.mk (Ring.jacobson R)) 3, Ideal.Quotient.eq_zero_iff_mem]
    exact IsSDTRing.isUnit_two_iff_three_mem_jacobson.mp h2

/-- For any local SDT ring `R`, either `(2 : R) ∈ Ring.jacobson R` and
`(R ⧸ Ring.jacobson R) ≃+* ZMod 2`, or `IsUnit (2 : R)`, `(3 : R) ∈ Ring.jacobson R`, and
`(R ⧸ Ring.jacobson R) ≃+* ZMod 3`. -/
theorem IsSDTRing.quotient_jacobson_equiv_zmod_two_or_three (R : Type u) [Ring R] [IsLocalRing R]
    [IsSDTRing R] :
    ((2 : R) ∈ Ring.jacobson R ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)) ∨
      (IsUnit (2 : R) ∧ (3 : R) ∈ Ring.jacobson R ∧
        Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)) := by
  by_cases h2 : IsUnit (2 : R)
  · exact Or.inr ⟨h2, IsSDTRing.isUnit_two_iff_three_mem_jacobson.mp h2,
      ⟨IsSDTRing.quotientJacobsonEquivZModThree h2⟩⟩
  · have h2jac : (2 : R) ∈ Ring.jacobson R :=
      TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr h2
    exact Or.inl ⟨h2jac, ⟨IsSDTRing.quotientJacobsonEquivZModTwo h2jac⟩⟩

end LocalSDTResidue

end Ring

/-! ### 6. Annihilator Inclusions and Idempotent Corner Rings -/

namespace Ring

section Annihilators

variable {R : Type*} [Ring R]

/-- If `a = e + d` is an SDT representation in `R`, then the left annihilator of `a` is contained
in the left annihilator of `e` as left ideals. -/
theorem IsSDTRep.leftAnnihilator_le {a e d : R} (h : IsSDTRep a e d) :
    elemLeftAnnihilator a ≤ elemLeftAnnihilator e := by
  obtain ⟨he, hd, hcomm, ha⟩ := isSDTRep_iff.mp h
  intro r hr
  rw [mem_leftAnnihilator_iff] at hr ⊢
  have hra2 : r * a ^ 2 = 0 := by rw [sq, ← mul_assoc, hr, zero_mul]
  let d' : R := 2 * e * d + d ^ 2
  have hd' : d' ∈ deltaSubring R :=
    (deltaSubring R).add_mem (he.two_mul_mul_mem_deltaSubring hd)
      (sq d ▸ (deltaSubring R).mul_mem hd hd)
  have ha2 : a ^ 2 = e ^ 2 + d' := by
    rw [ha, sq]
    calc (e + d) * (e + d) = e ^ 2 + e * d + d * e + d ^ 2 := by noncomm_ring
      _ = e ^ 2 + 2 * e * d + d ^ 2 := by rw [← hcomm.eq]; noncomm_ring
      _ = e ^ 2 + d' := by dsimp [d']; abel
  have hd'_comm : d' * e = e * d' := by
    dsimp [d']
    have hd2_comm : d ^ 2 * e = e * d ^ 2 := (hcomm.pow_right 2).symm.eq
    calc (2 * e * d + d ^ 2) * e = 2 * e * (d * e) + d ^ 2 * e := by noncomm_ring
      _ = 2 * e * (e * d) + e * d ^ 2 := by rw [← hcomm.eq, hd2_comm]
      _ = e * (2 * e * d + d ^ 2) := by noncomm_ring
  have hre_unit : (r * e) * (1 + d') = 0 := by
    calc (r * e) * (1 + d') = r * (e ^ 2 * e + e * d') := by
          rw [he.sq_mul]; noncomm_ring
      _ = r * ((e ^ 2 + d') * e) := by rw [← hd'_comm]; noncomm_ring
      _ = (r * a ^ 2) * e := by rw [← ha2, mul_assoc]
      _ = 0 := by rw [hra2, zero_mul]
  exact (isUnit_one_add_of_mem_deltaSubring hd').mul_left_eq_zero.mp hre_unit

/-- If `a = e + d` is an SDT representation in `R`, then the right annihilator of `a` is contained
in the right annihilator of `e` as right ideals. -/
theorem IsSDTRep.rightAnnihilator_le {a e d : R} (h : IsSDTRep a e d) :
    elemRightAnnihilator a ≤ elemRightAnnihilator e := by
  obtain ⟨he, hd, hcomm, ha⟩ := isSDTRep_iff.mp h
  intro r hr
  rw [mem_rightAnnihilator_iff] at hr ⊢
  have ha2r : a ^ 2 * r = 0 := by rw [sq, mul_assoc, hr, mul_zero]
  let d' : R := 2 * e * d + d ^ 2
  have hd' : d' ∈ deltaSubring R :=
    (deltaSubring R).add_mem (he.two_mul_mul_mem_deltaSubring hd)
      (sq d ▸ (deltaSubring R).mul_mem hd hd)
  have ha2 : a ^ 2 = e ^ 2 + d' := by
    rw [ha, sq]
    calc (e + d) * (e + d) = e ^ 2 + e * d + d * e + d ^ 2 := by noncomm_ring
      _ = e ^ 2 + 2 * e * d + d ^ 2 := by rw [← hcomm.eq]; noncomm_ring
      _ = e ^ 2 + d' := by dsimp [d']; abel
  have hunit_er : (1 + d') * (e * r) = 0 := by
    have he_d' : e * d' = d' * e := by
      dsimp [d']
      have hd2_comm : e * d ^ 2 = d ^ 2 * e := (hcomm.pow_right 2).eq
      calc e * (2 * e * d + d ^ 2) = 2 * e * (e * d) + e * d ^ 2 := by noncomm_ring
        _ = 2 * e * (d * e) + d ^ 2 * e := by rw [hcomm.eq, hd2_comm]
        _ = (2 * e * d + d ^ 2) * e := by noncomm_ring
    calc (1 + d') * (e * r) = (e * e ^ 2 + d' * e) * r := by
          rw [he.mul_sq]; noncomm_ring
      _ = (e * (e ^ 2 + d')) * r := by rw [← he_d']; noncomm_ring
      _ = e * (a ^ 2 * r) := by rw [← ha2, mul_assoc]
      _ = 0 := by rw [ha2r, mul_zero]
  exact (isUnit_one_add_of_mem_deltaSubring hd').mul_right_eq_zero.mp hunit_er

/-- Carrier-set form of left annihilator inclusion for an SDT representation `a = e + d`. -/
theorem IsSDTRep.leftAnnihilator_subset {a e d : R} (h : IsSDTRep a e d) :
    (elemLeftAnnihilator a : Set R) ⊆ (elemLeftAnnihilator e : Set R) :=
  h.leftAnnihilator_le

/-- Carrier-set form of right annihilator inclusion for an SDT representation `a = e + d`. -/
theorem IsSDTRep.rightAnnihilator_subset {a e d : R} (h : IsSDTRep a e d) :
    (elemRightAnnihilator a : Set R) ⊆ (elemRightAnnihilator e : Set R) :=
  h.rightAnnihilator_le

/-- Bundled left and right annihilator inclusions for an SDT representation `a = e + d`. -/
theorem IsSDTRep.annihilator_subset {a e d : R} (h : IsSDTRep a e d) :
    (elemLeftAnnihilator a : Set R) ⊆ (elemLeftAnnihilator e : Set R) ∧
      (elemRightAnnihilator a : Set R) ⊆ (elemRightAnnihilator e : Set R) :=
  ⟨h.leftAnnihilator_subset, h.rightAnnihilator_subset⟩

end Annihilators

end Ring

namespace IsIdempotentElem

/-- If `e` is an idempotent in a ring `R` and `a : he.Corner` satisfies `Ring.IsSDTElem a.1` in `R`,
then `a` is an SDT element in the corner ring `he.Corner`. -/
theorem isSDTElem_corner_of_isSDTElem {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    {a : he.Corner} (ha : Ring.IsSDTElem a.1) :
    Ring.IsSDTElem a := by
  obtain ⟨f, d, hrep⟩ := Ring.isSDTElem_iff.mp ha
  obtain ⟨hf, hd, hcomm, haf⟩ := Ring.isSDTRep_iff.mp hrep
  have h1e_left : 1 - e ∈ Ring.elemLeftAnnihilator a.1 := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, he.mul_corner_val a, sub_self]
  have h1e_right : 1 - e ∈ Ring.elemRightAnnihilator a.1 := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, he.corner_val_mul a, sub_self]
  have hef : e * f = f := by
    have h0 : (1 - e) * f = 0 := Ring.mem_leftAnnihilator_iff.mp (hrep.leftAnnihilator_le h1e_left)
    rw [sub_mul, one_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  have hfe : f * e = f := by
    have h0 : f * (1 - e) = 0 :=
      Ring.mem_rightAnnihilator_iff.mp (hrep.rightAnnihilator_le h1e_right)
    rw [mul_sub, mul_one] at h0
    exact (sub_eq_zero.mp h0).symm
  let fc : he.Corner := ⟨f, (Subsemigroup.mem_corner_iff he).mpr ⟨hef, hfe⟩⟩
  have hda : d = a.1 - f := eq_sub_of_add_eq' haf.symm
  have hed : e * d = d := by rw [hda, mul_sub, he.mul_corner_val a, hef]
  have hde : d * e = d := by rw [hda, sub_mul, he.corner_val_mul a, hfe]
  let dc : he.Corner := ⟨d, (Subsemigroup.mem_corner_iff he).mpr ⟨hed, hde⟩⟩
  have hfc_tri : IsTripotentElem fc := by
    rw [isTripotentElem_iff, pow_succ, sq]
    refine Subtype.ext ?_
    change (f * f) * f = f
    rw [← sq, ← pow_succ]
    exact hf.eq
  have hdc_delta : dc ∈ Ring.deltaSubring he.Corner :=
    he.mem_deltaSubring_corner_of_coe_mem hd
  have hcomm_c : Commute fc dc := Subtype.ext hcomm.eq
  have ha_eq : a = fc + dc := Subtype.ext haf
  exact ⟨fc, dc, hfc_tri, hdc_delta, hcomm_c, ha_eq⟩

/-- Every corner ring `he.Corner` (`eRe`) of an idempotent `e` in an SDT ring `R` is an SDT
ring. -/
instance isSDTRing_corner {R : Type*} [Ring R] [Ring.IsSDTRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsSDTRing he.Corner where
  isSDTElem a := IsIdempotentElem.isSDTElem_corner_of_isSDTElem he (Ring.IsSDTRing.isSDTElem a.1)

end IsIdempotentElem

end Papers.arxiv_2501_14632
