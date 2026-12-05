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

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Papers.arxiv_2501_14632.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Strongly Δ-Tripotent Ring Extensions (`arXiv:2501.14632`)

This module formalizes the ring-extension results at the end of Section 4 (lines 924–968) of
Arash Javan, Ahmad Moussavi, and Peter Danchev, *Generalizing Semi-$n$-Potent Rings*
(`arXiv:2501.14632`).

First, for any associative unital ring `R` and `(R, R)`-bimodule `V`, we characterize membership
in `Ring.jacobson (TrivSqZeroExt R V)` and `Ring.deltaSubring (TrivSqZeroExt R V)` via the first
coordinate projection `TrivSqZeroExt.fst`, deduce base-ring descent of `Ring.IsSDTRing`, and prove
that when `R` is nontrivial and has only trivial tripotents (`0`, `1`, `-1`), `TrivSqZeroExt R V`
is an SDT ring if and only if `R ⧸ Ring.jacobson R` is isomorphic either to `ZMod 2` or to
`ZMod 3`.

Second, we introduce tripotent-central semirings and rings (`Ring.IsTripotentCentral R`, in which
every tripotent element lies in the center) and establish the three SDT equivalences over any
tripotent-central ring `R`:
1. `Ring.IsSDTRing R ↔ Ring.IsSDTRing (PowerSeries R)`;
2. `Ring.IsSDTRing R ↔ Ring.IsSDTRing (R[X] ⧸ TwoSidedIdeal.span {X ^ n})` for `[NeZero n]` (via
   the upper-Toeplitz matrix subring isomorphism `Matrix.upperToeplitzQuotientEquiv`);
3. `Ring.IsSDTRing R ↔ Ring.IsSDTRing (TrivSqZeroExt R R)`.

Finally, we provide concrete intended-domain witnesses over `ZMod 4`, `ZMod 6`, and `ZMod 9`,
together with counterexamples confirming the necessity of `[Nontrivial R]` and `[NeZero n]`.

## Main declarations

* `Ring.IsTripotentCentral`, `Ring.isTripotentCentral_def`, `Ring.isTripotentCentral_iff`,
  `Ring.IsTripotentCentral.commute`, `Ring.IsTripotentCentral.mem_subring_center`,
  `Ring.IsTripotentCentral.toIsIdempotentCentral`, `CommSemiring.toIsTripotentCentral`,
  `CommRing.toIsTripotentCentral`, `RingEquiv.isTripotentCentral_iff`,
  `Prod.instIsTripotentCentral`, `Prod.isTripotentCentral_iff`,
  `Ring.IsTripotentCentral.of_eq_zero_or_one_or_neg_one`, `Matrix.not_isTripotentCentral_fin_two`:
  tripotent-central semirings and rings, permanence properties, and matrix non-centrality witness.
* `TrivSqZeroExt.mem_jacobson_iff_noncomm`, `TrivSqZeroExt.mem_deltaSubring_iff`,
  `TrivSqZeroExt.isSDTRing_imp_base`, `TrivSqZeroExt.isSDIRing_imp_base`,
  `TrivSqZeroExt.isSDTRing_of_quotient_jacobson_equiv`,
  `TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv`,
  `TrivSqZeroExt.subsingleton_proposition_counterexample`:
  Jacobson radical, Δ-subring, base descent, and radical-quotient characterization of SDT trivial
  square-zero extensions `TrivSqZeroExt R V`.
* `PowerSeries.isSDTRing_imp_base`, `PowerSeries.isSDTRing_iff_of_isTripotentCentral`,
  `Matrix.mem_deltaSubring_upperToeplitzSubring_iff`,
  `Matrix.isSDTRing_upperToeplitzSubring_imp_base`,
  `Matrix.isSDTRing_upperToeplitzSubring_iff_of_isTripotentCentral`,
  `Polynomial.isSDTRing_quotient_span_X_pow_imp_base`,
  `Polynomial.isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral`,
  `Polynomial.isSDTRing_quotient_span_X_pow_zero_int_counterexample`,
  `TrivSqZeroExt.isSDTRing_of_isTripotentCentral_of_op_smul_eq`,
  `TrivSqZeroExt.isSDTRing_self_iff_of_isTripotentCentral`:
  SDT characterizations for `PowerSeries R`, `Matrix.upperToeplitzSubring n R`,
  `R[X] ⧸ TwoSidedIdeal.span {X ^ n}`, and `TrivSqZeroExt R R`.
* `ZMod.eq_zero_or_one_or_neg_one_of_isTripotentElem_nine`,
  `ZMod.castHom_nine_three_eq_zero_of_mem_jacobson`, `ZMod.quotientJacobsonNineEquiv`,
  `PowerSeries.isSDTRing_zmod_six`, `PowerSeries.not_isSDIRing_zmod_six`,
  `Polynomial.isSDTRing_quotient_span_X_cube_zmod_nine`,
  `TrivSqZeroExt.isSDTRing_zmod_four_zmod_four`, `TrivSqZeroExt.isSDTRing_zmod_nine_module`,
  `TrivSqZeroExt.not_isSDIRing_zmod_nine_self`:
  concrete intended-domain non-vacuity and separation witnesses.

## Source correspondence

In `main.tex` (Section 4, lines 924–968):

* Unlabeled proposition on `T(R, V)` (l. 924–956): `TrivSqZeroExt.mem_jacobson_iff_noncomm`,
  `TrivSqZeroExt.mem_deltaSubring_iff`, `TrivSqZeroExt.isSDTRing_imp_base`,
  `TrivSqZeroExt.isSDTRing_of_quotient_jacobson_equiv`,
  `TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv`,
  `TrivSqZeroExt.isSDTRing_zmod_nine_module`.
* Unlabeled example, hypothesis on central tripotents (l. 960–961): `Ring.IsTripotentCentral`,
  `Ring.IsTripotentCentral.toIsIdempotentCentral`, `CommRing.toIsTripotentCentral`,
  `RingEquiv.isTripotentCentral_iff`.
* Unlabeled example, part (1) on `R[[x]]` (l. 963):
  `PowerSeries.isSDTRing_iff_of_isTripotentCentral`, `PowerSeries.isSDTRing_zmod_six`.
* Unlabeled example, part (2) on `R[x] / (x^n)` (l. 965):
  `Matrix.isSDTRing_upperToeplitzSubring_iff_of_isTripotentCentral`,
  `Polynomial.isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral`,
  `Polynomial.isSDTRing_quotient_span_X_cube_zmod_nine`.
* Unlabeled example, part (3) on `T(R, R)` (l. 967):
  `TrivSqZeroExt.isSDTRing_self_iff_of_isTripotentCentral`,
  `TrivSqZeroExt.isSDTRing_zmod_four_zmod_four`.
-/

@[expose] public section

namespace Papers.arxiv_2501_14632

open _root_.Ring _root_.PowerSeries _root_.Polynomial _root_.TrivSqZeroExt _root_.Matrix _root_.ZMod

/-! ### 1. Tripotent-Central Semirings and Rings -/

namespace Ring

/-- A unital semiring `R` is *tripotent-central* if every tripotent element `e` (`e ^ 3 = e`) lies
in `Subsemiring.center R`. -/
class IsTripotentCentral (R : Type*) [Semiring R] : Prop where
  /-- Every tripotent element of `R` belongs to `Subsemiring.center R`. -/
  mem_center : ∀ ⦃e : R⦄, IsTripotentElem e → e ∈ Subsemiring.center R

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

variable (R) in
/-- Definitional characterization of `Ring.IsTripotentCentral`. -/
theorem isTripotentCentral_def :
    IsTripotentCentral R ↔ ∀ ⦃e : R⦄, IsTripotentElem e → e ∈ Subsemiring.center R :=
  ⟨fun h ↦ h.mem_center, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsTripotentCentral`. -/
@[grind =]
theorem isTripotentCentral_iff :
    IsTripotentCentral R ↔ ∀ ⦃e : R⦄, IsTripotentElem e → e ∈ Subsemiring.center R :=
  ⟨fun h ↦ h.mem_center, fun h ↦ ⟨h⟩⟩

/-- In a tripotent-central semiring, every tripotent element commutes with every element. -/
theorem IsTripotentCentral.commute [IsTripotentCentral R] {e : R} (he : IsTripotentElem e)
    (r : R) : Commute e r :=
  (Subsemiring.mem_center_iff.mp (IsTripotentCentral.mem_center he) r).symm

/-- Every tripotent-central semiring is idempotent-central (`Ring.IsIdempotentCentral`), since
every idempotent element is tripotent. -/
instance (priority := 100) IsTripotentCentral.toIsIdempotentCentral [IsTripotentCentral R] :
    IsIdempotentCentral R where
  mem_center_of_isIdempotentElem _ he :=
    IsTripotentCentral.mem_center (IsTripotentElem.of_isIdempotentElem he)

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- In a tripotent-central ring `R`, every tripotent element lies in `Subring.center R`. -/
theorem IsTripotentCentral.mem_subring_center [IsTripotentCentral R] {e : R}
    (he : IsTripotentElem e) : e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp (IsTripotentCentral.mem_center he))

/-- Any ring whose only tripotent elements are `0`, `1`, and `-1` is tripotent-central. -/
theorem IsTripotentCentral.of_eq_zero_or_one_or_neg_one
    (htri : ∀ e : R, IsTripotentElem e → e = 0 ∨ e = 1 ∨ e = -1) :
    IsTripotentCentral R where
  mem_center {e} he := by
    rcases htri e he with rfl | rfl | rfl
    · exact Subsemiring.zero_mem _
    · exact Subsemiring.one_mem _
    · exact Subsemiring.mem_center_iff.mpr fun r ↦ by rw [mul_neg, neg_mul, mul_one, one_mul]

end Ring

end Ring

/-- Every commutative semiring is tripotent-central. -/
instance (priority := 100) CommSemiring.toIsTripotentCentral (R : Type*) [CommSemiring R] :
    Ring.IsTripotentCentral R where
  mem_center {_} _ := Subsemiring.mem_center_iff.mpr fun r ↦ mul_comm r _

/-- Every commutative ring is tripotent-central. -/
theorem CommRing.toIsTripotentCentral (R : Type*) [CommRing R] :
    Ring.IsTripotentCentral R :=
  inferInstance

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `Ring.IsTripotentCentral`. -/
theorem isTripotentCentral_iff {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    Ring.IsTripotentCentral R ↔ Ring.IsTripotentCentral S := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun s ↦ ?_⟩,
    fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩⟩
  · have hcomm := (@Ring.IsTripotentCentral.commute R _ h (σ.symm e)
      (he.map σ.symm) (σ.symm s)).symm.eq
    simpa only [map_mul, σ.apply_symm_apply] using congrArg σ hcomm
  · have hcomm := (@Ring.IsTripotentCentral.commute S _ h (σ e) (he.map σ) (σ r)).symm.eq
    simpa only [map_mul, σ.symm_apply_apply] using congrArg σ.symm hcomm

end RingEquiv

namespace Prod

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Binary products of tripotent-central semirings are tripotent-central. -/
instance instIsTripotentCentral [Ring.IsTripotentCentral R] [Ring.IsTripotentCentral S] :
    Ring.IsTripotentCentral (R × S) where
  mem_center {_} he := Subsemiring.mem_center_iff.mpr fun g ↦ Prod.ext
    (Ring.IsTripotentCentral.commute (Prod.isTripotentElem_iff.mp he).1 g.1).symm.eq
    (Ring.IsTripotentCentral.commute (Prod.isTripotentElem_iff.mp he).2 g.2).symm.eq

/-- A binary product `R × S` of semirings is tripotent-central if and only if both factors are
tripotent-central. -/
@[simp, grind =]
theorem isTripotentCentral_iff :
    Ring.IsTripotentCentral (R × S) ↔ Ring.IsTripotentCentral R ∧ Ring.IsTripotentCentral S := by
  refine ⟨fun h ↦ ⟨⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩,
      ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun s ↦ ?_⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · have he' : IsTripotentElem (e, (0 : S)) :=
      Prod.isTripotentElem_iff.mpr ⟨he, IsTripotentElem.zero⟩
    exact congrArg Prod.fst (Subsemiring.mem_center_iff.mp (h.mem_center he') (r, 0))
  · have he' : IsTripotentElem ((0 : R), e) :=
      Prod.isTripotentElem_iff.mpr ⟨IsTripotentElem.zero, he⟩
    exact congrArg Prod.snd (Subsemiring.mem_center_iff.mp (h.mem_center he') (0, s))

end Prod

namespace Matrix

/-- Over any nontrivial semiring `R`, the `2 × 2` matrix semiring `Matrix (Fin 2) (Fin 2) R` is not
tripotent-central (`Matrix.single 0 0 1` is tripotent and non-central). -/
theorem not_isTripotentCentral_fin_two {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ Ring.IsTripotentCentral (Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
  let E00 : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  have hE00 : IsTripotentElem E00 :=
    IsTripotentElem.of_isIdempotentElem (show E00 * E00 = E00 by simp [E00])
  have hcomm : E00 * E01 = E01 * E00 := (@Ring.IsTripotentCentral.commute _ _ h E00 hE00 E01).eq
  have h01 : (E00 * E01) 0 1 = 1 := by simp [E00, E01]
  rw [hcomm] at h01
  simp [E00, E01] at h01

end Matrix

/-! ### 2. Surjective Local Homomorphism Descent -/

section LocalHomDescent

private lemma isSDTRing_of_surjective_of_isLocalHom {S R : Type*} [Ring S] [Ring R]
    {g : S →+* R} (hg : Function.Surjective g) (hloc : IsLocalHom g)
    (hS : Ring.IsSDTRing S) : Ring.IsSDTRing R where
  isSDTElem r := by
    obtain ⟨s, rfl⟩ := hg r
    obtain ⟨e, d, he, hd, hcomm, hs⟩ := Ring.isSDTElem_iff.mp (hS.isSDTElem s)
    refine ⟨g e, g d, he.map g,
      (Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom hg hloc).mpr hd,
      hcomm.map g, ?_⟩
    rw [← map_add, hs]

private lemma isSDIRing_of_surjective_of_isLocalHom {S R : Type*} [Ring S] [Ring R]
    {g : S →+* R} (hg : Function.Surjective g) (hloc : IsLocalHom g)
    (hS : Ring.IsSDIRing S) : Ring.IsSDIRing R where
  isSDIElem r := by
    obtain ⟨s, rfl⟩ := hg r
    obtain ⟨e, d, he, hd, hcomm, hs⟩ := Ring.isSDIElem_iff.mp (hS.isSDIElem s)
    refine ⟨g e, g d, he.map g,
      (Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom hg hloc).mpr hd,
      hcomm.map g, ?_⟩
    rw [← map_add, hs]

end LocalHomDescent

/-! ### 3. Trivial Square-Zero Extensions `T(R, V)` -/

namespace TrivSqZeroExt

section Bimodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V]

private lemma fstHom_surjective_noncomm :
    Function.Surjective ((fstHom ℕ R V).toRingHom) :=
  fun r ↦ ⟨inl r, fst_inl V r⟩

private lemma isLocalHom_fstHom_noncomm :
    IsLocalHom ((fstHom ℕ R V).toRingHom) where
  map_nonunit _ hu := isUnit_iff_isUnit_fst.mpr hu

/-- Over any associative unital ring `R` and `(R, R)`-bimodule `V`, an element
`x : TrivSqZeroExt R V` belongs to `Ring.jacobson (TrivSqZeroExt R V)` if and only if
`x.fst ∈ Ring.jacobson R`. -/
@[simp, grind =]
theorem mem_jacobson_iff_noncomm {x : TrivSqZeroExt R V} :
    x ∈ Ring.jacobson (TrivSqZeroExt R V) ↔ x.fst ∈ Ring.jacobson R := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, isUnit_iff_isUnit_fst,
    fst_add, fst_one, fst_mul]
  exact ⟨fun h r ↦ by simpa only [fst_inl] using h (inl r), fun h y ↦ h y.fst⟩

/-- Over any associative unital ring `R` and `(R, R)`-bimodule `V`, an element
`x : TrivSqZeroExt R V` belongs to `Ring.deltaSubring (TrivSqZeroExt R V)` if and only if
`x.fst ∈ Ring.deltaSubring R`. -/
@[simp, grind =]
theorem mem_deltaSubring_iff {x : TrivSqZeroExt R V} :
    x ∈ Ring.deltaSubring (TrivSqZeroExt R V) ↔ x.fst ∈ Ring.deltaSubring R :=
  (Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom
    (fstHom_surjective_noncomm (R := R) (V := V)) isLocalHom_fstHom_noncomm).symm

/-- If `TrivSqZeroExt R V` is an SDT ring, then the base ring `R` is an SDT ring. -/
theorem isSDTRing_imp_base (h : Ring.IsSDTRing (TrivSqZeroExt R V)) : Ring.IsSDTRing R :=
  isSDTRing_of_surjective_of_isLocalHom fstHom_surjective_noncomm isLocalHom_fstHom_noncomm h

/-- If `TrivSqZeroExt R V` is an SDI ring, then the base ring `R` is an SDI ring. -/
theorem isSDIRing_imp_base (h : Ring.IsSDIRing (TrivSqZeroExt R V)) : Ring.IsSDIRing R :=
  isSDIRing_of_surjective_of_isLocalHom fstHom_surjective_noncomm isLocalHom_fstHom_noncomm h

private lemma sdtelem_of_quotient_mk_zero_one_neg_one (x : TrivSqZeroExt R V)
    (hq : Ideal.Quotient.mk (Ring.jacobson R) x.fst = 0 ∨
      Ideal.Quotient.mk (Ring.jacobson R) x.fst = 1 ∨
      Ideal.Quotient.mk (Ring.jacobson R) x.fst = -1) :
    Ring.IsSDTElem x := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  rcases hq with h0 | h1 | hm1
  · have hx_jac : x ∈ Ring.jacobson (TrivSqZeroExt R V) :=
      mem_jacobson_iff_noncomm.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact ⟨0, x, IsTripotentElem.zero, Ring.mem_deltaSubring_of_mem_jacobson hx_jac,
      Commute.zero_left x, (zero_add x).symm⟩
  · have ha1 : x.fst - 1 ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
    have hx1 : x - 1 ∈ Ring.jacobson (TrivSqZeroExt R V) :=
      mem_jacobson_iff_noncomm.mpr (by simpa only [fst_sub, fst_one] using ha1)
    exact ⟨1, x - 1, IsTripotentElem.one, Ring.mem_deltaSubring_of_mem_jacobson hx1,
      Commute.one_left (x - 1), (add_sub_cancel 1 x).symm⟩
  · have ha1 : x.fst + 1 ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, hm1, neg_add_cancel]
    have hx1 : x + 1 ∈ Ring.jacobson (TrivSqZeroExt R V) :=
      mem_jacobson_iff_noncomm.mpr (by simpa only [fst_add, fst_one] using ha1)
    exact ⟨-1, x + 1, IsTripotentElem.one.neg, Ring.mem_deltaSubring_of_mem_jacobson hx1,
      (Commute.one_left (x + 1)).neg_left, by abel⟩

/-- If `R ⧸ Ring.jacobson R` is ring-isomorphic either to `ZMod 2` or to `ZMod 3`, then
`TrivSqZeroExt R V` is an SDT ring for every `(R, R)`-bimodule `V`. -/
theorem isSDTRing_of_quotient_jacobson_equiv
    (h : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)) :
    Ring.IsSDTRing (TrivSqZeroExt R V) where
  isSDTElem x := by
    let q : R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) x.fst
    refine sdtelem_of_quotient_mk_zero_one_neg_one x ?_
    rcases h with ⟨⟨σ⟩⟩ | ⟨⟨σ⟩⟩
    · have hσ : σ q = 0 ∨ σ q = 1 := by
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact hz (σ q)
      rcases hσ with h0 | h1
      · exact Or.inl (σ.injective (by rw [h0, map_zero]))
      · exact Or.inr (Or.inl (σ.injective (by rw [h1, map_one])))
    · have hσ : σ q = 0 ∨ σ q = 1 ∨ σ q = -1 := by
        have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
        exact hz (σ q)
      rcases hσ with h0 | h1 | hm1
      · exact Or.inl (σ.injective (by rw [h0, map_zero]))
      · exact Or.inr (Or.inl (σ.injective (by rw [h1, map_one])))
      · exact Or.inr (Or.inr (σ.injective (by rw [hm1, map_neg, map_one])))

private lemma isLocalRing_of_isSDTRing_of_trivial_tripotents [Nontrivial R] [Ring.IsSDTRing R]
    (htri : ∀ e : R, IsTripotentElem e → e = 0 ∨ e = 1 ∨ e = -1) :
    IsLocalRing R := by
  refine Ring.isLocalRing_iff_forall_isUnit_or_mem_deltaSubring.mpr ⟨inferInstance, fun a ↦ ?_⟩
  obtain ⟨e, d, he, hd, _, rfl⟩ := Ring.isSDTElem_iff.mp (Ring.IsSDTRing.isSDTElem a)
  rcases htri e he with rfl | rfl | rfl
  · rw [zero_add]
    exact Or.inr hd
  · exact Or.inl (Ring.isUnit_one_add_of_mem_deltaSubring hd)
  · rw [add_comm]
    exact Or.inl (Ring.isUnit_add_of_mem_deltaSubring hd isUnit_one.neg)

private lemma zmod_equiv_of_divisionRing_three_vals {Q : Type*} [DivisionRing Q]
    (hvals : ∀ q : Q, q = 0 ∨ q = 1 ∨ q = -1) (h6 : (6 : Q) = 0) :
    Nonempty (Q ≃+* ZMod 2) ∨ Nonempty (Q ≃+* ZMod 3) := by
  have h23 : (2 : Q) * (3 : Q) = 0 := by
    simpa only [show (2 : Q) * (3 : Q) = (6 : Q) by norm_num] using h6
  rcases mul_eq_zero.mp h23 with h2 | h3
  · left
    have hm : ringChar Q ∣ 2 := by
      simpa using (CharP.cast_eq_zero_iff Q (ringChar Q) 2).mp h2
    let φ : ZMod 2 →+* Q := ZMod.castHom hm Q
    have hinj : Function.Injective φ := fun a b hab ↦ by
      have hd : a - b = 0 ∨ a - b = 1 := by
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact hz (a - b)
      have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rcases hd with h | h
      · exact sub_eq_zero.mp h
      · rw [h, map_one] at h0
        exact absurd h0 one_ne_zero
    have hsurj : Function.Surjective φ := fun q ↦ by
      rcases hvals q with rfl | rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨1, map_one φ⟩
      · exact ⟨-1, by rw [map_neg, map_one]⟩
    exact ⟨(RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩
  · right
    have hm : ringChar Q ∣ 3 := by
      simpa using (CharP.cast_eq_zero_iff Q (ringChar Q) 3).mp h3
    let φ : ZMod 3 →+* Q := ZMod.castHom hm Q
    have hinj : Function.Injective φ := fun a b hab ↦ by
      have hd : a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by
        have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
        exact hz (a - b)
      have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rcases hd with h | h | h
      · exact sub_eq_zero.mp h
      · rw [h, map_one] at h0
        exact absurd h0 one_ne_zero
      · rw [h, map_neg, map_one, neg_eq_zero] at h0
        exact absurd h0 one_ne_zero
    have hsurj : Function.Surjective φ := fun q ↦ by
      rcases hvals q with rfl | rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨1, map_one φ⟩
      · exact ⟨-1, by rw [map_neg, map_one]⟩
    exact ⟨(RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- Over a nontrivial associative unital ring `R` whose only tripotent elements are `0`, `1`, and
`-1`, and any `(R, R)`-bimodule `V`, `TrivSqZeroExt R V` is an SDT ring if and only if
`R ⧸ Ring.jacobson R` is isomorphic either to `ZMod 2` or to `ZMod 3`. -/
theorem isSDTRing_iff_quotient_jacobson_equiv [Nontrivial R]
    (htri : ∀ e : R, IsTripotentElem e → e = 0 ∨ e = 1 ∨ e = -1) :
    Ring.IsSDTRing (TrivSqZeroExt R V) ↔
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∨
        Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3) := by
  refine ⟨fun hTV ↦ ?_, isSDTRing_of_quotient_jacobson_equiv⟩
  have hR : Ring.IsSDTRing R := isSDTRing_imp_base hTV
  have hloc : IsLocalRing R := isLocalRing_of_isSDTRing_of_trivial_tripotents htri
  let hdiv : DivisionRing (R ⧸ Ring.jacobson R) :=
    TauCeti.IsLocalRing.instDivisionRingQuotientJacobson R
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hvals : ∀ q : R ⧸ Ring.jacobson R, q = 0 ∨ q = 1 ∨ q = -1 := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨e, d, he, hd, _, rfl⟩ := Ring.isSDTElem_iff.mp (hR.isSDTElem a)
    have hd_jac : d ∈ Ring.jacobson R := by
      have heq := Ring.deltaSubring_eq_jacobson_of_isLocalRing (R := R)
      exact Ideal.mem_toNonUnitalSubring.mp (heq ▸ hd)
    have hπd : π d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd_jac
    rw [map_add, hπd, add_zero]
    rcases htri e he with rfl | rfl | rfl
    · exact Or.inl (map_zero π)
    · exact Or.inr (Or.inl (map_one π))
    · exact Or.inr (Or.inr (by rw [map_neg, map_one]))
  have h6 : (6 : R ⧸ Ring.jacobson R) = 0 := by
    have h6_mem : (6 : R) ∈ Ring.jacobson R := Ring.IsSDTRing.six_mem_jacobson R
    simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h6_mem
  exact zmod_equiv_of_divisionRing_three_vals hvals h6

/-- If `R` is an SDT ring with central tripotents and every tripotent `e : R` acts centrally on
the `(R, R)`-bimodule `V` (`MulOpposite.op e • v = e • v`), then `TrivSqZeroExt R V` is an SDT
ring. -/
theorem isSDTRing_of_isTripotentCentral_of_op_smul_eq [Ring.IsTripotentCentral R]
    [Ring.IsSDTRing R]
    (hcomm : ∀ e : R, IsTripotentElem e → ∀ v : V, MulOpposite.op e • v = e • v) :
    Ring.IsSDTRing (TrivSqZeroExt R V) where
  isSDTElem x := by
    obtain ⟨e, d₀, he, hd₀, _, hx₀⟩ :=
      Ring.isSDTElem_iff.mp (Ring.IsSDTRing.isSDTElem x.fst)
    have hd_mem : x - inl e ∈ Ring.deltaSubring (TrivSqZeroExt R V) := by
      rw [mem_deltaSubring_iff, fst_sub, fst_inl, hx₀, add_sub_cancel_left]
      exact hd₀
    have hc : Commute (inl e) (x - inl e) := by
      refine Commute.sub_right ?_ (Commute.refl (inl e))
      change inl e * x = x * inl e
      ext
      · exact (Ring.IsTripotentCentral.commute he x.fst).eq
      · simp only [snd_mul, fst_inl, snd_inl, smul_zero, add_zero, zero_add]
        exact (hcomm e he x.snd).symm
    exact ⟨inl e, x - inl e, he.map (inlHom R V), hd_mem, hc, (add_sub_cancel (inl e) x).symm⟩

end Bimodule

/-- Necessity of `[Nontrivial R]` in `TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv`: on the
subsingleton ring `ZMod 1`, every tripotent equals `0`, and `TrivSqZeroExt (ZMod 1) (ZMod 1)` is
an SDT ring, yet `ZMod 1 ⧸ Ring.jacobson (ZMod 1)` is isomorphic neither to `ZMod 2` nor to
`ZMod 3`. -/
theorem subsingleton_proposition_counterexample :
    (∀ e : ZMod 1, IsTripotentElem e → e = 0 ∨ e = 1 ∨ e = -1) ∧
      Ring.IsSDTRing (TrivSqZeroExt (ZMod 1) (ZMod 1)) ∧
      ¬ (Nonempty ((ZMod 1 ⧸ Ring.jacobson (ZMod 1)) ≃+* ZMod 2) ∨
        Nonempty ((ZMod 1 ⧸ Ring.jacobson (ZMod 1)) ≃+* ZMod 3)) := by
  have hsub : Subsingleton (TrivSqZeroExt (ZMod 1) (ZMod 1)) :=
    ⟨fun x y ↦ TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨fun _ _ ↦ Or.inl (Subsingleton.elim _ _), inferInstance, ?_⟩
  rintro (⟨⟨σ⟩⟩ | ⟨⟨σ⟩⟩)
  · exact (by decide : (0 : ZMod 2) ≠ 1) (σ.symm.injective (Subsingleton.elim _ _))
  · exact (by decide : (0 : ZMod 3) ≠ 1) (σ.symm.injective (Subsingleton.elim _ _))

/-- Over any tripotent-central ring `R`, `R` is an SDT ring if and only if the trivial extension
`TrivSqZeroExt R R` is an SDT ring. -/
theorem isSDTRing_self_iff_of_isTripotentCentral {R : Type*} [Ring R]
    [Ring.IsTripotentCentral R] :
    Ring.IsSDTRing R ↔ Ring.IsSDTRing (TrivSqZeroExt R R) :=
  ⟨fun _ ↦ isSDTRing_of_isTripotentCentral_of_op_smul_eq fun _ he v ↦
      (Ring.IsTripotentCentral.commute he v).symm.eq,
   isSDTRing_imp_base⟩

end TrivSqZeroExt

/-! ### 4. Formal Power Series `R⟦X⟧` -/

namespace PowerSeries

section Ring

variable {R : Type*} [Ring R]

private lemma isLocalHom_constantCoeff_aux :
    IsLocalHom (PowerSeries.constantCoeff (R := R)) where
  map_nonunit _ hu := isUnit_iff_constantCoeff.mpr hu

/-- If the formal power series ring `PowerSeries R` is an SDT ring, then `R` is an SDT ring. -/
theorem isSDTRing_imp_base (h : Ring.IsSDTRing (PowerSeries R)) : Ring.IsSDTRing R :=
  isSDTRing_of_surjective_of_isLocalHom
    (fun r ↦ ⟨PowerSeries.C r, constantCoeff_C r⟩) isLocalHom_constantCoeff_aux h

/-- Over any tripotent-central ring `R`, `R` is an SDT ring if and only if `PowerSeries R` is an
SDT ring. -/
theorem isSDTRing_iff_of_isTripotentCentral [Ring.IsTripotentCentral R] :
    Ring.IsSDTRing R ↔ Ring.IsSDTRing (PowerSeries R) := by
  refine ⟨fun hR ↦ ⟨fun f ↦ ?_⟩, isSDTRing_imp_base⟩
  obtain ⟨e, d₀, he, hd₀, _, hf₀⟩ :=
    Ring.isSDTElem_iff.mp (hR.isSDTElem (PowerSeries.constantCoeff f))
  have hd_mem : f - PowerSeries.C e ∈ Ring.deltaSubring (PowerSeries R) := by
    rw [PowerSeries.mem_deltaSubring_iff, map_sub, constantCoeff_C, hf₀, add_sub_cancel_left]
    exact hd₀
  have hcomm : Commute (PowerSeries.C e) (f - PowerSeries.C e) := by
    change PowerSeries.C e * (f - PowerSeries.C e) = (f - PowerSeries.C e) * PowerSeries.C e
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
    exact (Ring.IsTripotentCentral.commute he (coeff n (f - PowerSeries.C e))).eq
  exact ⟨PowerSeries.C e, f - PowerSeries.C e, he.map PowerSeries.C, hd_mem, hcomm,
    (add_sub_cancel (PowerSeries.C e) f).symm⟩

end Ring

end PowerSeries

/-! ### 5. Upper-Toeplitz Subrings `V_n(R)` and Truncated Polynomial Rings `R[X] ⧸ (X ^ n)` -/

namespace Matrix

section UpperToeplitzSDT

variable {n : ℕ} {R : Type*} [Ring R]

private lemma diagonal_const_mem_upperToeplitzSubring (r : R) :
    diagonal (fun _ : Fin n ↦ r) ∈ upperToeplitzSubring n R := by
  rw [mem_upperToeplitzSubring]
  refine ⟨blockTriangular_diagonal _, fun i j i' j' hij hi'j' hdiff ↦ ?_⟩
  have hij_iff : i = j ↔ i' = j' := by
    simp only [Fin.ext_iff]
    have h1 : i.1 ≤ j.1 := hij
    have h2 : i'.1 ≤ j'.1 := hi'j'
    omega
  by_cases h : i = j
  · rw [h, hij_iff.mp h, diagonal_apply_eq, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (mt hij_iff.mpr h)]

variable (n R) in
private def scalarUpperToeplitzHom :
    R →+* upperToeplitzSubring n R where
  toFun r := ⟨diagonal (fun _ : Fin n ↦ r), diagonal_const_mem_upperToeplitzSubring r⟩
  map_one' := Subtype.ext diagonal_one
  map_zero' := Subtype.ext diagonal_zero
  map_add' r s := Subtype.ext (diagonal_add (fun _ ↦ r) (fun _ ↦ s)).symm
  map_mul' r s := Subtype.ext (diagonal_mul_diagonal (fun _ ↦ r) (fun _ ↦ s)).symm

variable (n R) in
private def diagZeroUpperToeplitzHom [NeZero n] :
    upperToeplitzSubring n R →+* R where
  toFun M := M.1 0 0
  map_one' := one_apply_eq (0 : Fin n)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N :=
    mul_apply_diag_of_isUpperTriangular (mem_upperToeplitzSubring.mp M.2).1
      (mem_upperToeplitzSubring.mp N.2).1 0

private lemma diagZeroUpperToeplitzHom_surjective [NeZero n] :
    Function.Surjective (diagZeroUpperToeplitzHom n R) :=
  fun r ↦ ⟨scalarUpperToeplitzHom n R r, diagonal_apply_eq (fun _ : Fin n ↦ r) 0⟩

private lemma isLocalHom_diagZeroUpperToeplitzHom [NeZero n] :
    IsLocalHom (diagZeroUpperToeplitzHom n R) where
  map_nonunit M hu := by
    let u : Rˣ := hu.unit
    have hu_eq : (u : R) = M.1 0 0 := rfl
    let Sinv : upperToeplitzSubring n R := scalarUpperToeplitzHom n R (↑u⁻¹ : R)
    let U : upperToeplitzSubring n R := M * Sinv
    have hstrict : (1 - U).1.IsStrictlyUpperTriangular := by
      rw [isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
      refine ⟨(mem_upperToeplitzSubring.mp (1 - U).2).1, fun i ↦ ?_⟩
      have hMii : M.1 i i = M.1 0 0 :=
        (mem_upperToeplitzSubring.mp M.2).2 i i 0 0 le_rfl le_rfl (by omega)
      change (1 : Matrix (Fin n) (Fin n) R) i i -
        (M.1 * diagonal (fun _ : Fin n ↦ (↑u⁻¹ : R))) i i = 0
      rw [one_apply_eq, mul_diagonal, hMii, ← hu_eq, u.mul_inv, sub_self]
    have hnil_mat : (1 - U).1 ^ n = 0 := by
      simpa only [Fintype.card_fin] using hstrict.pow_card_eq_zero
    have hnil : IsNilpotent (1 - U) :=
      ⟨n, Subtype.ext (by rw [Subring.coe_pow, hnil_mat, ZeroMemClass.coe_zero])⟩
    have hU_unit : IsUnit U := by
      simpa only [sub_sub_cancel] using hnil.isUnit_one_sub
    have hS_unit : IsUnit (scalarUpperToeplitzHom n R (u : R)) :=
      u.isUnit.map (scalarUpperToeplitzHom n R)
    have hmul : U * scalarUpperToeplitzHom n R (u : R) = M := by
      change M * scalarUpperToeplitzHom n R (↑u⁻¹ : R) * scalarUpperToeplitzHom n R (u : R) = M
      rw [mul_assoc, ← map_mul, u.inv_mul, map_one, mul_one]
    exact hmul ▸ hU_unit.mul hS_unit

/-- For `[NeZero n]`, an upper-Toeplitz matrix `M : Matrix.upperToeplitzSubring n R` belongs to
`Ring.deltaSubring (Matrix.upperToeplitzSubring n R)` if and only if its diagonal scalar `M.1 0 0`
belongs to `Ring.deltaSubring R`. -/
@[simp, grind =]
theorem mem_deltaSubring_upperToeplitzSubring_iff [NeZero n] {M : upperToeplitzSubring n R} :
    M ∈ Ring.deltaSubring (upperToeplitzSubring n R) ↔ M.1 0 0 ∈ Ring.deltaSubring R :=
  (Ring.mem_deltaSubring_map_iff_of_surjective_of_isLocalHom
    (diagZeroUpperToeplitzHom_surjective (R := R) (n := n))
    isLocalHom_diagZeroUpperToeplitzHom).symm

/-- For `[NeZero n]`, if `Matrix.upperToeplitzSubring n R` is an SDT ring, then `R` is an SDT
ring. -/
theorem isSDTRing_upperToeplitzSubring_imp_base [NeZero n]
    (h : Ring.IsSDTRing (upperToeplitzSubring n R)) : Ring.IsSDTRing R :=
  isSDTRing_of_surjective_of_isLocalHom
    diagZeroUpperToeplitzHom_surjective isLocalHom_diagZeroUpperToeplitzHom h

/-- Over any tripotent-central ring `R` and any `[NeZero n]`, `R` is an SDT ring if and only if
the upper-Toeplitz matrix subring `Matrix.upperToeplitzSubring n R` is an SDT ring. -/
theorem isSDTRing_upperToeplitzSubring_iff_of_isTripotentCentral [Ring.IsTripotentCentral R]
    [NeZero n] :
    Ring.IsSDTRing R ↔ Ring.IsSDTRing (upperToeplitzSubring n R) := by
  refine ⟨fun hR ↦ ⟨fun M ↦ ?_⟩, isSDTRing_upperToeplitzSubring_imp_base⟩
  obtain ⟨e, d₀, he, hd₀, _, hM₀⟩ :=
    Ring.isSDTElem_iff.mp (hR.isSDTElem (M.1 0 0))
  let E : upperToeplitzSubring n R := scalarUpperToeplitzHom n R e
  have hd_mem : M - E ∈ Ring.deltaSubring (upperToeplitzSubring n R) := by
    rw [mem_deltaSubring_upperToeplitzSubring_iff]
    change M.1 0 0 - diagonal (fun _ : Fin n ↦ e) 0 0 ∈ Ring.deltaSubring R
    rw [diagonal_apply_eq, hM₀, add_sub_cancel_left]
    exact hd₀
  have hcomm : Commute E (M - E) := by
    refine Commute.sub_right ?_ (Commute.refl E)
    change E * M = M * E
    ext i j
    change (diagonal (fun _ : Fin n ↦ e) * M.1) i j = (M.1 * diagonal (fun _ : Fin n ↦ e)) i j
    rw [diagonal_mul, mul_diagonal]
    exact (Ring.IsTripotentCentral.commute he (M.1 i j)).eq
  exact ⟨E, M - E, he.map (scalarUpperToeplitzHom n R), hd_mem, hcomm,
    (add_sub_cancel E M).symm⟩

end UpperToeplitzSDT

end Matrix

namespace Polynomial

/-- For `[NeZero n]`, if `Polynomial R ⧸ TwoSidedIdeal.span {Polynomial.X ^ n}` is an SDT ring,
then `R` is an SDT ring. -/
theorem isSDTRing_quotient_span_X_pow_imp_base {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (h : Ring.IsSDTRing
      (Polynomial R ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set (Polynomial R)))) :
    Ring.IsSDTRing R :=
  Matrix.isSDTRing_upperToeplitzSubring_imp_base
    ((RingEquiv.isSDTRing_iff (Matrix.upperToeplitzQuotientEquiv n R)).mpr h)

/-- Over any tripotent-central ring `R` and any `[NeZero n]`, `R` is an SDT ring if and only if
the truncated polynomial ring `Polynomial R ⧸ TwoSidedIdeal.span {Polynomial.X ^ n}` is an SDT
ring. -/
theorem isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral {R : Type*} [Ring R]
    [Ring.IsTripotentCentral R] {n : ℕ} [NeZero n] :
    Ring.IsSDTRing R ↔
      Ring.IsSDTRing
        (Polynomial R ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set (Polynomial R))) :=
  Matrix.isSDTRing_upperToeplitzSubring_iff_of_isTripotentCentral.trans
    (RingEquiv.isSDTRing_iff (Matrix.upperToeplitzQuotientEquiv n R))

/-- Necessity of `[NeZero n]` in
`Polynomial.isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral`: `ℤ` is commutative (hence
tripotent-central) and not an SDT ring, whereas `ℤ[X] ⧸ TwoSidedIdeal.span {X ^ 0}` is
subsingleton and therefore an SDT ring. -/
theorem isSDTRing_quotient_span_X_pow_zero_int_counterexample :
    ¬ Ring.IsSDTRing ℤ ∧
      Ring.IsSDTRing
        (Polynomial ℤ ⧸ TwoSidedIdeal.span ({Polynomial.X ^ 0} : Set (Polynomial ℤ))) := by
  have hsub : Subsingleton
      (Polynomial ℤ ⧸ TwoSidedIdeal.span ({Polynomial.X ^ 0} : Set (Polynomial ℤ))) :=
    subsingleton_quotient_span_X_pow_zero ℤ
  exact ⟨Int.not_isSDTRing, inferInstance⟩

end Polynomial

/-! ### 6. Concrete Intended-Domain Non-Vacuity and Separation Witnesses -/

namespace ZMod

/-- In `ZMod 9`, the only tripotent elements are the trivial tripotents `0`, `1`, and `-1`. -/
theorem eq_zero_or_one_or_neg_one_of_isTripotentElem_nine {e : ZMod 9} (he : IsTripotentElem e) :
    e = 0 ∨ e = 1 ∨ e = -1 := by
  rw [isTripotentElem_iff] at he
  revert e he
  decide

/-- Reduction modulo `3` annihilates `Ring.jacobson (ZMod 9)`. -/
theorem castHom_nine_three_eq_zero_of_mem_jacobson {x : ZMod 9}
    (hx : x ∈ Ring.jacobson (ZMod 9)) :
    ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) x = 0 := by
  have hnt : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have hnu : ¬ IsUnit x :=
    Ring.not_isUnit_of_mem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson hx)
  have hdec : ∀ y : ZMod 9, ¬ IsUnit y → ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) y = 0 := by
    decide
  exact hdec x hnu

private lemma mem_jacobson_nine_of_val_cast_sub (x : ZMod 9) :
    (((ZMod.cast x : ZMod 3).val : ℕ) : ZMod 9) - x ∈ Ring.jacobson (ZMod 9) := by
  have h6 : (6 : ZMod 9) ∈ Ring.jacobson (ZMod 9) := by
    rw [show (6 : ZMod 9) = 3 + 3 by decide]
    exact (Ring.jacobson (ZMod 9)).add_mem three_mem_jacobson_nine three_mem_jacobson_nine
  have hcases : ∀ y : ZMod 9,
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 0 ∨
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 3 ∨
      (((ZMod.cast y : ZMod 3).val : ℕ) : ZMod 9) - y = 6 := by decide
  rcases hcases x with h0 | h3 | h6'
  · rw [h0]
    exact (Ring.jacobson (ZMod 9)).zero_mem
  · rw [h3]
    exact three_mem_jacobson_nine
  · rw [h6']
    exact h6

/-- Explicit ring isomorphism `(ZMod 9 ⧸ Ring.jacobson (ZMod 9)) ≃+* ZMod 3` induced by reduction
modulo `3`. -/
noncomputable def quotientJacobsonNineEquiv :
    (ZMod 9 ⧸ Ring.jacobson (ZMod 9)) ≃+* ZMod 3 :=
  { Ideal.Quotient.lift (Ring.jacobson (ZMod 9))
      (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      fun _ hx ↦ castHom_nine_three_eq_zero_of_mem_jacobson hx with
    invFun := fun z ↦ Ideal.Quotient.mk (Ring.jacobson (ZMod 9)) (z.val : ZMod 9)
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq.mpr (mem_jacobson_nine_of_val_cast_sub x)
    right_inv := fun z ↦ by
      change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (z.val : ZMod 9) = z
      rw [map_natCast, ZMod.natCast_zmod_val] }

/-- Definitional `Ideal.Quotient.lift` formula for `ZMod.quotientJacobsonNineEquiv`. -/
theorem quotientJacobsonNineEquiv_def :
    quotientJacobsonNineEquiv.toRingHom =
      Ideal.Quotient.lift (Ring.jacobson (ZMod 9))
        (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
        (fun _ hx ↦ castHom_nine_three_eq_zero_of_mem_jacobson hx) :=
  rfl

/-- `ZMod.quotientJacobsonNineEquiv` sends the residue class of `x : ZMod 9` to `ZMod.cast x`. -/
@[simp, grind =]
theorem quotientJacobsonNineEquiv_mk (x : ZMod 9) :
    quotientJacobsonNineEquiv (Ideal.Quotient.mk (Ring.jacobson (ZMod 9)) x) = ZMod.cast x :=
  rfl

/-- `ZMod.quotientJacobsonNineEquiv.symm` lifts `z : ZMod 3` to the class of `(z.val : ZMod 9)`. -/
@[simp, grind =]
theorem quotientJacobsonNineEquiv_symm_apply (z : ZMod 3) :
    quotientJacobsonNineEquiv.symm z =
      Ideal.Quotient.mk (Ring.jacobson (ZMod 9)) (z.val : ZMod 9) :=
  rfl

end ZMod

namespace PowerSeries

/-- `PowerSeries (ZMod 6)` is a nontrivial non-local SDT ring. -/
theorem isSDTRing_zmod_six : Ring.IsSDTRing (PowerSeries (ZMod 6)) :=
  isSDTRing_iff_of_isTripotentCentral.mp ZMod.isSDTRing_six

/-- `PowerSeries (ZMod 6)` is an SDT ring that is not an SDI ring. -/
theorem not_isSDIRing_zmod_six : ¬ Ring.IsSDIRing (PowerSeries (ZMod 6)) := fun h ↦
  ZMod.not_isSDIRing_six <|
    isSDIRing_of_surjective_of_isLocalHom
      (fun r : ZMod 6 ↦ ⟨PowerSeries.C r, PowerSeries.constantCoeff_C r⟩)
      isLocalHom_constantCoeff_aux h

end PowerSeries

namespace Polynomial

/-- The truncated polynomial ring `(ZMod 9)[X] ⧸ TwoSidedIdeal.span {X ^ 3}` is an SDT ring. -/
theorem isSDTRing_quotient_span_X_cube_zmod_nine :
    Ring.IsSDTRing
      (Polynomial (ZMod 9) ⧸
        TwoSidedIdeal.span ({Polynomial.X ^ 3} : Set (Polynomial (ZMod 9)))) :=
  isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral.mp ZMod.isSDTRing_nine

end Polynomial

namespace TrivSqZeroExt

/-- The trivial square-zero extension `TrivSqZeroExt (ZMod 4) (ZMod 4)` is an SDT ring. -/
theorem isSDTRing_zmod_four_zmod_four :
    Ring.IsSDTRing (TrivSqZeroExt (ZMod 4) (ZMod 4)) :=
  isSDTRing_self_iff_of_isTripotentCentral.mp ZMod.isSDTRing_four

/-- For every `(ZMod 9, ZMod 9)`-bimodule `V`, `TrivSqZeroExt (ZMod 9) V` is an SDT ring
(instantiating the `ZMod 3` radical-quotient branch of
`TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv` on `ZMod 9`). -/
theorem isSDTRing_zmod_nine_module {V : Type*} [AddCommGroup V] [Module (ZMod 9) V]
    [Module (ZMod 9)ᵐᵒᵖ V] [SMulCommClass (ZMod 9) (ZMod 9)ᵐᵒᵖ V] :
    Ring.IsSDTRing (TrivSqZeroExt (ZMod 9) V) :=
  have hnt : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  (isSDTRing_iff_quotient_jacobson_equiv
    fun _ he ↦ ZMod.eq_zero_or_one_or_neg_one_of_isTripotentElem_nine he).mpr
    (Or.inr ⟨ZMod.quotientJacobsonNineEquiv⟩)

/-- `TrivSqZeroExt (ZMod 9) (ZMod 9)` is an SDT ring that is not an SDI ring (hence not uniquely
clean). -/
theorem not_isSDIRing_zmod_nine_self :
    ¬ Ring.IsSDIRing (TrivSqZeroExt (ZMod 9) (ZMod 9)) :=
  fun h ↦ ZMod.not_isSDIRing_nine (isSDIRing_imp_base h)

end TrivSqZeroExt

end Papers.arxiv_2501_14632
