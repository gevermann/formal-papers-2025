/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2502_07320.LinearStrand

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.RingTheory.StanleyReisner.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Fröberg's Theorem for Chordal Graphs

This module formalizes Fröberg's theorem: for any finite chordal graph `G` and any field `k`,
the edge ring `k[V] / I(Gᶜ)` has Castelnuovo–Mumford regularity at most `1` (equivalently,
a `2`-linear minimal graded free resolution), proved from first principles under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_07320.polyReg_coordVarIdeal_le_zero`: coordinate variable ideals have
  quotient regularity at most `0`.
* `Papers.arxiv_2502_07320.froberg_polyReg_le_one`: Fröberg's theorem, bounding
  `TauCeti.polyReg (edgeRingQuotientObj k Gᶜ) ≤ 1` whenever `G` is chordal.

## Source correspondence

Corresponds to the citation of Fröberg's theorem in `main.tex`
(`arXiv:2502.07320`, Section 1), justifying the linear-resolution step for `S / I(Gᶜ)`.
-/

public section

namespace Papers.arxiv_2502_07320

universe u

section RegularityHelpers

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem polyReg_quotientIdealObj_congr {V : Type u} [Finite V] {k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (hIJ : I = J) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V k J hJ) := by
  subst hIJ
  rfl

private theorem polyReg_quotientIdealObj_bot {V : Type u} [Finite V] (k : Type u) [Field k]
    (hbot : (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k ⊥ hbot) = ((0 : ℤ) : WithBot ℤ) := by
  let g := (TauCeti.idealShortComplex (V := V) (k := k) ⊥ hbot).g
  have hinj : Function.Injective g.hom :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ (⊥ : Ideal (MvPolynomial V k)))
  have hsurj : Function.Surjective g.hom :=
    Submodule.mkQ_surjective (⊥ : Ideal (MvPolynomial V k))
  have : CategoryTheory.IsIso g :=
    (TauCeti.GradedModuleCat.isIso_iff_bijective g).mpr ⟨hinj, hsurj⟩
  have hreg := TauCeti.polyReg_of_iso (V := V) (k := k) (CategoryTheory.asIso g)
  rw [TauCeti.polyReg_regular] at hreg
  exact hreg.symm

private theorem X_mem_coordVarIdeal_iff {V : Type u} (k : Type u) [Field k] {S : Set V} {v : V} :
    MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal k S ↔ v ∈ S := by
  classical
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · have hsupp : Finsupp.single v 1 ∈ (MvPolynomial.X v : MvPolynomial V k).support := by
      rw [MvPolynomial.mem_support_iff]
      change (MvPolynomial.monomial (Finsupp.single v 1) (1 : k)).coeff (Finsupp.single v 1) ≠ 0
      rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      exact one_ne_zero
    obtain ⟨t, ht, ht0⟩ := (MvPolynomial.mem_coordVarIdeal_iff k).mp h (Finsupp.single v 1) hsupp
    have htv : t = v := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at ht0
      exact ht0 rfl
    exact htv ▸ ht
  · rw [MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span (Set.mem_image_of_mem _ hv)

private theorem coordVarIdeal_singleton_eq_span {V : Type u} (k : Type u) [Field k] (v : V) :
    MvPolynomial.coordVarIdeal k ({v} : Set V) = Ideal.span {MvPolynomial.X v} := by
  rw [MvPolynomial.coordVarIdeal_def, Set.image_singleton]

private theorem polyReg_coordVarIdeal_finset_le_zero {V : Type u} [Finite V] (k : Type u)
    [Field k] (T : Finset V) :
    TauCeti.polyReg
      (TauCeti.quotientIdealObj V k (MvPolynomial.coordVarIdeal k (T : Set V))
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_coordVarIdeal k (T : Set V)))) ≤
      ((0 : ℤ) : WithBot ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have hemp : MvPolynomial.coordVarIdeal k ((∅ : Finset V) : Set V) = ⊥ := by
        simp
      have hbot : (⊥ : Ideal (MvPolynomial V k)).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
        TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k MvPolynomial.isMonomialIdeal_bot
      rw [polyReg_quotientIdealObj_congr _ hbot hemp, polyReg_quotientIdealObj_bot]
  | insert v T hv ih =>
      let I : Ideal (MvPolynomial V k) := MvPolynomial.coordVarIdeal k (T : Set V)
      have hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
        TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_coordVarIdeal k (T : Set V))
      let hu := TauCeti.X_mem_mvPolynomialGrade_one V k v
      let S := TauCeti.colonShortComplex hu hI
      have : Module.Finite (MvPolynomial V k) S.X₁ :=
        inferInstanceAs (Module.Finite (MvPolynomial V k)
          (MvPolynomial V k ⧸ I.colon {MvPolynomial.X v}))
      have hcolon_eq : I.colon {MvPolynomial.X v} = I := by
        refine le_antisymm (fun f hf ↦ ?_) (fun f hf ↦ ?_)
        · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
          have hprime : I.IsPrime := MvPolynomial.isPrime_coordVarIdeal k (T : Set V)
          refine (hprime.mem_or_mem hf).resolve_right fun hX ↦ hv ?_
          exact (X_mem_coordVarIdeal_iff k).mp hX
        · rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact Ideal.mul_mem_right (MvPolynomial.X v) I hf
      have hX₁ : TauCeti.polyReg S.X₁ ≤ ((1 : ℤ) : WithBot ℤ) := by
        change TauCeti.polyReg
          ((TauCeti.quotientIdealObj V k (I.colon {MvPolynomial.X v}) _).shiftObj 1) ≤
          ((1 : ℤ) : WithBot ℤ)
        rw [TauCeti.polyReg_shiftObj, polyReg_quotientIdealObj_congr _ hI hcolon_eq]
        cases h0 : TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) with
        | bot => simp
        | coe a =>
            rw [h0, WithBot.coe_le_coe] at ih
            rw [← WithBot.coe_add, WithBot.coe_le_coe]
            omega
      have hX₁_sub :
          TauCeti.polyReg S.X₁ + ((-1 : ℤ) : WithBot ℤ) ≤ ((0 : ℤ) : WithBot ℤ) := by
        cases h1 : TauCeti.polyReg S.X₁ with
        | bot => simp
        | coe a =>
            rw [h1, WithBot.coe_le_coe] at hX₁
            rw [← WithBot.coe_add, WithBot.coe_le_coe]
            omega
      have hsup_eq : MvPolynomial.coordVarIdeal k ((insert v T : Finset V) : Set V) =
          I ⊔ Ideal.span {MvPolynomial.X v} := by
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, MvPolynomial.coordVarIdeal_union,
          coordVarIdeal_singleton_eq_span]
      have hX₃ : TauCeti.polyReg S.X₃ ≤ ((0 : ℤ) : WithBot ℤ) :=
        (TauCeti.polyReg_X₃_le (TauCeti.colonShortComplex_shortExact hu hI)).trans
          (max_le hX₁_sub ih)
      rw [polyReg_quotientIdealObj_congr _ _ hsup_eq]
      exact hX₃

/-- Any coordinate variable ideal `coordVarIdeal k T` has quotient regularity at most `0`. -/
theorem polyReg_coordVarIdeal_le_zero {V : Type u} [Finite V] (k : Type u) [Field k] (T : Set V) :
    TauCeti.polyReg
      (TauCeti.quotientIdealObj V k (MvPolynomial.coordVarIdeal k T)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_coordVarIdeal k T))) ≤ ((0 : ℤ) : WithBot ℤ) := by
  have heq : MvPolynomial.coordVarIdeal k T =
      MvPolynomial.coordVarIdeal k (T.toFinite.toFinset : Set V) := by
    rw [T.toFinite.coe_toFinset]
  rw [polyReg_quotientIdealObj_congr _ _ heq]
  exact polyReg_coordVarIdeal_finset_le_zero k T.toFinite.toFinset

end RegularityHelpers

section FrobergTheorem

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private def edgeRestrict {V : Type u} (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ H.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2.2⟩

private theorem edgeRestrict_empty {V : Type u} (H : SimpleGraph V) :
    edgeRestrict H ∅ = ⊥ := by
  ext u v
  simp [edgeRestrict]

private theorem edgeRestrict_univ {V : Type u} [Fintype V] (H : SimpleGraph V) :
    edgeRestrict H Finset.univ = H := by
  ext u v
  simp [edgeRestrict]

private theorem edgeRestrict_mono {V : Type u} (H : SimpleGraph V) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) : edgeRestrict H S₁ ≤ edgeRestrict H S₂ :=
  fun _ _ h ↦ ⟨hS h.1, hS h.2.1, h.2.2⟩

private theorem isMonomialIdeal_edgeRestrict_sup_coordVarIdeal {V : Type u} (k : Type u)
    [Field k] (H : SimpleGraph V) (S T : Finset V) :
    MvPolynomial.IsMonomialIdeal
      ((edgeRestrict H S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)) := by
  have hedge : MvPolynomial.IsMonomialIdeal ((edgeRestrict H S).edgeIdeal k) := by
    rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k _
  exact hedge.sup (MvPolynomial.isMonomialIdeal_coordVarIdeal k (T : Set V))

private theorem isHomogeneous_edgeRestrict_sup_coordVarIdeal {V : Type u} (k : Type u)
    [Field k] (H : SimpleGraph V) (S T : Finset V) :
    ((edgeRestrict H S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)).IsHomogeneous
      (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_edgeRestrict_sup_coordVarIdeal k H S T)

private theorem edgeRestrict_sup_span_X {V : Type u} [DecidableEq V] (k : Type u) [Field k]
    (H : SimpleGraph V) (S T : Finset V) (v : V) :
    ((edgeRestrict H S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)) ⊔
        Ideal.span {MvPolynomial.X v} =
      (edgeRestrict H (S.erase v)).edgeIdeal k ⊔
        MvPolynomial.coordVarIdeal k ((insert v T : Finset V) : Set V) := by
  have hT : MvPolynomial.coordVarIdeal k (T : Set V) ⊔ Ideal.span {MvPolynomial.X v} =
      MvPolynomial.coordVarIdeal k ((insert v T : Finset V) : Set V) := by
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, MvPolynomial.coordVarIdeal_union,
      coordVarIdeal_singleton_eq_span]
  rw [sup_assoc, hT]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hadj, rfl⟩
    by_cases hav : a = v
    · subst hav
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        ((X_mem_coordVarIdeal_iff k).mpr (Finset.mem_insert_self a T)))
    · by_cases hbv : b = v
      · subst hbv
        exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _
          ((X_mem_coordVarIdeal_iff k).mpr (Finset.mem_insert_self b T)))
      · refine Ideal.mem_sup_left (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k ?_)
        exact ⟨Finset.mem_erase.mpr ⟨hav, hadj.1⟩, Finset.mem_erase.mpr ⟨hbv, hadj.2.1⟩,
          hadj.2.2⟩
  · exact le_sup_of_le_left (SimpleGraph.edgeIdeal_mono k (edgeRestrict_mono H
      (Finset.erase_subset v S)))

private theorem edgeRestrict_colon_X {V : Type u} (k : Type u) [Field k]
    {G : SimpleGraph V} {S T : Finset V} (hdisj : Disjoint S T) {v : ↥(S : Set V)}
    (hv_simp : (G.induce (S : Set V)).IsSimplicial v) :
    ((edgeRestrict Gᶜ S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)).colon
        {MvPolynomial.X v.1} =
      MvPolynomial.coordVarIdeal k ((T : Set V) ∪ {u : V | u ∈ S ∧ Gᶜ.Adj v.1 u}) := by
  classical
  let I := (edgeRestrict Gᶜ S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)
  let N' : Set V := {u : V | u ∈ S ∧ Gᶜ.Adj v.1 u}
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    rw [MvPolynomial.mem_coordVarIdeal_iff]
    intro μ hμ
    have hμ_supp : μ + Finsupp.single v.1 1 ∈ (f * MvPolynomial.X v.1).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
      exact MvPolynomial.mem_support_iff.mp hμ
    have hI_mon : MvPolynomial.IsMonomialIdeal I :=
      isMonomialIdeal_edgeRestrict_sup_coordVarIdeal k Gᶜ S T
    have hmon_mem : MvPolynomial.monomial (μ + Finsupp.single v.1 1) (1 : k) ∈ I :=
      hI_mon.mem_iff.mp hf _ hμ_supp
    have hedge_mon : MvPolynomial.IsMonomialIdeal ((edgeRestrict Gᶜ S).edgeIdeal k) := by
      rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
      exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k _
    have hsupp_m : μ + Finsupp.single v.1 1 ∈
        (MvPolynomial.monomial (μ + Finsupp.single v.1 1) (1 : k)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact one_ne_zero
    rcases (hedge_mon.monomial_mem_sup_iff
        (MvPolynomial.isMonomialIdeal_coordVarIdeal k (T : Set V))).mp hmon_mem with hE | hT
    · have hnotind := SimpleGraph.mem_edgeIdeal_iff.mp hE _ hsupp_m
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnotind
      push Not at hnotind
      obtain ⟨a, ha, b, hb, hab, hadj⟩ := hnotind
      have ha_mem : a ∈ (μ + Finsupp.single v.1 1).support := ha
      have hb_mem : b ∈ (μ + Finsupp.single v.1 1).support := hb
      have hμ_of_ne : ∀ x, x ∈ (μ + Finsupp.single v.1 1).support → x ≠ v.1 → μ x ≠ 0 := by
        intro x hx hxv
        have hsum := Finsupp.mem_support_iff.mp hx
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hxv, add_zero] at hsum
      by_cases hav : a = v.1
      · have hbv : b ≠ v.1 := hav ▸ hab.symm
        exact ⟨b, Or.inr ⟨hadj.2.1, hav ▸ hadj.2.2⟩, hμ_of_ne b hb_mem hbv⟩
      · by_cases hbv : b = v.1
        · exact ⟨a, Or.inr ⟨hadj.1, (hbv ▸ hadj.2.2).symm⟩, hμ_of_ne a ha_mem hav⟩
        · have hnot_both : ¬ (G.Adj v.1 a ∧ G.Adj v.1 b) := fun ⟨hva, hvb⟩ ↦ by
            have hadj_ind : (G.induce (S : Set V)).Adj ⟨a, hadj.1⟩ ⟨b, hadj.2.1⟩ :=
              SimpleGraph.isSimplicial_iff.mp hv_simp hva hvb (Subtype.coe_ne_coe.mp hab)
            exact hadj.2.2.2 hadj_ind
          by_cases hca : Gᶜ.Adj v.1 a
          · exact ⟨a, Or.inr ⟨hadj.1, hca⟩, hμ_of_ne a ha_mem hav⟩
          · have hcb : Gᶜ.Adj v.1 b := by
              rw [SimpleGraph.compl_adj] at hca ⊢
              refine ⟨Ne.symm hbv, fun hvb ↦ hnot_both ⟨?_, hvb⟩⟩
              by_contra hnva
              exact hca ⟨Ne.symm hav, hnva⟩
            exact ⟨b, Or.inr ⟨hadj.2.1, hcb⟩, hμ_of_ne b hb_mem hbv⟩
    · obtain ⟨t, ht, ht0⟩ := (MvPolynomial.mem_coordVarIdeal_iff k).mp hT _ hsupp_m
      have htv : t ≠ v.1 := fun heq ↦
        Finset.disjoint_left.mp hdisj v.2 (heq ▸ Finset.mem_coe.mp ht)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne htv, add_zero] at ht0
      exact ⟨t, Or.inl ht, ht0⟩
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    rcases hu with huT | huN
    · exact Ideal.mul_mem_right (MvPolynomial.X v.1) I
        (Ideal.mem_sup_right ((X_mem_coordVarIdeal_iff k).mpr huT))
    · refine Ideal.mem_sup_left (SimpleGraph.mul_X_mem_edgeIdeal_of_adj k ?_)
      exact ⟨huN.1, v.2, huN.2.symm⟩

private theorem froberg_aux {V : Type u} [Finite V] (k : Type u) [Field k]
    {G : SimpleGraph V} (hch : G.IsChordal) :
    ∀ (n : ℕ) (S T : Finset V), S.card = n → Disjoint S T →
      TauCeti.polyReg (TauCeti.quotientIdealObj V k
        ((edgeRestrict Gᶜ S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V))
        (isHomogeneous_edgeRestrict_sup_coordVarIdeal k Gᶜ S T)) ≤ ((1 : ℤ) : WithBot ℤ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S T hn hdisj
    classical
    by_cases hS : S = ∅
    · subst hS
      have hid : (edgeRestrict Gᶜ (∅ : Finset V)).edgeIdeal k ⊔
          MvPolynomial.coordVarIdeal k (T : Set V) =
          MvPolynomial.coordVarIdeal k (T : Set V) := by
        rw [edgeRestrict_empty, SimpleGraph.edgeIdeal_bot, bot_sup_eq]
      rw [polyReg_quotientIdealObj_congr _
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_coordVarIdeal k (T : Set V))) hid]
      exact (polyReg_coordVarIdeal_le_zero k (T : Set V)).trans
        (WithBot.coe_le_coe.mpr zero_le_one)
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have : Nonempty ↥(S : Set V) := (Finset.coe_nonempty.mpr hSne).to_subtype
      obtain ⟨v, hv_simp⟩ := (hch.induce (S : Set V)).exists_isSimplicial
      let I := (edgeRestrict Gᶜ S).edgeIdeal k ⊔ MvPolynomial.coordVarIdeal k (T : Set V)
      have hI := isHomogeneous_edgeRestrict_sup_coordVarIdeal k Gᶜ S T
      let hu := TauCeti.X_mem_mvPolynomialGrade_one V k v.1
      have hI_colon :
          (I.colon {MvPolynomial.X v.1}).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
        hI.colon_singleton ⟨1, hu⟩
      have hI_sup : (I ⊔ Ideal.span {MvPolynomial.X v.1}).IsHomogeneous
          (TauCeti.mvPolynomialGrade V k) :=
        hI.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hu⟩))
      have hle := TauCeti.polyReg_quotientIdealObj_le_colon_sup hu hI
      have hcolon_reg : TauCeti.polyReg
          (TauCeti.quotientIdealObj V k (I.colon {MvPolynomial.X v.1}) hI_colon) +
          ((1 : ℤ) : WithBot ℤ) ≤ ((1 : ℤ) : WithBot ℤ) := by
        have hceq := edgeRestrict_colon_X k hdisj hv_simp
        rw [polyReg_quotientIdealObj_congr hI_colon
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
            (MvPolynomial.isMonomialIdeal_coordVarIdeal k _)) hceq]
        let Nset : Set V := (T : Set V) ∪ {u : V | u ∈ S ∧ Gᶜ.Adj v.1 u}
        have h0 := polyReg_coordVarIdeal_le_zero k Nset
        cases hval : TauCeti.polyReg (TauCeti.quotientIdealObj V k
            (MvPolynomial.coordVarIdeal k Nset) _) with
        | bot => simp
        | coe a =>
            rw [hval, WithBot.coe_le_coe] at h0
            rw [← WithBot.coe_add, WithBot.coe_le_coe]
            omega
      have hsup_reg : TauCeti.polyReg
          (TauCeti.quotientIdealObj V k (I ⊔ Ideal.span {MvPolynomial.X v.1}) hI_sup) ≤
          ((1 : ℤ) : WithBot ℤ) := by
        have hseq := edgeRestrict_sup_span_X k Gᶜ S T v.1
        rw [polyReg_quotientIdealObj_congr hI_sup
          (isHomogeneous_edgeRestrict_sup_coordVarIdeal k Gᶜ (S.erase v.1) (insert v.1 T)) hseq]
        have hcard : (S.erase v.1).card < n := hn ▸ Finset.card_erase_lt_of_mem v.2
        have hdisj' : Disjoint (S.erase v.1) (insert v.1 T) := by
          rw [Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase v.1 S, hdisj.mono_left (Finset.erase_subset v.1 S)⟩
        exact ih (S.erase v.1).card hcard (S.erase v.1) (insert v.1 T) rfl hdisj'
      exact hle.trans (max_le hcolon_reg hsup_reg)

/-- **Fröberg's theorem**: for any finite chordal simple graph `G` and any field `k`, the
edge ring `k[V] / I(Gᶜ)` has Castelnuovo–Mumford regularity at most `1`. -/
theorem froberg_polyReg_le_one {V : Type u} [Finite V] (k : Type u) [Field k]
    {G : SimpleGraph V} (hch : G.IsChordal) :
    TauCeti.polyReg (edgeRingQuotientObj k Gᶜ) ≤ ((1 : ℤ) : WithBot ℤ) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hmain := froberg_aux k hch (Finset.univ : Finset V).card Finset.univ ∅ rfl
    (Finset.disjoint_empty_right _)
  have hid : Gᶜ.edgeIdeal k = (edgeRestrict Gᶜ Finset.univ).edgeIdeal k ⊔
      MvPolynomial.coordVarIdeal k ((∅ : Finset V) : Set V) := by
    rw [edgeRestrict_univ, Finset.coe_empty, MvPolynomial.coordVarIdeal_empty, sup_bot_eq]
  have hiso := TauCeti.polyReg_of_iso (V := V) (k := k)
    (CategoryTheory.eqToIso (edgeRingQuotientObj_def k Gᶜ))
  rw [hiso]
  exact (polyReg_quotientIdealObj_congr (isHomogeneous_edgeIdeal k Gᶜ)
    (isHomogeneous_edgeRestrict_sup_coordVarIdeal k Gᶜ Finset.univ ∅) hid).trans_le hmain

end FrobergTheorem

end Papers.arxiv_2502_07320
