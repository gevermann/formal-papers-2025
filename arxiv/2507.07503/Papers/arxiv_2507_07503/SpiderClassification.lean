module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.SpiderClassification
public import Papers.arxiv_2507_07503.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

/-!
# Section 4: Multi-Spider Uniqueness, Spider Classification, and Root-Extension Converse

This module formalizes the Section 4 classification theorems (`main.tex` lines 1396–1450) of
Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`) unconditionally under standard Lean
axioms on top of `PaperLib.GroupTheory.GeometricGroupTheory.{SpiderDecomposition,
SpiderClassification}` (`Quiver.AlmostIsomorphic`, `Quiver.AlmostIsomorphicUnfoldingTrees`,
`Quiver.DisjointUnionQuiver`, `Quiver.MultiSpiderGraph`, and `Quiver.SpiderGraph`):

1. **Spider-component non-redundancy and `n = 1` reduction
   (`isNonRedundant_complRoot_of_isNonRedundant`, `isNonRedundant_disjointUnion_of_multiSpider`,
   `exists_multiSpider_one_of_almostIsomorphic_cocompact`)**: proves that any rooted non-redundant
   multi-component spider product of finite source-free sink-free connected components whose
   unfolding tree is almost isomorphic to a cocompact unfolding tree must have `n = 1`.
2. **Repaired Section 4 spider criterion (`spiderGraph_almostIsomorphic_cocompact_iff` and
   `spiderGraph_almostIsomorphic_cocompact_iff_of_isStronglyConnected`)**: replaces the incomplete
   `∃ v_p` Step 4 search (`main.tex` lines 1447–1449) with `spiderGraph_hasActualLabelling_iff`
   over `x_R : CoarsestLabel cls` and `γ : Fin m' → G` combined with `Quiver.GraphMonoid` equality,
   covering the full robustly rooted domain of `main.tex` line 1398 (both strongly connected graphs
   and focal-cycle complements).
3. **Root-extension converse (`actualLabelling_of_preActualLabelling_of_subset_targets`)**: proves
   the valid converse direction of `main.tex` line 1434.

## Source correspondence
Section 4 (`main.tex` lines 1396–1450) of Roman Gorazd, *Cocompact unfolding trees*
(`arXiv:2507.07503`), proved unconditionally via
`Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff` and
`Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff`.

## Formalization notes
1. `main.tex` lines 1403–1428 omit source-freeness (`Quiver.IsSourceFree`) and nonemptiness of
   `Quiver.Star R` (`srcRooted_refutes_algorithm1`, `edgelessUnit_refutes_rootOut` in
   `LabellingRefinement`).
2. `main.tex` lines 1434, 1436, and 1447–1449 contain false completeness/necessity claims for the
   root-target inclusion and Step 4 search (`Section4Counterexamples`), while
   `spiderGraph_almostIsomorphic_cocompact_iff` provides the repaired Step 4 characterization.
-/

public section

namespace Papers.arxiv_2507_07503

universe u u' v v' w

/-! ### 1. Non-Redundancy of Non-Root Complements and Disjoint Unions -/

section NonRedundancyAndShrink

private noncomputable def complRootRestrictNecRel {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (rel : Quiver.NonEdgeCollapsingRel (Quiver.ComplSubquiver ({R} : Set V))) :
    Quiver.NonEdgeCollapsingRel V := by
  classical
  let C := Quiver.ComplSubquiver ({R} : Set V)
  let eqvStar (u : V) (hu : u ∉ ({R} : Set V)) : Quiver.Star u ≃ Quiver.Star (⟨u, hu⟩ : C) :=
    (Equiv.ofBijective _ (complRoot_incl_star_bijective hNoIn ⟨u, hu⟩)).symm
  let rSet : Setoid V :=
    { r a b := (a = R ∧ b = R) ∨
        ∃ (ha : a ∉ ({R} : Set V)) (hb : b ∉ ({R} : Set V)),
          rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩
      iseqv :=
        { refl a := if ha : a = R then .inl ⟨ha, ha⟩ else
            .inr ⟨ha, ha, rel.vertSetoid.iseqv.refl _⟩
          symm := fun
            | .inl ⟨ha, hb⟩ => .inl ⟨hb, ha⟩
            | .inr ⟨ha, hb, hab⟩ => .inr ⟨hb, ha, rel.vertSetoid.iseqv.symm hab⟩
          trans := fun
            | .inl ⟨ha, _⟩, .inl ⟨_, hc⟩ => .inl ⟨ha, hc⟩
            | .inl ⟨_, hb⟩, .inr ⟨hb', _, _⟩ => (hb' (Set.mem_singleton_iff.mpr hb)).elim
            | .inr ⟨_, hb, _⟩, .inl ⟨hb', _⟩ => (hb (Set.mem_singleton_iff.mpr hb')).elim
            | .inr ⟨ha, _, hab⟩, .inr ⟨_, hc, hbc⟩ =>
              .inr ⟨ha, hc, rel.vertSetoid.iseqv.trans hab hbc⟩ } }
  have habR {a b : V} (h : rSet.r a b) (ha : a = R) : b = R := by
    rcases h with ⟨_, hb⟩ | ⟨ha', _, _⟩
    · exact hb
    · exact (ha' (Set.mem_singleton_iff.mpr ha)).elim
  have habC {a b : V} (h : rSet.r a b) (ha : a ∉ ({R} : Set V)) :
      ∃ hb : b ∉ ({R} : Set V), rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩ := by
    rcases h with ⟨ha', _⟩ | ⟨_, hb, hr⟩
    · exact (ha (Set.mem_singleton_iff.mpr ha')).elim
    · exact ⟨hb, hr⟩
  exact
    { vertSetoid := rSet
      starEquiv := fun {a b} h ↦
        if ha : a = R then Equiv.cast (congrArg Quiver.Star (ha.trans (habR h ha).symm))
        else
          let h' := habC h (Set.mem_singleton_iff.not.mpr ha)
          ((eqvStar a (Set.mem_singleton_iff.not.mpr ha)).trans (rel.starEquiv h'.2)).trans
            (eqvStar b h'.1).symm
      starEquiv_refl := fun a ↦ by
        by_cases ha : a = R
        · simp [ha]
        · have ha' : a ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr ha
          simp only [dite_eq_right ha]
          exact Equiv.ext fun s ↦ by
            dsimp only [Equiv.trans_apply, Equiv.refl_apply]
            rw [rel.starEquiv_refl]
            exact (eqvStar a ha').symm_apply_apply s
      starEquiv_trans := fun {a b c} hab hbc s ↦ by
        by_cases ha : a = R
        · have hb := habR hab ha
          have hc := habR hbc hb
          simp only [ha, hb, ↓reduceDIte, Equiv.cast_apply]
          cases ha; cases hb; cases hc; rfl
        · have ha' : a ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr ha
          have hb' := (habC hab ha').1
          have hb : b ≠ R := Set.mem_singleton_iff.not.mp hb'
          simp only [dite_eq_right ha, dite_eq_right hb, Equiv.trans_apply]
          rw [rel.starEquiv_trans _ _, (eqvStar b hb').apply_symm_apply]
      target_rel := fun {a b} h s ↦ by
        by_cases ha : a = R
        · have hb := habR h ha
          cases ha; cases hb
          simp only [↓reduceDIte, Equiv.cast_apply, cast_eq]
          by_cases hs : s.1 = R
          · exact .inl ⟨hs, hs⟩
          · have hs' : s.1 ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr hs
            exact .inr ⟨hs', hs', rel.vertSetoid.iseqv.refl _⟩
        · have ha' : a ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr ha
          simp only [dite_eq_right ha, Equiv.trans_apply]
          have hs_ne : s.1 ∉ ({R} : Set V) := fun hmem ↦
            (hNoIn a).false (Quiver.homOfEq s.2 rfl (Set.mem_singleton_iff.mp hmem))
          have hca : (eqvStar a ha' s).1 = ⟨s.1, hs_ne⟩ := Subtype.ext <|
            congrArg Sigma.fst ((Equiv.ofBijective _
              (complRoot_incl_star_bijective hNoIn ⟨a, ha'⟩)).apply_symm_apply s)
          have ht := rel.target_rel (habC h ha').2 (eqvStar a ha' s)
          rw [hca] at ht
          exact .inr ⟨hs_ne, (rel.starEquiv (habC h ha').2 (eqvStar a ha' s)).1.2, ht⟩ }

/-- Any quiver `V` that is non-redundant and has no incoming arrows at `R` has non-redundant
non-root complement `Quiver.ComplSubquiver ({R} : Set V)`. -/
theorem isNonRedundant_complRoot_of_isNonRedundant {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hNR : Quiver.IsNonRedundant V) :
    Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)) := fun rel u w h ↦
  Subtype.ext (hNR (complRootRestrictNecRel hNoIn rel) u.1 w.1 (.inr ⟨u.2, w.2, h⟩))

/-- Whenever `Quiver.MultiSpiderGraph G ρ` is non-redundant, the disjoint union
`Quiver.DisjointUnionQuiver G` is also non-redundant. -/
theorem isNonRedundant_disjointUnion_of_multiSpider {n : ℕ} {G : Fin n → Type u}
    [∀ i, Quiver.{v} (G i)] {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (hNR : Quiver.IsNonRedundant (Quiver.MultiSpiderGraph G ρ)) :
    Quiver.IsNonRedundant (Quiver.DisjointUnionQuiver G) :=
  Quiver.IsNonRedundant.ofEquiv (Quiver.MultiSpiderGraph.complRootEquiv G ρ)
    (isNonRedundant_complRoot_of_isNonRedundant
      (fun x ↦ ⟨fun e ↦ by cases x <;> exact PEmpty.elim e⟩) hNR)

/-- Whenever `(V, R)` is finite, rooted, and sink-free with a cocompact unfolding tree and
non-redundant non-root complement `Quiver.ComplSubquiver ({R} : Set V)`, `V` itself is
non-redundant. -/
theorem isNonRedundant_of_complRoot_of_isCocompact {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hNRC : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V))) :
    Quiver.IsNonRedundant V := by
  have hNoIn := isEmpty_hom_root_of_isCocompact hRoot hNS hcoc
  have no_root_equiv : ∀ x : V, x ≠ R →
      IsEmpty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex x) (Quiver.unfoldingRoot x)) := by
    intro x hx; refine ⟨fun ex ↦ ?_⟩
    let rel₀ := Quiver.coarsestNecRel V
    let R₀ := Quiver.NecQuotient.mk rel₀ R
    have hcocQ : IsCocompactRootedTree (Quiver.UnfoldingVertex R₀)
        (isDirectedTree_unfoldingVertex R₀) := by
      rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
      exact (Quiver.unfoldingEquivOfNecQuotient
        rel₀ R).toEquiv.underlyingGraphIso.isCocompact_iff.mp hcoc
    have hNoInQ := isEmpty_hom_root_of_isCocompact
      (Quiver.NecQuotient.isRootedGraph rel₀ hRoot)
      (Quiver.NecQuotient.hasNoSinks rel₀ hNS) hcocQ
    obtain ⟨p⟩ := hRoot x
    cases p with
    | nil => exact hx rfl
    | @cons a _ _ e =>
      have hx_eq : Quiver.NecQuotient.mk rel₀ x = R₀ :=
        (Quiver.NecQuotient.mk_eq_iff rel₀).mpr ⟨ex.symm⟩
      exact (hNoInQ (Quiver.NecQuotient.mk rel₀ a)).false
        (Quiver.homOfEq ((Quiver.NecQuotient.proj rel₀).map e) rfl hx_eq)
  rw [Quiver.isNonRedundant_iff_unfolding_injective]
  intro u w ⟨e⟩
  by_cases hu : u = R <;> by_cases hw : w = R
  · exact hu.trans hw.symm
  · exact ((no_root_equiv w hw).false (hu ▸ e)).elim
  · exact ((no_root_equiv u hu).false (hw ▸ e.symm)).elim
  · let hu' : u ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr hu
    let hw' : w ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr hw
    have eqC := (Quiver.isNonRedundant_iff_unfolding_injective _).mp hNRC
      ⟨u, hu'⟩ ⟨w, hw'⟩
      ⟨((Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) ⟨u, hu'⟩).trans
        e).trans
        (Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) ⟨w, hw'⟩).symm⟩
    exact congrArg Subtype.val eqC

private structure ShrinkVertex (A : Type u) [Fintype A] : Type where
  val : Fin (Fintype.card A)

private instance instDecidableEqShrinkVertex (A : Type u) [Fintype A] :
    DecidableEq (ShrinkVertex A) := fun ⟨a⟩ ⟨b⟩ ↦
  if h : a = b then isTrue (congrArg ShrinkVertex.mk h)
  else isFalse fun eq ↦ h (congrArg ShrinkVertex.val eq)

private instance instFintypeShrinkVertex (A : Type u) [Fintype A] : Fintype (ShrinkVertex A) :=
  Fintype.ofEquiv (Fin (Fintype.card A))
    ⟨ShrinkVertex.mk, ShrinkVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private noncomputable instance instQuiverShrinkVertex (A : Type u) [Quiver.{v} A] [Fintype A]
    [∀ a b : A, Fintype (a ⟶ b)] : Quiver.{0} (ShrinkVertex A) where
  Hom x y := Fin (Fintype.card
    ((Fintype.equivFin A).symm x.val ⟶ (Fintype.equivFin A).symm y.val))

private noncomputable instance instFintypeHomShrinkVertex (A : Type u) [Quiver.{v} A] [Fintype A]
    [∀ a b : A, Fintype (a ⟶ b)] (x y : ShrinkVertex A) : Fintype (x ⟶ y) :=
  (inferInstance : Fintype (Fin _))

private noncomputable def shrinkEquiv (A : Type u) [Quiver.{v} A] [Fintype A]
    [∀ a b : A, Fintype (a ⟶ b)] :
    Quiver.Equiv A (ShrinkVertex A) :=
  let eInv : Quiver.Equiv (ShrinkVertex A) A :=
    { objEquiv :=
        (⟨ShrinkVertex.val, ShrinkVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ :
          ShrinkVertex A ≃ Fin (Fintype.card A)).trans (Fintype.equivFin A).symm
      homEquiv := (Fintype.equivFin _).symm }
  eInv.symm

end NonRedundancyAndShrink

/-! ### 2. Cocompact Spider Reduction Under Standard Lean Axioms -/

section CocompactReduction

private noncomputable def spiderComplRootRootedEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) {m : ℕ} (eS : Fin m ≃ Quiver.Star R) :
    Quiver.RootedEquiv
      (Quiver.SpiderGraph (Quiver.ComplSubquiver ({R} : Set V))
        (fun j ↦ ⟨(eS j).1, fun h ↦
          (hNoIn R).false (Quiver.homOfEq (eS j).2 rfl (Set.mem_singleton_iff.mp h))⟩))
      .root V R := by
  classical
  let C := Quiver.ComplSubquiver ({R} : Set V)
  let γ : Fin m → C := fun j ↦ ⟨(eS j).1, fun h ↦
    (hNoIn R).false (Quiver.homOfEq (eS j).2 rfl (Set.mem_singleton_iff.mp h))⟩
  refine
    { objEquiv :=
        { toFun := fun | .root => R | .inl x => x.1
          invFun := fun v ↦
            if hv : v = R then .root else .inl ⟨v, Set.mem_singleton_iff.not.mpr hv⟩
          left_inv := fun
            | .root => by simp
            | .inl ⟨v, hv⟩ => by simp [Set.mem_singleton_iff.not.mp hv]
          right_inv := fun v ↦ by
            by_cases hv : v = R <;> simp [hv] }
      homEquiv := fun {a b} ↦ ?_
      map_root := rfl }
  rcases a with _ | ⟨x, hx⟩ <;> rcases b with _ | ⟨y, hy⟩
  · exact
      { toFun := PEmpty.elim
        invFun := (hNoIn R).elim
        left_inv := fun f ↦ PEmpty.elim f
        right_inv := (hNoIn R).elim }
  · exact
      { toFun := fun f ↦ Quiver.homOfEq (eS f.down.1).2 rfl
          (congrArg Subtype.val f.down.2)
        invFun := fun f ↦
          let j := eS.symm ⟨y, f⟩
          have hj : γ j = ⟨y, hy⟩ := Subtype.ext (congrArg Sigma.fst (eS.apply_symm_apply _))
          ULift.up ⟨j, hj⟩
        left_inv := fun ⟨⟨j, hj⟩⟩ ↦ by
          apply ULift.ext; apply Subtype.ext
          have hs : (⟨y, Quiver.homOfEq (eS j).2 rfl (congrArg Subtype.val hj)⟩ :
              Quiver.Star R) = eS j :=
            Sigma.ext (congrArg Subtype.val hj).symm
              (Quiver.homOfEq_heq rfl (congrArg Subtype.val hj) (eS j).2)
          dsimp only; rw [hs, eS.symm_apply_apply]
        right_inv := fun f ↦ by
          have h2 := (Sigma.ext_iff.mp (eS.apply_symm_apply ⟨y, f⟩)).2
          exact eq_of_heq ((Quiver.homOfEq_heq rfl _ _).trans h2) }
  · exact
      { toFun := PEmpty.elim
        invFun := (hNoIn x).elim
        left_inv := fun f ↦ PEmpty.elim f
        right_inv := (hNoIn x).elim }
  · exact Equiv.refl _

private def mapSpiderRootEquiv {A : Type u} {B : Type u'} [Quiver.{v} A] [Quiver.{v'} B]
    (e : Quiver.Equiv A B) {m : ℕ} (γ : Fin m → A) :
    Quiver.RootedEquiv (Quiver.SpiderGraph A γ) .root
      (Quiver.SpiderGraph B (fun j ↦ e.objEquiv (γ j))) .root where
  objEquiv :=
    { toFun := fun | .root => .root | .inl x => .inl (e.objEquiv x)
      invFun := fun | .root => .root | .inl y => .inl (e.objEquiv.symm y)
      left_inv := fun | .root => rfl | .inl x => by simp
      right_inv := fun | .root => rfl | .inl y => by simp }
  homEquiv := fun {a b} ↦ by
    rcases a with _ | u <;> rcases b with _ | w
    · exact
        { toFun := PEmpty.elim
          invFun := PEmpty.elim
          left_inv := fun f ↦ PEmpty.elim f
          right_inv := fun f ↦ PEmpty.elim f }
    · exact
        { toFun := fun f ↦ ULift.up ⟨f.down.1, congrArg e.objEquiv f.down.2⟩
          invFun := fun g ↦ ULift.up ⟨g.down.1, e.objEquiv.injective g.down.2⟩
          left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl }
    · exact
        { toFun := PEmpty.elim
          invFun := PEmpty.elim
          left_inv := fun f ↦ PEmpty.elim f
          right_inv := fun f ↦ PEmpty.elim f }
    · exact e.homEquiv
  map_root := rfl

private lemma isCocompactRootedTree_graphRerootReachable {V : Type u} [Quiver.{v} V] {R : V}
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (r : Quiver.UnfoldingVertex R) :
    IsCocompactRootedTree (Quiver.UnfoldingVertex (GraphRerootReachable.root r))
      (isDirectedTree_unfoldingVertex (GraphRerootReachable.root r)) := by
  rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
  have hre : (TauCeti.Quiver.underlyingGraph (TreeReroot (Quiver.UnfoldingVertex R)
      (isDirectedTree_unfoldingVertex R) r)).IsCocompact := by
    rwa [underlyingGraph_treeReroot]
  exact (treeReroot_unfolding_equiv_graphRerootReachable
    r).toEquiv.underlyingGraphIso.isCocompact_iff.mp hre

private lemma almostIsomorphic_treeReroot {V : Type u} [Quiver.{v} V] {R : V}
    (r : Quiver.UnfoldingVertex R) :
    Quiver.AlmostIsomorphicUnfoldingTrees R (GraphRerootReachable.root r) := by
  classical
  let hT := isDirectedTree_unfoldingVertex R
  let U := Quiver.UnfoldingVertex R
  let K₁ : Finset U :=
    (Finset.univ : Finset { q : U // UnfoldingPrefix q r }).image Subtype.val
  have hmemK₁ (q : U) : q ∈ K₁ ↔ UnfoldingPrefix q r := by
    simp only [K₁, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ hwe ▸ hw, fun hq ↦ ⟨q, hq, rfl⟩⟩
  have hpc₁ : Quiver.IsPrefixClosed K₁ := fun {a b} ⟨e⟩ hb ↦
    (hmemK₁ a).mpr (unfoldingPrefix_trans ⟨e.down.arrow.toPath, e.down.eq_cons⟩ ((hmemK₁ b).mp hb))
  let TR := TreeReroot U hT r
  let K₂ : Finset TR := K₁
  have hpc₂ : Quiver.IsPrefixClosed (V := TR) K₂ := fun {a b} ⟨α⟩ hb ↦ by
    rcases treeRerootHomEquiv hT r a b α with ⟨_, he⟩ | ⟨_, he⟩
    · exact (he.false ((nonempty_path_unfolding_iff_prefix b r).mpr ((hmemK₁ b).mp hb)).some).elim
    · exact (hmemK₁ a).mpr ((nonempty_path_unfolding_iff_prefix a r).mp he)
  let eqCompl : Quiver.Equiv
      (Quiver.ComplSubquiver (K₁ : Set U))
      (Quiver.ComplSubquiver (K₂ : Set TR)) :=
    { objEquiv := Equiv.refl _
      homEquiv := fun {a b} ↦
        { toFun := fun e ↦ (treeRerootHomEquiv hT r a.1 b.1).symm
            (Sum.inl ⟨e, ⟨fun p ↦ b.2 (Finset.mem_coe.mpr
              ((hmemK₁ b.1).mpr ((nonempty_path_unfolding_iff_prefix b.1 r).mp ⟨p⟩)))⟩⟩)
          invFun := fun α ↦ match treeRerootHomEquiv hT r a.1 b.1 α with
            | Sum.inl ⟨e, _⟩ => e
            | Sum.inr ⟨_, he⟩ =>
              (a.2 (Finset.mem_coe.mpr ((hmemK₁ a.1).mpr
                ((nonempty_path_unfolding_iff_prefix a.1 r).mp he)))).elim
          left_inv := fun e ↦ by simp
          right_inv := fun α ↦ by
            rcases h : treeRerootHomEquiv hT r a.1 b.1 α with ⟨e, he⟩ | ⟨_, he⟩
            · dsimp only; rw [h]; dsimp only
              exact (treeRerootHomEquiv hT r a.1 b.1).symm_apply_eq.mpr h.symm
            · exact (a.2 (Finset.mem_coe.mpr ((hmemK₁ a.1).mpr
                ((nonempty_path_unfolding_iff_prefix a.1 r).mp he)))).elim } }
  have h1 : Quiver.AlmostIsomorphic U TR := ⟨K₁, K₂, hpc₁, hpc₂, ⟨eqCompl⟩⟩
  have h2 : Quiver.AlmostIsomorphic TR (Quiver.UnfoldingVertex (GraphRerootReachable.root r)) :=
    Quiver.AlmostIsomorphic.ofEquiv (treeReroot_unfolding_equiv_graphRerootReachable r).toEquiv
  exact h1.trans h2

private lemma spiderGraph_of_complRoot_witness {V : Type u} [Quiver.{v} V]
    {Q : Type u'} [Quiver.{v'} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] {R : V} {RQ : Q}
    (hNoInQ : ∀ x : Q, IsEmpty (x ⟶ RQ))
    (hRootQ : Quiver.IsRootedGraph Q RQ)
    (hNSQ : Quiver.HasNoSinks Q)
    (hActQ : HasActualLabelling Q RQ)
    (hSrcC : Quiver.IsSourceFree (Quiver.ComplSubquiver ({RQ} : Set Q)))
    (hWC : Subsingleton (Quiver.WeaklyConnectedComponent (Quiver.ComplSubquiver ({RQ} : Set Q))))
    (hNRC : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({RQ} : Set Q)))
    (hAlmost : Quiver.AlmostIsomorphicUnfoldingTrees R RQ) :
    ∃ (G : Type) (_ : Quiver.{0} G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : ∀ a b : G, Fintype (a ⟶ b)) (m' : ℕ) (γ' : Fin m' → G),
      0 < m' ∧ Nonempty G ∧ Quiver.IsSourceFree G ∧ Quiver.HasNoSinks G ∧
      Subsingleton (Quiver.WeaklyConnectedComponent G) ∧ Quiver.IsNonRedundant G ∧
      Quiver.IsRootedGraph (Quiver.SpiderGraph G γ') .root ∧
      HasActualLabelling (Quiver.SpiderGraph G γ') .root ∧
      Quiver.AlmostIsomorphicUnfoldingTrees R
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph G γ') := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let _ : Fintype (Quiver.Star RQ) := Fintype.ofFinite (Quiver.Star RQ)
  let C := Quiver.ComplSubquiver ({RQ} : Set Q)
  let _ : Fintype C := inferInstanceAs (Fintype { x : Q // x ∉ ({RQ} : Set Q) })
  let _ : DecidableEq C := Classical.typeDecidableEq C
  let _ : ∀ a b : C, Fintype (a ⟶ b) := fun a b ↦ ‹∀ x y : Q, Fintype (x ⟶ y)› a.1 b.1
  let _ : ∀ u : Q, Finite (Quiver.Star u) := fun _ ↦ inferInstance
  let _ : ∀ c : C, Finite (Quiver.Star c) := fun u ↦ Quiver.ComplSubquiver.finite_star u
  obtain ⟨⟨w0, ew0⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star Q).mp hNSQ RQ
  have hw0 : w0 ∉ ({RQ} : Set Q) := fun h ↦
    (hNoInQ RQ).false (Quiver.homOfEq ew0 rfl (Set.mem_singleton_iff.mp h))
  have hNE_C : Nonempty C := ⟨⟨w0, hw0⟩⟩
  have hNS_C : Quiver.HasNoSinks C := (Quiver.hasNoSinks_iff_nonempty_star C).mpr fun x ↦
    let eCS := Equiv.ofBijective _ (complRoot_incl_star_bijective hNoInQ x)
    ⟨eCS.symm ((Quiver.hasNoSinks_iff_nonempty_star Q).mp hNSQ x.1).some⟩
  let m' := Fintype.card (Quiver.Star RQ)
  have hm' : 0 < m' := Fintype.card_pos_iff.mpr ⟨⟨w0, ew0⟩⟩
  let eS : Fin m' ≃ Quiver.Star RQ := (Fintype.equivFin (Quiver.Star RQ)).symm
  let γC : Fin m' → C := fun j ↦ ⟨(eS j).1, fun h ↦
    (hNoInQ RQ).false (Quiver.homOfEq (eS j).2 rfl (Set.mem_singleton_iff.mp h))⟩
  let eSp := spiderComplRootRootedEquiv hNoInQ eS
  have hRootSpC : Quiver.IsRootedGraph (Quiver.SpiderGraph C γC) .root :=
    Quiver.IsRootedGraph.ofRootedEquiv eSp hRootQ
  have hActSpC : HasActualLabelling (Quiver.SpiderGraph C γC) .root :=
    (rootedEquiv_hasActualLabelling_iff eSp).mpr hActQ
  let G := ShrinkVertex C
  let eCG : Quiver.Equiv C G := shrinkEquiv C
  let γ' : Fin m' → G := fun j ↦ eCG.objEquiv (γC j)
  let eSpCG : Quiver.RootedEquiv (Quiver.SpiderGraph C γC) .root (Quiver.SpiderGraph G γ') .root :=
    mapSpiderRootEquiv eCG γC
  have hNE_G : Nonempty G := ⟨eCG.objEquiv hNE_C.some⟩
  have hSrc_G : Quiver.IsSourceFree G := Quiver.IsSourceFree.ofEquiv eCG hSrcC
  have hNS_G : Quiver.HasNoSinks G := Quiver.HasNoSinks.ofEquiv eCG hNS_C
  have hW_G : Subsingleton (Quiver.WeaklyConnectedComponent G) := by
    refine ⟨fun x y ↦ ?_⟩
    rcases Quotient.exists_rep x with ⟨gx, rfl⟩
    rcases Quotient.exists_rep y with ⟨gy, rfl⟩
    obtain ⟨p⟩ := (Quiver.WeaklyConnectedComponent.eq
      (eCG.objEquiv.symm gx) (eCG.objEquiv.symm gy)).mp (hWC.elim _ _)
    let φ : Quiver.Symmetrify C ⥤q Quiver.Symmetrify G :=
      { obj := eCG.objEquiv
        map := fun | .inl f => .inl (eCG.homEquiv f) | .inr f => .inr (eCG.homEquiv f) }
    exact (Quiver.WeaklyConnectedComponent.eq gx gy).mpr
      ⟨Quiver.Path.cast (eCG.objEquiv.apply_symm_apply _)
        (eCG.objEquiv.apply_symm_apply _) (φ.mapPath p)⟩
  have hNR_G : Quiver.IsNonRedundant G := Quiver.IsNonRedundant.ofEquiv eCG.symm hNRC
  have hRootSpG : Quiver.IsRootedGraph (Quiver.SpiderGraph G γ') .root :=
    Quiver.IsRootedGraph.ofRootedEquiv eSpCG.symm hRootSpC
  have hActSpG : HasActualLabelling (Quiver.SpiderGraph G γ') .root :=
    (rootedEquiv_hasActualLabelling_iff eSpCG).mp hActSpC
  have hAlm := (hAlmost.trans (Quiver.AlmostIsomorphicUnfoldingTrees.ofRootedEquiv eSp.symm)).trans
    (Quiver.AlmostIsomorphicUnfoldingTrees.ofRootedEquiv eSpCG)
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, m', γ', hm',
    hNE_G, hSrc_G, hNS_G, hW_G, hNR_G, hRootSpG, hActSpG, hAlm⟩

private def focalTargetIteEquiv {P : Prop} [Decidable P] (hP : P) (α : Type) :
    (if P then α else Empty) ≃ α := Equiv.cast (by simp [hP])

private def elimFocalIteEmpty {P : Prop} [Decidable P] {α : Type} {β : Sort*} (hP : ¬ P)
    (a : if P then α else Empty) : β := Empty.elim (Equiv.cast (by simp [hP]) a)

private lemma exists_spiderGraph_two_lt_star_root {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hcardR : 2 < Nat.card (Quiver.Star R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    ∃ (G : Type) (_ : Quiver.{0} G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : ∀ a b : G, Fintype (a ⟶ b)) (m' : ℕ) (γ' : Fin m' → G),
      0 < m' ∧ Nonempty G ∧ Quiver.IsSourceFree G ∧ Quiver.HasNoSinks G ∧
      Subsingleton (Quiver.WeaklyConnectedComponent G) ∧ Quiver.IsNonRedundant G ∧
      Quiver.IsRootedGraph (Quiver.SpiderGraph G γ') .root ∧
      HasActualLabelling (Quiver.SpiderGraph G γ') .root ∧
      Quiver.AlmostIsomorphicUnfoldingTrees R
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph G γ') := by
  classical
  by_cases hFocal : ∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))
  · obtain ⟨N, hN, k, hk, ⟨e₀⟩⟩ := hFocal
    obtain ⟨M, hM, hMN_le, _, hNP', relP, ⟨eP⟩⟩ :=
      exists_nonPeriodic_focalCycle_necQuotient hN k
    let k' : Fin M → ℕ := fun j ↦ k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩
    have hk' : ∀ j : Fin M, 1 ≤ k' j := fun j ↦ hk ⟨j.val, _⟩
    let FC := Quiver.FocalCycleQuiver hM k'
    have hRFC : Quiver.IsRootedGraph FC .root := isRootedGraph_focalCycleQuiver hM k' hk'
    have hNSFC : Quiver.HasNoSinks FC := hasNoSinks_focalCycleQuiver hM k' hk'
    have hNoInFC : ∀ u : FC, IsEmpty (u ⟶ .root) := isEmpty_hom_focalCycleRoot hM k'
    have hRoot_eqv : Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hM) (k := k')))
        (Quiver.unfoldingRoot _) :=
      e₀.trans ((Quiver.unfoldingEquivOfNecQuotient relP _).trans
        (Quiver.unfoldingEquivOfRootedEquiv eP))
    have hAlmFC : Quiver.AlmostIsomorphicUnfoldingTrees R (Quiver.FocalCycleQuiver.root : FC) :=
      Quiver.AlmostIsomorphic.ofEquiv hRoot_eqv.toEquiv
    have : NeZero M := ⟨by omega⟩
    have hS0 : Quiver.Star (Quiver.FocalCycleQuiver.root (hN := hM) (k := k')) ≃
        Fin (k' (Fin.ofNat M 0)) ⊕ Unit :=
      { toFun := fun ⟨w, e⟩ ↦ Quiver.FocalCycleQuiver.casesOn' w
          (fun e₀ : Quiver.FocalCycleQuiver.root (hN := hM) (k := k') ⟶ .root ↦ Empty.elim e₀)
          (fun j ej ↦ if hj : j = Fin.ofNat M 1 then
            .inl (focalTargetIteEquiv hj _ ej) else elimFocalIteEmpty hj ej)
          (fun j ej ↦ if hj : j = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ then
            .inr (focalTargetIteEquiv hj Unit ej) else elimFocalIteEmpty hj ej) e
        invFun := fun
          | .inl a => ⟨.inner (Fin.ofNat M 1), (focalTargetIteEquiv rfl _).symm a⟩
          | .inr () => ⟨.outer ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩,
              (focalTargetIteEquiv rfl Unit).symm ()⟩
        left_inv := fun ⟨w, e⟩ ↦ by
          induction w using Quiver.FocalCycleQuiver.casesOn' with
          | root => exact Empty.elim e
          | inner j =>
            dsimp only [Quiver.FocalCycleQuiver.casesOn'_inner]
            by_cases hj : j = Fin.ofNat M 1
            · subst hj; simp only [↓reduceDIte]
              exact congrArg _ (Equiv.symm_apply_apply _ e)
            · exact elimFocalIteEmpty hj e
          | outer j =>
            dsimp only [Quiver.FocalCycleQuiver.casesOn'_outer]
            by_cases hj : j = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩
            · subst hj; simp only [↓reduceDIte]
              exact congrArg _ (Equiv.symm_apply_apply (focalTargetIteEquiv rfl Unit) e)
            · exact elimFocalIteEmpty hj e
        right_inv := by rintro (_ | ⟨⟩) <;> simp [focalTargetIteEquiv] }
    have hcard_FC :
        2 < Nat.card (Quiver.Star (Quiver.FocalCycleQuiver.root (hN := hM) (k := k'))) := by
      rwa [← Nat.card_congr (Quiver.unfoldingRootHomStarEquiv hRoot_eqv)]
    have hk0 : 1 < k' (Fin.ofNat M 0) := by
      rw [Nat.card_congr hS0, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_unique] at hcard_FC
      omega
    have hfinAddSucc (r : ℕ) : Fin.ofNat M r + 1 = Fin.ofNat M (r + 1) :=
      Fin.ext (by simp [Fin.add_def, Nat.add_mod])
    by_cases hcf : IsCyclicallyFullOfOnes k'
    · obtain ⟨relC, cyc, hNoInC, hcyc, _, hLC, hNRC⟩ :=
        exists_circular_necQuotient_of_isCyclicallyFullOfOnes hM k' hk' hcf
      let QC := Quiver.NecQuotient relC
      let RQC := Quiver.NecQuotient.mk relC (Quiver.FocalCycleQuiver.root (hN := hM) (k := k'))
      have hSC : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({RQC} : Set QC)) := by
        rw [Quiver.isStronglyConnected_iff]; intro a b
        obtain ⟨ia, rfl⟩ := cyc.surjective a; obtain ⟨ib, rfl⟩ := cyc.surjective b
        have hstep (r : ℕ) (i : Fin M) :
            Nonempty (Quiver.Path (cyc i) (cyc (i + Fin.ofNat M r))) := by
          induction r with
          | zero => exact ⟨Quiver.Path.cast rfl (congrArg cyc (by simp)) .nil⟩
          | succ r ih =>
            obtain ⟨q⟩ := ih
            have ha := hcyc (i + Fin.ofNat M r)
            have hfin : (i + Fin.ofNat M r) + 1 = i + Fin.ofNat M (r + 1) := by
              rw [add_assoc, hfinAddSucc]
            rw [hfin] at ha
            exact ⟨q.comp (Quiver.ComplSubquiver.ofHom _ _ ha.some).toPath⟩
        obtain ⟨q⟩ := hstep (ib - ia).val ia
        have hfin_eq : ia + Fin.ofNat M (ib - ia).val = ib := by
          have hs : Fin.ofNat M (ib - ia).val = ib - ia := Fin.ext (by simp)
          rw [hs, add_sub_cancel]
        exact ⟨Quiver.Path.cast rfl (congrArg cyc hfin_eq) q⟩
      have hNS_C : Quiver.HasNoSinks (Quiver.ComplSubquiver ({RQC} : Set QC)) :=
        (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun x ↦
          let eCS := Equiv.ofBijective _ (complRoot_incl_star_bijective hNoInC x)
          ⟨eCS.symm ((Quiver.hasNoSinks_iff_nonempty_star _).mp
            (Quiver.NecQuotient.hasNoSinks relC hNSFC) x.1).some⟩
      exact spiderGraph_of_complRoot_witness hNoInC
        (Quiver.NecQuotient.isRootedGraph relC hRFC) (Quiver.NecQuotient.hasNoSinks relC hNSFC)
        hLC (hSC.isSourceFree_of_hasNoSinks hNS_C)
        (Quiver.subsingleton_weaklyConnectedComponent_of_isStronglyConnected hSC)
        (isNonRedundant_complRoot_of_isNonRedundant hNoInC (hNRC hNP'))
        (hAlmFC.trans (Quiver.AlmostIsomorphicUnfoldingTrees.ofNecQuotient relC _))
    · let inC (i : Fin M) : Quiver.ComplSubquiver ({(.root : FC)} : Set FC) :=
        ⟨.inner i, fun h ↦ nomatch Set.mem_singleton_iff.mp h⟩
      let outC (i : Fin M) : Quiver.ComplSubquiver ({(.root : FC)} : Set FC) :=
        ⟨.outer i, fun h ↦ nomatch Set.mem_singleton_iff.mp h⟩
      have hinHom (i : Fin M) : Nonempty (inC i ⟶ inC (i + 1)) :=
        ⟨Quiver.ComplSubquiver.ofHom _ _
          ((focalTargetIteEquiv rfl _).symm (⟨0, hk' i⟩ : Fin (k' i)))⟩
      have houtHom (i : Fin M) : Nonempty (outC i ⟶ outC (i - 1)) :=
        ⟨Quiver.ComplSubquiver.ofHom _ _ ((focalTargetIteEquiv rfl Unit).symm ())⟩
      have houtInHom : Nonempty (outC (Fin.ofNat M 0) ⟶ inC (Fin.ofNat M 0 + 1)) :=
        ⟨Quiver.ComplSubquiver.ofHom _ _
          ((focalTargetIteEquiv rfl _).symm
            (⟨0, Nat.zero_lt_sub_of_lt hk0⟩ : Fin (k' (Fin.ofNat M 0) - 1)))⟩
      have hSrcC : Quiver.IsSourceFree (Quiver.ComplSubquiver ({(.root : FC)} : Set FC)) :=
        fun x ↦ by
          rcases x with ⟨u, hu⟩
          induction u using Quiver.FocalCycleQuiver.casesOn' with
          | root => exact (hu (Set.mem_singleton _)).elim
          | inner i =>
            have hin := (hinHom (i - 1)).some
            rw [sub_add_cancel] at hin; exact ⟨⟨inC (i - 1), hin⟩⟩
          | outer i =>
            have hout := (houtHom (i + 1)).some
            rw [add_sub_cancel_right] at hout; exact ⟨⟨outC (i + 1), hout⟩⟩
      have hWC : Subsingleton
          (Quiver.WeaklyConnectedComponent (Quiver.ComplSubquiver ({(.root : FC)} : Set FC))) := by
        have hw_in (r : ℕ) : Quiver.WeaklyConnectedComponent.mk (inC (Fin.ofNat M r)) =
            Quiver.WeaklyConnectedComponent.mk (inC (Fin.ofNat M 0)) := by
          induction r with
          | zero => rfl
          | succ r ih =>
            exact ((TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom
              (hfinAddSucc r ▸ (hinHom (Fin.ofNat M r)).some)).symm).trans ih
        have hw_out (r : ℕ) :
            Quiver.WeaklyConnectedComponent.mk (outC (Fin.ofNat M 0 - Fin.ofNat M r)) =
            Quiver.WeaklyConnectedComponent.mk (outC (Fin.ofNat M 0)) := by
          induction r with
          | zero => simp
          | succ r ih =>
            have hfin :
                (Fin.ofNat M 0 - Fin.ofNat M r) - 1 = Fin.ofNat M 0 - Fin.ofNat M (r + 1) := by
              rw [← hfinAddSucc r, sub_sub]
            exact ((TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom
              (hfin ▸ (houtHom (Fin.ofNat M 0 - Fin.ofNat M r)).some)).symm).trans ih
        have hconn : Quiver.WeaklyConnectedComponent.mk (outC (Fin.ofNat M 0)) =
            Quiver.WeaklyConnectedComponent.mk (inC (Fin.ofNat M 0)) := by
          have h1 := TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom houtInHom.some
          rw [hfinAddSucc 0] at h1
          exact h1.trans (hw_in 1)
        have hmk (x : Quiver.ComplSubquiver ({(.root : FC)} : Set FC)) :
            Quiver.WeaklyConnectedComponent.mk x =
              Quiver.WeaklyConnectedComponent.mk (inC (Fin.ofNat M 0)) := by
          rcases x with ⟨u, hu⟩
          induction u using Quiver.FocalCycleQuiver.casesOn' with
          | root => exact (hu (Set.mem_singleton _)).elim
          | inner i =>
            have hi : inC i = inC (Fin.ofNat M i.val) := by
              congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
            exact (congrArg Quiver.WeaklyConnectedComponent.mk hi).trans (hw_in i.val)
          | outer i =>
            have hfin_eq : Fin.ofNat M 0 - Fin.ofNat M (Fin.ofNat M 0 - i).val = i := by
              have hs : Fin.ofNat M (Fin.ofNat M 0 - i).val = Fin.ofNat M 0 - i :=
                Fin.ext (by simp)
              rw [hs, sub_sub_cancel]
            exact ((congrArg Quiver.WeaklyConnectedComponent.mk
              (congrArg outC hfin_eq.symm)).trans
              (hw_out (Fin.ofNat M 0 - i).val)).trans hconn
        refine ⟨fun x y ↦ ?_⟩
        rcases Quotient.exists_rep x with ⟨vx, rfl⟩; rcases Quotient.exists_rep y with ⟨vy, rfl⟩
        exact (hmk vx).trans (hmk vy).symm
      exact spiderGraph_of_complRoot_witness hNoInFC hRFC hNSFC
        (hasActualLabelling_focalCycleQuiver hM k' hk') hSrcC hWC
        (isNonRedundant_complRoot_focalCycleQuiver_of_not_cyclicallyFullOfOnes hM k' hk' hNP' hcf)
        hAlmFC
  · obtain ⟨rel, _, hNoInQ, ⟨eStarR⟩, hNR_raw⟩ :=
      Quiver.exists_rootPreserving_nonRedundant_necQuotient R hNoIn
    let RQ := Quiver.NecQuotient.mk rel R
    have hRootQ : Quiver.IsRootedGraph (Quiver.NecQuotient rel) RQ :=
      Quiver.NecQuotient.isRootedGraph rel hRoot
    have hNSQ : Quiver.HasNoSinks (Quiver.NecQuotient rel) :=
      Quiver.NecQuotient.hasNoSinks rel hNS
    have hNRQ :
        Quiver.IsNonRedundant (Quiver.ComplSubquiver ({RQ} : Set (Quiver.NecQuotient rel))) := by
      rw [Quiver.isNonRedundant_iff_unfolding_injective]
      intro a b ⟨e⟩
      let ea := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) a
      let eb := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) b
      exact Subtype.ext (hNR_raw a.1 b.1 (Set.mem_singleton_iff.not.mp a.2)
        (Set.mem_singleton_iff.not.mp b.2) ⟨(ea.symm.trans e).trans eb⟩)
    have hcocQ : IsCocompactRootedTree (Quiver.UnfoldingVertex RQ)
        (isDirectedTree_unfoldingVertex RQ) := by
      rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
      exact (Quiver.unfoldingEquivOfNecQuotient rel R).toEquiv.underlyingGraphIso.isCocompact_iff.mp
        hcoc
    have hNotFocalQ : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
        IsEmpty (Quiver.RootedEquiv (Quiver.UnfoldingVertex RQ) (Quiver.unfoldingRoot RQ)
          (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
          (Quiver.unfoldingRoot _)) := fun N hN k hk ↦
      ⟨fun e ↦ hFocal ⟨N, hN, k, hk, ⟨(Quiver.unfoldingEquivOfNecQuotient rel R).trans e⟩⟩⟩
    have hscQ := isStronglyConnected_complRoot_of_not_focalCycle
      hRootQ hNSQ hNoInQ hNRQ hcocQ hNotFocalQ
    have hActQ := hasActualLabelling_of_stronglyConnected_complRoot
      hRootQ hNSQ hNoInQ hscQ hNRQ (by rwa [Nat.card_congr eStarR]) hcocQ
    have hNS_C : Quiver.HasNoSinks (Quiver.ComplSubquiver ({RQ} : Set (Quiver.NecQuotient rel))) :=
      (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun x ↦
        let eCS := Equiv.ofBijective _ (complRoot_incl_star_bijective hNoInQ x)
        ⟨eCS.symm ((Quiver.hasNoSinks_iff_nonempty_star _).mp hNSQ x.1).some⟩
    exact spiderGraph_of_complRoot_witness hNoInQ hRootQ hNSQ hActQ
      (hscQ.isSourceFree_of_hasNoSinks hNS_C)
      (Quiver.subsingleton_weaklyConnectedComponent_of_isStronglyConnected hscQ)
      hNRQ (Quiver.AlmostIsomorphicUnfoldingTrees.ofNecQuotient rel R)

private lemma exists_spiderGraph_deg2_const1 {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (_hRoot : Quiver.IsRootedGraph V R) (_hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hcard2 : Nat.card (Quiver.Star R) = 2)
    (hall : ∀ v : V, v ≠ R → Nat.card (Quiver.Star v) = 1) :
    ∃ (G : Type) (_ : Quiver.{0} G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : ∀ a b : G, Fintype (a ⟶ b)) (m' : ℕ) (γ' : Fin m' → G),
      0 < m' ∧ Nonempty G ∧ Quiver.IsSourceFree G ∧ Quiver.HasNoSinks G ∧
      Subsingleton (Quiver.WeaklyConnectedComponent G) ∧ Quiver.IsNonRedundant G ∧
      Quiver.IsRootedGraph (Quiver.SpiderGraph G γ') .root ∧
      HasActualLabelling (Quiver.SpiderGraph G γ') .root ∧
      Quiver.AlmostIsomorphicUnfoldingTrees R
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph G γ') := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let _ : Fintype (Quiver.Star R) := Fintype.ofFinite (Quiver.Star R)
  let qUnit : Quiver.{0} Unit := { Hom := fun _ _ ↦ Unit }
  let _ : Quiver.{0} Unit := qUnit
  let _ : ∀ a b : Unit, Fintype (a ⟶ b) := fun _ _ ↦ (inferInstance : Fintype Unit)
  let γ' : Fin 2 → Unit := fun _ ↦ ()
  have hSrcU : Quiver.IsSourceFree Unit := fun () ↦ ⟨⟨(), ()⟩⟩
  have hNSU : Quiver.HasNoSinks Unit :=
    (Quiver.hasNoSinks_iff_nonempty_star Unit).mpr fun () ↦ ⟨⟨(), ()⟩⟩
  have hWU : Subsingleton (Quiver.WeaklyConnectedComponent Unit) :=
    ⟨fun x y ↦ by
      rcases Quotient.exists_rep x with ⟨⟨⟩, rfl⟩
      rcases Quotient.exists_rep y with ⟨⟨⟩, rfl⟩
      rfl⟩
  have hNRU : Quiver.IsNonRedundant Unit := fun _ _ _ _ ↦ rfl
  have hRootSp : Quiver.IsRootedGraph (Quiver.SpiderGraph Unit γ') .root
    | .root => ⟨.nil⟩
    | .inl () => ⟨Quiver.Path.nil.cons (ULift.up ⟨0, rfl⟩)⟩
  have hunitMult : ∀ s t : Multiset Unit, s.card = t.card → s = t := fun s t h ↦ by
    ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
  let L0 : PreActualLabelling Unit Unit :=
    { label := fun _ ↦ (), prevLabel := fun _ ↦ (), multiset := fun _ ↦ {(), ()}
      out_add_prev := fun () ↦ hunitMult _ _ (by
        have hs : Nat.card (Quiver.Star ((): Unit)) = 1 :=
          (Nat.card_congr
            ({ toFun := fun _ ↦ (), invFun := fun () ↦ ⟨(), ()⟩,
               left_inv := fun ⟨(), ()⟩ ↦ rfl, right_inv := fun () ↦ rfl } :
              Quiver.Star ((): Unit) ≃ Unit)).trans (by simp)
        rw [Multiset.card_add, Multiset.card_map, card_outTargetMultiset, hs,
          Multiset.card_singleton]; rfl)
      incoming_eq := fun _ ↦ rfl }
  have hActSp : HasActualLabelling (Quiver.SpiderGraph Unit γ') .root :=
    hasActualLabelling_of_nonempty (extendPreActualLabellingOnSpiderGraph L0 ()
      (fun _ ↦ rfl) (hunitMult _ _ (by simp [L0])))
  let C := Quiver.ComplSubquiver ({R} : Set V)
  let φ : C ⥤q Unit := { obj := fun _ ↦ (), map := fun _ ↦ () }
  have hbij : ∀ u : C, Function.Bijective (φ.star u) := fun u ↦ by
    have heC : Quiver.Star u ≃ Quiver.Star u.1 :=
      Equiv.ofBijective _ (complRoot_incl_star_bijective hNoIn u)
    have hcardC : Nat.card (Quiver.Star u) = 1 := by
      rw [Nat.card_congr heC]; exact hall u.1 (Set.mem_singleton_iff.not.mp u.2)
    have hsubC : Subsingleton (Quiver.Star u) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hsubU : Subsingleton (Quiver.Star ((): Unit)) := ⟨fun ⟨(), ()⟩ ⟨(), ()⟩ ↦ rfl⟩
    have hneC : Nonempty (Quiver.Star u) := by
      let _ : Fintype (Quiver.Star u) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hcardC
      exact Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun t ↦ ⟨hneC.some, Subsingleton.elim _ t⟩⟩
  have hcardF : Fintype.card (Quiver.Star R) = 2 := by rwa [← Nat.card_eq_fintype_card]
  let σ : Quiver.Star R ≃ Fin 2 := Fintype.equivFinOfCardEq hcardF
  let θ (s : Quiver.Star R) :
      Quiver.Equiv (Quiver.UnfoldingVertex s.1) (Quiver.UnfoldingVertex (γ' (σ s))) :=
    let sC : C := ⟨s.1, fun h ↦
      (hNoIn R).false (Quiver.homOfEq s.2 rfl (Set.mem_singleton_iff.mp h))⟩
    let e1 := (Quiver.unfoldingEquivOfStarBij (Quiver.ComplSubquiver.incl ({R} : Set V))
      (complRoot_incl_star_bijective hNoIn) sC).symm
    let e2 := Quiver.unfoldingEquivOfStarBij φ hbij sC
    (e1.trans e2).toEquiv
  have hAlm : Quiver.AlmostIsomorphicUnfoldingTrees R
      (Quiver.SpiderGraph.root : Quiver.SpiderGraph Unit γ') :=
    (Quiver.almostIsomorphic_unfoldingComplRoot' R
      ((Quiver.unfoldingComplRootEquiv R).comp
        (Quiver.DisjointUnionQuiver.reindexEquiv σ θ))).trans
      (Quiver.almostIsomorphic_unfoldingComplRoot'
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph Unit γ')
        (Quiver.unfoldingComplRootSpiderGraphEquiv γ')).symm
  exact ⟨Unit, qUnit, inferInstance, inferInstance, inferInstance, 2, γ', by omega,
    ⟨()⟩, hSrcU, hNSU, hWU, hNRU, hRootSp, hActSp, hAlm⟩

private lemma exists_cocompact_spiderGraph {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    ∃ (G : Type) (_ : Quiver.{0} G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : ∀ a b : G, Fintype (a ⟶ b)) (m' : ℕ) (γ' : Fin m' → G),
      0 < m' ∧ Nonempty G ∧ Quiver.IsSourceFree G ∧ Quiver.HasNoSinks G ∧
      Subsingleton (Quiver.WeaklyConnectedComponent G) ∧ Quiver.IsNonRedundant G ∧
      Quiver.IsRootedGraph (Quiver.SpiderGraph G γ') .root ∧
      HasActualLabelling (Quiver.SpiderGraph G γ') .root ∧
      Quiver.AlmostIsomorphicUnfoldingTrees R
        (Quiver.SpiderGraph.root : Quiver.SpiderGraph G γ') := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have hNoIn := isEmpty_hom_root_of_isCocompact hRoot hNS hcoc
  have hge2 : 2 ≤ Nat.card (Quiver.Star R) := by
    rw [Nat.card_eq_fintype_card]; exact two_le_card_star_root_of_isCocompact hNS hcoc
  rcases eq_or_lt_of_le hge2 with h2 | hgt2
  · rcases hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star
        hRoot hNS hNoIn h2.symm with
      ⟨hall, _⟩ | ⟨r, _, hcard_r, hNS_r, _⟩
    · exact exists_spiderGraph_deg2_const1 hRoot hNS hNoIn h2.symm hall
    · obtain ⟨G, qG, fG, dG, hG, m', γ', hm', hNE, hSrc, hNSG, hW, hNR, hRootSp, hActSp, hAlm⟩ :=
        exists_spiderGraph_two_lt_star_root (GraphRerootReachable.isRootedGraph r) hNS_r
          (GraphRerootReachable.isEmpty_hom_root r) hcard_r
          (isCocompactRootedTree_graphRerootReachable hcoc r)
      exact ⟨G, qG, fG, dG, hG, m', γ', hm', hNE, hSrc, hNSG, hW, hNR, hRootSp, hActSp,
        (almostIsomorphic_treeReroot r).trans hAlm⟩
  · exact exists_spiderGraph_two_lt_star_root hRoot hNS hNoIn hgt2 hcoc

end CocompactReduction

/-! ### 3. Section 4 Multi-Spider Uniqueness and Spider Classification -/

section MultiSpiderAndClassification

/-- Any rooted non-redundant multi-component spider product of `n` finite nonempty, source-free,
sink-free, weakly connected components whose unfolding tree is almost isomorphic to a cocompact
unfolding tree must have `n = 1` (`main.tex` line 1398), proved unconditionally under standard Lean
axioms via `Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff`. -/
theorem exists_multiSpider_one_of_almostIsomorphic_cocompact_of_disjointUnion
    {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i, Finite (G i)] [∀ i (a b : G i), Finite (a ⟶ b)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (hNE : ∀ i, Nonempty (G i)) (hSrc : ∀ i, Quiver.IsSourceFree (G i))
    (hNS : ∀ i, Quiver.HasNoSinks (G i))
    (hW : ∀ i, Subsingleton (Quiver.WeaklyConnectedComponent (G i)))
    (hNRD : Quiver.IsNonRedundant (Quiver.DisjointUnionQuiver G))
    (hRoot : Quiver.IsRootedGraph (Quiver.MultiSpiderGraph G ρ) .root)
    (hAlmost : ∃ (H : Type u') (_ : Quiver.{v'} H) (_ : Finite H) (_ : ∀ a b : H, Finite (a ⟶ b))
      (S : H), Quiver.IsRootedGraph H S ∧ Quiver.HasNoSinks H ∧
        IsCocompactRootedTree (Quiver.UnfoldingVertex S) (isDirectedTree_unfoldingVertex S) ∧
        Quiver.AlmostIsomorphicUnfoldingTrees (Quiver.MultiSpiderGraph.root :
          Quiver.MultiSpiderGraph G ρ) S) :
    n = 1 := by
  obtain ⟨H, _, _, _, S, hRS, hNSH, hcocH, hAlm⟩ := hAlmost
  obtain ⟨G', _, _, _, _, m', γ', _, hNE', hSrc', hNS', hW', hNR', hRootSp', _, hAlm'⟩ :=
    exists_cocompact_spiderGraph hRS hNSH hcocH
  let e1 := Quiver.MultiSpiderGraph.oneEquivSpiderGraph γ'
  let duEquiv : Quiver.Equiv (Quiver.DisjointUnionQuiver (fun _ : Fin 1 ↦ G')) G' :=
    { objEquiv := ⟨fun a ↦ a.val, fun u ↦ ⟨0, u⟩,
        fun ⟨i, _⟩ ↦ by cases Fin.eq_zero i; rfl, fun _ ↦ rfl⟩
      homEquiv := fun {a b} ↦ by
        rcases a with ⟨i, u⟩; rcases b with ⟨j, w⟩
        cases Fin.eq_zero i; cases Fin.eq_zero j
        exact Quiver.DisjointUnionQuiver.homDiagEquiv (fun _ : Fin 1 ↦ G') 0 u w }
  have hNRD' : Quiver.IsNonRedundant (Quiver.DisjointUnionQuiver (fun _ : Fin 1 ↦ G')) :=
    Quiver.IsNonRedundant.ofEquiv duEquiv hNR'
  have hRm' : Quiver.IsRootedGraph (Quiver.MultiSpiderGraph (fun _ : Fin 1 ↦ G') (fun _ ↦ γ'))
      .root := Quiver.IsRootedGraph.ofRootedEquiv e1 hRootSp'
  have hAlmMulti : Quiver.AlmostIsomorphicUnfoldingTrees
      (Quiver.MultiSpiderGraph.root : Quiver.MultiSpiderGraph G ρ)
      (Quiver.MultiSpiderGraph.root : Quiver.MultiSpiderGraph (fun _ : Fin 1 ↦ G') (fun _ ↦ γ')) :=
    (hAlm.trans hAlm').trans (Quiver.AlmostIsomorphicUnfoldingTrees.ofRootedEquiv e1.symm)
  obtain ⟨eIdx, _, _⟩ := (Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff ρ (fun _ ↦ γ')
    hNE (fun _ ↦ hNE') hSrc (fun _ ↦ hSrc') hNS (fun _ ↦ hNS') hW (fun _ ↦ hW')
    hNRD hNRD' hRoot hRm').mp hAlmMulti
  exact (Fintype.card_fin n).symm.trans ((Fintype.card_congr eIdx).trans (Fintype.card_fin 1))

/-- Variant of `exists_multiSpider_one_of_almostIsomorphic_cocompact_of_disjointUnion` assuming
`Quiver.IsNonRedundant (Quiver.MultiSpiderGraph G ρ)` (`main.tex` line 1445). -/
theorem exists_multiSpider_one_of_almostIsomorphic_cocompact
    {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i, Finite (G i)] [∀ i (a b : G i), Finite (a ⟶ b)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (hNE : ∀ i, Nonempty (G i)) (hSrc : ∀ i, Quiver.IsSourceFree (G i))
    (hNS : ∀ i, Quiver.HasNoSinks (G i))
    (hW : ∀ i, Subsingleton (Quiver.WeaklyConnectedComponent (G i)))
    (hNR : Quiver.IsNonRedundant (Quiver.MultiSpiderGraph G ρ))
    (hRoot : Quiver.IsRootedGraph (Quiver.MultiSpiderGraph G ρ) .root)
    (hAlmost : ∃ (H : Type u') (_ : Quiver.{v'} H) (_ : Finite H) (_ : ∀ a b : H, Finite (a ⟶ b))
      (S : H), Quiver.IsRootedGraph H S ∧ Quiver.HasNoSinks H ∧
        IsCocompactRootedTree (Quiver.UnfoldingVertex S) (isDirectedTree_unfoldingVertex S) ∧
        Quiver.AlmostIsomorphicUnfoldingTrees (Quiver.MultiSpiderGraph.root :
          Quiver.MultiSpiderGraph G ρ) S) :
    n = 1 :=
  exists_multiSpider_one_of_almostIsomorphic_cocompact_of_disjointUnion ρ hNE hSrc hNS hW
    (isNonRedundant_disjointUnion_of_multiSpider ρ hNR) hRoot hAlmost

private noncomputable def graphMonoidEquiv {A : Type u} {B : Type u'}
    [Quiver.{v} A] [Quiver.{v'} B] (e : Quiver.Equiv A B) :
    Quiver.GraphMonoid A ≃+ Quiver.GraphMonoid B :=
  let fwd := Quiver.GraphMonoid.lift (fun a ↦ Quiver.GraphMonoid.of (e.objEquiv a))
    fun u hu ↦ by
      have _ : Finite (Quiver.Star u) := hu.2
      let eqStar : Quiver.Star u ≃ Quiver.Star (e.objEquiv u) :=
        Equiv.ofBijective (e.toPrefunctor.star u) (e.star_bijective u)
      have hu' : Quiver.IsRegularVertex (e.objEquiv u) :=
        ⟨⟨eqStar hu.1.some⟩, Finite.of_equiv _ eqStar⟩
      rw [Quiver.GraphMonoid.of_eq_sum_star hu']
      exact (finsum_comp_equiv eqStar (f := fun s ↦ Quiver.GraphMonoid.of s.1)).symm
  let bwd := Quiver.GraphMonoid.lift (fun b ↦ Quiver.GraphMonoid.of (e.objEquiv.symm b))
    fun w hw ↦ by
      have _ : Finite (Quiver.Star w) := hw.2
      let eqStar : Quiver.Star w ≃ Quiver.Star (e.objEquiv.symm w) :=
        Equiv.ofBijective (e.symm.toPrefunctor.star w) (e.symm.star_bijective w)
      have hw' : Quiver.IsRegularVertex (e.objEquiv.symm w) :=
        ⟨⟨eqStar hw.1.some⟩, Finite.of_equiv _ eqStar⟩
      rw [Quiver.GraphMonoid.of_eq_sum_star hw']
      exact (finsum_comp_equiv eqStar (f := fun s ↦ Quiver.GraphMonoid.of s.1)).symm
  { toAddHom := fwd.toAddHom
    invFun := bwd
    left_inv := DFunLike.congr_fun
      (Quiver.GraphMonoid.hom_ext (φ := bwd.comp fwd) (ψ := AddMonoidHom.id _)
        fun a ↦ by simp [fwd, bwd, Quiver.GraphMonoid.lift_of])
    right_inv := DFunLike.congr_fun
      (Quiver.GraphMonoid.hom_ext (φ := fwd.comp bwd) (ψ := AddMonoidHom.id _)
        fun b ↦ by simp [fwd, bwd, Quiver.GraphMonoid.lift_of]) }

private lemma graphMonoidEquiv_of {A : Type u} {B : Type u'}
    [Quiver.{v} A] [Quiver.{v'} B] (e : Quiver.Equiv A B) (a : A) :
    graphMonoidEquiv e (Quiver.GraphMonoid.of a) = Quiver.GraphMonoid.of (e.objEquiv a) :=
  Quiver.GraphMonoid.lift_of _ _ a

/-- **Repaired Section 4 spider criterion** (`main.tex` lines 1398 and 1423–1450, unconditional
under standard Lean axioms): for any finite nonempty, source-free, sink-free, weakly connected,
non-redundant quiver `G` (which covers both strongly connected graphs and focal-cycle complements)
with rooted spider graph `Quiver.SpiderGraph G ρ` (`0 < m`), `Quiver.SpiderGraph G ρ` has
unfolding tree almost isomorphic to a cocompact unfolding tree iff `preActualIter (Fintype.card G)`
stabilizes at some coarsest pre-actual labelling `L₀` and there exist `m' > 0`, `γ : Fin m' → G`,
and `x_R : CoarsestLabel cls` making `Quiver.SpiderGraph G γ` rooted, extending `L₀` across `.root`,
and matching `Quiver.GraphMonoid` sums. -/
theorem spiderGraph_almostIsomorphic_cocompact_iff
    {G : Type u} [Quiver.{v} G] [Fintype G] [DecidableEq G] [∀ a b : G, Fintype (a ⟶ b)]
    {m : ℕ} (hm : 0 < m) (ρ : Fin m → G)
    (hNE : Nonempty G) (hNS : Quiver.HasNoSinks G) (hSrc : Quiver.IsSourceFree G)
    (hW : Subsingleton (Quiver.WeaklyConnectedComponent G))
    (hNRG : Quiver.IsNonRedundant G)
    (hRoot : Quiver.IsRootedGraph (Quiver.SpiderGraph G ρ) .root) :
    (∃ (H : Type u) (_ : Quiver.{v} H) (_ : Finite H) (_ : ∀ a b : H, Finite (a ⟶ b)) (S : H),
        Quiver.IsRootedGraph H S ∧ Quiver.HasNoSinks H ∧
        IsCocompactRootedTree (Quiver.UnfoldingVertex S) (isDirectedTree_unfoldingVertex S) ∧
        Quiver.AlmostIsomorphicUnfoldingTrees
          (Quiver.SpiderGraph.root : Quiver.SpiderGraph G ρ) S) ↔
      ∃ (cls : G → Finset G) (hN : preActualIter (V := G) (Fintype.card G) = some cls)
        (hstab : preActualStep cls = some cls),
        let L₀ := coarsestPreActualLabelling hSrc hN hstab
        ∃ (m' : ℕ) (_ : 0 < m') (γ : Fin m' → G) (x_R : CoarsestLabel cls),
          Quiver.IsRootedGraph (Quiver.SpiderGraph G γ) .root ∧
          (∀ j : Fin m', L₀.prevLabel (γ j) = x_R) ∧
          Finset.univ.val.map (fun j : Fin m' ↦ L₀.label (γ j)) = L₀.multiset x_R ∧
          ∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
            ∑ i : Fin m', Quiver.GraphMonoid.of (γ i) := by
  have _ := hm
  constructor
  · rintro ⟨H, _, _, _, S, hRS, hNSH, hcocH, hAlm⟩
    obtain ⟨G', _, _, _, _, m', γ', hm', hNE', hSrc', hNS', hW', hNR', hRootSp', hActSp', hAlm'⟩ :=
      exists_cocompact_spiderGraph hRS hNSH hcocH
    obtain ⟨e, heSum⟩ := (Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff ρ γ' hNE hNE'
      hSrc hSrc' hNS hNS' hW hW' hNRG hNR' hRoot hRootSp').mp (hAlm.trans hAlm')
    let γ : Fin m' → G := fun i ↦ e.objEquiv.symm (γ' i)
    let eSp : Quiver.RootedEquiv (Quiver.SpiderGraph G' γ') .root (Quiver.SpiderGraph G γ) .root :=
      mapSpiderRootEquiv e.symm γ'
    have hRootSp : Quiver.IsRootedGraph (Quiver.SpiderGraph G γ) .root :=
      Quiver.IsRootedGraph.ofRootedEquiv eSp.symm hRootSp'
    have hActSp : HasActualLabelling (Quiver.SpiderGraph G γ) .root :=
      (rootedEquiv_hasActualLabelling_iff eSp).mp hActSp'
    obtain ⟨cls, hN, hstab, x_R, hPrev, hMult⟩ :=
      (spiderGraph_hasActualLabelling_iff hm' γ hSrc).mp hActSp
    have hSumG : ∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
        ∑ i : Fin m', Quiver.GraphMonoid.of (γ i) := by
      apply (graphMonoidEquiv e).injective
      rw [map_sum, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (heSum.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
      · exact graphMonoidEquiv_of e (ρ j)
      · exact (congrArg Quiver.GraphMonoid.of (e.objEquiv.apply_symm_apply (γ' i)).symm).trans
          (graphMonoidEquiv_of e (γ i)).symm
    exact ⟨cls, hN, hstab, m', hm', γ, x_R, hRootSp, hPrev, hMult, hSumG⟩
  · rintro ⟨cls, hN, hstab, m', hm', γ, x_R, hRootSp, hPrev, hMult, hSum⟩
    have hActSp : HasActualLabelling (Quiver.SpiderGraph G γ) .root :=
      (spiderGraph_hasActualLabelling_iff hm' γ hSrc).mpr ⟨cls, hN, hstab, x_R, hPrev, hMult⟩
    have hNSSp : Quiver.HasNoSinks (Quiver.SpiderGraph G γ) :=
      (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun
        | .root => ⟨⟨.inl (γ ⟨0, hm'⟩), ULift.up ⟨⟨0, hm'⟩, rfl⟩⟩⟩
        | .inl u => let ⟨⟨w, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star G).mp hNS u; ⟨⟨.inl w, e⟩⟩
    exact ⟨Quiver.SpiderGraph G γ, inferInstance, inferInstance, inferInstance, .root,
      hRootSp, hNSSp, isCocompactRootedTree_unfolding_of_hasActualLabelling hActSp,
      Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_of_graphMonoid_eq ρ γ hSum⟩

/-- Strongly connected specialization of `spiderGraph_almostIsomorphic_cocompact_iff` where
rootedness, weak connectivity, and source-freeness follow automatically from
`Quiver.IsStronglyConnected G`. -/
theorem spiderGraph_almostIsomorphic_cocompact_iff_of_isStronglyConnected
    {G : Type u} [Quiver.{v} G] [Fintype G] [DecidableEq G] [∀ a b : G, Fintype (a ⟶ b)]
    {m : ℕ} (hm : 0 < m) (ρ : Fin m → G)
    (hNE : Nonempty G) (hNS : Quiver.HasNoSinks G) (hSC : Quiver.IsStronglyConnected G)
    (hNRG : Quiver.IsNonRedundant G) :
    (∃ (H : Type u) (_ : Quiver.{v} H) (_ : Finite H) (_ : ∀ a b : H, Finite (a ⟶ b)) (S : H),
        Quiver.IsRootedGraph H S ∧ Quiver.HasNoSinks H ∧
        IsCocompactRootedTree (Quiver.UnfoldingVertex S) (isDirectedTree_unfoldingVertex S) ∧
        Quiver.AlmostIsomorphicUnfoldingTrees
          (Quiver.SpiderGraph.root : Quiver.SpiderGraph G ρ) S) ↔
      ∃ (cls : G → Finset G) (hN : preActualIter (V := G) (Fintype.card G) = some cls)
        (hstab : preActualStep cls = some cls),
        let L₀ := coarsestPreActualLabelling (hSC.isSourceFree_of_hasNoSinks hNS) hN hstab
        ∃ (m' : ℕ) (_ : 0 < m') (γ : Fin m' → G) (x_R : CoarsestLabel cls),
          (∀ j : Fin m', L₀.prevLabel (γ j) = x_R) ∧
          Finset.univ.val.map (fun j : Fin m' ↦ L₀.label (γ j)) = L₀.multiset x_R ∧
          ∑ j : Fin m, Quiver.GraphMonoid.of (ρ j) =
            ∑ i : Fin m', Quiver.GraphMonoid.of (γ i) := by
  have hiff := spiderGraph_almostIsomorphic_cocompact_iff hm ρ hNE hNS
    (hSC.isSourceFree_of_hasNoSinks hNS)
    (Quiver.subsingleton_weaklyConnectedComponent_of_isStronglyConnected hSC)
    hNRG (Quiver.SpiderGraph.isRootedGraph_of_isStronglyConnected hm ρ hSC)
  rw [hiff]
  constructor
  · rintro ⟨cls, hN, hstab, m', hm', γ, x_R, _, hPrev, hMult, hsum⟩
    exact ⟨cls, hN, hstab, m', hm', γ, x_R, hPrev, hMult, hsum⟩
  · rintro ⟨cls, hN, hstab, m', hm', γ, x_R, hPrev, hMult, hsum⟩
    exact ⟨cls, hN, hstab, m', hm', γ, x_R,
      Quiver.SpiderGraph.isRootedGraph_of_isStronglyConnected hm' γ hSC, hPrev, hMult, hsum⟩

end MultiSpiderAndClassification

/-! ### 4. Section 4 Root-Extension Converse (`main.tex` line 1434) -/

section SubsetTargetsConverse

/-- Local `Finite` instance on outgoing stars in a complement subquiver. -/
local instance instFiniteStarComplSubquiverSpider {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] (H : Set V) (u : Quiver.ComplSubquiver H) :
    Finite (Quiver.Star u) := Quiver.ComplSubquiver.finite_star u

/-- **Converse of `main.tex` line 1434**: if `Quiver.ComplSubquiver ({R} : Set V)` admits a
`PreActualLabelling` `L₀` and some `v : Quiver.ComplSubquiver ({R} : Set V)` covers every
outgoing target of `R` with `(rootOutTargetMultiset hNoIn).map L₀.label = L₀.multiset (L₀.label v)`,
then `(V, R)` admits an actual labelling. -/
theorem actualLabelling_of_preActualLabelling_of_subset_targets
    {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) {X : Type w} [Finite X]
    (L₀ : PreActualLabelling (Quiver.ComplSubquiver ({R} : Set V)) X)
    (v : Quiver.ComplSubquiver ({R} : Set V))
    (hSub : ∀ w : Quiver.ComplSubquiver ({R} : Set V), Nonempty (R ⟶ w.1) → Nonempty (v ⟶ w))
    (hMult : (rootOutTargetMultiset hNoIn).map L₀.label = L₀.multiset (L₀.label v)) :
    HasActualLabelling V R :=
  hasActualLabelling_of_nonempty (extendPreActualLabelling hNoIn L₀ (L₀.label v)
    (fun w hw ↦ (L₀.incoming_eq (hSub w hw).some).symm) hMult)

end SubsetTargetsConverse

end Papers.arxiv_2507_07503
