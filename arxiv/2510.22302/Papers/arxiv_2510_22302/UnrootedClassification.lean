module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.OrderedTree

/-!
# Unrooted Tree-like Multigraph Isomorphism Classification via Jordan's Centroid Theorem

This module formalizes the unrooted isomorphism classification of finite tree-like multigraphs
(`TreeMultigraph`) via Jordan's centroid theorem (`PaperLib.Combinatorics.TreeCentroid.Jordan`)
and the canonical linear order on rooted isomorphism classes (`RootedTreeMultigraph.IsoClass`)
from `Papers.arxiv_2510_22302.OrderedTree`:

1. `TreeMultigraph.canonicalRootedClass`: selects the unique unicentroid rooting `[G.toRooted v]`,
   or the maximum `max [G.toRooted u] [G.toRooted w]` across the unique bicentroid edge `s(u, w)`.
2. `TreeMultigraph.exists_root_canonicalRootedClass_eq`: realizes `G.canonicalRootedClass` as
   `(G.toRooted r).toIsoClass` for a centroid vertex `r : V`.
3. `TreeMultigraph.nonempty_iso_iff_canonicalRootedClass_eq`: two finite unrooted tree-like
   multigraphs are isomorphic if and only if their canonical rooted classes agree.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace TreeMultigraph

section UnrootedClassification

open scoped RootedTreeMultigraph.IsoClass

private def rootedIsoOfTreeIso {V : Type*} {W : Type*}
    {G : TreeMultigraph V} {H : TreeMultigraph W} (φ : G.Iso H) (v : V) :
    (G.toRooted v).Iso (H.toRooted (φ v)) where
  toTreeRootedIso :=
    { toEquiv := φ.toGraphIso.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h1 : (H.toRooted (φ v)).graph = H.graph :=
          congrArg TreeMultigraph.graph (H.toRooted_toTreeMultigraph (φ v))
        have h2 : (G.toRooted v).graph = G.graph :=
          congrArg TreeMultigraph.graph (G.toRooted_toTreeMultigraph v)
        change (H.toRooted (φ v)).graph.Adj (φ a) (φ b) ↔ (G.toRooted v).graph.Adj a b
        rw [h1, h2]
        exact φ.map_adj_iff
      map_root' := rfl }
  map_selfLoops' a := by
    have h1 : (H.toRooted (φ v)).selfLoops = H.selfLoops :=
      congrArg TreeMultigraph.selfLoops (H.toRooted_toTreeMultigraph (φ v))
    have h2 : (G.toRooted v).selfLoops = G.selfLoops :=
      congrArg TreeMultigraph.selfLoops (G.toRooted_toTreeMultigraph v)
    change (H.toRooted (φ v)).selfLoops (φ a) = (G.toRooted v).selfLoops a
    rw [h1, h2]
    exact φ.map_selfLoops a
  map_edgeMult' a b := by
    have h1 : (H.toRooted (φ v)).edgeMult = H.edgeMult :=
      congrArg TreeMultigraph.edgeMult (H.toRooted_toTreeMultigraph (φ v))
    have h2 : (G.toRooted v).edgeMult = G.edgeMult :=
      congrArg TreeMultigraph.edgeMult (G.toRooted_toTreeMultigraph v)
    change (H.toRooted (φ v)).edgeMult s(φ a, φ b) = (G.toRooted v).edgeMult s(a, b)
    rw [h1, h2]
    exact φ.map_edgeMult a b

/-- The larger rooted isomorphism class across the two endpoints of a Sym2 edge `e`. -/
noncomputable def bicentroidMaxClass {V : Type*} (G : TreeMultigraph V) [Fintype V]
    (e : Sym2 V) : RootedTreeMultigraph.IsoClass :=
  e.lift ⟨fun u w ↦ max (G.toRooted u).toIsoClass (G.toRooted w).toIsoClass,
    fun _ _ ↦ max_comm _ _⟩

@[simp]
theorem bicentroidMaxClass_mk {V : Type*} (G : TreeMultigraph V) [Fintype V] (u w : V) :
    G.bicentroidMaxClass s(u, w) = max (G.toRooted u).toIsoClass (G.toRooted w).toIsoClass := by
  unfold bicentroidMaxClass; rfl

/-- The canonical rooted isomorphism class of an unrooted finite tree-like multigraph `G`,
defined via Jordan's centroid theorem (`PaperLib.Combinatorics.TreeCentroid.Jordan`):
if `G` has a unique unicentroid `v`, take `[G.toRooted v]`; otherwise `G` has a unique bicentroid
edge `e = s(u, w)`, and we take `max [G.toRooted u] [G.toRooted w]` under the canonical linear
order on `IsoClass`. -/
noncomputable def canonicalRootedClass {V : Type*} (G : TreeMultigraph V) [Fintype V] :
    RootedTreeMultigraph.IsoClass := by
  classical
  exact if h : ∃ v : V, G.IsUnicentroid v then (G.toRooted (Classical.choose h)).toIsoClass
  else
    bicentroidMaxClass G (Classical.choose (by
      rcases G.exists_isUnicentroid_or_exists_isBicentroid with ⟨v, hv, _⟩ | ⟨e, he, _⟩
      · exact (h ⟨v, hv⟩).elim
      · exact ⟨e, he⟩ : ∃ e : Sym2 V, G.IsBicentroid e))

theorem canonicalRootedClass_eq_of_isUnicentroid {V : Type*} (G : TreeMultigraph V) [Fintype V]
    {v : V} (hv : G.IsUnicentroid v) :
    G.canonicalRootedClass = (G.toRooted v).toIsoClass := by
  unfold canonicalRootedClass
  split_ifs with h
  · congr 1
    exact congrArg G.toRooted (G.unicentroid_unique (Classical.choose_spec h) hv)
  · exact (h ⟨v, hv⟩).elim

theorem canonicalRootedClass_eq_of_isBicentroid {V : Type*} (G : TreeMultigraph V) [Fintype V]
    {e : Sym2 V} (he : G.IsBicentroid e) :
    G.canonicalRootedClass = bicentroidMaxClass G e := by
  unfold canonicalRootedClass
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    exact (G.not_isUnicentroid_of_isBicentroid he hv).elim
  · congr 1
    exact G.bicentroid_unique (Classical.choose_spec _) he

/-- Every unrooted finite tree-like multigraph `G` has a rooting `G.toRooted r` whose isomorphism
class equals `G.canonicalRootedClass`. -/
theorem exists_root_canonicalRootedClass_eq {V : Type*} (G : TreeMultigraph V) [Fintype V] :
    ∃ r : V, G.canonicalRootedClass = (G.toRooted r).toIsoClass := by
  rcases G.exists_isUnicentroid_or_exists_isBicentroid with ⟨v, hv, _⟩ | ⟨e, he, _⟩
  · exact ⟨v, G.canonicalRootedClass_eq_of_isUnicentroid hv⟩
  · rw [G.canonicalRootedClass_eq_of_isBicentroid he]
    induction e using Sym2.ind with
    | _ u w =>
      rw [bicentroidMaxClass_mk]
      rcases max_choice (G.toRooted u).toIsoClass (G.toRooted w).toIsoClass with hmax | hmax
      · exact ⟨u, hmax⟩
      · exact ⟨w, hmax⟩

/-- Unrooted multigraph isomorphisms preserve `canonicalRootedClass`. -/
theorem Iso.canonicalRootedClass_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : TreeMultigraph V} {H : TreeMultigraph W} (φ : G.Iso H) :
    H.canonicalRootedClass = G.canonicalRootedClass := by
  rcases G.exists_isUnicentroid_or_exists_isBicentroid with ⟨v, hv, _⟩ | ⟨e, he, _⟩
  · have hHv : H.IsUnicentroid (φ v) := (φ.isUnicentroid_iff v).mpr hv
    rw [H.canonicalRootedClass_eq_of_isUnicentroid hHv,
      G.canonicalRootedClass_eq_of_isUnicentroid hv, RootedTreeMultigraph.toIsoClass_eq_iff]
    exact ⟨(rootedIsoOfTreeIso φ v).symm⟩
  · have hHe : H.IsBicentroid (Sym2.map φ e) := (φ.isBicentroid_iff e).mpr he
    rw [H.canonicalRootedClass_eq_of_isBicentroid hHe, G.canonicalRootedClass_eq_of_isBicentroid he]
    induction e using Sym2.ind with
    | _ u w =>
      change H.bicentroidMaxClass s(φ u, φ w) = G.bicentroidMaxClass s(u, w)
      rw [bicentroidMaxClass_mk, bicentroidMaxClass_mk]
      have hu : (H.toRooted (φ u)).toIsoClass = (G.toRooted u).toIsoClass :=
        (RootedTreeMultigraph.toIsoClass_eq_iff _ _).mpr ⟨(rootedIsoOfTreeIso φ u).symm⟩
      have hw : (H.toRooted (φ w)).toIsoClass = (G.toRooted w).toIsoClass :=
        (RootedTreeMultigraph.toIsoClass_eq_iff _ _).mpr ⟨(rootedIsoOfTreeIso φ w).symm⟩
      rw [hu, hw]

/-- Two finite unrooted tree-like multigraphs are isomorphic if and only if they have the same
Jordan-centroid canonical rooted class (Section 3.1 + Jordan centroid reduction). -/
theorem nonempty_iso_iff_canonicalRootedClass_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : TreeMultigraph V) (H : TreeMultigraph W) :
    Nonempty (G.Iso H) ↔ G.canonicalRootedClass = H.canonicalRootedClass := by
  constructor
  · rintro ⟨φ⟩; exact φ.canonicalRootedClass_eq.symm
  · intro hcan
    obtain ⟨rG, hrG⟩ := G.exists_root_canonicalRootedClass_eq
    obtain ⟨rH, hrH⟩ := H.exists_root_canonicalRootedClass_eq
    have heq : (G.toRooted rG).toIsoClass = (H.toRooted rH).toIsoClass := by
      rw [← hrG, ← hrH, hcan]
    obtain ⟨e⟩ := (RootedTreeMultigraph.toIsoClass_eq_iff _ _).mp heq
    have hG : (G.toRooted rG).toTreeMultigraph = G := G.toRooted_toTreeMultigraph rG
    have hH : (H.toRooted rH).toTreeMultigraph = H := H.toRooted_toTreeMultigraph rH
    exact ⟨hG ▸ hH ▸ e.toTreeMultigraphIso⟩

end UnrootedClassification

end TreeMultigraph

end Papers.arxiv_2510_22302
