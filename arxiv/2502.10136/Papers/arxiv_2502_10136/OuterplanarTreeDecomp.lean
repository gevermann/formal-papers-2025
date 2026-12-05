module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.OuterplanarFaces
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bounded-Diameter Tree Decompositions of Outerplanar Graphs

Constructs a tree decomposition whose bags induce connected subgraphs of bounded intrinsic
diameter (`BoundedDiamTreeDecomp`) for every finite connected outerplanar graph, matching the
tree-of-faces structure used in Section 5.1 (`\label{sec:outerplanar}`,
`main.tex`, line 395) of Tanja Dravec, Vesna Iršič Chenoweth, and
Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_10136.BoundedDiamTreeDecomp`: finite tree decomposition with nonempty
  adjacent bag intersections and connected bags of intrinsic extended diameter at most `R`.
* `Papers.arxiv_2502_10136.BoundedDiamTreeDecomp.mono`: monotonicity in the diameter bound `R`.
* `Papers.arxiv_2502_10136.Iso.boundedDiamTreeDecomp`: transport along graph isomorphisms.
* `Papers.arxiv_2502_10136.bridgeUnion` and
  `Papers.arxiv_2502_10136.isTree_bridgeUnion`: joining two trees along a single bridge edge
  preserves `IsTree`.
* `Papers.arxiv_2502_10136.BoundedDiamTreeDecomp.glue_separator`: gluing bounded-diameter tree
  decompositions across a separator contained in one bag on each side.
* `Papers.arxiv_2502_10136.exists_boundedDiamTreeDecomp_of_isOuterplanar`: every finite
  connected outerplanar graph admits a `BoundedDiamTreeDecomp` of diameter bound
  `max 1 (maxInnerFaceLen G / 2)`.

## Source correspondence

* Section 5.1 (`\label{sec:outerplanar}`, `main.tex:395`):
  `BoundedDiamTreeDecomp`, `exists_boundedDiamTreeDecomp_of_isOuterplanar`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Bounded-Diameter Tree Decompositions and Basic Transport -/

section BoundedDiamTreeDecompCore

variable {V W : Type*}

/-- A finite tree decomposition `(tree, bags)` of `G` with `0 < numBags` such that every tree
edge connects bags with nonempty intersection, and every bag `bags t` induces a connected subgraph
of intrinsic extended diameter at most `R`. -/
structure BoundedDiamTreeDecomp (G : SimpleGraph V) (R : ℕ) where
  /-- Number of bags in the decomposition tree. -/
  numBags : ℕ
  /-- The decomposition tree is nonempty. -/
  pos_numBags : 0 < numBags
  /-- Tree structure on `Fin numBags`. -/
  tree : SimpleGraph (Fin numBags)
  /-- Vertex bags indexed by `Fin numBags`. -/
  bags : Fin numBags → Set V
  /-- `(tree, bags)` is a valid tree decomposition of `G`. -/
  isTreeDecomp : G.IsTreeDecomposition tree bags
  /-- Adjacent bags intersect nontrivially. -/
  adj_inter_nonempty : ∀ ⦃s t : Fin numBags⦄, tree.Adj s t → (bags s ∩ bags t).Nonempty
  /-- Each bag induces a connected subgraph of `G`. -/
  bag_connected : ∀ t : Fin numBags, (G.induce (bags t)).Connected
  /-- Each bag has intrinsic extended diameter at most `R`. -/
  bag_edist_le : ∀ t : Fin numBags, ∀ x y : bags t, (G.induce (bags t)).edist x y ≤ R

/-- Monotonicity of `BoundedDiamTreeDecomp` in the diameter bound `R`. -/
def BoundedDiamTreeDecomp.mono {G : SimpleGraph V} {R₁ R₂ : ℕ}
    (D : BoundedDiamTreeDecomp G R₁) (hR : R₁ ≤ R₂) : BoundedDiamTreeDecomp G R₂ where
  numBags := D.numBags
  pos_numBags := D.pos_numBags
  tree := D.tree
  bags := D.bags
  isTreeDecomp := D.isTreeDecomp
  adj_inter_nonempty := D.adj_inter_nonempty
  bag_connected := D.bag_connected
  bag_edist_le := fun t x y ↦ (D.bag_edist_le t x y).trans (Nat.cast_le.mpr hR)

/-- Transport of a `BoundedDiamTreeDecomp` along a graph isomorphism `φ : G ≃g H`. -/
def Iso.boundedDiamTreeDecomp {G : SimpleGraph V} {H : SimpleGraph W} {R : ℕ}
    (φ : G ≃g H) (D : BoundedDiamTreeDecomp G R) : BoundedDiamTreeDecomp H R where
  numBags := D.numBags
  pos_numBags := D.pos_numBags
  tree := D.tree
  bags := fun t ↦ φ '' D.bags t
  isTreeDecomp := by
    refine ⟨D.isTreeDecomp.isTree, ?_, ?_, ?_⟩
    · ext w
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨t, ht⟩ := D.isTreeDecomp.exists_mem_of_vertex (φ.symm w)
      exact ⟨t, φ.symm w, ht, φ.apply_symm_apply w⟩
    · intro u v hadj
      obtain ⟨t, hu, hv⟩ := D.isTreeDecomp.exists_bag_of_adj (φ.symm.map_adj_iff.mpr hadj)
      exact ⟨t, ⟨φ.symm u, hu, φ.apply_symm_apply u⟩, ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩
    · intro w
      have hset : {t : Fin D.numBags | w ∈ φ '' D.bags t} =
          {t : Fin D.numBags | φ.symm w ∈ D.bags t} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
          fun h ↦ ⟨φ.symm w, h, φ.apply_symm_apply w⟩⟩
      change (D.tree.induce {t : Fin D.numBags | w ∈ φ '' D.bags t}).Preconnected
      rw [hset]
      exact D.isTreeDecomp.preconnected_fiber (φ.symm w)
  adj_inter_nonempty := fun s t hadj ↦ by
    obtain ⟨v, hvs, hvt⟩ := D.adj_inter_nonempty hadj
    exact ⟨φ v, ⟨v, hvs, rfl⟩, ⟨v, hvt, rfl⟩⟩
  bag_connected := fun t ↦ by
    let ψ : G.induce (D.bags t) ≃g H.induce (φ '' D.bags t) :=
      { toEquiv := Equiv.Set.image φ (D.bags t) φ.injective
        map_rel_iff' := by
          intro x y
          exact φ.map_rel_iff }
    exact ψ.connected_iff.mp (D.bag_connected t)
  bag_edist_le := fun t x y ↦ by
    let ψ : G.induce (D.bags t) ≃g H.induce (φ '' D.bags t) :=
      { toEquiv := Equiv.Set.image φ (D.bags t) φ.injective
        map_rel_iff' := by
          intro u v
          exact φ.map_rel_iff }
    rw [← ψ.apply_symm_apply x, ← ψ.apply_symm_apply y, ψ.edist_eq]
    exact D.bag_edist_le t _ _

private def singleBagTreeDecomp {G : SimpleGraph V} (hG : G.Connected) {R : ℕ}
    (hR : ∀ x y : V, G.edist x y ≤ R) : BoundedDiamTreeDecomp G R where
  numBags := 1
  pos_numBags := Nat.one_pos
  tree := ⊥
  bags := fun _ ↦ Set.univ
  isTreeDecomp := G.isTreeDecomposition_trivial
  adj_inter_nonempty := fun _ _ h ↦ False.elim h
  bag_connected := fun _ ↦ by
    let isoU : G ≃g G.induce (Set.univ : Set V) :=
      { toEquiv := (Equiv.Set.univ V).symm, map_rel_iff' := Iff.rfl }
    exact isoU.connected_iff.mp hG
  bag_edist_le := fun _ x y ↦ by
    let isoU : G ≃g G.induce (Set.univ : Set V) :=
      { toEquiv := (Equiv.Set.univ V).symm, map_rel_iff' := Iff.rfl }
    change (G.induce (Set.univ : Set V)).edist (isoU x.1) (isoU y.1) ≤ R
    rw [isoU.edist_eq]
    exact hR x.1 y.1

end BoundedDiamTreeDecompCore

/-! ### 2. Bridge Union of Trees and Separator Gluing -/

section BridgeUnionAndGluing

variable {I₁ I₂ V : Type*}

/-- Disjoint union of `T₁ : SimpleGraph I₁` and `T₂ : SimpleGraph I₂` joined by a single bridge
edge between `Sum.inl t₁` and `Sum.inr t₂`. -/
def bridgeUnion (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (t₁ : I₁) (t₂ : I₂) :
    SimpleGraph (I₁ ⊕ I₂) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => T₁.Adj a b
    | Sum.inr a, Sum.inr b => T₂.Adj a b
    | Sum.inl a, Sum.inr b => a = t₁ ∧ b = t₂
    | Sum.inr a, Sum.inl b => a = t₂ ∧ b = t₁
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact T₁.ne_of_adj h rfl
    · exact T₂.ne_of_adj h rfl⟩

private lemma bridge_edge_mem_edges_of_inl_inr {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {t₁ : I₁} {t₂ : I₂} {u v : I₁ ⊕ I₂} (w : (bridgeUnion T₁ T₂ t₁ t₂).Walk u v)
    (hu : ∃ a, u = Sum.inl a) (hv : ∃ b, v = Sum.inr b) :
    s(Sum.inl t₁, Sum.inr t₂) ∈ w.edges := by
  induction w with
  | nil =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact False.elim (Sum.inl_ne_inr (ha.symm.trans hb))
  | @cons x y z hxy w' ih =>
    obtain ⟨a, rfl⟩ := hu
    rcases y with y₁ | y₂
    · exact List.mem_cons_of_mem _ (ih ⟨y₁, rfl⟩ hv)
    · obtain ⟨rfl, rfl⟩ : a = t₁ ∧ y₂ = t₂ := hxy
      exact List.mem_cons_self

private lemma bridge_edge_mem_edges_of_inr_inl {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {t₁ : I₁} {t₂ : I₂} {u v : I₁ ⊕ I₂} (w : (bridgeUnion T₁ T₂ t₁ t₂).Walk u v)
    (hu : ∃ a, u = Sum.inr a) (hv : ∃ b, v = Sum.inl b) :
    s(Sum.inl t₁, Sum.inr t₂) ∈ w.edges := by
  have hmem := bridge_edge_mem_edges_of_inl_inr w.reverse hv hu
  rwa [Walk.edges_reverse, List.mem_reverse] at hmem

private lemma isAcyclic_induce_range_sum_inl {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₁ : T₁.IsTree) (t₁ : I₁) (t₂ : I₂) {v : I₁ ⊕ I₂}
    {c : (bridgeUnion T₁ T₂ t₁ t₂).Walk v v} (hc : c.IsCycle)
    (hno : ∀ y ∈ c.support, ∀ b : I₂, y ≠ Sum.inr b) : False := by
  let T := bridgeUnion T₁ T₂ t₁ t₂
  let S : Set (I₁ ⊕ I₂) := Set.range Sum.inl
  have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    rcases z with a | b
    · exact ⟨a, rfl⟩
    · exact False.elim (hno (Sum.inr b) hz b rfl)
  let cS := c.induce S hsub
  have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
  let g : T.induce S →g T₁ :=
    { toFun := fun z ↦ z.2.choose
      map_rel' := fun {z₁ z₂} hadj ↦ by
        have h1 := z₁.2.choose_spec
        have h2 := z₂.2.choose_spec
        change T.Adj z₁.1 z₂.1 at hadj
        rw [← h1, ← h2] at hadj
        exact hadj }
  have hginj : Function.Injective g := fun z₁ z₂ heq ↦ Subtype.ext <|
    z₁.2.choose_spec.symm.trans ((congrArg Sum.inl heq).trans z₂.2.choose_spec)
  exact hT₁.isAcyclic (cS.map g) (hcS.map hginj)

private lemma isAcyclic_induce_range_sum_inr {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₂ : T₂.IsTree) (t₁ : I₁) (t₂ : I₂) {v : I₁ ⊕ I₂}
    {c : (bridgeUnion T₁ T₂ t₁ t₂).Walk v v} (hc : c.IsCycle)
    (hno : ∀ x ∈ c.support, ∀ a : I₁, x ≠ Sum.inl a) : False := by
  let T := bridgeUnion T₁ T₂ t₁ t₂
  let S : Set (I₁ ⊕ I₂) := Set.range Sum.inr
  have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    rcases z with a | b
    · exact False.elim (hno (Sum.inl a) hz a rfl)
    · exact ⟨b, rfl⟩
  let cS := c.induce S hsub
  have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
  let g : T.induce S →g T₂ :=
    { toFun := fun z ↦ z.2.choose
      map_rel' := fun {z₁ z₂} hadj ↦ by
        have h1 := z₁.2.choose_spec
        have h2 := z₂.2.choose_spec
        change T.Adj z₁.1 z₂.1 at hadj
        rw [← h1, ← h2] at hadj
        exact hadj }
  have hginj : Function.Injective g := fun z₁ z₂ heq ↦ Subtype.ext <|
    z₁.2.choose_spec.symm.trans ((congrArg Sum.inr heq).trans z₂.2.choose_spec)
  exact hT₂.isAcyclic (cS.map g) (hcS.map hginj)

/-- Joining two trees `T₁` and `T₂` by a single bridge edge `Sum.inl t₁ ~ Sum.inr t₂` yields a
tree on `I₁ ⊕ I₂`. -/
theorem isTree_bridgeUnion {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (t₁ : I₁) (t₂ : I₂) :
    (bridgeUnion T₁ T₂ t₁ t₂).IsTree := by
  classical
  let T := bridgeUnion T₁ T₂ t₁ t₂
  let f₁ : T₁ →g T := { toFun := Sum.inl, map_rel' := id }
  let f₂ : T₂ →g T := { toFun := Sum.inr, map_rel' := id }
  refine ⟨?_, ?_⟩
  · have to_bridge : ∀ x : I₁ ⊕ I₂, T.Reachable (Sum.inl t₁) x := by
      rintro (a | b)
      · exact (hT₁.connected t₁ a).map f₁
      · have hbr : T.Adj (Sum.inl t₁) (Sum.inr t₂) := ⟨rfl, rfl⟩
        exact hbr.reachable.trans ((hT₂.connected t₂ b).map f₂)
    exact (connected_iff _).mpr
      ⟨fun x y ↦ (to_bridge x).symm.trans (to_bridge y), ⟨Sum.inl t₁⟩⟩
  · intro v c hc
    by_cases hR : ∃ y ∈ c.support, ∃ b, y = Sum.inr b
    · by_cases hL : ∃ x ∈ c.support, ∃ a, x = Sum.inl a
      · obtain ⟨x, hx, a, rfl⟩ := hL
        let c' := c.rotate (Sum.inl a) hx
        have hc' : c'.IsCycle := (Walk.isCycle_rotate hx).mpr hc
        obtain ⟨y, hy, b, rfl⟩ := hR
        have hy' : Sum.inr b ∈ c'.support := (Walk.mem_support_rotate_iff c _ hx).mpr hy
        let w₁ := c'.takeUntil (Sum.inr b) hy'
        let w₂ := c'.dropUntil (Sum.inr b) hy'
        have hm₁ : s(Sum.inl t₁, Sum.inr t₂) ∈ w₁.edges :=
          bridge_edge_mem_edges_of_inl_inr w₁ ⟨a, rfl⟩ ⟨b, rfl⟩
        have hm₂ : s(Sum.inl t₁, Sum.inr t₂) ∈ w₂.edges :=
          bridge_edge_mem_edges_of_inr_inl w₂ ⟨b, rfl⟩ ⟨a, rfl⟩
        have hnd : c'.edges.Nodup := hc'.isTrail.edges_nodup
        have hedges : c'.edges = w₁.edges ++ w₂.edges := by
          have hs := congrArg Walk.edges (c'.take_spec hy').symm
          rwa [Walk.edges_append] at hs
        rw [hedges, List.nodup_append] at hnd
        exact hnd.2.2 _ hm₁ _ hm₂ rfl
      · push Not at hL
        exact isAcyclic_induce_range_sum_inr hT₂ t₁ t₂ hc hL
    · push Not at hR
      exact isAcyclic_induce_range_sum_inl hT₁ t₁ t₂ hc hR

private noncomputable def glueBagIso (G : SimpleGraph V) (S : Set V) (B : Set S) :
    (G.induce S).induce B ≃g G.induce (Subtype.val '' B) :=
  { toEquiv := Equiv.Set.image Subtype.val B Subtype.val_injective
    map_rel_iff' := Iff.rfl }

private lemma edist_induce_eq_of_eq {G : SimpleGraph V} {A B : Set V} (hAB : A = B) (x y : A) :
    (G.induce A).edist x y = (G.induce B).edist ⟨x.1, hAB ▸ x.2⟩ ⟨y.1, hAB ▸ y.2⟩ := by
  subst hAB; rfl

/-- **Separator gluing for bounded-diameter tree decompositions**: if `S₁ ∪ S₂ = Set.univ`, no
edge of `G` joins `S₁ \ S₂` to `S₂ \ S₁`, `S₁ ∩ S₂` is nonempty, and `S₁ ∩ S₂` lies inside some
bag `t₁` of `D₁` and some bag `t₂` of `D₂`, then `G` admits a `BoundedDiamTreeDecomp G R`. -/
noncomputable def BoundedDiamTreeDecomp.glue_separator {G : SimpleGraph V} {R : ℕ}
    {S₁ S₂ : Set V} (D₁ : BoundedDiamTreeDecomp (G.induce S₁) R)
    (D₂ : BoundedDiamTreeDecomp (G.induce S₂) R)
    (hcov : S₁ ∪ S₂ = Set.univ)
    (hno_cross : ∀ x ∈ S₁ \ S₂, ∀ y ∈ S₂ \ S₁, ¬ G.Adj x y)
    (hinter : (S₁ ∩ S₂).Nonempty)
    (t₁ : Fin D₁.numBags) (t₂ : Fin D₂.numBags)
    (ht₁ : S₁ ∩ S₂ ⊆ Subtype.val '' D₁.bags t₁)
    (ht₂ : S₁ ∩ S₂ ⊆ Subtype.val '' D₂.bags t₂) :
    BoundedDiamTreeDecomp G R :=
  let T_sum := bridgeUnion D₁.tree D₂.tree t₁ t₂
  let X_sum : Fin D₁.numBags ⊕ Fin D₂.numBags → Set V := fun
    | Sum.inl i => Subtype.val '' D₁.bags i
    | Sum.inr j => Subtype.val '' D₂.bags j
  let eSum : Fin D₁.numBags ⊕ Fin D₂.numBags ≃ Fin (D₁.numBags + D₂.numBags) := finSumFinEquiv
  let T : SimpleGraph (Fin (D₁.numBags + D₂.numBags)) := T_sum.comap eSum.symm.toEmbedding
  let X : Fin (D₁.numBags + D₂.numBags) → Set V := X_sum ∘ eSum.symm
  { numBags := D₁.numBags + D₂.numBags
    pos_numBags := Nat.add_pos_left D₁.pos_numBags D₂.numBags
    tree := T
    bags := X
    isTreeDecomp := by
      have hTD_sum : G.IsTreeDecomposition T_sum X_sum := by
        refine ⟨isTree_bridgeUnion D₁.isTreeDecomp.isTree D₂.isTreeDecomp.isTree t₁ t₂,
          ?_, ?_, ?_⟩
        · ext v
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases (Set.ext_iff.mp hcov v).mpr trivial with hv₁ | hv₂
          · obtain ⟨i, hi⟩ := D₁.isTreeDecomp.exists_mem_of_vertex ⟨v, hv₁⟩
            exact ⟨Sum.inl i, ⟨v, hv₁⟩, hi, rfl⟩
          · obtain ⟨j, hj⟩ := D₂.isTreeDecomp.exists_mem_of_vertex ⟨v, hv₂⟩
            exact ⟨Sum.inr j, ⟨v, hv₂⟩, hj, rfl⟩
        · intro u v hadj
          by_cases hu₁ : u ∈ S₁ <;> by_cases hv₁ : v ∈ S₁
          · obtain ⟨i, hi_u, hi_v⟩ :=
              D₁.isTreeDecomp.exists_bag_of_adj (u := ⟨u, hu₁⟩) (v := ⟨v, hv₁⟩) hadj
            exact ⟨Sum.inl i, ⟨⟨u, hu₁⟩, hi_u, rfl⟩, ⟨⟨v, hv₁⟩, hi_v, rfl⟩⟩
          · have hv₂ : v ∈ S₂ := ((Set.ext_iff.mp hcov v).mpr trivial).resolve_left hv₁
            have hu₂ : u ∈ S₂ := by
              by_contra hu₂; exact hno_cross u ⟨hu₁, hu₂⟩ v ⟨hv₂, hv₁⟩ hadj
            obtain ⟨j, hj_u, hj_v⟩ :=
              D₂.isTreeDecomp.exists_bag_of_adj (u := ⟨u, hu₂⟩) (v := ⟨v, hv₂⟩) hadj
            exact ⟨Sum.inr j, ⟨⟨u, hu₂⟩, hj_u, rfl⟩, ⟨⟨v, hv₂⟩, hj_v, rfl⟩⟩
          · have hu₂ : u ∈ S₂ := ((Set.ext_iff.mp hcov u).mpr trivial).resolve_left hu₁
            have hv₂ : v ∈ S₂ := by
              by_contra hv₂; exact hno_cross v ⟨hv₁, hv₂⟩ u ⟨hu₂, hu₁⟩ hadj.symm
            obtain ⟨j, hj_u, hj_v⟩ :=
              D₂.isTreeDecomp.exists_bag_of_adj (u := ⟨u, hu₂⟩) (v := ⟨v, hv₂⟩) hadj
            exact ⟨Sum.inr j, ⟨⟨u, hu₂⟩, hj_u, rfl⟩, ⟨⟨v, hv₂⟩, hj_v, rfl⟩⟩
          · have hu₂ : u ∈ S₂ := ((Set.ext_iff.mp hcov u).mpr trivial).resolve_left hu₁
            have hv₂ : v ∈ S₂ := ((Set.ext_iff.mp hcov v).mpr trivial).resolve_left hv₁
            obtain ⟨j, hj_u, hj_v⟩ :=
              D₂.isTreeDecomp.exists_bag_of_adj (u := ⟨u, hu₂⟩) (v := ⟨v, hv₂⟩) hadj
            exact ⟨Sum.inr j, ⟨⟨u, hu₂⟩, hj_u, rfl⟩, ⟨⟨v, hv₂⟩, hj_v, rfl⟩⟩
        · intro v
          let reach_inl : ∀ (hv : v ∈ S₁) {i₁ i₂ : Fin D₁.numBags},
              (hi₁ : v ∈ X_sum (Sum.inl i₁)) → (hi₂ : v ∈ X_sum (Sum.inl i₂)) →
              (T_sum.induce {s | v ∈ X_sum s}).Reachable ⟨Sum.inl i₁, hi₁⟩ ⟨Sum.inl i₂, hi₂⟩ :=
            fun hv i₁ i₂ hi₁ hi₂ ↦ by
              have hm₁ : ⟨v, hv⟩ ∈ D₁.bags i₁ := by obtain ⟨⟨x, hx⟩, hB, rfl⟩ := hi₁; exact hB
              have hm₂ : ⟨v, hv⟩ ∈ D₁.bags i₂ := by obtain ⟨⟨x, hx⟩, hB, rfl⟩ := hi₂; exact hB
              obtain ⟨p⟩ := D₁.isTreeDecomp.preconnected_fiber ⟨v, hv⟩ ⟨i₁, hm₁⟩ ⟨i₂, hm₂⟩
              let φ : D₁.tree.induce {i | ⟨v, hv⟩ ∈ D₁.bags i} →g
                  T_sum.induce {s | v ∈ X_sum s} :=
                { toFun := fun z ↦ ⟨Sum.inl z.1, ⟨⟨v, hv⟩, z.2, rfl⟩⟩
                  map_rel' := fun h ↦ h }
              exact ⟨p.map φ⟩
          let reach_inr : ∀ (hv : v ∈ S₂) {j₁ j₂ : Fin D₂.numBags},
              (hj₁ : v ∈ X_sum (Sum.inr j₁)) → (hj₂ : v ∈ X_sum (Sum.inr j₂)) →
              (T_sum.induce {s | v ∈ X_sum s}).Reachable ⟨Sum.inr j₁, hj₁⟩ ⟨Sum.inr j₂, hj₂⟩ :=
            fun hv j₁ j₂ hj₁ hj₂ ↦ by
              have hm₁ : ⟨v, hv⟩ ∈ D₂.bags j₁ := by obtain ⟨⟨x, hx⟩, hB, rfl⟩ := hj₁; exact hB
              have hm₂ : ⟨v, hv⟩ ∈ D₂.bags j₂ := by obtain ⟨⟨x, hx⟩, hB, rfl⟩ := hj₂; exact hB
              obtain ⟨p⟩ := D₂.isTreeDecomp.preconnected_fiber ⟨v, hv⟩ ⟨j₁, hm₁⟩ ⟨j₂, hm₂⟩
              let φ : D₂.tree.induce {j | ⟨v, hv⟩ ∈ D₂.bags j} →g
                  T_sum.induce {s | v ∈ X_sum s} :=
                { toFun := fun z ↦ ⟨Sum.inr z.1, ⟨⟨v, hv⟩, z.2, rfl⟩⟩
                  map_rel' := fun h ↦ h }
              exact ⟨p.map φ⟩
          by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂
          · have ht₁m : v ∈ X_sum (Sum.inl t₁) := ht₁ ⟨hv₁, hv₂⟩
            have ht₂m : v ∈ X_sum (Sum.inr t₂) := ht₂ ⟨hv₁, hv₂⟩
            have hbr : (T_sum.induce {s | v ∈ X_sum s}).Adj
                ⟨Sum.inl t₁, ht₁m⟩ ⟨Sum.inr t₂, ht₂m⟩ := ⟨rfl, rfl⟩
            have to_t₁ : ∀ s : {s | v ∈ X_sum s},
                (T_sum.induce {s | v ∈ X_sum s}).Reachable ⟨Sum.inl t₁, ht₁m⟩ s := by
              rintro ⟨i | j, hs⟩
              · exact reach_inl hv₁ ht₁m hs
              · exact hbr.reachable.trans (reach_inr hv₂ ht₂m hs)
            exact fun a b ↦ (to_t₁ a).symm.trans (to_t₁ b)
          · rintro ⟨i₁ | j₁, h₁⟩ ⟨i₂ | j₂, h₂⟩
            · exact reach_inl hv₁ h₁ h₂
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₂; exact absurd hx hv₂
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₁; exact absurd hx hv₂
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₁; exact absurd hx hv₂
          · rintro ⟨i₁ | j₁, h₁⟩ ⟨i₂ | j₂, h₂⟩
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₁; exact absurd hx hv₁
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₁; exact absurd hx hv₁
            · obtain ⟨⟨x, hx⟩, _, rfl⟩ := h₂; exact absurd hx hv₁
            · exact reach_inr hv₂ h₁ h₂
          · exfalso
            rcases (Set.ext_iff.mp hcov v).mpr trivial with h | h
            exacts [hv₁ h, hv₂ h]
      let isoT : T ≃g T_sum := { toEquiv := eSum.symm, map_rel_iff' := Iff.rfl }
      exact hTD_sum.comap_treeIso isoT
    adj_inter_nonempty := fun s t hadj ↦ by
      change T_sum.Adj (eSum.symm s) (eSum.symm t) at hadj
      change (X_sum (eSum.symm s) ∩ X_sum (eSum.symm t)).Nonempty
      rcases hs : eSum.symm s with i | j <;> rcases ht : eSum.symm t with i' | j' <;>
        rw [hs, ht] at hadj
      · obtain ⟨x, hx₁, hx₂⟩ := D₁.adj_inter_nonempty hadj
        exact ⟨x.1, ⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := hadj
        obtain ⟨v, hv⟩ := hinter
        exact ⟨v, ht₁ hv, ht₂ hv⟩
      · obtain ⟨rfl, rfl⟩ := hadj
        obtain ⟨v, hv⟩ := hinter
        exact ⟨v, ht₂ hv, ht₁ hv⟩
      · obtain ⟨x, hx₁, hx₂⟩ := D₂.adj_inter_nonempty hadj
        exact ⟨x.1, ⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    bag_connected := fun s ↦ by
      change (G.induce (X_sum (eSum.symm s))).Connected
      rcases eSum.symm s with i | j
      · exact (glueBagIso G S₁ (D₁.bags i)).connected_iff.mp (D₁.bag_connected i)
      · exact (glueBagIso G S₂ (D₂.bags j)).connected_iff.mp (D₂.bag_connected j)
    bag_edist_le := fun s x y ↦ by
      rcases hs : eSum.symm s with i | j
      · have hX : X s = Subtype.val '' D₁.bags i := by simp [X, X_sum, hs]
        let iso := glueBagIso G S₁ (D₁.bags i)
        rw [edist_induce_eq_of_eq hX x y, ← iso.apply_symm_apply ⟨x.1, hX ▸ x.2⟩,
          ← iso.apply_symm_apply ⟨y.1, hX ▸ y.2⟩, iso.edist_eq]
        exact D₁.bag_edist_le i _ _
      · have hX : X s = Subtype.val '' D₂.bags j := by simp [X, X_sum, hs]
        let iso := glueBagIso G S₂ (D₂.bags j)
        rw [edist_induce_eq_of_eq hX x y, ← iso.apply_symm_apply ⟨x.1, hX ▸ x.2⟩,
          ← iso.apply_symm_apply ⟨y.1, hX ▸ y.2⟩, iso.edist_eq]
        exact D₂.bag_edist_le j _ _ }

end BridgeUnionAndGluing

/-! ### 3. Existence of Bounded-Diameter Tree Decompositions for Outerplanar Graphs -/

section OuterplanarExistence

variable {V W : Type*}

private lemma maxInnerFaceLen_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] : maxInnerFaceLen (G.induce S) ≤ maxInnerFaceLen G := by
  classical
  rw [maxInnerFaceLen_def]
  refine Finset.sup_le fun T hT ↦ ?_
  have hmap := (Finset.mem_filter.mp hT).2.map_embedding (Embedding.induce S)
  simpa using hmap.card_le_maxInnerFaceLen

private lemma maxInnerFaceLen_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : maxInnerFaceLen G = maxInnerFaceLen H := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxInnerFaceLen_def]
    refine Finset.sup_le fun T hT ↦ ?_
    simpa using ((Iso.isInnerFace_iff φ T).mpr (Finset.mem_filter.mp hT).2).card_le_maxInnerFaceLen
  · rw [maxInnerFaceLen_def]
    refine Finset.sup_le fun T hT ↦ ?_
    simpa using
      ((Iso.isInnerFace_iff φ.symm T).mpr (Finset.mem_filter.mp hT).2).card_le_maxInnerFaceLen

private lemma edist_le_one_of_card_le_two [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hle : Fintype.card V ≤ 2) (x y : V) : G.edist x y ≤ 1 := by
  obtain ⟨p, hp_path, _⟩ := hG.exists_path_of_dist x y
  have hsupp := hp_path.support_nodup.length_le_card
  have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
  have hp1 : p.length ≤ 1 := by omega
  exact (SimpleGraph.edist_le p).trans (Nat.cast_le.mpr hp1)

private lemma connected_induce_interval {N : ℕ} {H : SimpleGraph (Fin N)}
    (hNI : H.IsNoncrossingInterval) {a b : Fin N} (hab : a ≤ b) :
    (H.induce {x : Fin N | a ≤ x ∧ x ≤ b}).Connected := by
  let S : Set (Fin N) := {x | a ≤ x ∧ x ≤ b}
  have ha : a ∈ S := ⟨le_rfl, hab⟩
  let _ : Nonempty S := ⟨⟨a, ha⟩⟩
  have to_a : ∀ k : ℕ, ∀ (hk : a.val + k ≤ b.val),
      (H.induce S).Reachable ⟨a, ha⟩
        ⟨⟨a.val + k, by have := b.isLt; omega⟩,
          ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; exact hk)⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨⟨a.val + 0, by have := b.isLt; omega⟩,
          ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; exact hk)⟩⟩ : S) =
          ⟨a, ha⟩ := Subtype.ext (Fin.ext (by simp))
      rw [heq]
    | succ k ih =>
      intro hk
      have hlt : a.val + k + 1 < N := by have := b.isLt; omega
      have hadj : H.Adj ⟨a.val + k, by omega⟩ ⟨a.val + k + 1, hlt⟩ := by
        simpa using hNI.adj_succ ⟨a.val + k, by omega⟩ (by dsimp; omega)
      exact (ih (by omega)).trans (Adj.reachable (G := H.induce S) hadj)
  refine ⟨fun x y ↦ ?_⟩
  have reach_a : ∀ z : S, (H.induce S).Reachable ⟨a, ha⟩ z := fun ⟨z, hz1, hz2⟩ ↦ by
    have h1 := to_a (z.val - a.val) (by rw [Fin.le_def] at hz1 hz2; omega)
    have heq : (⟨⟨a.val + (z.val - a.val), by have := b.isLt; omega⟩,
        ⟨Fin.le_def.mpr (by dsimp; rw [Fin.le_def] at hz1; omega),
          Fin.le_def.mpr (by dsimp; rw [Fin.le_def] at hz1 hz2; omega)⟩⟩ : S) =
        ⟨z, hz1, hz2⟩ :=
      Subtype.ext (Fin.ext (by dsimp; rw [Fin.le_def] at hz1; omega))
    exact heq ▸ h1
  exact (reach_a x).symm.trans (reach_a y)

private lemma connected_induce_compl_interval {N : ℕ} {H : SimpleGraph (Fin N)}
    (hNI : H.IsNoncrossingInterval) (hroot : H.Adj ⟨0, by have := hNI.two_le; omega⟩
      ⟨N - 1, by have := hNI.two_le; omega⟩)
    (a b : Fin N) :
    (H.induce {x : Fin N | x ≤ a ∨ b ≤ x}).Connected := by
  have hN2 := hNI.two_le
  let S : Set (Fin N) := {x | x ≤ a ∨ b ≤ x}
  let v₀ : Fin N := ⟨0, by omega⟩
  let vm : Fin N := ⟨N - 1, by omega⟩
  have hv₀ : v₀ ∈ S := Or.inl (Fin.le_def.mpr (Nat.zero_le a.val))
  have hvm : vm ∈ S := Or.inr (Fin.le_def.mpr (by dsimp [vm]; have := b.isLt; omega))
  let _ : Nonempty S := ⟨⟨v₀, hv₀⟩⟩
  have from_zero : ∀ k : ℕ, ∀ (hk : k ≤ a.val),
      (H.induce S).Reachable ⟨v₀, hv₀⟩
        ⟨⟨k, by have := a.isLt; omega⟩, Or.inl (Fin.le_def.mpr (by dsimp; exact hk))⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨⟨0, by have := a.isLt; omega⟩,
          Or.inl (Fin.le_def.mpr (by dsimp; exact hk))⟩ : S) = ⟨v₀, hv₀⟩ := Subtype.ext rfl
      rw [heq]
    | succ k ih =>
      intro hk
      have hadj : H.Adj ⟨k, by have := a.isLt; omega⟩ ⟨k + 1, by have := a.isLt; omega⟩ := by
        simpa using hNI.adj_succ ⟨k, by have := a.isLt; omega⟩
          (by dsimp; have := a.isLt; omega)
      exact (ih (by omega)).trans (Adj.reachable (G := H.induce S) hadj)
  have to_last : ∀ k : ℕ, ∀ (hk : k ≤ N - 1 - b.val),
      (H.induce S).Reachable
        ⟨⟨N - 1 - k, by omega⟩, Or.inr (Fin.le_def.mpr (by dsimp; omega))⟩ ⟨vm, hvm⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨⟨N - 1 - 0, by omega⟩, Or.inr (Fin.le_def.mpr (by dsimp; omega))⟩ : S) =
          ⟨vm, hvm⟩ := Subtype.ext (Fin.ext (by simp [vm]))
      rw [heq]
    | succ k ih =>
      intro hk
      have hadj : (H.induce S).Adj
          ⟨⟨N - 1 - (k + 1), by omega⟩, Or.inr (Fin.le_def.mpr (by dsimp; omega))⟩
          ⟨⟨N - 1 - k, by omega⟩, Or.inr (Fin.le_def.mpr (by dsimp; omega))⟩ := by
        change H.Adj ⟨N - 1 - (k + 1), by omega⟩ ⟨N - 1 - k, by omega⟩
        have hstep := hNI.adj_succ ⟨N - 1 - (k + 1), by omega⟩ (by dsimp; omega)
        have hmk : (⟨N - 1 - (k + 1) + 1, by omega⟩ : Fin N) = ⟨N - 1 - k, by omega⟩ :=
          Fin.ext (by change N - 1 - (k + 1) + 1 = N - 1 - k; omega)
        rwa [hmk] at hstep
      exact (Adj.reachable hadj).trans (ih (by omega))
  have reach_v₀ : ∀ z : S, (H.induce S).Reachable ⟨v₀, hv₀⟩ z := by
    rintro ⟨z, hz | hz⟩
    · have h1 := from_zero z.val hz
      have heq : (⟨⟨z.val, z.isLt⟩, Or.inl hz⟩ : S) = ⟨z, Or.inl hz⟩ := rfl
      exact heq ▸ h1
    · have h1 := to_last (N - 1 - z.val) (by rw [Fin.le_def] at hz; omega)
      have heq : (⟨⟨N - 1 - (N - 1 - z.val), by omega⟩,
          Or.inr (Fin.le_def.mpr (by dsimp; rw [Fin.le_def] at hz; have := z.isLt; omega))⟩ :
          S) = ⟨z, Or.inr hz⟩ :=
        Subtype.ext (Fin.ext (by dsimp; have := z.isLt; omega))
      have hbr : (H.induce S).Reachable ⟨v₀, hv₀⟩ ⟨vm, hvm⟩ := Adj.reachable hroot
      exact hbr.trans (heq ▸ h1).symm
  exact ⟨fun x y ↦ (reach_v₀ x).symm.trans (reach_v₀ y)⟩

private def cycleGraphCongr {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h; exact { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }

private lemma exists_boundedDiamTreeDecomp_of_isOuterplanar_aux :
    ∀ (n : ℕ) {V : Type} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V}, G.Connected → G.IsOuterplanar →
        Nonempty (BoundedDiamTreeDecomp G (max 1 (maxInnerFaceLen G / 2))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G hG hO
    classical
    let _ : Nonempty V := hG.nonempty
    by_cases hn2 : n ≤ 2
    · exact ⟨(singleBagTreeDecomp hG fun x y ↦
        edist_le_one_of_card_le_two hG (hcard ▸ hn2) x y).mono (le_max_left _ _)⟩
    · by_cases hcut : ∃ v : V, G.IsCutVertex v
      · obtain ⟨v, hv⟩ := hcut
        obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hnc, hconn12⟩ := hv.exists_vertex_cut_union
        obtain ⟨hconn₁, hconn₂⟩ := hconn12 hG
        have hnc' : ∀ x ∈ S₁ \ S₂, ∀ y ∈ S₂ \ S₁, ¬ G.Adj x y := fun x hx y hy ↦ by
          have hxv : x ≠ v := fun h ↦ hx.2 (h ▸ (Set.ext_iff.mp hint v |>.mpr rfl).2)
          have hyv : y ≠ v := fun h ↦ hy.2 (h ▸ (Set.ext_iff.mp hint v |>.mpr rfl).1)
          exact hnc x ⟨hx.1, hxv⟩ y ⟨hy.1, hyv⟩
        let _ : Fintype S₁ := Fintype.ofFinite S₁
        let _ : Fintype S₂ := Fintype.ofFinite S₂
        have hlt₁ : Fintype.card S₁ < n := by
          obtain ⟨y, hy₂, hyv⟩ := hne₂
          have hy₁ : y ∉ S₁ := fun hy₁ ↦ hyv (Set.mem_singleton_iff.mp (hint ▸ ⟨hy₁, hy₂⟩))
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
            (b := y) fun ⟨⟨z, hz⟩, hzeq⟩ ↦ hy₁ (by dsimp at hzeq; rw [← hzeq]; exact hz)
        have hlt₂ : Fintype.card S₂ < n := by
          obtain ⟨x, hx₁, hxv⟩ := hne₁
          have hx₂ : x ∉ S₂ := fun hx₂ ↦ hxv (Set.mem_singleton_iff.mp (hint ▸ ⟨hx₁, hx₂⟩))
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
            (b := x) fun ⟨⟨z, hz⟩, hzeq⟩ ↦ hx₂ (by dsimp at hzeq; rw [← hzeq]; exact hz)
        obtain ⟨D₁⟩ := ih (Fintype.card S₁) hlt₁ rfl hconn₁ (hO.induce S₁)
        obtain ⟨D₂⟩ := ih (Fintype.card S₂) hlt₂ rfl hconn₂ (hO.induce S₂)
        let R := max 1 (maxInnerFaceLen G / 2)
        have hR₁ : max 1 (maxInnerFaceLen (G.induce S₁) / 2) ≤ R :=
          max_le_max_left 1 (Nat.div_le_div_right (maxInnerFaceLen_induce_le G S₁))
        have hR₂ : max 1 (maxInnerFaceLen (G.induce S₂) / 2) ≤ R :=
          max_le_max_left 1 (Nat.div_le_div_right (maxInnerFaceLen_induce_le G S₂))
        have hv₁ : v ∈ S₁ := (Set.ext_iff.mp hint v |>.mpr rfl).1
        have hv₂ : v ∈ S₂ := (Set.ext_iff.mp hint v |>.mpr rfl).2
        obtain ⟨t₁, ht₁⟩ := D₁.isTreeDecomp.exists_mem_of_vertex ⟨v, hv₁⟩
        obtain ⟨t₂, ht₂⟩ := D₂.isTreeDecomp.exists_mem_of_vertex ⟨v, hv₂⟩
        refine ⟨(D₁.mono hR₁).glue_separator (D₂.mono hR₂) hcov hnc' ⟨v, hv₁, hv₂⟩ t₁ t₂ ?_ ?_⟩
        · intro x hx; rw [hint, Set.mem_singleton_iff] at hx; exact ⟨⟨v, hv₁⟩, ht₁, hx.symm⟩
        · intro x hx; rw [hint, Set.mem_singleton_iff] at hx; exact ⟨⟨v, hv₂⟩, ht₂, hx.symm⟩
      · push Not at hcut
        have hN3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card, hcard]; omega
        let N := Nat.card V
        have hN_eq : N = n := (Nat.card_eq_fintype_card).trans hcard
        obtain ⟨e, _, hNI, hroot⟩ := hO.exists_noncrossingInterval_equiv_of_not_isCutVertex
          hG hcut hN3 (Classical.arbitrary V)
        let H := G.comap e.toEmbedding
        let φ : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
        have hH_O : H.IsOuterplanar := hNI.hasNoncrossingEdges.isOuterplanar
        have hH_conn : H.Connected := φ.connected_iff.mpr hG
        have hH_max : maxInnerFaceLen H = maxInnerFaceLen G := maxInnerFaceLen_iso_eq φ
        rw [← hH_max]
        suffices Nonempty (BoundedDiamTreeDecomp H (max 1 (maxInnerFaceLen H / 2))) from
          ⟨Iso.boundedDiamTreeDecomp φ this.some⟩
        by_cases hch : H.IsChordlessInterval
        · have hH_eq : H = cycleGraph N :=
            hNI.eq_cycleGraph_of_isChordlessInterval hN3 hch hroot
          have hface : IsInnerFace H Finset.univ := by
            refine ⟨by simpa using hN3, ?_⟩
            let eU : ↥((Finset.univ : Finset (Fin N)) : Set (Fin N)) ≃ Fin N :=
              { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩,
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
            let isoN : H.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N)) ≃g
                cycleGraph N :=
              { toEquiv := eU
                map_rel_iff' := fun {x y} ↦ by
                  change (cycleGraph N).Adj x.1 y.1 ↔ H.Adj x.1 y.1
                  rw [hH_eq] }
            exact ⟨isoN.trans (cycleGraphCongr (Finset.card_fin N).symm)⟩
          have hN_le : N ≤ maxInnerFaceLen H := by
            have hle := hface.card_le_maxInnerFaceLen; rwa [Finset.card_fin] at hle
          refine ⟨(singleBagTreeDecomp hH_conn (R := N / 2) fun x y ↦ ?_).mono
            (le_trans (Nat.div_le_div_right hN_le) (le_max_right 1 _))⟩
          rw [hH_eq, SimpleGraph.edist_cycleGraph, Nat.cast_le]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hsum : (x - y).val + (y - x).val = N := by
              have hnz : x - y ≠ 0 := sub_ne_zero.mpr hxy
              rw [show y - x = -(x - y) from (neg_sub x y).symm, Fin.val_neg,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnz)]
              have hlt := (x - y).isLt; omega
            omega
        · rw [SimpleGraph.isChordlessInterval_iff] at hch
          push Not at hch
          obtain ⟨a, b, hab_gap, hab_not, hab_adj⟩ := hch
          let S₁ : Set (Fin N) := {x | a ≤ x ∧ x ≤ b}
          let S₂ : Set (Fin N) := {x | x ≤ a ∨ b ≤ x}
          have hcov : S₁ ∪ S₂ = Set.univ := by
            ext x; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            omega
          have hint : S₁ ∩ S₂ = {a, b} := by
            ext x
            simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            exact ⟨fun ⟨⟨hax, hxb⟩, hx⟩ ↦
                hx.elim (fun hx ↦ Or.inl (le_antisymm hx hax))
                  (fun hx ↦ Or.inr (le_antisymm hxb hx)),
              fun h ↦ h.elim (fun h ↦ ⟨⟨h ▸ le_rfl, h ▸ (Fin.le_def.mpr (by omega))⟩,
                Or.inl (h ▸ le_rfl)⟩) (fun h ↦ ⟨⟨h ▸ (Fin.le_def.mpr (by omega)), h ▸ le_rfl⟩,
                Or.inr (h ▸ le_rfl)⟩)⟩
          have hnc : ∀ x ∈ S₁ \ S₂, ∀ y ∈ S₂ \ S₁, ¬ H.Adj x y := fun x hx y hy hxy ↦ by
            have hx_int : a < x ∧ x < b := by
              have hx1 := hx.1; have hx2 := hx.2
              simp only [S₁, S₂, Set.mem_ofPred_eq, not_or, not_le] at hx1 hx2
              exact ⟨hx2.1, hx2.2⟩
            have hy_ext : y < a ∨ b < y := by
              have hy1 := hy.1; have hy2 := hy.2
              simp only [S₁, S₂, Set.mem_ofPred_eq, not_and, not_le] at hy1 hy2
              exact hy1.elim (fun h ↦ Or.inl (lt_of_le_of_ne h fun heq ↦
                (hy2 (heq ▸ le_rfl)).not_ge (Fin.le_def.mpr (by omega))))
                (fun h ↦ Or.inr (lt_of_le_of_ne h fun heq ↦
                  (hy2 (heq ▸ Fin.le_def.mpr (by omega))).not_ge (Fin.le_def.mpr (by omega))))
            exact hNI.hasNoncrossingEdges.not_adj_of_chord hab_adj hy_ext hx_int hxy.symm
          let _ : Fintype S₁ := Fintype.ofFinite S₁
          let _ : Fintype S₂ := Fintype.ofFinite S₂
          have hlt₁ : Fintype.card S₁ < n := by
            suffices hN : Fintype.card S₁ < N from lt_of_lt_of_eq hN hN_eq
            conv_rhs => rw [← Fintype.card_fin N]
            by_cases ha0 : 0 < a.val
            · exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
                (b := ⟨0, by omega⟩) fun ⟨⟨z, hz⟩, hzeq⟩ ↦ by
                  have hza := Fin.le_def.mp hz.1; have hv := congrArg Fin.val hzeq
                  dsimp at hv; omega
            · have hbN : b.val + 1 < N := by have := b.isLt; omega
              exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
                (b := ⟨N - 1, by omega⟩) fun ⟨⟨z, hz⟩, hzeq⟩ ↦ by
                  have hzb := Fin.le_def.mp hz.2; have hv := congrArg Fin.val hzeq
                  dsimp at hv; omega
          have hlt₂ : Fintype.card S₂ < n := by
            suffices hN : Fintype.card S₂ < N from lt_of_lt_of_eq hN hN_eq
            conv_rhs => rw [← Fintype.card_fin N]
            exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
              (b := ⟨a.val + 1, by have := b.isLt; omega⟩) fun ⟨⟨z, hz⟩, hzeq⟩ ↦ by
                have hv := congrArg Fin.val hzeq; dsimp at hv
                rcases hz with hz | hz <;> rw [Fin.le_def] at hz <;> omega
          have hab_le : a ≤ b := Fin.le_def.mpr (by omega)
          obtain ⟨D₁⟩ := ih (Fintype.card S₁) hlt₁ rfl
            (connected_induce_interval hNI hab_le) (hH_O.induce S₁)
          obtain ⟨D₂⟩ := ih (Fintype.card S₂) hlt₂ rfl
            (connected_induce_compl_interval hNI hroot a b) (hH_O.induce S₂)
          let R := max 1 (maxInnerFaceLen H / 2)
          have hR₁ : max 1 (maxInnerFaceLen (H.induce S₁) / 2) ≤ R :=
            max_le_max_left 1 (Nat.div_le_div_right (maxInnerFaceLen_induce_le H S₁))
          have hR₂ : max 1 (maxInnerFaceLen (H.induce S₂) / 2) ≤ R :=
            max_le_max_left 1 (Nat.div_le_div_right (maxInnerFaceLen_induce_le H S₂))
          have ha₁ : a ∈ S₁ := ⟨le_rfl, hab_le⟩
          have hb₁ : b ∈ S₁ := ⟨hab_le, le_rfl⟩
          have ha₂ : a ∈ S₂ := Or.inl le_rfl
          have hb₂ : b ∈ S₂ := Or.inr le_rfl
          obtain ⟨t₁, ht₁a, ht₁b⟩ :=
            D₁.isTreeDecomp.exists_bag_of_adj (u := ⟨a, ha₁⟩) (v := ⟨b, hb₁⟩) hab_adj
          obtain ⟨t₂, ht₂a, ht₂b⟩ :=
            D₂.isTreeDecomp.exists_bag_of_adj (u := ⟨a, ha₂⟩) (v := ⟨b, hb₂⟩) hab_adj
          refine ⟨(D₁.mono hR₁).glue_separator (D₂.mono hR₂) hcov hnc ⟨a, ha₁, ha₂⟩ t₁ t₂ ?_ ?_⟩
          · intro x hx
            rw [hint, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with hxa | hxb
            · exact ⟨⟨a, ha₁⟩, ht₁a, hxa.symm⟩
            · exact ⟨⟨b, hb₁⟩, ht₁b, hxb.symm⟩
          · intro x hx
            rw [hint, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with hxa | hxb
            · exact ⟨⟨a, ha₂⟩, ht₂a, hxa.symm⟩
            · exact ⟨⟨b, hb₂⟩, ht₂b, hxb.symm⟩

/-- **Outerplanar bounded-diameter tree decomposition**: every finite connected outerplanar graph
`G` admits a `BoundedDiamTreeDecomp G (max 1 (maxInnerFaceLen G / 2))`. -/
theorem exists_boundedDiamTreeDecomp_of_isOuterplanar [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) :
    Nonempty (BoundedDiamTreeDecomp G (max 1 (maxInnerFaceLen G / 2))) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.toEmbedding
  let φ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hG' : G'.Connected := φ.connected_iff.mpr hG
  have hO' : G'.IsOuterplanar := φ.isOuterplanar_iff.mpr hO
  have hmax : maxInnerFaceLen G' = maxInnerFaceLen G := maxInnerFaceLen_iso_eq φ
  obtain ⟨D'⟩ :=
    exists_boundedDiamTreeDecomp_of_isOuterplanar_aux (Fintype.card V) (Fintype.card_fin _) hG' hO'
  rw [hmax] at D'
  exact ⟨Iso.boundedDiamTreeDecomp φ D'⟩

end OuterplanarExistence

end Papers.arxiv_2502_10136
