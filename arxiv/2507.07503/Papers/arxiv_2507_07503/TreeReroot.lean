module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import PaperLib.GroupTheory.GeometricGroupTheory.QuiverQuotient
public import PaperLib.GroupTheory.GeometricGroupTheory.UnfoldingTree
public import TauCeti.Combinatorics.Quiver.Prefunctor
public import TauCeti.Combinatorics.Quiver.Reachable
public import TauCeti.Combinatorics.Quiver.Reorient

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Directed Trees, Tree Re-Rooting, Cocompactness, and Unfolding Tree Leaflessness

This module formalizes the directed-tree, tree re-rooting, cocompactness, and unfolding-tree
foundations from Section 1 of Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`)
under standard Lean axioms:

1. **Quiver equivalences, rooted quivers, sink-free quivers, and directed trees**: reuses
   `Quiver.Equiv`, `Quiver.RootedEquiv`, `Quiver.IsRootedGraph`, and `Quiver.HasNoSinks`,
   and develops `IsDirectedTree`, `IsDirectedTree.unique_root`, `IsDirectedTree.unfoldingEquiv`,
   `IsDirectedTree.isTree_underlyingGraph`, and `directedTreeEquivOfUnderlyingGraphIso`.
2. **Tree re-rooting and functoriality**: `TreeReroot`, `underlyingGraph_treeReroot`,
   `isDirectedTree_treeReroot`, `treeRerootRootEquiv`, `treeRerootTransEquiv`,
   `prefunctorTreeReroot`, `quiverEquivTreeReroot`, `rootedQuiverEquivTreeReroot`, and
   `not_forall_prefunctor_treeReroot_counterexample`.
3. **Cocompact rooted trees and unfolding leaflessness**: `IsCocompactRootedTree`,
   `nonempty_rootedEquiv_treeReroot_iff_exists_underlyingGraph_aut`,
   `isCocompactRootedTree_iff_isCocompact_underlyingGraph`, `isDirectedTree_unfoldingVertex`,
   `hasNoSinks_unfoldingVertex`, `two_le_card_star_root_of_isCocompact`, and
   `isLeafless_unfoldingUnderlyingGraph`.

## Source correspondence

Formalizes Section 1 (`main.tex` lines 143–252, including `\label{ch2-lem-1}`) of Roman Gorazd,
*Cocompact unfolding trees* (`arXiv:2507.07503`).

## Formalization notes

In Lemma `\ref{ch2-lem-1}` (`main.tex` lines 163–185), an arbitrary prefunctor between directed
trees need not induce a prefunctor between their re-rootings when distinct vertices collapse onto
the path to the new target root (`not_forall_prefunctor_treeReroot_counterexample`). Requiring
vertex injectivity (`Function.Injective φ.obj`) ensures functoriality (`prefunctorTreeReroot`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07503

universe u u' u'' v v' v''

/-- Simple-graph isomorphism induced by equality of simple graphs on the same vertex type. -/
def simpleGraphIsoOfEq {α : Type u} {G₁ G₂ : SimpleGraph α} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  ⟨Equiv.refl α, by subst h; simp⟩
@[simp] theorem simpleGraphIsoOfEq_apply {α : Type u} {G₁ G₂ : SimpleGraph α} (h : G₁ = G₂)
    (x : α) : simpleGraphIsoOfEq h x = x := rfl

/-! ### 1. Directed Trees and Underlying Simple Graph Lifting -/

/-- A quiver `V` is a *directed tree* rooted at `R` if there is a unique directed path from `R`
to every vertex `w : V`. -/
def IsDirectedTree (V : Type u) [Quiver.{v} V] (R : V) : Prop :=
  ∀ w : V, Nonempty (Unique (Quiver.Path R w))
/-- Definitional unfolding of `IsDirectedTree`. -/
lemma isDirectedTree_def (V : Type u) [Quiver.{v} V] (R : V) :
    IsDirectedTree V R = ∀ w : V, Nonempty (Unique (Quiver.Path R w)) := rfl
/-- Characterization of `IsDirectedTree`. -/
@[simp, grind =] theorem isDirectedTree_iff (V : Type u) [Quiver.{v} V] (R : V) :
    IsDirectedTree V R ↔ ∀ w : V, Nonempty (Unique (Quiver.Path R w)) := Iff.rfl

namespace IsDirectedTree
/-- The unique directed path from the root `R` to `w` in a directed tree `(V, R)`. -/
noncomputable def rootPath {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (w : V) : Quiver.Path R w := (Classical.choice (hT w)).default
/-- Uniqueness of the directed path from `R` to `w` in a directed tree `(V, R)`. -/
theorem rootPath_uniq {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) {w : V} (p : Quiver.Path R w) : p = hT.rootPath w :=
  (Classical.choice (hT w)).uniq p
/-- Every directed tree is a rooted graph. -/
theorem isRootedGraph {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) : Quiver.IsRootedGraph V R := fun w ↦ ⟨hT.rootPath w⟩
/-- The root of a directed tree is unique among all roots of the quiver. -/
theorem unique_root {V : Type u} [Quiver.{v} V] {R R' : V}
    (hT : IsDirectedTree V R) (hR' : Quiver.IsRootedGraph V R') : R' = R := by
  obtain ⟨q⟩ := hR' R
  have hpq : (hT.rootPath R').comp q = .nil :=
    (hT.rootPath_uniq _).trans (hT.rootPath_uniq .nil).symm
  have hlen : (hT.rootPath R').length + q.length = 0 := by
    simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length hpq
  exact (Quiver.Path.eq_of_length_zero (hT.rootPath R') (by omega)).symm
/-- In a directed tree, every hom-type `a ⟶ b` has at most one arrow. -/
theorem subsingleton_hom {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (a b : V) : Subsingleton (a ⟶ b) :=
  ⟨fun e₁ e₂ ↦ eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons
    ((hT.rootPath_uniq ((hT.rootPath a).cons e₁)).trans
      (hT.rootPath_uniq ((hT.rootPath a).cons e₂)).symm))⟩
/-- In a directed tree, there is at most one directed path between any two vertices. -/
theorem subsingleton_path {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (a b : V) : Subsingleton (Quiver.Path a b) :=
  ⟨fun _ _ ↦ Quiver.Path.comp_injective_right (hT.rootPath a)
    ((hT.rootPath_uniq _).trans (hT.rootPath_uniq _).symm)⟩
/-- A directed tree has no bidirectional pairs of arrows (and in particular no self-loops). -/
theorem empty_reverse_hom {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) {a b : V} (e : a ⟶ b) : IsEmpty (b ⟶ a) :=
  ⟨fun f ↦ by
    have hlen := congrArg Quiver.Path.length
      (hT.rootPath_uniq ((hT.rootPath a).comp (e.toPath.cons f)))
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath] at hlen
    omega⟩
/-- Rooted quiver isomorphism between a directed tree `(V, R)` and its directed unfolding
`(Quiver.UnfoldingVertex R, Quiver.unfoldingRoot R)`. -/
noncomputable def unfoldingEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) :
    Quiver.RootedEquiv V R (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) where
  objEquiv :=
    { toFun := fun v ↦ ⟨v, hT.rootPath v⟩
      invFun := fun p ↦ p.target
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦
        Quiver.UnfoldingVertex.ext rfl (heq_of_eq (hT.rootPath_uniq p.path).symm) }
  homEquiv {a _} :=
    ⟨fun e ↦ ULift.up ⟨e, (hT.rootPath_uniq ((hT.rootPath a).cons e)).symm⟩,
      fun f ↦ f.down.arrow, fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  map_root := Quiver.UnfoldingVertex.ext rfl (heq_of_eq (hT.rootPath_uniq .nil).symm)
/-- The underlying simple graph of any directed tree is a combinatorial tree. -/
theorem isTree_underlyingGraph {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) : (TauCeti.Quiver.underlyingGraph V).IsTree := by
  have hiso : TauCeti.Quiver.underlyingGraph V ≃g Quiver.unfoldingUnderlyingGraph R := by
    rw [Quiver.unfoldingUnderlyingGraph_def]
    exact hT.unfoldingEquiv.toEquiv.underlyingGraphIso
  exact hiso.isTree_iff.mpr (Quiver.isTree_unfoldingUnderlyingGraph R)
end IsDirectedTree

private def toWalkOfNoBack {Q : Type u} [Quiver.{v} Q]
    (hno : ∀ {a b : Q}, (a ⟶ b) → (b ⟶ a) → False) :
    ∀ {a b : Q}, Quiver.Path a b → (TauCeti.Quiver.underlyingGraph Q).Walk a b
  | _, _, .nil => .nil
  | _, _, .cons p e => (toWalkOfNoBack hno p).concat
      (TauCeti.Quiver.underlyingGraph_adj_of_hom e (fun h ↦ hno (h ▸ e) e))
private lemma length_toWalkOfNoBack {Q : Type u} [Quiver.{v} Q]
    (hno : ∀ {a b : Q}, (a ⟶ b) → (b ⟶ a) → False)
    {a b : Q} (p : Quiver.Path a b) : (toWalkOfNoBack hno p).length = p.length := by
  induction p with | nil => simp [toWalkOfNoBack] | cons _ _ ih => simp [toWalkOfNoBack, ih]
private lemma toWalkOfNoBack_injective {Q : Type u} [Quiver.{v} Q]
    (hsub : ∀ a b : Q, Subsingleton (a ⟶ b))
    (hno : ∀ {a b : Q}, (a ⟶ b) → (b ⟶ a) → False)
    {a b : Q} {p q : Quiver.Path a b}
    (hpq : toWalkOfNoBack hno p = toWalkOfNoBack hno q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => have h := congrArg SimpleGraph.Walk.length hpq; simp [toWalkOfNoBack] at h
  | @cons c d p₀ e ih =>
    cases q with
    | nil => have h := congrArg SimpleGraph.Walk.length hpq; simp [toWalkOfNoBack] at h
    | @cons c' _ q₀ e' =>
      have hrev : SimpleGraph.Walk.cons
          (TauCeti.Quiver.underlyingGraph_adj_of_hom e (fun h ↦ hno (h ▸ e) e)).symm
          (toWalkOfNoBack hno p₀).reverse =
          SimpleGraph.Walk.cons
          (TauCeti.Quiver.underlyingGraph_adj_of_hom e' (fun h ↦ hno (h ▸ e') e')).symm
          (toWalkOfNoBack hno q₀).reverse := by
        simpa [toWalkOfNoBack, SimpleGraph.Walk.reverse_concat] using
          congrArg SimpleGraph.Walk.reverse hpq
      injection hrev with _ hwalk _ hwalk_rest; subst hwalk
      obtain rfl : e = e' := (hsub c d).allEq e e'
      rw [ih (SimpleGraph.Walk.reverse_injective (eq_of_heq hwalk_rest))]
private lemma toWalkOfNoBack_isPath {Q : Type u} [Quiver.{v} Q]
    (hacyc : (TauCeti.Quiver.underlyingGraph Q).IsAcyclic)
    (hno : ∀ {a b : Q}, (a ⟶ b) → (b ⟶ a) → False)
    {a b : Q} (p : Quiver.Path a b) : (toWalkOfNoBack hno p).IsPath := by
  classical
  induction p with
  | nil => simp [toWalkOfNoBack]
  | @cons c t p₀ e ih =>
    have hct : (TauCeti.Quiver.underlyingGraph Q).Adj c t :=
      TauCeti.Quiver.underlyingGraph_adj_of_hom e (fun h ↦ hno (h ▸ e) e)
    rw [← SimpleGraph.Walk.isPath_reverse_iff, toWalkOfNoBack,
      SimpleGraph.Walk.reverse_concat, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih.reverse, fun ht ↦ ?_⟩
    let u := (toWalkOfNoBack hno p₀).reverse
    have htake : u.takeUntil t ht = SimpleGraph.Walk.cons hct .nil := congrArg Subtype.val
      ((hacyc.subsingleton_path c t).allEq ⟨u.takeUntil t ht, ih.reverse.takeUntil ht⟩
        (SimpleGraph.Path.singleton hct))
    have happ : SimpleGraph.Walk.cons hct (u.dropUntil t ht) = u := by
      simpa [htake] using SimpleGraph.Walk.take_spec u ht
    cases p₀ with
    | nil => simp [u, toWalkOfNoBack] at happ
    | @cons d _ q₀ f =>
      have happ' : SimpleGraph.Walk.cons hct (u.dropUntil t ht) = SimpleGraph.Walk.cons
          (TauCeti.Quiver.underlyingGraph_adj_of_hom f (fun h ↦ hno (h ▸ f) f)).symm
          (toWalkOfNoBack hno q₀).reverse := by
        simpa [u, toWalkOfNoBack, SimpleGraph.Walk.reverse_concat] using happ
      injection happ' with _ htd _; subst htd; exact hno e f
private def mapWalkIso {V₁ : Type u} {V₂ : Type u'} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g : G₁ ≃g G₂) : ∀ {x y : V₁}, G₁.Walk x y → G₂.Walk (g x) (g y)
  | _, _, .nil => .nil
  | _, _, .cons hadj p => .cons (g.map_adj_iff.mpr hadj) (mapWalkIso g p)
private lemma support_mapWalkIso {V₁ : Type u} {V₂ : Type u'}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g : G₁ ≃g G₂) {x y : V₁}
    (w : G₁.Walk x y) : (mapWalkIso g w).support = w.support.map g := by
  induction w with | nil => rfl | cons _ _ ih => simp [mapWalkIso, ih]
private lemma length_mapWalkIso {V₁ : Type u} {V₂ : Type u'}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g : G₁ ≃g G₂) {x y : V₁}
    (w : G₁.Walk x y) : (mapWalkIso g w).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [mapWalkIso, ih]
private lemma length_rootPath_eq_of_underlyingGraphIso {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (g : TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph W)
    (hg : g R = S) (x : V) :
    (hT'.rootPath (g x)).length = (hT.rootPath x).length := by
  subst hg
  have hnoV : ∀ {a b : V}, (a ⟶ b) → (b ⟶ a) → False := fun e₁ e₂ ↦
    (hT.empty_reverse_hom e₁).false e₂
  have hnoW : ∀ {a b : W}, (a ⟶ b) → (b ⟶ a) → False := fun e₁ e₂ ↦
    (hT'.empty_reverse_hom e₁).false e₂
  let w₁ := mapWalkIso g (toWalkOfNoBack hnoV (hT.rootPath x))
  have hw₁ : w₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, support_mapWalkIso]
    exact (toWalkOfNoBack_isPath hT.isTree_underlyingGraph.isAcyclic hnoV _).support_nodup.map
      g.injective
  let w₂ := toWalkOfNoBack hnoW (hT'.rootPath (g x))
  have hw₂ : w₂.IsPath := toWalkOfNoBack_isPath hT'.isTree_underlyingGraph.isAcyclic hnoW _
  have heq : w₁ = w₂ := congrArg Subtype.val
    ((hT'.isTree_underlyingGraph.isAcyclic.subsingleton_path (g R) (g x)).allEq
      ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)
  simpa [w₁, w₂, length_mapWalkIso, length_toWalkOfNoBack] using
    (congrArg SimpleGraph.Walk.length heq).symm

/-- In directed trees `(V, R)` and `(W, S)`, any isomorphism of underlying simple graphs sending
`R` to `S` preserves the existence of directed arrows. -/
theorem nonempty_hom_of_underlyingGraphIso {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (g : TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph W)
    (hg : g R = S) {a b : V} (e : a ⟶ b) : Nonempty (g a ⟶ g b) := by
  have hab_ne : a ≠ b := fun h ↦ (hT.empty_reverse_hom e).false (h ▸ e)
  have hadjW := g.map_adj_iff.mpr (TauCeti.Quiver.underlyingGraph_adj_of_hom e hab_ne)
  rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadjW).2 with hfwd | hback
  · exact hfwd
  · rcases hback with ⟨f⟩
    have hb_eq : hT.rootPath b = (hT.rootPath a).cons e := (hT.rootPath_uniq _).symm
    have hga_eq : hT'.rootPath (g a) = (hT'.rootPath (g b)).cons f := (hT'.rootPath_uniq _).symm
    have hlen_b : (hT.rootPath b).length = (hT.rootPath a).length + 1 := by simp [hb_eq]
    have hlen_ga : (hT'.rootPath (g a)).length = (hT'.rootPath (g b)).length + 1 := by simp [hga_eq]
    have ha := length_rootPath_eq_of_underlyingGraphIso hT hT' g hg a
    have hb := length_rootPath_eq_of_underlyingGraphIso hT hT' g hg b
    omega

/-- Any isomorphism between the underlying undirected simple graphs of two directed trees `(V, R)`
and `(W, S)` sending `R` to `S` lifts canonically to a rooted quiver isomorphism
`Quiver.RootedEquiv V R W S`. -/
noncomputable def directedTreeEquivOfUnderlyingGraphIso {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (g : TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph W)
    (hg : g R = S) : Quiver.RootedEquiv V R W S where
  objEquiv := g.toEquiv
  homEquiv {a b} :=
    have hgsymm : g.symm S = R := by simp [← hg]
    ⟨fun e ↦ Classical.choice (nonempty_hom_of_underlyingGraphIso hT hT' g hg e),
      fun f ↦ Quiver.homCongr (g.left_inv a) (g.left_inv b)
        (Classical.choice (nonempty_hom_of_underlyingGraphIso hT' hT g.symm hgsymm f)),
      fun _ ↦ (hT.subsingleton_hom a b).allEq _ _,
      fun _ ↦ (hT'.subsingleton_hom (g a) (g b)).allEq _ _⟩
  map_root := hg
@[simp] theorem directedTreeEquivOfUnderlyingGraphIso_objEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (g : TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph W)
    (hg : g R = S) (x : V) :
    (directedTreeEquivOfUnderlyingGraphIso hT hT' g hg).objEquiv x = g x := rfl

/-! ### 2. Tree Re-Rooting and Functoriality -/

/-- Re-rooting a directed tree `(V, R)` at a vertex `v : V` by reversing all arrows lying on the
unique directed path from `R` to `v`. -/
noncomputable def TreeReroot (V : Type u) [Quiver.{v} V] {R : V} (_hT : IsDirectedTree V R)
    (v : V) : Type u :=
  TauCeti.Reorient V (fun _ b _ ↦ @decide (Nonempty (Quiver.Path b v)) (Classical.propDecidable _))

/-- Vertex of `TreeReroot V hT v` corresponding to `x : V`. -/
abbrev treeRerootVertex {V : Type u} [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R)
    (v x : V) : TreeReroot V hT v := x
/-- Quiver instance on `TreeReroot V hT v` inherited from `TauCeti.Reorient`. -/
noncomputable instance instQuiverTreeReroot (V : Type u) [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) : Quiver.{v} (TreeReroot V hT v) := TauCeti.reorientQuiver _
/-- Finiteness of vertices on `TreeReroot V hT v`. -/
instance instFiniteTreeReroot (V : Type u) [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R)
    (v : V) [Finite V] : Finite (TreeReroot V hT v) := TauCeti.instFiniteReorient _
/-- `Fintype` instance on vertices of `TreeReroot V hT v`. -/
noncomputable instance instFintypeTreeReroot (V : Type u) [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) [Fintype V] : Fintype (TreeReroot V hT v) :=
  TauCeti.instFintypeReorient _
/-- `Fintype` instance on hom-types of `TreeReroot V hT v`. -/
noncomputable instance TreeReroot.instFintypeHom (V : Type u) [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) [∀ a b : V, Fintype (a ⟶ b)]
    (a b : TreeReroot V hT v) : Fintype (a ⟶ b) :=
  @TauCeti.instFintypeReorientHom V _ _ _ a b

private lemma underlyingGraph_reorient (V : Type u) [Quiver.{v} V]
    (σ : ∀ ⦃i j : V⦄, (i ⟶ j) → Bool) :
    @TauCeti.Quiver.underlyingGraph (TauCeti.Reorient V σ) (TauCeti.reorientQuiver σ) =
      TauCeti.Quiver.underlyingGraph V := by
  refine TauCeti.Quiver.underlyingGraph_congr fun a b _ ↦ ⟨?_, ?_⟩
  · rintro ⟨α | α⟩
    · rcases TauCeti.reorientHomEquiv σ a b α with ⟨e, _⟩ | ⟨e, _⟩
      exacts [⟨Sum.inl e⟩, ⟨Sum.inr e⟩]
    · rcases TauCeti.reorientHomEquiv σ b a α with ⟨e, _⟩ | ⟨e, _⟩
      exacts [⟨Sum.inr e⟩, ⟨Sum.inl e⟩]
  · rintro ⟨e | e⟩ <;> by_cases h : σ e
    exacts [⟨Sum.inr (@TauCeti.reorientFlip V _ σ b a e h)⟩,
      ⟨Sum.inl (@TauCeti.reorientKeep V _ σ a b e h)⟩,
      ⟨Sum.inl (@TauCeti.reorientFlip V _ σ a b e h)⟩,
      ⟨Sum.inr (@TauCeti.reorientKeep V _ σ b a e h)⟩]

/-- Re-rooting a directed tree preserves its underlying undirected simple graph. -/
theorem underlyingGraph_treeReroot (V : Type u) [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R)
    (v : V) :
    TauCeti.Quiver.underlyingGraph (TreeReroot V hT v) = TauCeti.Quiver.underlyingGraph V :=
  underlyingGraph_reorient V _

/-- Explicit characterization of the arrows `a ⟶ b` in `TreeReroot V hT v` as either kept arrows
`e : a ⟶ b` with `IsEmpty (Quiver.Path b v)` or flipped arrows `e : b ⟶ a` with
`Nonempty (Quiver.Path a v)`. -/
noncomputable def treeRerootHomEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v a b : V) :
    (@Quiver.Hom (TreeReroot V hT v) (instQuiverTreeReroot V hT v) a b) ≃
      Subtype (fun _ : a ⟶ b ↦ IsEmpty (Quiver.Path b v)) ⊕
        Subtype (fun _ : b ⟶ a ↦ Nonempty (Quiver.Path a v)) :=
  let σ : ∀ ⦃i j : V⦄, (i ⟶ j) → Bool :=
    fun _ x _ ↦ @decide (Nonempty (Quiver.Path x v)) (Classical.propDecidable _)
  (TauCeti.reorientHomEquiv σ a b).trans
    (Equiv.sumCongr
      ⟨fun ⟨e, h⟩ ↦ ⟨e, ⟨fun p ↦ by have hp : Nonempty _ := ⟨p⟩; exact h (by simp [σ, hp])⟩⟩,
        fun ⟨e, h⟩ ↦ ⟨e, fun hd ↦ h.false (by simpa [σ] using hd : Nonempty _).some⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      ⟨fun ⟨e, h⟩ ↦ ⟨e, by simpa [σ] using h⟩, fun ⟨e, h⟩ ↦ ⟨e, by simp [σ, h]⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩)

private noncomputable def rerootPathAux {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) :
    ∀ {u y : V}, Quiver.Path u y →
      @Quiver.Path (TreeReroot V hT v) (instQuiverTreeReroot V hT v) v y →
      Nonempty (Quiver.Path y v) →
      @Quiver.Path (TreeReroot V hT v) (instQuiverTreeReroot V hT v) v u
  | _, _, .nil, acc, _ => acc
  | _, y, .cons (b := b) p₀ e, acc, hy =>
    rerootPathAux hT v p₀
      (acc.cons ((treeRerootHomEquiv hT v y b).symm (Sum.inr ⟨e, hy⟩))) ⟨e.toPath.comp hy.some⟩

private lemma exists_rerootPath {V : Type u} [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R)
    (v w : V) :
    Nonempty (@Quiver.Path (TreeReroot V hT v) (instQuiverTreeReroot V hT v) v w) := by
  have aux : ∀ {x : V} (p : Quiver.Path R x),
      Nonempty (@Quiver.Path (TreeReroot V hT v) (instQuiverTreeReroot V hT v) v x) := fun p ↦ by
    induction p with
    | nil => exact ⟨rerootPathAux hT v (hT.rootPath v) .nil ⟨.nil⟩⟩
    | @cons b c _ e ih =>
      by_cases hc : Nonempty (Quiver.Path c v)
      · exact ⟨rerootPathAux hT v hc.some .nil ⟨.nil⟩⟩
      · obtain ⟨q⟩ := ih
        exact ⟨q.cons ((treeRerootHomEquiv hT v b c).symm (Sum.inl ⟨e, ⟨fun p ↦ hc ⟨p⟩⟩⟩))⟩
  exact aux (hT.rootPath w)

private lemma treeReroot_subsingleton_hom {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) (a b : TreeReroot V hT v) : Subsingleton (a ⟶ b) :=
  ⟨fun α₁ α₂ ↦ by
    apply (treeRerootHomEquiv hT v a b).injective
    rcases treeRerootHomEquiv hT v a b α₁ with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
      rcases treeRerootHomEquiv hT v a b α₂ with ⟨e₂, _⟩ | ⟨e₂, _⟩
    · exact congrArg Sum.inl (Subtype.ext ((hT.subsingleton_hom a b).allEq e₁ e₂))
    · exact False.elim ((hT.empty_reverse_hom e₁).false e₂)
    · exact False.elim ((hT.empty_reverse_hom e₁).false e₂)
    · exact congrArg Sum.inr (Subtype.ext ((hT.subsingleton_hom b a).allEq e₁ e₂))⟩

private lemma treeReroot_no_back {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) {a b : TreeReroot V hT v}
    (α : a ⟶ b) (β : b ⟶ a) : False := by
  rcases treeRerootHomEquiv hT v a b α with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;>
    rcases treeRerootHomEquiv hT v b a β with ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩
  exacts [(hT.empty_reverse_hom e₁).false e₂, h₁.false h₂.some,
    h₂.false h₁.some, (hT.empty_reverse_hom e₁).false e₂]

/-- Re-rooting a directed tree `(V, R)` at any vertex `v : V` yields a directed tree rooted at
`v`. -/
theorem isDirectedTree_treeReroot {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (v : V) :
    IsDirectedTree (TreeReroot V hT v) (treeRerootVertex hT v v) := fun w ↦ by
  obtain ⟨p₀⟩ := exists_rerootPath hT v w
  have hacyc : (TauCeti.Quiver.underlyingGraph (TreeReroot V hT v)).IsAcyclic := by
    rw [underlyingGraph_treeReroot]; exact hT.isTree_underlyingGraph.isAcyclic
  refine ⟨⟨⟨p₀⟩, fun p ↦ toWalkOfNoBack_injective (treeReroot_subsingleton_hom hT v)
    (treeReroot_no_back hT v) (congrArg Subtype.val ((hacyc.subsingleton_path v w).allEq
      ⟨_, toWalkOfNoBack_isPath hacyc (treeReroot_no_back hT v) p⟩
      ⟨_, toWalkOfNoBack_isPath hacyc (treeReroot_no_back hT v) p₀⟩))⟩⟩

/-- Re-rooting a directed tree `(V, R)` at its original root `R` is canonically isomorphic to
`(V, R)`. -/
noncomputable def treeRerootRootEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) :
    Quiver.RootedEquiv V R (TreeReroot V hT R) (treeRerootVertex hT R R) :=
  directedTreeEquivOfUnderlyingGraphIso hT (isDirectedTree_treeReroot hT R)
    (simpleGraphIsoOfEq (underlyingGraph_treeReroot V hT R).symm) rfl
@[simp] theorem treeRerootRootEquiv_objEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (x : V) : (treeRerootRootEquiv hT).objEquiv x = x := rfl

/-- Re-rooting `(TreeReroot V hT u, u)` at `w` is canonically isomorphic to `TreeReroot V hT w`
via the identity map on vertices. -/
noncomputable def treeRerootTransEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (u w : V) :
    Quiver.RootedEquiv
      (TreeReroot (TreeReroot V hT u) (isDirectedTree_treeReroot hT u) (treeRerootVertex hT u w))
      (treeRerootVertex (isDirectedTree_treeReroot hT u) (treeRerootVertex hT u w)
        (treeRerootVertex hT u w))
      (TreeReroot V hT w) (treeRerootVertex hT w w) :=
  directedTreeEquivOfUnderlyingGraphIso
    (isDirectedTree_treeReroot (isDirectedTree_treeReroot hT u) (treeRerootVertex hT u w))
    (isDirectedTree_treeReroot hT w)
    (simpleGraphIsoOfEq (by
      rw [underlyingGraph_treeReroot, underlyingGraph_treeReroot, underlyingGraph_treeReroot])) rfl
@[simp] theorem treeRerootTransEquiv_objEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) (u w x : V) : (treeRerootTransEquiv hT u w).objEquiv x = x := rfl

/-- Vertex-injective prefunctors between directed trees preserve and reflect directed
reachability. -/
theorem nonempty_path_map_iff_of_injective {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (φ : V ⥤q W) (hφ : Function.Injective φ.obj) (b v : V) :
    Nonempty (Quiver.Path (φ.obj b) (φ.obj v)) ↔ Nonempty (Quiver.Path b v) := by
  refine ⟨fun ⟨q'⟩ ↦ ?_, fun ⟨q⟩ ↦ ⟨φ.mapPath q⟩⟩
  have hp_eq : (φ.mapPath (hT.rootPath b)).comp q' = φ.mapPath (hT.rootPath v) :=
    (hT'.subsingleton_path (φ.obj R) (φ.obj v)).allEq _ _
  have hb_mem_q' : φ.obj b ∈ q'.vertices := by
    have hmem := List.getElem_mem (by simp [Quiver.Path.vertices_length] : 0 < q'.vertices.length)
    rwa [q'.getElem_vertices_zero] at hmem
  have hb_mem_pv : φ.obj b ∈ (φ.mapPath (hT.rootPath v)).vertices := by
    rw [← hp_eq, Quiver.Path.vertices_comp]; exact List.mem_append_right _ hb_mem_q'
  rw [Prefunctor.vertices_mapPath, List.mem_map] at hb_mem_pv
  obtain ⟨x, hx_mem, hxb⟩ := hb_mem_pv; obtain rfl : x = b := hφ hxb
  obtain ⟨_, p₂, _⟩ := (hT.rootPath v).exists_eq_comp_of_mem_vertices hx_mem
  exact ⟨p₂⟩

/-- Functoriality of tree re-rooting under vertex-injective prefunctors: if `(V, R)` and `(W, S)`
are directed trees and `φ : V ⥤q W` is injective on vertices, then for any `v : V`, `φ` induces a
prefunctor `TreeReroot V hT v ⥤q TreeReroot W hT' (φ.obj v)` agreeing with `φ` on vertices and on
both kept and reversed arrows. -/
noncomputable def prefunctorTreeReroot {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (φ : V ⥤q W) (hφ : Function.Injective φ.obj) (v : V) :
    TreeReroot V hT v ⥤q TreeReroot W hT' (φ.obj v) where
  obj x := φ.obj x
  map {a b} α :=
    match treeRerootHomEquiv hT v a b α with
    | Sum.inl ⟨e, he⟩ =>
      (treeRerootHomEquiv hT' (φ.obj v) (φ.obj a) (φ.obj b)).symm
        (Sum.inl ⟨φ.map e, ⟨fun p ↦
          he.false ((nonempty_path_map_iff_of_injective hT hT' φ hφ b v).mp ⟨p⟩).some⟩⟩)
    | Sum.inr ⟨e, he⟩ =>
      (treeRerootHomEquiv hT' (φ.obj v) (φ.obj a) (φ.obj b)).symm
        (Sum.inr ⟨φ.map e, (nonempty_path_map_iff_of_injective hT hT' φ hφ a v).mpr he⟩)
@[simp] theorem prefunctorTreeReroot_obj {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (φ : V ⥤q W) (hφ : Function.Injective φ.obj) (v x : V) :
    (prefunctorTreeReroot hT hT' φ hφ v).obj x = φ.obj x := rfl

/-- Any quiver isomorphism `e : Quiver.Equiv V W` between directed trees `(V, R)` and `(W, S)`
induces a rooted quiver isomorphism between their re-rootings at `v` and `e.objEquiv v`. -/
noncomputable def quiverEquivTreeReroot {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S) (e : Quiver.Equiv V W) (v : V) :
    Quiver.RootedEquiv (TreeReroot V hT v) (treeRerootVertex hT v v)
      (TreeReroot W hT' (e.objEquiv v)) (treeRerootVertex hT' (e.objEquiv v) (e.objEquiv v)) :=
  directedTreeEquivOfUnderlyingGraphIso
    (isDirectedTree_treeReroot hT v) (isDirectedTree_treeReroot hT' (e.objEquiv v))
    (((simpleGraphIsoOfEq (underlyingGraph_treeReroot V hT v)).trans e.underlyingGraphIso).trans
      (simpleGraphIsoOfEq (underlyingGraph_treeReroot W hT' (e.objEquiv v)).symm)) rfl
@[simp] theorem quiverEquivTreeReroot_objEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S) (e : Quiver.Equiv V W) (v x : V) :
    (quiverEquivTreeReroot hT hT' e v).objEquiv x = e.objEquiv x := rfl

/-- Any rooted quiver isomorphism `e : Quiver.RootedEquiv V R W S` between directed trees induces a
rooted quiver isomorphism between their re-rootings at `v` and `e.objEquiv v`. -/
noncomputable def rootedQuiverEquivTreeReroot {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (e : Quiver.RootedEquiv V R W S) (v : V) :
    Quiver.RootedEquiv (TreeReroot V hT v) (treeRerootVertex hT v v)
      (TreeReroot W hT' (e.objEquiv v)) (treeRerootVertex hT' (e.objEquiv v) (e.objEquiv v)) :=
  quiverEquivTreeReroot hT hT' e.toEquiv v
@[simp] theorem rootedQuiverEquivTreeReroot_objEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] {R : V} {S : W}
    (hT : IsDirectedTree V R) (hT' : IsDirectedTree W S)
    (e : Quiver.RootedEquiv V R W S) (v x : V) :
    (rootedQuiverEquivTreeReroot hT hT' e v).objEquiv x = e.objEquiv x := rfl

private inductive CherryTree : Type | r | a | b deriving DecidableEq
private instance instFintypeCherryTree : Fintype CherryTree :=
  ⟨{.r, .a, .b}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverCherryTree : Quiver.{0} CherryTree where
  Hom | .r, .a => Unit | .r, .b => Unit | _, _ => Empty
private inductive EdgeTree : Type | r | a deriving DecidableEq
private instance instFintypeEdgeTree : Fintype EdgeTree := ⟨{.r, .a}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverEdgeTree : Quiver.{0} EdgeTree where
  Hom | .r, .a => Unit | _, _ => Empty
private lemma cherryTree_hom_src {x y : CherryTree} (e : x ⟶ y) : x = .r := by
  cases x <;> cases y <;> first | rfl | exact Empty.elim e
private lemma cherryTree_hom_not_r {x : CherryTree} (e : x ⟶ .r) : False := by
  cases x <;> exact Empty.elim e
private lemma isDirectedTree_cherryTree : IsDirectedTree CherryTree .r := fun w ↦ by
  cases w with
  | r => refine ⟨⟨⟨.nil⟩, fun p ↦ ?_⟩⟩
         cases p with | nil => rfl | cons _ e => exact (cherryTree_hom_not_r e).elim
  | a => refine ⟨⟨⟨Quiver.Path.nil.cons ()⟩, fun p ↦ ?_⟩⟩
         cases p with | @cons x _ p₀ e =>
           obtain rfl := cherryTree_hom_src e
           cases p₀ with | nil => rfl | cons _ f => exact (cherryTree_hom_not_r f).elim
  | b => refine ⟨⟨⟨Quiver.Path.nil.cons ()⟩, fun p ↦ ?_⟩⟩
         cases p with | @cons x _ p₀ e =>
           obtain rfl := cherryTree_hom_src e
           cases p₀ with | nil => rfl | cons _ f => exact (cherryTree_hom_not_r f).elim
private lemma isDirectedTree_edgeTree : IsDirectedTree EdgeTree .r := fun w ↦ by
  cases w with
  | r => refine ⟨⟨⟨.nil⟩, fun p ↦ ?_⟩⟩
         cases p with | nil => rfl | @cons x _ _ e => cases x <;> exact Empty.elim e
  | a => refine ⟨⟨⟨Quiver.Path.nil.cons ()⟩, fun p ↦ ?_⟩⟩
         cases p with | @cons x _ p₀ e =>
           cases x with
           | r => cases p₀ with | nil => rfl | @cons y _ _ f => cases y <;> exact Empty.elim f
           | a => exact Empty.elim e

/-- Counterexample showing that a root-preserving prefunctor between finite directed trees need not
induce any prefunctor between their re-rootings when vertex injectivity is omitted: collapsing the
two leaves of the 3-vertex cherry tree onto the leaf of the 2-vertex edge tree admits no prefunctor
after re-rooting at the second leaf. -/
theorem not_forall_prefunctor_treeReroot_counterexample :
    ∃ (T₁ T₂ : Type) (_ : Quiver.{0} T₁) (_ : Quiver.{0} T₂) (_ : Fintype T₁) (_ : Fintype T₂)
      (R₁ : T₁) (R₂ : T₂) (hT₁ : IsDirectedTree T₁ R₁) (hT₂ : IsDirectedTree T₂ R₂)
      (φ : T₁ ⥤q T₂) (v : T₁),
      φ.obj R₁ = R₂ ∧ IsEmpty (TreeReroot T₁ hT₁ v ⥤q TreeReroot T₂ hT₂ (φ.obj v)) := by
  let φ : CherryTree ⥤q EdgeTree :=
    { obj := fun | .r => .r | .a => .a | .b => .a
      map := fun {x y} e ↦ by
        cases x <;> cases y
        · exact Empty.elim e
        · exact ()
        · exact ()
        all_goals exact Empty.elim e }
  refine ⟨CherryTree, EdgeTree, instQuiverCherryTree, instQuiverEdgeTree, instFintypeCherryTree,
    instFintypeEdgeTree, .r, .r, isDirectedTree_cherryTree, isDirectedTree_edgeTree, φ, .b, rfl,
    ⟨fun ψ ↦ ?_⟩⟩
  have hab_empty : IsEmpty (@Quiver.Path CherryTree _ .a .b) := ⟨fun p ↦ by
    cases p with | @cons x _ p₀ e =>
      obtain rfl := cherryTree_hom_src e
      cases p₀ with | cons _ f => exact (cherryTree_hom_not_r f).elim⟩
  have f₁ := ψ.map ((treeRerootHomEquiv isDirectedTree_cherryTree .b .b .r).symm
    (Sum.inr ⟨(), ⟨.nil⟩⟩))
  have f₂ := ψ.map ((treeRerootHomEquiv isDirectedTree_cherryTree .b .r .a).symm
    (Sum.inl ⟨(), hab_empty⟩))
  have hT₂' := isDirectedTree_treeReroot isDirectedTree_edgeTree (φ.obj .b)
  have hne01 : ψ.obj .b ≠ ψ.obj .r :=
    fun h ↦ (hT₂'.empty_reverse_hom f₁).false (Quiver.homOfEq f₁ h h.symm)
  have hne12 : ψ.obj .r ≠ ψ.obj .a :=
    fun h ↦ (hT₂'.empty_reverse_hom f₂).false (Quiver.homOfEq f₂ h h.symm)
  have hex2 : ∀ x y z : EdgeTree, x ≠ y → y ≠ z → x = z := by
    rintro (_ | _) (_ | _) (_ | _) hxy hyz <;>
      first | rfl | exact (hxy rfl).elim | exact (hyz rfl).elim
  exact (hT₂'.empty_reverse_hom f₁).false (Quiver.homOfEq f₂ rfl (hex2 _ _ _ hne01 hne12).symm)

/-! ### 3. Cocompact Rooted Trees and Unfolding Tree Leaflessness -/

/-- A directed tree `(V, R)` is *cocompact* (or undirected label-regular) if there exist a finite
type `F` and a vertex labelling `l : V → F` such that vertices with equal labels yield isomorphic
re-rooted trees. -/
def IsCocompactRootedTree (V : Type u) [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R) : Prop :=
  ∃ (F : Type u) (_ : Finite F) (l : V → F), ∀ u w : V, l u = l w →
    Nonempty (Quiver.RootedEquiv (TreeReroot V hT u) (treeRerootVertex hT u u)
      (TreeReroot V hT w) (treeRerootVertex hT w w))
/-- Definitional unfolding of `IsCocompactRootedTree`. -/
lemma isCocompactRootedTree_def (V : Type u) [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R) :
    IsCocompactRootedTree V hT =
      ∃ (F : Type u) (_ : Finite F) (l : V → F), ∀ u w : V, l u = l w →
        Nonempty (Quiver.RootedEquiv (TreeReroot V hT u) (treeRerootVertex hT u u)
          (TreeReroot V hT w) (treeRerootVertex hT w w)) := rfl
/-- Characterization of `IsCocompactRootedTree`. -/
@[simp, grind =] theorem isCocompactRootedTree_iff (V : Type u) [Quiver.{v} V] {R : V}
    (hT : IsDirectedTree V R) :
    IsCocompactRootedTree V hT ↔
      ∃ (F : Type u) (_ : Finite F) (l : V → F), ∀ u w : V, l u = l w →
        Nonempty (Quiver.RootedEquiv (TreeReroot V hT u) (treeRerootVertex hT u u)
          (TreeReroot V hT w) (treeRerootVertex hT w w)) := Iff.rfl

/-- Two re-rootings `TreeReroot V hT u` and `TreeReroot V hT w` are isomorphic as rooted quivers
if and only if an automorphism of the underlying simple graph sends `u` to `w`. -/
theorem nonempty_rootedEquiv_treeReroot_iff_exists_underlyingGraph_aut
    {V : Type u} [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R) (u w : V) :
    Nonempty (Quiver.RootedEquiv (TreeReroot V hT u) (treeRerootVertex hT u u)
      (TreeReroot V hT w) (treeRerootVertex hT w w)) ↔
      ∃ g : TauCeti.Quiver.underlyingGraph V ≃g TauCeti.Quiver.underlyingGraph V, g u = w := by
  have hu := underlyingGraph_treeReroot V hT u
  have hw := underlyingGraph_treeReroot V hT w
  exact ⟨fun ⟨e⟩ ↦ ⟨((simpleGraphIsoOfEq hu.symm).trans e.toEquiv.underlyingGraphIso).trans
      (simpleGraphIsoOfEq hw), e.map_root⟩,
    fun ⟨g, hgu⟩ ↦ ⟨directedTreeEquivOfUnderlyingGraphIso
      (isDirectedTree_treeReroot hT u) (isDirectedTree_treeReroot hT w)
      (((simpleGraphIsoOfEq hu).trans g).trans (simpleGraphIsoOfEq hw.symm)) hgu⟩⟩

/-- A directed tree `(V, R)` is cocompact as a rooted tree if and only if its underlying simple
graph is cocompact under its undirected automorphism group. -/
theorem isCocompactRootedTree_iff_isCocompact_underlyingGraph
    {V : Type u} [Quiver.{v} V] {R : V} (hT : IsDirectedTree V R) :
    IsCocompactRootedTree V hT ↔ (TauCeti.Quiver.underlyingGraph V).IsCocompact := by
  let G := TauCeti.Quiver.underlyingGraph V
  rw [isCocompactRootedTree_iff, SimpleGraph.isCocompact_iff]
  constructor
  · rintro ⟨F, hFin, l, hl⟩
    classical
    have horb : ∀ u w : V, l u = l w →
        (Quotient.mk'' u : MulAction.orbitRel.Quotient (G ≃g G) V) = Quotient.mk'' w :=
      fun u w hluw ↦ by
        obtain ⟨g, hgu⟩ :=
          (nonempty_rootedEquiv_treeReroot_iff_exists_underlyingGraph_aut hT u w).mp
            (hl u w hluw)
        exact Quotient.sound ⟨g.symm, by simpa using (congrArg g.symm hgu).symm⟩
    refine Finite.of_surjective (fun y : Set.range l ↦ Quotient.mk'' y.2.choose) fun q ↦
      Quotient.inductionOn q fun u ↦
        ⟨⟨l u, u, rfl⟩, horb _ u (Exists.choose_spec (⟨u, rfl⟩ : ∃ x : V, l x = l u))⟩
  · intro hFin
    refine ⟨MulAction.orbitRel.Quotient (G ≃g G) V, hFin, Quotient.mk'', fun u w huw ↦ ?_⟩
    obtain ⟨g, hgw⟩ := Quotient.exact huw
    rw [nonempty_rootedEquiv_treeReroot_iff_exists_underlyingGraph_aut]
    exact ⟨g.symm, (by simpa using congrArg g.symm hgw : w = g.symm u).symm⟩

private def unfoldingPathFromRoot {V : Type u} [Quiver.{v} V] {R : V} :
    ∀ {v : V} (p : Quiver.Path R v), Quiver.Path (Quiver.unfoldingRoot R) ⟨v, p⟩
  | _, .nil => .nil
  | _, .cons p₀ e => (unfoldingPathFromRoot p₀).cons (ULift.up ⟨e, rfl⟩)
private lemma length_unfoldingPathFromRoot {V : Type u} [Quiver.{v} V] {R : V}
    {v : V} (p : Quiver.Path R v) : (unfoldingPathFromRoot p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [unfoldingPathFromRoot, ih]
private lemma unfoldingVertex_no_back {V : Type u} [Quiver.{v} V] {R : V}
    {a b : Quiver.UnfoldingVertex R} (e₁ : a ⟶ b) (e₂ : b ⟶ a) : False := by
  have h₁ := congrArg Quiver.Path.length e₁.down.eq_cons
  have h₂ := congrArg Quiver.Path.length e₂.down.eq_cons
  simp only [Quiver.Path.length_cons] at h₁ h₂; omega

/-- For any quiver `V` and root `R : V`, the directed unfolding `Quiver.UnfoldingVertex R` is a
directed tree rooted at `Quiver.unfoldingRoot R`. -/
theorem isDirectedTree_unfoldingVertex {V : Type u} [Quiver.{v} V] (R : V) :
    IsDirectedTree (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) := fun p ↦ by
  have hacyc : (TauCeti.Quiver.underlyingGraph (Quiver.UnfoldingVertex R)).IsAcyclic := by
    rw [← Quiver.unfoldingUnderlyingGraph_def]
    exact (Quiver.isTree_unfoldingUnderlyingGraph R).isAcyclic
  refine ⟨⟨⟨unfoldingPathFromRoot p.path⟩, fun q ↦
    toWalkOfNoBack_injective (fun _ _ ↦ inferInstance) unfoldingVertex_no_back
      (congrArg Subtype.val ((hacyc.subsingleton_path (Quiver.unfoldingRoot R) p).allEq
        ⟨_, toWalkOfNoBack_isPath hacyc unfoldingVertex_no_back q⟩
        ⟨_, toWalkOfNoBack_isPath hacyc unfoldingVertex_no_back
          (unfoldingPathFromRoot p.path)⟩))⟩⟩

/-- If `V` has no sinks, then its unfolding tree `Quiver.UnfoldingVertex R` has no sinks. -/
theorem hasNoSinks_unfoldingVertex {V : Type u} [Quiver.{v} V] {R : V}
    (hNS : Quiver.HasNoSinks V) : Quiver.HasNoSinks (Quiver.UnfoldingVertex R) :=
  (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun p ↦ by
    obtain ⟨⟨w, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS p.target
    exact ⟨⟨⟨w, p.path.cons e⟩, ULift.up ⟨e, rfl⟩⟩⟩

/-- If a finite quiver `V` has no sinks and its unfolding tree rooted at `R` is cocompact, then the
outgoing star `Quiver.Star R` has cardinality at least `2`. -/
theorem two_le_card_star_root_of_isCocompact {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {R : V} (hNS : Quiver.HasNoSinks V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    2 ≤ Fintype.card (Quiver.Star R) := by
  have hNS_star := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS
  by_contra hlt; push Not at hlt
  have hcard1 : Fintype.card (Quiver.Star R) = 1 := by
    have := Fintype.card_pos_iff.mpr (hNS_star R); omega
  let hTU := isDirectedTree_unfoldingVertex R
  have hcoc_graph : (Quiver.unfoldingUnderlyingGraph R).IsCocompact := by
    rw [Quiver.unfoldingUnderlyingGraph_def]
    exact (isCocompactRootedTree_iff_isCocompact_underlyingGraph hTU).mp hcoc
  rw [SimpleGraph.isCocompact_iff] at hcoc_graph
  have hdeg_root : (Quiver.unfoldingUnderlyingGraph R).degree (Quiver.unfoldingRoot R) = 1 := by
    rw [Quiver.degree_unfoldingUnderlyingGraph_root, hcard1]
  have hdeg_ne : ∀ q : Quiver.UnfoldingVertex R, q ≠ Quiver.unfoldingRoot R →
      2 ≤ (Quiver.unfoldingUnderlyingGraph R).degree q := by
    rintro ⟨v, path⟩ hne
    cases path with
    | nil => exact (hne rfl).elim
    | @cons b _ path₀ a =>
      rw [Quiver.degree_unfoldingUnderlyingGraph_cons ⟨b, path₀⟩ a]; dsimp only
      have := Fintype.card_pos_iff.mpr (hNS_star v); omega
  have hfix : ∀ g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R,
      g (Quiver.unfoldingRoot R) = Quiver.unfoldingRoot R := fun g ↦ by
    by_contra hne; have hge := hdeg_ne (g (Quiver.unfoldingRoot R)) hne
    rw [g.degree_eq, hdeg_root] at hge; omega
  have hlen_inv : ∀ (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
      (p : Quiver.UnfoldingVertex R), (g p).path.length = p.path.length := fun g p ↦ by
    let g' := ((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R).symm).trans g).trans
      (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R))
    have hdef := length_rootPath_eq_of_underlyingGraphIso hTU hTU g' (hfix g) p
    have hd1 : hTU.rootPath (g p) = unfoldingPathFromRoot (g p).path := (hTU.rootPath_uniq _).symm
    have hd2 : hTU.rootPath p = unfoldingPathFromRoot p.path := (hTU.rootPath_uniq _).symm
    simpa [g', hd1, hd2, length_unfoldingPathFromRoot] using hdef
  have hex : ∀ n : ℕ, ∃ p : Quiver.UnfoldingVertex R, p.path.length = n := fun n ↦ by
    induction n with
    | zero => exact ⟨Quiver.unfoldingRoot R, rfl⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih; obtain ⟨s⟩ := hNS_star q.target
      exact ⟨⟨s.1, q.path.cons s.2⟩, by simp [hq]⟩
  have hemb_inj : Function.Injective (fun n : ℕ ↦ Quotient.mk'' (hex n).choose :
      ℕ → MulAction.orbitRel.Quotient
        (Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
        (Quiver.UnfoldingVertex R)) := fun m n hmn ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hmn
    have hgp : g (hex n).choose = (hex m).choose := hg
    have hl := hlen_inv g (hex n).choose
    rwa [hgp, (hex m).choose_spec, (hex n).choose_spec] at hl
  have := Infinite.of_injective _ hemb_inj
  exact not_finite (MulAction.orbitRel.Quotient
    (Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    (Quiver.UnfoldingVertex R))

/-- If a finite quiver `V` has no sinks and its unfolding tree rooted at `R` is cocompact, then the
underlying simple graph `Quiver.unfoldingUnderlyingGraph R` is leafless. -/
theorem isLeafless_unfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V} (hNS : Quiver.HasNoSinks V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    (Quiver.unfoldingUnderlyingGraph R).IsLeafless := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  rw [SimpleGraph.isLeafless_iff]
  rintro ⟨v, path⟩
  cases path with
  | nil =>
    change 2 ≤ (Quiver.unfoldingUnderlyingGraph R).degree (Quiver.unfoldingRoot R)
    rw [Quiver.degree_unfoldingUnderlyingGraph_root]
    exact two_le_card_star_root_of_isCocompact hNS hcoc
  | @cons b _ path₀ a =>
    rw [Quiver.degree_unfoldingUnderlyingGraph_cons ⟨b, path₀⟩ a]; dsimp only
    have := Fintype.card_pos_iff.mpr ((Quiver.hasNoSinks_iff_nonempty_star V).mp hNS v); omega

end Papers.arxiv_2507_07503
