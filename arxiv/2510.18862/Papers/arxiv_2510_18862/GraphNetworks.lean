module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Graph Neural Networks, Acyclicity, and the Monoidal Category of Open Network Graphs

This module formalizes directed multigraphs and their presheaf category equivalence, cycle graphs
and acyclicity, layered Graph Neural Networks (GNNs) unifying feedforward deep neural networks and
recurrent neural networks, a counterexample showing that naive set-theoretic graph union fails to
preserve boundaries or acyclicity under shared node labels, and the repaired monoidal cobordism
category `NetCat` of boundary-equipped finite directed graphs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Directed graphs and presheaf equivalence**: `DirectedGraph`, `inArcs`, `outArcs`,
  `DirectedGraphHom`, `instCategoryDirectedGraph`, `toPresheafFunctor`, `ofPresheafFunctor`,
  `directedGraphEquivPresheaf`.
- **Cycle graphs, walks, and acyclicity**: `cycleGraph`, `IsAcyclic`, `DirectedWalk`,
  `isAcyclic_iff_no_closed_walk`, `IsAcyclic.no_self_loop`, `isAcyclic_of_strictMono_potential`,
  `layeredDnnGraph`, `isAcyclic_layeredDnnGraph`, `simpleRnnGraph`, `not_isAcyclic_simpleRnnGraph`.
- **Graph Neural Networks and specializations**: `GraphNeuralNetwork`, `gnnLayerIndex`,
  `incomingLayerArcSet`, `gnnStep`, `gnnTrajectory`, `singleLayerGNN`, `gnnStep_singleLayerGNN`,
  `dnnToGNN`, `isAcyclic_dnnToGNN`, `gnnStep_dnnToGNN`, `rnnToGNN`, `not_isAcyclic_rnnToGNN`,
  `gnnStep_rnnToGNN_hidden`, `gnnStep_rnnToGNN_output`.
- **Open network graphs and monoidal category `NetCat`**: `initialNodes`, `finalNodes`,
  `embeddedDirectedGraph`, `naiveNetUnion_not_boundary_preserving`, `OpenGraph`, `OpenGraphIso`,
  `NetCat`, `instCategoryNetCat`, `instMonoidalCategoryNetCat`, `singleEdgeNetHom`,
  `netCat_composition_and_tensor_witness`.

## Source correspondence

`neural.tex` Section 8 (lines 2132–2280):
- Lines 2144–2165: `DirectedGraph`, `inArcs`, `outArcs`, `DirectedGraphHom`,
  `directedGraphEquivPresheaf`.
- Lines 2169–2180, 2239–2241: `cycleGraph`, `IsAcyclic`, `isAcyclic_iff_no_closed_walk`,
  `layeredDnnGraph`, `isAcyclic_layeredDnnGraph`, `simpleRnnGraph`, `not_isAcyclic_simpleRnnGraph`.
- Lines 2184–2243: `GraphNeuralNetwork`, `gnnLayerIndex`, `gnnStep`, `singleLayerGNN`, `dnnToGNN`,
  `rnnToGNN`.
- Lines 2257–2280: `initialNodes`, `finalNodes`, `naiveNetUnion_not_boundary_preserving`,
  `NetCat`, `instCategoryNetCat`, `instMonoidalCategoryNetCat`.
-/

public section

namespace Papers.arxiv_2510_18862

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v u₁ v₁ u₂ v₂ u₃ v₃ w

/-! ### Directed Graphs, Morphisms, and Presheaf Equivalence -/

/-- A directed multigraph consisting of a node type, an arc type, and source and target maps. -/
structure DirectedGraph : Type (max u v + 1) where
  /-- Type of nodes of the directed graph. -/
  Node : Type u
  /-- Type of directed arcs of the directed graph. -/
  Arc : Type v
  /-- Source node of each directed arc. -/
  src : Arc → Node
  /-- Target node of each directed arc. -/
  tgt : Arc → Node

/-- Incoming arcs `G(*, x)` whose target is `x`. -/
abbrev inArcs (G : DirectedGraph.{u, v}) (x : G.Node) : Type v := {a : G.Arc // G.tgt a = x}

/-- Outgoing arcs `G(x, *)` whose source is `x`. -/
abbrev outArcs (G : DirectedGraph.{u, v}) (x : G.Node) : Type v := {a : G.Arc // G.src a = x}

/-- Unapplied characterization of `inArcs`. -/
theorem inArcs_def (G : DirectedGraph.{u, v}) (x : G.Node) :
    inArcs G x = {a : G.Arc // G.tgt a = x} := rfl

/-- Unapplied characterization of `outArcs`. -/
theorem outArcs_def (G : DirectedGraph.{u, v}) (x : G.Node) :
    outArcs G x = {a : G.Arc // G.src a = x} := rfl

/-- A morphism of directed graphs mapping nodes and arcs while intertwining `src` and `tgt`. -/
@[ext]
structure DirectedGraphHom (G : DirectedGraph.{u₁, v₁}) (G' : DirectedGraph.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  /-- Action of the morphism on nodes. -/
  onNode : G.Node → G'.Node
  /-- Action of the morphism on arcs. -/
  onArc : G.Arc → G'.Arc
  /-- Compatibility with source maps: `onNode ∘ src = src' ∘ onArc`. -/
  map_src : ∀ a : G.Arc, onNode (G.src a) = G'.src (onArc a)
  /-- Compatibility with target maps: `onNode ∘ tgt = tgt' ∘ onArc`. -/
  map_tgt : ∀ a : G.Arc, onNode (G.tgt a) = G'.tgt (onArc a)

/-- Identity morphism of a directed graph. -/
@[expose]
def DirectedGraphHom.id (G : DirectedGraph.{u, v}) : DirectedGraphHom G G :=
  ⟨fun x => x, fun a => a, fun _ => rfl, fun _ => rfl⟩

/-- Composition of morphisms of directed graphs. -/
@[expose]
def DirectedGraphHom.comp {G₁ : DirectedGraph.{u₁, v₁}} {G₂ : DirectedGraph.{u₂, v₂}}
    {G₃ : DirectedGraph.{u₃, v₃}} (f : DirectedGraphHom G₁ G₂) (g : DirectedGraphHom G₂ G₃) :
    DirectedGraphHom G₁ G₃ :=
  ⟨fun x => g.onNode (f.onNode x), fun a => g.onArc (f.onArc a),
    fun a => by rw [f.map_src, g.map_src], fun a => by rw [f.map_tgt, g.map_tgt]⟩

/-- Category structure on `DirectedGraph.{u, v}` (`Gph`). -/
instance instCategoryDirectedGraph : Category (DirectedGraph.{u, v}) where
  Hom G G' := DirectedGraphHom G G'
  id := DirectedGraphHom.id
  comp f g := DirectedGraphHom.comp f g

/-- Evaluation of identity morphism on nodes. -/
@[simp] theorem directedGraph_id_onNode (G : DirectedGraph.{u, v}) (x : G.Node) :
    (𝟙 G : G ⟶ G).onNode x = x := rfl

/-- Evaluation of identity morphism on arcs. -/
@[simp] theorem directedGraph_id_onArc (G : DirectedGraph.{u, v}) (a : G.Arc) :
    (𝟙 G : G ⟶ G).onArc a = a := rfl

/-- Evaluation of composed morphisms on nodes. -/
@[simp] theorem directedGraph_comp_onNode {G₁ G₂ G₃ : DirectedGraph.{u, v}}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : G₁.Node) : (f ≫ g).onNode x = g.onNode (f.onNode x) := rfl

/-- Evaluation of composed morphisms on arcs. -/
@[simp] theorem directedGraph_comp_onArc {G₁ G₂ G₃ : DirectedGraph.{u, v}}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (a : G₁.Arc) : (f ≫ g).onArc a = g.onArc (f.onArc a) := rfl

/-- Diagram functor associated to a directed graph `G`, sending `0 ↦ Arc`, `1 ↦ Node`,
`left ↦ src`, and `right ↦ tgt`. -/
@[expose]
def directedGraphToDiagram (G : DirectedGraph.{u, u}) : WalkingParallelPair ⥤ Type u where
  obj | .zero => G.Arc | .one => G.Node
  map {X Y} f := match X, Y, f with
    | .zero, .one, .left => TypeCat.ofHom G.src
    | .zero, .one, .right => TypeCat.ofHom G.tgt
    | .zero, .zero, .id _ => 𝟙 G.Arc
    | .one, .one, .id _ => 𝟙 G.Node
  map_id | .zero => rfl | .one => rfl
  map_comp {X _ _} f g := by cases f <;> cases g <;> (try cases X) <;> simp <;> rfl

/-- Functor from `DirectedGraph.{u, u}` to `WalkingParallelPair ⥤ Type u`. -/
@[expose]
def toPresheafFunctor : DirectedGraph.{u, u} ⥤ (WalkingParallelPair ⥤ Type u) where
  obj := directedGraphToDiagram
  map f :=
    { app := fun | .zero => TypeCat.ofHom f.onArc | .one => TypeCat.ofHom f.onNode
      naturality := fun {X _} h => by
        cases h
        · ext a; exact f.map_src a
        · ext a; exact f.map_tgt a
        · cases X <;> simp [directedGraphToDiagram] }
  map_id _ := by ext (_ | _) _ <;> rfl
  map_comp _ _ := by ext (_ | _) _ <;> rfl

/-- Inverse functor building a `DirectedGraph.{u, u}` from `F : WalkingParallelPair ⥤ Type u`. -/
@[expose]
def ofPresheafFunctor : (WalkingParallelPair ⥤ Type u) ⥤ DirectedGraph.{u, u} where
  obj F := ⟨F.obj .one, F.obj .zero, fun a => F.map .left a, fun a => F.map .right a⟩
  map η := ⟨fun x => η.app .one x, fun a => η.app .zero a,
    fun a => ConcreteCategory.congr_hom (η.naturality .left) a,
    fun a => ConcreteCategory.congr_hom (η.naturality .right) a⟩

/-- Action of `toPresheafFunctor` on `WalkingParallelPair.zero`. -/
@[simp] theorem toPresheafFunctor_obj_zero (G : DirectedGraph.{u, u}) :
    (toPresheafFunctor.obj G).obj .zero = G.Arc := rfl

/-- Action of `toPresheafFunctor` on `WalkingParallelPair.one`. -/
@[simp] theorem toPresheafFunctor_obj_one (G : DirectedGraph.{u, u}) :
    (toPresheafFunctor.obj G).obj .one = G.Node := rfl

/-- Action of `toPresheafFunctor` on `WalkingParallelPairHom.left`. -/
@[simp] theorem toPresheafFunctor_map_left (G : DirectedGraph.{u, u}) :
    (toPresheafFunctor.obj G).map .left = TypeCat.ofHom G.src := rfl

/-- Action of `toPresheafFunctor` on `WalkingParallelPairHom.right`. -/
@[simp] theorem toPresheafFunctor_map_right (G : DirectedGraph.{u, u}) :
    (toPresheafFunctor.obj G).map .right = TypeCat.ofHom G.tgt := rfl

/-- Equivalence of categories between `DirectedGraph.{u, u}` and diagrams
`WalkingParallelPair ⥤ Type u`. -/
def directedGraphEquivPresheaf : DirectedGraph.{u, u} ≌ (WalkingParallelPair ⥤ Type u) where
  functor := toPresheafFunctor
  inverse := ofPresheafFunctor
  unitIso := NatIso.ofComponents
    (fun _ => ⟨⟨fun x => x, fun a => a, fun _ => rfl, fun _ => rfl⟩,
      ⟨fun x => x, fun a => a, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩) (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun | .zero => Iso.refl (F.obj .zero) | .one => Iso.refl (F.obj .one))
      (fun {X _} h => by
        cases h
        · ext a; simp [toPresheafFunctor, ofPresheafFunctor, directedGraphToDiagram]
        · ext a; simp [toPresheafFunctor, ofPresheafFunctor, directedGraphToDiagram]
        · cases X <;> simp [toPresheafFunctor, ofPresheafFunctor, directedGraphToDiagram]))
    (fun _ => by ext (_ | _) _ <;> rfl)
  functor_unitIso_comp _ := by ext (_ | _) _ <;> rfl

/-! ### Cycle Graphs, Directed Walks, Acyclicity, DNNs, and Simple RNN -/

/-- The directed `n`-cycle graph `C_n` (`n > 0`) on `Fin n` with arcs `i → (i + 1) mod n`. -/
abbrev cycleGraph (n : ℕ) (hn : 0 < n) : DirectedGraph.{0, 0} :=
  ⟨Fin n, Fin n, fun i => i, fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩⟩

/-- Source of arc `i` in `cycleGraph n hn`. -/
@[simp] theorem cycleGraph_src (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (cycleGraph n hn).src i = i := rfl

/-- Target of arc `i` in `cycleGraph n hn`. -/
@[simp] theorem cycleGraph_tgt (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (cycleGraph n hn).tgt i = ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- A directed graph `G` is acyclic if there is no graph morphism from `C_n` into `G` for any
`n > 0`. -/
def IsAcyclic (G : DirectedGraph.{u, v}) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), IsEmpty (DirectedGraphHom (cycleGraph n hn) G)

/-- Characterization of `IsAcyclic` on arbitrary universe levels. -/
@[simp] theorem isAcyclic_def (G : DirectedGraph.{u, v}) :
    IsAcyclic G ↔ ∀ (n : ℕ) (hn : 0 < n), IsEmpty (DirectedGraphHom (cycleGraph n hn) G) :=
  Iff.rfl

/-- Characterization of `IsAcyclic` in `DirectedGraph.{0, 0}` via categorical morphisms
`cycleGraph n hn ⟶ G`. -/
theorem isAcyclic_iff_hom_empty (G : DirectedGraph.{0, 0}) :
    IsAcyclic G ↔ ∀ (n : ℕ) (hn : 0 < n), IsEmpty (cycleGraph n hn ⟶ G) := Iff.rfl

/-- An acyclic directed graph has no self-loops. -/
theorem IsAcyclic.no_self_loop {G : DirectedGraph.{u, v}} (hG : IsAcyclic G) (a : G.Arc) :
    G.src a ≠ G.tgt a := fun hloop =>
  (hG 1 Nat.zero_lt_one).false ⟨fun _ => G.src a, fun _ => a, fun _ => rfl, fun _ => hloop⟩

/-- Directed walks in a directed multigraph `G` from node `x` to node `y`. -/
inductive DirectedWalk (G : DirectedGraph.{u, v}) : G.Node → G.Node → Type (max u v) where
  | nil (x : G.Node) : DirectedWalk G x x
  | cons {x y z : G.Node} (a : G.Arc) (hsrc : G.src a = x) (htgt : G.tgt a = y)
      (rest : DirectedWalk G y z) : DirectedWalk G x z

/-- Number of arcs in a directed walk. -/
@[expose]
def DirectedWalk.length {G : DirectedGraph.{u, v}} {x y : G.Node} : DirectedWalk G x y → ℕ
  | .nil _ => 0
  | .cons _ _ _ rest => rest.length + 1

/-- Length of the trivial walk is `0`. -/
@[simp] theorem DirectedWalk.length_nil {G : DirectedGraph.{u, v}} (x : G.Node) :
    (DirectedWalk.nil (G := G) x).length = 0 := rfl

/-- Length of a `cons` walk increases by `1`. -/
@[simp] theorem DirectedWalk.length_cons {G : DirectedGraph.{u, v}} {x y z : G.Node}
    (a : G.Arc) (hsrc : G.src a = x) (htgt : G.tgt a = y) (rest : DirectedWalk G y z) :
    (DirectedWalk.cons a hsrc htgt rest).length = rest.length + 1 := rfl

private def walkNodeAt {G : DirectedGraph.{u, v}} {x y : G.Node} :
    (p : DirectedWalk G x y) → Fin (p.length + 1) → G.Node
  | .nil x, _ => x
  | .cons _ _ _ rest, i => Fin.cases x (walkNodeAt rest) i

private theorem walkNodeAt_zero {G : DirectedGraph.{u, v}} {x y : G.Node}
    (p : DirectedWalk G x y) : walkNodeAt p 0 = x := by cases p <;> rfl

private theorem walkNodeAt_last {G : DirectedGraph.{u, v}} {x y : G.Node} :
    (p : DirectedWalk G x y) → walkNodeAt p (Fin.last p.length) = y
  | .nil _ => rfl
  | .cons _ _ _ rest => by
      change Fin.cases _ (walkNodeAt rest) (Fin.last rest.length).succ = y
      rw [Fin.cases_succ, walkNodeAt_last]

private def walkArcAt {G : DirectedGraph.{u, v}} {x y : G.Node} :
    (p : DirectedWalk G x y) → Fin p.length → G.Arc
  | .nil _, i => Fin.elim0 i
  | .cons a _ _ rest, i => Fin.cases a (walkArcAt rest) i

private theorem walkArcAt_src {G : DirectedGraph.{u, v}} {x y : G.Node} :
    (p : DirectedWalk G x y) → (i : Fin p.length) → G.src (walkArcAt p i) = walkNodeAt p i.castSucc
  | .nil _, i => Fin.elim0 i
  | .cons _ hsrc _ rest, i => Fin.cases hsrc (fun j => by
      change G.src (walkArcAt rest j) = Fin.cases _ (walkNodeAt rest) j.succ.castSucc
      rw [← Fin.succ_castSucc, Fin.cases_succ, walkArcAt_src]) i

private theorem walkArcAt_tgt {G : DirectedGraph.{u, v}} {x y : G.Node} :
    (p : DirectedWalk G x y) → (i : Fin p.length) → G.tgt (walkArcAt p i) = walkNodeAt p i.succ
  | .nil _, i => Fin.elim0 i
  | .cons a _ htgt rest, i => Fin.cases
      (by change G.tgt a = walkNodeAt rest 0; rwa [walkNodeAt_zero]) (walkArcAt_tgt rest) i

private def homOfClosedWalk {G : DirectedGraph.{u, v}} {x : G.Node}
    (p : DirectedWalk G x x) (hp : 0 < p.length) :
    DirectedGraphHom (cycleGraph p.length hp) G where
  onNode i := walkNodeAt p i.castSucc
  onArc i := walkArcAt p i
  map_src i := (walkArcAt_src p i).symm
  map_tgt i := by
    rw [walkArcAt_tgt p i]
    by_cases hlt : i.val + 1 < p.length
    · congr 1; ext; exact Nat.mod_eq_of_lt hlt
    · have heq : i.val + 1 = p.length := by omega
      have hmod : ((cycleGraph p.length hp).tgt i).castSucc = 0 := by ext; simp [heq]
      have hsucc : i.succ = Fin.last p.length := by ext; exact heq
      rw [hmod, walkNodeAt_zero, hsucc, walkNodeAt_last]

private theorem exists_walk_of_cycleHom {G : DirectedGraph.{u, v}} {n : ℕ} (hn : 0 < n)
    (f : DirectedGraphHom (cycleGraph n hn) G) :
    ∀ m ≤ n, ∀ x : G.Node, x = f.onNode ⟨(n - m) % n, Nat.mod_lt _ hn⟩ →
      ∃ w : DirectedWalk G x (f.onNode ⟨0, hn⟩), w.length = m
  | 0, _, x, hx => by
      have h0 : (⟨(n - 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp
      rw [h0] at hx; subst hx; exact ⟨DirectedWalk.nil _, rfl⟩
  | m + 1, hm, x, hx => by
      rcases exists_walk_of_cycleHom hn f m (Nat.le_of_succ_le hm)
        (f.onNode ⟨(n - m) % n, Nat.mod_lt _ hn⟩) rfl with ⟨prev, hprev⟩
      let j : Fin n := ⟨n - (m + 1), by omega⟩
      have hj : (⟨(n - (m + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
        ext; exact Nat.mod_eq_of_lt (by omega)
      have hnext : (cycleGraph n hn).tgt j = ⟨(n - m) % n, Nat.mod_lt _ hn⟩ := by
        ext; change (n - (m + 1) + 1) % n = (n - m) % n; congr 1; omega
      exact ⟨DirectedWalk.cons (f.onArc j) (by rw [← f.map_src j, cycleGraph_src, ← hj, hx])
        (by rw [← f.map_tgt j, hnext]) prev, by simp [hprev]⟩

/-- A directed graph is acyclic if and only if it admits no closed directed walk of positive
length. -/
theorem isAcyclic_iff_no_closed_walk (G : DirectedGraph.{u, v}) :
    IsAcyclic G ↔ ∀ (x : G.Node) (p : DirectedWalk G x x), p.length = 0 := by
  refine ⟨fun hG x p => by_contra fun hlen => (hG p.length (Nat.pos_of_ne_zero hlen)).false
    (homOfClosedWalk p (Nat.pos_of_ne_zero hlen)), fun hno n hn => ⟨fun f => ?_⟩⟩
  have h0 : (⟨0, hn⟩ : Fin n) = ⟨(n - n) % n, Nat.mod_lt _ hn⟩ := by ext; simp
  rcases exists_walk_of_cycleHom hn f n le_rfl (f.onNode ⟨0, hn⟩) (congrArg f.onNode h0) with
    ⟨w, hw⟩
  have hz := hno (f.onNode ⟨0, hn⟩) w
  omega

private theorem strictMono_potential_along_walk {G : DirectedGraph.{u, v}}
    (φ : G.Node → ℕ) (hφ : ∀ a : G.Arc, φ (G.src a) < φ (G.tgt a)) :
    ∀ {x y : G.Node} (p : DirectedWalk G x y), 0 < p.length → φ x < φ y
  | _, _, .nil _, hp => absurd hp (Nat.lt_irrefl 0)
  | _, _, .cons a hsrc htgt (.nil _), _ => by have ha := hφ a; rwa [hsrc, htgt] at ha
  | _, _, .cons a hsrc htgt (.cons b hsrc' htgt' rest), _ => by
      have ha := hφ a; rw [hsrc, htgt] at ha
      exact Nat.lt_trans ha
        (strictMono_potential_along_walk φ hφ (.cons b hsrc' htgt' rest) (Nat.succ_pos _))

/-- Any directed graph admitting a node potential `φ : G.Node → ℕ` that strictly increases along
every arc is acyclic. -/
theorem isAcyclic_of_strictMono_potential {G : DirectedGraph.{u, v}}
    (φ : G.Node → ℕ) (hφ : ∀ a : G.Arc, φ (G.src a) < φ (G.tgt a)) : IsAcyclic G := by
  rw [isAcyclic_iff_no_closed_walk]
  exact fun x p => by_contra fun hne =>
    Nat.lt_irrefl (φ x) (strictMono_potential_along_walk φ hφ p (Nat.pos_of_ne_zero hne))

/-- Computational directed graph of a layered feedforward deep neural network of depth `d` and
layer widths `widths : Fin (d + 1) → ℕ`. -/
abbrev layeredDnnGraph (d : ℕ) (widths : Fin (d + 1) → ℕ) : DirectedGraph.{0, 0} where
  Node := (i : Fin (d + 1)) × Fin (widths i)
  Arc := (i : Fin d) × Fin (widths i.castSucc) × Fin (widths i.succ)
  src e := ⟨e.1.castSucc, e.2.1⟩
  tgt e := ⟨e.1.succ, e.2.2⟩

/-- The computational graph of any layered feedforward deep neural network is acyclic. -/
theorem isAcyclic_layeredDnnGraph (d : ℕ) (widths : Fin (d + 1) → ℕ) :
    IsAcyclic (layeredDnnGraph d widths) :=
  isAcyclic_of_strictMono_potential (fun x => x.1.val) (fun e => Nat.lt_succ_self e.1.val)

/-- Computational directed graph of a simple recurrent neural network on three nodes `{0, 1, 2}`
with arcs `0 → 1` (input-to-hidden), `1 → 1` (recurrent self-loop), and `1 → 2`
(hidden-to-output). -/
abbrev simpleRnnGraph : DirectedGraph.{0, 0} where
  Node := Fin 3
  Arc := Fin 3
  src | 0 => 0 | 1 => 1 | 2 => 1
  tgt | 0 => 1 | 1 => 1 | 2 => 2

/-- Explicit morphism `C_1 ⟶ simpleRnnGraph` selecting the recurrent self-loop at hidden node
`1`. -/
def simpleRnnSelfLoopHom : cycleGraph 1 (by decide) ⟶ simpleRnnGraph :=
  ⟨fun _ => 1, fun _ => 1, fun _ => rfl, fun _ => rfl⟩

/-- The computational graph of a simple recurrent neural network is not acyclic. -/
theorem not_isAcyclic_simpleRnnGraph : ¬ IsAcyclic simpleRnnGraph := fun hA =>
  (hA 1 (by decide)).false simpleRnnSelfLoopHom

/-! ### Layered Graph Neural Networks and Propagation -/

/-- A layered Graph Neural Network (GNN) consisting of a directed graph `graph`, layer subsets
`layers : Fin (p + 1) → Set graph.Node` satisfying incoming-arc coverage between consecutive
layers, node-indexed real vector spaces `E`, arc-indexed linear maps `l`, and node-indexed
activation maps `σ`. -/
structure GraphNeuralNetwork : Type (max u v w + 1) where
  /-- Underlying directed computational graph. -/
  graph : DirectedGraph.{u, v}
  /-- Highest layer index `p`, giving `p + 1` layers `0, ..., p`. -/
  p : ℕ
  /-- Family of node subsets forming the `p + 1` layers. -/
  layers : Fin (p + 1) → Set graph.Node
  /-- Every node in layer `i + 1` receives at least one incoming arc from a node in layer `i`. -/
  has_incoming_arc : ∀ (i : Fin p), ∀ x' ∈ layers i.succ,
    ∃ x ∈ layers i.castSucc, ∃ a : graph.Arc, graph.src a = x ∧ graph.tgt a = x'
  /-- Real feature vector space associated to each node. -/
  E : graph.Node → Type w
  /-- Additive group instance on each node's feature space. -/
  [addCommGroup : ∀ x, AddCommGroup (E x)]
  /-- Real vector space instance on each node's feature space. -/
  [module : ∀ x, Module ℝ (E x)]
  /-- Linear message-passing transformation along each directed arc. -/
  l : ∀ a : graph.Arc, E (graph.src a) →ₗ[ℝ] E (graph.tgt a)
  /-- Non-linear activation function at each node. -/
  σ : ∀ x : graph.Node, E x → E x

attribute [local instance] GraphNeuralNetwork.addCommGroup GraphNeuralNetwork.module

/-- Cyclic layer index `r_t = t mod (p + 1)` active at discrete time step `t`. -/
@[expose]
def gnnLayerIndex (p t : ℕ) : Fin (p + 1) := ⟨t % (p + 1), Nat.mod_lt t (Nat.succ_pos p)⟩

/-- Unapplied definitional equation for `gnnLayerIndex`. -/
theorem gnnLayerIndex_def :
    gnnLayerIndex = fun p t => ⟨t % (p + 1), Nat.mod_lt t (Nat.succ_pos p)⟩ := rfl

/-- Underlying natural-number value of `gnnLayerIndex p t`. -/
@[simp] theorem gnnLayerIndex_val (p t : ℕ) : (gnnLayerIndex p t).val = t % (p + 1) := rfl

/-- Incoming arcs `A^N_x` into node `x` originating from nodes in layer `r`. -/
abbrev incomingLayerArcSet (N : GraphNeuralNetwork.{u, v, w}) (r : Fin (N.p + 1))
    (x : N.graph.Node) : Set N.graph.Arc :=
  {a : N.graph.Arc | N.graph.src a ∈ N.layers r ∧ N.graph.tgt a = x}

/-- Membership characterization for `incomingLayerArcSet`. -/
@[simp] theorem mem_incomingLayerArcSet_iff (N : GraphNeuralNetwork.{u, v, w}) (r : Fin (N.p + 1))
    (x : N.graph.Node) (a : N.graph.Arc) :
    a ∈ incomingLayerArcSet N r x ↔ N.graph.src a ∈ N.layers r ∧ N.graph.tgt a = x := Iff.rfl

/-- Evaluation of arc `a`'s linear map on state `u` transported to the target fiber `N.E x`
along `ha : N.graph.tgt a = x`. -/
@[expose]
def arcLinearEval (N : GraphNeuralNetwork.{u, v, w}) (u : ∀ y : N.graph.Node, N.E y)
    {x : N.graph.Node} (a : N.graph.Arc) (ha : N.graph.tgt a = x) : N.E x :=
  cast (congrArg N.E ha) (N.l a (u (N.graph.src a)))

/-- Evaluation of `arcLinearEval` when `ha = rfl`. -/
@[simp] theorem arcLinearEval_rfl (N : GraphNeuralNetwork.{u, v, w})
    (u : ∀ y : N.graph.Node, N.E y) (a : N.graph.Arc) :
    arcLinearEval N u a rfl = N.l a (u (N.graph.src a)) := rfl

/-- One discrete-time propagation step of a GNN from step `t` to `t + 1`: nodes in
`N.layers (gnnLayerIndex N.p (t + 1))` update via `σ_x (∑_{a ∈ A^N_x} l_a(u_{src(a)}))`, while
nodes outside the active target layer retain their feature vectors. -/
noncomputable def gnnStep (N : GraphNeuralNetwork.{u, v, w}) (t : ℕ)
    (u : ∀ y : N.graph.Node, N.E y) (x : N.graph.Node) : N.E x := by
  classical
  exact if x ∈ N.layers (gnnLayerIndex N.p (t + 1)) then
    N.σ x (∑ᶠ a : incomingLayerArcSet N (gnnLayerIndex N.p t) x, arcLinearEval N u a.1 a.2.2)
  else u x

/-- Value of `gnnStep` at a node `x` belonging to the active target layer `r_{t+1}`. -/
theorem gnnStep_apply_of_mem (N : GraphNeuralNetwork.{u, v, w}) (t : ℕ)
    (u : ∀ y : N.graph.Node, N.E y) {x : N.graph.Node}
    (hx : x ∈ N.layers (gnnLayerIndex N.p (t + 1))) :
    gnnStep N t u x =
      N.σ x (∑ᶠ a : incomingLayerArcSet N (gnnLayerIndex N.p t) x,
        arcLinearEval N u a.1 a.2.2) := by
  classical
  simp [gnnStep, hx]

/-- Value of `gnnStep` at a node `x` outside the active target layer `r_{t+1}`. -/
theorem gnnStep_apply_of_not_mem (N : GraphNeuralNetwork.{u, v, w}) (t : ℕ)
    (u : ∀ y : N.graph.Node, N.E y) {x : N.graph.Node}
    (hx : x ∉ N.layers (gnnLayerIndex N.p (t + 1))) : gnnStep N t u x = u x := by
  classical
  simp [gnnStep, hx]

/-- Finite-sum formula for `gnnStep` when the incoming arc subtype from layer `r_t` into `x`
carries a `Fintype` instance. -/
theorem gnnStep_apply_of_mem_fintype (N : GraphNeuralNetwork.{u, v, w}) (t : ℕ)
    (u : ∀ y : N.graph.Node, N.E y) {x : N.graph.Node}
    (hx : x ∈ N.layers (gnnLayerIndex N.p (t + 1)))
    [Fintype (incomingLayerArcSet N (gnnLayerIndex N.p t) x)] :
    gnnStep N t u x =
      N.σ x (∑ a : incomingLayerArcSet N (gnnLayerIndex N.p t) x,
        arcLinearEval N u a.1 a.2.2) := by
  rw [gnnStep_apply_of_mem N t u hx, finsum_eq_sum_of_fintype]

/-- Iterated GNN trajectory starting from initial node state `u₀`. -/
noncomputable def gnnTrajectory (N : GraphNeuralNetwork.{u, v, w})
    (u₀ : ∀ y : N.graph.Node, N.E y) : ℕ → ∀ y : N.graph.Node, N.E y
  | 0 => u₀
  | t + 1 => gnnStep N t (gnnTrajectory N u₀ t)

/-- Initial state of `gnnTrajectory`. -/
@[simp] theorem gnnTrajectory_zero (N : GraphNeuralNetwork.{u, v, w})
    (u₀ : ∀ y : N.graph.Node, N.E y) : gnnTrajectory N u₀ 0 = u₀ := by rfl

/-- Recurrence step of `gnnTrajectory`. -/
@[simp] theorem gnnTrajectory_succ (N : GraphNeuralNetwork.{u, v, w})
    (u₀ : ∀ y : N.graph.Node, N.E y) (t : ℕ) :
    gnnTrajectory N u₀ (t + 1) = gnnStep N t (gnnTrajectory N u₀ t) := by rfl

/-! #### Specializations to Single-Layer GNNs, Feedforward DNNs, and Simple RNNs -/

/-- Classical single-layer Graph Neural Network (`p = 0`, single layer `N_0 = Set.univ`). -/
abbrev singleLayerGNN (G : DirectedGraph.{u, v}) (E : G.Node → Type w)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (l : ∀ a : G.Arc, E (G.src a) →ₗ[ℝ] E (G.tgt a))
    (σ : ∀ x : G.Node, E x → E x) : GraphNeuralNetwork.{u, v, w} :=
  { graph := G, p := 0, layers := fun _ => Set.univ, has_incoming_arc := Fin.elim0,
    E := E, l := l, σ := σ }

/-- In a classical single-layer GNN with finitely many incoming arcs at `x`, every node updates
at every step by aggregating over all incoming arcs `inArcs G x`. -/
theorem gnnStep_singleLayerGNN (G : DirectedGraph.{u, v}) (E : G.Node → Type w)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (l : ∀ a : G.Arc, E (G.src a) →ₗ[ℝ] E (G.tgt a))
    (σ : ∀ x : G.Node, E x → E x) (t : ℕ) (u : ∀ y : G.Node, E y) (x : G.Node)
    [Fintype (inArcs G x)] :
    gnnStep (singleLayerGNN G E l σ) t u x =
      σ x (∑ a : inArcs G x, arcLinearEval (singleLayerGNN G E l σ) u a.1 a.2) := by
  let N := singleLayerGNN G E l σ
  let e : incomingLayerArcSet N (gnnLayerIndex N.p t) x ≃ inArcs G x :=
    ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, ⟨Set.mem_univ _, a.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype (incomingLayerArcSet N (gnnLayerIndex N.p t) x) := Fintype.ofEquiv _ e.symm
  rw [gnnStep_apply_of_mem_fintype N t u (Set.mem_univ x)]
  exact congrArg (σ x) (Fintype.sum_equiv e _ _ (fun _ => rfl))

/-- Realization of a depth-`d` feedforward deep neural network with positive layer widths
`widths`, weight matrices `W`, bias vectors `b`, and scalar activation `act` as a layered GNN on
`layeredDnnGraph d widths`. -/
abbrev dnnToGNN (d : ℕ) (widths : Fin (d + 1) → ℕ) (hwidths : ∀ i, 0 < widths i)
    (W : ∀ i : Fin d, Matrix (Fin (widths i.succ)) (Fin (widths i.castSucc)) ℝ)
    (b : ∀ i : Fin d, Fin (widths i.succ) → ℝ)
    (act : ℝ → ℝ) : GraphNeuralNetwork.{0, 0, 0} where
  graph := layeredDnnGraph d widths
  p := d
  layers k := {x | x.1 = k}
  has_incoming_arc i x' hx' := by
    rcases x' with ⟨k, j_out⟩; change k = i.succ at hx'; subst hx'
    exact ⟨⟨i.castSucc, ⟨0, hwidths i.castSucc⟩⟩, rfl, ⟨i, ⟨0, hwidths i.castSucc⟩, j_out⟩,
      rfl, rfl⟩
  E _ := ℝ
  l e := LinearMap.mulLeft ℝ (W e.1 e.2.2 e.2.1)
  σ x := (Fin.cases (motive := fun k => Fin (widths k) → ℝ → ℝ)
    (fun _ z => z) (fun i j z => act (z + b i j)) x.1) x.2

/-- Node activation in `dnnToGNN` at hidden/output layer `i.succ`. -/
@[simp] theorem dnnToGNN_σ_succ (d : ℕ) (widths : Fin (d + 1) → ℕ) (hwidths : ∀ i, 0 < widths i)
    (W : ∀ i : Fin d, Matrix (Fin (widths i.succ)) (Fin (widths i.castSucc)) ℝ)
    (b : ∀ i : Fin d, Fin (widths i.succ) → ℝ) (act : ℝ → ℝ)
    (i : Fin d) (j : Fin (widths i.succ)) (z : ℝ) :
    (dnnToGNN d widths hwidths W b act).σ ⟨i.succ, j⟩ z = act (z + b i j) := rfl

/-- The underlying graph of `dnnToGNN` is acyclic. -/
theorem isAcyclic_dnnToGNN (d : ℕ) (widths : Fin (d + 1) → ℕ) (hwidths : ∀ i, 0 < widths i)
    (W : ∀ i : Fin d, Matrix (Fin (widths i.succ)) (Fin (widths i.castSucc)) ℝ)
    (b : ∀ i : Fin d, Fin (widths i.succ) → ℝ) (act : ℝ → ℝ) :
    IsAcyclic (dnnToGNN d widths hwidths W b act).graph :=
  isAcyclic_layeredDnnGraph d widths

/-- Forward propagation of `dnnToGNN` at time step `t < d` computes the exact affine-activation
layer update `act ((W_t *ᵥ u_t)_j + b_t_j)` on every neuron `j` of layer `t + 1`. -/
theorem gnnStep_dnnToGNN (d : ℕ) (widths : Fin (d + 1) → ℕ) (hwidths : ∀ i, 0 < widths i)
    (W : ∀ i : Fin d, Matrix (Fin (widths i.succ)) (Fin (widths i.castSucc)) ℝ)
    (b : ∀ i : Fin d, Fin (widths i.succ) → ℝ) (act : ℝ → ℝ)
    (i : Fin d) (u : (layeredDnnGraph d widths).Node → ℝ) (j_out : Fin (widths i.succ)) :
    gnnStep (dnnToGNN d widths hwidths W b act) i.val u ⟨i.succ, j_out⟩ =
      act (((W i).mulVec (fun j_in => u ⟨i.castSucc, j_in⟩)) j_out + b i j_out) := by
  classical
  let N := dnnToGNN d widths hwidths W b act
  have hrt : gnnLayerIndex d i.val = i.castSucc :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt))
  have hrt1 : gnnLayerIndex d (i.val + 1) = i.succ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.add_lt_add_right i.isLt 1))
  have hmem : (⟨i.succ, j_out⟩ : N.graph.Node) ∈ N.layers (gnnLayerIndex N.p (i.val + 1)) :=
    hrt1.symm
  let e : Fin (widths i.castSucc) ≃
      incomingLayerArcSet N (gnnLayerIndex N.p i.val) ⟨i.succ, j_out⟩ :=
    ⟨fun j_in => ⟨⟨i, j_in, j_out⟩, ⟨hrt.symm, rfl⟩⟩,
      fun ⟨⟨_, j_in', _⟩, ha⟩ => (Fin.succ_inj.mp (congrArg Sigma.fst ha.2)) ▸ j_in',
      fun _ => rfl, fun ⟨⟨_, _, _⟩, ha⟩ => by
        cases Fin.succ_inj.mp (congrArg Sigma.fst ha.2)
        cases eq_of_heq (Sigma.mk.inj ha.2).2; rfl⟩
  let _ := Fintype.ofEquiv _ e
  rw [gnnStep_apply_of_mem_fintype N i.val u hmem, dnnToGNN_σ_succ]; congr 2
  exact (Fintype.sum_equiv e (fun j_in => W i j_out j_in * u ⟨i.castSucc, j_in⟩) _
    (fun _ => rfl)).symm

/-- Node-indexed vector space family on `simpleRnnGraph` assigning input space `X` to node `0`,
hidden state space `H` to node `1`, and output space `Y` to node `2`. -/
abbrev rnnNodeSpace (X H Y : Type w) : Fin 3 → Type w
  | 0 => X | 1 => H | 2 => Y

/-- Realization of a simple Elman recurrent neural network `(W_xh, W_hh, W_hy, σ_h, σ_y)` as a
GNN on `simpleRnnGraph` with layers `N_0 = {0, 1}` and `N_1 = {1, 2}`. -/
abbrev rnnToGNN {X H Y : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (W_xh : X →ₗ[ℝ] H) (W_hh : H →ₗ[ℝ] H) (W_hy : H →ₗ[ℝ] Y)
    (σ_h : H → H) (σ_y : Y → Y) : GraphNeuralNetwork.{0, 0, w} where
  graph := simpleRnnGraph
  p := 1
  layers | 0 => {0, 1} | 1 => {1, 2}
  has_incoming_arc i x' hx' := by
    fin_cases i; change x' ∈ ({1, 2} : Set (Fin 3)) at hx'; rcases hx' with rfl | rfl
    · exact ⟨0, Or.inl rfl, 0, rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, 2, rfl, rfl⟩
  E := rnnNodeSpace X H Y
  addCommGroup | 0 => ‹AddCommGroup X› | 1 => ‹AddCommGroup H› | 2 => ‹AddCommGroup Y›
  module | 0 => ‹Module ℝ X› | 1 => ‹Module ℝ H› | 2 => ‹Module ℝ Y›
  l | 0 => W_xh | 1 => W_hh | 2 => W_hy
  σ | 0 => fun z => z | 1 => σ_h | 2 => σ_y

/-- The underlying computational graph of `rnnToGNN` is not acyclic. -/
theorem not_isAcyclic_rnnToGNN {X H Y : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (W_xh : X →ₗ[ℝ] H) (W_hh : H →ₗ[ℝ] H) (W_hy : H →ₗ[ℝ] Y)
    (σ_h : H → H) (σ_y : Y → Y) : ¬ IsAcyclic (rnnToGNN W_xh W_hh W_hy σ_h σ_y).graph :=
  not_isAcyclic_simpleRnnGraph

/-- At step `t = 0`, `rnnToGNN` updates hidden node `1` by `σ_h (W_xh (u 0) + W_hh (u 1))`. -/
theorem gnnStep_rnnToGNN_hidden {X H Y : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (W_xh : X →ₗ[ℝ] H) (W_hh : H →ₗ[ℝ] H) (W_hy : H →ₗ[ℝ] Y)
    (σ_h : H → H) (σ_y : Y → Y) (u : ∀ i : Fin 3, rnnNodeSpace X H Y i) :
    gnnStep (rnnToGNN W_xh W_hh W_hy σ_h σ_y) 0 u 1 = σ_h (W_xh (u 0) + W_hh (u 1)) := by
  classical
  let N := rnnToGNN W_xh W_hh W_hy σ_h σ_y
  let e : Fin 2 ≃ incomingLayerArcSet N (gnnLayerIndex N.p 0) 1 :=
    ⟨fun | 0 => ⟨0, ⟨Or.inl rfl, rfl⟩⟩ | 1 => ⟨1, ⟨Or.inr rfl, rfl⟩⟩,
      fun a => if a.1 = 0 then 0 else 1, fun i => by fin_cases i <;> rfl,
      fun ⟨a, ha⟩ => by fin_cases a <;> first | rfl | exact False.elim (by cases ha.2)⟩
  let _ := Fintype.ofEquiv _ e
  rw [gnnStep_apply_of_mem_fintype N 0 u (Or.inl rfl)]; congr 1
  rw [← Fintype.sum_equiv e (fun i => arcLinearEval N u (e i).1 (e i).2.2) _ (fun _ => rfl),
    Fin.sum_univ_two]; rfl

/-- At step `t = 0`, `rnnToGNN` updates output node `2` by `σ_y (W_hy (u 1))`. -/
theorem gnnStep_rnnToGNN_output {X H Y : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H] [AddCommGroup Y] [Module ℝ Y]
    (W_xh : X →ₗ[ℝ] H) (W_hh : H →ₗ[ℝ] H) (W_hy : H →ₗ[ℝ] Y)
    (σ_h : H → H) (σ_y : Y → Y) (u : ∀ i : Fin 3, rnnNodeSpace X H Y i) :
    gnnStep (rnnToGNN W_xh W_hh W_hy σ_h σ_y) 0 u 2 = σ_y (W_hy (u 1)) := by
  classical
  let N := rnnToGNN W_xh W_hh W_hy σ_h σ_y
  let e : Fin 1 ≃ incomingLayerArcSet N (gnnLayerIndex N.p 0) 2 :=
    ⟨fun _ => ⟨2, ⟨Or.inr rfl, rfl⟩⟩, fun _ => 0, fun i => by fin_cases i; rfl,
      fun ⟨a, ha⟩ => by fin_cases a <;> first | rfl | exact False.elim (by cases ha.2)⟩
  let _ := Fintype.ofEquiv _ e
  rw [gnnStep_apply_of_mem_fintype N 0 u (Or.inr rfl)]; congr 1
  rw [← Fintype.sum_equiv e (fun i => arcLinearEval N u (e i).1 (e i).2.2) _ (fun _ => rfl),
    Fin.sum_univ_one]; rfl

/-! ### Initial/Final Boundary Nodes and Naive Set-Union Counterexample -/

/-- Initial boundary nodes `G_in` having no incoming arcs (`G(*, x) = ∅`). -/
abbrev initialNodes (G : DirectedGraph.{u, v}) : Set G.Node := {x : G.Node | IsEmpty (inArcs G x)}

/-- Final boundary nodes `G_out` having no outgoing arcs (`G(x, *) = ∅`). -/
abbrev finalNodes (G : DirectedGraph.{u, v}) : Set G.Node := {x : G.Node | IsEmpty (outArcs G x)}

/-- Membership characterization for `initialNodes`. -/
@[simp] theorem mem_initialNodes_iff (G : DirectedGraph.{u, v}) (x : G.Node) :
    x ∈ initialNodes G ↔ IsEmpty (inArcs G x) := Iff.rfl

/-- Membership characterization for `finalNodes`. -/
@[simp] theorem mem_finalNodes_iff (G : DirectedGraph.{u, v}) (x : G.Node) :
    x ∈ finalNodes G ↔ IsEmpty (outArcs G x) := Iff.rfl

/-- Directed graph built from explicit node and arc subsets `N ⊆ V` and `A ⊆ V × V` in an ambient
label type `V`, used to test literal set-theoretic union `(N_F ∪ N_G, A_F ∪ A_G)`. -/
abbrev embeddedDirectedGraph {V : Type u} (N : Set V) (A : Set (V × V))
    (hA : ∀ e ∈ A, e.1 ∈ N ∧ e.2 ∈ N) : DirectedGraph.{u, u} :=
  ⟨N, A, fun e => ⟨e.1.1, (hA e.1 e.2).1⟩, fun e => ⟨e.1.2, (hA e.1 e.2).2⟩⟩

private theorem mem_image_initialNodes_embedded {V : Type u} {N : Set V} {A : Set (V × V)}
    (hA : ∀ e ∈ A, e.1 ∈ N ∧ e.2 ∈ N) (x : V) :
    x ∈ Subtype.val '' initialNodes (embeddedDirectedGraph N A hA) ↔ x ∈ N ∧ ∀ y : V, (y, x) ∉ A :=
  ⟨fun ⟨⟨v, hv⟩, hempty, hveq⟩ => hveq ▸ ⟨hv, fun y hy => hempty.false ⟨⟨(y, v), hy⟩, rfl⟩⟩,
    fun ⟨hx, hno⟩ => ⟨⟨x, hx⟩, ⟨fun ⟨⟨⟨y, _⟩, hyz⟩, hz⟩ => hno y (Subtype.mk.inj hz ▸ hyz)⟩, rfl⟩⟩

private theorem mem_image_finalNodes_embedded {V : Type u} {N : Set V} {A : Set (V × V)}
    (hA : ∀ e ∈ A, e.1 ∈ N ∧ e.2 ∈ N) (x : V) :
    x ∈ Subtype.val '' finalNodes (embeddedDirectedGraph N A hA) ↔ x ∈ N ∧ ∀ y : V, (x, y) ∉ A :=
  ⟨fun ⟨⟨v, hv⟩, hempty, hveq⟩ => hveq ▸ ⟨hv, fun y hy => hempty.false ⟨⟨(v, y), hy⟩, rfl⟩⟩,
    fun ⟨hx, hno⟩ => ⟨⟨x, hx⟩, ⟨fun ⟨⟨⟨_, z⟩, hyz⟩, hy⟩ => hno z (Subtype.mk.inj hy ▸ hyz)⟩, rfl⟩⟩

/-- Counterexample showing that naive set-theoretic graph union `(N_F ∪ N_G, A_F ∪ A_G)` without
disjoint interior relabeling fails on open graphs over `ℕ`: taking `F` with `0 → 3 → 1`
(`F_in = {0}`, `F_out = {1}`) and `G` with `1 → 3 → 2` (`G_in = {1}`, `G_out = {2}`) sharing
interior node `3`, both `F` and `G` are acyclic with matching intermediate boundary `{1}`, yet
their naive union `F ∪ G` contains a spurious 2-cycle `3 → 1 → 3` (`¬ IsAcyclic (F ∪ G)`) and `1`
ceases to be an initial node; moreover, if `G'` uses `0` as its interior node (`1 → 0 → 2`), the
naive union `F ∪ G'` destroys the initial boundary `(F ∪ G')_in = ∅ ≠ {0}`. -/
theorem naiveNetUnion_not_boundary_preserving :
    ∃ (NF NG NG' : Set ℕ) (AF AG AG' : Set (ℕ × ℕ))
      (hF : ∀ e ∈ AF, e.1 ∈ NF ∧ e.2 ∈ NF) (hG : ∀ e ∈ AG, e.1 ∈ NG ∧ e.2 ∈ NG)
      (hG' : ∀ e ∈ AG', e.1 ∈ NG' ∧ e.2 ∈ NG')
      (hFG : ∀ e ∈ AF ∪ AG, e.1 ∈ NF ∪ NG ∧ e.2 ∈ NF ∪ NG)
      (hFG' : ∀ e ∈ AF ∪ AG', e.1 ∈ NF ∪ NG' ∧ e.2 ∈ NF ∪ NG'),
      let F := embeddedDirectedGraph NF AF hF
      let G := embeddedDirectedGraph NG AG hG
      let G' := embeddedDirectedGraph NG' AG' hG'
      let U := embeddedDirectedGraph (NF ∪ NG) (AF ∪ AG) hFG
      let U' := embeddedDirectedGraph (NF ∪ NG') (AF ∪ AG') hFG'
      Subtype.val '' initialNodes F = {0} ∧ Subtype.val '' finalNodes F = {1} ∧
      Subtype.val '' initialNodes G = {1} ∧ Subtype.val '' finalNodes G = {2} ∧
      IsAcyclic F ∧ IsAcyclic G ∧ ¬ IsAcyclic U ∧ (1 : ℕ) ∉ Subtype.val '' initialNodes U ∧
      Subtype.val '' initialNodes G' = {1} ∧ Subtype.val '' finalNodes G' = {2} ∧
      Subtype.val '' initialNodes U' = ∅ := by
  let NF : Set ℕ := {0, 1, 3}; let NG : Set ℕ := {1, 2, 3}; let NG' : Set ℕ := {1, 0, 2}
  let AF : Set (ℕ × ℕ) := {(0, 3), (3, 1)}; let AG : Set (ℕ × ℕ) := {(1, 3), (3, 2)}
  let AG' : Set (ℕ × ℕ) := {(1, 0), (0, 2)}
  have hF : ∀ e ∈ AF, e.1 ∈ NF ∧ e.2 ∈ NF := by rintro ⟨a, b⟩ (h | h) <;> cases h <;> simp [NF]
  have hG : ∀ e ∈ AG, e.1 ∈ NG ∧ e.2 ∈ NG := by rintro ⟨a, b⟩ (h | h) <;> cases h <;> simp [NG]
  have hG' : ∀ e ∈ AG', e.1 ∈ NG' ∧ e.2 ∈ NG' := by
    rintro ⟨a, b⟩ (h | h) <;> cases h <;> simp [NG']
  have hFG : ∀ e ∈ AF ∪ AG, e.1 ∈ NF ∪ NG ∧ e.2 ∈ NF ∪ NG := fun e he =>
    he.elim (fun h => ⟨Or.inl (hF e h).1, Or.inl (hF e h).2⟩)
      (fun h => ⟨Or.inr (hG e h).1, Or.inr (hG e h).2⟩)
  have hFG' : ∀ e ∈ AF ∪ AG', e.1 ∈ NF ∪ NG' ∧ e.2 ∈ NF ∪ NG' := fun e he =>
    he.elim (fun h => ⟨Or.inl (hF e h).1, Or.inl (hF e h).2⟩)
      (fun h => ⟨Or.inr (hG' e h).1, Or.inr (hG' e h).2⟩)
  refine ⟨NF, NG, NG', AF, AG, AG', hF, hG, hG', hFG, hFG', ?_⟩
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; rw [mem_image_initialNodes_embedded]; simp only [NF, AF]; grind
  · ext x; rw [mem_image_finalNodes_embedded]; simp only [NF, AF]; grind
  · ext x; rw [mem_image_initialNodes_embedded]; simp only [NG, AG]; grind
  · ext x; rw [mem_image_finalNodes_embedded]; simp only [NG, AG]; grind
  · refine isAcyclic_of_strictMono_potential
      (fun x => if x.1 = 0 then 0 else if x.1 = 3 then 1 else 2) ?_
    rintro ⟨⟨a, b⟩, h | h⟩ <;> cases h <;> simp
  · refine isAcyclic_of_strictMono_potential
      (fun x => if x.1 = 1 then 0 else if x.1 = 3 then 1 else 2) ?_
    rintro ⟨⟨a, b⟩, h | h⟩ <;> cases h <;> simp
  · intro hU
    refine (hU 2 (by decide)).false
      { onNode := fun i => if i.val = 0 then ⟨3, Or.inl (by simp [NF])⟩
          else ⟨1, Or.inl (by simp [NF])⟩
        onArc := fun i => if i.val = 0 then ⟨(3, 1), Or.inl (Or.inr rfl)⟩
          else ⟨(1, 3), Or.inr (Or.inl rfl)⟩
        map_src := fun i => by fin_cases i <;> rfl
        map_tgt := fun i => by fin_cases i <;> rfl }
  · rw [mem_image_initialNodes_embedded]; rintro ⟨_, hno⟩; exact hno 3 (Or.inl (Or.inr rfl))
  · ext x; rw [mem_image_initialNodes_embedded]; simp only [NG', AG']; grind
  · ext x; rw [mem_image_finalNodes_embedded]; simp only [NG', AG']; grind
  · ext x; rw [mem_image_initialNodes_embedded]; simp only [NF, NG', AF, AG']; grind

/-! ### Open Directed Graphs and the Monoidal Cobordism Category `NetCat` -/

/-- A finite open directed graph from boundary `Fin m` to boundary `Fin n`, consisting of a finite
directed graph equipped with bijections `Fin m ≃ initialNodes graph` and
`Fin n ≃ finalNodes graph`. -/
structure OpenGraph (m n : ℕ) : Type 1 where
  /-- Underlying directed graph. -/
  graph : DirectedGraph.{0, 0}
  /-- Finiteness of the node set. -/
  [finiteNode : Finite graph.Node]
  /-- Finiteness of the arc set. -/
  [finiteArc : Finite graph.Arc]
  /-- Parameterization of initial boundary nodes by `Fin m`. -/
  inIso : Fin m ≃ initialNodes graph
  /-- Parameterization of final boundary nodes by `Fin n`. -/
  outIso : Fin n ≃ finalNodes graph

attribute [local instance] OpenGraph.finiteNode OpenGraph.finiteArc

/-- Boundary-preserving isomorphism between two open directed graphs `F, G : OpenGraph m n`. -/
structure OpenGraphIso {m n : ℕ} (F G : OpenGraph m n) : Type where
  /-- Bijection on nodes. -/
  nodeEquiv : F.graph.Node ≃ G.graph.Node
  /-- Bijection on arcs. -/
  arcEquiv : F.graph.Arc ≃ G.graph.Arc
  /-- Compatibility with source maps. -/
  map_src : ∀ a : F.graph.Arc, nodeEquiv (F.graph.src a) = G.graph.src (arcEquiv a)
  /-- Compatibility with target maps. -/
  map_tgt : ∀ a : F.graph.Arc, nodeEquiv (F.graph.tgt a) = G.graph.tgt (arcEquiv a)
  /-- Preservation of initial boundary parameterization. -/
  map_in : ∀ i : Fin m, nodeEquiv (F.inIso i).1 = (G.inIso i).1
  /-- Preservation of final boundary parameterization. -/
  map_out : ∀ j : Fin n, nodeEquiv (F.outIso j).1 = (G.outIso j).1

/-- Reflexive boundary-preserving open-graph isomorphism. -/
@[expose] def OpenGraphIso.refl {m n : ℕ} (F : OpenGraph m n) : OpenGraphIso F F :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Symmetric boundary-preserving open-graph isomorphism. -/
@[expose] def OpenGraphIso.symm {m n : ℕ} {F G : OpenGraph m n}
    (e : OpenGraphIso F G) : OpenGraphIso G F :=
  ⟨e.nodeEquiv.symm, e.arcEquiv.symm, fun _ => e.nodeEquiv.injective (by simp [e.map_src]),
    fun _ => e.nodeEquiv.injective (by simp [e.map_tgt]),
    fun _ => e.nodeEquiv.injective (by simp [e.map_in]),
    fun _ => e.nodeEquiv.injective (by simp [e.map_out])⟩

/-- Transitive composition of boundary-preserving open-graph isomorphisms. -/
@[expose] def OpenGraphIso.trans {m n : ℕ} {F G H : OpenGraph m n}
    (e₁ : OpenGraphIso F G) (e₂ : OpenGraphIso G H) : OpenGraphIso F H :=
  ⟨e₁.nodeEquiv.trans e₂.nodeEquiv, e₁.arcEquiv.trans e₂.arcEquiv,
    fun a => by simp [e₁.map_src, e₂.map_src], fun a => by simp [e₁.map_tgt, e₂.map_tgt],
    fun i => by simp [e₁.map_in, e₂.map_in], fun j => by simp [e₁.map_out, e₂.map_out]⟩

/-- Equivalence relation of boundary-preserving isomorphism on `OpenGraph m n`. -/
@[expose] def openGraphSetoid (m n : ℕ) : Setoid (OpenGraph m n) where
  r F G := Nonempty (OpenGraphIso F G)
  iseqv := ⟨fun F => ⟨OpenGraphIso.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Open graph induced by a boundary bijection `e : Fin m ≃ Fin n` with `Fin n` nodes and no
arcs (specializing to the identity open graph when `e = Equiv.refl (Fin n)`). -/
abbrev permOpenGraph {m n : ℕ} (e : Fin m ≃ Fin n) : OpenGraph m n where
  graph := { Node := Fin n, Arc := Empty, src := Empty.elim, tgt := Empty.elim }
  inIso := e.trans ⟨fun j => ⟨j, ⟨fun a => Empty.elim a.1⟩⟩, Subtype.val,
    fun _ => rfl, fun _ => rfl⟩
  outIso := ⟨fun j => ⟨j, ⟨fun a => Empty.elim a.1⟩⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩

/-- Identity open graph on `Fin n` with `Fin n` nodes and `Empty` arcs. -/
abbrev OpenGraph.id (n : ℕ) : OpenGraph n n := permOpenGraph (Equiv.refl (Fin n))

/-- Gluing relation on `F.graph.Node ⊕ G.graph.Node` identifying `F.outIso i` with `G.inIso i`
for each `i : Fin k`. -/
@[expose] def GlueRel {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n)
    (u v : F.graph.Node ⊕ G.graph.Node) : Prop :=
  u = v ∨ (∃ i : Fin k, u = Sum.inl (F.outIso i).1 ∧ v = Sum.inr (G.inIso i).1) ∨
    (∃ i : Fin k, u = Sum.inr (G.inIso i).1 ∧ v = Sum.inl (F.outIso i).1)

private theorem equivalence_glueRel {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    Equivalence (GlueRel F G) where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
  trans := by
    rintro _ _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) h₂; · exact h₂
    · rcases h₂ with hEq | ⟨_, hbad, _⟩ | ⟨j, hEq, rfl⟩
      · exact hEq ▸ Or.inr (Or.inl ⟨i, rfl, rfl⟩)
      · cases hbad
      · cases G.inIso.injective (Subtype.ext (Sum.inr.inj hEq)); exact Or.inl rfl
    · rcases h₂ with hEq | ⟨j, hEq, rfl⟩ | ⟨_, hbad, _⟩
      · exact hEq ▸ Or.inr (Or.inr ⟨i, rfl, rfl⟩)
      · cases F.outIso.injective (Subtype.ext (Sum.inl.inj hEq)); exact Or.inl rfl
      · cases hbad

/-- Underlying directed graph obtained by gluing `F : OpenGraph m k` and `G : OpenGraph k n` along
`Fin k`. -/
abbrev glueDirectedGraph {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    DirectedGraph.{0, 0} where
  Node := Quot (GlueRel F G)
  Arc := F.graph.Arc ⊕ G.graph.Arc
  src | .inl a => Quot.mk _ (.inl (F.graph.src a)) | .inr b => Quot.mk _ (.inr (G.graph.src b))
  tgt | .inl a => Quot.mk _ (.inl (F.graph.tgt a)) | .inr b => Quot.mk _ (.inr (G.graph.tgt b))

private theorem glueRel_of_quot_eq {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n)
    {u v : F.graph.Node ⊕ G.graph.Node}
    (h : Quot.mk (GlueRel F G) u = Quot.mk (GlueRel F G) v) : GlueRel F G u v :=
  let S : Setoid (F.graph.Node ⊕ G.graph.Node) := ⟨GlueRel F G, equivalence_glueRel F G⟩
  Quotient.exact (congrArg (Quot.lift (Quotient.mk S) (fun _ _ hr => Quotient.sound hr)) h)

private theorem glue_inl_injective {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    Function.Injective (fun x : F.graph.Node => Quot.mk (GlueRel F G) (.inl x)) := fun _ _ h => by
  rcases glueRel_of_quot_eq F G h with hEq | ⟨_, _, hbad⟩ | ⟨_, hbad, _⟩
  · exact Sum.inl.inj hEq
  all_goals cases hbad

private theorem glue_inr_injective {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    Function.Injective (fun y : G.graph.Node => Quot.mk (GlueRel F G) (.inr y)) := fun _ _ h => by
  rcases glueRel_of_quot_eq F G h with hEq | ⟨_, hbad, _⟩ | ⟨_, _, hbad⟩
  · exact Sum.inr.inj hEq
  all_goals cases hbad

/-- Inclusion of `initialNodes F.graph` into `initialNodes (glueDirectedGraph F G)`. -/
theorem glue_inl_mem_initial {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n)
    {x : F.graph.Node} (hx : x ∈ initialNodes F.graph) :
    Quot.mk (GlueRel F G) (.inl x) ∈ initialNodes (glueDirectedGraph F G) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases a with aF | aG; · exact hx.false ⟨aF, glue_inl_injective F G ha⟩
    rcases glueRel_of_quot_eq F G ha with hbad | ⟨_, hbad, _⟩ | ⟨i, hEq, _⟩
    · cases hbad
    · cases hbad
    · exact (G.inIso i).2.false ⟨aG, Sum.inr.inj hEq⟩⟩

/-- Bijectivity of the initial-boundary inclusion under open-graph gluing. -/
theorem glue_initial_bijective {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    Function.Bijective (fun x : initialNodes F.graph =>
      (⟨Quot.mk (GlueRel F G) (.inl x.1), glue_inl_mem_initial F G x.2⟩ :
        initialNodes (glueDirectedGraph F G))) := by
  refine ⟨fun _ _ h => Subtype.ext (glue_inl_injective F G (congrArg Subtype.val h)), ?_⟩
  rintro ⟨q, hq⟩; refine Quot.inductionOn q (fun u hq => ?_) hq; rcases u with x | y
  · exact ⟨⟨x, ⟨fun ⟨aF, haF⟩ => hq.false ⟨.inl aF, congrArg (Quot.mk _ ∘ Sum.inl) haF⟩⟩⟩, rfl⟩
  · by_cases hy : y ∈ initialNodes G.graph
    · let i := G.inIso.symm ⟨y, hy⟩
      have hi : (G.inIso i).1 = y := congrArg Subtype.val (G.inIso.apply_symm_apply ⟨y, hy⟩)
      have hglue : Quot.mk (GlueRel F G) (.inl (F.outIso i).1) = Quot.mk (GlueRel F G) (.inr y) :=
        Quot.sound (Or.inr (Or.inl ⟨i, rfl, congrArg Sum.inr hi.symm⟩))
      exact ⟨⟨(F.outIso i).1, ⟨fun ⟨aF, haF⟩ =>
        hq.false ⟨.inl aF, (congrArg (Quot.mk _ ∘ Sum.inl) haF).trans hglue⟩⟩⟩, Subtype.ext hglue⟩
    · rw [mem_initialNodes_iff, not_isEmpty_iff] at hy; rcases hy with ⟨aG, haG⟩
      exact False.elim (hq.false ⟨.inr aG, congrArg (Quot.mk _ ∘ Sum.inr) haG⟩)

/-- Inclusion of `finalNodes G.graph` into `finalNodes (glueDirectedGraph F G)`. -/
theorem glue_inr_mem_final {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n)
    {y : G.graph.Node} (hy : y ∈ finalNodes G.graph) :
    Quot.mk (GlueRel F G) (.inr y) ∈ finalNodes (glueDirectedGraph F G) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases a with aF | aG
    · rcases glueRel_of_quot_eq F G ha with hbad | ⟨i, hEq, _⟩ | ⟨_, hbad, _⟩
      · cases hbad
      · exact (F.outIso i).2.false ⟨aF, Sum.inl.inj hEq⟩
      · cases hbad
    · exact hy.false ⟨aG, glue_inr_injective F G ha⟩⟩

/-- Bijectivity of the final-boundary inclusion under open-graph gluing. -/
theorem glue_final_bijective {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    Function.Bijective (fun y : finalNodes G.graph =>
      (⟨Quot.mk (GlueRel F G) (.inr y.1), glue_inr_mem_final F G y.2⟩ :
        finalNodes (glueDirectedGraph F G))) := by
  refine ⟨fun _ _ h => Subtype.ext (glue_inr_injective F G (congrArg Subtype.val h)), ?_⟩
  rintro ⟨q, hq⟩; refine Quot.inductionOn q (fun u hq => ?_) hq; rcases u with x | y
  · by_cases hx : x ∈ finalNodes F.graph
    · let i := F.outIso.symm ⟨x, hx⟩
      have hi : (F.outIso i).1 = x := congrArg Subtype.val (F.outIso.apply_symm_apply ⟨x, hx⟩)
      have hglue : Quot.mk (GlueRel F G) (.inr (G.inIso i).1) = Quot.mk (GlueRel F G) (.inl x) :=
        Quot.sound (Or.inr (Or.inr ⟨i, rfl, congrArg Sum.inl hi.symm⟩))
      exact ⟨⟨(G.inIso i).1, ⟨fun ⟨aG, haG⟩ =>
        hq.false ⟨.inr aG, (congrArg (Quot.mk _ ∘ Sum.inr) haG).trans hglue⟩⟩⟩, Subtype.ext hglue⟩
    · rw [mem_finalNodes_iff, not_isEmpty_iff] at hx; rcases hx with ⟨aF, haF⟩
      exact False.elim (hq.false ⟨.inl aF, congrArg (Quot.mk _ ∘ Sum.inl) haF⟩)
  · exact ⟨⟨y, ⟨fun ⟨aG, haG⟩ => hq.false ⟨.inr aG, congrArg (Quot.mk _ ∘ Sum.inr) haG⟩⟩⟩, rfl⟩

/-- Sequential cobordism composition of open directed graphs `F : OpenGraph m k` and
`G : OpenGraph k n`, gluing `F.outIso i` to `G.inIso i` via `Quot`. -/
noncomputable abbrev OpenGraph.comp {m k n : ℕ} (F : OpenGraph m k) (G : OpenGraph k n) :
    OpenGraph m n where
  graph := glueDirectedGraph F G
  finiteNode := Finite.of_surjective (Quot.mk (GlueRel F G)) Quot.exists_rep
  inIso := F.inIso.trans (Equiv.ofBijective _ (glue_initial_bijective F G))
  outIso := G.outIso.trans (Equiv.ofBijective _ (glue_final_bijective F G))

private def openGraphCompNodeMap {m k n : ℕ} {F F' : OpenGraph m k} {G G' : OpenGraph k n}
    (eF : OpenGraphIso F F') (eG : OpenGraphIso G G') :
    (glueDirectedGraph F G).Node → (glueDirectedGraph F' G').Node :=
  Quot.lift (fun u => Quot.mk (GlueRel F' G') (Sum.map eF.nodeEquiv eG.nodeEquiv u)) (by
    rintro _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩); · rfl
    · exact Quot.sound (Or.inr (Or.inl ⟨i, congrArg Sum.inl (eF.map_out i),
        congrArg Sum.inr (eG.map_in i)⟩))
    · exact Quot.sound (Or.inr (Or.inr ⟨i, congrArg Sum.inr (eG.map_in i),
        congrArg Sum.inl (eF.map_out i)⟩)))

/-- Congruence of `OpenGraph.comp` under boundary-preserving open-graph isomorphism. -/
theorem openGraphComp_equiv {m k n : ℕ} {F F' : OpenGraph m k} {G G' : OpenGraph k n}
    (eF : OpenGraphIso F F') (eG : OpenGraphIso G G') :
    Nonempty (OpenGraphIso (OpenGraph.comp F G) (OpenGraph.comp F' G')) :=
  ⟨{ nodeEquiv :=
      { toFun := openGraphCompNodeMap eF eG
        invFun := openGraphCompNodeMap eF.symm eG.symm
        left_inv := fun q => Quot.inductionOn q fun
          | .inl x => congrArg (Quot.mk _ ∘ Sum.inl) (eF.nodeEquiv.symm_apply_apply x)
          | .inr y => congrArg (Quot.mk _ ∘ Sum.inr) (eG.nodeEquiv.symm_apply_apply y)
        right_inv := fun q => Quot.inductionOn q fun
          | .inl x => congrArg (Quot.mk _ ∘ Sum.inl) (eF.nodeEquiv.apply_symm_apply x)
          | .inr y => congrArg (Quot.mk _ ∘ Sum.inr) (eG.nodeEquiv.apply_symm_apply y) }
     arcEquiv := Equiv.sumCongr eF.arcEquiv eG.arcEquiv
     map_src := fun | .inl a => congrArg (Quot.mk _ ∘ Sum.inl) (eF.map_src a)
                    | .inr b => congrArg (Quot.mk _ ∘ Sum.inr) (eG.map_src b)
     map_tgt := fun | .inl a => congrArg (Quot.mk _ ∘ Sum.inl) (eF.map_tgt a)
                    | .inr b => congrArg (Quot.mk _ ∘ Sum.inr) (eG.map_tgt b)
     map_in := fun i => congrArg (Quot.mk _ ∘ Sum.inl) (eF.map_in i)
     map_out := fun j => congrArg (Quot.mk _ ∘ Sum.inr) (eG.map_out j) }⟩

/-- Reindexing the initial and final boundaries of an `OpenGraph` by `Fin` equivalences. -/
abbrev OpenGraph.reindex {m m' n n' : ℕ} (eIn : Fin m' ≃ Fin m) (eOut : Fin n ≃ Fin n')
    (F : OpenGraph m n) : OpenGraph m' n' :=
  ⟨F.graph, eIn.trans F.inIso, eOut.symm.trans F.outIso⟩

private def permOpenGraphCompIso {m' m n : ℕ} (e : Fin m' ≃ Fin m) (F : OpenGraph m n) :
    OpenGraphIso (OpenGraph.comp (permOpenGraph e) F) (F.reindex e (Equiv.refl (Fin n))) :=
  ⟨⟨Quot.lift (fun | .inl j => (F.inIso j).1 | .inr y => y)
      (by rintro _ _ (rfl | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) <;> rfl),
    fun y => Quot.mk _ (.inr y),
    fun q => Quot.inductionOn q fun
      | .inl j => Quot.sound (Or.inr (Or.inr ⟨j, rfl, rfl⟩)) | .inr _ => rfl,
    fun _ => rfl⟩,
   Equiv.emptySum Empty F.graph.Arc,
   fun | .inl a => Empty.elim a | .inr _ => rfl,
   fun | .inl a => Empty.elim a | .inr _ => rfl, fun _ => rfl, fun _ => rfl⟩

private def compPermOpenGraphIso {m n n' : ℕ} (F : OpenGraph m n) (e : Fin n ≃ Fin n') :
    OpenGraphIso (OpenGraph.comp F (permOpenGraph e)) (F.reindex (Equiv.refl (Fin m)) e) :=
  ⟨⟨Quot.lift (fun | .inl x => x | .inr j' => (F.outIso (e.symm j')).1)
      (by rintro _ _ (rfl | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) <;> simp [permOpenGraph]),
    fun x => Quot.mk _ (.inl x),
    fun q => Quot.inductionOn q fun
      | .inl _ => rfl
      | .inr j' => Quot.sound (Or.inr (Or.inl ⟨e.symm j', rfl, by simp [permOpenGraph]⟩)),
    fun _ => rfl⟩,
   Equiv.sumEmpty F.graph.Arc Empty,
   fun | .inl _ => rfl | .inr b => Empty.elim b,
   fun | .inl _ => rfl | .inr b => Empty.elim b, fun _ => rfl, fun _ => rfl⟩

/-- Left-unit isomorphism witness for `OpenGraph.comp`. -/
theorem openGraphIdComp_equiv {m n : ℕ} (F : OpenGraph m n) :
    Nonempty (OpenGraphIso (OpenGraph.comp (OpenGraph.id m) F) F) :=
  ⟨permOpenGraphCompIso (Equiv.refl _) F⟩

/-- Right-unit isomorphism witness for `OpenGraph.comp`. -/
theorem openGraphCompId_equiv {m n : ℕ} (F : OpenGraph m n) :
    Nonempty (OpenGraphIso (OpenGraph.comp F (OpenGraph.id n)) F) :=
  ⟨compPermOpenGraphIso F (Equiv.refl _)⟩

/-- Associativity isomorphism witness for `OpenGraph.comp`. -/
theorem openGraphAssoc_equiv {m k l n : ℕ}
    (F : OpenGraph m k) (G : OpenGraph k l) (H : OpenGraph l n) :
    Nonempty (OpenGraphIso (OpenGraph.comp (OpenGraph.comp F G) H)
      (OpenGraph.comp F (OpenGraph.comp G H))) :=
  ⟨{ nodeEquiv :=
      { toFun := Quot.lift
          (fun
            | .inl qFG => Quot.lift
                (fun | .inl xF => Quot.mk _ (.inl xF)
                     | .inr xG => Quot.mk _ (.inr (Quot.mk _ (.inl xG))))
                (by rintro _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩); · rfl
                    · exact Quot.sound (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
                    · exact Quot.sound (Or.inr (Or.inr ⟨i, rfl, rfl⟩))) qFG
            | .inr xH => Quot.mk _ (.inr (Quot.mk _ (.inr xH))))
          (by rintro _ _ (rfl | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩); · rfl
              · exact congrArg (Quot.mk _ ∘ Sum.inr) (Quot.sound (Or.inr (Or.inl ⟨j, rfl, rfl⟩)))
              · exact congrArg (Quot.mk _ ∘ Sum.inr) (Quot.sound (Or.inr (Or.inr ⟨j, rfl, rfl⟩))))
        invFun := Quot.lift
          (fun
            | .inl xF => Quot.mk _ (.inl (Quot.mk _ (.inl xF)))
            | .inr qGH => Quot.lift
                (fun | .inl xG => Quot.mk _ (.inl (Quot.mk _ (.inr xG)))
                     | .inr xH => Quot.mk _ (.inr xH))
                (by rintro _ _ (rfl | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩); · rfl
                    · exact Quot.sound (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
                    · exact Quot.sound (Or.inr (Or.inr ⟨j, rfl, rfl⟩))) qGH)
          (by rintro _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩); · rfl
              · exact congrArg (Quot.mk _ ∘ Sum.inl) (Quot.sound (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))
              · exact congrArg (Quot.mk _ ∘ Sum.inl) (Quot.sound (Or.inr (Or.inr ⟨i, rfl, rfl⟩))))
        left_inv := fun q => Quot.inductionOn q fun
          | .inl qFG => Quot.inductionOn qFG fun | .inl _ => rfl | .inr _ => rfl
          | .inr _ => rfl
        right_inv := fun q => Quot.inductionOn q fun
          | .inl _ => rfl
          | .inr qGH => Quot.inductionOn qGH fun | .inl _ => rfl | .inr _ => rfl }
     arcEquiv := Equiv.sumAssoc F.graph.Arc G.graph.Arc H.graph.Arc
     map_src := by rintro ((_ | _) | _) <;> rfl
     map_tgt := by rintro ((_ | _) | _) <;> rfl
     map_in := fun _ => rfl
     map_out := fun _ => rfl }⟩

/-- Objects of the cobordism category `NetCat` of open network graphs, where `⟨n⟩` represents the
finite boundary set `Fin n`. -/
@[ext]
structure NetCat : Type where
  /-- Boundary cardinality `n`, representing `Fin n`. -/
  arity : ℕ
  deriving DecidableEq

/-- Morphisms in `NetCat` from `⟨m⟩` to `⟨n⟩`, defined as boundary-preserving isomorphism classes
of finite open directed graphs `OpenGraph m n`. -/
abbrev NetHom (m n : ℕ) : Type 1 := Quotient (openGraphSetoid m n)

/-- Category instance on `NetCat` via open-graph gluing along shared boundaries. -/
noncomputable instance instCategoryNetCat : Category.{1} NetCat where
  Hom X Y := NetHom X.arity Y.arity
  id X := Quotient.mk _ (OpenGraph.id X.arity)
  comp f g := Quotient.liftOn₂ f g (fun F G => Quotient.mk _ (OpenGraph.comp F G))
    (fun _ _ _ _ ⟨eF⟩ ⟨eG⟩ => Quotient.sound (openGraphComp_equiv eF eG))
  id_comp f := Quotient.inductionOn f (fun F => Quotient.sound (openGraphIdComp_equiv F))
  comp_id f := Quotient.inductionOn f (fun F => Quotient.sound (openGraphCompId_equiv F))
  assoc f g h := Quotient.inductionOn₃ f g h (fun F G H =>
    Quotient.sound (openGraphAssoc_equiv F G H))

/-- Morphism in `NetCat` induced by a bijection `e : Fin m ≃ Fin n`. -/
@[expose] def permNetHom {m n : ℕ} (e : Fin m ≃ Fin n) : (⟨m⟩ : NetCat) ⟶ ⟨n⟩ :=
  Quotient.mk _ (permOpenGraph e)

private theorem permNetHom_refl (n : ℕ) : permNetHom (Equiv.refl (Fin n)) = 𝟙 (⟨n⟩ : NetCat) := rfl

private theorem permNetHom_comp {m k n : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin n) :
    permNetHom e₁ ≫ permNetHom e₂ = permNetHom (e₁.trans e₂) :=
  Quotient.sound ⟨permOpenGraphCompIso e₁ (permOpenGraph e₂)⟩

/-- Isomorphism in `NetCat` induced by a bijection `e : Fin m ≃ Fin n`. -/
@[expose] noncomputable def permNetIso {m n : ℕ} (e : Fin m ≃ Fin n) : (⟨m⟩ : NetCat) ≅ ⟨n⟩ where
  hom := permNetHom e
  inv := permNetHom e.symm
  hom_inv_id := by rw [permNetHom_comp, Equiv.self_trans_symm, permNetHom_refl]
  inv_hom_id := by rw [permNetHom_comp, Equiv.symm_trans_self, permNetHom_refl]

/-- Opposite directed graph obtained by swapping `src` and `tgt`. -/
abbrev oppositeDirectedGraph (G : DirectedGraph.{u, v}) : DirectedGraph.{u, v} :=
  ⟨G.Node, G.Arc, G.tgt, G.src⟩

/-- Disjoint union (`Sum`) of two directed graphs. -/
abbrev sumDirectedGraph (G₁ G₂ : DirectedGraph.{0, 0}) : DirectedGraph.{0, 0} :=
  ⟨G₁.Node ⊕ G₂.Node, G₁.Arc ⊕ G₂.Arc, Sum.map G₁.src G₂.src, Sum.map G₁.tgt G₂.tgt⟩

/-- Identification of initial boundary nodes of a disjoint union of directed graphs. -/
@[expose] def sumInitialEquiv (G₁ G₂ : DirectedGraph.{0, 0}) :
    initialNodes G₁ ⊕ initialNodes G₂ ≃ initialNodes (sumDirectedGraph G₁ G₂) where
  toFun
    | .inl x => ⟨.inl x.1, ⟨fun | ⟨.inl a, ha⟩ => x.2.false ⟨a, Sum.inl.inj ha⟩
                                | ⟨.inr _, ha⟩ => by cases ha⟩⟩
    | .inr y => ⟨.inr y.1, ⟨fun | ⟨.inl _, ha⟩ => by cases ha
                                | ⟨.inr b, ha⟩ => y.2.false ⟨b, Sum.inr.inj ha⟩⟩⟩
  invFun
    | ⟨.inl x, hx⟩ => .inl ⟨x, ⟨fun ⟨a, ha⟩ => hx.false ⟨.inl a, congrArg Sum.inl ha⟩⟩⟩
    | ⟨.inr y, hy⟩ => .inr ⟨y, ⟨fun ⟨b, hb⟩ => hy.false ⟨.inr b, congrArg Sum.inr hb⟩⟩⟩
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

/-- Identification of final boundary nodes of a disjoint union of directed graphs. -/
@[expose] def sumFinalEquiv (G₁ G₂ : DirectedGraph.{0, 0}) :
    finalNodes G₁ ⊕ finalNodes G₂ ≃ finalNodes (sumDirectedGraph G₁ G₂) :=
  sumInitialEquiv (oppositeDirectedGraph G₁) (oppositeDirectedGraph G₂)

/-- Parallel disjoint-union tensor product of open directed graphs. -/
abbrev OpenGraph.tensor {m₁ n₁ m₂ n₂ : ℕ} (F₁ : OpenGraph m₁ n₁) (F₂ : OpenGraph m₂ n₂) :
    OpenGraph (m₁ + m₂) (n₁ + n₂) :=
  ⟨sumDirectedGraph F₁.graph F₂.graph,
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr F₁.inIso F₂.inIso).trans (sumInitialEquiv F₁.graph F₂.graph)),
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr F₁.outIso F₂.outIso).trans (sumFinalEquiv F₁.graph F₂.graph))⟩

private theorem tensor_inIso_coe {m₁ n₁ m₂ n₂ : ℕ} (F₁ : OpenGraph m₁ n₁) (F₂ : OpenGraph m₂ n₂)
    (i : Fin (m₁ + m₂)) :
    ((OpenGraph.tensor F₁ F₂).inIso i).1 =
      Sum.map (fun k => (F₁.inIso k).1) (fun k => (F₂.inIso k).1) (finSumFinEquiv.symm i) := by
  dsimp only [OpenGraph.tensor, Equiv.trans_apply]; rcases finSumFinEquiv.symm i with _ | _ <;> rfl

private theorem tensor_outIso_coe {m₁ n₁ m₂ n₂ : ℕ} (F₁ : OpenGraph m₁ n₁) (F₂ : OpenGraph m₂ n₂)
    (j : Fin (n₁ + n₂)) :
    ((OpenGraph.tensor F₁ F₂).outIso j).1 =
      Sum.map (fun k => (F₁.outIso k).1) (fun k => (F₂.outIso k).1) (finSumFinEquiv.symm j) := by
  dsimp only [OpenGraph.tensor, Equiv.trans_apply]; rcases finSumFinEquiv.symm j with _ | _ <;> rfl

/-- Congruence of `OpenGraph.tensor` under boundary-preserving open-graph isomorphism. -/
theorem openGraphTensor_equiv {m₁ n₁ m₂ n₂ : ℕ}
    {F₁ F₁' : OpenGraph m₁ n₁} {F₂ F₂' : OpenGraph m₂ n₂}
    (e₁ : OpenGraphIso F₁ F₁') (e₂ : OpenGraphIso F₂ F₂') :
    Nonempty (OpenGraphIso (OpenGraph.tensor F₁ F₂) (OpenGraph.tensor F₁' F₂')) :=
  ⟨{ nodeEquiv := Equiv.sumCongr e₁.nodeEquiv e₂.nodeEquiv
     arcEquiv := Equiv.sumCongr e₁.arcEquiv e₂.arcEquiv
     map_src := by rintro (a | b) <;> simp [sumDirectedGraph, e₁.map_src, e₂.map_src]
     map_tgt := by rintro (a | b) <;> simp [sumDirectedGraph, e₁.map_tgt, e₂.map_tgt]
     map_in := fun i => by
       rw [tensor_inIso_coe, tensor_inIso_coe]
       rcases finSumFinEquiv.symm i with i₁ | i₂ <;> simp [e₁.map_in, e₂.map_in]
     map_out := fun j => by
       rw [tensor_outIso_coe, tensor_outIso_coe]
       rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp [e₁.map_out, e₂.map_out] }⟩

/-- Tensor product of morphisms in `NetCat` via disjoint union of open graphs. -/
@[expose] def netTensorHom {X₁ Y₁ X₂ Y₂ : NetCat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.arity + X₂.arity⟩ : NetCat) ⟶ ⟨Y₁.arity + Y₂.arity⟩ :=
  Quotient.liftOn₂ f g (fun F G => Quotient.mk _ (OpenGraph.tensor F G))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound (openGraphTensor_equiv e₁ e₂))

private def sumFinPerm {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ + m₂) ≃ Fin (n₁ + n₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

private theorem netTensorHom_perm {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    netTensorHom (permNetHom e₁) (permNetHom e₂) = permNetHom (sumFinPerm e₁ e₂) :=
  Quotient.sound ⟨⟨finSumFinEquiv, Equiv.emptySum Empty Empty,
    fun | .inl a => Empty.elim a | .inr b => Empty.elim b,
    fun | .inl a => Empty.elim a | .inr b => Empty.elim b,
    fun i => by
      dsimp only [OpenGraph.tensor, permOpenGraph, sumFinPerm, Equiv.trans_apply]
      rcases finSumFinEquiv.symm i with _ | _ <;> rfl,
    fun j => by
      dsimp only [OpenGraph.tensor, permOpenGraph, Equiv.trans_apply]
      rcases h : finSumFinEquiv.symm j with _ | _ <;>
        exact (congrArg finSumFinEquiv h).symm.trans (finSumFinEquiv.apply_symm_apply j)⟩⟩

private theorem finSumFinEquiv_symm_val_lt {a b : ℕ} (i : Fin (a + b)) (h : i.val < a) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; rfl)

private theorem finSumFinEquiv_symm_val_ge {a b : ℕ} (i : Fin (a + b)) (h : a ≤ i.val) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - a, by omega⟩ :=
  finSumFinEquiv.injective
    (by rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]; ext; simp; omega)

private theorem sumFinPerm_val_eq {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (hm₁ : m₁ = n₁)
    (he₁ : ∀ i, (e₁ i).val = i.val) (he₂ : ∀ j, (e₂ j).val = j.val)
    (i : Fin (m₁ + m₂)) : (sumFinPerm e₁ e₂ i).val = i.val := by
  subst hm₁; dsimp only [sumFinPerm, Equiv.trans_apply]
  by_cases h : i.val < m₁
  · rw [finSumFinEquiv_symm_val_lt i h, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, he₁]
  · rw [finSumFinEquiv_symm_val_ge i (Nat.le_of_not_lt h), Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd, he₂]; dsimp; omega

/-- Monoidal interchange isomorphism witness between sequential gluing and parallel disjoint union
of open directed graphs. -/
theorem openGraphInterchange_equiv {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (F₁ : OpenGraph m₁ k₁) (F₂ : OpenGraph m₂ k₂)
    (G₁ : OpenGraph k₁ n₁) (G₂ : OpenGraph k₂ n₂) :
    Nonempty (OpenGraphIso (OpenGraph.comp (OpenGraph.tensor F₁ F₂) (OpenGraph.tensor G₁ G₂))
      (OpenGraph.tensor (OpenGraph.comp F₁ G₁) (OpenGraph.comp F₂ G₂))) :=
  ⟨{ nodeEquiv :=
      { toFun := Quot.lift
          (fun | .inl (.inl x₁) => .inl (Quot.mk _ (.inl x₁))
               | .inl (.inr x₂) => .inr (Quot.mk _ (.inl x₂))
               | .inr (.inl y₁) => .inl (Quot.mk _ (.inr y₁))
               | .inr (.inr y₂) => .inr (Quot.mk _ (.inr y₂)))
          (by rintro _ _ (rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩); · rfl
              · dsimp only [OpenGraph.tensor, Equiv.trans_apply]
                rcases finSumFinEquiv.symm i with i₁ | i₂
                · exact congrArg Sum.inl (Quot.sound (Or.inr (Or.inl ⟨i₁, rfl, rfl⟩)))
                · exact congrArg Sum.inr (Quot.sound (Or.inr (Or.inl ⟨i₂, rfl, rfl⟩)))
              · dsimp only [OpenGraph.tensor, Equiv.trans_apply]
                rcases finSumFinEquiv.symm i with i₁ | i₂
                · exact congrArg Sum.inl (Quot.sound (Or.inr (Or.inr ⟨i₁, rfl, rfl⟩)))
                · exact congrArg Sum.inr (Quot.sound (Or.inr (Or.inr ⟨i₂, rfl, rfl⟩))))
        invFun := fun
          | .inl q₁ => Quot.lift
              (fun | .inl x₁ => Quot.mk _ (.inl (.inl x₁)) | .inr y₁ => Quot.mk _ (.inr (.inl y₁)))
              (by rintro _ _ (rfl | ⟨i₁, rfl, rfl⟩ | ⟨i₁, rfl, rfl⟩); · rfl
                  · exact Quot.sound (Or.inr (Or.inl ⟨finSumFinEquiv (.inl i₁),
                      by simp [OpenGraph.tensor, sumFinalEquiv, sumInitialEquiv],
                      by simp [OpenGraph.tensor, sumInitialEquiv]⟩))
                  · exact Quot.sound (Or.inr (Or.inr ⟨finSumFinEquiv (.inl i₁),
                      by simp [OpenGraph.tensor, sumInitialEquiv],
                      by simp [OpenGraph.tensor, sumFinalEquiv, sumInitialEquiv]⟩))) q₁
          | .inr q₂ => Quot.lift
              (fun | .inl x₂ => Quot.mk _ (.inl (.inr x₂)) | .inr y₂ => Quot.mk _ (.inr (.inr y₂)))
              (by rintro _ _ (rfl | ⟨i₂, rfl, rfl⟩ | ⟨i₂, rfl, rfl⟩); · rfl
                  · exact Quot.sound (Or.inr (Or.inl ⟨finSumFinEquiv (.inr i₂),
                      by simp [OpenGraph.tensor, sumFinalEquiv, sumInitialEquiv],
                      by simp [OpenGraph.tensor, sumInitialEquiv]⟩))
                  · exact Quot.sound (Or.inr (Or.inr ⟨finSumFinEquiv (.inr i₂),
                      by simp [OpenGraph.tensor, sumInitialEquiv],
                      by simp [OpenGraph.tensor, sumFinalEquiv, sumInitialEquiv]⟩))) q₂
        left_inv := by rintro ⟨(_ | _) | (_ | _)⟩ <;> rfl
        right_inv := fun
          | .inl q₁ => Quot.inductionOn q₁ fun | .inl _ => rfl | .inr _ => rfl
          | .inr q₂ => Quot.inductionOn q₂ fun | .inl _ => rfl | .inr _ => rfl }
     arcEquiv := Equiv.sumSumSumComm F₁.graph.Arc F₂.graph.Arc G₁.graph.Arc G₂.graph.Arc
     map_src := by rintro ((_ | _) | (_ | _)) <;> rfl
     map_tgt := by rintro ((_ | _) | (_ | _)) <;> rfl
     map_in := fun i => by
       dsimp only [OpenGraph.comp, OpenGraph.tensor, Equiv.trans_apply]
       rcases finSumFinEquiv.symm i with _ | _ <;> rfl
     map_out := fun j => by
       dsimp only [OpenGraph.comp, OpenGraph.tensor, Equiv.trans_apply]
       rcases finSumFinEquiv.symm j with _ | _ <;> rfl }⟩

/-- Monoidal category data (`MonoidalCategoryStruct`) on `NetCat`: object tensor adds boundary
cardinalities (`m ⊗ n = m + n`), morphism tensor takes disjoint union of open graphs, and unit
is the empty boundary `⟨0⟩`. -/
noncomputable instance instMonoidalCategoryStructNetCat : MonoidalCategoryStruct NetCat where
  tensorObj X Y := ⟨X.arity + Y.arity⟩
  whiskerLeft X {_ _} f := netTensorHom (𝟙 X) f
  whiskerRight {_ _} f Y := netTensorHom f (𝟙 Y)
  tensorHom f g := netTensorHom f g
  tensorUnit := ⟨0⟩
  associator X Y Z := permNetIso (finCongr (Nat.add_assoc X.arity Y.arity Z.arity))
  leftUnitor X := permNetIso (finCongr (Nat.zero_add X.arity))
  rightUnitor X := permNetIso (finCongr (Nat.add_zero X.arity))

private theorem sumAssoc_finSplit {A B C : Type*} {a b c : ℕ}
    (fA : Fin a → A) (fB : Fin b → B) (fC : Fin c → C) (i : Fin (a + b + c)) :
    Equiv.sumAssoc A B C
      (Sum.map (fun j => Sum.map fA fB (finSumFinEquiv.symm j)) fC (finSumFinEquiv.symm i)) =
    Sum.map fA (fun j => Sum.map fB fC (finSumFinEquiv.symm j))
      (finSumFinEquiv.symm (finCongr (Nat.add_assoc a b c) i)) := by
  let i' : Fin (a + (b + c)) := finCongr (Nat.add_assoc a b c) i
  have hi' : i'.val = i.val := finCongr_apply_coe _ i
  by_cases h₁ : i.val < a
  · have h₁₂ : i.val < a + b := by omega
    rw [finSumFinEquiv_symm_val_lt i h₁₂, Sum.map_inl, finSumFinEquiv_symm_val_lt ⟨i.val, h₁₂⟩ h₁,
      finSumFinEquiv_symm_val_lt i' (by omega)]
    have hEq : (⟨i.val, h₁⟩ : Fin a) = ⟨i'.val, by omega⟩ := by ext; exact hi'.symm
    simp [hEq]
  · by_cases h₂ : i.val < a + b
    · have hge₁ : a ≤ (⟨i.val, h₂⟩ : Fin (a + b)).val := by dsimp; omega
      have hj' : (⟨i'.val - a, by omega⟩ : Fin (b + c)).val < b := by dsimp; omega
      rw [finSumFinEquiv_symm_val_lt i h₂, Sum.map_inl,
        finSumFinEquiv_symm_val_ge ⟨i.val, h₂⟩ hge₁, Sum.map_inr,
        finSumFinEquiv_symm_val_ge i' (by omega), Sum.map_inr,
        finSumFinEquiv_symm_val_lt ⟨i'.val - a, by omega⟩ hj']
      have hEq : (⟨i.val - a, by omega⟩ : Fin b) = ⟨i'.val - a, hj'⟩ := by ext; simp [hi']
      simp [hEq]
    · have hj' : b ≤ (⟨i'.val - a, by omega⟩ : Fin (b + c)).val := by dsimp; omega
      rw [finSumFinEquiv_symm_val_ge i (by omega), Sum.map_inr,
        finSumFinEquiv_symm_val_ge i' (by omega), Sum.map_inr,
        finSumFinEquiv_symm_val_ge ⟨i'.val - a, by omega⟩ hj']
      have hsub : (⟨i.val - (a + b), by omega⟩ : Fin c) = ⟨i'.val - a - b, by omega⟩ := by
        ext; dsimp; omega
      simp [hsub]

/-- Naturality isomorphism witness for the monoidal associator on `OpenGraph`. -/
theorem sumAssocNaturality_equiv {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (F₁ : OpenGraph m₁ n₁) (F₂ : OpenGraph m₂ n₂) (F₃ : OpenGraph m₃ n₃) :
    Nonempty (OpenGraphIso
      (OpenGraph.comp (OpenGraph.tensor (OpenGraph.tensor F₁ F₂) F₃)
        (permOpenGraph (finCongr (Nat.add_assoc n₁ n₂ n₃))))
      (OpenGraph.comp (permOpenGraph (finCongr (Nat.add_assoc m₁ m₂ m₃)))
        (OpenGraph.tensor F₁ (OpenGraph.tensor F₂ F₃)))) :=
  ⟨(compPermOpenGraphIso _ _).trans (OpenGraphIso.trans
    ⟨Equiv.sumAssoc F₁.graph.Node F₂.graph.Node F₃.graph.Node,
      Equiv.sumAssoc F₁.graph.Arc F₂.graph.Arc F₃.graph.Arc,
      by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl,
      fun i =>
        let lhs := (tensor_inIso_coe (OpenGraph.tensor F₁ F₂) F₃ i).trans
          (congrArg (fun g => Sum.map g _ _) (funext (tensor_inIso_coe F₁ F₂)))
        let rhs := (tensor_inIso_coe F₁ (OpenGraph.tensor F₂ F₃)
          (finCongr (Nat.add_assoc m₁ m₂ m₃) i)).trans
          (congrArg (fun g => Sum.map _ g _) (funext (tensor_inIso_coe F₂ F₃)))
        (congrArg (Equiv.sumAssoc _ _ _) lhs).trans ((sumAssoc_finSplit _ _ _ i).trans rhs.symm),
      fun j =>
        let j₀ := (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm j
        let lhs := (tensor_outIso_coe (OpenGraph.tensor F₁ F₂) F₃ j₀).trans
          (congrArg (fun g => Sum.map g _ _) (funext (tensor_outIso_coe F₁ F₂)))
        let mid := (sumAssoc_finSplit (fun k => (F₁.outIso k).1) (fun k => (F₂.outIso k).1)
          (fun k => (F₃.outIso k).1) j₀).trans (by rw [Equiv.apply_symm_apply])
        let rhs := (tensor_outIso_coe F₁ (OpenGraph.tensor F₂ F₃) j).trans
          (congrArg (fun g => Sum.map _ g _) (funext (tensor_outIso_coe F₂ F₃)))
        (congrArg (Equiv.sumAssoc _ _ _) lhs).trans (mid.trans rhs.symm)⟩
    (permOpenGraphCompIso _ _).symm)⟩

/-- Naturality isomorphism witness for the left unitor on `OpenGraph`. -/
theorem leftUnitorNaturality_equiv {m n : ℕ} (F : OpenGraph m n) :
    Nonempty (OpenGraphIso
      (OpenGraph.comp (OpenGraph.tensor (OpenGraph.id 0) F)
        (permOpenGraph (finCongr (Nat.zero_add n))))
      (OpenGraph.comp (permOpenGraph (finCongr (Nat.zero_add m))) F)) := by
  refine ⟨(compPermOpenGraphIso _ _).trans (OpenGraphIso.trans ?_ (permOpenGraphCompIso _ _).symm)⟩
  refine ⟨⟨fun | .inl i => Fin.elim0 i | .inr x => x, Sum.inr,
      fun | .inl i => Fin.elim0 i | .inr _ => rfl, fun _ => rfl⟩,
    Equiv.emptySum Empty F.graph.Arc,
    fun | .inl a => Empty.elim a | .inr _ => rfl, fun | .inl a => Empty.elim a | .inr _ => rfl,
    fun i => by
      dsimp only [OpenGraph.reindex, OpenGraph.tensor, Equiv.trans_apply, Equiv.refl_apply]
      rw [finSumFinEquiv_symm_val_ge i (Nat.zero_le _)]; rfl,
    fun j => by
      dsimp only [OpenGraph.reindex, OpenGraph.tensor, Equiv.trans_apply, Equiv.refl_apply]
      rw [finSumFinEquiv_symm_val_ge ((finCongr (Nat.zero_add n)).symm j) (Nat.zero_le _)]; rfl⟩

/-- Naturality isomorphism witness for the right unitor on `OpenGraph`. -/
theorem rightUnitorNaturality_equiv {m n : ℕ} (F : OpenGraph m n) :
    Nonempty (OpenGraphIso
      (OpenGraph.comp (OpenGraph.tensor F (OpenGraph.id 0))
        (permOpenGraph (finCongr (Nat.add_zero n))))
      (OpenGraph.comp (permOpenGraph (finCongr (Nat.add_zero m))) F)) := by
  refine ⟨(compPermOpenGraphIso _ _).trans (OpenGraphIso.trans ?_ (permOpenGraphCompIso _ _).symm)⟩
  refine ⟨⟨fun | .inl x => x | .inr i => Fin.elim0 i, Sum.inl,
      fun | .inl _ => rfl | .inr i => Fin.elim0 i, fun _ => rfl⟩,
    Equiv.sumEmpty F.graph.Arc Empty,
    fun | .inl _ => rfl | .inr b => Empty.elim b, fun | .inl _ => rfl | .inr b => Empty.elim b,
    fun i => by
      dsimp only [OpenGraph.reindex, OpenGraph.tensor, Equiv.trans_apply, Equiv.refl_apply]
      rw [finSumFinEquiv_symm_val_lt i (by omega)]; rfl,
    fun j => by
      dsimp only [OpenGraph.reindex, OpenGraph.tensor, Equiv.trans_apply, Equiv.refl_apply]
      let j₀ : Fin (n + 0) := (finCongr (Nat.add_zero n)).symm j
      have hj : j₀.val < n := by rw [finCongr_symm_apply_coe]; exact j.isLt
      rw [finSumFinEquiv_symm_val_lt j₀ hj]
      exact congrArg (fun k => (F.outIso k).1)
        (Fin.ext (finCongr_symm_apply_coe (Nat.add_zero n) j))⟩

private theorem tensorHom_perm_id_right {m₁ n₁ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (Z : NetCat) :
    (permNetHom e₁ ⊗ₘ 𝟙 Z) = permNetHom (sumFinPerm e₁ (Equiv.refl (Fin Z.arity))) :=
  netTensorHom_perm e₁ (Equiv.refl (Fin Z.arity))

private theorem tensorHom_perm_id_left (W : NetCat) {m₂ n₂ : ℕ} (e₂ : Fin m₂ ≃ Fin n₂) :
    (𝟙 W ⊗ₘ permNetHom e₂) = permNetHom (sumFinPerm (Equiv.refl (Fin W.arity)) e₂) :=
  netTensorHom_perm (Equiv.refl (Fin W.arity)) e₂

/-- Tensor product of identity morphisms in `NetCat` equals the identity on `X ⊗ Y`. -/
theorem netCat_id_tensorHom_id (X Y : NetCat) :
    ((𝟙 X : X ⟶ X) ⊗ₘ (𝟙 Y : Y ⟶ Y)) = 𝟙 (X ⊗ Y) := by
  change (permNetHom (Equiv.refl (Fin X.arity)) ⊗ₘ 𝟙 Y) = permNetHom (Equiv.refl _)
  rw [tensorHom_perm_id_right]; congr 1; ext i
  exact sumFinPerm_val_eq _ _ rfl (fun _ => rfl) (fun _ => rfl) i

/-- Mac Lane pentagon coherence identity in `NetCat`. -/
theorem netCat_pentagon (W X Y Z : NetCat) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  change (permNetHom (finCongr _) ⊗ₘ 𝟙 Z) ≫ permNetHom (finCongr _) ≫
      (𝟙 W ⊗ₘ permNetHom (finCongr _)) = permNetHom (finCongr _) ≫ permNetHom (finCongr _)
  rw [tensorHom_perm_id_right, tensorHom_perm_id_left, permNetHom_comp, permNetHom_comp,
    permNetHom_comp]
  congr 1; ext i; dsimp only [Equiv.trans_apply]
  rw [sumFinPerm_val_eq _ _ rfl (fun _ => rfl) (fun k => finCongr_apply_coe _ k),
    finCongr_apply_coe, finCongr_apply_coe, finCongr_apply_coe,
    sumFinPerm_val_eq _ _ (Nat.add_assoc _ _ _) (fun k => finCongr_apply_coe _ k) (fun _ => rfl)]

/-- Mac Lane triangle coherence identity in `NetCat`. -/
theorem netCat_triangle (X Y : NetCat) :
    (α_ X (𝟙_ NetCat) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
  change permNetHom (finCongr _) ≫ (𝟙 X ⊗ₘ permNetHom (finCongr _)) =
    (permNetHom (finCongr _) ⊗ₘ 𝟙 Y)
  rw [tensorHom_perm_id_left, tensorHom_perm_id_right, permNetHom_comp]
  congr 1; ext i; dsimp only [Equiv.trans_apply]
  rw [sumFinPerm_val_eq _ _ rfl (fun _ => rfl) (fun k => finCongr_apply_coe _ k),
    finCongr_apply_coe,
    sumFinPerm_val_eq _ _ (Nat.add_zero _) (fun k => finCongr_apply_coe _ k) (fun _ => rfl)]

/-- Full `MonoidalCategory` instance on `NetCat` verifying the interchange law, naturality of
associator and unitors, and Mac Lane's pentagon and triangle coherence axioms. -/
noncomputable instance instMonoidalCategoryNetCat : MonoidalCategory NetCat :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := netCat_id_tensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      Quotient.inductionOn₂ f₁ f₂ fun F₁ F₂ =>
        Quotient.inductionOn₂ g₁ g₂ fun G₁ G₂ =>
          Quotient.sound (openGraphInterchange_equiv F₁ F₂ G₁ G₂))
    (associator_naturality := fun f₁ f₂ f₃ =>
      Quotient.inductionOn₃ f₁ f₂ f₃ fun F₁ F₂ F₃ =>
        Quotient.sound (sumAssocNaturality_equiv F₁ F₂ F₃))
    (leftUnitor_naturality := fun f =>
      Quotient.inductionOn f fun F => Quotient.sound (leftUnitorNaturality_equiv F))
    (rightUnitor_naturality := fun f =>
      Quotient.inductionOn f fun F => Quotient.sound (rightUnitorNaturality_equiv F))
    (pentagon := netCat_pentagon)
    (triangle := netCat_triangle)

/-- Tensor product of objects in `NetCat` adds boundary cardinalities. -/
@[simp] theorem netCat_tensorObj_arity (X Y : NetCat) : (X ⊗ Y).arity = X.arity + Y.arity := rfl

/-- Tensor unit in `NetCat` has boundary cardinality `0`. -/
@[simp] theorem netCat_tensorUnit_arity : (𝟙_ NetCat).arity = 0 := rfl

/-! #### Concrete Non-Vacuity Witness on `NetCat` -/

/-- Elementary 1-input, 1-output single-arc open network block `0 → 1`. -/
abbrev singleEdgeOpenGraph : OpenGraph 1 1 where
  graph := { Node := Fin 2, Arc := Unit, src := fun _ => 0, tgt := fun _ => 1 }
  inIso := ⟨fun _ => ⟨0, ⟨fun ⟨_, h⟩ => by cases h⟩⟩, fun _ => 0, fun i => by fin_cases i; rfl,
    fun ⟨x, hx⟩ => by fin_cases x <;> first | rfl | exact False.elim (hx.false ⟨(), rfl⟩)⟩
  outIso := ⟨fun _ => ⟨1, ⟨fun ⟨_, h⟩ => by cases h⟩⟩, fun _ => 0, fun i => by fin_cases i; rfl,
    fun ⟨x, hx⟩ => by fin_cases x <;> first | rfl | exact False.elim (hx.false ⟨(), rfl⟩)⟩

/-- Morphism `⟨1⟩ ⟶ ⟨1⟩` in `NetCat` represented by `singleEdgeOpenGraph`. -/
@[expose]
def singleEdgeNetHom : (⟨1⟩ : NetCat) ⟶ ⟨1⟩ := Quotient.mk _ singleEdgeOpenGraph

/-- Non-vacuity witness for `NetCat`: `singleEdgeNetHom` is distinct from `𝟙 ⟨1⟩`, its two-layer
sequential composition `singleEdgeNetHom ≫ singleEdgeNetHom` is distinct from `singleEdgeNetHom`,
and parallel tensoring `singleEdgeNetHom ⊗ₘ singleEdgeNetHom` satisfies the monoidal interchange
identity while differing from `𝟙 (⟨1⟩ ⊗ ⟨1⟩)`. -/
theorem netCat_composition_and_tensor_witness :
    singleEdgeNetHom ≠ (𝟙 (⟨1⟩ : NetCat)) ∧
    (singleEdgeNetHom ≫ singleEdgeNetHom) ≠ singleEdgeNetHom ∧
    (singleEdgeNetHom ⊗ₘ singleEdgeNetHom) ≠ (𝟙 ((⟨1⟩ : NetCat) ⊗ (⟨1⟩ : NetCat))) ∧
    ((singleEdgeNetHom ⊗ₘ singleEdgeNetHom) ≫ (singleEdgeNetHom ⊗ₘ singleEdgeNetHom) =
      (singleEdgeNetHom ≫ singleEdgeNetHom) ⊗ₘ (singleEdgeNetHom ≫ singleEdgeNetHom)) := by
  refine ⟨?_, ?_, ?_, tensorHom_comp_tensorHom _ _ _ _⟩
  · intro h; rcases Quotient.exact h with ⟨e⟩; exact Empty.elim (e.arcEquiv ())
  · intro h; rcases Quotient.exact h with ⟨e⟩
    exact Sum.inl_ne_inr
      (e.arcEquiv.injective (Subsingleton.elim (e.arcEquiv (.inl ())) (e.arcEquiv (.inr ()))))
  · intro h; rcases Quotient.exact h with ⟨e⟩; exact Empty.elim (e.arcEquiv (Sum.inl ()))

end Papers.arxiv_2510_18862
