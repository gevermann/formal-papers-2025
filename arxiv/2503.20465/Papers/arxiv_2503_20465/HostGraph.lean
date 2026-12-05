module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Linear-Time Graph Programs without Preconditions", arXiv:2503.20465,
   https://arxiv.org/abs/2503.20465, DOI: https://doi.org/10.4204/EPTCS.417.3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# GP 2 Host Graphs, Marks, Orientations, and Structural Properties

Core definitions of GP 2 host graphs (finite directed multigraphs with node marks, root flags,
node labels, and edge marks) and their canonical bridges to Mathlib's `Digraph`, `SimpleGraph`,
and Cslib's `Relation.Acyclic`, formalizing the graph model of Ziad Ismaili Alaoui and Detlef
Plump, *"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, Sections 1–8).

## Main definitions

- `NodeMark`: the five GP 2 node marks (`unmarked`, `grey`, `red`, `green`, `blue`).
- `EdgeMark`: the five GP 2 edge marks (`unmarked`, `dashed`, `red`, `green`, `blue`).
- `EdgeOrientation`: the three incident edge orientations (`incoming`, `outgoing`, `loop`),
  with loops separated from non-loop incoming and outgoing edges (`main.tex:121`).
- `HostGraph`: a directed multigraph `(V, E, src, tgt)` equipped with node marks, root flags,
  node labels, and edge marks.
- `HostGraph.toDigraph`, `HostGraph.IsAcyclic`, `HostGraph.toSimpleGraph`,
  `HostGraph.IsDiscrete`, `HostGraph.SameStructure`, `HostGraph.StructIso`.
- `HostGraph.IsGreyUnmarkedInput`, `HostGraph.IsUnmarkedInput`: standard input preconditions.

## Main results

- `card_nodeMark`, `card_edgeMark`, `card_edgeOrientation`, `card_edgeMark_prod_orientation`:
  exact bucket counts (`5`, `5`, `3`, and `15`).
- `HostGraph.edgeOrientation_eq_some_iff`: partition of incident edges into incoming, outgoing,
  and loop orientations.
- `HostGraph.SameStructure.toStructIso`: structural preservation yields a graph isomorphism up
  to marks and labels.
-/

public section

namespace Papers.arxiv_2503_20465

/-- The five node marks in GP 2 (`main.tex:75, 154, 163-171`). -/
inductive NodeMark : Type
  | unmarked
  | grey
  | red
  | green
  | blue
  deriving DecidableEq, Repr

instance : Fintype NodeMark where
  elems := {.unmarked, .grey, .red, .green, .blue}
  complete x := by cases x <;> decide

/-- The five edge marks in GP 2 (`main.tex:75, 121, 127-135`). -/
inductive EdgeMark : Type
  | unmarked
  | dashed
  | red
  | green
  | blue
  deriving DecidableEq, Repr

instance : Fintype EdgeMark where
  elems := {.unmarked, .dashed, .red, .green, .blue}
  complete x := by cases x <;> decide

/-- The three orientations of an edge incident to a node (`main.tex:121, 125`), treating loops
separately from non-loop incoming and outgoing edges. -/
inductive EdgeOrientation : Type
  | incoming
  | outgoing
  | loop
  deriving DecidableEq, Repr

instance : Fintype EdgeOrientation where
  elems := {.incoming, .outgoing, .loop}
  complete x := by cases x <;> decide

/-- There are exactly 5 GP 2 node marks (`main.tex:154`). -/
theorem card_nodeMark : Fintype.card NodeMark = 5 := rfl

/-- There are exactly 5 GP 2 edge marks (`main.tex:121`). -/
theorem card_edgeMark : Fintype.card EdgeMark = 5 := rfl

/-- There are exactly 3 incident edge orientations (`main.tex:121`). -/
theorem card_edgeOrientation : Fintype.card EdgeOrientation = 3 := rfl

/-- The 2D edge-list array per node has `5 × 3 = 15` cells (`main.tex:121`). -/
theorem card_edgeMark_prod_orientation :
    Fintype.card (EdgeMark × EdgeOrientation) = 15 := by
  rw [Fintype.card_prod, card_edgeMark, card_edgeOrientation]

/-- A GP 2 host graph on vertex carrier `V`, edge carrier `E`, and node label carrier `NL`.
Parallel edges and self-loops are permitted (`src, tgt : E → V`). -/
@[ext]
structure HostGraph (V : Type*) (E : Type*) (NL : Type*) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
  /-- Mark of each node. -/
  nodeMark : V → NodeMark
  /-- Root status of each node. -/
  isRoot : V → Bool
  /-- Label attached to each node. -/
  nodeLabel : V → NL
  /-- Mark of each edge. -/
  edgeMark : E → EdgeMark

namespace HostGraph

variable {V E NL : Type*}

/-- Underlying directed graph (`Mathlib.Combinatorics.Digraph`) of a host graph. -/
@[expose]
def toDigraph (G : HostGraph V E NL) : Digraph V where
  Adj u v := ∃ e : E, G.src e = u ∧ G.tgt e = v

/-- Adjacency characterization for `G.toDigraph`. -/
theorem toDigraph_adj_iff (G : HostGraph V E NL) (u v : V) :
    G.toDigraph.Adj u v ↔ ∃ e : E, G.src e = u ∧ G.tgt e = v :=
  Iff.rfl

/-- Directed acyclicity of a host graph: no nonempty directed cycle (`Cslib`'s `Relation.Acyclic`,
matching `main.tex:191, 205, 214`). -/
@[expose]
def IsAcyclic (G : HostGraph V E NL) : Prop :=
  Relation.Acyclic G.toDigraph.Adj

/-- Characterization of `IsAcyclic` via absence of self-reachable directed cycles. -/
theorem isAcyclic_iff (G : HostGraph V E NL) :
    G.IsAcyclic ↔ ∀ v : V, ¬ Relation.TransGen G.toDigraph.Adj v v := by
  constructor
  · intro h v
    exact h.irrefl v
  · intro h
    exact ⟨h⟩

/-- Underlying undirected simple graph (`Mathlib.Combinatorics.SimpleGraph`) of a host graph. -/
@[expose]
def toSimpleGraph (G : HostGraph V E NL) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = u)
  symm := ⟨fun _ _ ⟨hne, e, he⟩ ↦ ⟨hne.symm, e, he.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `G.toSimpleGraph`. -/
theorem toSimpleGraph_adj_iff (G : HostGraph V E NL) (u v : V) :
    G.toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = u) :=
  Iff.rfl

/-- A host graph is discrete iff it contains no edges (`main.tex:146`). -/
@[expose]
def IsDiscrete (_G : HostGraph V E NL) : Prop :=
  IsEmpty E

/-- Characterization of `IsDiscrete` via `IsEmpty E`. -/
theorem isDiscrete_iff_isEmpty (G : HostGraph V E NL) : G.IsDiscrete ↔ IsEmpty E :=
  Iff.rfl

/-- Size `|V| + |E|` of a finite host graph (`main.tex:67, 248, 309`). -/
@[expose]
def size [Fintype V] [Fintype E] (_G : HostGraph V E NL) : ℕ :=
  Fintype.card V + Fintype.card E

/-- Incidence of an edge `e` with a vertex `v`. -/
@[expose]
def IsIncident (G : HostGraph V E NL) (v : V) (e : E) : Prop :=
  G.src e = v ∨ G.tgt e = v

/-- Incidence characterization. -/
theorem isIncident_iff (G : HostGraph V E NL) (v : V) (e : E) :
    G.IsIncident v e ↔ G.src e = v ∨ G.tgt e = v :=
  Iff.rfl

instance instDecidableIsIncident [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    Decidable (G.IsIncident v e) :=
  inferInstanceAs (Decidable (G.src e = v ∨ G.tgt e = v))

/-- Orientation of edge `e` relative to vertex `v`: `loop` if both endpoints are `v`, `outgoing`
if `src e = v` and `tgt e ≠ v`, `incoming` if `tgt e = v` and `src e ≠ v`, and `none` if `e` is
not incident to `v` (`main.tex:121`). -/
@[expose]
def edgeOrientation [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    Option EdgeOrientation :=
  if G.src e = v then
    if G.tgt e = v then some .loop else some .outgoing
  else if G.tgt e = v then
    some .incoming
  else
    none

/-- Characterization of `edgeOrientation = some .loop`. -/
theorem edgeOrientation_eq_loop_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    G.edgeOrientation v e = some .loop ↔ G.src e = v ∧ G.tgt e = v := by
  unfold edgeOrientation
  by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;> simp [hs, ht]

/-- Characterization of `edgeOrientation = some .outgoing`. -/
theorem edgeOrientation_eq_outgoing_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    G.edgeOrientation v e = some .outgoing ↔ G.src e = v ∧ G.tgt e ≠ v := by
  unfold edgeOrientation
  by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;> simp [hs, ht]

/-- Characterization of `edgeOrientation = some .incoming`. -/
theorem edgeOrientation_eq_incoming_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    G.edgeOrientation v e = some .incoming ↔ G.tgt e = v ∧ G.src e ≠ v := by
  unfold edgeOrientation
  by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;> simp [hs, ht]

/-- An edge has an orientation at `v` iff it is incident to `v`. -/
theorem edgeOrientation_isSome_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    (G.edgeOrientation v e).isSome ↔ G.IsIncident v e := by
  unfold edgeOrientation IsIncident
  by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;> simp [hs, ht]

/-- Existence of an orientation at `v` characterizes incidence. -/
theorem exists_edgeOrientation_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    (∃ o, G.edgeOrientation v e = some o) ↔ G.IsIncident v e := by
  rw [← Option.isSome_iff_exists, edgeOrientation_isSome_iff]

/-- Orientation is `none` iff the edge is not incident to `v`. -/
theorem edgeOrientation_eq_none_iff [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) :
    G.edgeOrientation v e = none ↔ ¬ G.IsIncident v e := by
  rw [← edgeOrientation_isSome_iff]
  cases G.edgeOrientation v e <;> simp

/-- Other endpoint of a non-loop edge `e` incident to `v`. -/
@[expose]
def otherEnd [DecidableEq V] (G : HostGraph V E NL) (v : V) (e : E) : V :=
  if G.src e = v then G.tgt e else G.src e

/-- When `v` is the source of `e`, `otherEnd v e` equals `tgt e`. -/
theorem otherEnd_of_src [DecidableEq V] (G : HostGraph V E NL) {v : V} {e : E} (h : G.src e = v) :
    G.otherEnd v e = G.tgt e := by
  simp [otherEnd, h]

/-- When `v` is not the source of `e`, `otherEnd v e` equals `src e`. -/
theorem otherEnd_of_ne_src [DecidableEq V] (G : HostGraph V E NL) {v : V} {e : E}
    (h : G.src e ≠ v) :
    G.otherEnd v e = G.src e := by
  simp [otherEnd, h]

/-- If `e` is outgoing from `v`, `otherEnd` is `tgt e` and differs from `v`. -/
theorem otherEnd_of_outgoing [DecidableEq V] (G : HostGraph V E NL) {v : V} {e : E}
    (h : G.edgeOrientation v e = some .outgoing) :
    G.otherEnd v e = G.tgt e ∧ G.otherEnd v e ≠ v := by
  rw [edgeOrientation_eq_outgoing_iff] at h
  simp [otherEnd, h.1, h.2]

/-- If `e` is incoming to `v`, `otherEnd` is `src e` and differs from `v`. -/
theorem otherEnd_of_incoming [DecidableEq V] (G : HostGraph V E NL) {v : V} {e : E}
    (h : G.edgeOrientation v e = some .incoming) :
    G.otherEnd v e = G.src e ∧ G.otherEnd v e ≠ v := by
  rw [edgeOrientation_eq_incoming_iff] at h
  simp [otherEnd, h.2]

/-- A non-loop incident edge connects `v` and `otherEnd v e` in `G.toSimpleGraph`. -/
theorem adj_otherEnd_of_nonLoop [DecidableEq V] (G : HostGraph V E NL) {v : V} {e : E}
    (h : G.edgeOrientation v e = some .outgoing ∨ G.edgeOrientation v e = some .incoming) :
    G.toSimpleGraph.Adj v (G.otherEnd v e) := by
  rcases h with ho | hi
  · have h' := (edgeOrientation_eq_outgoing_iff G v e).mp ho
    refine ⟨?_, e, Or.inl ⟨h'.1, ?_⟩⟩
    · simp [otherEnd, h'.1, h'.2.symm]
    · simp [otherEnd, h'.1]
  · have h' := (edgeOrientation_eq_incoming_iff G v e).mp hi
    refine ⟨?_, e, Or.inr ⟨?_, h'.1⟩⟩
    · simp [otherEnd, h'.2, h'.2.symm]
    · simp [otherEnd, h'.2]

/-- Standard input precondition for `is-connected`, `is-dag`, `component-numbering`, and `bfs`:
all nodes are non-rooted and marked grey, and all edges are unmarked
(`main.tex:87, 200-204, 266-270, 293-297`). -/
@[expose]
def IsGreyUnmarkedInput (G : HostGraph V E NL) : Prop :=
  (∀ v : V, G.isRoot v = false ∧ G.nodeMark v = .grey) ∧
  (∀ e : E, G.edgeMark e = .unmarked)

/-- Input precondition for `is-discrete`: all nodes are non-rooted and unmarked, and all edges are
unmarked (`main.tex:146`). -/
@[expose]
def IsUnmarkedInput (G : HostGraph V E NL) : Prop :=
  (∀ v : V, G.isRoot v = false ∧ G.nodeMark v = .unmarked) ∧
  (∀ e : E, G.edgeMark e = .unmarked)

/-- Two host graphs on the same vertex and edge carriers share the exact same underlying
directed multigraph structure (`src` and `tgt`). -/
@[expose]
def SameStructure {NL₁ NL₂ : Type*} (G₁ : HostGraph V E NL₁) (G₂ : HostGraph V E NL₂) : Prop :=
  G₁.src = G₂.src ∧ G₁.tgt = G₂.tgt

/-- Reflexivity of `SameStructure`. -/
theorem SameStructure.refl (G : HostGraph V E NL) : G.SameStructure G :=
  ⟨rfl, rfl⟩

/-- Symmetry of `SameStructure`. -/
theorem SameStructure.symm {NL₁ NL₂ : Type*} {G₁ : HostGraph V E NL₁} {G₂ : HostGraph V E NL₂}
    (h : G₁.SameStructure G₂) : G₂.SameStructure G₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `SameStructure`. -/
theorem SameStructure.trans {NL₁ NL₂ NL₃ : Type*} {G₁ : HostGraph V E NL₁}
    {G₂ : HostGraph V E NL₂} {G₃ : HostGraph V E NL₃}
    (h₁ : G₁.SameStructure G₂) (h₂ : G₂.SameStructure G₃) : G₁.SameStructure G₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `SameStructure` preserves the underlying `Digraph`. -/
theorem SameStructure.toDigraph_eq {NL₁ NL₂ : Type*} {G₁ : HostGraph V E NL₁}
    {G₂ : HostGraph V E NL₂} (h : G₁.SameStructure G₂) : G₁.toDigraph = G₂.toDigraph := by
  ext u v
  simp [toDigraph, h.1, h.2]

/-- `SameStructure` preserves the underlying `SimpleGraph`. -/
theorem SameStructure.toSimpleGraph_eq {NL₁ NL₂ : Type*} {G₁ : HostGraph V E NL₁}
    {G₂ : HostGraph V E NL₂} (h : G₁.SameStructure G₂) :
    G₁.toSimpleGraph = G₂.toSimpleGraph := by
  ext u v
  simp [toSimpleGraph, h.1, h.2]

/-- `SameStructure` preserves `edgeOrientation`. -/
theorem SameStructure.edgeOrientation_eq [DecidableEq V] {NL₁ NL₂ : Type*}
    {G₁ : HostGraph V E NL₁} {G₂ : HostGraph V E NL₂} (h : G₁.SameStructure G₂) (v : V) (e : E) :
    G₁.edgeOrientation v e = G₂.edgeOrientation v e := by
  simp [edgeOrientation, h.1, h.2]

/-- Structural isomorphism of host graphs up to marks and labels (`main.tex:205, 271, 298`). -/
@[ext]
structure StructIso {V₁ E₁ NL₁ V₂ E₂ NL₂ : Type*}
    (G₁ : HostGraph V₁ E₁ NL₁) (G₂ : HostGraph V₂ E₂ NL₂) where
  /-- Bijection between vertex sets. -/
  vEquiv : V₁ ≃ V₂
  /-- Bijection between edge sets. -/
  eEquiv : E₁ ≃ E₂
  /-- Commutation with edge sources. -/
  map_src : ∀ e : E₁, G₂.src (eEquiv e) = vEquiv (G₁.src e)
  /-- Commutation with edge targets. -/
  map_tgt : ∀ e : E₁, G₂.tgt (eEquiv e) = vEquiv (G₁.tgt e)

/-- Two host graphs with the same underlying structure are structurally isomorphic. -/
def SameStructure.toStructIso {NL₁ NL₂ : Type*} {G₁ : HostGraph V E NL₁}
    {G₂ : HostGraph V E NL₂} (h : G₁.SameStructure G₂) : StructIso G₁ G₂ where
  vEquiv := Equiv.refl V
  eEquiv := Equiv.refl E
  map_src e := by simp [h.1]
  map_tgt e := by simp [h.2]

/-- Update the mark of vertex `v` to `m`. -/
@[expose]
def setNodeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    HostGraph V E NL :=
  { G with nodeMark := Function.update G.nodeMark v m }

/-- Update the root status of vertex `v` to `b`. -/
@[expose]
def setRoot [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) : HostGraph V E NL :=
  { G with isRoot := Function.update G.isRoot v b }

/-- Update the label of vertex `v` to `lbl`. -/
@[expose]
def setNodeLabel [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) : HostGraph V E NL :=
  { G with nodeLabel := Function.update G.nodeLabel v lbl }

/-- Update the mark of edge `e` to `m`. -/
@[expose]
def setEdgeMark [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    HostGraph V E NL :=
  { G with edgeMark := Function.update G.edgeMark e m }

@[simp]
theorem setNodeMark_src [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    (G.setNodeMark v m).src = G.src := rfl

@[simp]
theorem setNodeMark_tgt [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    (G.setNodeMark v m).tgt = G.tgt := rfl

@[simp]
theorem setNodeMark_nodeMark [DecidableEq V] (G : HostGraph V E NL) (v w : V) (m : NodeMark) :
    (G.setNodeMark v m).nodeMark w = if w = v then m else G.nodeMark w := by
  simp [setNodeMark, Function.update]

@[simp]
theorem setNodeMark_isRoot [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    (G.setNodeMark v m).isRoot = G.isRoot := rfl

@[simp]
theorem setNodeMark_nodeLabel [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    (G.setNodeMark v m).nodeLabel = G.nodeLabel := rfl

@[simp]
theorem setNodeMark_edgeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    (G.setNodeMark v m).edgeMark = G.edgeMark := rfl

theorem setNodeMark_sameStructure [DecidableEq V] (G : HostGraph V E NL) (v : V) (m : NodeMark) :
    G.SameStructure (G.setNodeMark v m) :=
  ⟨rfl, rfl⟩

@[simp]
theorem setRoot_src [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    (G.setRoot v b).src = G.src := rfl

@[simp]
theorem setRoot_tgt [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    (G.setRoot v b).tgt = G.tgt := rfl

@[simp]
theorem setRoot_nodeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    (G.setRoot v b).nodeMark = G.nodeMark := rfl

@[simp]
theorem setRoot_isRoot [DecidableEq V] (G : HostGraph V E NL) (v w : V) (b : Bool) :
    (G.setRoot v b).isRoot w = if w = v then b else G.isRoot w := by
  simp [setRoot, Function.update]

@[simp]
theorem setRoot_nodeLabel [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    (G.setRoot v b).nodeLabel = G.nodeLabel := rfl

@[simp]
theorem setRoot_edgeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    (G.setRoot v b).edgeMark = G.edgeMark := rfl

theorem setRoot_sameStructure [DecidableEq V] (G : HostGraph V E NL) (v : V) (b : Bool) :
    G.SameStructure (G.setRoot v b) :=
  ⟨rfl, rfl⟩

@[simp]
theorem setNodeLabel_src [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    (G.setNodeLabel v lbl).src = G.src := rfl

@[simp]
theorem setNodeLabel_tgt [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    (G.setNodeLabel v lbl).tgt = G.tgt := rfl

@[simp]
theorem setNodeLabel_nodeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    (G.setNodeLabel v lbl).nodeMark = G.nodeMark := rfl

@[simp]
theorem setNodeLabel_isRoot [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    (G.setNodeLabel v lbl).isRoot = G.isRoot := rfl

@[simp]
theorem setNodeLabel_nodeLabel [DecidableEq V] (G : HostGraph V E NL) (v w : V) (lbl : NL) :
    (G.setNodeLabel v lbl).nodeLabel w = if w = v then lbl else G.nodeLabel w := by
  simp [setNodeLabel, Function.update]

@[simp]
theorem setNodeLabel_edgeMark [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    (G.setNodeLabel v lbl).edgeMark = G.edgeMark := rfl

theorem setNodeLabel_sameStructure [DecidableEq V] (G : HostGraph V E NL) (v : V) (lbl : NL) :
    G.SameStructure (G.setNodeLabel v lbl) :=
  ⟨rfl, rfl⟩

@[simp]
theorem setEdgeMark_src [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    (G.setEdgeMark e m).src = G.src := rfl

@[simp]
theorem setEdgeMark_tgt [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    (G.setEdgeMark e m).tgt = G.tgt := rfl

@[simp]
theorem setEdgeMark_nodeMark [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    (G.setEdgeMark e m).nodeMark = G.nodeMark := rfl

@[simp]
theorem setEdgeMark_isRoot [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    (G.setEdgeMark e m).isRoot = G.isRoot := rfl

@[simp]
theorem setEdgeMark_nodeLabel [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    (G.setEdgeMark e m).nodeLabel = G.nodeLabel := rfl

@[simp]
theorem setEdgeMark_edgeMark [DecidableEq E] (G : HostGraph V E NL) (e f : E) (m : EdgeMark) :
    (G.setEdgeMark e m).edgeMark f = if f = e then m else G.edgeMark f := by
  simp [setEdgeMark, Function.update]

theorem setEdgeMark_sameStructure [DecidableEq E] (G : HostGraph V E NL) (e : E) (m : EdgeMark) :
    G.SameStructure (G.setEdgeMark e m) :=
  ⟨rfl, rfl⟩

/-- Predicate expressing that a host graph has at most one rooted vertex (`main.tex:214`). -/
@[expose]
def AtMostOneRoot (G : HostGraph V E NL) : Prop :=
  ∀ u v : V, G.isRoot u = true → G.isRoot v = true → u = v

/-- Predicate expressing that `r` is the unique rooted vertex of `G`. -/
@[expose]
def UniqueRoot (G : HostGraph V E NL) (r : V) : Prop :=
  ∀ v : V, G.isRoot v = true ↔ v = r

/-- A unique root implies at most one root. -/
theorem UniqueRoot.atMostOneRoot {G : HostGraph V E NL} {r : V} (h : G.UniqueRoot r) :
    G.AtMostOneRoot := by
  intro u v hu hv
  rw [h u] at hu
  rw [h v] at hv
  exact hu.trans hv.symm

/-- Predicate expressing that `G` has no rooted vertices. -/
@[expose]
def NoRoot (G : HostGraph V E NL) : Prop :=
  ∀ v : V, G.isRoot v = false

/-- Characterization of `NoRoot` as every vertex having `isRoot = false`. -/
theorem noRoot_iff (G : HostGraph V E NL) : G.NoRoot ↔ ∀ v : V, G.isRoot v = false :=
  Iff.rfl

/-- Having no roots implies at most one root. -/
theorem NoRoot.atMostOneRoot {G : HostGraph V E NL} (h : G.NoRoot) : G.AtMostOneRoot := by
  intro u _ hu
  simp [h u] at hu

end HostGraph

end Papers.arxiv_2503_20465
