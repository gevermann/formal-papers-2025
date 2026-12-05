module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Decision Diagrams and Hyper-Rectangle Convex Hulls

This module formalizes finite layered decision diagrams, their layer partitions, incident arc
sets, diagram width, root-to-terminal paths (`RTPath`), encoded solution sets (`solSet`), and the
convex hull of axis-aligned hyper-rectangle corner sets (`boxCorners` and `boxSet`) in Lean with
standard axioms.

Using non-dependent node and arc carrier types equipped with explicit layer assignments avoids
dependent index casts when reasoning about network flows, node potentials, and path encodings. We
establish finiteness of the solution set, compactness of its convex hull, double-counting and
layer-cut flow identities across node and arc sets, and a concrete two-layer width-two decision
diagram witness whose encoded convex hull is an exact pentagonal polytope.

## Main declarations

* `Papers.arxiv_2505_03899.DecisionDiagram`: finite layered directed acyclic graph with `n + 1`
  node layers, `n` arc layers, real arc labels, root node in layer `0`, and terminal node in layer
  `Fin.last n`.
* `Papers.arxiv_2505_03899.DecisionDiagram.nodeLayerSet`,
  `Papers.arxiv_2505_03899.DecisionDiagram.arcLayerSet`: finite sets of nodes and arcs in a
  given layer.
* `Papers.arxiv_2505_03899.DecisionDiagram.outArcs`,
  `Papers.arxiv_2505_03899.DecisionDiagram.inArcs`: outgoing ($\delta^+(u)$) and incoming
  ($\delta^-(u)$) arc sets at a node $u$.
* `Papers.arxiv_2505_03899.DecisionDiagram.layerWidth`,
  `Papers.arxiv_2505_03899.DecisionDiagram.width`: node count in a single layer and maximum
  layer width across the decision diagram.
* `Papers.arxiv_2505_03899.RTPath`: root-to-terminal directed path across the `n` arc layers
  when `0 < n`.
* `Papers.arxiv_2505_03899.RTPath.point`,
  `Papers.arxiv_2505_03899.DecisionDiagram.solSet`: point in $\mathbb{R}^n$ encoded by the arc
  labels along an $r$-$t$ path, and the solution set $\mathrm{Sol}(\mathcal{D}) \subseteq
  \mathbb{R}^n$ of all encoded path points.
* `Papers.arxiv_2505_03899.DecisionDiagram.solSet_finite`,
  `Papers.arxiv_2505_03899.DecisionDiagram.isCompact_convexHull_solSet`: finiteness of
  $\mathrm{Sol}(\mathcal{D})$ and compactness of $\mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$.
* `Papers.arxiv_2505_03899.DecisionDiagram.outArcs_terminal_eq_empty`,
  `Papers.arxiv_2505_03899.DecisionDiagram.inArcs_root_eq_empty`,
  `Papers.arxiv_2505_03899.DecisionDiagram.sum_outArcs_sub_inArcs`: structural incidence and
  flow double-counting identities on layered decision diagrams.
* `Papers.arxiv_2505_03899.boxSet`, `Papers.arxiv_2505_03899.boxCorners`,
  `Papers.arxiv_2505_03899.convexHull_boxCorners_eq_boxSet`: axis-aligned hyper-rectangles,
  their $2^n$ extreme corner points, and equality $\mathrm{conv}(\mathrm{boxCorners}(l, u)) =
  \mathrm{boxSet}(l, u)$ whenever $l \le u$.
* `Papers.arxiv_2505_03899.twoLayerExampleDD`: concrete two-layer decision diagram of width `2`
  illustrating `width`, `solSet`, and a non-box pentagonal `convexHull ℝ (solSet ...)`.

## Source correspondence

* Section `sec: Background on DDs` (`arXiv:2505.03899v1`): layered decision diagram $(\mathcal{U},
  \mathcal{A}, l)$, node layers $\mathcal{U}_1, \dots, \mathcal{U}_{n+1}$, arc layers
  $\mathcal{A}_1, \dots, \mathcal{A}_n$, root $r$, terminal $t$, diagram width, $r$-$t$ paths, and
  solution set $\mathrm{Sol}(\mathcal{D})$.
* Section `subsec:DD`, Section `sec:OA`, and Section `sec:SBC`: outgoing/incoming arc sets
  $\delta^+(u)$ and $\delta^-(u)$, flow double-counting identities, and hyper-rectangle vertex
  convex-hull representation $\mathrm{conv}(\prod_{i=1}^n \{l_i, u_i\}) = \prod_{i=1}^n [l_i, u_i]$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_03899

/-- A finite layered decision diagram of dimension `n`, consisting of finite node and arc types,
layer assignments into `Fin (n + 1)` and `Fin n`, tail/head incidence maps advancing by exactly
one node layer, real arc labels, a root node in layer `0`, and a terminal node in layer
`Fin.last n`. -/
structure DecisionDiagram (n : ℕ) where
  /-- Carrier type of nodes $\mathcal{U}$ of the decision diagram. -/
  Node : Type
  /-- Carrier type of directed arcs $\mathcal{A}$ of the decision diagram. -/
  Arc : Type
  /-- Finiteness of the node set. -/
  [fintypeNode : Fintype Node]
  /-- Decidable equality on nodes. -/
  [decEqNode : DecidableEq Node]
  /-- Finiteness of the arc set. -/
  [fintypeArc : Fintype Arc]
  /-- Decidable equality on arcs. -/
  [decEqArc : DecidableEq Arc]
  /-- Node layer index in `{0, …, n}`. -/
  nodeLayer : Node → Fin (n + 1)
  /-- Arc layer index in `{0, …, n - 1}`. -/
  arcLayer : Arc → Fin n
  /-- Tail (source) node of an arc. -/
  tail : Arc → Node
  /-- Head (target) node of an arc. -/
  head : Arc → Node
  /-- Real coordinate value $l(a) \in \mathbb{R}$ encoded by an arc $a$. -/
  label : Arc → ℝ
  /-- Distinguished root node $r$ in layer `0`. -/
  root : Node
  /-- Distinguished terminal node $t$ in layer `Fin.last n`. -/
  terminal : Node
  /-- The root node lies in the first node layer `0`. -/
  root_layer : nodeLayer root = 0
  /-- The terminal node lies in the last node layer `Fin.last n`. -/
  terminal_layer : nodeLayer terminal = Fin.last n
  /-- Every arc in layer `k` has its tail node in node layer `k.castSucc`. -/
  tail_layer : ∀ a, nodeLayer (tail a) = (arcLayer a).castSucc
  /-- Every arc in layer `k` has its head node in node layer `k.succ`. -/
  head_layer : ∀ a, nodeLayer (head a) = (arcLayer a).succ

attribute [instance] DecisionDiagram.fintypeNode DecisionDiagram.decEqNode
  DecisionDiagram.fintypeArc DecisionDiagram.decEqArc
attribute [simp, grind =] DecisionDiagram.root_layer DecisionDiagram.terminal_layer
  DecisionDiagram.tail_layer DecisionDiagram.head_layer

/-- A directed root-to-terminal path across the `n` arc layers of a decision diagram when
`0 < n`. -/
@[ext]
structure RTPath {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) where
  /-- The arc selected in each layer `k : Fin n`. -/
  arc : Fin n → dd.Arc
  /-- The arc at step `k` belongs to arc layer `k`. -/
  arcLayer_eq : ∀ k, dd.arcLayer (arc k) = k
  /-- The initial arc starts at the root node. -/
  tail_zero : dd.tail (arc ⟨0, hn⟩) = dd.root
  /-- Consecutive arcs share a common intermediate node. -/
  head_eq_tail : ∀ k : Fin (n - 1),
    dd.head (arc ⟨k.1, by omega⟩) = dd.tail (arc ⟨k.1 + 1, by omega⟩)
  /-- The final arc ends at the terminal node. -/
  head_last : dd.head (arc ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = dd.terminal

attribute [simp, grind =] RTPath.arcLayer_eq RTPath.tail_zero RTPath.head_last

namespace RTPath

section Basic

/-- Decidable predicate characterizing arc sequences `Fin n → dd.Arc` that form a
root-to-terminal path. -/
def IsRTPathArcSeq {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) (f : Fin n → dd.Arc) : Prop :=
  (∀ k, dd.arcLayer (f k) = k) ∧
  dd.tail (f ⟨0, hn⟩) = dd.root ∧
  (∀ k : Fin (n - 1), dd.head (f ⟨k.1, by omega⟩) = dd.tail (f ⟨k.1 + 1, by omega⟩)) ∧
  dd.head (f ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = dd.terminal

/-- Decidability of `RTPath.IsRTPathArcSeq`. -/
instance instDecidablePredIsRTPathArcSeq {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) :
    DecidablePred (IsRTPathArcSeq dd hn) := by
  intro f
  unfold IsRTPathArcSeq
  infer_instance

/-- Canonical equivalence between `RTPath dd hn` and layer-indexed root-to-terminal arc
sequences. -/
def equivArcSeq {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) :
    RTPath dd hn ≃ { f : Fin n → dd.Arc // IsRTPathArcSeq dd hn f } where
  toFun p := ⟨p.arc, p.arcLayer_eq, p.tail_zero, p.head_eq_tail, p.head_last⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv f := by cases f; rfl

@[simp, grind =]
lemma equivArcSeq_apply_coe {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (p : RTPath dd hn) :
    ((equivArcSeq dd hn p : { f : Fin n → dd.Arc // IsRTPathArcSeq dd hn f }) :
      Fin n → dd.Arc) = p.arc :=
  rfl

/-- Decidable equality on root-to-terminal paths, inherited from `Fin n → dd.Arc`. -/
instance instDecidableEq {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) :
    DecidableEq (RTPath dd hn) :=
  Equiv.decidableEq (equivArcSeq dd hn)

/-- Finiteness typeclass on root-to-terminal paths, constructed via the embedding into
`Fin n → dd.Arc`. -/
instance instFintype {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) : Fintype (RTPath dd hn) :=
  Fintype.ofEquiv { f : Fin n → dd.Arc // IsRTPathArcSeq dd hn f } (equivArcSeq dd hn).symm

/-- `RTPath dd hn` is a finite type. -/
theorem finite {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) : Finite (RTPath dd hn) :=
  inferInstance

variable {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}

/-- The map `RTPath.arc` sending a path to its layer-indexed arc tuple is injective. -/
theorem arc_injective : Function.Injective (RTPath.arc (dd := dd) (hn := hn)) := by
  intro p q hpq
  exact RTPath.ext hpq

/-- Distinct layers in a root-to-terminal path carry distinct arcs. -/
theorem arc_injective_of_path (p : RTPath dd hn) : Function.Injective p.arc := by
  intro j k hjk
  have h := congrArg dd.arcLayer hjk
  simpa using h

/-- The point in $\mathbb{R}^n$ encoded by the labels of the arcs along a root-to-terminal path. -/
def point (p : RTPath dd hn) : Fin n → ℝ :=
  fun k ↦ dd.label (p.arc k)

lemma point_def (p : RTPath dd hn) : p.point = fun k ↦ dd.label (p.arc k) :=
  rfl

@[simp, grind =]
lemma point_apply (p : RTPath dd hn) (k : Fin n) : p.point k = dd.label (p.arc k) :=
  rfl

/-- The `i`-th node visited along a root-to-terminal path `p`, for `i : Fin (n + 1)`. -/
def node (p : RTPath dd hn) (i : Fin (n + 1)) : dd.Node :=
  if h : i.1 < n then dd.tail (p.arc ⟨i.1, h⟩) else dd.terminal

lemma node_def (p : RTPath dd hn) (i : Fin (n + 1)) :
    p.node i = if h : i.1 < n then dd.tail (p.arc ⟨i.1, h⟩) else dd.terminal :=
  rfl

@[simp, grind =]
lemma node_zero (p : RTPath dd hn) : p.node 0 = dd.root := by
  simp [node, hn]

@[simp, grind =]
lemma node_last (p : RTPath dd hn) : p.node (Fin.last n) = dd.terminal := by
  simp [node]

@[simp, grind =]
lemma node_castSucc (p : RTPath dd hn) (k : Fin n) : p.node k.castSucc = dd.tail (p.arc k) := by
  simp [node, k.isLt]

@[simp, grind =]
lemma node_succ (p : RTPath dd hn) (k : Fin n) : p.node k.succ = dd.head (p.arc k) := by
  by_cases hk : k.1 + 1 < n
  · have hk' : k.1 < n - 1 := by omega
    have hconn := p.head_eq_tail ⟨k.1, hk'⟩
    simp [node, hk, hconn]
  · have hk_lt := k.isLt
    have hlast : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      ext
      dsimp
      omega
    subst hlast
    rw [node_def]
    split_ifs with hnlt
    · simp only [Fin.val_succ] at hnlt
      omega
    · exact p.head_last.symm

@[simp, grind =]
lemma nodeLayer_node (p : RTPath dd hn) (i : Fin (n + 1)) : dd.nodeLayer (p.node i) = i := by
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k
    simp

/-- Telescoping identity for node potentials along a root-to-terminal path: summing
`θ (tail (p.arc k)) - θ (head (p.arc k))` across all layers `k : Fin n` yields
`θ dd.root - θ dd.terminal`. -/
theorem sum_tail_sub_head (p : RTPath dd hn) (θ : dd.Node → ℝ) :
    ∑ k : Fin n, (θ (dd.tail (p.arc k)) - θ (dd.head (p.arc k))) =
      θ dd.root - θ dd.terminal := by
  have hterm :
      ∀ k : Fin n, θ (dd.tail (p.arc k)) - θ (dd.head (p.arc k)) =
        θ (p.node k.castSucc) - θ (p.node k.succ) := by
    intro k
    simp
  simp_rw [hterm]
  have htel :
      ∀ m : ℕ, ∀ f : Fin (m + 1) → ℝ,
        ∑ k : Fin m, (f k.castSucc - f k.succ) = f 0 - f (Fin.last m) := by
    intro m
    induction m with
    | zero =>
      intro f
      simp
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun i ↦ f i.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
      rw [hih]
      have hcast : (Fin.last m).succ = Fin.last (m + 1) := by
        ext
        simp
      rw [hcast]
      ring
  simpa using htel n (fun i ↦ θ (p.node i))

/-- Construct a root-to-terminal path from an explicit node sequence `u : Fin (n + 1) → dd.Node`
starting at `dd.root` and ending at `dd.terminal`, together with arcs `a k` from `u k.castSucc`
to `u k.succ` in layer `k`. -/
def ofNodeSeq {u : Fin (n + 1) → dd.Node} {a : Fin n → dd.Arc}
    (hu0 : u 0 = dd.root) (hun : u (Fin.last n) = dd.terminal)
    (hal : ∀ k, dd.arcLayer (a k) = k)
    (htail : ∀ k, dd.tail (a k) = u k.castSucc)
    (hhead : ∀ k, dd.head (a k) = u k.succ) : RTPath dd hn where
  arc := a
  arcLayer_eq := hal
  tail_zero := by
    have h := htail ⟨0, hn⟩
    have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    rw [h, h0, hu0]
  head_eq_tail k := by
    rw [hhead, htail]
    congr 1
  head_last := by
    rw [hhead]
    have hlast : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ = Fin.last n := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    rw [hlast, hun]

@[simp, grind =]
lemma ofNodeSeq_arc {u : Fin (n + 1) → dd.Node} {a : Fin n → dd.Arc}
    (hu0 : u 0 = dd.root) (hun : u (Fin.last n) = dd.terminal)
    (hal : ∀ k, dd.arcLayer (a k) = k)
    (htail : ∀ k, dd.tail (a k) = u k.castSucc)
    (hhead : ∀ k, dd.head (a k) = u k.succ) (k : Fin n) :
    (ofNodeSeq (hn := hn) hu0 hun hal htail hhead).arc k = a k :=
  rfl

@[simp, grind =]
lemma ofNodeSeq_point {u : Fin (n + 1) → dd.Node} {a : Fin n → dd.Arc}
    (hu0 : u 0 = dd.root) (hun : u (Fin.last n) = dd.terminal)
    (hal : ∀ k, dd.arcLayer (a k) = k)
    (htail : ∀ k, dd.tail (a k) = u k.castSucc)
    (hhead : ∀ k, dd.head (a k) = u k.succ) (k : Fin n) :
    (ofNodeSeq (hn := hn) hu0 hun hal htail hhead).point k = dd.label (a k) :=
  rfl

end Basic

end RTPath

namespace DecisionDiagram

section LayersAndIncidence

variable {n : ℕ} (dd : DecisionDiagram n)

/-- The finite set $\mathcal{U}_i$ of nodes in layer `i : Fin (n + 1)`. -/
def nodeLayerSet (i : Fin (n + 1)) : Finset dd.Node :=
  Finset.univ.filter fun u ↦ dd.nodeLayer u = i

lemma nodeLayerSet_def (i : Fin (n + 1)) :
    dd.nodeLayerSet i = Finset.univ.filter fun u ↦ dd.nodeLayer u = i :=
  rfl

@[simp, grind =]
lemma mem_nodeLayerSet_iff {i : Fin (n + 1)} {u : dd.Node} :
    u ∈ dd.nodeLayerSet i ↔ dd.nodeLayer u = i := by
  simp [nodeLayerSet]

lemma root_mem_nodeLayerSet_zero : dd.root ∈ dd.nodeLayerSet 0 := by
  simp

lemma terminal_mem_nodeLayerSet_last : dd.terminal ∈ dd.nodeLayerSet (Fin.last n) := by
  simp

/-- Node layer sets are pairwise disjoint across distinct layer indices. -/
theorem pairwiseDisjoint_nodeLayerSet :
    ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      dd.nodeLayerSet := by
  intro i _ j _ hij
  simp only [Function.onFun, Finset.disjoint_left]
  intro u hui huj
  rw [mem_nodeLayerSet_iff] at hui huj
  exact hij (hui.symm.trans huj)

/-- Every node belongs to a unique layer set, so the disjoint union of `nodeLayerSet i` is
`Finset.univ`. -/
@[simp]
theorem biUnion_nodeLayerSet :
    (Finset.univ : Finset (Fin (n + 1))).biUnion dd.nodeLayerSet = Finset.univ := by
  ext u
  simp

/-- Summing a function over all nodes equals summing layer-by-layer over `nodeLayerSet`. -/
theorem sum_nodeLayerSet {M : Type*} [AddCommMonoid M] (f : dd.Node → M) :
    ∑ i : Fin (n + 1), ∑ u ∈ dd.nodeLayerSet i, f u = ∑ u : dd.Node, f u := by
  rw [← Finset.sum_biUnion dd.pairwiseDisjoint_nodeLayerSet, dd.biUnion_nodeLayerSet]

/-- The finite set $\mathcal{A}_k$ of arcs in layer `k : Fin n`. -/
def arcLayerSet (k : Fin n) : Finset dd.Arc :=
  Finset.univ.filter fun a ↦ dd.arcLayer a = k

lemma arcLayerSet_def (k : Fin n) :
    dd.arcLayerSet k = Finset.univ.filter fun a ↦ dd.arcLayer a = k :=
  rfl

@[simp, grind =]
lemma mem_arcLayerSet_iff {k : Fin n} {a : dd.Arc} :
    a ∈ dd.arcLayerSet k ↔ dd.arcLayer a = k := by
  simp [arcLayerSet]

/-- Arc layer sets are pairwise disjoint across distinct layer indices. -/
theorem pairwiseDisjoint_arcLayerSet :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint dd.arcLayerSet := by
  intro j _ k _ hjk
  simp only [Function.onFun, Finset.disjoint_left]
  intro a haj hak
  rw [mem_arcLayerSet_iff] at haj hak
  exact hjk (haj.symm.trans hak)

/-- The disjoint union of `arcLayerSet k` over all `k : Fin n` is `Finset.univ`. -/
@[simp]
theorem biUnion_arcLayerSet :
    (Finset.univ : Finset (Fin n)).biUnion dd.arcLayerSet = Finset.univ := by
  ext a
  simp

/-- Summing a function over all arcs equals summing layer-by-layer over `arcLayerSet`. -/
theorem sum_arcLayerSet {M : Type*} [AddCommMonoid M] (f : dd.Arc → M) :
    ∑ k : Fin n, ∑ a ∈ dd.arcLayerSet k, f a = ∑ a : dd.Arc, f a := by
  rw [← Finset.sum_biUnion dd.pairwiseDisjoint_arcLayerSet, dd.biUnion_arcLayerSet]

/-- The finite set $\delta^+(u)$ of outgoing arcs whose tail is node `u`. -/
def outArcs (u : dd.Node) : Finset dd.Arc :=
  Finset.univ.filter fun a ↦ dd.tail a = u

lemma outArcs_def (u : dd.Node) :
    dd.outArcs u = Finset.univ.filter fun a ↦ dd.tail a = u :=
  rfl

@[simp, grind =]
lemma mem_outArcs_iff {u : dd.Node} {a : dd.Arc} :
    a ∈ dd.outArcs u ↔ dd.tail a = u := by
  simp [outArcs]

/-- The finite set $\delta^-(u)$ of incoming arcs whose head is node `u`. -/
def inArcs (u : dd.Node) : Finset dd.Arc :=
  Finset.univ.filter fun a ↦ dd.head a = u

lemma inArcs_def (u : dd.Node) :
    dd.inArcs u = Finset.univ.filter fun a ↦ dd.head a = u :=
  rfl

@[simp, grind =]
lemma mem_inArcs_iff {u : dd.Node} {a : dd.Arc} :
    a ∈ dd.inArcs u ↔ dd.head a = u := by
  simp [inArcs]

/-- Every arc strictly advances the node layer from its tail to its head. -/
theorem nodeLayer_tail_lt_nodeLayer_head (a : dd.Arc) :
    dd.nodeLayer (dd.tail a) < dd.nodeLayer (dd.head a) := by
  rw [dd.tail_layer, dd.head_layer]
  exact Fin.castSucc_lt_succ

/-- No arc is a self-loop: its tail and head nodes are distinct. -/
theorem tail_ne_head (a : dd.Arc) : dd.tail a ≠ dd.head a := by
  intro h
  have hlt := dd.nodeLayer_tail_lt_nodeLayer_head a
  rw [h] at hlt
  exact lt_irrefl _ hlt

/-- No arc has the terminal node as its tail, since `(arcLayer a).castSucc < Fin.last n`. -/
theorem tail_ne_terminal (a : dd.Arc) : dd.tail a ≠ dd.terminal := by
  intro h
  have hlay := congrArg dd.nodeLayer h
  rw [dd.tail_layer, dd.terminal_layer] at hlay
  exact (Fin.castSucc_lt_last (dd.arcLayer a)).ne hlay

/-- No arc has the root node as its head, since `0 < (arcLayer a).succ`. -/
theorem head_ne_root (a : dd.Arc) : dd.head a ≠ dd.root := by
  intro h
  have hlay := congrArg dd.nodeLayer h
  rw [dd.head_layer, dd.root_layer] at hlay
  exact (Fin.succ_pos (dd.arcLayer a)).ne' hlay

/-- When `0 < n`, the root node in layer `0` and the terminal node in layer `Fin.last n` are
distinct. -/
theorem root_ne_terminal (hn : 0 < n) : dd.root ≠ dd.terminal := by
  intro h
  have hlay := congrArg dd.nodeLayer h
  rw [dd.root_layer, dd.terminal_layer] at hlay
  have hval : (0 : ℕ) = n := congrArg Fin.val hlay
  omega

/-- The terminal node has no outgoing arcs: $\delta^+(t) = \emptyset$. -/
@[simp, grind =]
theorem outArcs_terminal_eq_empty : dd.outArcs dd.terminal = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_outArcs_iff] at ha
  exact dd.tail_ne_terminal a ha

/-- The root node has no incoming arcs: $\delta^-(r) = \emptyset$. -/
@[simp, grind =]
theorem inArcs_root_eq_empty : dd.inArcs dd.root = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_inArcs_iff] at ha
  exact dd.head_ne_root a ha

/-- Outgoing arc sets `outArcs u` are pairwise disjoint across distinct nodes `u`. -/
theorem pairwiseDisjoint_outArcs :
    ((Finset.univ : Finset dd.Node) : Set dd.Node).PairwiseDisjoint dd.outArcs := by
  intro u _ v _ huv
  simp only [Function.onFun, Finset.disjoint_left]
  intro a hau hav
  rw [mem_outArcs_iff] at hau hav
  exact huv (hau.symm.trans hav)

/-- Incoming arc sets `inArcs u` are pairwise disjoint across distinct nodes `u`. -/
theorem pairwiseDisjoint_inArcs :
    ((Finset.univ : Finset dd.Node) : Set dd.Node).PairwiseDisjoint dd.inArcs := by
  intro u _ v _ huv
  simp only [Function.onFun, Finset.disjoint_left]
  intro a hau hav
  rw [mem_inArcs_iff] at hau hav
  exact huv (hau.symm.trans hav)

/-- Every arc has a unique tail node, so the union of `outArcs u` over all nodes is
`Finset.univ`. -/
@[simp]
theorem biUnion_outArcs :
    (Finset.univ : Finset dd.Node).biUnion dd.outArcs = Finset.univ := by
  ext a
  simp

/-- Every arc has a unique head node, so the union of `inArcs u` over all nodes is
`Finset.univ`. -/
@[simp]
theorem biUnion_inArcs :
    (Finset.univ : Finset dd.Node).biUnion dd.inArcs = Finset.univ := by
  ext a
  simp

/-- Double-counting identity for outgoing arcs: summing `g u a` over all nodes `u` and
`a ∈ outArcs u` equals summing `g (dd.tail a) a` over all arcs `a`. -/
theorem sum_outArcs {M : Type*} [AddCommMonoid M] (g : dd.Node → dd.Arc → M) :
    ∑ u : dd.Node, ∑ a ∈ dd.outArcs u, g u a = ∑ a : dd.Arc, g (dd.tail a) a := by
  have hcongr :
      ∀ u : dd.Node, ∑ a ∈ dd.outArcs u, g u a = ∑ a ∈ dd.outArcs u, g (dd.tail a) a := by
    intro u
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(dd.mem_outArcs_iff).mp ha]
  simp_rw [hcongr]
  rw [← Finset.sum_biUnion dd.pairwiseDisjoint_outArcs, dd.biUnion_outArcs]

/-- Double-counting identity for incoming arcs: summing `g u a` over all nodes `u` and
`a ∈ inArcs u` equals summing `g (dd.head a) a` over all arcs `a`. -/
theorem sum_inArcs {M : Type*} [AddCommMonoid M] (g : dd.Node → dd.Arc → M) :
    ∑ u : dd.Node, ∑ a ∈ dd.inArcs u, g u a = ∑ a : dd.Arc, g (dd.head a) a := by
  have hcongr :
      ∀ u : dd.Node, ∑ a ∈ dd.inArcs u, g u a = ∑ a ∈ dd.inArcs u, g (dd.head a) a := by
    intro u
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(dd.mem_inArcs_iff).mp ha]
  simp_rw [hcongr]
  rw [← Finset.sum_biUnion dd.pairwiseDisjoint_inArcs, dd.biUnion_inArcs]

/-- Fundamental network-flow double-counting identity: for any node weights `θ` and arc flows `y`
in a commutative ring, the node-indexed net outflow sum equals the arc-indexed potential-drop
sum. -/
theorem sum_mul_outArcs_sub_inArcs {R : Type*} [CommRing R] (θ : dd.Node → R) (y : dd.Arc → R) :
    ∑ u : dd.Node, θ u * (∑ a ∈ dd.outArcs u, y a - ∑ a ∈ dd.inArcs u, y a) =
      ∑ a : dd.Arc, (θ (dd.tail a) - θ (dd.head a)) * y a := by
  simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [dd.sum_outArcs (fun u a ↦ θ u * y a), dd.sum_inArcs (fun u a ↦ θ u * y a),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Global flow conservation identity: summing net outflow
`∑ a ∈ outArcs u, y a - ∑ a ∈ inArcs u, y a` over all nodes `u` vanishes identically. -/
theorem sum_outArcs_sub_inArcs {G : Type*} [AddCommGroup G] (y : dd.Arc → G) :
    ∑ u : dd.Node, (∑ a ∈ dd.outArcs u, y a - ∑ a ∈ dd.inArcs u, y a) = 0 := by
  rw [Finset.sum_sub_distrib, dd.sum_outArcs (fun _ a ↦ y a), dd.sum_inArcs (fun _ a ↦ y a),
    sub_self]

/-- Layer-cut identity: summing the net outflow over all nodes in layers `≤ k.castSucc` isolates
the total flow on arc layer `k`. -/
theorem sum_nodeLayer_le_outArcs_sub_inArcs {G : Type*} [AddCommGroup G]
    (y : dd.Arc → G) (k : Fin n) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ dd.nodeLayer u ≤ k.castSucc),
        (∑ a ∈ dd.outArcs u, y a - ∑ a ∈ dd.inArcs u, y a) =
      ∑ a ∈ dd.arcLayerSet k, y a := by
  rw [Finset.sum_filter]
  have hrew :
      ∀ u : dd.Node,
        (if dd.nodeLayer u ≤ k.castSucc then
            ∑ a ∈ dd.outArcs u, y a - ∑ a ∈ dd.inArcs u, y a
          else 0) =
          ∑ a ∈ dd.outArcs u, (if dd.nodeLayer u ≤ k.castSucc then y a else 0) -
            ∑ a ∈ dd.inArcs u, (if dd.nodeLayer u ≤ k.castSucc then y a else 0) := by
    intro u
    by_cases h : dd.nodeLayer u ≤ k.castSucc <;> simp [h]
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib,
    dd.sum_outArcs (fun u a ↦ if dd.nodeLayer u ≤ k.castSucc then y a else 0),
    dd.sum_inArcs (fun u a ↦ if dd.nodeLayer u ≤ k.castSucc then y a else 0),
    ← Finset.sum_sub_distrib]
  have harc :
      ∀ a : dd.Arc,
        (if dd.nodeLayer (dd.tail a) ≤ k.castSucc then y a else 0) -
            (if dd.nodeLayer (dd.head a) ≤ k.castSucc then y a else 0) =
          if dd.arcLayer a = k then y a else 0 := by
    intro a
    simp only [dd.tail_layer, dd.head_layer, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
      Fin.ext_iff]
    by_cases h1 : (dd.arcLayer a).1 < k.1
    · have hle1 : (dd.arcLayer a).1 ≤ k.1 := h1.le
      have hle2 : (dd.arcLayer a).1 + 1 ≤ k.1 := h1
      have hne : (dd.arcLayer a).1 ≠ k.1 := h1.ne
      simp [hle1, hle2, hne]
    · by_cases h2 : (dd.arcLayer a).1 = k.1
      · simp [h2]
      · have hnle1 : ¬((dd.arcLayer a).1 ≤ k.1) := by omega
        have hnle2 : ¬((dd.arcLayer a).1 + 1 ≤ k.1) := by omega
        simp [hnle1, hnle2, h2]
  simp_rw [harc]
  rw [← Finset.sum_filter, ← arcLayerSet_def]

/-- Along any root-to-terminal path `p`, the indicator arc flow (`1` on `p.arc k` and `0`
elsewhere) satisfies root-to-terminal unit flow conservation at every node `u`. -/
theorem path_indicator_outArcs_sub_inArcs {hn : 0 < n} (p : RTPath dd hn) (u : dd.Node) :
    (∑ a ∈ dd.outArcs u, (if p.arc (dd.arcLayer a) = a then (1 : ℝ) else 0)) -
      (∑ a ∈ dd.inArcs u, (if p.arc (dd.arcLayer a) = a then (1 : ℝ) else 0)) =
      if u = dd.root then 1 else if u = dd.terminal then -1 else 0 := by
  have hout :
      ∑ a ∈ dd.outArcs u, (if p.arc (dd.arcLayer a) = a then (1 : ℝ) else 0) =
        if hlt : (dd.nodeLayer u).1 < n then
          (if p.node (dd.nodeLayer u) = u then 1 else 0)
        else 0 := by
    split_ifs with hlt hnode
    · let k : Fin n := ⟨(dd.nodeLayer u).1, hlt⟩
      have hmem : p.arc k ∈ dd.outArcs u := by
        rw [mem_outArcs_iff]
        have hn_eq : p.node k.castSucc = u := by
          simpa [k] using hnode
        simpa using hn_eq
      rw [Finset.sum_eq_single (p.arc k)]
      · simp
      · intro a ha hne
        rw [mem_outArcs_iff] at ha
        have hlay : dd.arcLayer a = k := by
          ext
          have ht := dd.tail_layer a
          rw [ha] at ht
          have hv := congrArg Fin.val ht
          simpa [k] using hv.symm
        rw [hlay]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)
      · intro hnot
        exact False.elim (hnot hmem)
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_outArcs_iff] at ha
      rw [ite_eq_right_iff]
      intro hp
      refine False.elim (hnode ?_)
      have hlay : dd.nodeLayer u = (dd.arcLayer a).castSucc := by
        rw [← ha, dd.tail_layer]
      rw [hlay, RTPath.node_castSucc, hp, ha]
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_outArcs_iff] at ha
      have ht := congrArg Fin.val (dd.tail_layer a)
      have ha_lt := (dd.arcLayer a).isLt
      rw [ha, Fin.val_castSucc] at ht
      omega
  have hin :
      ∑ a ∈ dd.inArcs u, (if p.arc (dd.arcLayer a) = a then (1 : ℝ) else 0) =
        if hpos : 0 < (dd.nodeLayer u).1 then
          (if p.node (dd.nodeLayer u) = u then 1 else 0)
        else 0 := by
    split_ifs with hpos hnode
    · have hu_lt := (dd.nodeLayer u).isLt
      have hk_lt : (dd.nodeLayer u).1 - 1 < n := by omega
      let k : Fin n := ⟨(dd.nodeLayer u).1 - 1, hk_lt⟩
      have hk_succ : k.succ = dd.nodeLayer u := by
        ext
        simp [k, Nat.sub_add_cancel hpos]
      have hmem : p.arc k ∈ dd.inArcs u := by
        rw [mem_inArcs_iff]
        rw [← RTPath.node_succ, hk_succ, hnode]
      rw [Finset.sum_eq_single (p.arc k)]
      · simp
      · intro a ha hne
        rw [mem_inArcs_iff] at ha
        have hlay : dd.arcLayer a = k := by
          ext
          have hh := congrArg Fin.val (dd.head_layer a)
          rw [ha] at hh
          simp only [Fin.val_succ] at hh
          dsimp [k]
          omega
        rw [hlay]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)
      · intro hnot
        exact False.elim (hnot hmem)
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_inArcs_iff] at ha
      rw [ite_eq_right_iff]
      intro hp
      refine False.elim (hnode ?_)
      have hlay : dd.nodeLayer u = (dd.arcLayer a).succ := by
        rw [← ha, dd.head_layer]
      rw [hlay, RTPath.node_succ, hp, ha]
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_inArcs_iff] at ha
      have hh := congrArg Fin.val (dd.head_layer a)
      rw [ha] at hh
      simp only [Fin.val_succ] at hh
      omega
  rw [hout, hin]
  by_cases hur : u = dd.root
  · subst hur
    simp [hn]
  · by_cases hut : u = dd.terminal
    · subst hut
      have hrne : dd.terminal ≠ dd.root := (dd.root_ne_terminal hn).symm
      simp [hrne, hn]
    · simp only [hur, hut, ite_false]
      have hu_lt := (dd.nodeLayer u).isLt
      by_cases h0 : (dd.nodeLayer u).1 = 0
      · have hlay0 : dd.nodeLayer u = 0 := Fin.ext h0
        have hne : p.node (dd.nodeLayer u) ≠ u := by
          rw [hlay0, RTPath.node_zero]
          exact Ne.symm hur
        simp [h0, hn, hne]
      · by_cases hlast : (dd.nodeLayer u).1 = n
        · have hlayn : dd.nodeLayer u = Fin.last n := Fin.ext hlast
          have hne : p.node (dd.nodeLayer u) ≠ u := by
            rw [hlayn, RTPath.node_last]
            exact Ne.symm hut
          simp [hlast, hne]
        · have hlt : (dd.nodeLayer u).1 < n := by omega
          have hpos : 0 < (dd.nodeLayer u).1 := by omega
          simp [hlt, hpos]

/-- Along any root-to-terminal path `p`, summing `dd.label a` weighted by the path indicator flow
over `dd.arcLayerSet k` recovers the `k`-th coordinate `p.point k`. -/
theorem path_indicator_sum_arcLayerSet_label {hn : 0 < n} (p : RTPath dd hn) (k : Fin n) :
    ∑ a ∈ dd.arcLayerSet k, dd.label a * (if p.arc (dd.arcLayer a) = a then (1 : ℝ) else 0) =
      p.point k := by
  have hmem : p.arc k ∈ dd.arcLayerSet k := by simp
  rw [Finset.sum_eq_single (p.arc k)]
  · simp [RTPath.point]
  · intro a ha hne
    rw [mem_arcLayerSet_iff] at ha
    rw [ha, ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm), mul_zero]
  · intro hnot
    exact False.elim (hnot hmem)

end LayersAndIncidence

section WidthAndSolSet

variable {n : ℕ} (dd : DecisionDiagram n)

/-- The number of nodes $|\mathcal{U}_i|$ in node layer `i : Fin (n + 1)`. -/
def layerWidth (i : Fin (n + 1)) : ℕ :=
  (dd.nodeLayerSet i).card

lemma layerWidth_def (i : Fin (n + 1)) : dd.layerWidth i = (dd.nodeLayerSet i).card :=
  rfl

/-- Node layer `0` has positive width because it contains `dd.root`. -/
theorem layerWidth_zero_pos : 0 < dd.layerWidth 0 :=
  Finset.card_pos.mpr ⟨dd.root, dd.root_mem_nodeLayerSet_zero⟩

/-- Node layer `Fin.last n` has positive width because it contains `dd.terminal`. -/
theorem layerWidth_last_pos : 0 < dd.layerWidth (Fin.last n) :=
  Finset.card_pos.mpr ⟨dd.terminal, dd.terminal_mem_nodeLayerSet_last⟩

/-- The sum of all layer widths equals the total number of nodes `Fintype.card dd.Node`. -/
theorem sum_layerWidth : ∑ i : Fin (n + 1), dd.layerWidth i = Fintype.card dd.Node := by
  simp_rw [layerWidth_def, Finset.card_eq_sum_ones]
  rw [dd.sum_nodeLayerSet]
  simp

/-- The width of a decision diagram $\mathcal{D}$, defined as the maximum node count across all
node layers $\mathcal{U}_0, \dots, \mathcal{U}_n$. -/
def width : ℕ :=
  Finset.univ.sup dd.layerWidth

lemma width_def : dd.width = Finset.univ.sup dd.layerWidth :=
  rfl

/-- Every node layer has cardinality at most `dd.width`. -/
theorem layerWidth_le_width (i : Fin (n + 1)) : dd.layerWidth i ≤ dd.width :=
  Finset.le_sup (f := dd.layerWidth) (Finset.mem_univ i)

/-- `dd.width ≤ W` if and only if every node layer has width at most `W`. -/
@[simp, grind =]
theorem width_le_iff {W : ℕ} : dd.width ≤ W ↔ ∀ i, dd.layerWidth i ≤ W := by
  simp [width]

/-- Every decision diagram has positive width (`1 ≤ dd.width`) since the root layer is nonempty. -/
theorem width_pos : 0 < dd.width :=
  lt_of_lt_of_le dd.layerWidth_zero_pos (dd.layerWidth_le_width 0)

/-- The solution set $\mathrm{Sol}(\mathcal{D}) \subseteq \mathbb{R}^n$ encoded by all
root-to-terminal paths of a decision diagram when `0 < n`. -/
def solSet (hn : 0 < n) : Set (Fin n → ℝ) :=
  Set.range (RTPath.point (dd := dd) (hn := hn))

lemma solSet_def (hn : 0 < n) :
    dd.solSet hn = Set.range (RTPath.point (dd := dd) (hn := hn)) :=
  rfl

@[simp, grind =]
lemma mem_solSet_iff {hn : 0 < n} {x : Fin n → ℝ} :
    x ∈ dd.solSet hn ↔ ∃ p : RTPath dd hn, p.point = x :=
  Iff.rfl

/-- Every root-to-terminal path encodes a point in `dd.solSet hn`. -/
lemma point_mem_solSet {hn : 0 < n} (p : RTPath dd hn) : p.point ∈ dd.solSet hn :=
  ⟨p, rfl⟩

/-- `dd.solSet hn` is empty if and only if `dd` admits no root-to-terminal path. -/
@[simp]
theorem solSet_eq_empty_iff (hn : 0 < n) : dd.solSet hn = ∅ ↔ IsEmpty (RTPath dd hn) :=
  Set.range_eq_empty_iff

/-- `dd.solSet hn` is nonempty if and only if `dd` admits at least one root-to-terminal path. -/
@[simp]
theorem solSet_nonempty_iff (hn : 0 < n) : (dd.solSet hn).Nonempty ↔ Nonempty (RTPath dd hn) :=
  Set.range_nonempty_iff_nonempty

/-- The solution set $\mathrm{Sol}(\mathcal{D})$ of a finite decision diagram is finite. -/
theorem solSet_finite (hn : 0 < n) : (dd.solSet hn).Finite :=
  Set.finite_range (RTPath.point (dd := dd) (hn := hn))

/-- The convex hull $\mathrm{conv}(\mathrm{Sol}(\mathcal{D})) \subseteq \mathbb{R}^n$ of a finite
decision diagram's solution set is compact. -/
theorem isCompact_convexHull_solSet (hn : 0 < n) : IsCompact (convexHull ℝ (dd.solSet hn)) :=
  (dd.solSet_finite hn).isCompact_convexHull ℝ

/-- The convex hull $\mathrm{conv}(\mathrm{Sol}(\mathcal{D})) \subseteq \mathbb{R}^n$ is closed. -/
theorem isClosed_convexHull_solSet (hn : 0 < n) : IsClosed (convexHull ℝ (dd.solSet hn)) :=
  (dd.isCompact_convexHull_solSet hn).isClosed

end WidthAndSolSet

end DecisionDiagram

export DecisionDiagram (nodeLayerSet nodeLayerSet_def mem_nodeLayerSet_iff
  root_mem_nodeLayerSet_zero terminal_mem_nodeLayerSet_last pairwiseDisjoint_nodeLayerSet
  biUnion_nodeLayerSet sum_nodeLayerSet arcLayerSet arcLayerSet_def mem_arcLayerSet_iff
  pairwiseDisjoint_arcLayerSet biUnion_arcLayerSet sum_arcLayerSet outArcs outArcs_def
  mem_outArcs_iff inArcs inArcs_def mem_inArcs_iff nodeLayer_tail_lt_nodeLayer_head tail_ne_head
  tail_ne_terminal head_ne_root root_ne_terminal outArcs_terminal_eq_empty inArcs_root_eq_empty
  pairwiseDisjoint_outArcs pairwiseDisjoint_inArcs biUnion_outArcs biUnion_inArcs sum_outArcs
  sum_inArcs sum_mul_outArcs_sub_inArcs sum_outArcs_sub_inArcs
  sum_nodeLayer_le_outArcs_sub_inArcs path_indicator_outArcs_sub_inArcs
  path_indicator_sum_arcLayerSet_label layerWidth layerWidth_def
  layerWidth_zero_pos layerWidth_last_pos sum_layerWidth width width_def layerWidth_le_width
  width_le_iff width_pos solSet solSet_def mem_solSet_iff point_mem_solSet solSet_eq_empty_iff
  solSet_nonempty_iff solSet_finite isCompact_convexHull_solSet isClosed_convexHull_solSet)

section HyperRectangle

/-- The closed axis-aligned hyper-rectangle $\prod_{i=1}^n [l_i, u_i] \subseteq \mathbb{R}^n$. -/
def boxSet {n : ℕ} (l u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i, l i ≤ x i ∧ x i ≤ u i }

lemma boxSet_def {n : ℕ} (l u : Fin n → ℝ) :
    boxSet l u = { x | ∀ i, l i ≤ x i ∧ x i ≤ u i } :=
  rfl

@[simp, grind =]
lemma mem_boxSet_iff {n : ℕ} {l u x : Fin n → ℝ} :
    x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i :=
  Iff.rfl

/-- `boxSet l u` agrees with the coordinatewise product `Set.univ.pi` of closed intervals
`Set.Icc (l i) (u i)`. -/
theorem boxSet_eq_univ_pi {n : ℕ} (l u : Fin n → ℝ) :
    boxSet l u = Set.univ.pi fun i ↦ Set.Icc (l i) (u i) := by
  ext x
  simp [boxSet, Pi.le_def, forall_and]

/-- Every axis-aligned hyper-rectangle `boxSet l u` is convex over `ℝ`. -/
theorem convex_boxSet {n : ℕ} (l u : Fin n → ℝ) : Convex ℝ (boxSet l u) := by
  rw [boxSet_eq_univ_pi]
  exact convex_pi fun i _ ↦ convex_Icc (l i) (u i)

/-- Every axis-aligned hyper-rectangle `boxSet l u` is compact. -/
theorem isCompact_boxSet {n : ℕ} (l u : Fin n → ℝ) : IsCompact (boxSet l u) := by
  rw [boxSet_eq_univ_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- Every axis-aligned hyper-rectangle `boxSet l u` is closed. -/
theorem isClosed_boxSet {n : ℕ} (l u : Fin n → ℝ) : IsClosed (boxSet l u) :=
  (isCompact_boxSet l u).isClosed

/-- `boxSet l u` is nonempty if and only if `l i ≤ u i` for every coordinate `i`. -/
@[simp, grind =]
theorem boxSet_nonempty_iff {n : ℕ} {l u : Fin n → ℝ} :
    (boxSet l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro hlu
    exact ⟨l, fun i ↦ ⟨le_rfl, hlu i⟩⟩

/-- When `boxSet l₂ u₂` is nonempty (`∀ i, l₂ i ≤ u₂ i`), box inclusion `boxSet l₂ u₂ ⊆
boxSet l₁ u₁` is equivalent to coordinatewise interval inclusion `l₁ i ≤ l₂ i ∧ u₂ i ≤ u₁ i`. -/
theorem boxSet_subset_boxSet_iff {n : ℕ} {l₁ u₁ l₂ u₂ : Fin n → ℝ} (hlu₂ : ∀ i, l₂ i ≤ u₂ i) :
    boxSet l₂ u₂ ⊆ boxSet l₁ u₁ ↔ ∀ i, l₁ i ≤ l₂ i ∧ u₂ i ≤ u₁ i := by
  constructor
  · intro hsub i
    have hl₂ : l₂ ∈ boxSet l₂ u₂ := fun j ↦ ⟨le_rfl, hlu₂ j⟩
    have hu₂ : u₂ ∈ boxSet l₂ u₂ := fun j ↦ ⟨hlu₂ j, le_rfl⟩
    exact ⟨(hsub hl₂ i).1, (hsub hu₂ i).2⟩
  · intro hbounds x hx i
    exact ⟨(hbounds i).1.trans (hx i).1, (hx i).2.trans (hbounds i).2⟩

/-- The set of corner points $\prod_{i=1}^n \{l_i, u_i\} \subseteq \mathbb{R}^n$ of the
axis-aligned box with lower bounds `l` and upper bounds `u`. -/
def boxCorners {n : ℕ} (l u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∃ b : Fin n → Bool, ∀ i, x i = if b i then u i else l i }

lemma boxCorners_def {n : ℕ} (l u : Fin n → ℝ) :
    boxCorners l u = { x | ∃ b : Fin n → Bool, ∀ i, x i = if b i then u i else l i } :=
  rfl

@[simp, grind =]
lemma mem_boxCorners_iff {n : ℕ} {l u x : Fin n → ℝ} :
    x ∈ boxCorners l u ↔ ∃ b : Fin n → Bool, ∀ i, x i = if b i then u i else l i :=
  Iff.rfl

/-- `boxCorners l u` is the range of the corner-indexing map `(b : Fin n → Bool) ↦
(fun i ↦ if b i then u i else l i)`. -/
theorem boxCorners_eq_range {n : ℕ} (l u : Fin n → ℝ) :
    boxCorners l u = Set.range fun (b : Fin n → Bool) (i : Fin n) ↦ if b i then u i else l i := by
  ext x
  simp only [mem_boxCorners_iff, Set.mem_range, funext_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i ↦ (hb i).symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i ↦ (hb i).symm⟩

/-- `boxCorners l u` agrees with the coordinatewise product `Set.univ.pi` of the two-point sets
`{l i, u i}`. -/
theorem boxCorners_eq_univ_pi {n : ℕ} (l u : Fin n → ℝ) :
    boxCorners l u = Set.univ.pi fun i ↦ ({l i, u i} : Set ℝ) := by
  ext x
  simp only [mem_boxCorners_iff, Set.mem_pi, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_true_left]
  constructor
  · rintro ⟨b, hb⟩ i
    rw [hb i]
    cases b i <;> simp
  · intro hx
    refine ⟨fun i ↦ decide (x i = u i), fun i ↦ ?_⟩
    rcases hx i with hli | hui
    · by_cases hlu : l i = u i
      · simp [hli, hlu]
      · simp [hli, hlu]
    · simp [hui]

/-- `boxCorners l u` is finite (at most $2^n$ points). -/
theorem boxCorners_finite {n : ℕ} (l u : Fin n → ℝ) : (boxCorners l u).Finite := by
  rw [boxCorners_eq_range]
  exact Set.finite_range _

/-- `boxCorners l u` is always nonempty (containing `l` via `b = fun _ ↦ false`). -/
theorem boxCorners_nonempty {n : ℕ} (l u : Fin n → ℝ) : (boxCorners l u).Nonempty :=
  ⟨l, ⟨fun _ ↦ false, fun _ ↦ rfl⟩⟩

/-- When `l i ≤ u i` for every coordinate `i`, every corner point belongs to `boxSet l u`. -/
theorem boxCorners_subset_boxSet {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    boxCorners l u ⊆ boxSet l u := by
  rintro x ⟨b, hb⟩ i
  rw [hb i]
  cases b i
  · exact ⟨le_rfl, hlu i⟩
  · exact ⟨hlu i, le_rfl⟩

/-- If `l i ≤ u i` for all `i`, the convex hull over `ℝ` of the corner set `boxCorners l u`
equals the closed axis-aligned hyper-rectangle `boxSet l u`. -/
theorem convexHull_boxCorners_eq_boxSet {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (boxCorners l u) = boxSet l u := by
  rw [boxCorners_eq_univ_pi, convexHull_pi, boxSet_eq_univ_pi]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [convexHull_pair, segment_eq_Icc (hlu i)]

/-- Node-sequence corner lemma: if a decision diagram `dd` (with `0 < n`) contains a node
sequence `v₀ = root, v₁, …, vₙ = terminal` where each consecutive pair `(vₖ, vₖ₊₁)` is joined in
arc layer `k` by arcs labeled `l k` and `u k`, then `boxCorners l u ⊆ dd.solSet hn`. -/
theorem DecisionDiagram.boxCorners_subset_solSet_of_nodeSeq {n : ℕ} (dd : DecisionDiagram n)
    (hn : 0 < n) {l u : Fin n → ℝ} {v : Fin (n + 1) → dd.Node} {aL aU : Fin n → dd.Arc}
    (hv0 : v 0 = dd.root) (hvn : v (Fin.last n) = dd.terminal)
    (haL_layer : ∀ k, dd.arcLayer (aL k) = k) (haU_layer : ∀ k, dd.arcLayer (aU k) = k)
    (haL_tail : ∀ k, dd.tail (aL k) = v k.castSucc)
    (haU_tail : ∀ k, dd.tail (aU k) = v k.castSucc)
    (haL_head : ∀ k, dd.head (aL k) = v k.succ) (haU_head : ∀ k, dd.head (aU k) = v k.succ)
    (haL_label : ∀ k, dd.label (aL k) = l k) (haU_label : ∀ k, dd.label (aU k) = u k) :
    boxCorners l u ⊆ dd.solSet hn := by
  rintro x ⟨b, hb⟩
  let a : Fin n → dd.Arc := fun k ↦ if b k then aU k else aL k
  have hal : ∀ k, dd.arcLayer (a k) = k := fun k ↦ by
    dsimp [a]; split_ifs <;> simp [haU_layer, haL_layer]
  have htail : ∀ k, dd.tail (a k) = v k.castSucc := fun k ↦ by
    dsimp [a]; split_ifs <;> simp [haU_tail, haL_tail]
  have hhead : ∀ k, dd.head (a k) = v k.succ := fun k ↦ by
    dsimp [a]; split_ifs <;> simp [haU_head, haL_head]
  let p : RTPath dd hn := RTPath.ofNodeSeq hv0 hvn hal htail hhead
  refine ⟨p, ?_⟩
  ext k
  rw [RTPath.ofNodeSeq_point, hb k]
  dsimp [a]
  split_ifs <;> simp [haU_label, haL_label]

/-- Under the hypotheses of `DecisionDiagram.boxCorners_subset_solSet_of_nodeSeq` together with
`∀ k, l k ≤ u k`, the entire hyper-rectangle `boxSet l u` is contained in
`convexHull ℝ (dd.solSet hn)`. -/
theorem DecisionDiagram.boxSet_subset_convexHull_solSet_of_nodeSeq {n : ℕ}
    (dd : DecisionDiagram n) (hn : 0 < n) {l u : Fin n → ℝ} (hlu : ∀ k, l k ≤ u k)
    {v : Fin (n + 1) → dd.Node} {aL aU : Fin n → dd.Arc}
    (hv0 : v 0 = dd.root) (hvn : v (Fin.last n) = dd.terminal)
    (haL_layer : ∀ k, dd.arcLayer (aL k) = k) (haU_layer : ∀ k, dd.arcLayer (aU k) = k)
    (haL_tail : ∀ k, dd.tail (aL k) = v k.castSucc)
    (haU_tail : ∀ k, dd.tail (aU k) = v k.castSucc)
    (haL_head : ∀ k, dd.head (aL k) = v k.succ) (haU_head : ∀ k, dd.head (aU k) = v k.succ)
    (haL_label : ∀ k, dd.label (aL k) = l k) (haU_label : ∀ k, dd.label (aU k) = u k) :
    boxSet l u ⊆ convexHull ℝ (dd.solSet hn) := by
  rw [← convexHull_boxCorners_eq_boxSet hlu]
  exact convexHull_mono (dd.boxCorners_subset_solSet_of_nodeSeq hn hv0 hvn haL_layer haU_layer
    haL_tail haU_tail haL_head haU_head haL_label haU_label)

export DecisionDiagram (boxCorners_subset_solSet_of_nodeSeq
  boxSet_subset_convexHull_solSet_of_nodeSeq)

end HyperRectangle

section ConcreteWitness

/-- Node type of the concrete two-layer width-two decision diagram witness: root `r` in layer `0`,
two intermediate state nodes `v₀` (state `0`) and `v₁` (state `1`) in layer `1`, and terminal `t`
in layer `2`. -/
inductive TwoLayerNode : Type
  /-- Root node in layer `0`. -/
  | r : TwoLayerNode
  /-- Intermediate node in layer `1` corresponding to lower-bound state `0` on `[0, 1]`. -/
  | v₀ : TwoLayerNode
  /-- Intermediate node in layer `1` corresponding to lower-bound state `1` on `[1, 2]`. -/
  | v₁ : TwoLayerNode
  /-- Terminal node in layer `2`. -/
  | t : TwoLayerNode
  deriving DecidableEq

/-- Explicit `Fintype` instance for `TwoLayerNode`. -/
instance instFintypeTwoLayerNode : Fintype TwoLayerNode where
  elems := {.r, .v₀, .v₁, .t}
  complete u := by cases u <;> simp

/-- Arc type of the concrete two-layer width-two decision diagram witness for the $\ell_1$
constraint $x_0 + x_1 \le \tfrac{3}{2}$ on $[0, 2]^2$ partitioned into $\{[0, 1], [1, 2]\}$ in
each coordinate. -/
inductive TwoLayerArc : Type
  /-- Layer-`0` arc `r → v₀` with label `0`. -/
  | a₀L : TwoLayerArc
  /-- Layer-`0` arc `r → v₀` with label `1`. -/
  | a₀U : TwoLayerArc
  /-- Layer-`0` arc `r → v₁` with label `1`. -/
  | a₁L : TwoLayerArc
  /-- Layer-`0` arc `r → v₁` with label `2`. -/
  | a₁U : TwoLayerArc
  /-- Layer-`1` arc `v₀ → t` with label `0`. -/
  | b₀₀L : TwoLayerArc
  /-- Layer-`1` arc `v₀ → t` with label `1`. -/
  | b₀₀U : TwoLayerArc
  /-- Layer-`1` arc `v₀ → t` with label `1`. -/
  | b₀₁L : TwoLayerArc
  /-- Layer-`1` arc `v₀ → t` with label `2`. -/
  | b₀₁U : TwoLayerArc
  /-- Layer-`1` arc `v₁ → t` with label `0`. -/
  | b₁₀L : TwoLayerArc
  /-- Layer-`1` arc `v₁ → t` with label `1` (the `[1, 2]` branch from `v₁` is pruned since
  `1 + 1 > 3 / 2`). -/
  | b₁₀U : TwoLayerArc
  deriving DecidableEq

/-- Explicit `Fintype` instance for `TwoLayerArc`. -/
instance instFintypeTwoLayerArc : Fintype TwoLayerArc where
  elems := {.a₀L, .a₀U, .a₁L, .a₁U, .b₀₀L, .b₀₀U, .b₀₁L, .b₀₁U, .b₁₀L, .b₁₀U}
  complete a := by cases a <;> simp

/-- Concrete two-layer decision diagram of width `2` representing the relaxed DD for
$\{x \in [0, 2]^2 \mid \|x\|_1 \le \tfrac{3}{2}\}$ with sub-intervals $\{[0, 1], [1, 2]\}$ in
each coordinate. -/
noncomputable def twoLayerExampleDD : DecisionDiagram 2 where
  Node := TwoLayerNode
  Arc := TwoLayerArc
  nodeLayer
    | .r => 0
    | .v₀ => 1
    | .v₁ => 1
    | .t => 2
  arcLayer
    | .a₀L | .a₀U | .a₁L | .a₁U => 0
    | .b₀₀L | .b₀₀U | .b₀₁L | .b₀₁U | .b₁₀L | .b₁₀U => 1
  tail
    | .a₀L | .a₀U | .a₁L | .a₁U => .r
    | .b₀₀L | .b₀₀U | .b₀₁L | .b₀₁U => .v₀
    | .b₁₀L | .b₁₀U => .v₁
  head
    | .a₀L | .a₀U => .v₀
    | .a₁L | .a₁U => .v₁
    | .b₀₀L | .b₀₀U | .b₀₁L | .b₀₁U | .b₁₀L | .b₁₀U => .t
  label
    | .a₀L | .b₀₀L | .b₁₀L => 0
    | .a₀U | .a₁L | .b₀₀U | .b₀₁L | .b₁₀U => 1
    | .a₁U | .b₀₁U => 2
  root := .r
  terminal := .t
  root_layer := rfl
  terminal_layer := rfl
  tail_layer a := by cases a <;> rfl
  head_layer a := by cases a <;> rfl

/-- The concrete two-layer decision diagram `twoLayerExampleDD` has layer widths `1, 2, 1` and
diagram width `2`. -/
theorem twoLayerExampleDD_width : twoLayerExampleDD.width = 2 := by
  have hw0 : twoLayerExampleDD.nodeLayerSet 0 = {.r} := by
    ext u; rw [twoLayerExampleDD.mem_nodeLayerSet_iff]
    change twoLayerExampleDD.nodeLayer u = 0 ↔ u ∈ ({.r} : Finset TwoLayerNode)
    cases u <;> simp [twoLayerExampleDD]
  have hw1 : twoLayerExampleDD.nodeLayerSet 1 = {.v₀, .v₁} := by
    ext u; rw [twoLayerExampleDD.mem_nodeLayerSet_iff]
    change twoLayerExampleDD.nodeLayer u = 1 ↔ u ∈ ({.v₀, .v₁} : Finset TwoLayerNode)
    cases u <;> simp [twoLayerExampleDD]
  have hw2 : twoLayerExampleDD.nodeLayerSet 2 = {.t} := by
    ext u; rw [twoLayerExampleDD.mem_nodeLayerSet_iff]
    change twoLayerExampleDD.nodeLayer u = 2 ↔ u ∈ ({.t} : Finset TwoLayerNode)
    cases u <;> simp [twoLayerExampleDD]
  apply le_antisymm
  · rw [twoLayerExampleDD.width_le_iff]
    intro i
    fin_cases i
    · change (twoLayerExampleDD.nodeLayerSet 0).card ≤ 2; rw [hw0]; decide
    · change (twoLayerExampleDD.nodeLayerSet 1).card ≤ 2; rw [hw1]; decide
    · change (twoLayerExampleDD.nodeLayerSet 2).card ≤ 2; rw [hw2]; decide
  · calc 2 = twoLayerExampleDD.layerWidth 1 := by rw [DecisionDiagram.layerWidth, hw1]; decide
      _ ≤ twoLayerExampleDD.width := twoLayerExampleDD.layerWidth_le_width 1

/-- Exact characterization of the solution set `twoLayerExampleDD.solSet`: it consists of the
eight integer grid points in `{0, 1, 2}²` except the pruned corner `(2, 2)`. -/
theorem mem_twoLayerExampleDD_solSet_iff (x : Fin 2 → ℝ) :
    x ∈ twoLayerExampleDD.solSet Nat.zero_lt_two ↔
      (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) ∧
      (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2) ∧
      ¬(x 0 = 2 ∧ x 1 = 2) := by
  constructor
  · rintro ⟨p, rfl⟩
    have h0 := p.arcLayer_eq 0
    have h1 := p.arcLayer_eq 1
    have hconn := p.head_eq_tail ⟨0, Nat.zero_lt_one⟩
    dsimp [RTPath.point]
    rcases hp0 : p.arc 0 <;> rcases hp1 : p.arc 1 <;>
      simp_all [twoLayerExampleDD]
  · rintro ⟨hx0, hx1, hnot22⟩
    have mkMem :
        ∀ (a0 a1 : TwoLayerArc),
          twoLayerExampleDD.arcLayer a0 = 0 →
          twoLayerExampleDD.arcLayer a1 = 1 →
          twoLayerExampleDD.tail a0 = .r →
          twoLayerExampleDD.head a0 = twoLayerExampleDD.tail a1 →
          twoLayerExampleDD.head a1 = .t →
          twoLayerExampleDD.label a0 = x 0 →
          twoLayerExampleDD.label a1 = x 1 →
          x ∈ twoLayerExampleDD.solSet Nat.zero_lt_two := by
      intro a0 a1 hl0 hl1 ht0 hc hh1 hx0' hx1'
      refine ⟨{
        arc := ![a0, a1]
        arcLayer_eq := fun k ↦ by fin_cases k <;> assumption
        tail_zero := ht0
        head_eq_tail := fun k ↦ by fin_cases k; exact hc
        head_last := hh1
      }, ?_⟩
      ext k
      fin_cases k
      · exact hx0'
      · exact hx1'
    rcases hx0 with h0 | h0 | h0 <;> rcases hx1 with h1 | h1 | h1
    · exact mkMem .a₀L .b₀₀L rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₀L .b₀₀U rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₀L .b₀₁U rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₀U .b₀₀L rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₀U .b₀₀U rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₀U .b₀₁U rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₁U .b₁₀L rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact mkMem .a₁U .b₁₀U rfl rfl rfl rfl rfl
        (by simp [twoLayerExampleDD, h0]) (by simp [twoLayerExampleDD, h1])
    · exact False.elim (hnot22 ⟨h0, h1⟩)

/-- The convex hull of `twoLayerExampleDD.solSet` is the exact pentagonal polytope
$\{x \in [0, 2]^2 \mid x_0 + x_1 \le 3\}$, strictly tighter than $[0, 2]^2$ and containing the
true norm-bounded feasible set $\{x \in [0, 2]^2 \mid x_0 + x_1 \le \tfrac{3}{2}\}$. -/
theorem convexHull_twoLayerExampleDD_solSet :
    convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) =
      { x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 + x 1 ≤ 3 } := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro x hx
      rw [mem_twoLayerExampleDD_solSet_iff] at hx
      rcases hx with ⟨h0 | h0 | h0, h1 | h1 | h1, hnot⟩
      all_goals
        first
        | exact False.elim (hnot ⟨h0, h1⟩)
        | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hx0', hx1, hx1', hxy⟩
      rcases hy with ⟨hy0, hy0', hy1, hy1', hyx⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, ?_, by nlinarith, ?_, ?_⟩
      · calc a * x 0 + b * y 0 ≤ a * 2 + b * 2 := by nlinarith
          _ = (a + b) * 2 := by ring
          _ = 2 := by rw [hab]; ring
      · calc a * x 1 + b * y 1 ≤ a * 2 + b * 2 := by nlinarith
          _ = (a + b) * 2 := by ring
          _ = 2 := by rw [hab]; ring
      · calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
            = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
          _ ≤ a * 3 + b * 3 := by nlinarith
          _ = (a + b) * 3 := by ring
          _ = 3 := by rw [hab]; ring
  · have hrect1 : boxSet ![0, 0] ![1, 2] ⊆
        convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
      have hlu : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ (![1, 2] : Fin 2 → ℝ) i := by
        intro i; fin_cases i <;> norm_num
      rw [← convexHull_boxCorners_eq_boxSet hlu]
      refine convexHull_mono ?_
      rintro z ⟨b, hb⟩
      rw [mem_twoLayerExampleDD_solSet_iff]
      have hz0 := hb 0
      have hz1 := hb 1
      rcases hb0 : b 0 with _ | _ <;> rcases hb1 : b 1 with _ | _ <;> simp_all
    have hrect2 : boxSet ![0, 0] ![2, 1] ⊆
        convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
      have hlu : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ (![2, 1] : Fin 2 → ℝ) i := by
        intro i; fin_cases i <;> norm_num
      rw [← convexHull_boxCorners_eq_boxSet hlu]
      refine convexHull_mono ?_
      rintro z ⟨b, hb⟩
      rw [mem_twoLayerExampleDD_solSet_iff]
      have hz0 := hb 0
      have hz1 := hb 1
      rcases hb0 : b 0 with _ | _ <;> rcases hb1 : b 1 with _ | _ <;> simp_all
    intro x hx
    rcases hx with ⟨hx0, hx0', hx1, hx1', hsum⟩
    by_cases h0le1 : x 0 ≤ 1
    · apply hrect1
      intro i; fin_cases i <;> simp [hx0, h0le1, hx1, hx1']
    · by_cases h1le1 : x 1 ≤ 1
      · apply hrect2
        intro i; fin_cases i <;> simp [hx0, hx0', hx1, h1le1]
      · push Not at h0le1 h1le1
        have hp12 : (![1, 2] : Fin 2 → ℝ) ∈
            convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
          apply subset_convexHull ℝ
          rw [mem_twoLayerExampleDD_solSet_iff]
          simp
        have hp21 : (![2, 1] : Fin 2 → ℝ) ∈
            convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
          apply subset_convexHull ℝ
          rw [mem_twoLayerExampleDD_solSet_iff]
          simp
        have hp11 : (![1, 1] : Fin 2 → ℝ) ∈
            convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
          apply subset_convexHull ℝ
          rw [mem_twoLayerExampleDD_solSet_iff]
          simp
        let a : ℝ := x 1 - 1
        let b : ℝ := x 0 - 1
        let c : ℝ := 3 - x 0 - x 1
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hb : 0 ≤ b := by dsimp [b]; linarith
        have hc : 0 ≤ c := by dsimp [c]; linarith
        have habc : a + b + c = 1 := by dsimp [a, b, c]; ring
        have hcomb :
            x = a • (![1, 2] : Fin 2 → ℝ) + b • (![2, 1] : Fin 2 → ℝ) +
              c • (![1, 1] : Fin 2 → ℝ) := by
          ext i
          fin_cases i <;> simp [a, b, c] <;> ring
        rw [hcomb]
        by_cases hab0 : a + b = 0
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          have hc1 : c = 1 := by linarith
          simp [ha0, hb0, hc1, hp11]
        · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
          let q : Fin 2 → ℝ :=
            (a / (a + b)) • (![1, 2] : Fin 2 → ℝ) + (b / (a + b)) • (![2, 1] : Fin 2 → ℝ)
          have hq : q ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
            refine convex_convexHull ℝ _ hp12 hp21
              (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) ?_
            rw [← add_div, div_self hab0]
          have hrew_q :
              (a + b) • q + c • (![1, 1] : Fin 2 → ℝ) =
                a • (![1, 2] : Fin 2 → ℝ) + b • (![2, 1] : Fin 2 → ℝ) +
                  c • (![1, 1] : Fin 2 → ℝ) := by
            dsimp [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab0,
              mul_div_cancel₀ _ hab0]
          rw [← hrew_q]
          exact convex_convexHull ℝ _ hq hp11 hab_pos.le hc habc

end ConcreteWitness

end Papers.arxiv_2505_03899
