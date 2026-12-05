module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.CompositeDistance
public import TauCeti.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Section 2: Modified Dijkstra Cycle-Detection Algorithm and Inner Loop Invariants

This module formalizes Section 2.1 and the inner-loop correctness
analysis of Section 2.2 (`\label{subsec:correctness}`, Definition 2 and Lemma 1 `\label{lem:inner}`)
of H. Shakeri, T. Amtoft, B. Moradi-Jamei, N. Albin, and P. Poggi-Corradini, *A Fast Algorithm for
Finding Minimum Weight Cycles in Mining Cyclic Graph Topologies* (`arXiv:2512.01049v1`).

## Main declarations

- `LcaCycleData`, `LcaCycleData.detectedCycle`, `LcaCycleData.detectedCycle_length_eq` (Line 21),
  `LcaCycleData.distToCycle_detectedCycle_eq` (Eq. 5),
  `LcaCycleData.compositeDistToCycle_detectedCycle_eq` (Eq. 6).
- `SimpleCycle.weightedDist_add_weightedDist_add_le_length_of_nonneg`,
  `SimpleCycle.weightedDist_add_weightedDist_add_le_length`,
  `LcaCycleData.detectedCycle_length_le_of_mem_edges_of_nonneg`,
  `LcaCycleData.detectedCycle_length_le_of_mem_edges`,
  `SimpleCycle.exists_neighbor_in_Q_ne_pred`.
- `IsQPath` (Definition 2), `exists_isQPath_prefix_of_not_mem`.
- `InnerState`, `InnerLoopInvariant`, `lem_inner_base`, `IsInnerLoopStep`,
  `IsInnerLoopStep.Q_ssubset`, `IsInnerLoopStep.ncard_Q_lt`,
  `IsInnerLoopStep.delta_y_eq_weightedDist_of_nonneg`,
  `IsInnerLoopStep.delta_y_eq_weightedDist`, `lem_inner_step_of_nonneg`, `lem_inner_step`,
  `InnerLoopReachable.ncard_Q_le`, `lem_inner_of_nonneg`, `lem_inner`
  (Lemma 1, Invariants (7)–(13)).
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### LCA Fundamental Cycle Construction and Equations (5)–(6) -/

/-- Lowest Common Ancestor (LCA) cycle-detection configuration in Algorithm 1 (Lines 20–23):
given a root $x$, two vertices $y, z \in Q$ connected by a non-tree edge `adjYZ : G.Adj y z`, and
their lowest common ancestor $p = \mathrm{LCA}_{\mathrm{pred}^*}(y, z)$ in the shortest-path tree
rooted at $x$, `pathPY : G.Walk p y` and `pathPZ : G.Walk p z` are the simple tree paths from $p$
to $y$ and $z$ meeting only at $p$, neither of which contains the closing edge $(y, z)$. -/
structure LcaCycleData (G : SimpleGraph V) (p y z : V) where
  /-- Tree path from the LCA $p$ to $y$. -/
  pathPY : G.Walk p y
  /-- Tree path from the LCA $p$ to $z$. -/
  pathPZ : G.Walk p z
  /-- Closing edge $(y, z)$ in $G$. -/
  adjYZ : G.Adj y z
  /-- `pathPY` is a simple path. -/
  isPathPY : pathPY.IsPath
  /-- `pathPZ` is a simple path. -/
  isPathPZ : pathPZ.IsPath
  /-- The tree paths from $p$ to $y$ and from $p$ to $z$ intersect only at the LCA $p$. -/
  inter_eq_lca : ∀ v ∈ pathPY.support, v ∈ pathPZ.support → v = p
  /-- The closing edge $s(y, z)$ does not lie on `pathPY`. -/
  notMem_edges_pathPY : s(y, z) ∉ pathPY.edges
  /-- The closing edge $s(y, z)$ does not lie on `pathPZ`. -/
  notMem_edges_pathPZ : s(y, z) ∉ pathPZ.edges

/-- In an LCA cycle-detection configuration, the tree walk `D.pathPZ.reverse.append D.pathPY` from
$z$ to $y$ through the LCA $p$ is a simple path. -/
theorem LcaCycleData.isPath_treeWalk {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) :
    (D.pathPZ.reverse.append D.pathPY).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse]
  refine List.nodup_append'.mpr
    ⟨List.nodup_reverse.mpr D.isPathPZ.support_nodup, D.isPathPY.support_nodup.tail, ?_⟩
  intro v hvZ hvY
  rw [List.mem_reverse] at hvZ
  have hvp : v = p := D.inter_eq_lca v (List.mem_of_mem_tail hvY) hvZ
  subst hvp
  exact D.isPathPY.start_notMem_tail_support hvY

/-- In an LCA cycle-detection configuration, the closed walk
`Walk.cons D.adjYZ (D.pathPZ.reverse.append D.pathPY)` is a simple cycle. -/
theorem LcaCycleData.isCycle_closedWalk {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) :
    (Walk.cons D.adjYZ (D.pathPZ.reverse.append D.pathPY)).IsCycle := by
  have hnot : s(y, z) ∉ (D.pathPZ.reverse.append D.pathPY).edges := by
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    rintro (hZ | hY)
    · exact D.notMem_edges_pathPZ hZ
    · exact D.notMem_edges_pathPY hY
  exact Path.cons_isCycle ⟨D.pathPZ.reverse.append D.pathPY, D.isPath_treeWalk⟩ D.adjYZ hnot

/-- The fundamental simple cycle $c \in \mathscr{C}$ detected by Algorithm 1 (Lines 20–21) via
non-tree edge $(y, z)$ and LCA $p$. -/
def LcaCycleData.detectedCycle {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) : SimpleCycle G :=
  SimpleGraph.SimpleCycle.ofWalk
    (Walk.cons D.adjYZ (D.pathPZ.reverse.append D.pathPY)) D.isCycle_closedWalk

/-- The vertex set of `D.detectedCycle` is the union of the supports of the two tree branches
`D.pathPY` and `D.pathPZ`. -/
theorem LcaCycleData.mem_detectedCycle_vertices_iff {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) (v : V) :
    v ∈ cycleVertices D.detectedCycle ↔ v ∈ D.pathPY.support ∨ v ∈ D.pathPZ.support := by
  rw [LcaCycleData.detectedCycle, mem_cycleVertices_ofWalk_iff]
  simp only [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
    Walk.support_reverse, List.mem_reverse]
  constructor
  · rintro (rfl | hvZ | hvY)
    · exact Or.inl D.pathPY.end_mem_support
    · exact Or.inr hvZ
    · exact Or.inl hvY
  · rintro (hvY | hvZ)
    · exact Or.inr (Or.inr hvY)
    · exact Or.inr (Or.inl hvZ)

/-- The LCA $p$ belongs to the vertex set of `D.detectedCycle`. -/
theorem LcaCycleData.lca_mem_detectedCycle_vertices {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) : p ∈ cycleVertices D.detectedCycle :=
  (D.mem_detectedCycle_vertices_iff p).mpr (Or.inl D.pathPY.start_mem_support)

/-- Both endpoints $y$ and $z$ of the closing edge belong to `cycleVertices D.detectedCycle`. -/
theorem LcaCycleData.endpoints_mem_detectedCycle_vertices {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) :
    y ∈ cycleVertices D.detectedCycle ∧ z ∈ cycleVertices D.detectedCycle :=
  ⟨(D.mem_detectedCycle_vertices_iff y).mpr (Or.inl D.pathPY.end_mem_support),
   (D.mem_detectedCycle_vertices_iff z).mpr (Or.inr D.pathPZ.end_mem_support)⟩

/-- The raw weight of `D.detectedCycle` equals the sum of the two tree-branch weights plus
$w(y, z)$. -/
theorem LcaCycleData.detectedCycle_length_raw {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ} (hw_symm : ∀ a b, w a b = w b a) :
    cycleLength w D.detectedCycle = D.pathPY.weight w + D.pathPZ.weight w + w y z := by
  rw [LcaCycleData.detectedCycle, cycleLength_ofWalk hw_symm]
  simp only [Walk.weight_cons, Walk.weight_append, Walk.weight_reverse hw_symm]
  ring

/-- **Algorithm 1, Line 21**: when $\delta(y) = \delta(p) +
\ell(p \leadsto y)$ and $\delta(z) = \delta(p) + \ell(p \leadsto z)$ along the shortest-path tree
branches from the LCA $p$, the detected cycle $c$ has length
$\ell(c) = \delta(y) + \delta(z) + w(y, z) - 2\delta(p)$. -/
theorem LcaCycleData.detectedCycle_length_eq {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ} (hw_symm : ∀ a b, w a b = w b a)
    {δ : V → ℝ} (hδy : δ y = δ p + D.pathPY.weight w)
    (hδz : δ z = δ p + D.pathPZ.weight w) :
    cycleLength w D.detectedCycle = δ y + δ z + w y z - 2 * δ p := by
  rw [D.detectedCycle_length_raw hw_symm, hδy, hδz]
  ring

/-- If a walk `p : G.Walk u v` visits a vertex `x ∈ p.support`, then `p` splits at `x` into a
walk from `u` to `x` and a walk from `x` to `v` whose weights sum to `p.weight w`. -/
private lemma exists_split_walk_at_vertex {G : SimpleGraph V} (w : V → V → ℝ)
    {u v x : V} (p : G.Walk u v) (hx : x ∈ p.support) :
    ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v),
      p.weight w = p₁.weight w + p₂.weight w := by
  classical
  refine ⟨p.takeUntil x hx, p.dropUntil x hx, ?_⟩
  have h := congrArg (Walk.weight w) (p.take_spec hx).symm
  rwa [Walk.weight_append] at h

/-- **Shortest-path tree LCA minimality (Section 2.1, proof of Equation (5))**: if $w$ has
nonnegative edge weights and the tree branches $p \leadsto y$ and $p \leadsto z$ of
`D : LcaCycleData G p y z` realize $d(x, y) = d(x, p) + \ell(p \leadsto y)$ and
$d(x, z) = d(x, p) + \ell(p \leadsto z)$, then $d(x, p) \le d(x, u)$ for every vertex
$u \in \mathrm{vertices}(D.\mathrm{detectedCycle})$. -/
theorem LcaCycleData.weightedDist_lca_le_of_mem_detectedCycle_vertices {G : SimpleGraph V}
    {p y z : V} (D : LcaCycleData G p y z) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (x : V)
    (hdy : G.weightedDist w x y = G.weightedDist w x p + D.pathPY.weight w)
    (hdz : G.weightedDist w x z = G.weightedDist w x p + D.pathPZ.weight w)
    {u : V} (hu : u ∈ cycleVertices D.detectedCycle) :
    G.weightedDist w x p ≤ G.weightedDist w x u := by
  by_cases hxp : G.Reachable x p
  · rcases (D.mem_detectedCycle_vertices_iff u).mp hu with huY | huZ
    · obtain ⟨q₁, q₂, hq⟩ := exists_split_walk_at_vertex w D.pathPY huY
      have htri := (hxp.trans ⟨q₁⟩).weightedDist_triangle ⟨q₂⟩ hw
      have hle2 := G.weightedDist_le_weight hw q₂
      have hnn1 := q₁.weight_nonneg hw
      linarith
    · obtain ⟨q₁, q₂, hq⟩ := exists_split_walk_at_vertex w D.pathPZ huZ
      have htri := (hxp.trans ⟨q₁⟩).weightedDist_triangle ⟨q₂⟩ hw
      have hle2 := G.weightedDist_le_weight hw q₂
      have hnn1 := q₁.weight_nonneg hw
      linarith
  · have hemp : {r : ℝ | ∃ q : G.Walk x p, q.weight w = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, _⟩
      exact hxp ⟨q⟩
    rw [SimpleGraph.weightedDist_def, hemp, Real.sInf_empty]
    exact G.weightedDist_nonneg hw x u

/-- **Equation (5) (`\label{eq:dist_to_cycle}` / Algorithm 1, Line 22)**: under nonnegative edge
weights, when the tree branches $p \leadsto y$ and $p \leadsto z$ realize
$d(x, y) = d(x, p) + \ell(p \leadsto y)$ and $d(x, z) = d(x, p) + \ell(p \leadsto z)$, the LCA $p$
minimizes $d(x, \cdot)$ along the detected cycle $c$, so $d(x, c) = \delta(p) = d(x, p)$. -/
theorem LcaCycleData.distToCycle_detectedCycle_eq {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (x : V) {δ : V → ℝ}
    (hδp : δ p = G.weightedDist w x p)
    (hdy : G.weightedDist w x y = G.weightedDist w x p + D.pathPY.weight w)
    (hdz : G.weightedDist w x z = G.weightedDist w x p + D.pathPZ.weight w) :
    distToCycle G w x D.detectedCycle = δ p := by
  rw [hδp]
  refine le_antisymm ?_ ?_
  · exact distToCycle_le_of_mem w x D.detectedCycle D.lca_mem_detectedCycle_vertices
  · exact (le_distToCycle_iff w x D.detectedCycle).mpr fun _ hu ↦
      D.weightedDist_lca_le_of_mem_detectedCycle_vertices hw x hdy hdz hu

/-- **Equation (6) (`\label{eq:composite_explicit}` / Algorithm 1, Line 23)**: the composite
distance from root $x$ to the detected cycle $c$ satisfies
$d^+(x, c) = d(x, c) + \ell(c) = \delta(p) + [\delta(y) + \delta(z) + w(y, z) - 2\delta(p)]
= \delta(y) + \delta(z) + w(y, z) - \delta(p)$. -/
theorem LcaCycleData.compositeDistToCycle_detectedCycle_eq {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (hw_symm : ∀ a b, w a b = w b a)
    (x : V) {δ : V → ℝ} (hδp : δ p = G.weightedDist w x p)
    (hδy_dist : δ y = G.weightedDist w x y) (hδz_dist : δ z = G.weightedDist w x z)
    (hδy : δ y = δ p + D.pathPY.weight w) (hδz : δ z = δ p + D.pathPZ.weight w) :
    compositeDistToCycle G w x D.detectedCycle = δ y + δ z + w y z - δ p := by
  have hdy : G.weightedDist w x y = G.weightedDist w x p + D.pathPY.weight w := by linarith
  have hdz : G.weightedDist w x z = G.weightedDist w x p + D.pathPZ.weight w := by linarith
  rw [compositeDistToCycle_def, D.distToCycle_detectedCycle_eq hw x hδp hdy hdz,
    D.detectedCycle_length_eq hw_symm hδy hδz]
  ring

/-! ### Cycle Edge-Removal Lower Bound (Proof of Lemma 1, Invariant (12), lines 315–317) -/

/-- Any walk `p : G.Walk u v` containing an undirected edge `s(y, z) ∈ p.edges` decomposes at
that edge into a prefix `p₁ : G.Walk u a` and a suffix `p₂ : G.Walk b v` with
`{a, b} = {y, z}`, `p.weight w = p₁.weight w + w y z + p₂.weight w`, and every vertex of
`p.support` lying in `p₁.support ∪ p₂.support`. -/
private lemma exists_split_walk_of_mem_edges {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ a b, w a b = w b a) {u v y z : V} (p : G.Walk u v)
    (he : s(y, z) ∈ p.edges) :
    ∃ (a b : V) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      ((a = y ∧ b = z) ∨ (a = z ∧ b = y)) ∧
      p.weight w = p₁.weight w + w y z + p₂.weight w ∧
      (∀ x ∈ p.support, x ∈ p₁.support ∨ x ∈ p₂.support) := by
  induction p with
  | nil => simp at he
  | @cons u u' v hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with hhead | htail
    · rw [Sym2.eq_iff] at hhead
      refine ⟨u, u', Walk.nil, q, ?_, ?_, ?_⟩
      · rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rw [Walk.weight_cons, Walk.weight_nil, zero_add]
        rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hw_symm]
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl (Walk.start_mem_support _)
        · exact Or.inr hx
    · obtain ⟨a, b, q₁, q₂, hab, hwt, hsup⟩ := ih htail
      refine ⟨a, b, Walk.cons hadj q₁, q₂, hab, ?_, ?_⟩
      · rw [Walk.weight_cons, Walk.weight_cons, hwt]
        ring
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl (Or.inl rfl)
        · rcases hsup x hx with hx₁ | hx₂
          · exact Or.inl (Or.inr hx₁)
          · exact Or.inr hx₂

/-- **Cycle Edge-Removal Inequality (Proof of Lemma 1, Invariant `\label{eq:gammaC}`, line 316)**:
if a simple cycle $C \in \mathscr{C}$ passes through vertex $x \in \mathrm{vertices}(C)$ and
contains the edge $s(y, z) \in C.\mathrm{edges}$, then the path connecting $y$ and $z$ within
$C$ (excluding the edge $(y, z)$) passes through $x$ and therefore has length at least
$d(x, y) + d(x, z)$, yielding $\ell(C) \ge d(x, y) + d(x, z) + w(y, z)$. -/
theorem SimpleCycle.weightedDist_add_weightedDist_add_le_length_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) (C : SimpleCycle G)
    {x y z : V} (hx : x ∈ cycleVertices C) (he : s(y, z) ∈ C.edges) :
    G.weightedDist w x y + G.weightedDist w x z + w y z ≤ cycleLength w C := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
  rw [mem_cycleVertices_ofWalk_iff] at hx
  rw [cycleLength_ofWalk hw_symm]
  obtain ⟨a, b, p₁, p₂, hab, hwt, hsup⟩ :=
    exists_split_walk_of_mem_edges hw_symm c he
  have h_ab : G.weightedDist w x a + G.weightedDist w x b ≤ p₁.weight w + p₂.weight w := by
    rcases hsup x hx with hx₁ | hx₂
    · obtain ⟨q₁, q₂, hq⟩ := exists_split_walk_at_vertex w p₁ hx₁
      have h1 : G.weightedDist w x a ≤ q₂.weight w :=
        G.weightedDist_le_weight hw_nn q₂
      have h2 : G.weightedDist w x b ≤ (p₂.append q₁).reverse.weight w :=
        G.weightedDist_le_weight hw_nn (p₂.append q₁).reverse
      rw [Walk.weight_reverse hw_symm, Walk.weight_append] at h2
      linarith
    · obtain ⟨q₁, q₂, hq⟩ := exists_split_walk_at_vertex w p₂ hx₂
      have h1 : G.weightedDist w x a ≤ (q₂.append p₁).weight w :=
        G.weightedDist_le_weight hw_nn (q₂.append p₁)
      have h2 : G.weightedDist w x b ≤ q₁.reverse.weight w :=
        G.weightedDist_le_weight hw_nn q₁.reverse
      rw [Walk.weight_append] at h1
      rw [Walk.weight_reverse hw_symm] at h2
      linarith
  rw [hwt]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith
  · linarith

/-- **Cycle Edge-Removal Inequality (Proof of Lemma 1, Invariant `\label{eq:gammaC}`, line 316)**:
positive symmetric edge-weight specialization of
`SimpleCycle.weightedDist_add_weightedDist_add_le_length_of_nonneg`. -/
theorem SimpleCycle.weightedDist_add_weightedDist_add_le_length {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (C : SimpleCycle G)
    {x y z : V} (hx : x ∈ cycleVertices C) (he : s(y, z) ∈ C.edges) :
    G.weightedDist w x y + G.weightedDist w x z + w y z ≤ cycleLength w C :=
  SimpleCycle.weightedDist_add_weightedDist_add_le_length_of_nonneg
    (fun _ _ h ↦ hw.nonneg h) hw.symm C hx he

/-- **Proof of Lemma 1, Invariant (12) (`\label{eq:gammaC}`, lines 315–317)**: under nonnegative
symmetric edge weights, when the fundamental cycle $C' = D.\mathrm{detectedCycle}$ is detected via
edge $(y, z)$ with $\delta(y) = d(x, y)$, $\delta(z) = d(x, z)$, and $\delta(p) = d(x, p) \ge 0$,
every simple cycle $C$ passing through $x$ and containing edge $(y, z)$ satisfies
$\ell(C') \le \ell(C)$. -/
theorem LcaCycleData.detectedCycle_length_le_of_mem_edges_of_nonneg {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ}
    (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (hw_symm : ∀ a b, w a b = w b a)
    (x : V) {δ : V → ℝ} (hδp_nonneg : 0 ≤ δ p)
    (hδy_dist : δ y = G.weightedDist w x y) (hδz_dist : δ z = G.weightedDist w x z)
    (hδy : δ y = δ p + D.pathPY.weight w) (hδz : δ z = δ p + D.pathPZ.weight w)
    {C : SimpleCycle G} (hx : x ∈ cycleVertices C) (he : s(y, z) ∈ C.edges) :
    cycleLength w D.detectedCycle ≤ cycleLength w C := by
  have h1 := D.detectedCycle_length_eq hw_symm hδy hδz
  have h2 := SimpleCycle.weightedDist_add_weightedDist_add_le_length_of_nonneg
    hw_nn hw_symm C hx he
  linarith

/-- **Proof of Lemma 1, Invariant (12) (`\label{eq:gammaC}`, lines 315–317)**: positive symmetric
edge-weight specialization of `LcaCycleData.detectedCycle_length_le_of_mem_edges_of_nonneg`. -/
theorem LcaCycleData.detectedCycle_length_le_of_mem_edges {G : SimpleGraph V} {p y z : V}
    (D : LcaCycleData G p y z) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (x : V) {δ : V → ℝ} (hδp_nonneg : 0 ≤ δ p)
    (hδy_dist : δ y = G.weightedDist w x y) (hδz_dist : δ z = G.weightedDist w x z)
    (hδy : δ y = δ p + D.pathPY.weight w) (hδz : δ z = δ p + D.pathPZ.weight w)
    {C : SimpleCycle G} (hx : x ∈ cycleVertices C) (he : s(y, z) ∈ C.edges) :
    cycleLength w D.detectedCycle ≤ cycleLength w C :=
  D.detectedCycle_length_le_of_mem_edges_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm x
    hδp_nonneg hδy_dist hδz_dist hδy hδz hx he

/-- **Proof of Lemma 1, Invariant (12) (`\label{eq:gammaC}`, lines 312–314)**: if a simple cycle
$C$ has $\mathrm{vertices}(C) \subseteq Q \cup \{y\}$ and $y \in \mathrm{vertices}(C)$, then for
any choice of predecessor `pred_y : V`, $y$ has a neighbor $z \in Q$ on $C$ such that
$z \neq \mathrm{pred}(y)$, $G.\mathrm{Adj}\ y\ z$, and $s(y, z) \in C.\mathrm{edges}$. -/
theorem SimpleCycle.exists_neighbor_in_Q_ne_pred {G : SimpleGraph V} (C : SimpleCycle G)
    {Q : Set V} {y : V} (hC_sub : cycleVertices C ⊆ insert y Q) (hy : y ∈ cycleVertices C)
    (pred_y : V) :
    ∃ z ∈ Q, z ≠ pred_y ∧ G.Adj y z ∧ s(y, z) ∈ C.edges := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [mem_cycleVertices_ofWalk_iff] at hy
  have hcard : (c.toSubgraph.neighborSet y).ncard = 2 :=
    hc.ncard_neighborSet_toSubgraph_eq_two hy
  obtain ⟨z₁, z₂, hne, hset⟩ := Set.ncard_eq_two.mp hcard
  have hmem₁ : z₁ ∈ c.toSubgraph.neighborSet y := by
    rw [hset]; exact Set.mem_insert z₁ {z₂}
  have hmem₂ : z₂ ∈ c.toSubgraph.neighborSet y := by
    rw [hset]; exact Set.mem_insert_of_mem z₁ (Set.mem_singleton z₂)
  rw [Subgraph.mem_neighborSet] at hmem₁ hmem₂
  have hadj₁ : G.Adj y z₁ := c.toSubgraph.adj_sub hmem₁
  have hadj₂ : G.Adj y z₂ := c.toSubgraph.adj_sub hmem₂
  have hedge₁ : s(y, z₁) ∈ (SimpleGraph.SimpleCycle.ofWalk c hc).edges :=
    (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr
      (c.adj_toSubgraph_iff_mem_edges.mp hmem₁)
  have hedge₂ : s(y, z₂) ∈ (SimpleGraph.SimpleCycle.ofWalk c hc).edges :=
    (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr
      (c.adj_toSubgraph_iff_mem_edges.mp hmem₂)
  have hv₁ : z₁ ∈ cycleVertices (SimpleGraph.SimpleCycle.ofWalk c hc) :=
    (mem_cycleVertices_ofWalk_iff c hc z₁).mpr
      (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hmem₁.symm))
  have hv₂ : z₂ ∈ cycleVertices (SimpleGraph.SimpleCycle.ofWalk c hc) :=
    (mem_cycleVertices_ofWalk_iff c hc z₂).mpr
      (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hmem₂.symm))
  have hz₁Q : z₁ ∈ Q := by
    rcases hC_sub hv₁ with rfl | hQ
    · exact absurd rfl hadj₁.ne
    · exact hQ
  have hz₂Q : z₂ ∈ Q := by
    rcases hC_sub hv₂ with rfl | hQ
    · exact absurd rfl hadj₂.ne
    · exact hQ
  by_cases h1 : z₁ = pred_y
  · subst h1
    exact ⟨z₂, hz₂Q, hne.symm, hadj₂, hedge₂⟩
  · exact ⟨z₁, hz₁Q, h1, hadj₁, hedge₁⟩

/-! ### Definition 2: $Q$-paths and First-Exit Prefix Splitting -/

/-- **Definition 2 ($Q$-path)** (Section 2.2, p. 5): given a vertex set $Q \subseteq V$, a
$Q$-path is a simple path $v_0, v_1, \dots, v_n$ such that $v_i \in Q$ for all
$i \in \{0, \dots, n - 1\}$ (while the endpoint $v_n$ may or may not belong to $Q$). -/
def IsQPath {G : SimpleGraph V} (Q : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ z ∈ p.support.dropLast, z ∈ Q

lemma isQPath_def {G : SimpleGraph V} (Q : Set V) {u v : V} (p : G.Walk u v) :
    IsQPath Q p = (p.IsPath ∧ ∀ z ∈ p.support.dropLast, z ∈ Q) := rfl

lemma isQPath_iff {G : SimpleGraph V} (Q : Set V) {u v : V} (p : G.Walk u v) :
    IsQPath Q p ↔ p.IsPath ∧ ∀ z ∈ p.support.dropLast, z ∈ Q := Iff.rfl

/-- The trivial length-0 walk `Walk.nil` at any vertex $x$ is a $Q$-path for every
$Q \subseteq V$. -/
@[simp]
theorem isQPath_nil {G : SimpleGraph V} (Q : Set V) (x : V) :
    IsQPath Q (Walk.nil : G.Walk x x) :=
  ⟨Walk.IsPath.nil, by simp⟩

/-- Any $Q$-path is a simple path. -/
theorem IsQPath.isPath {G : SimpleGraph V} {Q : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsQPath Q p) : p.IsPath :=
  hp.1

/-- Monotonicity of $Q$-paths in the vertex set $Q$. -/
theorem IsQPath.mono {G : SimpleGraph V} {Q Q' : Set V} (hsub : Q ⊆ Q')
    {u v : V} {p : G.Walk u v} (hp : IsQPath Q p) : IsQPath Q' p :=
  ⟨hp.1, fun z hz ↦ hsub (hp.2 z hz)⟩

/-- When $Q = \emptyset$, the only $\emptyset$-path starting at $x$ is the trivial 0-step walk at
$x$ (Base Case of Lemma 1, line 304: "the only $Q$-path is $x$ itself"). -/
theorem isQPath_empty_iff {G : SimpleGraph V} {x v : V} (p : G.Walk x v) :
    IsQPath (∅ : Set V) p ↔ p.Nil := by
  constructor
  · rintro ⟨_, hdrop⟩
    cases p with
    | nil => exact Walk.Nil.nil
    | cons hadj q =>
      exfalso
      have hmem : x ∈ (Walk.cons hadj q).support.dropLast := by
        rw [Walk.support_cons]
        have hne : q.support ≠ [] := Walk.support_ne_nil q
        rw [List.dropLast_cons_of_ne_nil hne]
        exact List.mem_cons_self
      exact hdrop x hmem
  · intro hnil
    cases hnil
    exact isQPath_nil ∅ x

/-- If `p : G.Walk x u` is a $Q$-path whose endpoint $u$ also lies in $Q$, then every vertex
visited by `p` belongs to $Q$. -/
theorem IsQPath.support_subset_of_end_mem {G : SimpleGraph V} {Q : Set V} {x u : V}
    {p : G.Walk x u} (hp : IsQPath Q p) (hu : u ∈ Q) :
    ∀ z ∈ p.support, z ∈ Q := by
  intro z hz
  rw [← p.dropLast_support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp.2 z hz
  · exact hu

/-- Extending a $Q$-path `p : G.Walk x u` whose endpoint $u$ lies in $Q$ by an edge
`hadj : G.Adj u v` to a vertex $v \notin Q$ yields a $Q$-path from $x$ to $v$. -/
theorem IsQPath.concat_of_not_mem {G : SimpleGraph V} {Q : Set V} {x u v : V}
    {p : G.Walk x u} (hp : IsQPath Q p) (hu : u ∈ Q) (hv : v ∉ Q) (hadj : G.Adj u v) :
    IsQPath Q (p.concat hadj) := by
  have hnot_sup : v ∉ p.support := fun hmem ↦ hv (hp.support_subset_of_end_mem hu v hmem)
  refine ⟨hp.1.concat hnot_sup hadj, ?_⟩
  intro z hz
  rw [Walk.support_concat, List.dropLast_concat] at hz
  exact hp.support_subset_of_end_mem hu z hz

/-- Any non-trivial $Q$-path `p : G.Walk x v` with $v \neq x$ decomposes via its last edge as
`p = q.concat hadj` for a vertex `u ∈ Q` adjacent to $v$ and a prefix $Q$-path `q : G.Walk x u`,
with `p.weight w = q.weight w + w u v`. -/
theorem IsQPath.exists_penultimate_in_Q {G : SimpleGraph V} {Q : Set V} {x v : V}
    {p : G.Walk x v} (hp : IsQPath Q p) (hvx : v ≠ x) (w : V → V → ℝ) :
    ∃ (u : V) (q : G.Walk x u) (hadj : G.Adj u v),
      u ∈ Q ∧ IsQPath Q q ∧ p = q.concat hadj ∧ p.weight w = q.weight w + w u v := by
  induction p using Walk.concatRec with
  | Hnil => exact absurd rfl hvx
  | Hconcat q hadj _ =>
    have hsup : (q.concat hadj).support.dropLast = q.support := by
      rw [Walk.support_concat, List.dropLast_concat]
    have huQ := hp.2 _ (hsup.symm ▸ q.end_mem_support)
    have hq_path : q.IsPath := by
      have hp_path := hp.1
      rw [Walk.isPath_def] at hp_path ⊢
      rw [Walk.support_concat] at hp_path
      exact hp_path.of_append_left
    have hq_Q : IsQPath Q q := by
      refine ⟨hq_path, fun z hz ↦ hp.2 z ?_⟩
      rw [hsup]
      exact List.dropLast_subset _ hz
    exact ⟨_, q, hadj, huQ, hq_Q, rfl, Walk.weight_concat w q hadj⟩

private lemma exists_isQPath_prefix_aux {G : SimpleGraph V} {Q : Set V}
    {w : V → V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    {x v : V} (p : G.Walk x v) (hp : p.IsPath) (hv : v ∉ Q) :
    ∃ (z : V) (r : G.Walk x z),
      z ∉ Q ∧ IsQPath Q r ∧ r.weight w ≤ p.weight w ∧
        ∀ a ∈ r.support, a ∈ p.support := by
  induction p with
  | @nil u =>
    exact ⟨u, Walk.nil, hv, isQPath_nil Q u, le_rfl, fun a ha ↦ ha⟩
  | @cons x u v hadj q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have hx_not_mem : x ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    by_cases hxQ : x ∈ Q
    · obtain ⟨z, r, hz_notQ, hr_Q, hr_wt, hr_sub⟩ := ih hq_path hv
      have hx_not_r : x ∉ r.support := fun h ↦ hx_not_mem (hr_sub x h)
      have hcons_path : (Walk.cons hadj r).IsPath :=
        (Walk.cons_isPath_iff hadj r).mpr ⟨hr_Q.1, hx_not_r⟩
      have hcons_Q : IsQPath Q (Walk.cons hadj r) := by
        refine ⟨hcons_path, fun a ha ↦ ?_⟩
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r),
          List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hxQ
        · exact hr_Q.2 a ha
      refine ⟨z, Walk.cons hadj r, hz_notQ, hcons_Q, ?_, ?_⟩
      · rw [Walk.weight_cons, Walk.weight_cons]
        linarith
      · intro a ha
        rw [Walk.support_cons, List.mem_cons] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hr_sub a ha)
    · refine ⟨x, Walk.nil, hxQ, isQPath_nil Q x, ?_, ?_⟩
      · simpa using (Walk.cons hadj q).weight_nonneg hw
      · intro a ha
        simp only [Walk.support_nil, List.mem_singleton] at ha
        subst ha
        exact Walk.start_mem_support _

/-- **First-Exit $Q$-Path Prefix Decomposition (Proof of Lemma 1, line 308 & Lemma 2, line 350)**:
given any simple path $\pi : G.\mathrm{Walk}\ x\ v$ with $v \notin Q$, the prefix of $\pi$ up to
the first vertex $z$ on $\pi$ not in $Q$ is a $Q$-path $r : G.\mathrm{Walk}\ x\ z$ with $z \notin Q$
and $\ell(r) \le \ell(\pi)$. -/
theorem exists_isQPath_prefix_of_not_mem {G : SimpleGraph V} {Q : Set V}
    {w : V → V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    {x v : V} (p : G.Walk x v) (hp : p.IsPath) (hv : v ∉ Q) :
    ∃ (z : V) (r : G.Walk x z), z ∉ Q ∧ IsQPath Q r ∧ r.weight w ≤ p.weight w := by
  obtain ⟨z, r, hz, hr, hwt, _⟩ := exists_isQPath_prefix_aux hw p hp hv
  exact ⟨z, r, hz, hr, hwt⟩

/-! ### Algorithm 1 Inner Loop State and Lemma 1 -/

/-- State of the inner modified Dijkstra loop in Algorithm 1 (`\label{alg:MWC_Dijkstra}`,
Lines 4–27) for a fixed outer-loop starting root vertex $x \in V$. -/
structure InnerState (G : SimpleGraph V) where
  /-- Set $Q \subseteq V$ of vertices whose shortest-path distance from $x$ has been finalized. -/
  Q : Set V
  /-- Current upper bound $\delta : V \to \mathbb{R} \cup \{\infty\}$ on $d(x, v)$. -/
  δ : V → WithTop ℝ
  /-- Predecessor map $\mathrm{pred} : V \to V$ on vertices $v \neq x$ with $\delta(v) < \infty$. -/
  pred : V → V
  /-- Global minimum cycle length $\gamma \in \mathbb{R} \cup \{\infty\}$ found so far. -/
  γ : WithTop ℝ
  /-- Set of cycles detected so far during the inner loop from $x$. -/
  detectedCycles : Set (SimpleCycle G)
  /-- Minimum composite distance $d^+_{\min}$ found from root $x$ so far. -/
  dPlusMin : WithTop ℝ
  /-- Distance $d_{\mathrm{to\_cycle}} = d(x, c)$ to the cycle achieving $d^+_{\min}$. -/
  dToCycle : WithTop ℝ
  /-- Length $\ell_{\mathrm{best}} = \ell(c)$ of the cycle achieving $d^+_{\min}$. -/
  lBest : WithTop ℝ

/-- Initial inner-loop state at Lines 4–7 of Algorithm 1 for root
$x \in V$ and incoming global cycle estimate $\gamma_0$. -/
noncomputable def InnerState.init (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    InnerState G := by
  classical
  exact { Q := ∅, δ := fun v ↦ if v = x then (0 : ℝ) else ⊤, pred := fun _ ↦ x,
          γ := γ₀, detectedCycles := ∅, dPlusMin := ⊤, dToCycle := ⊤, lBest := ⊤ }

@[simp]
lemma InnerState.init_Q (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).Q = ∅ := rfl

@[simp]
lemma InnerState.init_δ (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) (v : V) :
    (InnerState.init G x γ₀).δ v =
      @ite (WithTop ℝ) (v = x) (Classical.propDecidable _) (↑(0 : ℝ)) ⊤ := rfl

@[simp]
lemma InnerState.init_pred (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) (v : V) :
    (InnerState.init G x γ₀).pred v = x := rfl

@[simp]
lemma InnerState.init_γ (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).γ = γ₀ := rfl

@[simp]
lemma InnerState.init_detectedCycles (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).detectedCycles = ∅ := rfl

@[simp]
lemma InnerState.init_dPlusMin (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).dPlusMin = ⊤ := rfl

@[simp]
lemma InnerState.init_dToCycle (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).dToCycle = ⊤ := rfl

@[simp]
lemma InnerState.init_lBest (G : SimpleGraph V) (x : V) (γ₀ : WithTop ℝ) :
    (InnerState.init G x γ₀).lBest = ⊤ := rfl

/-- **Inner Loop Invariants (7)–(13) (Lemma 1, Equations
`\label{eq:delta-eq}`–`\label{eq:dplus_min}`)**: the seven invariants maintained by the `while`
loop in Algorithm 1 for a fixed outer-loop root $x \in V$. -/
structure InnerLoopInvariant (G : SimpleGraph V) (w : V → V → ℝ) (x : V)
    (S : InnerState G) : Prop where
  /-- Invariant (7): $\forall u \in Q,\; \delta(u) = d(x, u) < \infty$. -/
  delta_eq : ∀ u ∈ S.Q, S.δ u = ↑(G.weightedDist w x u)
  /-- Invariant (8): $\forall u \in Q,\; \forall v \notin Q,\;
  \delta(u) \le \delta(v)$. -/
  delta_less : ∀ u ∈ S.Q, ∀ v ∉ S.Q, S.δ u ≤ S.δ v
  /-- Invariant (9): $\forall v \neq x$ with $\delta(v) < \infty$,
  $u = \mathrm{pred}(v) \in Q$ satisfies $G.\mathrm{Adj}\ u\ v$ and
  $\delta(v) = \delta(u) + w(u, v) = d(x, u) + w(u, v)$. -/
  delta_pred : ∀ v : V, v ≠ x → S.δ v ≠ ⊤ →
    S.pred v ∈ S.Q ∧ G.Adj (S.pred v) v ∧
      S.δ v = S.δ (S.pred v) + ↑(w (S.pred v) v) ∧
      S.δ v = ↑(G.weightedDist w x (S.pred v) + w (S.pred v) v)
  /-- Invariant (10): $\delta(v) \le \ell(\pi)$ for all $Q$-paths. -/
  delta_qpath_le : ∀ (v : V) (π : G.Walk x v), IsQPath S.Q π → S.δ v ≤ ↑(π.weight w)
  /-- Invariant (11): if $\delta(v) < \infty$, some $Q$-path $\pi$
  satisfies $\delta(v) = \ell(\pi)$. -/
  delta_qpath_exists : ∀ v : V, S.δ v ≠ ⊤ →
    ∃ π : G.Walk x v, IsQPath S.Q π ∧ S.δ v = ↑(π.weight w)
  /-- Invariant (12): for every simple cycle $C$ with
  $x \in \mathrm{vertices}(C) \subseteq Q$, $\gamma \le \ell(C)$. -/
  gamma_cycle : ∀ C : SimpleCycle G, x ∈ cycleVertices C → cycleVertices C ⊆ S.Q →
    S.γ ≤ ↑(cycleLength w C)
  /-- Invariant (13): $d^+_{\min} = \min_{c \in \mathrm{detectedCycles}}
  d^+(x, c)$, with $d_{\mathrm{to\_cycle}} = d(x, c)$ and $\ell_{\mathrm{best}} = \ell(c)$. -/
  dplus_min :
    (∀ c ∈ S.detectedCycles, S.dPlusMin ≤ ↑(compositeDistToCycle G w x c)) ∧
    (S.dPlusMin = ⊤ ↔ S.detectedCycles = ∅) ∧
    (S.dPlusMin ≠ ⊤ → ∃ c ∈ S.detectedCycles,
      S.dPlusMin = ↑(compositeDistToCycle G w x c) ∧
      S.dToCycle = ↑(distToCycle G w x c) ∧
      S.lBest = ↑(cycleLength w c))

/-- **Lemma 1, Base Case** (`\label{lem:inner}`, line 304): at the start of the inner loop from
root $x$ ($Q = \emptyset$, $\delta(x) = 0$, $\delta(v) = \infty$ for $v \neq x$,
$d^+_{\min} = \infty$), all seven inner-loop invariants (7)–(13) hold. -/
theorem lem_inner_base {G : SimpleGraph V} (w : V → V → ℝ) (x : V) (γ₀ : WithTop ℝ) :
    InnerLoopInvariant G w x (InnerState.init G x γ₀) := by
  classical
  refine {
    delta_eq := by simp [InnerState.init]
    delta_less := by simp [InnerState.init]
    delta_pred := fun v hvx hne ↦ by simp [InnerState.init, hvx] at hne
    delta_qpath_le := fun v π hπ ↦ by
      have hnil : π.Nil := (isQPath_empty_iff π).mp hπ
      cases hnil
      simp [InnerState.init]
    delta_qpath_exists := fun v hne ↦ by
      by_cases hvx : v = x
      · subst hvx
        exact ⟨Walk.nil, isQPath_nil ∅ v, by simp [InnerState.init]⟩
      · exfalso; simp [InnerState.init, hvx] at hne
    gamma_cycle := fun _ hx hsub ↦ absurd (hsub hx) (Set.notMem_empty x)
    dplus_min := ⟨by simp [InnerState.init], by simp [InnerState.init],
      fun hne ↦ absurd rfl hne⟩ }

/-- A simple cycle `c` is detected via LCA on the non-tree edge `(y, z)` in the shortest-path
tree rooted at `x` (Algorithm 1, Lines 18–23) if there exist an LCA `p` and
`D : LcaCycleData G p y z` with `D.detectedCycle = c` whose tree branches satisfy
$d(x, y) = d(x, p) + \ell(p \leadsto y)$ and $d(x, z) = d(x, p) + \ell(p \leadsto z)$. -/
def IsLcaDetectedCycle (G : SimpleGraph V) (w : V → V → ℝ) (x y z : V)
    (c : SimpleCycle G) : Prop :=
  ∃ (p : V) (D : LcaCycleData G p y z),
    D.detectedCycle = c ∧
    G.weightedDist w x y = G.weightedDist w x p + D.pathPY.weight w ∧
    G.weightedDist w x z = G.weightedDist w x p + D.pathPZ.weight w

/-- Under nonnegative edge weights, any LCA detected cycle has its LCA `p` minimizing
$d(x, \cdot)$ along all vertices of `c`. -/
theorem IsLcaDetectedCycle.lca_weightedDist_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) {x y z : V} {c : SimpleCycle G}
    (h : IsLcaDetectedCycle G w x y z c) :
    ∃ (p : V) (D : LcaCycleData G p y z),
      D.detectedCycle = c ∧
      ∀ u ∈ cycleVertices c, G.weightedDist w x p ≤ G.weightedDist w x u := by
  obtain ⟨p, D, hD, hdy, hdz⟩ := h
  exact ⟨p, D, hD, fun _ hu ↦
    D.weightedDist_lca_le_of_mem_detectedCycle_vertices hw x hdy hdz (hD ▸ hu)⟩

/-- A walk `p : G.Walk u v` follows the shortest-path tree predecessor map `pred : V → V` if every
directed step `a → b` along `p` satisfies `pred b = a`. -/
def WalkFollowsPred {G : SimpleGraph V} (pred : V → V) : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ q => pred b = a ∧ WalkFollowsPred pred q

/-- Exact `pred`-tree LCA detected cycle (Algorithm 1, Lines 18–23): strengthens
`IsLcaDetectedCycle` by requiring both tree branches `D.pathPY` and `D.pathPZ` to follow the
algorithm's predecessor map `pred`. Because `D.pathPY` and `D.pathPZ` intersect only at `p`, this
uniquely identifies `p = LCA_{pred^*}(y, z)`. -/
def IsPredLcaDetectedCycle (G : SimpleGraph V) (w : V → V → ℝ) (pred : V → V) (x y z : V)
    (c : SimpleCycle G) : Prop :=
  ∃ (p : V) (D : LcaCycleData G p y z),
    D.detectedCycle = c ∧
    WalkFollowsPred pred D.pathPY ∧
    WalkFollowsPred pred D.pathPZ ∧
    G.weightedDist w x y = G.weightedDist w x p + D.pathPY.weight w ∧
    G.weightedDist w x z = G.weightedDist w x p + D.pathPZ.weight w

/-- Every `pred`-tree LCA detected cycle satisfies `IsLcaDetectedCycle`. -/
theorem IsPredLcaDetectedCycle.toIsLcaDetectedCycle {G : SimpleGraph V} {w : V → V → ℝ}
    {pred : V → V} {x y z : V} {c : SimpleCycle G}
    (h : IsPredLcaDetectedCycle G w pred x y z c) :
    IsLcaDetectedCycle G w x y z c :=
  let ⟨p, D, h1, _, _, h2, h3⟩ := h
  ⟨p, D, h1, h2, h3⟩

/-- Single inner-loop step transition (Algorithm 1, Lines 9–26) selecting $y \notin S.Q$
minimizing $\delta(v)$ outside $Q$ with $\delta(y) < \infty$, adding $y$ to $Q$, relaxing neighbors
$z \notin S.Q$ of $y$, detecting LCA fundamental cycles `newCycles` along edges $(y, z)$ with
$z \in S.Q$ and $z \neq \mathrm{pred}(y)$, and updating $\gamma$ and
$(d^+_{\min}, d_{\mathrm{to\_cycle}}, \ell_{\mathrm{best}})$ via Lines 22–25. -/
structure IsInnerLoopStep (G : SimpleGraph V) (w : V → V → ℝ) (x : V)
    (S S' : InnerState G) (y : V) : Prop where
  /-- Selected vertex $y$ was not yet in $Q$. -/
  y_not_mem : y ∉ S.Q
  /-- Line 8: $y$ has a finite distance estimate $\delta(y)$. -/
  delta_y_ne_top : S.δ y ≠ ⊤
  /-- Line 9: $y = \arg\min_{v \notin Q} \delta(v)$. -/
  y_argmin : ∀ v ∉ S.Q, S.δ y ≤ S.δ v
  /-- Line 10: $Q' = Q \cup \{y\}$. -/
  Q_eq : S'.Q = insert y S.Q
  /-- Lines 11–16: $\delta$ relaxation on neighbors $z \notin Q \cup \{y\}$ of $y$. -/
  delta_step : ∀ z : V,
    (z ∈ insert y S.Q → S'.δ z = S.δ z) ∧
    (z ∉ insert y S.Q → G.Adj y z → S'.δ z = min (S.δ z) (S.δ y + ↑(w y z))) ∧
    (z ∉ insert y S.Q → ¬ G.Adj y z → S'.δ z = S.δ z)
  /-- Lines 14–15: predecessor update when $\delta(y) + w(y, z) < \delta(z)$. -/
  pred_step : ∀ z : V,
    ((z ∉ insert y S.Q ∧ G.Adj y z ∧ S.δ y + ↑(w y z) < S.δ z) → S'.pred z = y) ∧
    (¬ (z ∉ insert y S.Q ∧ G.Adj y z ∧ S.δ y + ↑(w y z) < S.δ z) → S'.pred z = S.pred z)
  /-- Lines 17–25: LCA cycle detection on neighbors $z \in S.Q$ with $z \neq \mathrm{pred}(y)$,
  global $\gamma \gets \min(\gamma, \ell_c)$ update, and $(d^+_{\min}, d_{\mathrm{to\_cycle}},
  \ell_{\mathrm{best}})$ minimum-tracking update over the newly detected cycles `newCycles`. -/
  detected_step : ∃ newCycles : Set (SimpleCycle G),
    S'.detectedCycles = S.detectedCycles ∪ newCycles ∧
    (∀ z ∈ S.Q, z ≠ S.pred y → G.Adj y z →
      ∃ c ∈ newCycles, IsLcaDetectedCycle G w x y z c) ∧
    S'.γ ≤ S.γ ∧
    (∀ c ∈ newCycles, S'.γ ≤ ↑(cycleLength w c)) ∧
    (S'.γ = S.γ ∨ ∃ c ∈ newCycles, S'.γ = ↑(cycleLength w c)) ∧
    (((∀ c ∈ newCycles, S.dPlusMin ≤ ↑(compositeDistToCycle G w x c)) ∧
      S'.dPlusMin = S.dPlusMin ∧ S'.dToCycle = S.dToCycle ∧ S'.lBest = S.lBest) ∨
     (∃ c ∈ newCycles,
      (↑(compositeDistToCycle G w x c) : WithTop ℝ) < S.dPlusMin ∧
      (∀ c' ∈ newCycles, compositeDistToCycle G w x c ≤ compositeDistToCycle G w x c') ∧
      S'.dPlusMin = ↑(compositeDistToCycle G w x c) ∧
      S'.dToCycle = ↑(distToCycle G w x c) ∧
      S'.lBest = ↑(cycleLength w c)))

/-- **Inner-Loop Strict Progress Measure (`main.tex:401`)**: each inner-loop iteration processes
a fresh vertex $y \notin S.Q$ and sets $S'.Q = S.Q \cup \{y\}$, so $S.Q \subset S'.Q$. -/
theorem IsInnerLoopStep.Q_ssubset {G : SimpleGraph V} {w : V → V → ℝ} {x y : V}
    {S S' : InnerState G} (hstep : IsInnerLoopStep G w x S S' y) :
    S.Q ⊂ S'.Q :=
  hstep.Q_eq ▸ Set.ssubset_insert hstep.y_not_mem

/-- **Inner-Loop Termination Measure (`main.tex:401`)**: on a finite vertex set $V$, each
inner-loop iteration strictly increases the cardinality $|S.Q|$ of processed vertices
($|S.Q| < |S'.Q|$), ensuring each vertex is processed at most once per outer iteration. -/
theorem IsInnerLoopStep.ncard_Q_lt [Finite V] {G : SimpleGraph V} {w : V → V → ℝ} {x y : V}
    {S S' : InnerState G} (hstep : IsInnerLoopStep G w x S S' y) :
    S.Q.ncard < S'.Q.ncard :=
  Set.ncard_lt_ncard hstep.Q_ssubset (Set.toFinite S'.Q)

/-- **Key Dijkstra Exactness Step (Proof of Lemma 1, Invariant (7))**: under nonnegative edge
weights, when $y \notin Q$ is selected minimizing $\delta$ outside $Q$ with $\delta(y) < \infty$,
Invariants (8), (10), and (11) imply $\delta(y) = d(x, y)$. -/
theorem IsInnerLoopStep.delta_y_eq_weightedDist_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    {x y : V} {S S' : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hstep : IsInnerLoopStep G w x S S' y) :
    S.δ y = ↑(G.weightedDist w x y) := by
  classical
  obtain ⟨π_y, hπ_Q, hπ_y⟩ := hinv.delta_qpath_exists y hstep.delta_y_ne_top
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hlt_real : G.weightedDist w x y < π_y.weight w := by
      rw [hπ_y, WithTop.coe_lt_coe] at hlt; exact hlt
    have hne : {r : ℝ | ∃ p : G.Walk x y, p.IsPath ∧ p.weight w = r}.Nonempty :=
      ⟨π_y.weight w, π_y, hπ_Q.isPath, rfl⟩
    rw [weightedDist_eq_sInf_isPath hw_nn x y] at hlt_real
    obtain ⟨_, ⟨p, hp_path, rfl⟩, hp_lt⟩ := exists_lt_of_csInf_lt hne hlt_real
    obtain ⟨z, r, hz_notQ, hr_Q, hr_wt⟩ :=
      exists_isQPath_prefix_of_not_mem hw_nn p hp_path hstep.y_not_mem
    have h1 : S.δ y ≤ S.δ z := hstep.y_argmin z hz_notQ
    have h2 : S.δ z ≤ ↑(r.weight w) := hinv.delta_qpath_le z r hr_Q
    have h3 : (↑(r.weight w) : WithTop ℝ) < S.δ y := by
      rw [hπ_y, WithTop.coe_lt_coe]; exact hr_wt.trans_lt hp_lt
    exact not_lt_of_ge (h1.trans h2) h3
  · rw [hπ_y, WithTop.coe_le_coe]
    exact G.weightedDist_le_weight hw_nn π_y

/-- **Key Dijkstra Exactness Step (Proof of Lemma 1, Invariant (7))**: positive symmetric
edge-weight specialization of `IsInnerLoopStep.delta_y_eq_weightedDist_of_nonneg`. -/
theorem IsInnerLoopStep.delta_y_eq_weightedDist {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x y : V} {S S' : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hstep : IsInnerLoopStep G w x S S' y) :
    S.δ y = ↑(G.weightedDist w x y) :=
  hstep.delta_y_eq_weightedDist_of_nonneg (fun _ _ h ↦ hw.nonneg h) hinv

/-- **Lemma 1, Inductive Step**: under nonnegative symmetric edge weights, if
the seven inner-loop invariants (7)–(13) hold before an iteration of the `while` loop in Algorithm 1
that selects $y = \arg\min_{v \notin Q} \delta(v)$ and updates
$(Q, \delta, \mathrm{pred}, \gamma, d^+_{\min})$, then all seven invariants (7)–(13) hold after
the iteration. -/
theorem lem_inner_step_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) {x y : V} {S S' : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hstep : IsInnerLoopStep G w x S S' y) :
    InnerLoopInvariant G w x S' := by
  have hδy_eq : S.δ y = ↑(G.weightedDist w x y) :=
    hstep.delta_y_eq_weightedDist_of_nonneg hw_nn hinv
  have hδ'_le : ∀ v : V, S'.δ v ≤ S.δ v := fun v ↦ by
    by_cases hv : v ∈ insert y S.Q
    · rw [(hstep.delta_step v).1 hv]
    · by_cases hadj : G.Adj y v
      · rw [(hstep.delta_step v).2.1 hv hadj]; exact min_le_left _ _
      · rw [(hstep.delta_step v).2.2 hv hadj]
  have hinv_delta_eq : ∀ u ∈ S'.Q, S'.δ u = ↑(G.weightedDist w x u) := by
    intro u hu
    rw [hstep.Q_eq] at hu
    rw [(hstep.delta_step u).1 hu]
    rcases hu with rfl | huQ
    · exact hδy_eq
    · exact hinv.delta_eq u huQ
  have hinv_delta_less : ∀ u ∈ S'.Q, ∀ v ∉ S'.Q, S'.δ u ≤ S'.δ v := by
    intro u hu v hv
    rw [hstep.Q_eq] at hu hv
    have hv_notQ : v ∉ S.Q := fun h ↦ hv (Set.mem_insert_of_mem y h)
    have h_u_le_y : S'.δ u ≤ S.δ y := by
      rw [(hstep.delta_step u).1 hu]
      rcases hu with rfl | huQ
      · exact le_rfl
      · exact hinv.delta_less u huQ y hstep.y_not_mem
    have h_y_le_v : S.δ y ≤ S'.δ v := by
      by_cases hadj : G.Adj y v
      · rw [(hstep.delta_step v).2.1 hv hadj]
        refine le_min (hstep.y_argmin v hv_notQ) ?_
        rw [hδy_eq, ← WithTop.coe_add, WithTop.coe_le_coe]
        linarith [hw_nn hadj]
      · rw [(hstep.delta_step v).2.2 hv hadj]
        exact hstep.y_argmin v hv_notQ
    exact h_u_le_y.trans h_y_le_v
  have hinv_delta_pred : ∀ v : V, v ≠ x → S'.δ v ≠ ⊤ →
      S'.pred v ∈ S'.Q ∧ G.Adj (S'.pred v) v ∧
        S'.δ v = S'.δ (S'.pred v) + ↑(w (S'.pred v) v) ∧
        S'.δ v = ↑(G.weightedDist w x (S'.pred v) + w (S'.pred v) v) := by
    intro v hvx hne
    by_cases hcond : v ∉ insert y S.Q ∧ G.Adj y v ∧ S.δ y + ↑(w y v) < S.δ v
    · rcases hcond with ⟨hv_not, hadj, hlt⟩
      have hpred : S'.pred v = y := (hstep.pred_step v).1 ⟨hv_not, hadj, hlt⟩
      have hδ'v : S'.δ v = S.δ y + ↑(w y v) := by
        rw [(hstep.delta_step v).2.1 hv_not hadj, min_eq_right hlt.le]
      have hy_mem : y ∈ S'.Q := by rw [hstep.Q_eq]; exact Set.mem_insert y S.Q
      have hδ'y : S'.δ y = S.δ y := (hstep.delta_step y).1 (Set.mem_insert y S.Q)
      rw [hpred]
      exact ⟨hy_mem, hadj, by rw [hδ'v, hδ'y], by rw [hδ'v, hδy_eq, ← WithTop.coe_add]⟩
    · have hpred : S'.pred v = S.pred v := (hstep.pred_step v).2 hcond
      have hδ'v : S'.δ v = S.δ v := by
        by_cases hv : v ∈ insert y S.Q
        · exact (hstep.delta_step v).1 hv
        · by_cases hadj : G.Adj y v
          · have hge : S.δ v ≤ S.δ y + ↑(w y v) := by
              by_contra! hlt; exact hcond ⟨hv, hadj, hlt⟩
            rw [(hstep.delta_step v).2.1 hv hadj, min_eq_left hge]
          · exact (hstep.delta_step v).2.2 hv hadj
      obtain ⟨huQ, hadj, hsum1, hsum2⟩ := hinv.delta_pred v hvx (hδ'v ▸ hne)
      have huQ' : S.pred v ∈ S'.Q := hstep.Q_eq ▸ Set.mem_insert_of_mem y huQ
      have hδ'u : S'.δ (S.pred v) = S.δ (S.pred v) :=
        (hstep.delta_step (S.pred v)).1 (Set.mem_insert_of_mem y huQ)
      rw [hpred, hδ'v, hδ'u]
      exact ⟨huQ', hadj, hsum1, hsum2⟩
  have hinv_qpath_le : ∀ (v : V) (π : G.Walk x v), IsQPath S'.Q π → S'.δ v ≤ ↑(π.weight w) := by
    intro v π hπ
    by_cases hv : v ∈ S'.Q
    · rw [hinv_delta_eq v hv, WithTop.coe_le_coe]
      exact G.weightedDist_le_weight hw_nn π
    · have hv_ins : v ∉ insert y S.Q := hstep.Q_eq ▸ hv
      have hv_notQ : v ∉ S.Q := fun h ↦ hv_ins (Set.mem_insert_of_mem y h)
      by_cases hvx : v = x
      · subst hvx
        exact (hδ'_le v).trans ((hinv.delta_qpath_le v Walk.nil (isQPath_nil S.Q v)).trans
          (by simpa using π.weight_nonneg hw_nn))
      · obtain ⟨u, q, hadj, huQ', _, _, hπ_wt⟩ := hπ.exists_penultimate_in_Q hvx w
        rw [hstep.Q_eq] at huQ'
        have hq_dist : G.weightedDist w x u ≤ q.weight w := G.weightedDist_le_weight hw_nn q
        rcases huQ' with rfl | huQ
        · rw [(hstep.delta_step v).2.1 hv_ins hadj]
          refine (min_le_right _ _).trans ?_
          rw [hδy_eq, ← WithTop.coe_add, WithTop.coe_le_coe, hπ_wt]; linarith
        · have hδu_ne : S.δ u ≠ ⊤ := hinv.delta_eq u huQ ▸ WithTop.coe_ne_top
          obtain ⟨σ, hσ_Q, hσ_wt⟩ := hinv.delta_qpath_exists u hδu_ne
          have hle_old : S.δ v ≤ ↑((σ.concat hadj).weight w) :=
            hinv.delta_qpath_le v (σ.concat hadj) (hσ_Q.concat_of_not_mem huQ hv_notQ hadj)
          have hσ_eq : σ.weight w = G.weightedDist w x u :=
            WithTop.coe_inj.mp (hσ_wt.symm.trans (hinv.delta_eq u huQ))
          refine (hδ'_le v).trans (hle_old.trans ?_)
          rw [Walk.weight_concat, hσ_eq, WithTop.coe_le_coe, hπ_wt]; linarith
  have hinv_qpath_exists : ∀ v : V, S'.δ v ≠ ⊤ →
      ∃ π : G.Walk x v, IsQPath S'.Q π ∧ S'.δ v = ↑(π.weight w) := by
    intro v hne
    have hsub : S.Q ⊆ S'.Q := hstep.Q_eq ▸ Set.subset_insert y S.Q
    by_cases hcond : v ∉ insert y S.Q ∧ G.Adj y v ∧ S.δ y + ↑(w y v) < S.δ v
    · rcases hcond with ⟨hv_not, hadj, hlt⟩
      have hδ'v : S'.δ v = S.δ y + ↑(w y v) := by
        rw [(hstep.delta_step v).2.1 hv_not hadj, min_eq_right hlt.le]
      obtain ⟨σ_y, hσ_yQ, hσ_ywt⟩ := hinv.delta_qpath_exists y hstep.delta_y_ne_top
      have hyQ' : y ∈ S'.Q := hstep.Q_eq ▸ Set.mem_insert y S.Q
      have hvQ' : v ∉ S'.Q := hstep.Q_eq ▸ hv_not
      refine ⟨σ_y.concat hadj, (hσ_yQ.mono hsub).concat_of_not_mem hyQ' hvQ' hadj, ?_⟩
      rw [hδ'v, hσ_ywt, Walk.weight_concat, WithTop.coe_add]
    · have hδ'v : S'.δ v = S.δ v := by
        by_cases hv : v ∈ insert y S.Q
        · exact (hstep.delta_step v).1 hv
        · by_cases hadj : G.Adj y v
          · have hge : S.δ v ≤ S.δ y + ↑(w y v) := by
              by_contra! hlt; exact hcond ⟨hv, hadj, hlt⟩
            rw [(hstep.delta_step v).2.1 hv hadj, min_eq_left hge]
          · exact (hstep.delta_step v).2.2 hv hadj
      obtain ⟨π, hπ_Q, hπ_wt⟩ := hinv.delta_qpath_exists v (hδ'v ▸ hne)
      exact ⟨π, hπ_Q.mono hsub, hδ'v.trans hπ_wt⟩
  obtain ⟨newCycles, hdet_eq, hlca_det, hγ_mono, hγ_new, _, hdplus_upd⟩ := hstep.detected_step
  have hinv_gamma : ∀ C : SimpleCycle G, x ∈ cycleVertices C → cycleVertices C ⊆ S'.Q →
      S'.γ ≤ ↑(cycleLength w C) := by
    intro C hx hC_sub
    rw [hstep.Q_eq] at hC_sub
    by_cases hyC : y ∈ cycleVertices C
    · obtain ⟨z, hzQ, hzne, hadj, hedge⟩ :=
        SimpleCycle.exists_neighbor_in_Q_ne_pred C hC_sub hyC (S.pred y)
      obtain ⟨C', hC'_new, p, D, hD_eq, hdy, hdz⟩ := hlca_det z hzQ hzne hadj
      have hC'_len : cycleLength w C' ≤ cycleLength w C := by
        rw [← hD_eq]
        exact D.detectedCycle_length_le_of_mem_edges_of_nonneg hw_nn hw_symm x
          (G.weightedDist_nonneg hw_nn x p) rfl rfl hdy hdz hx hedge
      exact (hγ_new C' hC'_new).trans (WithTop.coe_le_coe.mpr hC'_len)
    · have hC_old : cycleVertices C ⊆ S.Q := fun u hu ↦
        (hC_sub hu).resolve_left fun h ↦ hyC (h ▸ hu)
      exact hγ_mono.trans (hinv.gamma_cycle C hx hC_old)
  have hinv_dplus :
      (∀ c ∈ S'.detectedCycles, S'.dPlusMin ≤ ↑(compositeDistToCycle G w x c)) ∧
      (S'.dPlusMin = ⊤ ↔ S'.detectedCycles = ∅) ∧
      (S'.dPlusMin ≠ ⊤ → ∃ c ∈ S'.detectedCycles,
        S'.dPlusMin = ↑(compositeDistToCycle G w x c) ∧
        S'.dToCycle = ↑(distToCycle G w x c) ∧
        S'.lBest = ↑(cycleLength w c)) := by
    rcases hdplus_upd with
      ⟨hnew_ge, hdp_eq, hdt_eq, hlb_eq⟩ |
      ⟨c_best, hc_new, hc_lt, hc_min, hdp_eq, hdt_eq, hlb_eq⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [hdet_eq] at hc
        rw [hdp_eq]
        rcases hc with hc_old | hc_new
        · exact hinv.dplus_min.1 c hc_old
        · exact hnew_ge c hc_new
      · rw [hdp_eq, hdet_eq, Set.union_empty_iff]
        constructor
        · intro htop
          refine ⟨hinv.dplus_min.2.1.mp htop, ?_⟩
          ext c
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hc
          have hle := hnew_ge c hc
          rw [htop] at hle
          exact WithTop.coe_ne_top (WithTop.top_le_iff.mp hle)
        · rintro ⟨hold, _⟩
          exact hinv.dplus_min.2.1.mpr hold
      · intro hne
        rw [hdp_eq] at hne
        obtain ⟨c, hc_old, h1, h2, h3⟩ := hinv.dplus_min.2.2 hne
        exact ⟨c, hdet_eq ▸ Or.inl hc_old, hdp_eq.trans h1, hdt_eq.trans h2, hlb_eq.trans h3⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rw [hdet_eq] at hc'
        rw [hdp_eq]
        rcases hc' with hc'_old | hc'_new
        · exact hc_lt.le.trans (hinv.dplus_min.1 c' hc'_old)
        · exact WithTop.coe_le_coe.mpr (hc_min c' hc'_new)
      · rw [hdp_eq, hdet_eq]
        constructor
        · intro htop; exact absurd htop WithTop.coe_ne_top
        · intro hemp
          have : c_best ∈ (∅ : Set (SimpleCycle G)) := hemp ▸ Or.inr hc_new
          exact False.elim this
      · intro _
        exact ⟨c_best, hdet_eq ▸ Or.inr hc_new, hdp_eq, hdt_eq, hlb_eq⟩
  exact ⟨hinv_delta_eq, hinv_delta_less, hinv_delta_pred, hinv_qpath_le,
    hinv_qpath_exists, hinv_gamma, hinv_dplus⟩

/-- **Lemma 1, Inductive Step**: positive symmetric edge-weight
specialization of `lem_inner_step_of_nonneg`. -/
theorem lem_inner_step {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x y : V} {S S' : InnerState G}
    (hinv : InnerLoopInvariant G w x S) (hstep : IsInnerLoopStep G w x S S' y) :
    InnerLoopInvariant G w x S' :=
  lem_inner_step_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm hinv hstep

/-- Sequence of inner-loop steps in Algorithm 1 starting from a state $S_0$ and reaching $S_k$. -/
inductive InnerLoopReachable (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    InnerState G → InnerState G → Prop
  | refl (S : InnerState G) : InnerLoopReachable G w x S S
  | step {S₁ S₂ S₃ : InnerState G} {y : V}
      (hreach : InnerLoopReachable G w x S₁ S₂)
      (hstep : IsInnerLoopStep G w x S₂ S₃ y) :
      InnerLoopReachable G w x S₁ S₃

/-- Across any inner-loop execution on a finite vertex set $V$, the cardinality of processed
vertices is monotonically non-decreasing ($|S_0.Q| \le |S.Q|$). -/
theorem InnerLoopReachable.ncard_Q_le [Finite V] {G : SimpleGraph V} {w : V → V → ℝ} {x : V}
    {S₀ S : InnerState G} (hreach : InnerLoopReachable G w x S₀ S) :
    S₀.Q.ncard ≤ S.Q.ncard := by
  induction hreach with
  | refl => exact le_rfl
  | step _ hstep ih => exact ih.trans hstep.ncard_Q_lt.le

/-- Across any inner-loop execution, the global minimum cycle length $\gamma$ is monotonically
non-increasing ($S.\gamma \le S_0.\gamma$). -/
theorem InnerLoopReachable.gamma_le {G : SimpleGraph V} {w : V → V → ℝ} {x : V}
    {S₀ S : InnerState G} (hreach : InnerLoopReachable G w x S₀ S) :
    S.γ ≤ S₀.γ := by
  induction hreach with
  | refl => exact le_rfl
  | step _ hstep ih =>
    obtain ⟨_, _, _, hγ_mono, _, _, _⟩ := hstep.detected_step
    exact hγ_mono.trans ih

/-- Whenever an inner-loop execution strictly decreases $\gamma$ ($S.\gamma < S_0.\gamma$), the new
value $S.\gamma$ is realized as the length of a simple cycle detected during the inner loop. -/
theorem InnerLoopReachable.gamma_lt_imp_exists_cycle {G : SimpleGraph V} {w : V → V → ℝ} {x : V}
    {S₀ S : InnerState G} (hreach : InnerLoopReachable G w x S₀ S) (hlt : S.γ < S₀.γ) :
    ∃ C ∈ S.detectedCycles, S.γ = ↑(cycleLength w C) := by
  induction hreach with
  | refl => exact absurd hlt (lt_irrefl _)
  | step _ hstep ih =>
    obtain ⟨newCycles, hdet_eq, _, _, _, hγ_eq_or, _⟩ := hstep.detected_step
    rcases hγ_eq_or with hsame | ⟨C, hC_new, hC_eq⟩
    · obtain ⟨C, hC_old, hC_eq⟩ := ih (hsame ▸ hlt)
      exact ⟨C, hdet_eq ▸ Or.inl hC_old, hsame.trans hC_eq⟩
    · exact ⟨C, hdet_eq ▸ Or.inr hC_new, hC_eq⟩

/-- **Lemma 1 (`\label{lem:inner}`, Inner Loop Invariants)**: for a fixed outer-loop vertex
$x \in V$ on a graph $G$ with nonnegative symmetric edge weights $w$, the `while` loop in
Algorithm 1 maintains all seven invariants
`\label{eq:delta-eq}`–`\label{eq:dplus_min}` across every reachable inner-loop state from
`InnerState.init G x γ₀`. -/
theorem lem_inner_of_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} (hw_nn : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b)
    (hw_symm : ∀ a b, w a b = w b a) (x : V) (γ₀ : WithTop ℝ)
    {S : InnerState G} (hreach : InnerLoopReachable G w x (InnerState.init G x γ₀) S) :
    InnerLoopInvariant G w x S := by
  induction hreach with
  | refl => exact lem_inner_base w x γ₀
  | step _ hstep ih => exact lem_inner_step_of_nonneg hw_nn hw_symm ih hstep

/-- **Lemma 1 (`\label{lem:inner}`, Inner Loop Invariants)**: positive symmetric edge-weight
specialization of `lem_inner_of_nonneg`. -/
theorem lem_inner {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (x : V) (γ₀ : WithTop ℝ)
    {S : InnerState G} (hreach : InnerLoopReachable G w x (InnerState.init G x γ₀) S) :
    InnerLoopInvariant G w x S :=
  lem_inner_of_nonneg (fun _ _ h ↦ hw.nonneg h) hw.symm x γ₀ hreach

/-- Exact inner-loop step of Algorithm 1 (`\label{alg:MWC_Dijkstra}`, Lines 8–26), strengthening
`IsInnerLoopStep` with the Line 8 `while`-loop guard $\delta(y) < \gamma / 2$ (when
$\gamma < \infty$) and requiring that every newly added cycle comes from an LCA non-tree edge
$(y, z)$ with $z \in S.Q$ and $z \neq S.\mathrm{pred}(y)$. -/
structure IsAlgo1InnerStep (G : SimpleGraph V) (w : V → V → ℝ) (x : V)
    (S S' : InnerState G) (y : V) : Prop extends IsInnerLoopStep G w x S S' y where
  /-- Algorithm 1, Line 8: $\delta(y) < \gamma / 2$ when
  $\gamma < \infty$. -/
  while_guard : ∀ γ₀ : ℝ, S.γ = ↑γ₀ → S.δ y < ↑(γ₀ / 2)
  /-- Only `pred`-tree LCA cycles detected along edges $(y, z)$ with $z \in S.Q$ and
  $z \neq S.\mathrm{pred}(y)$ are added to `detectedCycles`. -/
  detected_only_lca : ∀ c ∈ S'.detectedCycles, c ∉ S.detectedCycles →
    ∃ z ∈ S.Q, z ≠ S.pred y ∧ G.Adj y z ∧ IsPredLcaDetectedCycle G w S.pred x y z c

/-- Reachability relation for exact Algorithm 1 inner-loop executions. -/
inductive Algo1InnerReachable (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    InnerState G → InnerState G → Prop
  | refl (S : InnerState G) : Algo1InnerReachable G w x S S
  | step {S₁ S₂ S₃ : InnerState G} {y : V}
      (hreach : Algo1InnerReachable G w x S₁ S₂)
      (hstep : IsAlgo1InnerStep G w x S₂ S₃ y) :
      Algo1InnerReachable G w x S₁ S₃

/-- Every exact Algorithm 1 inner-loop execution is an `InnerLoopReachable` execution, so Lemma 1
(`lem_inner`) applies directly. -/
theorem Algo1InnerReachable.toInnerLoopReachable {G : SimpleGraph V} {w : V → V → ℝ} {x : V}
    {S₀ S : InnerState G} (hreach : Algo1InnerReachable G w x S₀ S) :
    InnerLoopReachable G w x S₀ S := by
  induction hreach with
  | refl => exact InnerLoopReachable.refl S₀
  | step _ hstep ih => exact InnerLoopReachable.step ih hstep.toIsInnerLoopStep

end Papers.arxiv_2512_01049
