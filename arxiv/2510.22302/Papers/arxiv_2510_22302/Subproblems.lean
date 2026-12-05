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

public import Papers.arxiv_2510_22302.UnrootedClassification

/-!
# Section 3.2 Subproblem Maxima, Enumeration Space, and Subproblem Families

This module formalizes the Section 3.2 dynamic-programming subproblem invariants, the enumeration
space $\mathcal{P}(n, s, m)$, one-vertex boundary characterizations, and the five subproblem
families of Naveed Ahmed Azam and Seemab Hayat, *"Enumeration of Tree-like Multigraphs with a Given
Number of Vertices, Self-loops and Multiple Edges"* (`arXiv:2510.22302v1`), inside
`namespace Papers.arxiv_2510_22302`:

1. **Subproblem maxima (`maxVertices`, `maxSelfLoops`, `maxMultEdges`, `maxRootMultEdges`)**:
   hierarchical lexicographic maxima over root neighbors $v \in N(r_P)$, isomorphism invariance,
   lifts to `IsoClass`, 1-vertex boundary values, simultaneous attainment for $v(P) \ge 2$, and
   resource upper bounds.
2. **Line 112–113 erratum counterexample (`counterexample_maxMultEdges_omitted_maxSelfLoops`)**:
   a 5-vertex tree-like multigraph refuting the display formula for $\mathrm{Max}_{\mathrm{m}}(P)$
   that omits $s(P_v) = \mathrm{Max}_{\mathrm{s}}(P)$ (and recording line 113's typo
   $\mathrm{Max_p}$ and omitted filters).
3. **Enumeration space $\mathcal{P}(n, s, m)$ and $p(n, s, m)$**:
   `finite_setOf_isoClass`, `isoClassFinset`, `count`, $n = 0$ and $n = 1$ characterizations
   (`singleVertexMultigraph`, `count_one_zero`, `count_one_of_pos`), and refutation of the
   introduction's line 94 claim that $p(1, s, m) = 0$ whenever $s \ge 1$ or $m \ge 1$
   (`counterexample_intro_count_one_one_zero`).
4. **Five subproblem families (`subproblemLeLeLeLe` .. `subproblemEqEqEqEq`) and cardinalities**:
   `countLeLeLeLe`, `countEqLeLeLe`, `countEqEqLeLe`, `countEqEqEqLe`, `countEqEqEqEq`.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Section 3.2 Subproblem Maxima ($\mathrm{Max_v}, \mathrm{Max_s}, \mathrm{Max_m},
\mathrm{Max_l}$) -/

section SubproblemMaxima

variable {V W : Type*}

/-- The maximum number of vertices $\mathrm{Max}_{\mathrm{v}}(P) =
\max(\{v(P_v) \mid v \in N(r_P)\} \cup \{0\})$ among root-neighbor descendant subgraphs. -/
noncomputable def maxVertices (P : RootedTreeMultigraph V) [Fintype V] : ℕ :=
  P.rootNeighbors.sup P.descendantVertexCount

theorem maxVertices_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxVertices = P.rootNeighbors.sup P.descendantVertexCount := by
  unfold maxVertices; rfl

/-- The maximum number of self-loops $\mathrm{Max}_{\mathrm{s}}(P) =
\max(\{s(P_v) \mid v \in N(r_P),\; v(P_v) = \mathrm{Max}_{\mathrm{v}}(P)\} \cup \{0\})$. -/
noncomputable def maxSelfLoops (P : RootedTreeMultigraph V) [Fintype V] : ℕ :=
  (P.rootNeighbors.filter fun v ↦ P.descendantVertexCount v = P.maxVertices).sup
    P.descendantSelfLoops

theorem maxSelfLoops_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxSelfLoops =
      (P.rootNeighbors.filter fun v ↦ P.descendantVertexCount v = P.maxVertices).sup
        P.descendantSelfLoops := by
  unfold maxSelfLoops; rfl

/-- The maximum number of multiple edges $\mathrm{Max}_{\mathrm{m}}(P) =
\max(\{e(P_v) \mid v \in N(r_P),\; v(P_v) = \mathrm{Max}_{\mathrm{v}}(P),\;
s(P_v) = \mathrm{Max}_{\mathrm{s}}(P)\} \cup \{0\})$. -/
noncomputable def maxMultEdges (P : RootedTreeMultigraph V) [Fintype V] : ℕ :=
  (P.rootNeighbors.filter fun v ↦
      P.descendantVertexCount v = P.maxVertices ∧
        P.descendantSelfLoops v = P.maxSelfLoops).sup
    P.descendantMultEdges

theorem maxMultEdges_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxMultEdges =
      (P.rootNeighbors.filter fun v ↦
          P.descendantVertexCount v = P.maxVertices ∧
            P.descendantSelfLoops v = P.maxSelfLoops).sup
        P.descendantMultEdges := by
  unfold maxMultEdges; rfl

/-- The maximum root-to-child multiple-edge multiplicity $\mathrm{Max}_{\mathrm{l}}(P) =
\max(\{e(r_P v) \mid v \in N(r_P),\; v(P_v) = \mathrm{Max}_{\mathrm{v}}(P),\;
s(P_v) = \mathrm{Max}_{\mathrm{s}}(P),\; e(P_v) = \mathrm{Max}_{\mathrm{m}}(P)\} \cup \{0\})$. -/
noncomputable def maxRootMultEdges (P : RootedTreeMultigraph V) [Fintype V] : ℕ :=
  (P.rootNeighbors.filter fun v ↦
      P.descendantVertexCount v = P.maxVertices ∧
        P.descendantSelfLoops v = P.maxSelfLoops ∧
        P.descendantMultEdges v = P.maxMultEdges).sup
    P.rootEdgeMult

theorem maxRootMultEdges_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxRootMultEdges =
      (P.rootNeighbors.filter fun v ↦
          P.descendantVertexCount v = P.maxVertices ∧
            P.descendantSelfLoops v = P.maxSelfLoops ∧
            P.descendantMultEdges v = P.maxMultEdges).sup
        P.rootEdgeMult := by
  unfold maxRootMultEdges; rfl

/-- Every root neighbor `v` has descendant vertex count at most `P.maxVertices`. -/
theorem le_maxVertices_of_adj (P : RootedTreeMultigraph V) [Fintype V] {v : V}
    (hv : P.graph.Adj P.root v) : P.descendantVertexCount v ≤ P.maxVertices := by
  rw [P.maxVertices_def]
  exact Finset.le_sup (P.mem_rootNeighbors_iff.mpr hv)

/-- Every root neighbor `v` attaining `P.maxVertices` has descendant self-loops at most
`P.maxSelfLoops`. -/
theorem le_maxSelfLoops_of_adj (P : RootedTreeMultigraph V) [Fintype V] {v : V}
    (hv : P.graph.Adj P.root v) (h1 : P.descendantVertexCount v = P.maxVertices) :
    P.descendantSelfLoops v ≤ P.maxSelfLoops := by
  rw [P.maxSelfLoops_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨P.mem_rootNeighbors_iff.mpr hv, h1⟩)

/-- Every root neighbor `v` attaining `P.maxVertices` and `P.maxSelfLoops` has descendant multiple
edges at most `P.maxMultEdges`. -/
theorem le_maxMultEdges_of_adj (P : RootedTreeMultigraph V) [Fintype V] {v : V}
    (hv : P.graph.Adj P.root v) (h1 : P.descendantVertexCount v = P.maxVertices)
    (h2 : P.descendantSelfLoops v = P.maxSelfLoops) :
    P.descendantMultEdges v ≤ P.maxMultEdges := by
  rw [P.maxMultEdges_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨P.mem_rootNeighbors_iff.mpr hv, h1, h2⟩)

/-- Every root neighbor `v` attaining `P.maxVertices`, `P.maxSelfLoops`, and `P.maxMultEdges` has
root-to-child multiple-edge multiplicity at most `P.maxRootMultEdges`. -/
theorem le_maxRootMultEdges_of_adj (P : RootedTreeMultigraph V) [Fintype V] {v : V}
    (hv : P.graph.Adj P.root v) (h1 : P.descendantVertexCount v = P.maxVertices)
    (h2 : P.descendantSelfLoops v = P.maxSelfLoops)
    (h3 : P.descendantMultEdges v = P.maxMultEdges) :
    P.rootEdgeMult v ≤ P.maxRootMultEdges := by
  rw [P.maxRootMultEdges_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨P.mem_rootNeighbors_iff.mpr hv, h1, h2, h3⟩)

namespace Iso

variable [Fintype V] [Fintype W] {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}

private lemma maxVertices_le (e : P.Iso Q) : P.maxVertices ≤ Q.maxVertices := by
  rw [P.maxVertices_def]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [P.mem_rootNeighbors_iff] at hv
  have hv' : Q.graph.Adj Q.root (e v) := by rw [← e.map_root, e.map_adj_iff]; exact hv
  rw [← e.descendantVertexCount_eq v]
  exact Q.le_maxVertices_of_adj hv'

/-- Isomorphic finite rooted tree-like multigraphs have equal $\mathrm{Max}_{\mathrm{v}}$. -/
theorem maxVertices_eq (e : P.Iso Q) : P.maxVertices = Q.maxVertices :=
  le_antisymm e.maxVertices_le e.symm.maxVertices_le

private lemma maxSelfLoops_le (e : P.Iso Q) : P.maxSelfLoops ≤ Q.maxSelfLoops := by
  rw [P.maxSelfLoops_def]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  have hv' : Q.graph.Adj Q.root (e v) := by rw [← e.map_root, e.map_adj_iff]; exact hv.1
  have h1 : Q.descendantVertexCount (e v) = Q.maxVertices := by
    rw [e.descendantVertexCount_eq v, hv.2, e.maxVertices_eq]
  rw [← e.descendantSelfLoops_eq v]
  exact Q.le_maxSelfLoops_of_adj hv' h1

/-- Isomorphic finite rooted tree-like multigraphs have equal $\mathrm{Max}_{\mathrm{s}}$. -/
theorem maxSelfLoops_eq (e : P.Iso Q) : P.maxSelfLoops = Q.maxSelfLoops :=
  le_antisymm e.maxSelfLoops_le e.symm.maxSelfLoops_le

private lemma maxMultEdges_le (e : P.Iso Q) : P.maxMultEdges ≤ Q.maxMultEdges := by
  rw [P.maxMultEdges_def]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  have hv' : Q.graph.Adj Q.root (e v) := by rw [← e.map_root, e.map_adj_iff]; exact hv.1
  have h1 : Q.descendantVertexCount (e v) = Q.maxVertices := by
    rw [e.descendantVertexCount_eq v, hv.2.1, e.maxVertices_eq]
  have h2 : Q.descendantSelfLoops (e v) = Q.maxSelfLoops := by
    rw [e.descendantSelfLoops_eq v, hv.2.2, e.maxSelfLoops_eq]
  rw [← e.descendantMultEdges_eq v]
  exact Q.le_maxMultEdges_of_adj hv' h1 h2

/-- Isomorphic finite rooted tree-like multigraphs have equal $\mathrm{Max}_{\mathrm{m}}$. -/
theorem maxMultEdges_eq (e : P.Iso Q) : P.maxMultEdges = Q.maxMultEdges :=
  le_antisymm e.maxMultEdges_le e.symm.maxMultEdges_le

private lemma maxRootMultEdges_le (e : P.Iso Q) : P.maxRootMultEdges ≤ Q.maxRootMultEdges := by
  rw [P.maxRootMultEdges_def]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  have hv' : Q.graph.Adj Q.root (e v) := by rw [← e.map_root, e.map_adj_iff]; exact hv.1
  have h1 : Q.descendantVertexCount (e v) = Q.maxVertices := by
    rw [e.descendantVertexCount_eq v, hv.2.1, e.maxVertices_eq]
  have h2 : Q.descendantSelfLoops (e v) = Q.maxSelfLoops := by
    rw [e.descendantSelfLoops_eq v, hv.2.2.1, e.maxSelfLoops_eq]
  have h3 : Q.descendantMultEdges (e v) = Q.maxMultEdges := by
    rw [e.descendantMultEdges_eq v, hv.2.2.2, e.maxMultEdges_eq]
  rw [← e.map_rootEdgeMult v]
  exact Q.le_maxRootMultEdges_of_adj hv' h1 h2 h3

/-- Isomorphic finite rooted tree-like multigraphs have equal $\mathrm{Max}_{\mathrm{l}}$. -/
theorem maxRootMultEdges_eq (e : P.Iso Q) : P.maxRootMultEdges = Q.maxRootMultEdges :=
  le_antisymm e.maxRootMultEdges_le e.symm.maxRootMultEdges_le

end Iso

namespace IsoClass

/-- Subproblem invariant $\mathrm{Max}_{\mathrm{v}}$ lifted to `IsoClass`. -/
noncomputable def maxVertices (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.maxVertices) fun _ _ ⟨e⟩ ↦ e.maxVertices_eq

@[simp, grind =] theorem maxVertices_toIsoClass [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.maxVertices = P.maxVertices :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.maxVertices_eq

/-- Subproblem invariant $\mathrm{Max}_{\mathrm{s}}$ lifted to `IsoClass`. -/
noncomputable def maxSelfLoops (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.maxSelfLoops) fun _ _ ⟨e⟩ ↦ e.maxSelfLoops_eq

@[simp, grind =] theorem maxSelfLoops_toIsoClass [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.maxSelfLoops = P.maxSelfLoops :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.maxSelfLoops_eq

/-- Subproblem invariant $\mathrm{Max}_{\mathrm{m}}$ lifted to `IsoClass`. -/
noncomputable def maxMultEdges (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.maxMultEdges) fun _ _ ⟨e⟩ ↦ e.maxMultEdges_eq

@[simp, grind =] theorem maxMultEdges_toIsoClass [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.maxMultEdges = P.maxMultEdges :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.maxMultEdges_eq

/-- Subproblem invariant $\mathrm{Max}_{\mathrm{l}}$ lifted to `IsoClass`. -/
noncomputable def maxRootMultEdges (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.maxRootMultEdges) fun _ _ ⟨e⟩ ↦ e.maxRootMultEdges_eq

@[simp, grind =] theorem maxRootMultEdges_toIsoClass [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.maxRootMultEdges = P.maxRootMultEdges :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.maxRootMultEdges_eq

end IsoClass

/-- In any 1-vertex rooted tree-like multigraph, the root has no neighbors. -/
theorem not_adj_root_of_vertexCount_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) (v : V) : ¬P.graph.Adj P.root v := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← P.vertexCount_def]; omega)
  rw [Subsingleton.elim v P.root]
  exact P.graph.loopless.irrefl P.root

/-- For any 1-vertex rooted tree-like multigraph (Section 3.2, line 118),
$\mathrm{Max}_{\mathrm{v}}(P) = 0$. -/
theorem maxVertices_eq_zero_of_vertexCount_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) : P.maxVertices = 0 := by
  rw [P.maxVertices_def, ← Nat.le_zero]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [P.mem_rootNeighbors_iff] at hv
  exact (P.not_adj_root_of_vertexCount_eq_one h v hv).elim

/-- For any 1-vertex rooted tree-like multigraph (Section 3.2, line 118),
$\mathrm{Max}_{\mathrm{s}}(P) = 0$. -/
theorem maxSelfLoops_eq_zero_of_vertexCount_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) : P.maxSelfLoops = 0 := by
  rw [P.maxSelfLoops_def, ← Nat.le_zero]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  exact (P.not_adj_root_of_vertexCount_eq_one h v hv.1).elim

/-- For any 1-vertex rooted tree-like multigraph (Section 3.2, line 118),
$\mathrm{Max}_{\mathrm{m}}(P) = 0$. -/
theorem maxMultEdges_eq_zero_of_vertexCount_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) : P.maxMultEdges = 0 := by
  rw [P.maxMultEdges_def, ← Nat.le_zero]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  exact (P.not_adj_root_of_vertexCount_eq_one h v hv.1).elim

/-- For any 1-vertex rooted tree-like multigraph (Section 3.2, line 118),
$\mathrm{Max}_{\mathrm{l}}(P) = 0$. -/
theorem maxRootMultEdges_eq_zero_of_vertexCount_eq_one (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) : P.maxRootMultEdges = 0 := by
  rw [P.maxRootMultEdges_def, ← Nat.le_zero]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [Finset.mem_filter, P.mem_rootNeighbors_iff] at hv
  exact (P.not_adj_root_of_vertexCount_eq_one h v hv.1).elim

/-- Every finite rooted tree-like multigraph with $v(P) \ge 2$ has at least one neighbor of the
root $r_P$. -/
theorem exists_adj_root_of_two_le_vertexCount (P : RootedTreeMultigraph V) [Fintype V]
    (h : 2 ≤ P.vertexCount) : ∃ v : V, P.graph.Adj P.root v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← P.vertexCount_def]; omega)
  obtain ⟨w, hw⟩ := exists_ne P.root
  have hnot_nil : ¬(P.isTree.uniquePath P.root w).Nil := Walk.not_nil_of_ne hw.symm
  exact ⟨(P.isTree.uniquePath P.root w).snd, (P.isTree.uniquePath P.root w).adj_snd hnot_nil⟩

/-- When $v(P) \ge 2$, $\mathrm{Max}_{\mathrm{v}}(P) \ge 1$. -/
theorem maxVertices_pos_of_two_le_vertexCount (P : RootedTreeMultigraph V) [Fintype V]
    (h : 2 ≤ P.vertexCount) : 1 ≤ P.maxVertices := by
  obtain ⟨v, hv⟩ := P.exists_adj_root_of_two_le_vertexCount h
  exact (P.descendantVertexCount_pos v).trans (P.le_maxVertices_of_adj hv)

/-- For any finite rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{v}}(P) = 0$ iff
$v(P) = 1$. -/
@[simp] theorem maxVertices_eq_zero_iff (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxVertices = 0 ↔ P.vertexCount = 1 := by
  refine ⟨fun h0 ↦ ?_, P.maxVertices_eq_zero_of_vertexCount_eq_one⟩
  have hpos := P.vertexCount_pos
  by_contra hne
  have hmax := P.maxVertices_pos_of_two_le_vertexCount (by omega)
  omega

/-- **Simultaneous attainment of subproblem maxima**: in any finite rooted tree-like multigraph `P`
with $v(P) \ge 2$, there exists a root neighbor $v \in N(r_P)$ whose descendant subgraph $P_v$
simultaneously attains $v(P_v) = \mathrm{Max}_{\mathrm{v}}(P)$,
$s(P_v) = \mathrm{Max}_{\mathrm{s}}(P)$, $e(P_v) = \mathrm{Max}_{\mathrm{m}}(P)$, and
$e(r_P v) = \mathrm{Max}_{\mathrm{l}}(P)$. -/
theorem exists_adj_root_eq_max_of_two_le_vertexCount (P : RootedTreeMultigraph V) [Fintype V]
    (h : 2 ≤ P.vertexCount) :
    ∃ v : V, P.graph.Adj P.root v ∧
      P.descendantVertexCount v = P.maxVertices ∧
      P.descendantSelfLoops v = P.maxSelfLoops ∧
      P.descendantMultEdges v = P.maxMultEdges ∧
      P.rootEdgeMult v = P.maxRootMultEdges := by
  obtain ⟨v₀, hv₀⟩ := P.exists_adj_root_of_two_le_vertexCount h
  have hS₀ : P.rootNeighbors.Nonempty := ⟨v₀, P.mem_rootNeighbors_iff.mpr hv₀⟩
  obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := Finset.exists_mem_eq_sup P.rootNeighbors hS₀
    P.descendantVertexCount
  rw [← P.maxVertices_def] at hv₁_eq
  let S₁ := P.rootNeighbors.filter fun v ↦ P.descendantVertexCount v = P.maxVertices
  have hS₁ : S₁.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁_mem, hv₁_eq.symm⟩⟩
  obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ := Finset.exists_mem_eq_sup S₁ hS₁ P.descendantSelfLoops
  rw [← P.maxSelfLoops_def] at hv₂_eq
  have hv₂_f := Finset.mem_filter.mp hv₂_mem
  let S₂ := P.rootNeighbors.filter fun v ↦
    P.descendantVertexCount v = P.maxVertices ∧ P.descendantSelfLoops v = P.maxSelfLoops
  have hS₂ : S₂.Nonempty := ⟨v₂, Finset.mem_filter.mpr ⟨hv₂_f.1, hv₂_f.2, hv₂_eq.symm⟩⟩
  obtain ⟨v₃, hv₃_mem, hv₃_eq⟩ := Finset.exists_mem_eq_sup S₂ hS₂ P.descendantMultEdges
  rw [← P.maxMultEdges_def] at hv₃_eq
  have hv₃_f := Finset.mem_filter.mp hv₃_mem
  let S₃ := P.rootNeighbors.filter fun v ↦
    P.descendantVertexCount v = P.maxVertices ∧
      P.descendantSelfLoops v = P.maxSelfLoops ∧ P.descendantMultEdges v = P.maxMultEdges
  have hS₃ : S₃.Nonempty :=
    ⟨v₃, Finset.mem_filter.mpr ⟨hv₃_f.1, hv₃_f.2.1, hv₃_f.2.2, hv₃_eq.symm⟩⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_sup S₃ hS₃ P.rootEdgeMult
  rw [← P.maxRootMultEdges_def] at hv_eq
  have hv_f := Finset.mem_filter.mp hv_mem
  exact ⟨v, P.mem_rootNeighbors_iff.mp hv_f.1, hv_f.2.1, hv_f.2.2.1, hv_f.2.2.2, hv_eq.symm⟩

/-- Every root neighbor `v` has descendant vertex count $v(P_v) \le v(P) - 1$. -/
theorem descendantVertexCount_le_vertexCount_sub_one (P : RootedTreeMultigraph V) [Fintype V]
    {v : V} (hv : P.graph.Adj P.root v) :
    P.descendantVertexCount v ≤ P.vertexCount - 1 := by
  classical
  have hlt : Fintype.card (P.isTree.sector P.root v) < Fintype.card V :=
    P.isTree.sectorGraph_card_lt hv.ne.symm
  rw [← P.descendantSubgraph_vertexCount v, vertexCount_def, P.vertexCount_def]
  omega

/-- In any finite rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{v}}(P) \le v(P) - 1$. -/
theorem maxVertices_le_vertexCount_sub_one (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxVertices ≤ P.vertexCount - 1 := by
  rw [P.maxVertices_def]
  refine Finset.sup_le fun v hv ↦ ?_
  rw [P.mem_rootNeighbors_iff] at hv
  exact P.descendantVertexCount_le_vertexCount_sub_one hv

/-- For any vertex `v`, the descendant subgraph $P_v$ has at most $s(P)$ self-loops. -/
theorem descendantSelfLoops_le (P : RootedTreeMultigraph V) [Fintype V] (v : V) :
    P.descendantSelfLoops v ≤ P.totalSelfLoops := by
  classical
  rw [← P.descendantSubgraph_totalSelfLoops v, totalSelfLoops_def, P.totalSelfLoops_def]
  let ι : P.isTree.sector P.root v ↪ V := Function.Embedding.subtype _
  have hmap : (∑ x : P.isTree.sector P.root v, P.selfLoops x.1) =
      ∑ u ∈ Finset.univ.map ι, P.selfLoops u :=
    (Finset.sum_map Finset.univ ι P.selfLoops).symm
  change (∑ x : P.isTree.sector P.root v, P.selfLoops x.1) ≤ ∑ u : V, P.selfLoops u
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- In any finite rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{s}}(P) \le s(P)$. -/
theorem maxSelfLoops_le_totalSelfLoops (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxSelfLoops ≤ P.totalSelfLoops := by
  rw [P.maxSelfLoops_def]
  exact Finset.sup_le fun v _ ↦ P.descendantSelfLoops_le v

/-- For any root neighbor `v`, $e(P_v) + e(r_P v) \le e(P)$. -/
theorem descendantMultEdges_add_rootEdgeMult_le (P : RootedTreeMultigraph V) [Fintype V] {v : V}
    (hv : P.graph.Adj P.root v) :
    P.descendantMultEdges v + P.rootEdgeMult v ≤ P.totalMultEdges := by
  classical
  rw [← P.descendantSubgraph_totalMultEdges v, totalMultEdges_def, P.rootEdgeMult_def,
    P.totalMultEdges_def]
  let ι : Sym2 (P.isTree.sector P.root v) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hnotMem : s(P.root, v) ∉
      (Finset.univ : Finset (Sym2 (P.isTree.sector P.root v))).map ι := by
    rw [Finset.mem_map]
    rintro ⟨z, -, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      have hchild : P.isTree.IsChild P.root P.root v := ⟨hv, P.isTree.isAncestor_root P.root v⟩
      have hroot_notMem : P.root ∉ P.isTree.sector P.root v :=
        P.isTree.notMem_sector_of_isChild hchild
      change s(x.1, y.1) = s(P.root, v) at hz
      rcases Sym2.eq_iff.mp hz with ⟨hx, _⟩ | ⟨_, hy⟩
      · have hmem : x.1 ∈ P.isTree.sector P.root v := x.2
        rw [hx] at hmem; exact hroot_notMem hmem
      · have hmem : y.1 ∈ P.isTree.sector P.root v := y.2
        rw [hy] at hmem; exact hroot_notMem hmem
  have hsum : (∑ z : Sym2 (P.isTree.sector P.root v), P.edgeMult (z.map Subtype.val)) +
      P.edgeMult s(P.root, v) = ∑ e ∈ insert s(P.root, v) (Finset.univ.map ι), P.edgeMult e := by
    rw [Finset.sum_insert hnotMem, add_comm]
    congr 1
    exact (Finset.sum_map Finset.univ ι P.edgeMult).symm
  change (∑ z : Sym2 (P.isTree.sector P.root v), P.edgeMult (z.map Subtype.val)) +
      P.edgeMult s(P.root, v) ≤ ∑ e : Sym2 V, P.edgeMult e
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- In any finite rooted tree-like multigraph `P`,
$\mathrm{Max}_{\mathrm{m}}(P) + \mathrm{Max}_{\mathrm{l}}(P) \le e(P)$. -/
theorem maxMultEdges_add_maxRootMultEdges_le_totalMultEdges (P : RootedTreeMultigraph V)
    [Fintype V] :
    P.maxMultEdges + P.maxRootMultEdges ≤ P.totalMultEdges := by
  have hpos := P.vertexCount_pos
  by_cases h1 : P.vertexCount = 1
  · rw [P.maxMultEdges_eq_zero_of_vertexCount_eq_one h1,
      P.maxRootMultEdges_eq_zero_of_vertexCount_eq_one h1]
    exact Nat.zero_le _
  · obtain ⟨v, hv, -, -, hm, hl⟩ := P.exists_adj_root_eq_max_of_two_le_vertexCount (by omega)
    rw [← hm, ← hl]
    exact P.descendantMultEdges_add_rootEdgeMult_le hv

/-- In any finite rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{m}}(P) \le e(P)$. -/
theorem maxMultEdges_le_totalMultEdges (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxMultEdges ≤ P.totalMultEdges :=
  le_trans (Nat.le_add_right _ _) P.maxMultEdges_add_maxRootMultEdges_le_totalMultEdges

/-- In any finite rooted tree-like multigraph `P`, $\mathrm{Max}_{\mathrm{l}}(P) \le e(P)$. -/
theorem maxRootMultEdges_le_totalMultEdges (P : RootedTreeMultigraph V) [Fintype V] :
    P.maxRootMultEdges ≤ P.totalMultEdges :=
  le_trans (Nat.le_add_left _ _) P.maxMultEdges_add_maxRootMultEdges_le_totalMultEdges

namespace IsoClass

theorem maxVertices_eq_zero_of_vertexCount_eq_one {c : IsoClass} (h : c.vertexCount = 1) :
    c.maxVertices = 0 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  rw [maxVertices_toIsoClass]; exact P.maxVertices_eq_zero_of_vertexCount_eq_one h

theorem maxSelfLoops_eq_zero_of_vertexCount_eq_one {c : IsoClass} (h : c.vertexCount = 1) :
    c.maxSelfLoops = 0 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  rw [maxSelfLoops_toIsoClass]; exact P.maxSelfLoops_eq_zero_of_vertexCount_eq_one h

theorem maxMultEdges_eq_zero_of_vertexCount_eq_one {c : IsoClass} (h : c.vertexCount = 1) :
    c.maxMultEdges = 0 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  rw [maxMultEdges_toIsoClass]; exact P.maxMultEdges_eq_zero_of_vertexCount_eq_one h

theorem maxRootMultEdges_eq_zero_of_vertexCount_eq_one {c : IsoClass} (h : c.vertexCount = 1) :
    c.maxRootMultEdges = 0 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  rw [maxRootMultEdges_toIsoClass]; exact P.maxRootMultEdges_eq_zero_of_vertexCount_eq_one h

@[simp] theorem maxVertices_eq_zero_iff (c : IsoClass) : c.maxVertices = 0 ↔ c.vertexCount = 1 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp

theorem maxVertices_pos_of_two_le_vertexCount {c : IsoClass} (h : 2 ≤ c.vertexCount) :
    1 ≤ c.maxVertices := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass] at h
  rw [maxVertices_toIsoClass]; exact P.maxVertices_pos_of_two_le_vertexCount h

theorem maxVertices_le_vertexCount_sub_one (c : IsoClass) : c.maxVertices ≤ c.vertexCount - 1 := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simpa using P.maxVertices_le_vertexCount_sub_one

theorem maxSelfLoops_le_totalSelfLoops (c : IsoClass) : c.maxSelfLoops ≤ c.totalSelfLoops := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simpa using P.maxSelfLoops_le_totalSelfLoops

theorem maxMultEdges_add_maxRootMultEdges_le_totalMultEdges (c : IsoClass) :
    c.maxMultEdges + c.maxRootMultEdges ≤ c.totalMultEdges := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  simpa using P.maxMultEdges_add_maxRootMultEdges_le_totalMultEdges

theorem maxMultEdges_le_totalMultEdges (c : IsoClass) : c.maxMultEdges ≤ c.totalMultEdges := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simpa using P.maxMultEdges_le_totalMultEdges

theorem maxRootMultEdges_le_totalMultEdges (c : IsoClass) :
    c.maxRootMultEdges ≤ c.totalMultEdges := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simpa using P.maxRootMultEdges_le_totalMultEdges

end IsoClass

end SubproblemMaxima

/-! ### 2. Counterexample to Lines 112–113 Unfiltered Display Formulas -/

section CounterexampleMaxMultEdges

private def maxMultParentFin5 (v : Fin 5) : Fin 5 :=
  ![0, 0, 1, 0, 3] v

private lemma maxMultParentFin5_lt {v : Fin 5} (hv : v ≠ 0) :
    maxMultParentFin5 v < v := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> decide
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hv
  all_goals decide

private def maxMultGraphFin5 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (maxMultParentFin5 u = v ∨ maxMultParentFin5 v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel maxMultGraphFin5.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (maxMultParentFin5 u = v ∨ maxMultParentFin5 v = u)))

private lemma isTree_maxMultGraphFin5 : maxMultGraphFin5.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fin 5, maxMultGraphFin5.Reachable 0 v := by
    intro v
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v.val = k := ⟨v.val, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl 0
      · have hlt : maxMultParentFin5 v < v := maxMultParentFin5_lt hv
        have hr : maxMultGraphFin5.Reachable 0 (maxMultParentFin5 v) :=
          ih (maxMultParentFin5 v).val (hk ▸ hlt) (maxMultParentFin5 v) rfl
        exact hr.trans (Adj.reachable ⟨Fin.ne_of_lt hlt, Or.inr rfl⟩)
  refine ⟨{ preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨0⟩ }, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
  decide

/-- Concrete 5-vertex rooted tree-like multigraph on `Fin 5` (root `0`, branch `0-1-2` with `1`
self-loop on `1`, branch `0-3-4` with `1` additional multiple edge on `s(3, 4)`), refuting the
unedited line 112 display formula for $\mathrm{Max}_{\mathrm{m}}$ that omits
$s(P_v) = \mathrm{Max}_{\mathrm{s}}(P)$. -/
def counterexampleMaxMultFin5 : RootedTreeMultigraph (Fin 5) where
  graph := maxMultGraphFin5
  isTree := isTree_maxMultGraphFin5
  root := 0
  selfLoops v := if v = 1 then 1 else 0
  edgeMult e := if e = s((3 : Fin 5), 4) then 1 else 0
  edgeMult_eq_zero_of_not_adj u v h := by
    split_ifs with heq
    · exfalso; apply h
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl

private lemma counterexampleMaxMultFin5_isAncestor_iff (u v : Fin 5) :
    counterexampleMaxMultFin5.isTree.IsAncestor counterexampleMaxMultFin5.root u v ↔
      u = 0 ∨ u = v ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) := by
  change u ∈ (isTree_maxMultGraphFin5.uniquePath 0 v).support ↔ _
  have e01 : maxMultGraphFin5.Adj 0 1 := by decide
  have e12 : maxMultGraphFin5.Adj 1 2 := by decide
  have e03 : maxMultGraphFin5.Adj 0 3 := by decide
  have e34 : maxMultGraphFin5.Adj 3 4 := by decide
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> decide
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> decide
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [isTree_maxMultGraphFin5.uniquePath_self]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 .nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
    rw [← isTree_maxMultGraphFin5.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 (Walk.cons e12 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_maxMultGraphFin5.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e03 .nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
    rw [← isTree_maxMultGraphFin5.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e03 (Walk.cons e34 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_maxMultGraphFin5.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Refutation of the literal line 112 display for $\mathrm{Max}_{\mathrm{m}}(P)$**: on
`counterexampleMaxMultFin5`, $\mathrm{Max}_{\mathrm{v}} = 2$, $\mathrm{Max}_{\mathrm{s}} = 1$, and
the true hierarchical $\mathrm{Max}_{\mathrm{m}}$ equals `0`, whereas omitting the filter
$s(P_v) = \mathrm{Max}_{\mathrm{s}}(P)$ gives `1 ≠ 0`. -/
theorem counterexample_maxMultEdges_omitted_maxSelfLoops :
    counterexampleMaxMultFin5.maxVertices = 2 ∧
      counterexampleMaxMultFin5.maxSelfLoops = 1 ∧
      counterexampleMaxMultFin5.maxMultEdges = 0 ∧
      (counterexampleMaxMultFin5.rootNeighbors.filter fun v ↦
        counterexampleMaxMultFin5.descendantVertexCount v =
          counterexampleMaxMultFin5.maxVertices).sup
        counterexampleMaxMultFin5.descendantMultEdges = 1 := by
  classical
  set P := counterexampleMaxMultFin5
  have hnb : P.rootNeighbors = {1, 3} := by
    ext v; rw [mem_rootNeighbors_iff]
    change maxMultGraphFin5.Adj 0 v ↔ v ∈ ({1, 3} : Finset (Fin 5))
    fin_cases v <;> decide
  have hv1 : P.descendantVertexCount 1 = 2 := by
    rw [← P.descendantSubgraph_vertexCount 1, vertexCount_def]
    have hcard : Fintype.card (P.isTree.sector P.root 1) =
        (Finset.univ.filter fun v : Fin 5 ↦
          (1 : Fin 5) = 0 ∨ (1 : Fin 5) = v ∨ (1 : Fin 5) = 1 ∧ v = 2 ∨
          (1 : Fin 5) = 3 ∧ v = 4).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      rw [IsTree.mem_sector_iff, counterexampleMaxMultFin5_isAncestor_iff]
    rw [hcard]; decide
  have hv3 : P.descendantVertexCount 3 = 2 := by
    rw [← P.descendantSubgraph_vertexCount 3, vertexCount_def]
    have hcard : Fintype.card (P.isTree.sector P.root 3) =
        (Finset.univ.filter fun v : Fin 5 ↦
          (3 : Fin 5) = 0 ∨ (3 : Fin 5) = v ∨ (3 : Fin 5) = 1 ∧ v = 2 ∨
          (3 : Fin 5) = 3 ∧ v = 4).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      rw [IsTree.mem_sector_iff, counterexampleMaxMultFin5_isAncestor_iff]
    rw [hcard]; decide
  have hs1 : P.descendantSelfLoops 1 = 1 := by
    rw [← P.descendantSubgraph_totalSelfLoops 1, totalSelfLoops_def]
    have h1 : (1 : Fin 5) ∈ P.isTree.sector P.root 1 := by
      rw [IsTree.mem_sector_iff, counterexampleMaxMultFin5_isAncestor_iff]; decide
    refine (Fintype.sum_eq_single ⟨1, h1⟩ fun x hx ↦ ?_).trans rfl
    have hne : x.1 ≠ 1 := fun h ↦ hx (Subtype.ext h)
    change (if x.1 = 1 then 1 else 0) = 0; simp [hne]
  have hs3 : P.descendantSelfLoops 3 = 0 := by
    rw [← P.descendantSubgraph_totalSelfLoops 3, totalSelfLoops_def, Finset.sum_eq_zero_iff]
    intro x _
    have hx := (counterexampleMaxMultFin5_isAncestor_iff 3 x.1).mp
      (P.isTree.mem_sector_iff.mp x.2)
    have hne : x.1 ≠ 1 := by
      intro heq; rw [heq] at hx; exact absurd hx (by decide)
    change (if x.1 = 1 then 1 else 0) = 0; simp [hne]
  have hm1 : P.descendantMultEdges 1 = 0 := by
    rw [← P.descendantSubgraph_totalMultEdges 1, totalMultEdges_def, Finset.sum_eq_zero_iff]
    intro z _; induction z using Sym2.ind with
    | _ x y =>
      have hx := (counterexampleMaxMultFin5_isAncestor_iff 1 x.1).mp
        (P.isTree.mem_sector_iff.mp x.2)
      have hx3 : x.1 ≠ 3 := by
        intro heq; rw [heq] at hx; exact absurd hx (by decide)
      have hx4 : x.1 ≠ 4 := by
        intro heq; rw [heq] at hx; exact absurd hx (by decide)
      change (if s(x.1, y.1) = s((3 : Fin 5), 4) then 1 else 0) = 0
      split_ifs with heq
      · rcases Sym2.eq_iff.mp heq with ⟨h3, _⟩ | ⟨h4, _⟩
        · exact (hx3 h3).elim
        · exact (hx4 h4).elim
      · rfl
  have hm3 : P.descendantMultEdges 3 = 1 := by
    rw [← P.descendantSubgraph_totalMultEdges 3, totalMultEdges_def]
    have h3 : (3 : Fin 5) ∈ P.isTree.sector P.root 3 := by
      rw [P.isTree.mem_sector_iff, counterexampleMaxMultFin5_isAncestor_iff]; decide
    have h4 : (4 : Fin 5) ∈ P.isTree.sector P.root 3 := by
      rw [P.isTree.mem_sector_iff, counterexampleMaxMultFin5_isAncestor_iff]; decide
    refine (Fintype.sum_eq_single s(⟨3, h3⟩, ⟨4, h4⟩) fun z hz ↦ ?_).trans ?_
    · induction z using Sym2.ind with
      | _ x y =>
        change (if s(x.1, y.1) = s((3 : Fin 5), 4) then 1 else 0) = 0
        split_ifs with heq
        · exfalso; apply hz; apply Sym2.eq_iff.mpr
          rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
          · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
        · rfl
    · change (if s((3 : Fin 5), 4) = s((3 : Fin 5), 4) then 1 else 0) = 1; simp
  have hmv : P.maxVertices = 2 := by
    rw [P.maxVertices_def, hnb]; simp [Finset.sup_insert, hv1, hv3]
  have hms : P.maxSelfLoops = 1 := by
    rw [P.maxSelfLoops_def, hnb]; simp [Finset.filter_insert, hmv, hv1, hv3, hs1, hs3]
  have hmm : P.maxMultEdges = 0 := by
    rw [P.maxMultEdges_def, hnb]; simp [Finset.filter_insert, hmv, hms, hv1, hv3, hs1, hs3, hm1]
  have hbad : (P.rootNeighbors.filter fun v ↦ P.descendantVertexCount v = P.maxVertices).sup
      P.descendantMultEdges = 1 := by
    rw [hnb]
    simp only [Finset.filter_insert, Finset.filter_singleton, hmv, hv1, hv3, ↓reduceIte,
      Finset.sup_insert, Finset.sup_singleton, hm1, hm3]
    decide
  exact ⟨hmv, hms, hmm, hbad⟩

end CounterexampleMaxMultEdges

/-! ### 3. Enumeration Space $\mathcal{P}(n, s, m)$, $p(n, s, m)$, and Base Cases -/

section EnumerationSpace

private abbrev BoundedFinMultigraph (n s m : ℕ) : Type :=
  {P : RootedTreeMultigraph (Fin n) //
    (∀ v : Fin n, P.selfLoops v ≤ s) ∧ (∀ e : Sym2 (Fin n), P.edgeMult e ≤ m)}

private instance instFiniteBoundedFinMultigraph (n s m : ℕ) :
    Finite (BoundedFinMultigraph n s m) := by
  let encode : BoundedFinMultigraph n s m →
      SimpleGraph (Fin n) × Fin n × (Fin n → Fin (s + 1)) × (Sym2 (Fin n) → Fin (m + 1)) :=
    fun P ↦ (P.1.graph, P.1.root,
      fun v ↦ ⟨P.1.selfLoops v, Nat.lt_succ_of_le (P.2.1 v)⟩,
      fun e ↦ ⟨P.1.edgeMult e, Nat.lt_succ_of_le (P.2.2 e)⟩)
  refine Finite.of_injective encode fun P Q h ↦ ?_
  have h1 : P.1.graph = Q.1.graph := congrArg Prod.fst h
  have h2 : P.1.root = Q.1.root := congrArg (Prod.fst ∘ Prod.snd) h
  have h3 : P.1.selfLoops = Q.1.selfLoops := funext fun v ↦
    congrArg Fin.val (congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h) v)
  have h4 : P.1.edgeMult = Q.1.edgeMult := funext fun e ↦
    congrArg Fin.val (congrFun (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h) e)
  exact Subtype.ext (RootedTreeMultigraph.ext h1 h2 h3 h4)

/-- For any natural numbers `n s m`, the set of isomorphism classes of rooted tree-like multigraphs
with `n` vertices, `s` self-loops, and `m` multiple edges is finite. -/
theorem finite_setOf_isoClass (n s m : ℕ) :
    {c : IsoClass |
      c.vertexCount = n ∧ c.totalSelfLoops = s ∧ c.totalMultEdges = m}.Finite := by
  refine (Set.finite_range (fun P : BoundedFinMultigraph n s m ↦ P.1.toIsoClass)).subset ?_
  rintro c ⟨hn, hs, hm⟩
  obtain ⟨P, rfl⟩ := IsoClass.exists_rep_of_vertexCount_eq hn
  rw [IsoClass.totalSelfLoops_toIsoClass] at hs
  rw [IsoClass.totalMultEdges_toIsoClass] at hm
  refine ⟨⟨P, fun v ↦ ?_, fun e ↦ ?_⟩, rfl⟩
  · rw [← hs, P.totalSelfLoops_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  · rw [← hm, P.totalMultEdges_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)

/-- The finite set $\mathcal{P}(n, s, m)$ of all mutually non-isomorphic rooted tree-like
multigraphs with `n` vertices, `s` self-loops, and `m` multiple edges (Section 2, line 90). -/
noncomputable def isoClassFinset (n s m : ℕ) : Finset IsoClass :=
  (finite_setOf_isoClass n s m).toFinset

@[simp, grind =] theorem mem_isoClassFinset_iff {n s m : ℕ} {c : IsoClass} :
    c ∈ isoClassFinset n s m ↔
      c.vertexCount = n ∧ c.totalSelfLoops = s ∧ c.totalMultEdges = m :=
  Set.Finite.mem_toFinset _

/-- The number $p(n, s, m) = |\mathcal{P}(n, s, m)|$ of mutually non-isomorphic rooted tree-like
multigraphs with `n` vertices, `s` self-loops, and `m` multiple edges (Section 2, line 90). -/
noncomputable def count (n s m : ℕ) : ℕ :=
  (isoClassFinset n s m).card

theorem count_def (n s m : ℕ) : count n s m = (isoClassFinset n s m).card := by
  unfold count; rfl

/-- Boundary case $n = 0$ (Section 3, line 94): $\mathcal{P}(0, s, m) = \emptyset$. -/
@[simp] theorem isoClassFinset_zero_left (s m : ℕ) : isoClassFinset 0 s m = ∅ := by
  ext c
  simp only [mem_isoClassFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hn; have hpos := c.vertexCount_pos; omega

/-- Boundary case $n = 0$ (Section 3, line 94): $p(0, s, m) = 0$. -/
@[simp] theorem count_zero_left (s m : ℕ) : count 0 s m = 0 := by
  rw [count_def, isoClassFinset_zero_left, Finset.card_empty]

/-- The canonical 1-vertex rooted tree-like multigraph on `Fin 1` with `s` self-loops on `0`. -/
def singleVertexMultigraph (s : ℕ) : RootedTreeMultigraph (Fin 1) where
  graph := starGraph (0 : Fin 1)
  isTree := isTree_starGraph (0 : Fin 1)
  root := 0
  selfLoops _ := s
  edgeMult _ := 0
  edgeMult_eq_zero_of_not_adj _ _ _ := rfl

@[simp] theorem singleVertexMultigraph_vertexCount (s : ℕ) :
    (singleVertexMultigraph s).vertexCount = 1 :=
  rfl

@[simp] theorem singleVertexMultigraph_totalSelfLoops (s : ℕ) :
    (singleVertexMultigraph s).totalSelfLoops = s := by
  rw [totalSelfLoops_def,
    Fintype.sum_eq_single (0 : Fin 1) (fun v hv ↦ (hv (Subsingleton.elim v 0)).elim)]
  rfl

@[simp] theorem singleVertexMultigraph_totalMultEdges (s : ℕ) :
    (singleVertexMultigraph s).totalMultEdges = 0 := by
  rw [totalMultEdges_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl

/-- In any 1-vertex rooted tree-like multigraph `P`, all vertices equal `P.root`. -/
theorem eq_root_of_vertexCount_eq_one {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (h : P.vertexCount = 1) (v : V) : v = P.root := by
  have : Subsingleton V :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← P.vertexCount_def]; omega)
  exact Subsingleton.elim v P.root

/-- Any 1-vertex rooted tree-like multigraph has `0` multiple edges ($e(P) = 0$). -/
theorem totalMultEdges_eq_zero_of_vertexCount_eq_one {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] (h : P.vertexCount = 1) : P.totalMultEdges = 0 := by
  rw [P.totalMultEdges_def, Finset.sum_eq_zero_iff]
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
    rw [P.eq_root_of_vertexCount_eq_one h u, P.eq_root_of_vertexCount_eq_one h v, P.edgeMult_diag]

/-- In any 1-vertex rooted tree-like multigraph `P`, $s(P) = s(r_P)$. -/
theorem totalSelfLoops_eq_selfLoops_root_of_vertexCount_eq_one {V : Type*}
    (P : RootedTreeMultigraph V) [Fintype V] (h : P.vertexCount = 1) :
    P.totalSelfLoops = P.selfLoops P.root := by
  rw [P.totalSelfLoops_def,
    Fintype.sum_eq_single P.root (fun v hv ↦ (hv (P.eq_root_of_vertexCount_eq_one h v)).elim)]

/-- Every 1-vertex rooted tree-like multigraph `P` with `P.totalSelfLoops = s` is canonically
isomorphic to `singleVertexMultigraph s`. -/
def isoSingleVertexMultigraph {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] {s : ℕ}
    (hn : P.vertexCount = 1) (hs : P.totalSelfLoops = s) : P.Iso (singleVertexMultigraph s) where
  toTreeRootedIso :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ P.root
      left_inv := fun v ↦ (P.eq_root_of_vertexCount_eq_one hn v).symm
      right_inv := fun i ↦ Subsingleton.elim _ i
      map_rel_iff' := fun {u v} ↦ by
        rw [P.eq_root_of_vertexCount_eq_one hn u, P.eq_root_of_vertexCount_eq_one hn v]
        exact ⟨fun h ↦ ((singleVertexMultigraph s).graph.loopless.irrefl 0 h).elim,
          fun h ↦ (P.graph.loopless.irrefl P.root h).elim⟩
      map_root' := rfl }
  map_selfLoops' v := by
    change s = P.selfLoops v
    rw [P.eq_root_of_vertexCount_eq_one hn v,
      ← P.totalSelfLoops_eq_selfLoops_root_of_vertexCount_eq_one hn, hs]
  map_edgeMult' u v := by
    change 0 = P.edgeMult s(u, v)
    rw [P.eq_root_of_vertexCount_eq_one hn u, P.eq_root_of_vertexCount_eq_one hn v, P.edgeMult_diag]

/-- For any $s \ge 0$, $\mathcal{P}(1, s, 0) = \{[\text{singleVertexMultigraph } s]\}$. -/
theorem isoClassFinset_one_zero (s : ℕ) :
    isoClassFinset 1 s 0 = {(singleVertexMultigraph s).toIsoClass} := by
  ext c
  rw [Finset.mem_singleton, mem_isoClassFinset_iff]
  constructor
  · rintro ⟨hn, hs, _⟩
    obtain ⟨n, P, rfl⟩ := c.exists_rep
    rw [IsoClass.vertexCount_toIsoClass] at hn
    rw [IsoClass.totalSelfLoops_toIsoClass] at hs
    exact (toIsoClass_eq_iff _ _).mpr ⟨P.isoSingleVertexMultigraph hn hs⟩
  · rintro rfl; simp

/-- For any $s \ge 0$, $p(1, s, 0) = 1$. -/
@[simp] theorem count_one_zero (s : ℕ) : count 1 s 0 = 1 := by
  rw [count_def, isoClassFinset_one_zero, Finset.card_singleton]

/-- Base case $p(1, 0, 0) = 1$. -/
theorem count_one_zero_zero : count 1 0 0 = 1 :=
  count_one_zero 0

/-- For any $s \ge 0$ and $m \ge 1$, $\mathcal{P}(1, s, m) = \emptyset$. -/
theorem isoClassFinset_one_of_pos (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    isoClassFinset 1 s m = ∅ := by
  ext c
  simp only [mem_isoClassFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hn _ hmult
  obtain ⟨n, P, rfl⟩ := c.exists_rep
  rw [IsoClass.vertexCount_toIsoClass] at hn
  rw [IsoClass.totalMultEdges_toIsoClass, P.totalMultEdges_eq_zero_of_vertexCount_eq_one hn]
    at hmult
  omega

/-- For any $s \ge 0$ and $m \ge 1$, $p(1, s, m) = 0$. -/
theorem count_one_of_pos (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : count 1 s m = 0 := by
  rw [count_def, isoClassFinset_one_of_pos s hm, Finset.card_empty]

/-- **Refutation of Section 3 line 94**: the paper writes $p(1, s, m) = 0$ for any $s \ge 1$ or
$m \ge 1$, which is false when $s \ge 1$ and $m = 0$ since `count 1 1 0 = 1 ≠ 0`. -/
theorem counterexample_intro_count_one_one_zero :
    count 1 1 0 = 1 ∧ count 1 1 0 ≠ 0 :=
  ⟨count_one_zero 1, by simp⟩

end EnumerationSpace

/-! ### 4. Section 3.2 Subproblem Families and Cardinalities -/

section SubproblemFamilies

/-- The subproblem family $\mathcal{P}(n, s, m, f_{\le}, g_{\le}, h_{\le}, k_{\le})$ (Section 3.2,
lines 125–131). -/
noncomputable def subproblemLeLeLeLe (n s m f g h k : ℕ) : Finset IsoClass := by
  classical
  exact (isoClassFinset n s m).filter fun c ↦
    c.maxVertices ≤ f ∧ c.maxSelfLoops ≤ g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k

@[simp, grind =] theorem mem_subproblemLeLeLeLe_iff {n s m f g h k : ℕ} {c : IsoClass} :
    c ∈ subproblemLeLeLeLe n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        c.maxVertices ≤ f ∧ c.maxSelfLoops ≤ g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k := by
  classical unfold subproblemLeLeLeLe; exact Finset.mem_filter

/-- The cardinality $p(n, s, m, f_{\le}, g_{\le}, h_{\le}, k_{\le}) =
|\mathcal{P}(n, s, m, f_{\le}, g_{\le}, h_{\le}, k_{\le})|$ (Section 3.3, line 304). -/
noncomputable def countLeLeLeLe (n s m f g h k : ℕ) : ℕ :=
  (subproblemLeLeLeLe n s m f g h k).card

theorem countLeLeLeLe_def (n s m f g h k : ℕ) :
    countLeLeLeLe n s m f g h k = (subproblemLeLeLeLe n s m f g h k).card := by
  unfold countLeLeLeLe; rfl

/-- The subproblem family $\mathcal{P}(n, s, m, f_{=}, g_{\le}, h_{\le}, k_{\le})$ (Section 3.2,
lines 157–159). -/
noncomputable def subproblemEqLeLeLe (n s m f g h k : ℕ) : Finset IsoClass := by
  classical
  exact (isoClassFinset n s m).filter fun c ↦
    c.maxVertices = f ∧ c.maxSelfLoops ≤ g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k

@[simp, grind =] theorem mem_subproblemEqLeLeLe_iff {n s m f g h k : ℕ} {c : IsoClass} :
    c ∈ subproblemEqLeLeLe n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        c.maxVertices = f ∧ c.maxSelfLoops ≤ g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k := by
  classical unfold subproblemEqLeLeLe; exact Finset.mem_filter

theorem subproblemEqLeLeLe_eq_filter (n s m f g h k : ℕ) :
    subproblemEqLeLeLe n s m f g h k =
      (subproblemLeLeLeLe n s m f g h k).filter fun c ↦ c.maxVertices = f := by
  ext c; simp only [Finset.mem_filter, mem_subproblemEqLeLeLe_iff, mem_subproblemLeLeLeLe_iff]
  refine ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, le_of_eq h1, h2, h3, h4⟩, h1⟩,
    fun ⟨⟨h, _, h2, h3, h4⟩, h1⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩

/-- The cardinality $p(n, s, m, f_{=}, g_{\le}, h_{\le}, k_{\le})$. -/
noncomputable def countEqLeLeLe (n s m f g h k : ℕ) : ℕ :=
  (subproblemEqLeLeLe n s m f g h k).card

theorem countEqLeLeLe_def (n s m f g h k : ℕ) :
    countEqLeLeLe n s m f g h k = (subproblemEqLeLeLe n s m f g h k).card := by
  unfold countEqLeLeLe; rfl

/-- The subproblem family $\mathcal{P}(n, s, m, f_{=}, g_{=}, h_{\le}, k_{\le})$ (Section 3.2,
lines 178–180). -/
noncomputable def subproblemEqEqLeLe (n s m f g h k : ℕ) : Finset IsoClass := by
  classical
  exact (isoClassFinset n s m).filter fun c ↦
    c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k

@[simp, grind =] theorem mem_subproblemEqEqLeLe_iff {n s m f g h k : ℕ} {c : IsoClass} :
    c ∈ subproblemEqEqLeLe n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges ≤ h ∧ c.maxRootMultEdges ≤ k := by
  classical unfold subproblemEqEqLeLe; exact Finset.mem_filter

theorem subproblemEqEqLeLe_eq_filter (n s m f g h k : ℕ) :
    subproblemEqEqLeLe n s m f g h k =
      (subproblemEqLeLeLe n s m f g h k).filter fun c ↦ c.maxSelfLoops = g := by
  ext c; simp only [Finset.mem_filter, mem_subproblemEqEqLeLe_iff, mem_subproblemEqLeLeLe_iff]
  refine ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, h1, le_of_eq h2, h3, h4⟩, h2⟩,
    fun ⟨⟨h, h1, _, h3, h4⟩, h2⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩

/-- The cardinality $p(n, s, m, f_{=}, g_{=}, h_{\le}, k_{\le})$. -/
noncomputable def countEqEqLeLe (n s m f g h k : ℕ) : ℕ :=
  (subproblemEqEqLeLe n s m f g h k).card

theorem countEqEqLeLe_def (n s m f g h k : ℕ) :
    countEqEqLeLe n s m f g h k = (subproblemEqEqLeLe n s m f g h k).card := by
  unfold countEqEqLeLe; rfl

/-- The subproblem family $\mathcal{P}(n, s, m, f_{=}, g_{=}, h_{=}, k_{\le})$ (Section 3.2,
lines 200–202). -/
noncomputable def subproblemEqEqEqLe (n s m f g h k : ℕ) : Finset IsoClass := by
  classical
  exact (isoClassFinset n s m).filter fun c ↦
    c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges = h ∧ c.maxRootMultEdges ≤ k

@[simp, grind =] theorem mem_subproblemEqEqEqLe_iff {n s m f g h k : ℕ} {c : IsoClass} :
    c ∈ subproblemEqEqEqLe n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges = h ∧ c.maxRootMultEdges ≤ k := by
  classical unfold subproblemEqEqEqLe; exact Finset.mem_filter

theorem subproblemEqEqEqLe_eq_filter (n s m f g h k : ℕ) :
    subproblemEqEqEqLe n s m f g h k =
      (subproblemEqEqLeLe n s m f g h k).filter fun c ↦ c.maxMultEdges = h := by
  ext c; simp only [Finset.mem_filter, mem_subproblemEqEqEqLe_iff, mem_subproblemEqEqLeLe_iff]
  refine ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, h1, h2, le_of_eq h3, h4⟩, h3⟩,
    fun ⟨⟨h, h1, h2, _, h4⟩, h3⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩

/-- The cardinality $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{\le})$. -/
noncomputable def countEqEqEqLe (n s m f g h k : ℕ) : ℕ :=
  (subproblemEqEqEqLe n s m f g h k).card

theorem countEqEqEqLe_def (n s m f g h k : ℕ) :
    countEqEqEqLe n s m f g h k = (subproblemEqEqEqLe n s m f g h k).card := by
  unfold countEqEqEqLe; rfl

/-- The subproblem family $\mathcal{P}(n, s, m, f_{=}, g_{=}, h_{=}, k_{=})$ (Section 3.2,
lines 222–224). -/
noncomputable def subproblemEqEqEqEq (n s m f g h k : ℕ) : Finset IsoClass := by
  classical
  exact (isoClassFinset n s m).filter fun c ↦
    c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges = h ∧ c.maxRootMultEdges = k

@[simp, grind =] theorem mem_subproblemEqEqEqEq_iff {n s m f g h k : ℕ} {c : IsoClass} :
    c ∈ subproblemEqEqEqEq n s m f g h k ↔
      c ∈ isoClassFinset n s m ∧
        c.maxVertices = f ∧ c.maxSelfLoops = g ∧ c.maxMultEdges = h ∧ c.maxRootMultEdges = k := by
  classical unfold subproblemEqEqEqEq; exact Finset.mem_filter

theorem subproblemEqEqEqEq_eq_filter (n s m f g h k : ℕ) :
    subproblemEqEqEqEq n s m f g h k =
      (subproblemEqEqEqLe n s m f g h k).filter fun c ↦ c.maxRootMultEdges = k := by
  ext c; simp only [Finset.mem_filter, mem_subproblemEqEqEqEq_iff, mem_subproblemEqEqEqLe_iff]
  refine ⟨fun ⟨h, h1, h2, h3, h4⟩ ↦ ⟨⟨h, h1, h2, h3, le_of_eq h4⟩, h4⟩,
    fun ⟨⟨h, h1, h2, h3, _⟩, h4⟩ ↦ ⟨h, h1, h2, h3, h4⟩⟩

/-- The cardinality $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{=})$. -/
noncomputable def countEqEqEqEq (n s m f g h k : ℕ) : ℕ :=
  (subproblemEqEqEqEq n s m f g h k).card

theorem countEqEqEqEq_def (n s m f g h k : ℕ) :
    countEqEqEqEq n s m f g h k = (subproblemEqEqEqEq n s m f g h k).card := by
  unfold countEqEqEqEq; rfl

end SubproblemFamilies

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
