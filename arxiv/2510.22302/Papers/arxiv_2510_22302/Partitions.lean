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

public import Papers.arxiv_2510_22302.Preliminaries

/-!
# Root-Child Sector Counts and Residual Subgraph Partitions

This module formalizes descendant-subgraph invariants ($v(P_v), s(P_v), e(P_v)$), the root-neighbor
finset $N(r_P)$, full root-child partition identities, and residual subgraph decompositions from
Sections 2 and 3.3 of Naveed Ahmed Azam and Seemab Hayat, *"Enumeration of Tree-like Multigraphs
with a Given Number of Vertices, Self-loops and Multiple Edges"* (`arXiv:2510.22302v1`), inside
`namespace Papers.arxiv_2510_22302`.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Root-Child Characterization, Descendant Counts, and Root-Neighbor Finset -/

section DescendantCounts

variable {V W : Type*}

/-- The children of `P.root` in `P.isTree` coincide with `P.graph.neighborSet P.root`. -/
theorem children_root_eq_neighborSet (P : RootedTreeMultigraph V) :
    P.isTree.children P.root P.root = P.graph.neighborSet P.root := by
  ext v
  rw [P.isTree.mem_children_iff, ← P.isChild_def, P.isChild_root_iff_adj, mem_neighborSet]

/-- The number of vertices $v(P_v)$ in the descendant subgraph $P_v$ rooted at `v`. -/
noncomputable def descendantVertexCount (P : RootedTreeMultigraph V) [Fintype V] (v : V) : ℕ := by
  classical
  exact (P.descendantSubgraph v).vertexCount

/-- The total number of self-loops $s(P_v)$ in the descendant subgraph $P_v$ rooted at `v`. -/
noncomputable def descendantSelfLoops (P : RootedTreeMultigraph V) [Fintype V] (v : V) : ℕ := by
  classical
  exact (P.descendantSubgraph v).totalSelfLoops

/-- The total number of multiple edges $e(P_v)$ in the descendant subgraph $P_v$ rooted at `v`. -/
noncomputable def descendantMultEdges (P : RootedTreeMultigraph V) [Fintype V] (v : V) : ℕ := by
  classical
  exact (P.descendantSubgraph v).totalMultEdges

@[simp, grind =]
theorem descendantSubgraph_vertexCount (P : RootedTreeMultigraph V) [Fintype V] (v : V)
    [Fintype (P.isTree.sector P.root v)] :
    (P.descendantSubgraph v).vertexCount = P.descendantVertexCount v := by
  unfold descendantVertexCount
  congr!

@[simp, grind =]
theorem descendantSubgraph_totalSelfLoops (P : RootedTreeMultigraph V) [Fintype V] (v : V)
    [Fintype (P.isTree.sector P.root v)] :
    (P.descendantSubgraph v).totalSelfLoops = P.descendantSelfLoops v := by
  unfold descendantSelfLoops
  congr!

@[simp, grind =]
theorem descendantSubgraph_totalMultEdges (P : RootedTreeMultigraph V) [Fintype V] (v : V)
    [Fintype (P.isTree.sector P.root v)] :
    (P.descendantSubgraph v).totalMultEdges = P.descendantMultEdges v := by
  unfold descendantMultEdges
  congr!

/-- Every descendant subgraph $P_v$ has at least one vertex ($v(P_v) \ge 1$). -/
theorem descendantVertexCount_pos (P : RootedTreeMultigraph V) [Fintype V] (v : V) :
    1 ≤ P.descendantVertexCount v := by
  classical
  rw [← P.descendantSubgraph_vertexCount v]
  exact (P.descendantSubgraph v).vertexCount_pos

/-- At the root $r_P$, $v(P_{r_P}) = v(P)$. -/
@[simp]
theorem descendantVertexCount_root (P : RootedTreeMultigraph V) [Fintype V] :
    P.descendantVertexCount P.root = P.vertexCount := by
  classical
  rw [← P.descendantSubgraph_vertexCount P.root, vertexCount_def, vertexCount_def]
  exact Fintype.card_congr
    ⟨fun x ↦ x.1, fun v ↦ ⟨v, P.isTree.isAncestor_root P.root v⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

/-- The finite set $N(r_P)$ of neighbors (children) of the root $r_P$ in `P`. -/
noncomputable def rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] : Finset V := by
  classical
  exact P.graph.neighborFinset P.root

@[simp, grind =]
theorem mem_rootNeighbors_iff (P : RootedTreeMultigraph V) [Fintype V] {v : V} :
    v ∈ P.rootNeighbors ↔ P.graph.Adj P.root v := by
  classical
  change v ∈ P.graph.neighborFinset P.root ↔ P.graph.Adj P.root v
  exact mem_neighborFinset P.graph P.root v

@[simp, norm_cast]
theorem coe_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    (P.rootNeighbors : Set V) = P.graph.neighborSet P.root := by
  ext v
  simp

theorem mem_rootNeighbors_iff_isChild (P : RootedTreeMultigraph V) [Fintype V] {v : V} :
    v ∈ P.rootNeighbors ↔ P.IsChild P.root v := by
  rw [mem_rootNeighbors_iff, P.isChild_root_iff_adj]

theorem root_notMem_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    P.root ∉ P.rootNeighbors := by
  rw [mem_rootNeighbors_iff]
  exact P.graph.loopless.irrefl P.root

namespace Iso

variable {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}

/-- Rooted multigraph isomorphisms preserve descendant vertex counts $v(Q_{e(v)}) = v(P_v)$. -/
@[simp, grind =]
theorem descendantVertexCount_eq [Fintype V] [Fintype W] (e : P.Iso Q) (v : V) :
    Q.descendantVertexCount (e v) = P.descendantVertexCount v := by
  classical
  rw [← Q.descendantSubgraph_vertexCount (e v), ← P.descendantSubgraph_vertexCount v]
  exact (e.restrictDescendant v).vertexCount_eq.symm

/-- Rooted multigraph isomorphisms preserve descendant self-loop counts $s(Q_{e(v)}) = s(P_v)$. -/
@[simp, grind =]
theorem descendantSelfLoops_eq [Fintype V] [Fintype W] (e : P.Iso Q) (v : V) :
    Q.descendantSelfLoops (e v) = P.descendantSelfLoops v := by
  classical
  rw [← Q.descendantSubgraph_totalSelfLoops (e v), ← P.descendantSubgraph_totalSelfLoops v]
  exact (e.restrictDescendant v).totalSelfLoops_eq.symm

/-- Rooted multigraph isomorphisms preserve descendant multiple-edge counts
$e(Q_{e(v)}) = e(P_v)$. -/
@[simp, grind =]
theorem descendantMultEdges_eq [Fintype V] [Fintype W] (e : P.Iso Q) (v : V) :
    Q.descendantMultEdges (e v) = P.descendantMultEdges v := by
  classical
  rw [← Q.descendantSubgraph_totalMultEdges (e v), ← P.descendantSubgraph_totalMultEdges v]
  exact (e.restrictDescendant v).totalMultEdges_eq.symm

end Iso

end DescendantCounts

/-! ### 2. Residual Subgraph Invariant Partitions and Surviving Descendant Subgraphs -/

section ResidualPartitions

variable {V : Type*}

private theorem eq_and_eq_root_of_adj_of_mem_sector_of_notMem_sector
    (P : RootedTreeMultigraph V) {v x y : V} (hv : P.isTree.IsChild P.root P.root v)
    (hxy : P.graph.Adj x y) (hx : x ∈ P.isTree.sector P.root v)
    (hy : y ∉ P.isTree.sector P.root v) :
    x = v ∧ y = P.root := by
  rcases (P.isTree.adj_iff_isChild_or_isChild (o := P.root)).mp hxy with hchild | hchild
  · exact (hy (P.isTree.isAncestor_trans hx hchild.isAncestor)).elim
  · have hx_ne : x ≠ P.root := hchild.ne_root
    have hpar : P.isTree.treeParent P.root x = y :=
      P.isTree.isAncestor_treeParent_of_isChild hchild
    have hanc := (P.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne).mp hx
    rw [hpar] at hanc
    rcases hanc with rfl | hy_anc
    · exact ⟨rfl, hchild.unique_parent hv⟩
    · exact (hy hy_anc).elim

private theorem sum_subtype_eq_sum_toFinset (s : Set V) [Fintype s] (f : V → ℕ) :
    (∑ x : s, f x.1) = ∑ x ∈ (Set.toFinite s).toFinset, f x := by
  refine Finset.sum_bij (fun (x : s) _ ↦ x.1)
    (fun x _ ↦ (Set.Finite.mem_toFinset _).mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Set.Finite.mem_toFinset _).mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_residualVerts_add_sum_sector (P : RootedTreeMultigraph V) [Fintype V]
    (S : Finset V) [Fintype (P.residualVerts S)]
    (hS : (S : Set V) ⊆ P.graph.neighborSet P.root) (f : V → ℕ) :
    (∑ x : P.residualVerts S, f x.1) +
      (∑ v ∈ S, ∑ x ∈ (Set.toFinite (P.isTree.sector P.root v)).toFinset, f x) =
      ∑ x : V, f x := by
  classical
  let secFinset (v : V) : Finset V := (Set.toFinite (P.isTree.sector P.root v)).toFinset
  let resFinset : Finset V := (Set.toFinite (P.residualVerts S)).toFinset
  have hres_sum : (∑ x : P.residualVerts S, f x.1) = ∑ x ∈ resFinset, f x :=
    sum_subtype_eq_sum_toFinset (P.residualVerts S) f
  have hdisj_S : (S : Set V).PairwiseDisjoint secFinset := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (secFinset v₁) (secFinset v₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    have hc₁ : P.isTree.IsChild P.root P.root v₁ := ⟨hS hv₁, P.isTree.isAncestor_root P.root v₁⟩
    have hc₂ : P.isTree.IsChild P.root P.root v₂ := ⟨hS hv₂, P.isTree.isAncestor_root P.root v₂⟩
    exact Set.disjoint_left.mp (P.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hx₁ hx₂
  have hdisj_res : Disjoint resFinset (S.biUnion secFinset) := by
    rw [Finset.disjoint_left]
    intro x hx_res hx_bi
    rw [Set.Finite.mem_toFinset, P.mem_residualVerts_iff] at hx_res
    rw [Finset.mem_biUnion] at hx_bi
    rcases hx_bi with ⟨v, hv, hxv⟩
    rw [Set.Finite.mem_toFinset] at hxv
    exact hx_res v hv hxv
  have hunion : resFinset ∪ S.biUnion secFinset = Finset.univ := by
    ext x
    simp only [resFinset, secFinset, Finset.mem_union, Set.Finite.mem_toFinset,
      P.mem_residualVerts_iff, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact em (∀ v ∈ S, x ∉ P.isTree.sector P.root v) |>.imp_right fun h ↦ by
      push Not at h
      exact h
  rw [hres_sum, ← Finset.sum_biUnion hdisj_S, ← Finset.sum_union hdisj_res, hunion]

/-- Residual vertex-count partition: $v(F) + \sum_{v \in S} v(P_v) = v(P)$. -/
theorem residualSubgraph_vertexCount_add_sum (P : RootedTreeMultigraph V) [Fintype V]
    (S : Finset V) [Fintype (P.residualVerts S)]
    (hS : (S : Set V) ⊆ P.graph.neighborSet P.root) :
    (P.residualSubgraph S hS).vertexCount + ∑ v ∈ S, P.descendantVertexCount v =
      P.vertexCount := by
  classical
  have h := P.sum_residualVerts_add_sum_sector S hS (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  have hsec (v : V) :
      ((Set.toFinite (P.isTree.sector P.root v)).toFinset.card : ℕ) =
        P.descendantVertexCount v := by
    rw [← P.descendantSubgraph_vertexCount v, vertexCount_def, Set.Finite.card_toFinset]
  simp_rw [hsec] at h
  rw [vertexCount_def, vertexCount_def]
  exact h

/-- Residual self-loop partition: $s(F) + \sum_{v \in S} s(P_v) = s(P)$. -/
theorem residualSubgraph_totalSelfLoops_add_sum (P : RootedTreeMultigraph V) [Fintype V]
    (S : Finset V) [Fintype (P.residualVerts S)]
    (hS : (S : Set V) ⊆ P.graph.neighborSet P.root) :
    (P.residualSubgraph S hS).totalSelfLoops + ∑ v ∈ S, P.descendantSelfLoops v =
      P.totalSelfLoops := by
  classical
  have h := P.sum_residualVerts_add_sum_sector S hS P.selfLoops
  have hsec (v : V) :
      (∑ x ∈ (Set.toFinite (P.isTree.sector P.root v)).toFinset, P.selfLoops x) =
        P.descendantSelfLoops v := by
    rw [← P.descendantSubgraph_totalSelfLoops v, totalSelfLoops_def]
    exact (sum_subtype_eq_sum_toFinset (P.isTree.sector P.root v) P.selfLoops).symm
  simp_rw [hsec] at h
  rw [totalSelfLoops_def, totalSelfLoops_def]
  exact h

/-- Residual multiple-edge partition:
$e(F) + \sum_{v \in S} (e(P_v) + e(r_P v)) = e(P)$. -/
theorem residualSubgraph_totalMultEdges_add_sum (P : RootedTreeMultigraph V) [Fintype V]
    (S : Finset V) [Fintype (P.residualVerts S)]
    (hS : (S : Set V) ⊆ P.graph.neighborSet P.root) :
    (P.residualSubgraph S hS).totalMultEdges +
        ∑ v ∈ S, (P.descendantMultEdges v + P.rootEdgeMult v) =
      P.totalMultEdges := by
  classical
  let resPairs : Finset (Sym2 V) :=
    Finset.univ.image (Sym2.map (Subtype.val : P.residualVerts S → V))
  let secPairs (v : V) : Finset (Sym2 V) :=
    Finset.univ.image (Sym2.map (Subtype.val : P.isTree.sector P.root v → V))
  let secRootPairs (v : V) : Finset (Sym2 V) := insert s(P.root, v) (secPairs v)
  have hmem_resPairs {e : Sym2 V} : e ∈ resPairs ↔ ∀ x ∈ e, x ∈ P.residualVerts S := by
    simp only [resPairs, Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨z, hz⟩ w hw
        rw [← hz] at hw
        rcases Sym2.mem_map.mp hw with ⟨u, -, rfl⟩
        exact u.2
      · intro h
        exact ⟨s(⟨x, h x (Sym2.mem_mk_left x y)⟩, ⟨y, h y (Sym2.mem_mk_right x y)⟩), rfl⟩
  have hmem_secPairs {v : V} {e : Sym2 V} :
      e ∈ secPairs v ↔ ∀ x ∈ e, x ∈ P.isTree.sector P.root v := by
    simp only [secPairs, Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨z, hz⟩ w hw
        rw [← hz] at hw
        rcases Sym2.mem_map.mp hw with ⟨u, -, rfl⟩
        exact u.2
      · intro h
        exact ⟨s(⟨x, h x (Sym2.mem_mk_left x y)⟩, ⟨y, h y (Sym2.mem_mk_right x y)⟩), rfl⟩
  have hchild_of_mem {v : V} (hv : v ∈ S) : P.isTree.IsChild P.root P.root v :=
    ⟨hS hv, P.isTree.isAncestor_root P.root v⟩
  have hsecRoot_prop {v : V} {e : Sym2 V} (he : e ∈ secRootPairs v) :
      (∃ x ∈ e, x ∈ P.isTree.sector P.root v) ∧
        (∀ x ∈ e, x = P.root ∨ x ∈ P.isTree.sector P.root v) := by
    rcases Finset.mem_insert.mp he with rfl | he_sec
    · refine ⟨⟨v, Sym2.mem_mk_right P.root v, P.isTree.self_mem_sector P.root v⟩, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with hxr | hxv
      · exact Or.inl hxr
      · exact Or.inr (hxv ▸ P.isTree.self_mem_sector P.root v)
    · rw [hmem_secPairs] at he_sec
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨⟨x, Sym2.mem_mk_left x y, he_sec x (Sym2.mem_mk_left x y)⟩,
          fun w hw ↦ Or.inr (he_sec w hw)⟩
  have hsum_res : (P.residualSubgraph S hS).totalMultEdges = ∑ e ∈ resPairs, P.edgeMult e := by
    rw [totalMultEdges_def, Finset.sum_image (by
      intro a _ b _ hab
      exact Sym2.map.injective Subtype.val_injective hab)]
    rfl
  have hsum_secRoot {v : V} (hv : v ∈ S) :
      P.descendantMultEdges v + P.rootEdgeMult v = ∑ e ∈ secRootPairs v, P.edgeMult e := by
    have hnotMem : s(P.root, v) ∉ secPairs v := by
      rw [hmem_secPairs]
      intro hall
      exact P.isTree.notMem_sector_of_isChild (hchild_of_mem hv)
        (hall P.root (Sym2.mem_mk_left P.root v))
    rw [Finset.sum_insert hnotMem, add_comm, ← rootEdgeMult_def]
    congr 1
    rw [← P.descendantSubgraph_totalMultEdges v, totalMultEdges_def,
      Finset.sum_image (by
        intro a _ b _ hab
        exact Sym2.map.injective Subtype.val_injective hab)]
    rfl
  have hdisj_S : (S : Set V).PairwiseDisjoint secRootPairs := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (secRootPairs v₁) (secRootPairs v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, hall₁⟩ := hsecRoot_prop he₁
    obtain ⟨⟨x, hxe, hx₂⟩, _⟩ := hsecRoot_prop he₂
    rcases hall₁ x hxe with rfl | hx₁
    · exact P.isTree.notMem_sector_of_isChild (hchild_of_mem hv₂) hx₂
    · exact Set.disjoint_left.mp
        (P.isTree.disjoint_sector_of_isChild_ne (hchild_of_mem hv₁) (hchild_of_mem hv₂) hne)
        hx₁ hx₂
  have hdisj_res : Disjoint resPairs (S.biUnion secRootPairs) := by
    rw [Finset.disjoint_left]
    intro e he_res he_bi
    rw [hmem_resPairs] at he_res
    rw [Finset.mem_biUnion] at he_bi
    rcases he_bi with ⟨v, hv, hev⟩
    obtain ⟨⟨x, hxe, hxv⟩, _⟩ := hsecRoot_prop hev
    exact (P.mem_residualVerts_iff.mp (he_res x hxe)) v hv hxv
  rw [hsum_res, Finset.sum_congr rfl fun v hv ↦ hsum_secRoot hv,
    ← Finset.sum_biUnion hdisj_S, ← Finset.sum_union hdisj_res, P.totalMultEdges_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he_not ↦ ?_
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at he_not
  rcases he_not with ⟨he_not_res, he_not_sec⟩
  induction e using Sym2.ind with
  | _ x y =>
    by_contra hmult
    have hadj : P.graph.Adj x y := by
      by_contra hnot_adj
      exact hmult (P.edgeMult_eq_zero_of_not_adj hnot_adj)
    have hnot_both : ¬(x ∈ P.residualVerts S ∧ y ∈ P.residualVerts S) := by
      rintro ⟨hx_res, hy_res⟩
      apply he_not_res
      rw [hmem_resPairs]
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hx_res
      · exact hy_res
    rw [not_and_or, P.mem_residualVerts_iff, P.mem_residualVerts_iff] at hnot_both
    rcases hnot_both with hx_not | hy_not
    · push Not at hx_not
      rcases hx_not with ⟨v, hv, hxv⟩
      apply he_not_sec v hv
      by_cases hyv : y ∈ P.isTree.sector P.root v
      · refine Finset.mem_insert_of_mem (hmem_secPairs.mpr fun w hw ↦ ?_)
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hxv
        · exact hyv
      · obtain ⟨rfl, rfl⟩ :=
          P.eq_and_eq_root_of_adj_of_mem_sector_of_notMem_sector (hchild_of_mem hv) hadj hxv hyv
        rw [Sym2.eq_swap]
        exact Finset.mem_insert_self _ _
    · push Not at hy_not
      rcases hy_not with ⟨v, hv, hyv⟩
      apply he_not_sec v hv
      by_cases hxv : x ∈ P.isTree.sector P.root v
      · refine Finset.mem_insert_of_mem (hmem_secPairs.mpr fun w hw ↦ ?_)
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hxv
        · exact hyv
      · obtain ⟨rfl, rfl⟩ :=
          P.eq_and_eq_root_of_adj_of_mem_sector_of_notMem_sector
            (hchild_of_mem hv) hadj.symm hyv hxv
        exact Finset.mem_insert_self _ _

/-- Removing all root neighbors leaves only the root vertex. -/
theorem residualVerts_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    P.residualVerts (P.rootNeighbors : Set V) = {P.root} := by
  ext x
  rw [P.mem_residualVerts_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨c, ⟨hc_child, hxc⟩, -⟩ :=
      (P.isTree.mem_sector_ne_iff_existsUnique_child (o := P.root) (u := P.root) (v := x)).mp
        ⟨P.isTree.isAncestor_root P.root x, hne⟩
    have hc_mem : c ∈ (P.rootNeighbors : Set V) := by
      rw [coe_rootNeighbors, ← P.children_root_eq_neighborSet, P.isTree.mem_children_iff]
      exact hc_child
    exact hx c hc_mem hxc
  · rintro rfl v hv
    rw [coe_rootNeighbors, ← P.children_root_eq_neighborSet, P.isTree.mem_children_iff] at hv
    exact P.isTree.notMem_sector_of_isChild hv

/-- Vertex count partition: $v(P) = 1 + \sum_{v \in N(r_P)} v(P_v)$. -/
theorem vertexCount_eq_one_add_sum_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    P.vertexCount = 1 + ∑ v ∈ P.rootNeighbors, P.descendantVertexCount v := by
  classical
  have hS : (P.rootNeighbors : Set V) ⊆ P.graph.neighborSet P.root := by
    rw [coe_rootNeighbors]
  rw [← P.residualSubgraph_vertexCount_add_sum P.rootNeighbors hS]
  congr 1
  rw [vertexCount_def]
  refine Fintype.card_eq_one_iff.mpr
    ⟨(⟨P.root, P.root_mem_residualVerts hS⟩ : P.residualVerts (P.rootNeighbors : Set V)), ?_⟩
  intro ⟨x, hx⟩
  ext
  exact Set.mem_singleton_iff.mp (P.residualVerts_rootNeighbors ▸ hx)

/-- Total self-loop partition: $s(P) = s(r_P) + \sum_{v \in N(r_P)} s(P_v)$. -/
theorem totalSelfLoops_eq_root_add_sum_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    P.totalSelfLoops = P.selfLoops P.root + ∑ v ∈ P.rootNeighbors, P.descendantSelfLoops v := by
  classical
  have hS : (P.rootNeighbors : Set V) ⊆ P.graph.neighborSet P.root := by
    rw [coe_rootNeighbors]
  rw [← P.residualSubgraph_totalSelfLoops_add_sum P.rootNeighbors hS]
  congr 1
  rw [totalSelfLoops_def]
  have huniq : ∀ x : P.residualVerts (P.rootNeighbors : Set V),
      x = ⟨P.root, P.root_mem_residualVerts hS⟩ := by
    intro ⟨x, hx⟩
    ext
    have hx' : x ∈ ({P.root} : Set V) := P.residualVerts_rootNeighbors ▸ hx
    exact Set.mem_singleton_iff.mp hx'
  rw [Fintype.sum_eq_single ⟨P.root, P.root_mem_residualVerts hS⟩
    fun x hx ↦ (hx (huniq x)).elim]
  rfl

/-- Total multiple-edge partition: $e(P) = \sum_{v \in N(r_P)} (e(P_v) + e(r_P v))$. -/
theorem totalMultEdges_eq_sum_rootNeighbors (P : RootedTreeMultigraph V) [Fintype V] :
    P.totalMultEdges =
      ∑ v ∈ P.rootNeighbors, (P.descendantMultEdges v + P.rootEdgeMult v) := by
  classical
  have hS : (P.rootNeighbors : Set V) ⊆ P.graph.neighborSet P.root := by
    rw [coe_rootNeighbors]
  rw [← P.residualSubgraph_totalMultEdges_add_sum P.rootNeighbors hS]
  have hzero : (P.residualSubgraph (P.rootNeighbors : Set V) hS).totalMultEdges = 0 := by
    rw [totalMultEdges_def, Finset.sum_eq_zero_iff]
    intro e _
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x.1 = P.root :=
        Set.mem_singleton_iff.mp (P.residualVerts_rootNeighbors ▸ x.2)
      have hy : y.1 = P.root :=
        Set.mem_singleton_iff.mp (P.residualVerts_rootNeighbors ▸ y.2)
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      rw [hxy, TreeMultigraph.edgeMult_diag]
  rw [hzero, zero_add]

theorem mem_residualVerts_of_mem_sector (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) {v x : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S)
    (hx : x ∈ P.isTree.sector P.root v) :
    x ∈ P.residualVerts S := by
  rw [P.mem_residualVerts_iff]
  intro w hw
  have hv_child : P.isTree.IsChild P.root P.root v :=
    ⟨hv_adj, P.isTree.isAncestor_root P.root v⟩
  have hw_child : P.isTree.IsChild P.root P.root w :=
    ⟨hS hw, P.isTree.isAncestor_root P.root w⟩
  have hne : v ≠ w := fun h ↦ hv_notMem (h ▸ hw)
  exact Set.disjoint_left.mp (P.isTree.disjoint_sector_of_isChild_ne hv_child hw_child hne) hx

theorem mem_residualVerts_of_adj_root_of_notMem (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) {v : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S) :
    v ∈ P.residualVerts S :=
  P.mem_residualVerts_of_mem_sector hS hv_adj hv_notMem (P.isTree.self_mem_sector P.root v)

@[grind =]
theorem residualSubgraph_adj_root_iff (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) (w : P.residualVerts S) :
    (P.residualSubgraph S hS).graph.Adj (P.residualSubgraph S hS).root w ↔
      P.graph.Adj P.root w.1 :=
  Iff.rfl

theorem adj_root_and_notMem_of_residualSubgraph_adj_root (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) {w : P.residualVerts S}
    (hw : (P.residualSubgraph S hS).graph.Adj (P.residualSubgraph S hS).root w) :
    P.graph.Adj P.root w.1 ∧ w.1 ∉ S :=
  ⟨hw, fun hwS ↦ P.mem_residualVerts_iff.mp w.2 w.1 hwS (P.isTree.self_mem_sector P.root w.1)⟩

@[simp, grind =]
theorem residualSubgraph_rootEdgeMult (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) (w : P.residualVerts S) :
    (P.residualSubgraph S hS).rootEdgeMult w = P.rootEdgeMult w.1 :=
  rfl

private theorem support_induce_walk {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (p.induce s hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    change _ :: (q.induce s _).support.map Subtype.val = _ :: q.support
    exact congrArg (List.cons _) (ih _)

@[grind =]
theorem residualSubgraph_isAncestor_iff (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) (x y : P.residualVerts S) :
    (P.residualSubgraph S hS).isTree.IsAncestor (P.residualSubgraph S hS).root x y ↔
      P.isTree.IsAncestor P.root x.1 y.1 := by
  let p := (P.isTree.uniquePath P.root y.1).induce (P.residualVerts S) fun w hw ↦
    P.mem_residualVerts_of_isAncestor y.2 hw
  have hsupp : p.support.map Subtype.val = (P.isTree.uniquePath P.root y.1).support :=
    support_induce_walk _ _
  have hp_path : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    exact List.Nodup.of_map Subtype.val
      (hsupp.symm ▸ (P.isTree.uniquePath_isPath P.root y.1).support_nodup)
  have hp_eq :
      p = (P.residualSubgraph S hS).isTree.uniquePath (P.residualSubgraph S hS).root y :=
    (P.residualSubgraph S hS).isTree.uniquePath_eq_of_isPath hp_path
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hp_eq, ← hsupp,
    List.mem_map_of_injective Subtype.val_injective]
  rfl

/-- For any surviving root neighbor `v ∈ N(r_P) \ S`, the descendant subgraph of `v` in
`P.residualSubgraph S hS` is canonically isomorphic to `P.descendantSubgraph v`. -/
@[expose] def residualSubgraphDescendantIso (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) {v : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S) :
    ((P.residualSubgraph S hS).descendantSubgraph
      ⟨v, P.mem_residualVerts_of_adj_root_of_notMem hS hv_adj hv_notMem⟩).Iso
      (P.descendantSubgraph v) where
  toTreeRootedIso :=
    { toFun := fun w ↦
        ⟨w.1.1, (P.residualSubgraph_isAncestor_iff hS _ w.1).mp w.2⟩
      invFun := fun z ↦
        ⟨⟨z.1, P.mem_residualVerts_of_mem_sector hS hv_adj hv_notMem z.2⟩,
          (P.residualSubgraph_isAncestor_iff hS _ _).mpr z.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl
      map_root' := Subtype.ext rfl }
  map_selfLoops' _ := rfl
  map_edgeMult' _ _ := rfl

@[simp, grind =]
theorem residualSubgraph_descendantVertexCount_eq (P : RootedTreeMultigraph V) [Fintype V]
    {S : Set V} [Fintype (P.residualVerts S)] (hS : S ⊆ P.graph.neighborSet P.root) {v : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S) :
    (P.residualSubgraph S hS).descendantVertexCount
        ⟨v, P.mem_residualVerts_of_adj_root_of_notMem hS hv_adj hv_notMem⟩ =
      P.descendantVertexCount v := by
  classical
  rw [← (P.residualSubgraph S hS).descendantSubgraph_vertexCount,
    ← P.descendantSubgraph_vertexCount]
  exact (P.residualSubgraphDescendantIso hS hv_adj hv_notMem).vertexCount_eq

@[simp, grind =]
theorem residualSubgraph_descendantSelfLoops_eq (P : RootedTreeMultigraph V) [Fintype V]
    {S : Set V} [Fintype (P.residualVerts S)] (hS : S ⊆ P.graph.neighborSet P.root) {v : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S) :
    (P.residualSubgraph S hS).descendantSelfLoops
        ⟨v, P.mem_residualVerts_of_adj_root_of_notMem hS hv_adj hv_notMem⟩ =
      P.descendantSelfLoops v := by
  classical
  rw [← (P.residualSubgraph S hS).descendantSubgraph_totalSelfLoops,
    ← P.descendantSubgraph_totalSelfLoops]
  exact (P.residualSubgraphDescendantIso hS hv_adj hv_notMem).totalSelfLoops_eq

@[simp, grind =]
theorem residualSubgraph_descendantMultEdges_eq (P : RootedTreeMultigraph V) [Fintype V]
    {S : Set V} [Fintype (P.residualVerts S)] (hS : S ⊆ P.graph.neighborSet P.root) {v : V}
    (hv_adj : P.graph.Adj P.root v) (hv_notMem : v ∉ S) :
    (P.residualSubgraph S hS).descendantMultEdges
        ⟨v, P.mem_residualVerts_of_adj_root_of_notMem hS hv_adj hv_notMem⟩ =
      P.descendantMultEdges v := by
  classical
  rw [← (P.residualSubgraph S hS).descendantSubgraph_totalMultEdges,
    ← P.descendantSubgraph_totalMultEdges]
  exact (P.residualSubgraphDescendantIso hS hv_adj hv_notMem).totalMultEdges_eq

end ResidualPartitions

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
