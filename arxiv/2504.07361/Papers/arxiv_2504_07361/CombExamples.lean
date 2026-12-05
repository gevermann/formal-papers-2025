module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_07361.Comb
public import Papers.arxiv_2504_07361.WeightedBoundaryGraph

/-!
# Canonical Path and Weighted Comb Boundary Graph Families

This module constructs concrete families and benchmark examples of weighted graphs with boundary
associated with lower bounds and rigidity for Steklov eigenvalues:

1. **Path graphs with endpoint boundary** (`pathEndpointBoundaryGraph`): the unit-weight path graph
   on $n + 2$ vertices with boundary $B = \{0, n + 1\}$ consisting of its two endpoints, together
   with its canonical spanning spine path `pathGraphSpineWalk` of length $d_B = n + 1$.
2. **Non-path weighted comb graph with a pendant tooth** (`pendantCombBoundaryGraph`): a
   four-vertex tree formed by attaching a pendant tooth edge $\{1, 3\}$ of strictly larger weight to
   the interior vertex of the spine path $0 \sim 1 \sim 2$, equipped with non-constant vertex
   boundary $B = \{0, 2\}$. This provides a non-path, non-unit-weight comb witness satisfying the
   structural conditions of the Steklov rigidity characterization.
3. **Complete graph with full boundary** (`completeThreeFullBoundary`): the unit-weight complete
   graph $K_3$ with $B = V$, illustrating weighted boundary graphs whose boundary is not an
   independent set ($E(B, B) \neq \emptyset$).

## Main declarations

- `pathEndpointBoundary`, `pathEndpointBoundaryGraph`: unit-weight path graph on `Fin (n + 2)` with
  endpoint boundary `{0, Fin.last (n + 1)}`.
- `pathGraphSuccEmbedding`, `pathGraphSpineWalk`, `support_pathGraphSpineWalk`,
  `isPath_pathGraphSpineWalk`, `length_pathGraphSpineWalk`: canonical spine path
  $0 \sim 1 \sim \cdots \sim n + 1$ in `pathGraph (n + 2)`.
- `connected_pathGraph_add_two`, `isComb_pathGraphSpineWalk`,
  `isUnitWeight_pathEndpointBoundaryGraph`, `ncard_boundary_pathEndpointBoundaryGraph`,
  `boundaryVolume_pathEndpointBoundaryGraph`, `minBoundaryMeasure_pathEndpointBoundaryGraph`,
  `minEdgeWeight_pathEndpointBoundaryGraph`, `boundaryDiam_pathEndpointBoundaryGraph`,
  `interior_nonempty_pathEndpointBoundaryGraph`, `isIndepSet_boundary_pathEndpointBoundaryGraph`:
  structural, measure, and metric invariants of `pathEndpointBoundaryGraph`.
- `pendantCombGraph`, `pendantCombBoundaryGraph`, `pendantCombSpineWalk`: four-vertex non-path
  weighted comb graph with spine $0 \sim 1 \sim 2$, pendant tooth $1 \sim 3$, boundary $\{0, 2\}$,
  vertex measures `![2, 5, 2, 7]`, spine edge weight $3$, and tooth edge weight $11$.
- `connected_pendantCombGraph`, `degree_pendantCombGraph_one`, `isPath_pendantCombSpineWalk`,
  `length_pendantCombSpineWalk`, `isComb_pendantCombSpineWalk`,
  `ncard_boundary_pendantCombBoundaryGraph`, `vertexMeasure_eq_on_boundary_pendantComb`,
  `minBoundaryMeasure_pendantCombBoundaryGraph`, `boundaryVolume_pendantCombBoundaryGraph`,
  `minEdgeWeight_pendantCombBoundaryGraph`, `edgeWeight_pendantCombSpineWalk`,
  `boundaryDiam_pendantCombBoundaryGraph`: structural, comb, and invariant properties of
  `pendantCombBoundaryGraph`.
- `completeThreeFullBoundary`, `connected_completeThreeFullBoundary`,
  `not_isIndepSet_completeThreeFullBoundary`, `ncard_boundary_completeThreeFullBoundary`,
  `boundaryVolume_completeThreeFullBoundary`, `minBoundaryMeasure_completeThreeFullBoundary`,
  `minEdgeWeight_completeThreeFullBoundary`, `boundaryDiam_completeThreeFullBoundary`: unit-weight
  $K_3$ with full boundary and non-empty boundary-to-boundary edge set.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`):
- `\label{thm-Pe-1}` (sharpness remark for paths with endpoint boundary): `pathEndpointBoundary`,
  `pathEndpointBoundaryGraph`, `pathGraphSpineWalk`, `isPath_pathGraphSpineWalk`,
  `length_pathGraphSpineWalk`, `connected_pathGraph_add_two`, `isComb_pathGraphSpineWalk`,
  `isUnitWeight_pathEndpointBoundaryGraph`, `ncard_boundary_pathEndpointBoundaryGraph`,
  `boundaryVolume_pathEndpointBoundaryGraph`, `minBoundaryMeasure_pathEndpointBoundaryGraph`,
  `minEdgeWeight_pathEndpointBoundaryGraph`, `boundaryDiam_pathEndpointBoundaryGraph`,
  `interior_nonempty_pathEndpointBoundaryGraph`, `isIndepSet_boundary_pathEndpointBoundaryGraph`.
- `\label{thm-Pe-r}` and `\label{def-comb}` (non-path weighted comb witness for the rigidity
  characterization): `pendantCombGraph`, `pendantCombBoundaryGraph`, `pendantCombSpineWalk`,
  `connected_pendantCombGraph`, `degree_pendantCombGraph_one`, `isPath_pendantCombSpineWalk`,
  `length_pendantCombSpineWalk`, `isComb_pendantCombSpineWalk`,
  `ncard_boundary_pendantCombBoundaryGraph`, `vertexMeasure_eq_on_boundary_pendantComb`,
  `minBoundaryMeasure_pendantCombBoundaryGraph`, `boundaryVolume_pendantCombBoundaryGraph`,
  `minEdgeWeight_pendantCombBoundaryGraph`, `edgeWeight_pendantCombSpineWalk`,
  `boundaryDiam_pendantCombBoundaryGraph`.
- `\label{thm-Pe-g}` (Section 1 remark on graphs with $E(B, B) \neq \emptyset$):
  `completeThreeFullBoundary`, `connected_completeThreeFullBoundary`,
  `not_isIndepSet_completeThreeFullBoundary`, `ncard_boundary_completeThreeFullBoundary`,
  `boundaryVolume_completeThreeFullBoundary`, `minBoundaryMeasure_completeThreeFullBoundary`,
  `minEdgeWeight_completeThreeFullBoundary`, `boundaryDiam_completeThreeFullBoundary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07361

open SimpleGraph

/-! ### Path graph with endpoint boundary -/

/-- The two-endpoint boundary subset `{0, n + 1}` of `Fin (n + 2)`. -/
def pathEndpointBoundary (n : ℕ) : Set (Fin (n + 2)) :=
  {(0 : Fin (n + 2)), Fin.last (n + 1)}

lemma pathEndpointBoundary_def (n : ℕ) :
    pathEndpointBoundary n = {(0 : Fin (n + 2)), Fin.last (n + 1)} :=
  rfl

@[simp, grind =]
theorem mem_pathEndpointBoundary_iff {n : ℕ} {x : Fin (n + 2)} :
    x ∈ pathEndpointBoundary n ↔ x = 0 ∨ x = Fin.last (n + 1) := by
  simp [pathEndpointBoundary_def]

/-- The path graph on `n + 2` vertices equipped with unit weights and endpoint boundary
`{0, Fin.last (n + 1)}`. -/
noncomputable def pathEndpointBoundaryGraph (n : ℕ) : WeightedBoundaryGraph (Fin (n + 2)) :=
  unitBoundaryGraph (pathGraph (n + 2)) (pathEndpointBoundary n)

lemma pathEndpointBoundaryGraph_def (n : ℕ) :
    pathEndpointBoundaryGraph n = unitBoundaryGraph (pathGraph (n + 2)) (pathEndpointBoundary n) :=
  rfl

@[simp, grind =]
theorem pathEndpointBoundaryGraph_graph (n : ℕ) :
    (pathEndpointBoundaryGraph n).graph = pathGraph (n + 2) :=
  rfl

@[simp, grind =]
theorem pathEndpointBoundaryGraph_boundary (n : ℕ) :
    (pathEndpointBoundaryGraph n).boundary = pathEndpointBoundary n :=
  rfl

@[simp, grind =]
theorem pathEndpointBoundaryGraph_vertexMeasure (n : ℕ) (x : Fin (n + 2)) :
    (pathEndpointBoundaryGraph n).vertexMeasure x = 1 :=
  rfl

@[simp, grind =]
theorem pathEndpointBoundaryGraph_edgeWeight (n : ℕ)
    (e : (pathEndpointBoundaryGraph n).graph.edgeSet) :
    (pathEndpointBoundaryGraph n).edgeWeight e = 1 :=
  rfl

/-- Graph embedding of `pathGraph n` into `pathGraph (n + 1)` shifting vertex indices by
`Fin.succ`. -/
def pathGraphSuccEmbedding (n : ℕ) : pathGraph n ↪g pathGraph (n + 1) where
  toFun := Fin.succ
  inj' := Fin.succ_injective n
  map_rel_iff' := by
    intro i j
    simp [pathGraph_adj]

lemma pathGraphSuccEmbedding_def (n : ℕ) :
    pathGraphSuccEmbedding n =
      ⟨⟨Fin.succ, Fin.succ_injective n⟩, by intro i j; simp [pathGraph_adj]⟩ :=
  rfl

@[simp, grind =]
theorem pathGraphSuccEmbedding_apply (n : ℕ) (i : Fin n) :
    pathGraphSuccEmbedding n i = i.succ :=
  rfl

/-- The canonical spanning spine walk in `pathGraph (n + 2)` from `0` to `Fin.last (n + 1)` visiting
`0, 1, ..., n + 1` in order. -/
def pathGraphSpineWalk (n : ℕ) : (pathGraph (n + 2)).Walk 0 (Fin.last (n + 1)) :=
  match n with
  | 0 => Walk.cons (by simp [pathGraph_adj]) Walk.nil
  | m + 1 =>
    Walk.cons (by simp [pathGraph_adj])
      ((pathGraphSpineWalk m).map (pathGraphSuccEmbedding (m + 2)).toHom)

/-- The vertex support of `pathGraphSpineWalk n` is `[0, 1, ..., n + 1]`, i.e.,
`List.finRange (n + 2)`. -/
@[simp, grind =]
theorem support_pathGraphSpineWalk (n : ℕ) :
    (pathGraphSpineWalk n).support = List.finRange (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    change (0 : Fin (m + 3)) ::
      ((pathGraphSpineWalk m).map (pathGraphSuccEmbedding (m + 2)).toHom).support =
      List.finRange ((m + 2) + 1)
    rw [Walk.support_map, ih, List.finRange_succ (n := m + 2)]
    rfl

/-- The canonical spine walk `pathGraphSpineWalk n` is a simple path. -/
theorem isPath_pathGraphSpineWalk (n : ℕ) : (pathGraphSpineWalk n).IsPath := by
  rw [Walk.isPath_def, support_pathGraphSpineWalk]
  exact List.nodup_finRange (n + 2)

/-- The canonical spine walk `pathGraphSpineWalk n` in `pathGraph (n + 2)` has length `n + 1`. -/
@[simp, grind =]
theorem length_pathGraphSpineWalk (n : ℕ) : (pathGraphSpineWalk n).length = n + 1 := by
  have h := Walk.length_support (pathGraphSpineWalk n)
  rw [support_pathGraphSpineWalk, List.length_finRange] at h
  omega

/-- Every path graph `pathGraph (n + 2)` on at least two vertices is connected. -/
theorem connected_pathGraph_add_two (n : ℕ) : (pathGraph (n + 2)).Connected :=
  connected_pathGraph_add_one (n + 1)

/-- The path graph `pathGraph (n + 2)` is a comb over the subgraph of its canonical spine walk
`pathGraphSpineWalk n`. -/
theorem isComb_pathGraphSpineWalk (n : ℕ) :
    IsComb (pathGraph (n + 2)) (pathGraphSpineWalk n).toSubgraph :=
  isComb_pathGraph_of_isPath (n + 1) (isPath_pathGraphSpineWalk n)

/-- The endpoint-boundary path graph `pathEndpointBoundaryGraph n` has unit vertex and edge weights.
-/
theorem isUnitWeight_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).IsUnitWeight := by
  rw [pathEndpointBoundaryGraph_def]
  exact isUnitWeight_unitBoundaryGraph _ _

/-- The boundary of `pathEndpointBoundaryGraph n` has cardinality `2`. -/
@[grind =]
theorem ncard_boundary_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).boundary.ncard = 2 := by
  rw [pathEndpointBoundaryGraph_boundary, pathEndpointBoundary_def]
  refine Set.ncard_pair ?_
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- The boundary volume $V_B$ of `pathEndpointBoundaryGraph n` equals `2`. -/
@[simp, grind =]
theorem boundaryVolume_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).boundaryVolume = 2 := by
  rw [(pathEndpointBoundaryGraph n).boundaryVolume_of_isUnitWeight
    (isUnitWeight_pathEndpointBoundaryGraph n), ncard_boundary_pathEndpointBoundaryGraph]
  norm_num

/-- The minimum boundary vertex measure $m_0$ of `pathEndpointBoundaryGraph n` equals `1`. -/
@[simp, grind =]
theorem minBoundaryMeasure_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).minBoundaryMeasure = 1 := by
  refine (pathEndpointBoundaryGraph n).minBoundaryMeasure_of_isUnitWeight
    (isUnitWeight_pathEndpointBoundaryGraph n) ?_
  exact (pathEndpointBoundaryGraph n).boundary_nonempty_of_two_le_ncard
    (by rw [ncard_boundary_pathEndpointBoundaryGraph])

/-- The minimum edge weight $w_0$ of `pathEndpointBoundaryGraph n` equals `1`. -/
@[simp, grind =]
theorem minEdgeWeight_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).minEdgeWeight = 1 := by
  refine (pathEndpointBoundaryGraph n).minEdgeWeight_of_isUnitWeight
    (isUnitWeight_pathEndpointBoundaryGraph n) ?_
  exact (pathEndpointBoundaryGraph n).edgeSet_nonempty_of_connected_of_two_le_ncard
    (connected_pathGraph_add_two n) (by rw [ncard_boundary_pathEndpointBoundaryGraph])

/-- The intrinsic boundary diameter $d_B$ of `pathEndpointBoundaryGraph n` equals `n + 1`. -/
@[simp, grind =]
theorem boundaryDiam_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).boundaryDiam = n + 1 := by
  rw [(pathEndpointBoundaryGraph n).boundaryDiam_eq_dist_of_eq_pair (pathEndpointBoundary_def n),
    pathEndpointBoundaryGraph_graph,
    (isComb_pathGraphSpineWalk n).dist_eq_length (isPath_pathGraphSpineWalk n),
    length_pathGraphSpineWalk]

/-- When `1 ≤ n`, `pathEndpointBoundaryGraph n` has a nonempty interior (containing vertex `1`). -/
theorem interior_nonempty_pathEndpointBoundaryGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathEndpointBoundaryGraph n).interior.Nonempty := by
  refine ⟨⟨1, by omega⟩, ?_⟩
  rw [WeightedBoundaryGraph.mem_interior_iff, pathEndpointBoundaryGraph_boundary,
    mem_pathEndpointBoundary_iff]
  rintro (h | h) <;>
    · have hval := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at hval
      omega

/-- When `1 ≤ n`, the endpoint boundary of `pathEndpointBoundaryGraph n` is an independent set
($E(B, B) = \emptyset$). -/
theorem isIndepSet_boundary_pathEndpointBoundaryGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathEndpointBoundaryGraph n).graph.IsIndepSet (pathEndpointBoundaryGraph n).boundary := by
  rw [isIndepSet_iff, pathEndpointBoundaryGraph_graph, pathEndpointBoundaryGraph_boundary]
  intro x hx y hy hne hadj
  rw [mem_pathEndpointBoundary_iff] at hx hy
  rw [pathGraph_adj] at hadj
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · simp only [Fin.val_zero, Fin.val_last] at hadj
    omega
  · simp only [Fin.val_last, Fin.val_zero] at hadj
    omega
  · exact hne rfl

/-! ### Non-path weighted comb graph with pendant tooth -/

/-- Four-vertex tree consisting of the spine path `0 ~ 1 ~ 2` together with a pendant tooth edge
`1 ~ 3` attached at the interior spine vertex `1`. -/
def pendantCombGraph : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

lemma pendantCombGraph_def :
    pendantCombGraph =
      { Adj := fun u v ↦ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3)
        symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ } :=
  rfl

@[simp, grind =]
theorem pendantCombGraph_adj {u v : Fin 4} :
    pendantCombGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) :=
  Iff.rfl

/-- Decidability of adjacency in `pendantCombGraph`. -/
instance instDecidableRelPendantCombGraphAdj : DecidableRel pendantCombGraph.Adj := fun _ _ ↦
  decidable_of_iff _ pendantCombGraph_adj.symm

/-- Non-path, non-unit-weight comb boundary graph on `Fin 4` with underlying graph
`pendantCombGraph`, boundary `{0, 2}`, vertex measures `![2, 5, 2, 7]`, spine edge weight `3`, and
pendant tooth edge weight `11`. -/
noncomputable def pendantCombBoundaryGraph : WeightedBoundaryGraph (Fin 4) where
  graph := pendantCombGraph
  boundary := {(0 : Fin 4), (2 : Fin 4)}
  vertexMeasure := ![2, 5, 2, 7]
  vertexMeasure_pos x := by fin_cases x <;> norm_num
  edgeWeight e := if e.1 = s((1 : Fin 4), (3 : Fin 4)) then 11 else 3
  edgeWeight_pos e := by split_ifs <;> norm_num

lemma pendantCombBoundaryGraph_def :
    pendantCombBoundaryGraph =
      { graph := pendantCombGraph
        boundary := {(0 : Fin 4), (2 : Fin 4)}
        vertexMeasure := ![2, 5, 2, 7]
        vertexMeasure_pos := fun x ↦ by fin_cases x <;> norm_num
        edgeWeight := fun e ↦ if e.1 = s((1 : Fin 4), (3 : Fin 4)) then 11 else 3
        edgeWeight_pos := fun e ↦ by split_ifs <;> norm_num } :=
  rfl

@[simp, grind =]
theorem pendantCombBoundaryGraph_graph : pendantCombBoundaryGraph.graph = pendantCombGraph :=
  rfl

@[simp, grind =]
theorem pendantCombBoundaryGraph_boundary :
    pendantCombBoundaryGraph.boundary = {(0 : Fin 4), (2 : Fin 4)} :=
  rfl

@[simp, grind =]
theorem pendantCombBoundaryGraph_vertexMeasure (x : Fin 4) :
    pendantCombBoundaryGraph.vertexMeasure x = (![2, 5, 2, 7] : Fin 4 → ℝ) x :=
  rfl

@[simp, grind =]
theorem pendantCombBoundaryGraph_edgeWeight (e : pendantCombBoundaryGraph.graph.edgeSet) :
    pendantCombBoundaryGraph.edgeWeight e =
      if e.1 = s((1 : Fin 4), (3 : Fin 4)) then 11 else 3 :=
  rfl

/-- The spine walk `0 ~ 1 ~ 2` in `pendantCombGraph` connecting its two boundary vertices `0` and
`2`. -/
def pendantCombSpineWalk : pendantCombGraph.Walk 0 2 :=
  Walk.cons (by decide : pendantCombGraph.Adj 0 1)
    (Walk.cons (by decide : pendantCombGraph.Adj 1 2) Walk.nil)

lemma pendantCombSpineWalk_def :
    pendantCombSpineWalk =
      Walk.cons (by decide : pendantCombGraph.Adj 0 1)
        (Walk.cons (by decide : pendantCombGraph.Adj 1 2) Walk.nil) :=
  rfl

/-- The four-vertex pendant comb graph `pendantCombGraph` is connected. -/
theorem connected_pendantCombGraph : pendantCombGraph.Connected := by
  have h1 : ∀ u : Fin 4, pendantCombGraph.Reachable 1 u := by
    intro u
    fin_cases u
    · exact (by decide : pendantCombGraph.Adj 1 0).reachable
    · exact Reachable.rfl
    · exact (by decide : pendantCombGraph.Adj 1 2).reachable
    · exact (by decide : pendantCombGraph.Adj 1 3).reachable
  exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩

/-- Vertex `1` in `pendantCombGraph` has degree `3`, certifying that `pendantCombGraph` is not a
path graph. -/
@[simp, grind =]
theorem degree_pendantCombGraph_one : pendantCombGraph.degree 1 = 3 := by
  decide

/-- The spine walk `pendantCombSpineWalk` (`0 ~ 1 ~ 2`) is a simple path. -/
theorem isPath_pendantCombSpineWalk : pendantCombSpineWalk.IsPath := by
  rw [Walk.isPath_def]
  decide

/-- The spine walk `pendantCombSpineWalk` has length `2`. -/
@[simp, grind =]
theorem length_pendantCombSpineWalk : pendantCombSpineWalk.length = 2 :=
  rfl

/-- The graph `pendantCombGraph` is a comb over the subgraph of its spine path
`pendantCombSpineWalk` (with vertex `3` lying in the comb tooth of vertex `1`). -/
theorem isComb_pendantCombSpineWalk :
    IsComb pendantCombGraph pendantCombSpineWalk.toSubgraph := by
  refine isComb_of_injOn_of_adj_not_mem_edgeSet connected_pendantCombGraph
    pendantCombSpineWalk.toSubgraph_connected (fun x : Fin 4 ↦ if x = 3 then 1 else x)
    (fun x hx y hy hxy ↦ ?_) (fun x y hadj hnot ↦ ?_)
  · rw [Walk.mem_verts_toSubgraph, pendantCombSpineWalk_def] at hx hy
    fin_cases x <;> fin_cases y <;> simp_all
  · rw [Walk.edgeSet_toSubgraph, pendantCombSpineWalk_def] at hnot
    fin_cases x <;> fin_cases y <;> simp_all

/-- The boundary of `pendantCombBoundaryGraph` has cardinality `2`. -/
@[grind =]
theorem ncard_boundary_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.boundary.ncard = 2 := by
  rw [pendantCombBoundaryGraph_boundary]
  exact Set.ncard_pair (by decide)

/-- Both boundary vertices of `pendantCombBoundaryGraph` have vertex measure `2`. -/
theorem vertexMeasure_eq_on_boundary_pendantComb :
    ∀ x ∈ pendantCombBoundaryGraph.boundary, pendantCombBoundaryGraph.vertexMeasure x = 2 := by
  intro x hx
  rw [pendantCombBoundaryGraph_boundary] at hx
  rcases hx with rfl | rfl <;> norm_num [pendantCombBoundaryGraph_vertexMeasure]

/-- The minimum boundary vertex measure $m_0$ of `pendantCombBoundaryGraph` equals `2`. -/
@[simp, grind =]
theorem minBoundaryMeasure_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.minBoundaryMeasure = 2 := by
  obtain ⟨x, hx, hmin⟩ :=
    pendantCombBoundaryGraph.exists_vertexMeasure_eq_minBoundaryMeasure ⟨0, by simp⟩
  rw [← hmin, vertexMeasure_eq_on_boundary_pendantComb x hx]

/-- The boundary volume $V_B$ of `pendantCombBoundaryGraph` equals `4`. -/
@[simp, grind =]
theorem boundaryVolume_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.boundaryVolume = 4 := by
  rw [pendantCombBoundaryGraph.boundaryVolume_eq_sum, Fin.sum_univ_four]
  norm_num

/-- The minimum edge weight $w_0$ of `pendantCombBoundaryGraph` equals `3`. -/
@[simp, grind =]
theorem minEdgeWeight_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.minEdgeWeight = 3 := by
  let e₀ : pendantCombBoundaryGraph.graph.edgeSet :=
    ⟨s(0, 1), pendantCombGraph.mem_edgeSet.mpr (by decide)⟩
  have hle : pendantCombBoundaryGraph.minEdgeWeight ≤ 3 := by
    have h0 := pendantCombBoundaryGraph.minEdgeWeight_le e₀
    have he₀ : pendantCombBoundaryGraph.edgeWeight e₀ = 3 := by
      change (if e₀.1 = s((1 : Fin 4), (3 : Fin 4)) then (11 : ℝ) else 3) = 3
      split_ifs with h
      · exact absurd h (by decide)
      · rfl
    linarith
  obtain ⟨e, he⟩ := pendantCombBoundaryGraph.exists_edgeWeight_eq_minEdgeWeight ⟨e₀.1, e₀.2⟩
  have hge : 3 ≤ pendantCombBoundaryGraph.minEdgeWeight := by
    rw [← he, pendantCombBoundaryGraph_edgeWeight]
    split_ifs <;> norm_num
  exact le_antisymm hle hge

/-- Every edge along the spine walk `pendantCombSpineWalk` has edge weight `3` (attaining the global
minimum edge weight $w_0 = 3$, whereas the pendant tooth edge `{1, 3}` has weight `11`). -/
theorem edgeWeight_pendantCombSpineWalk :
    ∀ e : pendantCombGraph.edgeSet,
      e.1 ∈ pendantCombSpineWalk.edges → pendantCombBoundaryGraph.edgeWeight e = 3 := by
  intro e he
  rw [pendantCombSpineWalk_def] at he
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  change (if e.1 = s((1 : Fin 4), (3 : Fin 4)) then (11 : ℝ) else 3) = 3
  rcases he with he | he <;> rw [he] <;>
    · split_ifs with h
      · exact absurd h (by decide)
      · rfl

/-- The intrinsic boundary diameter $d_B$ of `pendantCombBoundaryGraph` equals `2`. -/
@[simp, grind =]
theorem boundaryDiam_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.boundaryDiam = 2 := by
  rw [pendantCombBoundaryGraph.boundaryDiam_eq_dist_of_eq_pair
    pendantCombBoundaryGraph_boundary, pendantCombBoundaryGraph_graph,
    isComb_pendantCombSpineWalk.dist_eq_length isPath_pendantCombSpineWalk,
    length_pendantCombSpineWalk]

/-! ### Complete three-vertex graph with full boundary -/

/-- The complete graph $K_3$ on `Fin 3` equipped with unit weights and full boundary `Set.univ`. -/
noncomputable def completeThreeFullBoundary : WeightedBoundaryGraph (Fin 3) :=
  unitBoundaryGraph (⊤ : SimpleGraph (Fin 3)) Set.univ

lemma completeThreeFullBoundary_def :
    completeThreeFullBoundary = unitBoundaryGraph (⊤ : SimpleGraph (Fin 3)) Set.univ :=
  rfl

@[simp, grind =]
theorem completeThreeFullBoundary_graph :
    completeThreeFullBoundary.graph = (⊤ : SimpleGraph (Fin 3)) :=
  rfl

@[simp, grind =]
theorem completeThreeFullBoundary_boundary : completeThreeFullBoundary.boundary = Set.univ :=
  rfl

@[simp, grind =]
theorem completeThreeFullBoundary_vertexMeasure (x : Fin 3) :
    completeThreeFullBoundary.vertexMeasure x = 1 :=
  rfl

@[simp, grind =]
theorem completeThreeFullBoundary_edgeWeight (e : completeThreeFullBoundary.graph.edgeSet) :
    completeThreeFullBoundary.edgeWeight e = 1 :=
  rfl

/-- The underlying graph of `completeThreeFullBoundary` is connected. -/
theorem connected_completeThreeFullBoundary : completeThreeFullBoundary.graph.Connected := by
  rw [completeThreeFullBoundary_graph]
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h
    exact Reachable.rfl
  · exact (show (⊤ : SimpleGraph (Fin 3)).Adj u v from h).reachable

/-- The boundary of `completeThreeFullBoundary` is not an independent set
($E(B, B) \neq \emptyset$). -/
theorem not_isIndepSet_completeThreeFullBoundary :
    ¬ completeThreeFullBoundary.graph.IsIndepSet completeThreeFullBoundary.boundary := by
  rw [completeThreeFullBoundary_graph, completeThreeFullBoundary_boundary, isIndepSet_iff]
  intro h
  exact h (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (1 : Fin 3)) (by decide) (by decide)

/-- The boundary of `completeThreeFullBoundary` has cardinality `3`. -/
@[grind =]
theorem ncard_boundary_completeThreeFullBoundary :
    completeThreeFullBoundary.boundary.ncard = 3 := by
  simp [completeThreeFullBoundary_boundary]

/-- The boundary volume $V_B$ of `completeThreeFullBoundary` equals `3`. -/
@[simp, grind =]
theorem boundaryVolume_completeThreeFullBoundary :
    completeThreeFullBoundary.boundaryVolume = 3 := by
  rw [completeThreeFullBoundary_def, WeightedBoundaryGraph.boundaryVolume_unitBoundaryGraph,
    Set.ncard_univ]
  norm_num

/-- The minimum boundary vertex measure $m_0$ of `completeThreeFullBoundary` equals `1`. -/
@[simp, grind =]
theorem minBoundaryMeasure_completeThreeFullBoundary :
    completeThreeFullBoundary.minBoundaryMeasure = 1 := by
  rw [completeThreeFullBoundary_def]
  exact WeightedBoundaryGraph.minBoundaryMeasure_unitBoundaryGraph _ _ ⟨0, Set.mem_univ _⟩

/-- The minimum edge weight $w_0$ of `completeThreeFullBoundary` equals `1`. -/
@[simp, grind =]
theorem minEdgeWeight_completeThreeFullBoundary :
    completeThreeFullBoundary.minEdgeWeight = 1 := by
  rw [completeThreeFullBoundary_def]
  exact WeightedBoundaryGraph.minEdgeWeight_unitBoundaryGraph _ _ ⟨s(0, 1), by simp⟩

/-- The intrinsic boundary diameter $d_B$ of `completeThreeFullBoundary` equals `1`. -/
@[simp, grind =]
theorem boundaryDiam_completeThreeFullBoundary :
    completeThreeFullBoundary.boundaryDiam = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, -, y, -, hxy⟩ :=
      completeThreeFullBoundary.exists_dist_eq_boundaryDiam ⟨0, by simp⟩
    rw [← hxy, completeThreeFullBoundary_graph]
    by_cases h : x = y
    · subst h
      simp
    · rw [dist_eq_one_iff_adj.mpr (show (⊤ : SimpleGraph (Fin 3)).Adj x y from h)]
  · have h01 : completeThreeFullBoundary.graph.dist 0 1 = 1 := by
      rw [completeThreeFullBoundary_graph, dist_eq_one_iff_adj]
      decide
    rw [← h01]
    exact completeThreeFullBoundary.dist_le_boundaryDiam (by simp) (by simp)

end Papers.arxiv_2504_07361
