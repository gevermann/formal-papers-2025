module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin
   Yang, "ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs", arXiv:2502.16506,
   https://arxiv.org/abs/2502.16506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16506.Augmentation
import Mathlib.Data.Finset.Union

/-!
# Implicit Merged Split-Graph Representation and Batch Edge-Cancellation Updates

This module formalizes Section 5 (`sec:approach_overview`, `sec:approach_details`,
`main.tex:343-382`) and the initialization and batch edge-cancellation update steps of Appendix A
(`alg:shareDP`, `main.tex:607, 643`) of
*ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs* (`arXiv:2502.16506`):

* `MergedSplitState`: the five query-set-tagged maps (`nexthops`, `prehops`, `isPinner`, `isS`,
  `isT`) implicitly representing the merged split-graph `G'` across all queries `q : Q`
  (`main.tex:376-379`).
* `mergedOutNeighbors`, `mergedInNeighbors`, and `collapsedMergedOutNeighbors`: pure `Finset Q`
  neighbor retrieval for a vertex and query subset `B` (`main.tex:374-381`), proved to project
  faithfully onto each query's individual split-graph (`mem_mergedOutNeighbors_iff`,
  `mem_mergedInNeighbors_iff`, `mem_collapsedMergedOutNeighbors_iff`).
* `batchToggleEdge` and `batchAugmentOfList`: the exact batched edge-cancellation rule
  `cancel = prehops_{u, v} ∩ B` (`main.tex:643`), proved to agree per-query with `augmentEdges`
  and preserve `IsValidMergedState` while incrementing `flowValue` by `1` for every augmented query.
-/

public section

namespace Papers.arxiv_2502_16506

section MergedState

variable {V Q : Type*}

/-- Implicit merged split-graph state across a batch of `k`DP queries (Section 5.2,
`main.tex:376-379`, and Algorithm 1, `main.tex:607`):
* `nexthops u v` is the set of queries where `v` is `u`'s next hop (`(u, v) ∈ E(P_q)`).
* `prehops u v` is the set of queries where `v` is `u`'s prehop (`(v, u) ∈ E(P_q)`).
* `isPinner v` is the set of queries where `v` is `$P_q$-inner`.
* `isS v` and `isT v` are the sets of queries where `v` is source `s_q` or target `t_q`. -/
@[ext]
structure MergedSplitState (V Q : Type*) where
  /-- Queries `q` where `(u, v)` is a path edge (`v` is `u`'s next hop). -/
  nexthops : V → V → Finset Q
  /-- Queries `q` where `(v, u)` is a path edge (`v` is `u`'s prehop). -/
  prehops : V → V → Finset Q
  /-- Queries `q` where `v` is `$P_q$-inner`. -/
  isPinner : V → Finset Q
  /-- Queries `q` whose source vertex is `v`. -/
  isS : V → Finset Q
  /-- Queries `q` whose target vertex is `v`. -/
  isT : V → Finset Q

/-- Initial merged split-graph state with empty path sets `{P} = ∅` and `isS`/`isT` initialized
from `qs` (Algorithm 1, `main.tex:607`). -/
@[expose] def initMergedState [Fintype Q] [DecidableEq V] (qs : Q → BatchQuery V) :
    MergedSplitState V Q where
  nexthops _ _ := ∅
  prehops _ _ := ∅
  isPinner _ := ∅
  isS v := Finset.univ.filter fun q => (qs q).src = v
  isT v := Finset.univ.filter fun q => (qs q).tgt = v

/-- Edge set `E(P_q)` projected from a merged split-graph state for a single query `q`. -/
@[expose] def queryEdges [Fintype V] [DecidableEq Q] (st : MergedSplitState V Q) (q : Q) :
    Finset (V × V) :=
  Finset.univ.filter fun e => q ∈ st.nexthops e.1 e.2

/-- Membership characterization for `queryEdges`. -/
@[simp]
theorem mem_queryEdges [Fintype V] [DecidableEq Q] {st : MergedSplitState V Q} {q : Q} {u v : V} :
    (u, v) ∈ queryEdges st q ↔ q ∈ st.nexthops u v := by
  simp [queryEdges]

/-- Consistency invariant linking the five tagged maps of `MergedSplitState` to a family of
valid per-query unit-vertex-capacity edge sets `queryEdges st q`. -/
structure IsValidMergedState [Fintype V] [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    (qs : Q → BatchQuery V) (st : MergedSplitState V Q) : Prop where
  /-- `prehops u v` mirrors `nexthops v u`. -/
  prehops_iff : ∀ u v q, q ∈ st.prehops u v ↔ q ∈ st.nexthops v u
  /-- `isPinner v` records exactly the queries where `v` is `$P_q$-inner`. -/
  isPinner_iff : ∀ v q, q ∈ st.isPinner v ↔
    v ∈ innerVerts (qs q).src (qs q).tgt (queryEdges st q)
  /-- `isS v` records exactly the queries with source `v`. -/
  isS_iff : ∀ v q, q ∈ st.isS v ↔ (qs q).src = v
  /-- `isT v` records exactly the queries with target `v`. -/
  isT_iff : ∀ v q, q ∈ st.isT v ↔ (qs q).tgt = v
  /-- Every query's projected edge set satisfies `IsUnitVertexFlow`. -/
  query_flow : ∀ q, IsUnitVertexFlow G (qs q).src (qs q).tgt (queryEdges st q)

/-- `initMergedState` satisfies `IsValidMergedState` with empty per-query edge sets and flow
value `0` for every query. -/
theorem isValidMergedState_init [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (G : Digraph V) (qs : Q → BatchQuery V) :
    IsValidMergedState G qs (initMergedState qs) := by
  have hemp : ∀ q, queryEdges (initMergedState qs) q = ∅ := fun q => by
    ext ⟨u, v⟩
    simp [initMergedState]
  refine
    { prehops_iff := fun _ _ _ => by simp [initMergedState]
      isPinner_iff := fun v q => by simp [initMergedState, mem_innerVerts_iff]
      isS_iff := fun v q => by simp [initMergedState]
      isT_iff := fun v q => by simp [initMergedState]
      query_flow := fun q => hemp q ▸ isUnitVertexFlow_empty G (qs q).src (qs q).tgt }

/-- Flow value of `initMergedState` is `0` for every query. -/
theorem flowValue_initMergedState [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (qs : Q → BatchQuery V) (q : Q) :
    flowValue (qs q).src (queryEdges (initMergedState qs) q) = 0 := by
  have hemp : queryEdges (initMergedState qs) q = ∅ := by
    ext ⟨u, v⟩
    simp [initMergedState]
  simp [hemp]

/-- Merged split-graph out-neighbor query subset for node `x`, active query set `B`, and
candidate neighbor `y`, computed purely by `Finset Q` operations on `nexthops`, `prehops`,
`isPinner`, `isS`, and `isT` (Section 5.2, `main.tex:374-381`). -/
@[expose] def mergedOutNeighbors [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (x : SplitVertex V) (B : Finset Q)
    (y : SplitVertex V) : Finset Q :=
  match x, y with
  | .outV u, .inV v =>
    if u = v then B ∩ st.isPinner u
    else if G.Adj u v then ((B \ st.nexthops u v) \ st.isT u) \ st.isS v
    else ∅
  | .inV v, .outV u =>
    if v = u then ((B \ st.isPinner v) \ st.isS v) \ st.isT v
    else B ∩ st.prehops v u
  | _, _ => ∅

/-- Merged split-graph in-neighbor query subset for node `y`, active query set `B`, and
candidate predecessor `x` (symmetric backward counterpart of `mergedOutNeighbors`,
Section 5.2, `main.tex:374-381, 394`). -/
@[expose] def mergedInNeighbors [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (y : SplitVertex V) (B : Finset Q)
    (x : SplitVertex V) : Finset Q :=
  match y, x with
  | .inV v, .outV u =>
    if u = v then B ∩ st.isPinner u
    else if G.Adj u v then ((B \ st.prehops v u) \ st.isT u) \ st.isS v
    else ∅
  | .outV u, .inV v =>
    if v = u then ((B \ st.isPinner v) \ st.isS v) \ st.isT v
    else B ∩ st.nexthops u v
  | _, _ => ∅

/-- Merged collapsed split-graph out-neighbor query subset directly representing the union of
the paper's collapsed split-graphs `collapsedSplitDigraph G s_q t_q (E(P_q))`
(Sections 4 & 5.2, `main.tex:286-291, 374-381`). -/
@[expose] def collapsedMergedOutNeighbors [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (x : SplitVertex V) (B : Finset Q)
    (y : SplitVertex V) : Finset Q :=
  match x, y with
  | .outV u, .inV v =>
    if u = v then B ∩ st.isPinner u
    else if G.Adj u v then (((B \ st.nexthops u v) \ st.isT u) \ st.isS v) ∩ st.isPinner v
    else ∅
  | .outV u, .outV v =>
    if u = v then ∅
    else
      (if G.Adj u v then (((B \ st.nexthops u v) \ st.isT u) \ st.isS v) \ st.isPinner v else ∅) ∪
        ((B \ st.isPinner u) ∩ st.prehops u v)
  | .inV v, .outV u =>
    if v = u then ∅
    else (B ∩ st.isPinner v) ∩ st.prehops v u
  | .inV _, .inV _ => ∅

/-- **Merged split-graph out-neighbor projection theorem** (Section 5.2, `main.tex:374-381`):
a query `q` lies in `mergedOutNeighbors G st x B y` if and only if `q ∈ B` and `(x, y)` is a
directed edge in `q`'s individual residual split-graph. -/
theorem mem_mergedOutNeighbors_iff [Fintype V] [DecidableEq V] [DecidableEq Q]
    {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V} {st : MergedSplitState V Q}
    (hst : IsValidMergedState G qs st) (x y : SplitVertex V) (B : Finset Q) (q : Q) :
    q ∈ mergedOutNeighbors G st x B y ↔
      q ∈ B ∧ (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y := by
  cases x <;> cases y
  · simp [mergedOutNeighbors]
  · rename_i v u
    simp only [mergedOutNeighbors, fullSplitDigraph_adj_inV_outV]
    by_cases hvu : v = u
    · subst hvu
      have hnl : (v, v) ∉ queryEdges st q := fun h => ((hst.query_flow q).mem_adj h).1 rfl
      simp only [↓reduceIte, Finset.mem_sdiff, hst.isPinner_iff, hst.isS_iff, hst.isT_iff,
        hnl, or_false, true_and]
      constructor
      · rintro ⟨⟨⟨hqB, hpin⟩, hs⟩, ht⟩
        exact ⟨hqB, Ne.symm hs, Ne.symm ht, hpin⟩
      · rintro ⟨hqB, hs, ht, hpin⟩
        exact ⟨⟨⟨hqB, hpin⟩, Ne.symm hs⟩, Ne.symm ht⟩
    · simp only [hvu, ↓reduceIte, Finset.mem_inter, hst.prehops_iff, false_and, false_or,
        mem_queryEdges]
  · rename_i u v
    simp only [mergedOutNeighbors, fullSplitDigraph_adj_outV_inV]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, Finset.mem_inter, hst.isPinner_iff, ne_eq, not_true_eq_false,
        false_and, false_or, true_and]
    · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, false_and, or_false]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, Finset.mem_sdiff, hst.isT_iff, hst.isS_iff,
          mem_queryEdges, true_and]
        constructor
        · rintro ⟨⟨⟨hqB, hnot⟩, ht⟩, hs⟩
          exact ⟨hqB, Ne.symm ht, Ne.symm hs, hnot⟩
        · rintro ⟨hqB, ht, hs, hnot⟩
          exact ⟨⟨⟨hqB, hnot⟩, Ne.symm ht⟩, Ne.symm hs⟩
      · simp [hadj]
  · simp [mergedOutNeighbors]

/-- **Merged split-graph in-neighbor projection theorem** (symmetric backward counterpart for
bidirectional BFS, Section 5.2, `main.tex:374-381, 394`). -/
theorem mem_mergedInNeighbors_iff [Fintype V] [DecidableEq V] [DecidableEq Q]
    {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V} {st : MergedSplitState V Q}
    (hst : IsValidMergedState G qs st) (y x : SplitVertex V) (B : Finset Q) (q : Q) :
    q ∈ mergedInNeighbors G st y B x ↔
      q ∈ B ∧ (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y := by
  rw [← mem_mergedOutNeighbors_iff hst x y B q]
  cases y <;> cases x
  · simp [mergedInNeighbors, mergedOutNeighbors]
  · rename_i v u
    simp only [mergedInNeighbors, mergedOutNeighbors]
    split_ifs with huv hadj
    · rfl
    · simp [hst.prehops_iff]
    · rfl
  · rename_i u v
    simp only [mergedInNeighbors, mergedOutNeighbors]
    split_ifs with hvu
    · rfl
    · simp [hst.prehops_iff]
  · simp [mergedInNeighbors, mergedOutNeighbors]

/-- **Merged collapsed split-graph out-neighbor projection theorem** (Sections 4 & 5.2,
`main.tex:286-291, 374-381`): `collapsedMergedOutNeighbors` projects faithfully onto each
query's individual collapsed split-graph `collapsedSplitDigraph`. -/
theorem mem_collapsedMergedOutNeighbors_iff [Fintype V] [DecidableEq V] [DecidableEq Q]
    {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V} {st : MergedSplitState V Q}
    (hst : IsValidMergedState G qs st) (x y : SplitVertex V) (B : Finset Q) (q : Q) :
    q ∈ collapsedMergedOutNeighbors G st x B y ↔
      q ∈ B ∧ (collapsedSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y := by
  cases x <;> cases y
  · simp [collapsedMergedOutNeighbors]
  · rename_i v u
    simp only [collapsedMergedOutNeighbors, collapsedSplitDigraph_adj_inV_outV]
    by_cases hvu : v = u
    · subst hvu
      have hnl : (v, v) ∉ queryEdges st q := fun h => ((hst.query_flow q).mem_adj h).1 rfl
      simp [hnl]
    · simp only [hvu, ↓reduceIte, Finset.mem_inter, hst.isPinner_iff, hst.prehops_iff,
        mem_queryEdges, and_assoc]
  · rename_i u v
    simp only [collapsedMergedOutNeighbors, collapsedSplitDigraph_adj_outV_inV]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, Finset.mem_inter, hst.isPinner_iff, or_true, and_true]
    · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, or_false]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, Finset.mem_inter, Finset.mem_sdiff, hst.isPinner_iff,
          hst.isT_iff, hst.isS_iff, mem_queryEdges, true_and]
        constructor
        · rintro ⟨⟨⟨⟨hqB, hnot⟩, ht⟩, hs⟩, hpin⟩
          exact ⟨hqB, hpin, Ne.symm ht, Ne.symm hs, hnot⟩
        · rintro ⟨hqB, hpin, ht, hs, hnot⟩
          exact ⟨⟨⟨⟨hqB, hnot⟩, Ne.symm ht⟩, Ne.symm hs⟩, hpin⟩
      · simp [hadj]
  · rename_i u v
    simp only [collapsedMergedOutNeighbors, collapsedSplitDigraph_adj_outV_outV]
    by_cases huv : u = v
    · subst huv
      have hnl : (u, u) ∉ queryEdges st q := fun h => ((hst.query_flow q).mem_adj h).1 rfl
      simp [hnl]
    · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.mem_union,
        Finset.mem_inter, Finset.mem_sdiff, hst.isPinner_iff, hst.prehops_iff, mem_queryEdges]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, Finset.mem_sdiff, hst.isT_iff, hst.isS_iff,
          hst.isPinner_iff, true_and]
        constructor
        · rintro (⟨⟨⟨⟨hqB, hnot⟩, ht⟩, hs⟩, hpin⟩ | ⟨⟨hqB, hpin⟩, hvu⟩)
          · exact ⟨hqB, Or.inl ⟨hpin, Ne.symm ht, Ne.symm hs, hnot⟩⟩
          · exact ⟨hqB, Or.inr ⟨hpin, hvu⟩⟩
        · rintro ⟨hqB, ⟨hpin, ht, hs, hnot⟩ | ⟨hpin, hvu⟩⟩
          · exact Or.inl ⟨⟨⟨⟨hqB, hnot⟩, Ne.symm ht⟩, Ne.symm hs⟩, hpin⟩
          · exact Or.inr ⟨⟨hqB, hpin⟩, hvu⟩
      · simp only [hadj, ↓reduceIte, Finset.notMem_empty, false_or, false_and]
        tauto

end MergedState

section BatchUpdate

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

/-- Exact batched edge-cancellation update from Algorithm 1 (`main.tex:643`): when adding
directed edge `⟨u, v⟩` for query set `B`, let `cancel = prehops_{u, v} ∩ B` (cancelling the
reverse edge `⟨v, u⟩`), remove `cancel` from `prehops_{u, v}` and `nexthops_{v, u}`, and add
`B \ cancel` to `prehops_{v, u}` and `nexthops_{u, v}`. -/
@[expose] def batchToggleEdge (st : MergedSplitState V Q) (u v : V) (B : Finset Q) :
    MergedSplitState V Q :=
  let cancel := st.prehops u v ∩ B
  let added := B \ cancel
  { st with
    prehops := fun a b =>
      if a = u ∧ b = v then st.prehops u v \ cancel
      else if a = v ∧ b = u then st.prehops v u ∪ added
      else st.prehops a b
    nexthops := fun a b =>
      if a = v ∧ b = u then st.nexthops v u \ cancel
      else if a = u ∧ b = v then st.nexthops u v ∪ added
      else st.nexthops a b }

/-- Recompute `isPinner` across all vertices from `nexthops`, `isS`, and `isT` using vertex
enumeration `verts` (`main.tex:643`). -/
@[expose] def refreshPinnerOfList (verts : List V) (st : MergedSplitState V Q) :
    MergedSplitState V Q :=
  { st with
    isPinner := fun v =>
      (verts.foldl (fun acc w => acc ∪ st.nexthops v w) ∅) \ (st.isS v ∪ st.isT v) }

private theorem mem_foldl_union {α : Type*} (f : α → Finset Q) :
    ∀ (l : List α) (init : Finset Q) (q : Q),
      q ∈ l.foldl (fun acc x => acc ∪ f x) init ↔ q ∈ init ∨ ∃ x ∈ l, q ∈ f x
  | [], init, q => by simp
  | a :: rest, init, q => by
    simp only [List.foldl_cons, mem_foldl_union f rest, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨x, hx, hfx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨x, Or.inr hx, hfx⟩
    · rintro (h | ⟨x, rfl | hx, hfx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hfx)
      · exact Or.inr ⟨x, hx, hfx⟩

/-- `batchToggleEdge` preserves the `prehops`/`nexthops` mirror invariant for `u ≠ v`. -/
theorem batchToggleEdge_prehops_iff {st : MergedSplitState V Q}
    (hpre : ∀ a b q, q ∈ st.prehops a b ↔ q ∈ st.nexthops b a)
    {u v : V} (huv : u ≠ v) (B : Finset Q) (a b : V) (q : Q) :
    q ∈ (batchToggleEdge st u v B).prehops a b ↔ q ∈ (batchToggleEdge st u v B).nexthops b a := by
  simp only [batchToggleEdge]
  by_cases h1 : a = u ∧ b = v
  · rcases h1 with ⟨ha, hb⟩; subst ha; subst hb
    simp only [true_and, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter, hpre]
  · by_cases h2 : a = v ∧ b = u
    · rcases h2 with ⟨ha, hb⟩; subst ha; subst hb
      have hne1 : ¬ (a = b ∧ b = a) := fun h => huv h.1.symm
      have hne2 : ¬ (b = a ∧ a = b) := fun h => huv h.1
      simp only [hne1, hne2, ↓reduceIte, true_and, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter, hpre]
    · have h1' : ¬ (b = v ∧ a = u) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
      have h2' : ¬ (b = u ∧ a = v) := fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
      simp [h1, h2, h1', h2', hpre]

/-- Per-query projection of `batchToggleEdge`: for `u ≠ v`, `batchToggleEdge st u v B` applies
`toggleEdge · u v` to every query `q ∈ B` and leaves all other queries unchanged. -/
theorem queryEdges_batchToggleEdge [Fintype V] {st : MergedSplitState V Q}
    (hpre : ∀ a b q, q ∈ st.prehops a b ↔ q ∈ st.nexthops b a)
    {u v : V} (huv : u ≠ v) (B : Finset Q) (q : Q) :
    queryEdges (batchToggleEdge st u v B) q =
      if q ∈ B then toggleEdge (queryEdges st q) u v else queryEdges st q := by
  ext ⟨a, b⟩
  simp only [mem_queryEdges, batchToggleEdge]
  by_cases hqB : q ∈ B
  · simp only [hqB, ↓reduceIte]
    by_cases hrev : (v, u) ∈ queryEdges st q
    · rw [toggleEdge_of_mem hrev]
      have hrev' : q ∈ st.prehops u v := (hpre u v q).mpr (mem_queryEdges.mp hrev)
      simp only [Finset.mem_erase, mem_queryEdges]
      by_cases h1 : a = v ∧ b = u
      · rcases h1 with ⟨ha, hb⟩; subst ha; subst hb
        simp [hqB, hrev']
      · by_cases h2 : a = u ∧ b = v
        · rcases h2 with ⟨ha, hb⟩; subst ha; subst hb
          have hne : ¬ (a = b ∧ b = a) := fun h => huv h.1
          simp [hne, hqB, hrev']
        · simp [h1, h2]
    · rw [toggleEdge_of_not_mem hrev]
      have hrev' : q ∉ st.prehops u v := fun h => hrev (mem_queryEdges.mpr ((hpre u v q).mp h))
      simp only [Finset.mem_insert, Prod.mk.injEq, mem_queryEdges]
      by_cases h1 : a = v ∧ b = u
      · rcases h1 with ⟨ha, hb⟩; subst ha; subst hb
        have hne : ¬ (a = b ∧ b = a) := fun h => huv h.1.symm
        have hrev_nh : q ∉ st.nexthops a b := fun h => hrev (mem_queryEdges.mpr h)
        simp [hne, hrev', hrev_nh]
      · by_cases h2 : a = u ∧ b = v
        · rcases h2 with ⟨ha, hb⟩; subst ha; subst hb
          have hne : ¬ (a = b ∧ b = a) := fun h => huv h.1
          simp [hne, hqB, hrev']
        · simp [h1, h2]
  · simp only [hqB, ↓reduceIte, mem_queryEdges]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; simp [hqB]
    · rcases h2 with ⟨rfl, rfl⟩; simp [hqB]
    · rfl

/-- Ordered pairs of distinct vertices from `verts` (used for batched multi-query edge updates). -/
@[expose] def distinctPairs (verts : List V) : List (V × V) :=
  (verts.dedup.flatMap fun u => verts.dedup.map fun v => (u, v)).filter fun e => e.1 ≠ e.2

private theorem nodup_distinctPairs (verts : List V) : (distinctPairs verts).Nodup := by
  unfold distinctPairs
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_dedup verts).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_dedup verts).pairwise_of_forall_ne fun u _ u' _ hne => ?_
  intro ⟨a, b⟩ h1 h2
  simp only [List.mem_map, Prod.mk.injEq] at h1 h2
  obtain ⟨_, _, rfl, _⟩ := h1
  obtain ⟨_, _, hEq, _⟩ := h2
  exact hne hEq.symm

private theorem mem_distinctPairs {verts : List V} (hverts : ∀ v, v ∈ verts) {u v : V} :
    (u, v) ∈ distinctPairs verts ↔ u ≠ v := by
  simp only [distinctPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_dedup,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hne⟩
    exact hne
  · intro hne
    exact ⟨⟨u, hverts u, v, hverts v, rfl, rfl⟩, hne⟩

/-- Batched multi-query edge-cancellation update (Algorithm 1, `main.tex:643`): groups queries
sharing each directed edge `(u, v)` into query subsets `B₁(u, v)` (edges appearing at least once
in a query's augmenting path) and `B₂(u, v)` (edges appearing twice), applies `batchToggleEdge`
for every `(u, v)` in two passes, and refreshes `isPinner`. -/
@[expose] def batchAugmentOfList [Fintype Q] (verts : List V) (st : MergedSplitState V Q)
    (paths : Q → Option (List (SplitVertex V))) : MergedSplitState V Q :=
  let arcs : Q → List (V × V) := fun q =>
    match paths q with
    | some π => crossArcs π
    | none => []
  let pairs := distinctPairs verts
  let st1 := pairs.foldl (fun acc e =>
    let B := Finset.univ.filter fun q => 1 ≤ (arcs q).count e
    if B.Nonempty then batchToggleEdge acc e.1 e.2 B else acc) st
  let st2 := pairs.foldl (fun acc e =>
    let B := Finset.univ.filter fun q => 2 ≤ (arcs q).count e
    if B.Nonempty then batchToggleEdge acc e.1 e.2 B else acc) st1
  refreshPinnerOfList verts st2

private theorem batchAugment_pass_spec [Fintype V] [Fintype Q]
    (pred : V × V → Q → Prop) [∀ e q, Decidable (pred e q)] :
    ∀ (pairs : List (V × V)) (st : MergedSplitState V Q),
      (∀ a b q, q ∈ st.prehops a b ↔ q ∈ st.nexthops b a) →
      (∀ e ∈ pairs, e.1 ≠ e.2) →
      let st' := pairs.foldl (fun acc e =>
        let B := Finset.univ.filter fun q => pred e q
        if B.Nonempty then batchToggleEdge acc e.1 e.2 B else acc) st
      (∀ a b q, q ∈ st'.prehops a b ↔ q ∈ st'.nexthops b a) ∧
      (∀ v, st'.isS v = st.isS v) ∧
      (∀ v, st'.isT v = st.isT v) ∧
      ∀ q : Q, queryEdges st' q =
        (pairs.filter fun e => pred e q).foldl (fun acc e => toggleEdge acc e.1 e.2)
          (queryEdges st q)
  | [], st, hpre, _ => ⟨hpre, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | (u, v) :: rest, st, hpre, hne => by
    have huv : u ≠ v := hne (u, v) List.mem_cons_self
    have hne' : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => hne e (List.mem_cons_of_mem _ he)
    let B : Finset Q := Finset.univ.filter fun q => pred (u, v) q
    let st1 := if B.Nonempty then batchToggleEdge st u v B else st
    have hpre1 : ∀ a b q, q ∈ st1.prehops a b ↔ q ∈ st1.nexthops b a := by
      dsimp only [st1]
      split_ifs
      · exact batchToggleEdge_prehops_iff hpre huv B
      · exact hpre
    have hisS1 : ∀ w, st1.isS w = st.isS w := by
      intro w; dsimp only [st1]; split_ifs <;> rfl
    have hisT1 : ∀ w, st1.isT w = st.isT w := by
      intro w; dsimp only [st1]; split_ifs <;> rfl
    have hq1 : ∀ q : Q, queryEdges st1 q =
        if pred (u, v) q then toggleEdge (queryEdges st q) u v else queryEdges st q := by
      intro q
      dsimp only [st1]
      by_cases hB : B.Nonempty
      · simp only [hB, ↓reduceIte]
        rw [queryEdges_batchToggleEdge hpre huv B q]
        by_cases hp : pred (u, v) q
        · have hqB : q ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩
          simp [hqB, hp]
        · have hqB : q ∉ B := fun h => hp (Finset.mem_filter.mp h).2
          simp [hqB, hp]
      · by_cases hp : pred (u, v) q
        · exact absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩⟩ hB
        · simp [hB, hp]
    obtain ⟨hpre2, hisS2, hisT2, hq2⟩ := batchAugment_pass_spec pred rest st1 hpre1 hne'
    refine ⟨hpre2, fun w => (hisS2 w).trans (hisS1 w), fun w => (hisT2 w).trans (hisT1 w),
      fun q => ?_⟩
    rw [List.foldl_cons, hq2 q, hq1 q, List.filter_cons]
    by_cases hp : pred (u, v) q <;> simp [hp]

private theorem batch_two_pass_eq_augmentEdges {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {verts : List V}
    (hverts : ∀ v, v ∈ verts) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) :
    let l1 := (distinctPairs verts).filter fun e => 1 ≤ (crossArcs π).count e
    let l2 := (distinctPairs verts).filter fun e => 2 ≤ (crossArcs π).count e
    (l1 ++ l2).foldl (fun acc e => toggleEdge acc e.1 e.2) F = augmentEdges F π := by
  intro l1 l2
  have hcount_eq : ∀ e : V × V, (l1 ++ l2).count e = (crossArcs π).count e := by
    intro ⟨u, v⟩
    rw [List.count_append]
    obtain ⟨hle2, hdiag⟩ := count_crossArcs_le_two hπ.1 (u, v)
    by_cases huv : u = v
    · subst huv
      have hnot : (u, u) ∉ distinctPairs verts := by simp [mem_distinctPairs hverts]
      have h1 : (u, u) ∉ l1 := fun h => hnot (List.mem_filter.mp h).1
      have h2 : (u, u) ∉ l2 := fun h => hnot (List.mem_filter.mp h).1
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2, hdiag rfl]
    · have hnd1 : l1.Nodup := (nodup_distinctPairs verts).filter _
      have hnd2 : l2.Nodup := (nodup_distinctPairs verts).filter _
      have hmem1 : (u, v) ∈ l1 ↔ 1 ≤ (crossArcs π).count (u, v) := by
        simp [l1, mem_distinctPairs hverts, huv]
      have hmem2 : (u, v) ∈ l2 ↔ 2 ≤ (crossArcs π).count (u, v) := by
        simp [l2, mem_distinctPairs hverts, huv]
      rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp only [hmem1, hmem2]
      split_ifs <;> omega
  exact foldl_toggleEdge_eq_augmentEdges_of_perm hF hπ (List.perm_iff_count.mpr hcount_eq)

/-- **Batch augmentation soundness** (Algorithm 1, `main.tex:643`): applying `batchAugmentOfList`
with per-query optional augmenting paths `paths` projects to `augmentEdges` for every augmented
query, leaves unaugmented queries unchanged, preserves `IsValidMergedState`, and increments
`flowValue` by `1` for every query with `paths q = some _`. -/
theorem batchAugmentOfList_spec [Fintype V] [Fintype Q] {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts)
    {paths : Q → Option (List (SplitVertex V))}
    (hpaths : ∀ q π, paths q = some π →
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
        (.outV (qs q).src) (.inV (qs q).tgt) π) :
    let st' := batchAugmentOfList verts st paths
    IsValidMergedState G qs st' ∧
    ∀ q : Q,
      match paths q with
      | some π =>
        queryEdges st' q = augmentEdges (queryEdges st q) π ∧
        flowValue (qs q).src (queryEdges st' q) = flowValue (qs q).src (queryEdges st q) + 1
      | none =>
        queryEdges st' q = queryEdges st q ∧
        flowValue (qs q).src (queryEdges st' q) = flowValue (qs q).src (queryEdges st q) := by
  let arcs : Q → List (V × V) := fun q =>
    match paths q with
    | some π => crossArcs π
    | none => []
  have hne : ∀ e ∈ distinctPairs verts, e.1 ≠ e.2 := fun ⟨u, v⟩ he =>
    (mem_distinctPairs hverts).mp he
  obtain ⟨hpre1, hisS1, hisT1, hq1⟩ :=
    batchAugment_pass_spec (fun e q => 1 ≤ (arcs q).count e) (distinctPairs verts) st
      hst.prehops_iff hne
  set st1 := (distinctPairs verts).foldl (fun acc e =>
    let B := Finset.univ.filter fun q => 1 ≤ (arcs q).count e
    if B.Nonempty then batchToggleEdge acc e.1 e.2 B else acc) st
  obtain ⟨hpre2, hisS2, hisT2, hq2⟩ :=
    batchAugment_pass_spec (fun e q => 2 ≤ (arcs q).count e) (distinctPairs verts) st1
      hpre1 hne
  set st2 := (distinctPairs verts).foldl (fun acc e =>
    let B := Finset.univ.filter fun q => 2 ≤ (arcs q).count e
    if B.Nonempty then batchToggleEdge acc e.1 e.2 B else acc) st1
  have hqe_refresh : ∀ q, queryEdges (refreshPinnerOfList verts st2) q = queryEdges st2 q :=
    fun q => by ext ⟨u, v⟩; simp [refreshPinnerOfList]
  have hqe_q : ∀ q : Q,
      match paths q with
      | some π => queryEdges (batchAugmentOfList verts st paths) q =
          augmentEdges (queryEdges st q) π
      | none => queryEdges (batchAugmentOfList verts st paths) q = queryEdges st q := by
    intro q
    change match paths q with
      | some π => queryEdges (refreshPinnerOfList verts st2) q = augmentEdges (queryEdges st q) π
      | none => queryEdges (refreshPinnerOfList verts st2) q = queryEdges st q
    rw [hqe_refresh q]
    cases hpq : paths q with
    | none =>
      have harc0 : arcs q = [] := by simp [arcs, hpq]
      have hf1 : (distinctPairs verts).filter (fun e => decide (1 ≤ (arcs q).count e)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e _; simp [harc0]
      have hf2 : (distinctPairs verts).filter (fun e => decide (2 ≤ (arcs q).count e)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e _; simp [harc0]
      rw [hq2 q, hq1 q, hf1, hf2]
      rfl
    | some π =>
      have harc : arcs q = crossArcs π := by simp [arcs, hpq]
      rw [hq2 q, hq1 q, ← List.foldl_append]
      simp only [harc]
      exact batch_two_pass_eq_augmentEdges (hst.query_flow q) hverts (hpaths q π hpq)
  have hflow_q : ∀ q, IsUnitVertexFlow G (qs q).src (qs q).tgt
      (queryEdges (batchAugmentOfList verts st paths) q) := by
    intro q
    have hq := hqe_q q
    cases hpq : paths q with
    | none =>
      rw [hpq] at hq
      rw [hq]
      exact hst.query_flow q
    | some π =>
      rw [hpq] at hq
      rw [hq]
      exact (augmentEdges_isUnitVertexFlow_and_value (hst.query_flow q) (hpaths q π hpq)).1
  refine ⟨?_, fun q => ?_⟩
  · refine
      { prehops_iff := hpre2
        isPinner_iff := fun v q => by
          change q ∈ (verts.foldl (fun acc w => acc ∪ st2.nexthops v w) ∅) \
            (st2.isS v ∪ st2.isT v) ↔ _
          rw [Finset.mem_sdiff, mem_foldl_union, Finset.mem_union,
            hisS2 v, hisS1 v, hisT2 v, hisT1 v, hst.isS_iff, hst.isT_iff,
            mem_innerVerts_iff]
          simp only [Finset.notMem_empty, false_or, not_or]
          constructor
          · rintro ⟨⟨w, _, hw⟩, hns, hnt⟩
            exact ⟨Ne.symm hns, Ne.symm hnt, w, by
              rw [show queryEdges (batchAugmentOfList verts st paths) q = queryEdges st2 q from
                hqe_refresh q]
              exact mem_queryEdges.mpr hw⟩
          · rintro ⟨hvs, hvt, w, hw⟩
            rw [show queryEdges (batchAugmentOfList verts st paths) q = queryEdges st2 q from
              hqe_refresh q] at hw
            exact ⟨⟨w, hverts w, mem_queryEdges.mp hw⟩, Ne.symm hvs, Ne.symm hvt⟩
        isS_iff := fun v q => by
          change q ∈ st2.isS v ↔ _
          rw [hisS2 v, hisS1 v]
          exact hst.isS_iff v q
        isT_iff := fun v q => by
          change q ∈ st2.isT v ↔ _
          rw [hisT2 v, hisT1 v]
          exact hst.isT_iff v q
        query_flow := hflow_q }
  · have hq := hqe_q q
    cases hpq : paths q with
    | none =>
      rw [hpq] at hq
      exact ⟨hq, by rw [hq]⟩
    | some π =>
      rw [hpq] at hq
      exact ⟨hq, by
        rw [hq]
        exact (augmentEdges_isUnitVertexFlow_and_value (hst.query_flow q) (hpaths q π hpq)).2⟩

end BatchUpdate

end Papers.arxiv_2502_16506
