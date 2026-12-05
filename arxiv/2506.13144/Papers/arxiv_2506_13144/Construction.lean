module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
   Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song, "EnhanceGraph: A
   Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor
   Search", arXiv:2506.13144, https://arxiv.org/abs/2506.13144. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_13144.Defs
public import Papers.arxiv_2506_13144.Search
public import Papers.arxiv_2506_13144.Voronoi

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conjugate Graph Update and Index Construction (Algorithms 3 & 4)

Formalization of **Section 5** (`\label{sec:solution2}`, `main.tex:379-490`) of `arXiv:2506.13144`:

- **Algorithm 3 (`\label{algo:conjugate_graph_evolve}`, `main.tex:388-420`)**:
  `approxKgNNs`, `selfGeneratedEdge`, `selfGeneratedSearchLog`, and `conjugateGraphUpdate`,
  together with:
  - `conjugateGraphUpdate_neighbors_subset` and `mem_conjugateGraphUpdate_of_mem_histLog`;
  - `conjugateGraphUpdate_fixes_historical_query` and
    `conjugateGraphUpdate_fixes_historical_query_recall1` (`main.tex:143, 241, 426, 433`):
    any historically failed query (or any future query converging to the same local optimum `x_l`
    with global optimum `x_g` recorded at parameter `L_2`) is guaranteed to recover the global
    optimum under Algorithm 2 with `L = L_2`;
  - `card_selfGeneratedSearchLog_le`: `|E_self| ≤ k_g * |D|`;
  - `card_rank_bounded_edges_le` (`main.tex:436`): if every added edge `(x_l, x_g)` has `x_l`
    within the top-`M` rank neighborhood of `x_g ∈ D`, then `|E| ≤ M * |D|` (`O(Mn)` bound).
- **Algorithm 4 (`\label{algo:construct_graph}`, `main.tex:443-475`)**:
  `addUndirectedEdgePruned`, `constructStep`, `constructPhase1`, and
  `constructProximityAndConjugate`, together with:
  - `constructProximityAndConjugate_disjoint`: Phase 2 eliminates all overlap (`G[x_b] ∩ G'[x_b]
    = ∅`, `main.tex:469, 483`);
  - `constructProximityAndConjugate_union_eq`: Phase 2 preserves `G[x_b] ∪ G'[x_b]`
    (`main.tex:486`);
  - `constructProximityAndConjugate_conjugate_card_le` and
    `constructProximityAndConjugate_conjugate_edgeCount_le`: `|G'[x_b]| ≤ k` and
    `G'.edgeCount ≤ k * |D|`;
  - `addUndirectedEdgePruned_backEdge_card_le`: back-edge pruning preserves the degree bound `r`.
- End-to-end EnhanceGraph pipeline theorem (`enhanceGraph_end_to_end_edgeCount_le`) and concrete
  intended-domain witness in `EuclideanSpace ℝ (Fin 2)` (`enhanceGraph_pipeline_euclidean_witness`).
-/

public section

namespace Papers.arxiv_2506_13144

section RankBound

variable {X : Type*}

/-- **Rank-bounded edge count theorem** (`main.tex:436`): if `M` bounds the size of the allowed
local-optimum set `rankSet x_g` for every base point `x_g ∈ D` (e.g., `NN_M(x_g)` when `M` is the
maximum rank of local optima in `NN_k(x_g)`), and every edge `(x_l, x_g) ∈ E` satisfies `x_g ∈ D`
and `x_l ∈ rankSet x_g`, then `|E| ≤ M * |D|` (the `O(Mn)` bound of `main.tex:436`). -/
theorem card_rank_bounded_edges_le {D : Finset X} {E : Finset (X × X)} {M : ℕ}
    (rankSet : X → Finset X)
    (hcard : ∀ x_g ∈ D, (rankSet x_g).card ≤ M)
    (hmem : ∀ e ∈ E, e.2 ∈ D ∧ e.1 ∈ rankSet e.2) :
    E.card ≤ M * D.card := by
  classical
  have hsub : E ⊆ D.biUnion (fun x_g ↦ (rankSet x_g).image (fun x_l ↦ (x_l, x_g))) := by
    intro e he
    rw [Finset.mem_biUnion]
    exact ⟨e.2, (hmem e he).1, Finset.mem_image.mpr ⟨e.1, (hmem e he).2, rfl⟩⟩
  have h1 : E.card ≤ ∑ x_g ∈ D, ((rankSet x_g).image (fun x_l ↦ (x_l, x_g))).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∑ x_g ∈ D, ((rankSet x_g).image (fun x_l ↦ (x_l, x_g))).card ≤
      ∑ _x_g ∈ D, M :=
    Finset.sum_le_sum fun x_g hxg ↦ le_trans Finset.card_image_le (hcard x_g hxg)
  have h3 : (∑ _x_g ∈ D, M) = M * D.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_trans h1 (h3 ▸ h2)

end RankBound

section ApproxKgNNs

variable {X : Type*} [PseudoMetricSpace X]

/-- Approximate `k_g`-NNs of base point `x_b` extracted from the construction log
`G[x_b] ∪ G'[x_b]` (Line 4 of Algorithm 3, `main.tex:397, 430, 486`). -/
noncomputable def approxKgNNs [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G G' : ProximityGraph D) (k_g : ℕ) (x_b : X) : Finset X :=
  topKByDist tie x_b k_g (G.neighbors x_b ∪ G'.neighbors x_b)

/-- Cardinality of `approxKgNNs` is at most `k_g`. -/
theorem card_approxKgNNs_le [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G G' : ProximityGraph D) (k_g : ℕ) (x_b : X) :
    (approxKgNNs tie G G' k_g x_b).card ≤ k_g :=
  card_topKByDist_le tie x_b k_g _

/-- `approxKgNNs` always returns a subset of the base dataset `D`. -/
theorem approxKgNNs_subset_dataset [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G G' : ProximityGraph D) (k_g : ℕ) (x_b : X) :
    approxKgNNs tie G G' k_g x_b ⊆ D :=
  Finset.Subset.trans (topKByDist_subset tie x_b k_g _)
    (Finset.union_subset (G.neighbors_subset x_b) (G'.neighbors_subset x_b))

end ApproxKgNNs

section Algorithm3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single self-generated search-log edge candidate for pair `(x_b, x_k)` (Lines 6–10 of
Algorithm 3, `main.tex:400-408`). -/
noncomputable def selfGeneratedEdge [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ)
    (x_b x_k : E) : Finset (E × E) :=
  let x_e := generatedQuery ω x_b x_k
  let R := (greedySearch tie G I x_e L_2 k).1
  if hR : R.Nonempty then
    let x_l := nearestByDist tie x_e R hR
    let cand := insert x_b (approxKgNNs tie G G' k_g x_b)
    let x_g := nearestByDist tie x_e cand (Finset.insert_nonempty x_b _)
    if x_l ≠ x_g then {(x_l, x_g)} else ∅
  else
    ∅

/-- Each pair `(x_b, x_k)` contributes at most one self-generated edge. -/
theorem card_selfGeneratedEdge_le_one [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ)
    (x_b x_k : E) :
    (selfGeneratedEdge tie G G' I L_2 k ω k_g x_b x_k).card ≤ 1 := by
  unfold selfGeneratedEdge
  dsimp only
  split_ifs <;> simp

/-- Complete set of self-generated search-log edges over all base points `x_b ∈ D` and their
approximate `k_g`-NNs (Lines 3–10 of Algorithm 3, `main.tex:396-410`). -/
noncomputable def selfGeneratedSearchLog [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) : Finset (E × E) :=
  D.biUnion fun x_b ↦
    (approxKgNNs tie G G' k_g x_b).biUnion fun x_k ↦
      selfGeneratedEdge tie G G' I L_2 k ω k_g x_b x_k

/-- **Self-generated log size bound**: Algorithm 3 generates at most `k_g * |D|` self-generated
search-log edges. -/
theorem card_selfGeneratedSearchLog_le [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) :
    (selfGeneratedSearchLog tie G G' I L_2 k ω k_g).card ≤ k_g * D.card := by
  unfold selfGeneratedSearchLog
  refine le_trans Finset.card_biUnion_le ?_
  have hinner : ∀ x_b ∈ D,
      ((approxKgNNs tie G G' k_g x_b).biUnion fun x_k ↦
        selfGeneratedEdge tie G G' I L_2 k ω k_g x_b x_k).card ≤ k_g := by
    intro x_b _
    refine le_trans Finset.card_biUnion_le ?_
    have hsum : ∑ x_k ∈ approxKgNNs tie G G' k_g x_b,
        (selfGeneratedEdge tie G G' I L_2 k ω k_g x_b x_k).card ≤
        ∑ _x_k ∈ approxKgNNs tie G G' k_g x_b, 1 :=
      Finset.sum_le_sum fun x_k _ ↦ card_selfGeneratedEdge_le_one tie G G' I L_2 k ω k_g x_b x_k
    simpa using le_trans hsum (by simpa using card_approxKgNNs_le tie G G' k_g x_b)
  have houter := Finset.sum_le_sum hinner
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using houter

/-- **Algorithm 3 (Conjugate Graph Update)** (`\label{algo:conjugate_graph_evolve}`,
`main.tex:388-420`): merges historical search-log pairs `histLog` (collected with search parameter
`L_2`) with the self-generated search log and inserts all resulting directed edges `(x_l, x_g)`
into `G'`. -/
noncomputable def conjugateGraphUpdate [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (histLog : Finset (E × E))
    (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) : ProximityGraph D :=
  G'.insertEdges (histLog ∪ selfGeneratedSearchLog tie G G' I L_2 k ω k_g)

/-- Algorithm 3 is monotone on conjugate-graph edges: all previously stored edges remain. -/
theorem conjugateGraphUpdate_neighbors_subset [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (histLog : Finset (E × E))
    (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) (u : E) :
    G'.neighbors u ⊆ (conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).neighbors u :=
  ProximityGraph.neighbors_subset_insertEdges G' _ u

/-- Every historical search-log pair `(x_l, x_g) ∈ histLog` with endpoints in `D` becomes a
directed edge in the updated conjugate graph. -/
theorem mem_conjugateGraphUpdate_of_mem_histLog [DecidableEq E] (tie : LinearOrder E)
    {D : Finset E} (G G' : ProximityGraph D) (I : Finset E) {histLog : Finset (E × E)}
    (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) {x_l x_g : E}
    (hl : x_l ∈ D) (hg : x_g ∈ D) (hmem : (x_l, x_g) ∈ histLog) :
    x_g ∈ (conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).neighbors x_l :=
  ProximityGraph.mem_neighbors_insertEdges_of_mem G' hl hg (Finset.mem_union_left _ hmem)

/-- **Historical / similar-query global-optimum guarantee** (`main.tex:143, 241, 426, 433`):
after Algorithm 3 updates `G'` using `histLog` recorded at search parameter `L_2`, running
Algorithm 2 (`greedySearchWithConjugate`) with `L = L_2` on any query `x_q` whose Algorithm 1
local optimum `x_l` and global optimum `x_g` satisfy `(x_l, x_g) ∈ histLog` (or `x_l = x_g`) is
guaranteed to return a global optimum. -/
theorem conjugateGraphUpdate_fixes_historical_query [DecidableEq E] (tie : LinearOrder E)
    {D : Finset E} (G G' : ProximityGraph D) {I : Finset E} (hI : I ⊆ D) (hIne : I.Nonempty)
    {histLog : Finset (E × E)} {L_2 k : ℕ} (hL : 0 < L_2) (hk : 0 < k)
    (ω : ℝ) (k_g : ℕ) {x_q x_g : E}
    (hg : IsGlobalOptimum D x_q x_g)
    (hlog :
      let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L_2 k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk)
      x_l = x_g ∨ (x_l, x_g) ∈ histLog) :
    let G'_upd := conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g
    ∃ hR' : (greedySearchWithConjugate tie G G'_upd I x_q L_2 k).1.Nonempty,
      IsGlobalOptimum D x_q
        (nearestByDist tie x_q (greedySearchWithConjugate tie G G'_upd I x_q L_2 k).1 hR') := by
  have hR := greedySearch_result_nonempty tie G hIne x_q hL hk
  let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L_2 k).1 hR
  have hxlD : x_l ∈ D :=
    (greedySearch_subset_dataset tie G hI x_q L_2 k).1 (nearestByDist_mem tie x_q _ hR)
  have hedge : x_g ∈ insert x_l
      ((conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).neighbors x_l) := by
    rcases hlog with rfl | hmem
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (mem_conjugateGraphUpdate_of_mem_histLog tie G G' I L_2 k ω k_g hxlD hg.mem hmem)
  exact greedySearchWithConjugate_recovers_globalOptimum tie G _ hI hIne hL hk hg hedge

/-- **Unique global optimum `Recall@1 = 1` guarantee after Algorithm 3**: under a unique global
optimum `x_g`, any query matching a recorded `(x_l, x_g) ∈ histLog` (or already hitting `x_l =
x_g`) achieves `x_g ∈ R'` and `Recall@1 = 1` under Algorithm 2 at `L = L_2`. -/
theorem conjugateGraphUpdate_fixes_historical_query_recall1 [DecidableEq E] (tie : LinearOrder E)
    {D : Finset E} (G G' : ProximityGraph D) {I : Finset E} (hI : I ⊆ D) (hIne : I.Nonempty)
    {histLog : Finset (E × E)} {L_2 k : ℕ} (hL : 0 < L_2) (hk : 0 < k)
    (ω : ℝ) (k_g : ℕ) {x_q x_g : E}
    (hu : IsUniqueGlobalOptimum D x_q x_g)
    (hlog :
      let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L_2 k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk)
      x_l = x_g ∨ (x_l, x_g) ∈ histLog) :
    let G'_upd := conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g
    x_g ∈ (greedySearchWithConjugate tie G G'_upd I x_q L_2 k).1 ∧
      recallAtK {x_g} (greedySearchWithConjugate tie G G'_upd I x_q L_2 k).1 1 = 1 := by
  have hR := greedySearch_result_nonempty tie G hIne x_q hL hk
  let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L_2 k).1 hR
  have hxlD : x_l ∈ D :=
    (greedySearch_subset_dataset tie G hI x_q L_2 k).1 (nearestByDist_mem tie x_q _ hR)
  have hedge : x_g ∈ insert x_l
      ((conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).neighbors x_l) := by
    rcases hlog with rfl | hmem
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (mem_conjugateGraphUpdate_of_mem_histLog tie G G' I L_2 k ω k_g hxlD hu.mem hmem)
  exact greedySearchWithConjugate_recall1_eq_one tie G _ hI hIne hL hk hu hedge

/-- Edge-count bound after Algorithm 3 without assuming a rank bound: adds at most
`|histLog| + k_g * |D|` edges to `G'`. -/
theorem edgeCount_conjugateGraphUpdate_le [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (G G' : ProximityGraph D) (I : Finset E) (histLog : Finset (E × E))
    (L_2 k : ℕ) (ω : ℝ) (k_g : ℕ) :
    (conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).edgeCount ≤
      G'.edgeCount + histLog.card + k_g * D.card := by
  unfold conjugateGraphUpdate
  have h1 := ProximityGraph.edgeCount_insertEdges_le G'
    (histLog ∪ selfGeneratedSearchLog tie G G' I L_2 k ω k_g)
  have h2 := Finset.card_union_le histLog (selfGeneratedSearchLog tie G G' I L_2 k ω k_g)
  have h3 := card_selfGeneratedSearchLog_le tie G G' I L_2 k ω k_g
  omega

/-- Edge-count bound after Algorithm 3 under the rank-`M` hypothesis of `main.tex:436`. -/
theorem edgeCount_conjugateGraphUpdate_le_of_rank_bound [DecidableEq E] (tie : LinearOrder E)
    {D : Finset E} (G G' : ProximityGraph D) (I : Finset E) (histLog : Finset (E × E))
    (L_2 k : ℕ) (ω : ℝ) (k_g M : ℕ) (rankSet : E → Finset E)
    (hcard : ∀ x_g ∈ D, (rankSet x_g).card ≤ M)
    (hmem : ∀ e ∈ histLog ∪ selfGeneratedSearchLog tie G G' I L_2 k ω k_g,
      e.2 ∈ D ∧ e.1 ∈ rankSet e.2) :
    (conjugateGraphUpdate tie G G' I histLog L_2 k ω k_g).edgeCount ≤
      G'.edgeCount + M * D.card := by
  unfold conjugateGraphUpdate
  have h1 := ProximityGraph.edgeCount_insertEdges_le G'
    (histLog ∪ selfGeneratedSearchLog tie G G' I L_2 k ω k_g)
  have h2 := card_rank_bounded_edges_le rankSet hcard hmem
  omega

end Algorithm3

section BackEdgePruning

variable {X : Type*}

/-- Single undirected edge insertion between `x_b` and `x_n` followed by pruning `G[x_n]` if its
degree exceeds `r` (Lines 5–7 of Algorithm 4, `main.tex:455-460`). -/
def addUndirectedEdgePruned [DecidableEq X] {D : Finset X}
    (prune : X → Finset X → ℕ → Finset X) (r : ℕ) (x_b : X)
    (G : ProximityGraph D) (x_n : X) : ProximityGraph D :=
  let G₁ := (G.insertEdge x_b x_n).insertEdge x_n x_b
  if r < (G₁.neighbors x_n).card then
    G₁.setNeighbors x_n (prune x_n (G₁.neighbors x_n) r)
  else
    G₁

/-- Back-edge pruning invariant (Lines 6–7 of Algorithm 4, `main.tex:458-460`): whenever `prune`
outputs a subset of size `≤ r`, the updated out-degree of `x_n` after `addUndirectedEdgePruned`
is bounded by `r` whenever `x_n ∈ D`. -/
theorem addUndirectedEdgePruned_backEdge_card_le [DecidableEq X] {D : Finset X}
    (prune : X → Finset X → ℕ → Finset X)
    (h_card : ∀ x S m, (prune x S m).card ≤ m)
    (r : ℕ) (x_b : X) (G : ProximityGraph D) {x_n : X} (hxn : x_n ∈ D) :
    ((addUndirectedEdgePruned prune r x_b G x_n).neighbors x_n).card ≤ r := by
  unfold addUndirectedEdgePruned
  dsimp only
  split_ifs with hgt
  · rw [ProximityGraph.neighbors_setNeighbors_self _ hxn]
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (h_card x_n _ r)
  · exact not_lt.mp hgt

end BackEdgePruning

section Algorithm4

variable {X : Type*} [PseudoMetricSpace X]

/-- Single base-point step of Phase 1 of Algorithm 4 (Lines 2–8, `main.tex:450-464`): runs
`GreedySearch(G, I, x_b, L_1, k)`, prunes visited set `V_b` to `N_b`, inserts edges between `x_b`
and each `x_n ∈ N_b` with reverse-edge pruning, and stores construction log `R` in `G'[x_b]`. -/
noncomputable def constructStep [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (prune : X → Finset X → ℕ → Finset X) (I : Finset X) (L_1 k r : ℕ)
    (acc : ProximityGraph D × ProximityGraph D) (x_b : X) :
    ProximityGraph D × ProximityGraph D :=
  let res := greedySearch tie acc.1 I x_b L_1 k
  let N_b := prune x_b (res.2 ∩ D) r
  let G_next :=
    (N_b.sort tie.le).foldl (addUndirectedEdgePruned prune r x_b) acc.1
  let G'_next := acc.2.setNeighbors x_b res.1
  (G_next, G'_next)

/-- Phase 1 of Algorithm 4 (`main.tex:450-464`): iterates `constructStep` across all base points
`x_b ∈ D` (in deterministic `tie.le` order). -/
noncomputable def constructPhase1 [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (prune : X → Finset X → ℕ → Finset X) (G G' : ProximityGraph D)
    (I : Finset X) (L_1 k r : ℕ) : ProximityGraph D × ProximityGraph D :=
  (D.sort tie.le).foldl (constructStep tie prune I L_1 k r) (G, G')

/-- **Algorithm 4 (Proximity and Conjugate Graph Construction)** (`\label{algo:construct_graph}`,
`main.tex:443-475`): runs Phase 1 (`constructPhase1`) to build `(G₁, G'₁)` and then Phase 2
(`main.tex:468-470`) to remove edges in `G₁` from `G'₁`. -/
noncomputable def constructProximityAndConjugate [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (G G' : ProximityGraph D)
    (I : Finset X) (L_1 k r : ℕ) : ProximityGraph D × ProximityGraph D :=
  let p1 := constructPhase1 tie prune G G' I L_1 k r
  (p1.1, ProximityGraph.removeOverlap p1.1 p1.2)

/-- **Phase 2 disjointness invariant** (`main.tex:469, 483`): after Algorithm 4, the proximity
graph `G_out` and conjugate graph `G'_out` share zero redundant directed edges. -/
theorem constructProximityAndConjugate_disjoint [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (G G' : ProximityGraph D)
    (I : Finset X) (L_1 k r : ℕ) (x_b : X) :
    let out := constructProximityAndConjugate tie prune G G' I L_1 k r
    Disjoint (out.1.neighbors x_b) (out.2.neighbors x_b) :=
  ProximityGraph.disjoint_removeOverlap _ _ x_b

/-- **Construction-log preservation / union identity** (`main.tex:486`): Phase 2 overlap removal
preserves the union `G[x_b] ∪ G'[x_b]` of Phase 1's proximity and conjugate graphs. -/
theorem constructProximityAndConjugate_union_eq [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (G G' : ProximityGraph D)
    (I : Finset X) (L_1 k r : ℕ) (x_b : X) :
    let p1 := constructPhase1 tie prune G G' I L_1 k r
    let out := constructProximityAndConjugate tie prune G G' I L_1 k r
    out.1.neighbors x_b ∪ out.2.neighbors x_b = p1.1.neighbors x_b ∪ p1.2.neighbors x_b :=
  ProximityGraph.union_removeOverlap _ _ x_b

private theorem constructStep_conjugate_card_le [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (I : Finset X) (L_1 k r : ℕ)
    (acc : ProximityGraph D × ProximityGraph D) (x_b : X)
    (hacc : ∀ u, (acc.2.neighbors u).card ≤ k) :
    ∀ u, ((constructStep tie prune I L_1 k r acc x_b).2.neighbors u).card ≤ k := by
  intro u
  unfold constructStep
  dsimp only
  by_cases hu : u = x_b
  · subst hu
    by_cases hmem : u ∈ D
    · rw [ProximityGraph.neighbors_setNeighbors_self _ hmem]
      exact le_trans (Finset.card_le_card Finset.inter_subset_left)
        (greedySearch_result_card_le tie acc.1 I u L_1 k)
    · rw [ProximityGraph.neighbors_of_notMem _ u hmem, Finset.card_empty]
      exact Nat.zero_le k
  · rw [ProximityGraph.neighbors_setNeighbors_ne _ hu]
    exact hacc u

private theorem foldl_constructStep_conjugate_card_le [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (I : Finset X) (L_1 k r : ℕ)
    (l : List X) (acc : ProximityGraph D × ProximityGraph D)
    (hacc : ∀ u, (acc.2.neighbors u).card ≤ k) :
    ∀ u, ((l.foldl (constructStep tie prune I L_1 k r) acc).2.neighbors u).card ≤ k := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a _ ih =>
    exact ih _ (constructStep_conjugate_card_le tie prune I L_1 k r acc a hacc)

/-- **Per-node conjugate degree bound after Algorithm 4**: starting from an initial conjugate
graph of degree `≤ k` (in particular `ProximityGraph.empty D`), every node in the output conjugate
graph of Algorithm 4 has out-degree at most `k`. -/
theorem constructProximityAndConjugate_conjugate_card_le [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (prune : X → Finset X → ℕ → Finset X) (G G' : ProximityGraph D)
    (I : Finset X) (L_1 k r : ℕ)
    (hG' : ∀ u, (G'.neighbors u).card ≤ k) (u : X) :
    ((constructProximityAndConjugate tie prune G G' I L_1 k r).2.neighbors u).card ≤ k := by
  have h1 := foldl_constructStep_conjugate_card_le tie prune I L_1 k r (D.sort tie.le) (G, G') hG' u
  exact le_trans (ProximityGraph.card_neighbors_removeOverlap_le _ _ u) h1

/-- **Total conjugate edge-count bound after Algorithm 4**: starting from `ProximityGraph.empty D`
(or any `G'` with out-degrees `≤ k`), Algorithm 4 produces a conjugate graph with at most
`k * |D|` directed edges. -/
theorem constructProximityAndConjugate_conjugate_edgeCount_le [DecidableEq X]
    (tie : LinearOrder X) {D : Finset X} (prune : X → Finset X → ℕ → Finset X)
    (G G' : ProximityGraph D) (I : Finset X) (L_1 k r : ℕ)
    (hG' : ∀ u, (G'.neighbors u).card ≤ k) :
    (constructProximityAndConjugate tie prune G G' I L_1 k r).2.edgeCount ≤ k * D.card :=
  ProximityGraph.edgeCount_le_mul_card _ fun u _ ↦
    constructProximityAndConjugate_conjugate_card_le tie prune G G' I L_1 k r hG' u

end Algorithm4

section EndToEndPipeline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **End-to-end EnhanceGraph space bound** (Algorithm 4 followed by Algorithm 3 under the
rank-`M` bound of `main.tex:436`): constructing `(G_c, G'_c)` from an empty conjugate graph via
Algorithm 4 and updating `G'_c` via Algorithm 3 yields a final conjugate graph with at most
`(k + M) * |D|` directed edges. -/
theorem enhanceGraph_end_to_end_edgeCount_le [DecidableEq E] (tie : LinearOrder E) {D : Finset E}
    (prune : E → Finset E → ℕ → Finset E) (G_init : ProximityGraph D) (I : Finset E)
    (histLog : Finset (E × E)) (L_1 L_2 k r k_g M : ℕ) (ω : ℝ) (rankSet : E → Finset E)
    (hcard : ∀ x_g ∈ D, (rankSet x_g).card ≤ M)
    (hmem :
      let built :=
        constructProximityAndConjugate tie prune G_init (ProximityGraph.empty D) I L_1 k r
      ∀ e ∈ histLog ∪ selfGeneratedSearchLog tie built.1 built.2 I L_2 k ω k_g,
        e.2 ∈ D ∧ e.1 ∈ rankSet e.2) :
    let built := constructProximityAndConjugate tie prune G_init (ProximityGraph.empty D) I L_1 k r
    (conjugateGraphUpdate tie built.1 built.2 I histLog L_2 k ω k_g).edgeCount ≤
      (k + M) * D.card := by
  dsimp only
  let built := constructProximityAndConjugate tie prune G_init (ProximityGraph.empty D) I L_1 k r
  have h1 : built.2.edgeCount ≤ k * D.card :=
    constructProximityAndConjugate_conjugate_edgeCount_le tie prune G_init
      (ProximityGraph.empty D) I L_1 k r (fun u ↦ by simp)
  have h2 := edgeCount_conjugateGraphUpdate_le_of_rank_bound tie built.1 built.2 I histLog
    L_2 k ω k_g M rankSet hcard hmem
  calc
    (conjugateGraphUpdate tie built.1 built.2 I histLog L_2 k ω k_g).edgeCount
      ≤ built.2.edgeCount + M * D.card := h2
    _ ≤ k * D.card + M * D.card := Nat.add_le_add_right h1 _
    _ = (k + M) * D.card := (Nat.add_mul k M D.card).symm

end EndToEndPipeline

section PipelineWitness

private theorem eucl2_ne_fst {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![a₂, b₂] := by
  intro heq
  have h0 := congrFun (congrArg WithLp.ofLp heq) 0
  exact h h0

private theorem eucl2_ne_snd {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![a₂, b₂] := by
  intro heq
  have h1 := congrFun (congrArg WithLp.ofLp heq) 1
  exact h h1

/-- **Concrete intended-domain end-to-end witness in `EuclideanSpace ℝ (Fin 2)`**: instantiates
the full EnhanceGraph pipeline (Algorithm 4 with `topKByDist` pruning → Algorithm 3 with
`ω = 0.51`, `k_g = 2`, and a historical log entry → Algorithm 2) on a non-degenerate 5-point
dataset in `ℝ²`, certifying disjointness after Algorithm 4, total edge-count bounds, and exact
`Recall@1 = 1` recovery on the historically logged query for every tie-breaker `tie`. -/
theorem enhanceGraph_pipeline_euclidean_witness
    (tie : LinearOrder (EuclideanSpace ℝ (Fin 2))) :
    ∃ (D : Finset (EuclideanSpace ℝ (Fin 2)))
      (G_init : ProximityGraph D)
      (I : Finset (EuclideanSpace ℝ (Fin 2)))
      (histLog : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (x_q x_g : EuclideanSpace ℝ (Fin 2)),
      D.card = 5 ∧ I ⊆ D ∧ I.Nonempty ∧
      IsUniqueGlobalOptimum D x_q x_g ∧
      let prune : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) → ℕ →
          Finset (EuclideanSpace ℝ (Fin 2)) :=
        fun x S m ↦ topKByDist tie x m S
      let built := constructProximityAndConjugate tie prune G_init (ProximityGraph.empty D) I 3 2 2
      let G'_upd := conjugateGraphUpdate tie built.1 built.2 I histLog 2 2 (51 / 100 : ℝ) 2
      (∀ u, Disjoint (built.1.neighbors u) (built.2.neighbors u)) ∧
      built.2.edgeCount ≤ 2 * 5 ∧
      G'_upd.edgeCount ≤ 2 * 5 + histLog.card + 2 * 5 ∧
      x_g ∈ (greedySearchWithConjugate tie built.1 G'_upd I x_q 2 2).1 ∧
      recallAtK {x_g} (greedySearchWithConjugate tie built.1 G'_upd I x_q 2 2).1 1 = 1 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let p₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  have ne01 : p₀ ≠ p₁ := eucl2_ne_fst (by norm_num)
  have ne02 : p₀ ≠ p₂ := eucl2_ne_snd (by norm_num)
  have ne03 : p₀ ≠ p₃ := eucl2_ne_fst (by norm_num)
  have ne04 : p₀ ≠ p₄ := eucl2_ne_snd (by norm_num)
  have ne12 : p₁ ≠ p₂ := eucl2_ne_fst (by norm_num)
  have ne13 : p₁ ≠ p₃ := eucl2_ne_fst (by norm_num)
  have ne14 : p₁ ≠ p₄ := eucl2_ne_fst (by norm_num)
  have ne23 : p₂ ≠ p₃ := eucl2_ne_fst (by norm_num)
  have ne24 : p₂ ≠ p₄ := eucl2_ne_snd (by norm_num)
  have ne34 : p₃ ≠ p₄ := eucl2_ne_fst (by norm_num)
  let D : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂, p₃, p₄}
  have hD_card : D.card = 5 := by
    simp [D, ne01, ne02, ne03, ne04, ne12, ne13, ne14, ne23, ne24, ne34]
  let I : Finset (EuclideanSpace ℝ (Fin 2)) := {p₃}
  have hI_sub : I ⊆ D := Finset.singleton_subset_iff.mpr (by simp [D])
  have hI_ne : I.Nonempty := ⟨p₃, by simp [I]⟩
  let prune : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) → ℕ →
      Finset (EuclideanSpace ℝ (Fin 2)) := fun x S m ↦ topKByDist tie x m S
  let G_init := ProximityGraph.empty D
  let built := constructProximityAndConjugate tie prune G_init (ProximityGraph.empty D) I 3 2 2
  have hR_ne :=
    greedySearch_result_nonempty tie built.1 hI_ne p₀ (L := 2) (k := 2) (by norm_num) (by norm_num)
  let x_l := nearestByDist tie p₀ (greedySearch tie built.1 I p₀ 2 2).1 hR_ne
  let histLog : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {(x_l, p₀)}
  have hu : IsUniqueGlobalOptimum D p₀ p₀ := by
    refine isUniqueGlobalOptimum_iff.mpr ⟨by simp [D], fun b _ hne ↦ ?_⟩
    rw [dist_self]
    exact dist_pos.mpr hne
  have hrec := conjugateGraphUpdate_fixes_historical_query_recall1 tie built.1 built.2 hI_sub hI_ne
    (L_2 := 2) (k := 2) (by norm_num) (by norm_num) (51 / 100 : ℝ) 2 hu
    (Or.inr (Finset.mem_singleton_self _))
  refine ⟨D, G_init, I, histLog, p₀, p₀, hD_card, hI_sub, hI_ne, hu, ?_, ?_, ?_, hrec.1, hrec.2⟩
  · intro u
    exact constructProximityAndConjugate_disjoint tie prune G_init (ProximityGraph.empty D)
      I 3 2 2 u
  · have h := constructProximityAndConjugate_conjugate_edgeCount_le tie prune G_init
      (ProximityGraph.empty D) I 3 2 2 (fun u ↦ by simp)
    simpa [hD_card] using h
  · have h1 : built.2.edgeCount ≤ 2 * 5 := by
      have h := constructProximityAndConjugate_conjugate_edgeCount_le tie prune G_init
        (ProximityGraph.empty D) I 3 2 2 (fun u ↦ by simp)
      simpa [hD_card] using h
    have h2 : (conjugateGraphUpdate tie built.1 built.2 I histLog 2 2 (51 / 100 : ℝ) 2).edgeCount ≤
        built.2.edgeCount + histLog.card + 2 * 5 := by
      have h := edgeCount_conjugateGraphUpdate_le tie built.1 built.2 I histLog 2 2 (51 / 100 : ℝ) 2
      simpa [hD_card] using h
    exact le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)

end PipelineWitness

end Papers.arxiv_2506_13144
