module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_10230.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Bounded BFS and Probability Lifting on Degree-Preserving Subgraphs

Formalizes the random neighbor oracle query model, Algorithm 1 (`RandomBoundedBFS`), Markov state
transition probabilities and expectations, and Lemma 3.5 (`\label{lem:high-proba}`, probability
lifting from a $c$-degree preserving subgraph $G'$ to $G$) from Humeau, Kanté, Mock, Picavet, and
Vigny, *"Testing $H$-freeness on sparse graphs, the case of bounded expansion"*
(`arXiv:2511.10230v1`).

## Main declarations

* `Papers.arxiv_2511_10230.validNeighborQueries`, `Papers.arxiv_2511_10230.validLayerQueries`,
  `Papers.arxiv_2511_10230.validNeighborQueries_subset_of_isDegreePreservedVertex`,
  `Papers.arxiv_2511_10230.mul_card_validNeighborQueries_le`,
  `Papers.arxiv_2511_10230.validLayerQueries_subset_of_isDegreePreserving`,
  `Papers.arxiv_2511_10230.mul_card_validLayerQueries_le`
* `Papers.arxiv_2511_10230.BfsState`, `Papers.arxiv_2511_10230.bfsInitState`,
  `Papers.arxiv_2511_10230.bfsOutputGraph`, `Papers.arxiv_2511_10230.bfsQueriedNeighbors`,
  `Papers.arxiv_2511_10230.bfsQueriedEdges`, `Papers.arxiv_2511_10230.bfsNextState`
* `Papers.arxiv_2511_10230.bfsStateProb`, `Papers.arxiv_2511_10230.bfsStateExpect`,
  `Papers.arxiv_2511_10230.randomBoundedBfsOnProb`,
  `Papers.arxiv_2511_10230.randomBoundedBfsOnExpect`,
  `Papers.arxiv_2511_10230.randomBoundedBfsProb`,
  `Papers.arxiv_2511_10230.randomBoundedBfsProb_copy_eq_zero_of_free`
* `Papers.arxiv_2511_10230.bfsMaxQueries`, `Papers.arxiv_2511_10230.bfsLayerQueryBound`,
  `Papers.arxiv_2511_10230.le_bfsStateExpect_of_isDegreePreservingSubgraph`,
  `Papers.arxiv_2511_10230.le_bfsStateProb_of_isDegreePreservingSubgraph`,
  `Papers.arxiv_2511_10230.randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph`,
  `Papers.arxiv_2511_10230.le_randomBoundedBfsProb_of_isDegreePreservingCopySet`

## Source correspondence

* Random neighbor oracle (`2-prelim.tex:76, 135`) ↔ `validNeighborQueries`, `validLayerQueries`,
  `validNeighborQueries_subset_of_isDegreePreservedVertex`, `mul_card_validNeighborQueries_le`,
  `validLayerQueries_subset_of_isDegreePreserving`, `mul_card_validLayerQueries_le`.
* Algorithm 1 `RandomBoundedBFS` (`2-prelim.tex:125-148`) ↔ `BfsState`, `bfsInitState`,
  `bfsOutputGraph`, `bfsQueriedNeighbors`, `bfsQueriedEdges`, `bfsNextState`, `bfsStateProb`,
  `bfsStateExpect`, `randomBoundedBfsOnProb`, `randomBoundedBfsOnExpect`, `randomBoundedBfsProb`,
  `bfsMaxQueries`, `bfsLayerQueryBound`.
* Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`, `6-conf-appendix.tex:5-43`) ↔
  `le_bfsStateExpect_of_isDegreePreservingSubgraph`,
  `le_bfsStateProb_of_isDegreePreservingSubgraph`,
  `mul_randomBoundedBfsOnExpect_le_of_isDegreePreservingSubgraph`,
  `mul_randomBoundedBfsOnProb_le_randomBoundedBfsProb_of_isDegreePreservingSubgraph`,
  `randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph`,
  `randomBoundedBfsProb_eq_subgraph_ge_of_isDegreePreservingSubgraph`,
  `randomBoundedBfsProb_ge_pow_add_one_of_le_one`,
  `le_randomBoundedBfsProb_of_isDegreePreservingCopySet`.

## Formalization Notes

* **Total query exponent in Lemma 3.5 (`3-graph-version.tex:68-70`, `6-conf-appendix.tex:35-38`)**:
  `RandomBoundedBFS(G, t, d)` from a single vertex makes at most
  $\sum_{i=0}^{t-1} d^{i+1} = \mathrm{bfsMaxQueries}(d, t)$ queries across $t$ layers (equal to
  $d^t$ when $t = 1$ or $d = 1$, and strictly larger when $d \ge 2$ and $t \ge 2$). We prove
  Lemma 3.5 with exponent `bfsMaxQueries d t + 1` for all $d, t$ and with literal exponent
  $d^t + 1$ when $t \le 1$ (`randomBoundedBfsProb_ge_pow_add_one_of_le_one`).
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. Random Neighbor Oracle Queries (`2-prelim.tex:76, 135`) -/

section Queries

variable [Fintype V] [DecidableEq V]

/-- Valid random neighbor query responses on `u` in `G` (`2-prelim.tex:76`): `some w` for each
neighbor `w` of `u`, or `none` if `u` has degree `0`. -/
def validNeighborQueries (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset (Option V) :=
  if (G.neighborFinset u).Nonempty then (G.neighborFinset u).image Option.some else {none}
theorem validNeighborQueries_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    validNeighborQueries G u = if (G.neighborFinset u).Nonempty then
      (G.neighborFinset u).image Option.some else {none} := by unfold validNeighborQueries; rfl
theorem validNeighborQueries_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (h : 0 < G.degree u) : validNeighborQueries G u = (G.neighborFinset u).image Option.some := by
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at h; simp [validNeighborQueries, h]
theorem validNeighborQueries_of_degree_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (h : G.degree u = 0) : validNeighborQueries G u = {none} := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h; simp [validNeighborQueries, h]
theorem validNeighborQueries_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (validNeighborQueries G u).Nonempty := by
  rw [validNeighborQueries]; split_ifs with h
  · exact h.image Option.some
  · exact Finset.singleton_nonempty none
theorem card_validNeighborQueries_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (h : 0 < G.degree u) : (validNeighborQueries G u).card = G.degree u := by
  rw [validNeighborQueries_of_degree_pos h,
    Finset.card_image_of_injective _ (Option.some_injective V), card_neighborFinset_eq_degree]
theorem card_validNeighborQueries_of_degree_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (h : G.degree u = 0) : (validNeighborQueries G u).card = 1 := by
  rw [validNeighborQueries_of_degree_eq_zero h, Finset.card_singleton]
theorem card_validNeighborQueries_pos (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    0 < (validNeighborQueries G u).card := (validNeighborQueries_nonempty G u).card_pos
@[simp] theorem some_mem_validNeighborQueries_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} : some w ∈ validNeighborQueries G u ↔ G.Adj u w := by
  rw [validNeighborQueries]; split_ifs with h
  · simp [mem_neighborFinset]
  · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
    exact fun hadj ↦ h ⟨w, (mem_neighborFinset G u w).mpr hadj⟩
@[simp] theorem none_mem_validNeighborQueries_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} : none ∈ validNeighborQueries G u ↔ G.degree u = 0 := by
  rw [validNeighborQueries]; split_ifs with h
  · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
    rw [← card_neighborFinset_eq_degree]; exact h.card_pos.ne'
  · simp only [Finset.mem_singleton, true_iff, ← card_neighborFinset_eq_degree,
      Finset.card_eq_zero]
    exact Finset.not_nonempty_iff_eq_empty.mp h

/-- If `G' ≤ G`, `0 < c`, and `u` is `c`-degree preserved in `G'`, then
`validNeighborQueries G' u ⊆ validNeighborQueries G u`. -/
theorem validNeighborQueries_subset_of_isDegreePreservedVertex
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {c : ℝ} {u : V}
    (hle : G' ≤ G) (hc : 0 < c) (hdeg : IsDegreePreservedVertex G G' c u) :
    validNeighborQueries G' u ⊆ validNeighborQueries G u := by
  rcases Nat.eq_zero_or_pos (G'.degree u) with hzero | hpos
  · have hGzero : G.degree u = 0 := by
      rw [isDegreePreservedVertex_iff, hzero, Nat.cast_zero] at hdeg
      exact Nat.cast_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hdeg hc) (Nat.cast_nonneg _))
    rw [validNeighborQueries_of_degree_eq_zero hzero, validNeighborQueries_of_degree_eq_zero hGzero]
  · intro x hx; rw [validNeighborQueries_of_degree_pos hpos, Finset.mem_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    exact some_mem_validNeighborQueries_iff.mpr (hle ((mem_neighborFinset G' u w).mp hw))

/-- If `G' ≤ G`, `0 < c ≤ 1`, and `u` is `c`-degree preserved in `G'`, then
`c * |validNeighborQueries G u| ≤ |validNeighborQueries G' u|`. -/
theorem mul_card_validNeighborQueries_le
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {c : ℝ} {u : V}
    (hle : G' ≤ G) (hc0 : 0 < c) (hc1 : c ≤ 1) (hdeg : IsDegreePreservedVertex G G' c u) :
    c * ((validNeighborQueries G u).card : ℝ) ≤ ((validNeighborQueries G' u).card : ℝ) := by
  rcases Nat.eq_zero_or_pos (G'.degree u) with hzero | hpos
  · have hGzero : G.degree u = 0 := by
      rw [isDegreePreservedVertex_iff, hzero, Nat.cast_zero] at hdeg
      exact Nat.cast_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hdeg hc0) (Nat.cast_nonneg _))
    rw [card_validNeighborQueries_of_degree_eq_zero hzero,
      card_validNeighborQueries_of_degree_eq_zero hGzero, Nat.cast_one, mul_one]; exact hc1
  · have hGpos : 0 < G.degree u := lt_of_lt_of_le hpos (SimpleGraph.degree_le_of_le hle)
    rw [card_validNeighborQueries_of_degree_pos hpos, card_validNeighborQueries_of_degree_pos hGpos]
    exact isDegreePreservedVertex_iff.mp hdeg

/-- Valid layer query assignments `q : cur → Fin d → Option V` (`2-prelim.tex:134-135`). -/
def validLayerQueries (G : SimpleGraph V) [DecidableRel G.Adj] (cur : Finset V) (d : ℕ) :
    Finset (cur → Fin d → Option V) :=
  Fintype.piFinset (fun u : cur ↦ Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G u.1))
theorem validLayerQueries_def (G : SimpleGraph V) [DecidableRel G.Adj] (cur : Finset V) (d : ℕ) :
    validLayerQueries G cur d = Fintype.piFinset
      (fun u : cur ↦ Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G u.1)) := by
  unfold validLayerQueries; rfl
@[simp] theorem mem_validLayerQueries_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {cur : Finset V} {d : ℕ} {q : cur → Fin d → Option V} :
    q ∈ validLayerQueries G cur d ↔
      ∀ (u : cur) (j : Fin d), q u j ∈ validNeighborQueries G u.1 := by
  simp [validLayerQueries, Fintype.mem_piFinset]
theorem card_validLayerQueries (G : SimpleGraph V) [DecidableRel G.Adj] (cur : Finset V) (d : ℕ) :
    (validLayerQueries G cur d).card = ∏ u : cur, (validNeighborQueries G u.1).card ^ d := by
  simp [validLayerQueries, Fintype.card_piFinset]
theorem card_validLayerQueries_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (cur : Finset V) (d : ℕ) : 0 < (validLayerQueries G cur d).card := by
  rw [card_validLayerQueries]
  exact Finset.prod_pos (fun u _ ↦ pow_pos (card_validNeighborQueries_pos G u.1) d)

/-- If `G' ≤ G`, `0 < c`, and every `u ∈ cur` is `c`-degree preserved in `G'`, then
`validLayerQueries G' cur d ⊆ validLayerQueries G cur d`. -/
theorem validLayerQueries_subset_of_isDegreePreserving
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {cur : Finset V} {d : ℕ} {c : ℝ} (hle : G' ≤ G) (hc : 0 < c)
    (hdeg : ∀ u ∈ cur, IsDegreePreservedVertex G G' c u) :
    validLayerQueries G' cur d ⊆ validLayerQueries G cur d := by
  intro q hq; rw [mem_validLayerQueries_iff] at hq ⊢
  exact fun u j ↦
    validNeighborQueries_subset_of_isDegreePreservedVertex hle hc (hdeg u.1 u.2) (hq u j)

/-- If `G' ≤ G`, `0 < c ≤ 1`, every `u ∈ cur` is `c`-degree preserved in `G'`, and
`cur.card ≤ m`, then `c ^ (d * m) * |validLayerQueries G cur d| ≤ |validLayerQueries G' cur d|`. -/
theorem mul_card_validLayerQueries_le
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {cur : Finset V} {d m : ℕ} {c : ℝ} (hle : G' ≤ G) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdeg : ∀ u ∈ cur, IsDegreePreservedVertex G G' c u) (hcard : cur.card ≤ m) :
    c ^ (d * m) * ((validLayerQueries G cur d).card : ℝ) ≤
      ((validLayerQueries G' cur d).card : ℝ) := by
  have hfactor : ∀ u ∈ (Finset.univ : Finset cur),
      c ^ d * (((validNeighborQueries G u.1).card : ℝ) ^ d) ≤
        (((validNeighborQueries G' u.1).card : ℝ) ^ d) := by
    intro u _; rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_card_validNeighborQueries_le hle hc0 hc1 (hdeg u.1 u.2)) d
  have hprod := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← pow_mul] at hprod
  have hcur : c ^ (d * cur.card) * ((validLayerQueries G cur d).card : ℝ) ≤
      ((validLayerQueries G' cur d).card : ℝ) := by
    rw [card_validLayerQueries, card_validLayerQueries, Nat.cast_prod, Nat.cast_prod]
    simpa only [Nat.cast_pow] using hprod
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc0.le hc1 (Nat.mul_le_mul_left d hcard)) (Nat.cast_nonneg _)).trans hcur

end Queries

/-! ### 2. Algorithm 1: `RandomBoundedBFS` State and Layer Transition (`2-prelim.tex:125-148`) -/

/-- State of Algorithm 1 (`RandomBoundedBFS`, `2-prelim.tex:130-145`) between layers. -/
@[ext]
structure BfsState (V : Type*) where
  /-- The frontier of vertices to be queried in the current BFS layer (`current_vertices`). -/
  currentVertices : Finset V
  /-- The set of vertices already processed in earlier BFS layers (`seen_vertices`). -/
  seenVertices : Finset V
  /-- The set of edges discovered so far (`final_edges`). -/
  finalEdges : Finset (Sym2 V)
  deriving DecidableEq

/-- Initial state of `RandomBoundedBFS` after picking a starting vertex `v`
(`2-prelim.tex:129-131`). -/
def bfsInitState (v : V) : BfsState V := ⟨{v}, ∅, ∅⟩
theorem bfsInitState_def (v : V) : bfsInitState v = ⟨{v}, ∅, ∅⟩ := by unfold bfsInitState; rfl
@[simp] theorem bfsInitState_currentVertices (v : V) : (bfsInitState v).currentVertices = {v} := by
  unfold bfsInitState; rfl
@[simp] theorem bfsInitState_seenVertices (v : V) : (bfsInitState v).seenVertices = ∅ := by
  unfold bfsInitState; rfl
@[simp] theorem bfsInitState_finalEdges (v : V) : (bfsInitState v).finalEdges = ∅ := by
  unfold bfsInitState; rfl
theorem card_currentVertices_bfsInitState (v : V) : (bfsInitState v).currentVertices.card = 1 := by
  rw [bfsInitState_currentVertices, Finset.card_singleton]

/-- The graph returned by `RandomBoundedBFS` from a state `st` (`2-prelim.tex:147`). -/
def bfsOutputGraph (st : BfsState V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (st.finalEdges : Set (Sym2 V))
theorem bfsOutputGraph_def (st : BfsState V) :
    bfsOutputGraph st = SimpleGraph.fromEdgeSet (st.finalEdges : Set (Sym2 V)) := by
  unfold bfsOutputGraph; rfl
@[simp] theorem bfsOutputGraph_adj (st : BfsState V) (u w : V) :
    (bfsOutputGraph st).Adj u w ↔ s(u, w) ∈ st.finalEdges ∧ u ≠ w := by simp [bfsOutputGraph]
instance instDecidableRelBfsOutputGraphAdj [DecidableEq V] (st : BfsState V) :
    DecidableRel (bfsOutputGraph st).Adj :=
  fun u w ↦ decidable_of_iff (s(u, w) ∈ st.finalEdges ∧ u ≠ w) (bfsOutputGraph_adj st u w).symm
theorem bfsOutputGraph_le_of_subset_edgeFinset [Fintype V]
    {st : BfsState V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : st.finalEdges ⊆ G.edgeFinset) : bfsOutputGraph st ≤ G := by
  intro u w hadj
  have h' : (st.finalEdges : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [← coe_edgeFinset]; exact Finset.coe_subset.mpr h
  exact h' ((bfsOutputGraph_adj st u w).mp hadj).1
theorem bfsOutputGraph_mono {st₁ st₂ : BfsState V}
    (h : st₁.finalEdges ⊆ st₂.finalEdges) : bfsOutputGraph st₁ ≤ bfsOutputGraph st₂ :=
  fun u w hadj ↦ (bfsOutputGraph_adj st₂ u w).mpr
    ⟨h ((bfsOutputGraph_adj st₁ u w).mp hadj).1, ((bfsOutputGraph_adj st₁ u w).mp hadj).2⟩
@[simp] theorem bfsOutputGraph_bfsInitState (v : V) : bfsOutputGraph (bfsInitState v) = ⊥ := by
  ext u w; simp

section BfsTransition

variable [DecidableEq V]

/-- Neighbor vertices returned by a layer query assignment `q` (`2-prelim.tex:136`). -/
def bfsQueriedNeighbors (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) : Finset V :=
  Finset.univ.biUnion (fun u : st.currentVertices ↦
    Finset.univ.biUnion (fun j : Fin d ↦ (q u j).toFinset))
theorem bfsQueriedNeighbors_def (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    bfsQueriedNeighbors d st q = Finset.univ.biUnion (fun u : st.currentVertices ↦
      Finset.univ.biUnion (fun j : Fin d ↦ (q u j).toFinset)) := by
  unfold bfsQueriedNeighbors; rfl
@[simp] theorem mem_bfsQueriedNeighbors_iff {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V} {w : V} :
    w ∈ bfsQueriedNeighbors d st q ↔
      ∃ (u : st.currentVertices) (j : Fin d), q u j = some w := by simp [bfsQueriedNeighbors]
theorem card_bfsQueriedNeighbors_le (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsQueriedNeighbors d st q).card ≤ st.currentVertices.card * d := by
  have h1 : ∀ u : st.currentVertices,
      (Finset.univ.biUnion (fun j : Fin d ↦ (q u j).toFinset)).card ≤ d := fun u ↦
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) (fun j _ ↦ by cases q u j <;> simp)).trans (by simp))
  exact Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ d) (fun u _ ↦ h1 u)).trans (by simp))

/-- Edges discovered by a layer query assignment `q` (`2-prelim.tex:136, 140`). -/
def bfsQueriedEdges (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun u : st.currentVertices ↦
    Finset.univ.biUnion (fun j : Fin d ↦ (q u j).toFinset.image (fun w ↦ s(u.1, w))))
theorem bfsQueriedEdges_def (d : ℕ) (st : BfsState V) (q : st.currentVertices → Fin d → Option V) :
    bfsQueriedEdges d st q = Finset.univ.biUnion (fun u : st.currentVertices ↦
      Finset.univ.biUnion (fun j : Fin d ↦ (q u j).toFinset.image (fun w ↦ s(u.1, w)))) := by
  unfold bfsQueriedEdges; rfl
@[simp] theorem mem_bfsQueriedEdges_iff {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V} {e : Sym2 V} :
    e ∈ bfsQueriedEdges d st q ↔
      ∃ (u : st.currentVertices) (j : Fin d) (w : V), q u j = some w ∧ s(u.1, w) = e := by
  simp [bfsQueriedEdges]
theorem bfsQueriedEdges_subset_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V}
    (hq : q ∈ validLayerQueries G st.currentVertices d) :
    bfsQueriedEdges d st q ⊆ G.edgeFinset := by
  intro e he; rcases mem_bfsQueriedEdges_iff.mp he with ⟨u, j, w, hquj, rfl⟩
  have hmem := (mem_validLayerQueries_iff.mp hq) u j
  rw [hquj, some_mem_validNeighborQueries_iff] at hmem; exact mem_edgeFinset.mpr hmem

/-- Deterministic layer update of Algorithm 1 (`RandomBoundedBFS`, `2-prelim.tex:134-144`). -/
def bfsNextState (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) : BfsState V where
  currentVertices := bfsQueriedNeighbors d st q \ (st.seenVertices ∪ st.currentVertices)
  seenVertices := st.seenVertices ∪ st.currentVertices
  finalEdges := st.finalEdges ∪ bfsQueriedEdges d st q
theorem bfsNextState_def (d : ℕ) (st : BfsState V) (q : st.currentVertices → Fin d → Option V) :
    bfsNextState d st q =
      ⟨bfsQueriedNeighbors d st q \ (st.seenVertices ∪ st.currentVertices),
       st.seenVertices ∪ st.currentVertices,
       st.finalEdges ∪ bfsQueriedEdges d st q⟩ := by unfold bfsNextState; rfl
@[simp] theorem bfsNextState_currentVertices (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).currentVertices =
      bfsQueriedNeighbors d st q \ (st.seenVertices ∪ st.currentVertices) := by
  unfold bfsNextState; rfl
@[simp] theorem bfsNextState_seenVertices (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).seenVertices = st.seenVertices ∪ st.currentVertices := by
  unfold bfsNextState; rfl
@[simp] theorem bfsNextState_finalEdges (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).finalEdges = st.finalEdges ∪ bfsQueriedEdges d st q := by
  unfold bfsNextState; rfl
theorem card_currentVertices_bfsNextState_le (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).currentVertices.card ≤ st.currentVertices.card * d :=
  (Finset.card_le_card Finset.sdiff_subset).trans (card_bfsQueriedNeighbors_le d st q)
theorem finalEdges_subset_bfsNextState (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    st.finalEdges ⊆ (bfsNextState d st q).finalEdges := Finset.subset_union_left
theorem finalEdges_bfsNextState_subset_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V}
    (hst : st.finalEdges ⊆ G.edgeFinset) (hq : q ∈ validLayerQueries G st.currentVertices d) :
    (bfsNextState d st q).finalEdges ⊆ G.edgeFinset :=
  Finset.union_subset hst (bfsQueriedEdges_subset_edgeFinset hq)
theorem currentVertices_bfsNextState_subset [Fintype V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {S : Finset V} {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V}
    (hS : ∀ ⦃u w : V⦄, G'.Adj u w → u ∈ S ∧ w ∈ S)
    (hq : q ∈ validLayerQueries G' st.currentVertices d) :
    (bfsNextState d st q).currentVertices ⊆ S := by
  intro w hw; rw [bfsNextState_currentVertices, Finset.mem_sdiff, mem_bfsQueriedNeighbors_iff] at hw
  rcases hw.1 with ⟨u, j, hquj⟩; have hmem := (mem_validLayerQueries_iff.mp hq) u j
  rw [hquj, some_mem_validNeighborQueries_iff] at hmem; exact (hS hmem).2
theorem seenVertices_bfsNextState_subset {S : Finset V} {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V}
    (hseen : st.seenVertices ⊆ S) (hcur : st.currentVertices ⊆ S) :
    (bfsNextState d st q).seenVertices ⊆ S := Finset.union_subset hseen hcur

end BfsTransition

/-! ### 3. BFS State Probabilities and Markov Transition Lemmas (`2-prelim.tex:125-148`) -/

section BfsProb

variable [Fintype V] [DecidableEq V]

/-- The probability that `t` remaining layers of `RandomBoundedBFS` of breadth `d` on `G`, starting
from BFS state `st`, reach a final state satisfying `E : BfsState V → Prop`. -/
noncomputable def bfsStateProb (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → ℕ → BfsState V → (BfsState V → Prop) → ℝ
  | 0, _, st, E => by classical exact if E st then 1 else 0
  | t + 1, d, st, E =>
      (∑ q ∈ validLayerQueries G st.currentVertices d,
        bfsStateProb G t d (bfsNextState d st q) E) /
        ((validLayerQueries G st.currentVertices d).card : ℝ)
theorem bfsStateProb_zero (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (st : BfsState V)
    (E : BfsState V → Prop) [Decidable (E st)] :
    bfsStateProb G 0 d st E = if E st then 1 else 0 := by simp only [bfsStateProb]; congr
@[simp] theorem bfsStateProb_succ (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) (E : BfsState V → Prop) : bfsStateProb G (t + 1) d st E =
      (∑ q ∈ validLayerQueries G st.currentVertices d,
        bfsStateProb G t d (bfsNextState d st q) E) /
        ((validLayerQueries G st.currentVertices d).card : ℝ) := by rw [bfsStateProb]

/-- Expected value of `f : BfsState V → ℝ` after `t` layers of `RandomBoundedBFS` of breadth `d` on
`G` starting from state `st`. -/
noncomputable def bfsStateExpect (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → ℕ → BfsState V → (BfsState V → ℝ) → ℝ
  | 0, _, st, f => f st
  | t + 1, d, st, f =>
      (∑ q ∈ validLayerQueries G st.currentVertices d,
        bfsStateExpect G t d (bfsNextState d st q) f) /
        ((validLayerQueries G st.currentVertices d).card : ℝ)
@[simp] theorem bfsStateExpect_zero (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (st : BfsState V) (f : BfsState V → ℝ) :
    bfsStateExpect G 0 d st f = f st := by unfold bfsStateExpect; rfl
@[simp] theorem bfsStateExpect_succ (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) (f : BfsState V → ℝ) : bfsStateExpect G (t + 1) d st f =
      (∑ q ∈ validLayerQueries G st.currentVertices d,
        bfsStateExpect G t d (bfsNextState d st q) f) /
        ((validLayerQueries G st.currentVertices d).card : ℝ) := by rw [bfsStateExpect]

theorem bfsStateProb_eq_bfsStateExpect (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) (E : BfsState V → Prop) [DecidablePred E] :
    bfsStateProb G t d st E = bfsStateExpect G t d st (fun s ↦ if E s then 1 else 0) := by
  induction t generalizing st with
  | zero => rw [bfsStateProb_zero, bfsStateExpect_zero]
  | succ t ih => simp only [bfsStateProb_succ, bfsStateExpect_succ, ih]
theorem bfsStateExpect_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    {f : BfsState V → ℝ} (hf : ∀ s, 0 ≤ f s) : 0 ≤ bfsStateExpect G t d st f := by
  induction t generalizing st with
  | zero => exact hf st
  | succ t ih =>
    exact div_nonneg (Finset.sum_nonneg (fun q _ ↦ ih (bfsNextState d st q))) (Nat.cast_nonneg _)
theorem bfsStateExpect_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    {f : BfsState V → ℝ} (hf : ∀ s, f s ≤ 1) : bfsStateExpect G t d st f ≤ 1 := by
  induction t generalizing st with
  | zero => exact hf st
  | succ t ih =>
    rw [bfsStateExpect_succ,
      div_le_one (Nat.cast_pos.mpr (card_validLayerQueries_pos G st.currentVertices d))]
    exact (Finset.sum_le_sum (fun q _ ↦ ih (bfsNextState d st q))).trans (by simp)
theorem bfsStateExpect_mono (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    {f₁ f₂ : BfsState V → ℝ} (h : ∀ s, f₁ s ≤ f₂ s) :
    bfsStateExpect G t d st f₁ ≤ bfsStateExpect G t d st f₂ := by
  induction t generalizing st with
  | zero => exact h st
  | succ t ih =>
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun q _ ↦ ih (bfsNextState d st q))) (Nat.cast_nonneg _)
theorem bfsStateExpect_const_mul (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) (a : ℝ) (f : BfsState V → ℝ) :
    bfsStateExpect G t d st (fun s ↦ a * f s) = a * bfsStateExpect G t d st f := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih => simp only [bfsStateExpect_succ, ih, ← Finset.mul_sum, mul_div_assoc]
theorem bfsStateExpect_eq_zero_of_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d : ℕ) {st : BfsState V} {f : BfsState V → ℝ} (hst : st.finalEdges ⊆ G.edgeFinset)
    (hf : ∀ s : BfsState V, s.finalEdges ⊆ G.edgeFinset → f s = 0) :
    bfsStateExpect G t d st f = 0 := by
  induction t generalizing st with
  | zero => exact hf st hst
  | succ t ih =>
    rw [bfsStateExpect_succ,
      Finset.sum_eq_zero (fun q hq ↦ ih (finalEdges_bfsNextState_subset_edgeFinset hst hq)),
      zero_div]
theorem bfsStateProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    (E : BfsState V → Prop) : 0 ≤ bfsStateProb G t d st E := by
  classical rw [bfsStateProb_eq_bfsStateExpect]
  exact bfsStateExpect_nonneg G t d st (fun _ ↦ by split_ifs <;> norm_num)
theorem bfsStateProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    (E : BfsState V → Prop) : bfsStateProb G t d st E ≤ 1 := by
  classical rw [bfsStateProb_eq_bfsStateExpect]
  exact bfsStateExpect_le_one G t d st (fun _ ↦ by split_ifs <;> norm_num)
theorem bfsStateProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    {E₁ E₂ : BfsState V → Prop} (h : ∀ s, E₁ s → E₂ s) :
    bfsStateProb G t d st E₁ ≤ bfsStateProb G t d st E₂ := by
  classical rw [bfsStateProb_eq_bfsStateExpect, bfsStateProb_eq_bfsStateExpect]
  refine bfsStateExpect_mono G t d st (fun s ↦ ?_)
  by_cases h1 : E₁ s
  · simp [h1, h s h1]
  · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
theorem bfsStateProb_congr (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    {E₁ E₂ : BfsState V → Prop} (h : ∀ s, E₁ s ↔ E₂ s) :
    bfsStateProb G t d st E₁ = bfsStateProb G t d st E₂ :=
  le_antisymm (bfsStateProb_mono G t d st (fun s hs ↦ (h s).mp hs))
    (bfsStateProb_mono G t d st (fun s hs ↦ (h s).mpr hs))

/-- If an event `E` holds for every state `s` with `st.finalEdges ⊆ s.finalEdges`, then
`bfsStateProb G t d st E = 1`. -/
theorem bfsStateProb_eq_one_of_finalEdges_mono (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) {E : BfsState V → Prop} (h : ∀ s, st.finalEdges ⊆ s.finalEdges → E s) :
    bfsStateProb G t d st E = 1 := by
  induction t generalizing st with
  | zero => classical simp [bfsStateProb_zero, h st Finset.Subset.rfl]
  | succ t ih =>
    rw [bfsStateProb_succ]
    have hpos : ((validLayerQueries G st.currentVertices d).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_validLayerQueries_pos G st.currentVertices d).ne'
    have hsum : ∑ q ∈ validLayerQueries G st.currentVertices d,
        bfsStateProb G t d (bfsNextState d st q) E =
        ((validLayerQueries G st.currentVertices d).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun q _ ↦ ih (bfsNextState d st q)
        (fun s hs ↦ h s ((finalEdges_subset_bfsNextState d st q).trans hs)))]; simp
    rw [hsum, div_self hpos]

/-- If `st.finalEdges ⊆ G.edgeFinset` and no state `s` with `s.finalEdges ⊆ G.edgeFinset` satisfies
`E s`, then `bfsStateProb G t d st E = 0`. -/
theorem bfsStateProb_eq_zero_of_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d : ℕ) {st : BfsState V} {E : BfsState V → Prop} (hst : st.finalEdges ⊆ G.edgeFinset)
    (hno : ∀ s : BfsState V, s.finalEdges ⊆ G.edgeFinset → ¬ E s) :
    bfsStateProb G t d st E = 0 := by
  classical rw [bfsStateProb_eq_bfsStateExpect]
  exact bfsStateExpect_eq_zero_of_subset_edgeFinset G t d hst (fun s hs ↦ by simp [hno s hs])

/-- **Single-step BFS probability lower bound**: if `Q ⊆ validLayerQueries G st.currentVertices d`
and `p ≤ bfsStateProb G t d (bfsNextState d st q) E` for every `q ∈ Q`, then
`(|Q| / |validLayerQueries G st.currentVertices d|) * p ≤ bfsStateProb G (t + 1) d st E`. -/
theorem le_bfsStateProb_succ_of_subset (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) (E : BfsState V → Prop) (Q : Finset (st.currentVertices → Fin d → Option V))
    (hQ : Q ⊆ validLayerQueries G st.currentVertices d)
    {p : ℝ} (hp : ∀ q ∈ Q, p ≤ bfsStateProb G t d (bfsNextState d st q) E) :
    ((Q.card : ℝ) / ((validLayerQueries G st.currentVertices d).card : ℝ)) * p ≤
      bfsStateProb G (t + 1) d st E := by
  rw [bfsStateProb_succ, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (Q.card : ℝ) * p = ∑ _q ∈ Q, p := by simp
    _ ≤ ∑ q ∈ Q, bfsStateProb G t d (bfsNextState d st q) E := Finset.sum_le_sum hp
    _ ≤ ∑ q ∈ validLayerQueries G st.currentVertices d,
          bfsStateProb G t d (bfsNextState d st q) E :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ
          (fun q _ _ ↦ bfsStateProb_nonneg G t d (bfsNextState d st q) E)

/-- **Single-step BFS probability lower bound via an intermediate state predicate**. -/
theorem le_bfsStateProb_succ_of_subset_event (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (st : BfsState V) {E' E : BfsState V → Prop}
    (Q : Finset (st.currentVertices → Fin d → Option V))
    (hQ : Q ⊆ validLayerQueries G st.currentVertices d) (hE' : ∀ q ∈ Q, E' (bfsNextState d st q))
    {p : ℝ} (hp : ∀ s : BfsState V, E' s → p ≤ bfsStateProb G t d s E) :
    ((Q.card : ℝ) / ((validLayerQueries G st.currentVertices d).card : ℝ)) * p ≤
      bfsStateProb G (t + 1) d st E :=
  le_bfsStateProb_succ_of_subset G t d st E Q hQ
    (fun q hq ↦ hp (bfsNextState d st q) (hE' q hq))

/-- **Multi-step Chapman–Kolmogorov chaining inequality for `bfsStateProb`**. -/
theorem bfsStateProb_mul_le_bfsStateProb_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (t₁ t₂ d : ℕ) (st : BfsState V) {E₁ E₂ : BfsState V → Prop} {p₂ : ℝ}
    (hstep : ∀ s : BfsState V, E₁ s → p₂ ≤ bfsStateProb G t₂ d s E₂) :
    bfsStateProb G t₁ d st E₁ * p₂ ≤ bfsStateProb G (t₁ + t₂) d st E₂ := by
  induction t₁ generalizing st with
  | zero =>
    classical rw [Nat.zero_add, bfsStateProb_zero]
    by_cases h : E₁ st
    · simp [h, hstep st h]
    · simp [h, bfsStateProb_nonneg G t₂ d st E₂]
  | succ t₁ ih =>
    rw [Nat.succ_add, bfsStateProb_succ, bfsStateProb_succ, div_mul_eq_mul_div, Finset.sum_mul]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun q _ ↦ ih (bfsNextState d st q))) (Nat.cast_nonneg _)

/-- Two-stage lower bound for `bfsStateProb G (t₁ + t₂) d st E₂`. -/
theorem mul_le_bfsStateProb_add (G : SimpleGraph V) [DecidableRel G.Adj] (t₁ t₂ d : ℕ)
    (st : BfsState V) {E₁ E₂ : BfsState V → Prop} {p₁ p₂ : ℝ}
    (hp₁ : p₁ ≤ bfsStateProb G t₁ d st E₁) (hp₂ : 0 ≤ p₂)
    (hstep : ∀ s : BfsState V, E₁ s → p₂ ≤ bfsStateProb G t₂ d s E₂) :
    p₁ * p₂ ≤ bfsStateProb G (t₁ + t₂) d st E₂ :=
  (mul_le_mul_of_nonneg_right hp₁ hp₂).trans
    (bfsStateProb_mul_le_bfsStateProb_add G t₁ t₂ d st hstep)

/-- If an event `E` is upward-monotone in `finalEdges`, running `t₁ + t₂` BFS layers succeeds with
at least the probability of running `t₁` BFS layers. -/
theorem bfsStateProb_le_bfsStateProb_add_of_finalEdges_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (t₁ t₂ d : ℕ) (st : BfsState V) {E : BfsState V → Prop}
    (hmono : ∀ ⦃s₁ s₂ : BfsState V⦄, s₁.finalEdges ⊆ s₂.finalEdges → E s₁ → E s₂) :
    bfsStateProb G t₁ d st E ≤ bfsStateProb G (t₁ + t₂) d st E := by
  simpa only [mul_one] using
    bfsStateProb_mul_le_bfsStateProb_add G t₁ t₂ d st (p₂ := 1)
      (fun s hs ↦ (bfsStateProb_eq_one_of_finalEdges_mono G t₂ d s
        (fun s' hsub ↦ hmono hsub hs)).ge)

/-! ### 4. `RandomBoundedBFS` Output Graph Probabilities and Query Count (`2-prelim.tex:125-148`) -/

/-- The probability that `RandomBoundedBFS(G, t, d)` starting from a vertex chosen uniformly at
random from `S : Finset V` returns an output graph satisfying `P : SimpleGraph V → Prop`
(`2-prelim.tex:129, 147`, `6-conf-appendix.tex:11-15`). -/
noncomputable def randomBoundedBfsOnProb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (P : SimpleGraph V → Prop) : ℝ :=
  (∑ v ∈ S, bfsStateProb G t d (bfsInitState v) (fun st ↦ P (bfsOutputGraph st))) / (S.card : ℝ)
theorem randomBoundedBfsOnProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (P : SimpleGraph V → Prop) : randomBoundedBfsOnProb G S t d P =
      (∑ v ∈ S, bfsStateProb G t d (bfsInitState v) (fun st ↦ P (bfsOutputGraph st))) /
        (S.card : ℝ) := by unfold randomBoundedBfsOnProb; rfl

/-- Expected value of `f : SimpleGraph V → ℝ` on the output graph of `RandomBoundedBFS(G, t, d)`
starting from a uniformly chosen vertex in `S : Finset V`. -/
noncomputable def randomBoundedBfsOnExpect (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (f : SimpleGraph V → ℝ) : ℝ :=
  (∑ v ∈ S, bfsStateExpect G t d (bfsInitState v) (fun st ↦ f (bfsOutputGraph st))) / (S.card : ℝ)
theorem randomBoundedBfsOnExpect_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (f : SimpleGraph V → ℝ) : randomBoundedBfsOnExpect G S t d f =
      (∑ v ∈ S, bfsStateExpect G t d (bfsInitState v) (fun st ↦ f (bfsOutputGraph st))) /
        (S.card : ℝ) := by unfold randomBoundedBfsOnExpect; rfl

theorem randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (t d : ℕ) (P : SimpleGraph V → Prop) [DecidablePred P] :
    randomBoundedBfsOnProb G S t d P =
      randomBoundedBfsOnExpect G S t d (fun Out ↦ if P Out then 1 else 0) := by
  simp only [randomBoundedBfsOnProb, randomBoundedBfsOnExpect, bfsStateProb_eq_bfsStateExpect]
theorem randomBoundedBfsOnExpect_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) {f : SimpleGraph V → ℝ} (hf : ∀ Out, 0 ≤ f Out) :
    0 ≤ randomBoundedBfsOnExpect G S t d f :=
  div_nonneg (Finset.sum_nonneg (fun v _ ↦
    bfsStateExpect_nonneg G t d (bfsInitState v) (fun s ↦ hf (bfsOutputGraph s))))
    (Nat.cast_nonneg _)
theorem randomBoundedBfsOnExpect_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) {f : SimpleGraph V → ℝ} (hf : ∀ Out, f Out ≤ 1) :
    randomBoundedBfsOnExpect G S t d f ≤ 1 := by
  rw [randomBoundedBfsOnExpect]; rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hSne.card_pos)]
    exact (Finset.sum_le_sum (fun v _ ↦
      bfsStateExpect_le_one G t d (bfsInitState v) (fun s ↦ hf (bfsOutputGraph s)))).trans (by simp)
theorem randomBoundedBfsOnExpect_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) {f₁ f₂ : SimpleGraph V → ℝ} (h : ∀ Out, f₁ Out ≤ f₂ Out) :
    randomBoundedBfsOnExpect G S t d f₁ ≤ randomBoundedBfsOnExpect G S t d f₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ ↦
    bfsStateExpect_mono G t d (bfsInitState v) (fun s ↦ h (bfsOutputGraph s)))) (Nat.cast_nonneg _)
theorem randomBoundedBfsOnExpect_const_mul (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (a : ℝ) (f : SimpleGraph V → ℝ) :
    randomBoundedBfsOnExpect G S t d (fun Out ↦ a * f Out) =
      a * randomBoundedBfsOnExpect G S t d f := by
  simp only [randomBoundedBfsOnExpect, bfsStateExpect_const_mul, ← Finset.mul_sum, mul_div_assoc]
theorem randomBoundedBfsOnExpect_eq_zero_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (t d : ℕ) {f : SimpleGraph V → ℝ} (hf : ∀ Out ≤ G, f Out = 0) :
    randomBoundedBfsOnExpect G S t d f = 0 := by
  rw [randomBoundedBfsOnExpect, Finset.sum_eq_zero (fun v _ ↦
    bfsStateExpect_eq_zero_of_subset_edgeFinset G t d (Finset.empty_subset _)
      (fun s hs ↦ hf (bfsOutputGraph s) (bfsOutputGraph_le_of_subset_edgeFinset hs))), zero_div]
theorem randomBoundedBfsOnProb_mul_le_randomBoundedBfsOnExpect (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (t d : ℕ) {P : SimpleGraph V → Prop}
    {f : SimpleGraph V → ℝ} {a : ℝ} (hf0 : ∀ Out, 0 ≤ f Out) (hfa : ∀ Out, P Out → a ≤ f Out) :
    randomBoundedBfsOnProb G S t d P * a ≤ randomBoundedBfsOnExpect G S t d f := by
  classical rw [randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect, mul_comm,
    ← randomBoundedBfsOnExpect_const_mul]
  refine randomBoundedBfsOnExpect_mono G S t d (fun Out ↦ ?_)
  by_cases hP : P Out <;> simp [hP, hfa, hf0]
theorem randomBoundedBfsOnProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (P : SimpleGraph V → Prop) : 0 ≤ randomBoundedBfsOnProb G S t d P :=
  div_nonneg (Finset.sum_nonneg (fun v _ ↦ bfsStateProb_nonneg G t d (bfsInitState v) _))
    (Nat.cast_nonneg _)
theorem randomBoundedBfsOnProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) (P : SimpleGraph V → Prop) : randomBoundedBfsOnProb G S t d P ≤ 1 := by
  classical rw [randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect]
  exact randomBoundedBfsOnExpect_le_one G S t d (fun _ ↦ by split_ifs <;> norm_num)
theorem randomBoundedBfsOnProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) {P₁ P₂ : SimpleGraph V → Prop} (h : ∀ Out, P₁ Out → P₂ Out) :
    randomBoundedBfsOnProb G S t d P₁ ≤ randomBoundedBfsOnProb G S t d P₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ ↦
    bfsStateProb_mono G t d (bfsInitState v) (fun s hs ↦ h (bfsOutputGraph s) hs)))
    (Nat.cast_nonneg _)
theorem randomBoundedBfsOnProb_eq_zero_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (t d : ℕ) {P : SimpleGraph V → Prop} (hno : ∀ Out ≤ G, ¬ P Out) :
    randomBoundedBfsOnProb G S t d P = 0 := by
  classical rw [randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect]
  exact randomBoundedBfsOnExpect_eq_zero_of_forall_le G S t d (fun Out hle ↦ by simp [hno Out hle])

/-- Lower bound on `randomBoundedBfsOnProb G S t d P` when a subset `S₀ ⊆ S` of good starting
vertices each succeeds with probability at least `p` (`4-td-algorithm.tex:450-458`). -/
theorem le_randomBoundedBfsOnProb_of_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₀ S : Finset V} (t d : ℕ) (P : SimpleGraph V → Prop) (hsub : S₀ ⊆ S) {p : ℝ}
    (hp : ∀ v ∈ S₀, p ≤ bfsStateProb G t d (bfsInitState v) (fun st ↦ P (bfsOutputGraph st))) :
    ((S₀.card : ℝ) / (S.card : ℝ)) * p ≤ randomBoundedBfsOnProb G S t d P := by
  rw [randomBoundedBfsOnProb, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (S₀.card : ℝ) * p = ∑ _v ∈ S₀, p := by simp
    _ ≤ ∑ v ∈ S₀, bfsStateProb G t d (bfsInitState v) (fun st ↦ P (bfsOutputGraph st)) :=
        Finset.sum_le_sum hp
    _ ≤ ∑ v ∈ S, bfsStateProb G t d (bfsInitState v) (fun st ↦ P (bfsOutputGraph st)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun v _ _ ↦ bfsStateProb_nonneg G t d (bfsInitState v) _)

/-- The probability that Algorithm 1 (`RandomBoundedBFS(G, t, d)`, `2-prelim.tex:125-148`), starting
from a vertex chosen uniformly at random from `V(G)`, returns an output graph satisfying `P`. -/
noncomputable def randomBoundedBfsProb (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (P : SimpleGraph V → Prop) : ℝ := randomBoundedBfsOnProb G Finset.univ t d P
theorem randomBoundedBfsProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (P : SimpleGraph V → Prop) :
    randomBoundedBfsProb G t d P = randomBoundedBfsOnProb G Finset.univ t d P := by
  unfold randomBoundedBfsProb; rfl
theorem randomBoundedBfsProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (P : SimpleGraph V → Prop) : 0 ≤ randomBoundedBfsProb G t d P :=
  randomBoundedBfsOnProb_nonneg G Finset.univ t d P
theorem randomBoundedBfsProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    (P : SimpleGraph V → Prop) : randomBoundedBfsProb G t d P ≤ 1 :=
  randomBoundedBfsOnProb_le_one G Finset.univ t d P
theorem randomBoundedBfsProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    {P₁ P₂ : SimpleGraph V → Prop} (h : ∀ Out, P₁ Out → P₂ Out) :
    randomBoundedBfsProb G t d P₁ ≤ randomBoundedBfsProb G t d P₂ :=
  randomBoundedBfsOnProb_mono G Finset.univ t d h
theorem randomBoundedBfsProb_eq_zero_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ)
    {P : SimpleGraph V → Prop} (hno : ∀ Out ≤ G, ¬ P Out) : randomBoundedBfsProb G t d P = 0 :=
  randomBoundedBfsOnProb_eq_zero_of_forall_le G Finset.univ t d hno

/-- If `G` is `H`-free, then `RandomBoundedBFS(G, t, d)` finds a copy of `H` with
probability `0`. -/
theorem randomBoundedBfsProb_copy_eq_zero_of_free {H : SimpleGraph W}
    (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (hfree : H.Free G) :
    randomBoundedBfsProb G t d (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) = 0 :=
  randomBoundedBfsProb_eq_zero_of_forall_le G t d (fun _ hle ⟨hcopy⟩ ↦ hfree ⟨copyOfLE hle hcopy⟩)

end BfsProb

/-- Maximum number of random neighbor queries performed by `RandomBoundedBFS` of breadth `d` and
depth `t` starting from a single vertex: `∑ i ∈ range t, d ^ (i + 1) = d + d^2 + ⋯ + d^t`. -/
def bfsMaxQueries (d t : ℕ) : ℕ := ∑ i ∈ Finset.range t, d ^ (i + 1)
theorem bfsMaxQueries_def (d t : ℕ) :
    bfsMaxQueries d t = ∑ i ∈ Finset.range t, d ^ (i + 1) := by unfold bfsMaxQueries; rfl
@[simp] theorem bfsMaxQueries_zero (d : ℕ) : bfsMaxQueries d 0 = 0 := by unfold bfsMaxQueries; rfl
theorem bfsMaxQueries_succ (d t : ℕ) :
    bfsMaxQueries d (t + 1) = bfsMaxQueries d t + d ^ (t + 1) := Finset.sum_range_succ _ t
@[simp] theorem bfsMaxQueries_one (d : ℕ) : bfsMaxQueries d 1 = d := by simp [bfsMaxQueries]
theorem bfsMaxQueries_le_pow_of_le_one (d : ℕ) {t : ℕ} (ht : t ≤ 1) :
    bfsMaxQueries d t ≤ d ^ t := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> simp

/-- Maximum number of random neighbor queries performed across `t` remaining BFS layers of breadth
`d` starting from a frontier of size at most `m`: `∑ i ∈ range t, d * (m * d ^ i)`. -/
def bfsLayerQueryBound (d m t : ℕ) : ℕ := ∑ i ∈ Finset.range t, d * (m * d ^ i)
theorem bfsLayerQueryBound_def (d m t : ℕ) :
    bfsLayerQueryBound d m t = ∑ i ∈ Finset.range t, d * (m * d ^ i) := by
  unfold bfsLayerQueryBound; rfl
@[simp] theorem bfsLayerQueryBound_zero (d m : ℕ) :
    bfsLayerQueryBound d m 0 = 0 := by unfold bfsLayerQueryBound; rfl
theorem bfsLayerQueryBound_succ' (d m t : ℕ) :
    bfsLayerQueryBound d m (t + 1) = d * m + bfsLayerQueryBound d (m * d) t := by
  rw [bfsLayerQueryBound, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  congr 1; refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [pow_succ']; ring
@[simp] theorem bfsLayerQueryBound_one (d t : ℕ) :
    bfsLayerQueryBound d 1 t = bfsMaxQueries d t := by
  rw [bfsLayerQueryBound, bfsMaxQueries]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [one_mul, pow_succ']

/-! ### 5. Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`) -/

section Lemma35

variable [Fintype V] [DecidableEq V]

/-- **Multi-step BFS state expectation transfer lemma**: if `G'` is a `c`-degree preserving
subgraph of `G` with active vertex set `S` (`0 < c ≤ 1`), then for any state `st` supported on `S`
with `st.currentVertices.card ≤ m`, running `t` BFS layers on `G'` yields expected value at most
`c ^ (-bfsLayerQueryBound d m t)` times that on `G`. -/
theorem le_bfsStateExpect_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) {m : ℕ} {st : BfsState V}
    (hcur : st.currentVertices ⊆ S) (hseen : st.seenVertices ⊆ S)
    (hcard : st.currentVertices.card ≤ m) {f : BfsState V → ℝ} (hf : ∀ s, 0 ≤ f s) :
    c ^ (bfsLayerQueryBound d m t) * bfsStateExpect G' t d st f ≤ bfsStateExpect G t d st f := by
  induction t generalizing m st with
  | zero => simp
  | succ t ih =>
    rcases isDegreePreservingSubgraph_iff.mp hdeg with ⟨hle, hdegV, _, hedgesS⟩
    have hdeg_cur : ∀ u ∈ st.currentVertices, IsDegreePreservedVertex G G' c u :=
      fun u hu ↦ hdegV u (hcur hu)
    let Q' := validLayerQueries G' st.currentVertices d
    let Q := validLayerQueries G st.currentVertices d
    have hQsub : Q' ⊆ Q := validLayerQueries_subset_of_isDegreePreserving hle hc0 hdeg_cur
    have hQcard : c ^ (d * m) * (Q.card : ℝ) ≤ (Q'.card : ℝ) :=
      mul_card_validLayerQueries_le hle hc0 hc1 hdeg_cur hcard
    have hQpos : (0 : ℝ) < (Q.card : ℝ) :=
      Nat.cast_pos.mpr (card_validLayerQueries_pos G st.currentVertices d)
    have hQ'pos : (0 : ℝ) < (Q'.card : ℝ) :=
      Nat.cast_pos.mpr (card_validLayerQueries_pos G' st.currentVertices d)
    have hstep : ∀ q ∈ Q',
        c ^ (bfsLayerQueryBound d (m * d) t) * bfsStateExpect G' t d (bfsNextState d st q) f ≤
          bfsStateExpect G t d (bfsNextState d st q) f := fun q hq ↦
      ih (currentVertices_bfsNextState_subset hedgesS hq)
        (seenVertices_bfsNextState_subset hseen hcur)
        ((card_currentVertices_bfsNextState_le d st q).trans (Nat.mul_le_mul_right d hcard))
    have hsum_le :
        c ^ (bfsLayerQueryBound d (m * d) t) *
          (∑ q ∈ Q', bfsStateExpect G' t d (bfsNextState d st q) f) ≤
          ∑ q ∈ Q, bfsStateExpect G t d (bfsNextState d st q) f := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hstep).trans (Finset.sum_le_sum_of_subset_of_nonneg hQsub
        (fun q _ _ ↦ bfsStateExpect_nonneg G t d (bfsNextState d st q) hf))
    rw [bfsStateExpect_succ, bfsStateExpect_succ, le_div_iff₀ hQpos]
    calc c ^ (bfsLayerQueryBound d m (t + 1)) *
          ((∑ q ∈ Q', bfsStateExpect G' t d (bfsNextState d st q) f) / (Q'.card : ℝ)) *
          (Q.card : ℝ)
        = c ^ (bfsLayerQueryBound d (m * d) t) * ((c ^ (d * m) * (Q.card : ℝ)) *
            ((∑ q ∈ Q', bfsStateExpect G' t d (bfsNextState d st q) f) / (Q'.card : ℝ))) := by
          rw [bfsLayerQueryBound_succ', pow_add]; ring
      _ ≤ c ^ (bfsLayerQueryBound d (m * d) t) * ((Q'.card : ℝ) *
            ((∑ q ∈ Q', bfsStateExpect G' t d (bfsNextState d st q) f) / (Q'.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQcard
            (div_nonneg (Finset.sum_nonneg (fun q _ ↦
              bfsStateExpect_nonneg G' t d (bfsNextState d st q) hf)) hQ'pos.le)) (by positivity)
      _ = c ^ (bfsLayerQueryBound d (m * d) t) *
          (∑ q ∈ Q', bfsStateExpect G' t d (bfsNextState d st q) f) := by
          rw [mul_div_cancel₀ _ hQ'pos.ne']
      _ ≤ ∑ q ∈ Q, bfsStateExpect G t d (bfsNextState d st q) f := hsum_le

/-- **Multi-step BFS state probability transfer lemma**. -/
theorem le_bfsStateProb_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) {m : ℕ} {st : BfsState V}
    (hcur : st.currentVertices ⊆ S) (hseen : st.seenVertices ⊆ S)
    (hcard : st.currentVertices.card ≤ m) (E : BfsState V → Prop) :
    c ^ (bfsLayerQueryBound d m t) * bfsStateProb G' t d st E ≤ bfsStateProb G t d st E := by
  classical rw [bfsStateProb_eq_bfsStateExpect, bfsStateProb_eq_bfsStateExpect]
  exact le_bfsStateExpect_of_isDegreePreservingSubgraph hdeg hc0 hc1 t d hcur hseen hcard
    (fun _ ↦ by split_ifs <;> norm_num)

/-- Expectation form of **Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`)**. -/
theorem mul_randomBoundedBfsOnExpect_le_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) {f : SimpleGraph V → ℝ} (hf : ∀ Out, 0 ≤ f Out) :
    c ^ (bfsMaxQueries d t + 1) * randomBoundedBfsOnExpect G' S t d f ≤
      randomBoundedBfsOnExpect G Finset.univ t d f := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ S).trans hV0.le)
    simp [randomBoundedBfsOnExpect, hS0, hV0]
  · have hVposR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hVpos
    rcases isDegreePreservingSubgraph_iff.mp hdeg with ⟨_, _, hcardS, _⟩
    have hSposR : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hc0 hVposR) hcardS
    let g : BfsState V → ℝ := fun st ↦ f (bfsOutputGraph st)
    have hg : ∀ s, 0 ≤ g s := fun s ↦ hf (bfsOutputGraph s)
    have hsum_le :
        c ^ (bfsMaxQueries d t) * (∑ v ∈ S, bfsStateExpect G' t d (bfsInitState v) g) ≤
          ∑ v ∈ (Finset.univ : Finset V), bfsStateExpect G t d (bfsInitState v) g := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun v hv ↦ ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun v _ _ ↦ bfsStateExpect_nonneg G t d (bfsInitState v) hg))
      rw [← bfsLayerQueryBound_one]
      exact le_bfsStateExpect_of_isDegreePreservingSubgraph hdeg hc0 hc1 t d
        (Finset.singleton_subset_iff.mpr hv) (Finset.empty_subset S) (by simp) hg
    rw [randomBoundedBfsOnExpect, randomBoundedBfsOnExpect, Finset.card_univ, le_div_iff₀ hVposR]
    calc c ^ (bfsMaxQueries d t + 1) *
          ((∑ v ∈ S, bfsStateExpect G' t d (bfsInitState v) g) / (S.card : ℝ)) *
          (Fintype.card V : ℝ)
        = c ^ (bfsMaxQueries d t) * ((c * (Fintype.card V : ℝ)) *
            ((∑ v ∈ S, bfsStateExpect G' t d (bfsInitState v) g) / (S.card : ℝ))) := by
          rw [pow_succ]; ring
      _ ≤ c ^ (bfsMaxQueries d t) * ((S.card : ℝ) *
            ((∑ v ∈ S, bfsStateExpect G' t d (bfsInitState v) g) / (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardS
            (div_nonneg (Finset.sum_nonneg (fun v _ ↦
              bfsStateExpect_nonneg G' t d (bfsInitState v) hg)) hSposR.le)) (by positivity)
      _ = c ^ (bfsMaxQueries d t) * (∑ v ∈ S, bfsStateExpect G' t d (bfsInitState v) g) := by
          rw [mul_div_cancel₀ _ hSposR.ne']
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), bfsStateExpect G t d (bfsInitState v) g := hsum_le

/-- **Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`)** in direct inequality form:
`c ^ (bfsMaxQueries d t + 1) * randomBoundedBfsOnProb G' S t d P ≤ randomBoundedBfsProb G t d P`. -/
theorem mul_randomBoundedBfsOnProb_le_randomBoundedBfsProb_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) (P : SimpleGraph V → Prop) :
    c ^ (bfsMaxQueries d t + 1) * randomBoundedBfsOnProb G' S t d P ≤
      randomBoundedBfsProb G t d P := by
  classical rw [randomBoundedBfsProb, randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect,
    randomBoundedBfsOnProb_eq_randomBoundedBfsOnExpect]
  exact mul_randomBoundedBfsOnExpect_le_of_isDegreePreservingSubgraph hdeg hc0 hc1 t d
    (fun _ ↦ by split_ifs <;> norm_num)

/-- **Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`,
`6-conf-appendix.tex:5-43`)**: if `G'` is a `c`-degree preserving subgraph of `G` with active vertex
set `S` (`0 < c ≤ 1`), and `RandomBoundedBFS(G', t, d)` starting from `S` satisfies `P` with
probability at least `q`, then `RandomBoundedBFS(G, t, d)` satisfies `P` with probability at least
`c ^ (bfsMaxQueries d t + 1) * q`. -/
theorem randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c q : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) {P : SimpleGraph V → Prop}
    (hq : q ≤ randomBoundedBfsOnProb G' S t d P) :
    c ^ (bfsMaxQueries d t + 1) * q ≤ randomBoundedBfsProb G t d P :=
  (mul_le_mul_of_nonneg_left hq (by positivity)).trans
    (mul_randomBoundedBfsOnProb_le_randomBoundedBfsProb_of_isDegreePreservingSubgraph
      hdeg hc0 hc1 t d P)

/-- **Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`)** specialized to returning a
specific subgraph `F : SimpleGraph V`. -/
theorem randomBoundedBfsProb_eq_subgraph_ge_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c q : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) (F : SimpleGraph V)
    (hq : q ≤ randomBoundedBfsOnProb G' S t d (fun Out ↦ Out = F)) :
    c ^ (bfsMaxQueries d t + 1) * q ≤ randomBoundedBfsProb G t d (fun Out ↦ Out = F) :=
  randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph hdeg hc0 hc1 t d hq

/-- **Lemma 3.5 (`\label{lem:high-proba}`, `3-graph-version.tex:65-71`)** with literal exponent
`d ^ t + 1` when `t ≤ 1`. -/
theorem randomBoundedBfsProb_ge_pow_add_one_of_le_one
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c q : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {t : ℕ} (ht : t ≤ 1) (d : ℕ) {P : SimpleGraph V → Prop}
    (hq : q ≤ randomBoundedBfsOnProb G' S t d P) :
    c ^ (d ^ t + 1) * q ≤ randomBoundedBfsProb G t d P := by
  have hpow : c ^ (d ^ t + 1) ≤ c ^ (bfsMaxQueries d t + 1) :=
    pow_le_pow_of_le_one hc0.le hc1 (Nat.add_le_add_right (bfsMaxQueries_le_pow_of_le_one d ht) 1)
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hpow (randomBoundedBfsOnProb_nonneg G' S t d P)).trans
      (mul_randomBoundedBfsOnProb_le_randomBoundedBfsProb_of_isDegreePreservingSubgraph
        hdeg hc0 hc1 t d P))

/-- Specialization of Lemma 3.5 to `G[ℋ]` when `IsDegreePreservingCopySet G ℋ c`. -/
theorem le_randomBoundedBfsProb_of_isDegreePreservingCopySet [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℋ : Finset (SimpleGraph.Copy H G)} {c q : ℝ} (hdeg : IsDegreePreservingCopySet G ℋ c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d : ℕ) {P : SimpleGraph V → Prop}
    (hq : q ≤ randomBoundedBfsOnProb (copyUnionGraph ℋ) (copyUnionVerts ℋ) t d P) :
    c ^ (bfsMaxQueries d t + 1) * q ≤ randomBoundedBfsProb G t d P := by
  obtain ⟨hdeg', hcard'⟩ := isDegreePreservingCopySet_iff.mp hdeg
  have hsub : IsDegreePreservingSubgraph G (copyUnionGraph ℋ) (copyUnionVerts ℋ) c :=
    isDegreePreservingSubgraph_iff.mpr
      ⟨copyUnionGraph_le ℋ, hdeg', hcard',
        fun _ _ hadj ↦ copyUnionGraph_adj_mem_copyUnionVerts hadj⟩
  exact randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph hsub hc0 hc1 t d hq

end Lemma35

end Papers.arxiv_2511_10230
