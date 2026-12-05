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

public import Papers.arxiv_2512_01049.DijkstraExecution

/-!
# 8-Vertex Counterexample Refuting Lemma 3 Even Without Any $\gamma / 2$ Cutoff

This module formalizes an 8-vertex connected graph (`NoCutoffVert`) showing that Algorithm 1's
vertex discarding rule (Lines 30–36, Lemma 3) in H. Shakeri, T. Amtoft, B. Moradi-Jamei, N. Albin,
and P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight Cycles in Mining Cyclic Graph
Topologies* (`arXiv:2512.01049v1`) fails even without any $\gamma / 2$ inner-loop cutoff
(`Q = Set.univ`, full Dijkstra exploration), using standard Lean axioms only.

In `noCutoffGraph`, the unique MWC is the 4-cycle `(a, p, b, q)` of length $36$, while every
fundamental cycle of the shortest-path tree rooted at `x` detected by LCA search has length at
least $42$ (the decoy triangle `(u, v, w)` of composite distance $58$, plus two cycles of length
$66$ through `x`). Starting from `γ = 40`, full Dijkstra exploration finishes with
`S.dPlusMin = 58 < 3 * 40 / 2`, `40 < S.lBest = 42`, and `S.dToCycle = 16`, discarding the MWC
vertex `a` even though `compositeDist noCutoffGraph noCutoffWeight .x < 58`.
-/

public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

/-! ### 8-Vertex Graph, MWC Characterization, and Exact Distances from Root `x` -/

/-- Vertex type of the 8-vertex connected graph refuting Lemma 3 even without any $\gamma / 2$
inner-loop cutoff (`Q = Set.univ`): root `x`, MWC 4-cycle `(a, p, b, q)` of length $36$, and
decoy triangle `(u, v, w)` of length $42$. -/
inductive NoCutoffVert
  | x | a | b | p | q | u | v | w
  deriving DecidableEq, Nonempty

private def allNoCutoffVerts : List NoCutoffVert := [.x, .a, .b, .p, .q, .u, .v, .w]

private lemma mem_allNoCutoffVerts (z : NoCutoffVert) : z ∈ allNoCutoffVerts := by
  cases z <;> decide

/-- `NoCutoffVert` is finite (8 vertices). -/
instance instFiniteNoCutoffVert : Finite NoCutoffVert :=
  Set.finite_univ_iff.mp <| allNoCutoffVerts.finite_toSet.subset fun z _ ↦ mem_allNoCutoffVerts z

/-- Boolean adjacency matrix of the 8-vertex counterexample graph `noCutoffGraph`. -/
@[expose] def noCutoffAdjBool : NoCutoffVert → NoCutoffVert → Bool
  | .x, .a | .a, .x | .x, .b | .b, .x | .x, .u | .u, .x => true
  | .a, .p | .p, .a | .p, .b | .b, .p | .b, .q | .q, .b | .q, .a | .a, .q => true
  | .u, .v | .v, .u | .u, .w | .w, .u | .v, .w | .w, .v => true
  | _, _ => false

/-- The 8-vertex connected simple graph refuting Lemma 3 without any $\gamma / 2$ cutoff. -/
@[expose] def noCutoffGraph : SimpleGraph NoCutoffVert where
  Adj s t := noCutoffAdjBool s t = true
  symm := ⟨fun s t h ↦ by cases s <;> cases t <;> revert h <;> decide⟩
  loopless := ⟨fun s h ↦ by cases s <;> revert h <;> decide⟩

/-- Decidability of adjacency in `noCutoffGraph`. -/
instance instDecidableRelNoCutoffGraphAdj : DecidableRel noCutoffGraph.Adj :=
  fun s t ↦ inferInstanceAs (Decidable (noCutoffAdjBool s t = true))

/-- Natural-number edge weight table for `noCutoffGraph`. -/
@[expose] def noCutoffWeightNat : NoCutoffVert → NoCutoffVert → ℕ
  | .x, .a | .a, .x | .x, .u | .u, .x => 16
  | .x, .b | .b, .x => 32
  | .a, .p | .p, .a | .p, .b | .b, .p | .b, .q | .q, .b | .q, .a | .a, .q => 9
  | .u, .v | .v, .u | .u, .w | .w, .u | .v, .w | .w, .v => 14
  | _, _ => 1

/-- Positive symmetric edge weights on `noCutoffGraph`: `(x, a)` and `(x, u)` have weight $16$,
`(x, b)` has weight $32$, the MWC 4-cycle `(a, p, b, q)` has edge weights $9$ (length $36$), the
decoy triangle `(u, v, w)` has edge weights $14$ (length $42$), and non-edges default to $1$. -/
@[expose] def noCutoffWeight (s t : NoCutoffVert) : ℝ := (noCutoffWeightNat s t : ℝ)

private lemma noCutoffGraph_isPosEdgeWeight :
    noCutoffGraph.IsPosEdgeWeight noCutoffWeight :=
  ⟨fun s t _ ↦ Nat.cast_pos.mpr (by cases s <;> cases t <;> decide),
   fun s t ↦ congrArg Nat.cast (by cases s <;> cases t <;> decide)⟩

private lemma noCutoffGraph_connected : noCutoffGraph.Connected := by
  refine Connected.mk fun s t ↦ ?_
  have hto : ∀ z : NoCutoffVert, noCutoffGraph.Reachable z .x := by
    intro z; cases z
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : noCutoffGraph.Adj .p .a)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : noCutoffGraph.Adj .q .a)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : noCutoffGraph.Adj .v .u)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : noCutoffGraph.Adj .w .u)).trans (Adj.reachable (by decide))
  exact (hto s).trans (hto t).symm

/-- The Minimum Weight Cycle `a → p → b → q → a` of length $36$ in `noCutoffGraph`. -/
def noCutoffMWCCycle : SimpleCycle noCutoffGraph :=
  SimpleGraph.SimpleCycle.ofWalk
    (Walk.cons (by decide : noCutoffGraph.Adj .a .p)
      (Walk.cons (by decide : noCutoffGraph.Adj .p .b)
        (Walk.cons (by decide : noCutoffGraph.Adj .b .q)
          (Walk.cons (by decide : noCutoffGraph.Adj .q .a) Walk.nil))))
    (by rw [Walk.isCycle_def]; exact ⟨⟨by decide⟩, by decide, by decide⟩)

private lemma noCutoffMWCCycle_length : cycleLength noCutoffWeight noCutoffMWCCycle = 36 := by
  rw [noCutoffMWCCycle, cycleLength_ofWalk noCutoffGraph_isPosEdgeWeight.symm]
  simp [Walk.weight_cons, Walk.weight_nil, noCutoffWeight, noCutoffWeightNat]; norm_num

private def noCutoffSide : NoCutoffVert → Bool
  | .u | .v | .w => true
  | _ => false

private lemma noCutoffMWCCycle_isMWC :
    IsMWC noCutoffGraph noCutoffWeight noCutoffMWCCycle := by
  rw [isMWC_iff]
  intro C
  rw [noCutoffMWCCycle_length]
  obtain ⟨r, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [cycleLength_ofWalk noCutoffGraph_isPosEdgeWeight.symm]
  have hbr : s(NoCutoffVert.x, .u) ∉ c.edges := by
    have h : s(NoCutoffVert.x, .u) ∉ (SimpleGraph.SimpleCycle.ofWalk c hc).edges :=
      bridge_not_mem_cycle_edges noCutoffSide
        (fun y z h ↦ by cases y <;> cases z <;> revert h <;> decide)
        (SimpleGraph.SimpleCycle.ofWalk c hc)
    rwa [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at h
  have h9 : ∀ y z, s(y, z) ∈ c.edges → (9 : ℝ) ≤ noCutoffWeight y z := fun y z he ↦
    Nat.cast_le.mpr (by
      have ha := c.adj_of_mem_edges he
      cases y <;> cases z <;> revert ha <;> decide)
  by_cases hx : NoCutoffVert.x ∈ c.support
  · obtain ⟨z₁, z₂, hne, hset⟩ :=
      Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hx)
    have hmem : ∀ z ∈ ({z₁, z₂} : Set NoCutoffVert),
        noCutoffGraph.Adj .x z ∧ s(.x, z) ∈ c.edges := fun z hz ↦ by
      have hs : c.toSubgraph.Adj .x z := by rw [← Subgraph.mem_neighborSet, hset]; exact hz
      exact ⟨c.toSubgraph.adj_sub hs, c.adj_toSubgraph_iff_mem_edges.mp hs⟩
    have ⟨ha₁, he₁⟩ := hmem z₁ (by simp)
    have ⟨ha₂, he₂⟩ := hmem z₂ (by simp)
    have hcases : ∀ z, noCutoffGraph.Adj .x z → s(.x, z) ∈ c.edges → z = .a ∨ z = .b := by
      intro z ha he; cases z <;> simp [noCutoffGraph, noCutoffAdjBool] at ha
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hbr he).elim
    have hxb : s(NoCutoffVert.x, .b) ∈ c.edges := by
      rcases hcases z₁ ha₁ he₁ with rfl | rfl <;> rcases hcases z₂ ha₂ he₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact he₂
      · exact he₁
      · exact (hne rfl).elim
    have hge := walk_weight_ge_with_heavy_edge noCutoffGraph_isPosEdgeWeight.symm c hxb h9
    have h3 : (3 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hc.three_le_length
    simp only [noCutoffWeight, noCutoffWeightNat] at hge; norm_num at hge; linarith
  · have hside : ∀ y z, s(y, z) ∈ c.edges → noCutoffSide y = noCutoffSide r := by
      have hsame : ∀ s t, noCutoffGraph.Adj s t → s(s, t) ≠ s(.x, .u) →
          noCutoffSide s = noCutoffSide t := fun s t h1 h2 ↦ by
        cases s <;> cases t <;> revert h1 h2 <;> decide
      have aux : ∀ {s t : NoCutoffVert} (p : noCutoffGraph.Walk s t),
          (∀ e ∈ p.edges, e ∈ c.edges) → ∀ y z, s(y, z) ∈ p.edges →
            noCutoffSide y = noCutoffSide s ∧ noCutoffSide z = noCutoffSide s := by
        intro s t p hp
        induction p with
        | nil => intro _ _ h; simp at h
        | @cons s s' t hadj q ih =>
          have hmem : s(s, s') ∈ c.edges := hp _ (by simp)
          have hss : noCutoffSide s = noCutoffSide s' :=
            hsame s s' hadj fun h ↦ hbr (h ▸ hmem)
          intro y z hyz; rw [Walk.edges_cons, List.mem_cons] at hyz
          rcases hyz with hhead | htail
          · rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨rfl, hss.symm⟩
            · exact ⟨hss.symm, rfl⟩
          · have hq := ih (fun e he ↦ hp e (by simp [he])) y z htail
            exact ⟨hq.1.trans hss.symm, hq.2.trans hss.symm⟩
      exact fun y z h ↦ (aux c (fun _ h ↦ h) y z h).1
    cases hbase : noCutoffSide r
    · have hbip : ∀ y z, s(y, z) ∈ c.edges →
          (match y with | .a | .b => true | _ => false) ≠
          (match z with | .a | .b => true | _ => false) := by
        intro y z he
        have hy : noCutoffSide y = false := (hside y z he).trans hbase
        have hnx : y ≠ .x := fun h ↦ hx (h ▸ c.fst_mem_support_of_mem_edges he)
        have hnz : z ≠ .x := fun h ↦ hx (h ▸ c.snd_mem_support_of_mem_edges he)
        have ha := c.adj_of_mem_edges he
        cases y <;> cases z <;> revert ha hy hnx hnz <;> decide
      have heven : Even c.length := by
        rw [← walkCrossCount_eq_length (fun | .a | .b => true | _ => false) c hbip]
        exact (even_walkCrossCount_iff _ c).mpr rfl
      have h4 : (4 : ℝ) ≤ (c.length : ℝ) := by
        rcases heven with ⟨k, hk⟩; have h3 := hc.three_le_length
        exact_mod_cast (by omega : 4 ≤ c.length)
      linarith [walk_length_mul_le_weight c h9]
    · have h14 : ∀ y z, s(y, z) ∈ c.edges → (14 : ℝ) ≤ noCutoffWeight y z := by
        intro y z he
        have hy : noCutoffSide y = true := (hside y z he).trans hbase
        have hne : s(y, z) ≠ s(.x, .u) := fun h ↦ hbr (h ▸ he)
        have ha := c.adj_of_mem_edges he
        exact Nat.cast_le.mpr (by cases y <;> cases z <;> revert ha hy hne <;> decide)
      have h3 : (3 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hc.three_le_length
      linarith [walk_length_mul_le_weight c h14]

private def noCutoffDistNat : NoCutoffVert → ℕ
  | .x => 0 | .a => 16 | .u => 16 | .p => 25 | .q => 25 | .v => 30 | .w => 30 | .b => 32

private lemma noCutoff_weightedDist_eq (z : NoCutoffVert) :
    noCutoffGraph.weightedDist noCutoffWeight .x z = (noCutoffDistNat z : ℝ) := by
  have hlipNat : ∀ s t, noCutoffGraph.Adj s t →
      noCutoffDistNat t ≤ noCutoffDistNat s + noCutoffWeightNat s t :=
    fun s t h ↦ by cases s <;> cases t <;> revert h <;> decide
  have hge := weightedDist_ge_of_potential (w := noCutoffWeight) noCutoffGraph_connected
    (fun z ↦ (noCutoffDistNat z : ℝ)) .x (by simp [noCutoffDistNat])
    (fun s t h ↦ by dsimp only [noCutoffWeight]; exact_mod_cast hlipNat s t h) z
  have hnn : ∀ ⦃s t⦄, noCutoffGraph.Adj s t → 0 ≤ noCutoffWeight s t :=
    fun _ _ h ↦ noCutoffGraph_isPosEdgeWeight.nonneg h
  refine le_antisymm ?_ hge
  cases z
  · simpa [noCutoffDistNat] using (SimpleGraph.weightedDist_self hnn .x).le
  · simpa [noCutoffDistNat, noCutoffWeight, noCutoffWeightNat] using
      SimpleGraph.weightedDist_adj_le hnn (by decide : noCutoffGraph.Adj .x .a)
  · simpa [noCutoffDistNat, noCutoffWeight, noCutoffWeightNat] using
      SimpleGraph.weightedDist_adj_le hnn (by decide : noCutoffGraph.Adj .x .b)
  · have := SimpleGraph.weightedDist_le_weight hnn
      (Walk.cons (by decide : noCutoffGraph.Adj .x .a)
        (Walk.cons (by decide : noCutoffGraph.Adj .a .p) Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, noCutoffWeight, noCutoffWeightNat, noCutoffDistNat]
      at this ⊢; linarith
  · have := SimpleGraph.weightedDist_le_weight hnn
      (Walk.cons (by decide : noCutoffGraph.Adj .x .a)
        (Walk.cons (by decide : noCutoffGraph.Adj .a .q) Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, noCutoffWeight, noCutoffWeightNat, noCutoffDistNat]
      at this ⊢; linarith
  · simpa [noCutoffDistNat, noCutoffWeight, noCutoffWeightNat] using
      SimpleGraph.weightedDist_adj_le hnn (by decide : noCutoffGraph.Adj .x .u)
  · have := SimpleGraph.weightedDist_le_weight hnn
      (Walk.cons (by decide : noCutoffGraph.Adj .x .u)
        (Walk.cons (by decide : noCutoffGraph.Adj .u .v) Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, noCutoffWeight, noCutoffWeightNat, noCutoffDistNat]
      at this ⊢; linarith
  · have := SimpleGraph.weightedDist_le_weight hnn
      (Walk.cons (by decide : noCutoffGraph.Adj .x .u)
        (Walk.cons (by decide : noCutoffGraph.Adj .u .w) Walk.nil))
    simp [Walk.weight_cons, Walk.weight_nil, noCutoffWeight, noCutoffWeightNat, noCutoffDistNat]
      at this ⊢; linarith

/-! ### LCA Fundamental Cycles and Full-Dijkstra Disproof -/

private def noCutoffLcaDecoy : LcaCycleData noCutoffGraph .u .w .v where
  pathPY := Walk.cons (by decide : noCutoffGraph.Adj .u .w) Walk.nil
  pathPZ := Walk.cons (by decide : noCutoffGraph.Adj .u .v) Walk.nil
  adjYZ := by decide
  isPathPY := by simp [Walk.isPath_def]
  isPathPZ := by simp [Walk.isPath_def]
  inter_eq_lca := by
    intro z h1 h2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all
  notMem_edges_pathPY := by decide
  notMem_edges_pathPZ := by decide

private def noCutoffLcaP : LcaCycleData noCutoffGraph .x .b .p where
  pathPY := Walk.cons (by decide : noCutoffGraph.Adj .x .b) Walk.nil
  pathPZ := Walk.cons (by decide : noCutoffGraph.Adj .x .a)
    (Walk.cons (by decide : noCutoffGraph.Adj .a .p) Walk.nil)
  adjYZ := by decide
  isPathPY := by simp [Walk.isPath_def]
  isPathPZ := by simp [Walk.isPath_def]
  inter_eq_lca := by
    intro z h1 h2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> simp_all
  notMem_edges_pathPY := by decide
  notMem_edges_pathPZ := by decide

private def noCutoffLcaQ : LcaCycleData noCutoffGraph .x .b .q where
  pathPY := Walk.cons (by decide : noCutoffGraph.Adj .x .b) Walk.nil
  pathPZ := Walk.cons (by decide : noCutoffGraph.Adj .x .a)
    (Walk.cons (by decide : noCutoffGraph.Adj .a .q) Walk.nil)
  adjYZ := by decide
  isPathPY := by simp [Walk.isPath_def]
  isPathPZ := by simp [Walk.isPath_def]
  inter_eq_lca := by
    intro z h1 h2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> simp_all
  notMem_edges_pathPY := by decide
  notMem_edges_pathPZ := by decide

/-- **Disproof of Lemma 3 (`lem:vertex_discarding`) Even Without Any $\gamma / 2$ Cutoff**:
on the 8-vertex connected graph `noCutoffGraph` (MWC length $36$, attained by `noCutoffMWCCycle`),
a full-Dijkstra execution (`S.Q = Set.univ`, zero early-termination cutoff) from root `x` with
`γ = 40` detects only exact `S.pred`-tree LCA fundamental cycles, finishes with `S.γ = 40`,
`S.dPlusMin = 58 < 3 * 40 / 2`, `40 < S.lBest = 42`, and `S.dToCycle = 16`, and thus discards the
MWC vertex `a ∈ cycleVertices noCutoffMWCCycle` (`S.δ a = 16 ≤ S.dToCycle`) even though the true
composite distance satisfies `compositeDist < 58`. -/
theorem disproof_lem_vertex_discarding_no_cutoff :
    Finite NoCutoffVert ∧
    noCutoffGraph.Connected ∧
    noCutoffGraph.IsPosEdgeWeight noCutoffWeight ∧
    cycleLength noCutoffWeight noCutoffMWCCycle = 36 ∧
    IsMWC noCutoffGraph noCutoffWeight noCutoffMWCCycle ∧
    mwcLength noCutoffGraph noCutoffWeight = 36 ∧
    ∃ S : InnerState noCutoffGraph,
      InnerLoopReachable noCutoffGraph noCutoffWeight .x
        (InnerState.init noCutoffGraph .x ↑(40 : ℝ)) S ∧
      S.Q = Set.univ ∧
      (∀ c ∈ S.detectedCycles, ∃ y z : NoCutoffVert,
        z ≠ S.pred y ∧ noCutoffGraph.Adj y z ∧
        IsPredLcaDetectedCycle noCutoffGraph noCutoffWeight S.pred .x y z c) ∧
      S.γ = ↑(40 : ℝ) ∧
      S.dPlusMin = ↑(58 : ℝ) ∧
      S.dPlusMin < ↑(3 * (40 : ℝ) / 2) ∧
      (↑(40 : ℝ) : WithTop ℝ) < S.lBest ∧
      S.dToCycle = ↑(16 : ℝ) ∧
      S.δ .a ≤ S.dToCycle ∧
      NoCutoffVert.a ∈ cycleVertices noCutoffMWCCycle ∧
      compositeDist noCutoffGraph noCutoffWeight .x < 58 := by
  let G := noCutoffGraph
  let w := noCutoffWeight
  have hpos := noCutoffGraph_isPosEdgeWeight
  have hmwc := noCutoffMWCCycle_isMWC
  have hlen := noCutoffMWCCycle_length
  have hmwc_len : mwcLength G w = 36 :=
    (hmwc.length_eq_mwcLength fun _ _ h ↦ hpos.nonneg h).symm.trans hlen
  -- Full-Dijkstra 8-step run (`x, a, u, p, q, v, w, b`) with `γ = 40` and no `γ / 2` cutoff.
  let st₆ := runNoCycleSteps G noCutoffWeightNat (NatState.init .x) [.x, .a, .u, .p, .q, .v]
  let st₇ := natStep G noCutoffWeightNat st₆ .w
  let st₈ := natStep G noCutoffWeightNat st₇ .b
  have hpred_a : st₈.pred .a = .x := by decide
  have hpred_b : st₈.pred .b = .x := by decide
  have hpred_p : st₈.pred .p = .a := by decide
  have hpred_q : st₈.pred .q = .a := by decide
  have hpred_v : st₈.pred .v = .u := by decide
  have hpred_w : st₈.pred .w = .u := by decide
  have hdyD :
      G.weightedDist w .x .w = G.weightedDist w .x .u + noCutoffLcaDecoy.pathPY.weight w := by
    simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaDecoy, Walk.weight_cons,
      Walk.weight_nil, noCutoffWeight, noCutoffWeightNat]; norm_num
  have hdzD :
      G.weightedDist w .x .v = G.weightedDist w .x .u + noCutoffLcaDecoy.pathPZ.weight w := by
    simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaDecoy, Walk.weight_cons,
      Walk.weight_nil, noCutoffWeight, noCutoffWeightNat]; norm_num
  have hlcaD : IsPredLcaDetectedCycle G w st₈.pred .x .w .v noCutoffLcaDecoy.detectedCycle :=
    ⟨.u, noCutoffLcaDecoy, rfl, ⟨hpred_w, trivial⟩, ⟨hpred_v, trivial⟩, hdyD, hdzD⟩
  have hlenD : cycleLength w noCutoffLcaDecoy.detectedCycle = 42 := by
    rw [noCutoffLcaDecoy.detectedCycle_length_raw hpos.symm]
    simp [noCutoffLcaDecoy, Walk.weight_cons, Walk.weight_nil, noCutoffWeight,
      noCutoffWeightNat]; norm_num
  have hdistD : distToCycle G w .x noCutoffLcaDecoy.detectedCycle = 16 := by
    simpa [G, w, noCutoff_weightedDist_eq, noCutoffDistNat] using
      noCutoffLcaDecoy.distToCycle_detectedCycle_eq (fun _ _ h ↦ hpos.nonneg h) .x
        (δ := G.weightedDist w .x) rfl hdyD hdzD
  have hcompD : compositeDistToCycle G w .x noCutoffLcaDecoy.detectedCycle = 58 := by
    rw [compositeDistToCycle_def, hdistD, hlenD]; norm_num
  have hlcaP : IsPredLcaDetectedCycle G w st₈.pred .x .b .p noCutoffLcaP.detectedCycle :=
    ⟨.x, noCutoffLcaP, rfl, ⟨hpred_b, trivial⟩, ⟨hpred_a, hpred_p, trivial⟩,
      by simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaP, Walk.weight_cons,
        Walk.weight_nil, noCutoffWeight, noCutoffWeightNat],
      by simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaP, Walk.weight_cons,
        Walk.weight_nil, noCutoffWeight, noCutoffWeightNat]; norm_num⟩
  have hlcaQ : IsPredLcaDetectedCycle G w st₈.pred .x .b .q noCutoffLcaQ.detectedCycle :=
    ⟨.x, noCutoffLcaQ, rfl, ⟨hpred_b, trivial⟩, ⟨hpred_a, hpred_q, trivial⟩,
      by simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaQ, Walk.weight_cons,
        Walk.weight_nil, noCutoffWeight, noCutoffWeightNat],
      by simp [G, w, noCutoff_weightedDist_eq, noCutoffDistNat, noCutoffLcaQ, Walk.weight_cons,
        Walk.weight_nil, noCutoffWeight, noCutoffWeightNat]; norm_num⟩
  have hlenP : cycleLength w noCutoffLcaP.detectedCycle = 66 := by
    rw [noCutoffLcaP.detectedCycle_length_raw hpos.symm]
    simp [noCutoffLcaP, Walk.weight_cons, Walk.weight_nil, noCutoffWeight,
      noCutoffWeightNat]; norm_num
  have hlenQ : cycleLength w noCutoffLcaQ.detectedCycle = 66 := by
    rw [noCutoffLcaQ.detectedCycle_length_raw hpos.symm]
    simp [noCutoffLcaQ, Walk.weight_cons, Walk.weight_nil, noCutoffWeight,
      noCutoffWeightNat]; norm_num
  have hcompP : compositeDistToCycle G w .x noCutoffLcaP.detectedCycle = 66 := by
    rw [compositeDistToCycle_eq_length_of_mem (fun _ _ h ↦ hpos.nonneg h)
      noCutoffLcaP.detectedCycle noCutoffLcaP.lca_mem_detectedCycle_vertices, hlenP]
  have hcompQ : compositeDistToCycle G w .x noCutoffLcaQ.detectedCycle = 66 := by
    rw [compositeDistToCycle_eq_length_of_mem (fun _ _ h ↦ hpos.nonneg h)
      noCutoffLcaQ.detectedCycle noCutoffLcaQ.lca_mem_detectedCycle_vertices, hlenQ]
  have hreach₆ : InnerLoopReachable G w .x (InnerState.init G .x ↑(40 : ℝ))
      (st₆.toInnerState G (some 40)) := by
    have h := innerReach_of_runNoCycleStepsOk G noCutoffWeightNat mem_allNoCutoffVerts
      .x (some 40) (NatState.init .x) [.x, .a, .u, .p, .q, .v] (by decide)
    rwa [natState_init_toInnerState] at h
  have hstep₇ : IsInnerLoopStep G w .x (st₆.toInnerState G (some 40))
      (st₇.toInnerStateCycle G w .x (some 40) noCutoffLcaDecoy.detectedCycle) .w := by
    have hbase := natStepBaseOk_props mem_allNoCutoffVerts
      (by decide : natStepBaseOk allNoCutoffVerts st₆ .w none = true)
    have hdp := natStep_delta_pred_ok G noCutoffWeightNat st₆ .w
    have huniq : ∀ z ∈ st₆.Q, z ≠ st₆.pred .w → G.Adj .w z → z = .v := by decide
    exact {
      y_not_mem := hbase.1, delta_y_ne_top := hbase.2.1, y_argmin := hbase.2.2.1,
      Q_eq := by ext z; simp [st₇],
      delta_step := fun z ↦ ⟨(hdp z).1, (hdp z).2.1, (hdp z).2.2.1⟩,
      pred_step := fun z ↦ ⟨(hdp z).2.2.2.1, (hdp z).2.2.2.2⟩,
      detected_step := ⟨{noCutoffLcaDecoy.detectedCycle}, by simp,
        fun z hz hne ha ↦ ⟨_, rfl, huniq z hz hne ha ▸ hlcaD.toIsLcaDetectedCycle⟩,
        le_rfl,
        fun c hc ↦ by subst hc; simp only [hlenD]; exact WithTop.coe_le_coe.mpr (by norm_num),
        Or.inl rfl,
        Or.inr ⟨_, rfl, WithTop.coe_lt_top _, fun _ hc ↦ hc.symm ▸ le_rfl, rfl, rfl, rfl⟩⟩ }
  let S₇ := st₇.toInnerStateCycle G w .x (some 40) noCutoffLcaDecoy.detectedCycle
  let S₈ : InnerState G :=
    { Q := Set.univ, δ := fun z ↦ toWithTopReal (st₈.δ z), pred := st₈.pred,
      γ := ↑(40 : ℝ),
      detectedCycles := {noCutoffLcaDecoy.detectedCycle, noCutoffLcaP.detectedCycle,
        noCutoffLcaQ.detectedCycle},
      dPlusMin := ↑(58 : ℝ), dToCycle := ↑(16 : ℝ), lBest := ↑(42 : ℝ) }
  have hstep₈ : IsInnerLoopStep G w .x S₇ S₈ .b := by
    have hbase := natStepBaseOk_props mem_allNoCutoffVerts
      (by decide : natStepBaseOk allNoCutoffVerts st₇ .b none = true)
    have hdp := natStep_delta_pred_ok G noCutoffWeightNat st₇ .b
    have hQ8 : (Set.univ : Set NoCutoffVert) = insert .b {z | z ∈ st₇.Q} := by
      ext z; cases z <;> decide
    have hnbr : ∀ z ∈ st₇.Q, z ≠ st₇.pred .b → G.Adj .b z → z = .p ∨ z = .q := by decide
    exact {
      y_not_mem := hbase.1, delta_y_ne_top := hbase.2.1, y_argmin := hbase.2.2.1,
      Q_eq := hQ8,
      delta_step := fun z ↦ ⟨(hdp z).1, (hdp z).2.1, (hdp z).2.2.1⟩,
      pred_step := fun z ↦ ⟨(hdp z).2.2.2.1, (hdp z).2.2.2.2⟩,
      detected_step := ⟨{noCutoffLcaP.detectedCycle, noCutoffLcaQ.detectedCycle},
        by ext c; simp [S₇, S₈]; tauto,
        fun z hz hne ha ↦ (hnbr z hz hne ha).elim
          (fun h ↦ ⟨_, Or.inl rfl, h ▸ hlcaP.toIsLcaDetectedCycle⟩)
          (fun h ↦ ⟨_, Or.inr rfl, h ▸ hlcaQ.toIsLcaDetectedCycle⟩),
        le_rfl,
        by rintro c (rfl | rfl) <;> simp only [S₈, hlenP, hlenQ] <;>
          exact WithTop.coe_le_coe.mpr (by norm_num),
        Or.inl rfl,
        Or.inl ⟨by
            rintro c (rfl | rfl) <;>
              simp only [S₇, NatState.toInnerStateCycle_dPlusMin, hcompD, hcompP, hcompQ] <;>
              exact WithTop.coe_le_coe.mpr (by norm_num),
          by simp [S₇, S₈, hcompD],
          by simp [S₇, S₈, hdistD],
          by simp [S₇, S₈, hlenD]⟩⟩ }
  have ha_mem : NoCutoffVert.a ∈ cycleVertices noCutoffMWCCycle := by
    rw [noCutoffMWCCycle, mem_cycleVertices_ofWalk_iff]
    exact Walk.start_mem_support _
  have hcomp_lt : compositeDist G w .x < 58 := by
    have h1 := compositeDist_le_compositeDistToCycle (fun _ _ h ↦ hpos.nonneg h) .x
      noCutoffMWCCycle
    have h2 : distToCycle G w .x noCutoffMWCCycle ≤ 16 := by
      have := distToCycle_le_of_mem w .x noCutoffMWCCycle ha_mem
      simpa [G, w, noCutoff_weightedDist_eq, noCutoffDistNat] using this
    rw [compositeDistToCycle_def, hlen] at h1; linarith
  have hδa : st₈.δ .a = some 16 := by decide
  refine ⟨inferInstance, noCutoffGraph_connected, hpos, hlen, hmwc, hmwc_len, S₈,
    InnerLoopReachable.step (InnerLoopReachable.step hreach₆ hstep₇) hstep₈, rfl, ?_,
    rfl, rfl, WithTop.coe_lt_coe.mpr (by norm_num), WithTop.coe_lt_coe.mpr (by norm_num),
    rfl, by simp [S₈, hδa], ha_mem, hcomp_lt⟩
  · rintro c (rfl | rfl | rfl)
    · exact ⟨.w, .v, by simp [S₈, hpred_w], by decide, hlcaD⟩
    · exact ⟨.b, .p, by simp [S₈, hpred_b], by decide, hlcaP⟩
    · exact ⟨.b, .q, by simp [S₈, hpred_b], by decide, hlcaQ⟩

end Papers.arxiv_2512_01049
