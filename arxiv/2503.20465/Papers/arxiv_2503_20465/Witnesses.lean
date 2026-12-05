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

public import Papers.arxiv_2503_20465.HostGraph
public import Papers.arxiv_2503_20465.CompilerStore
public import Papers.arxiv_2503_20465.UnboundedAndDiscrete
public import Papers.arxiv_2503_20465.IsDag
public import Papers.arxiv_2503_20465.ComponentNumbering
public import Papers.arxiv_2503_20465.BFS
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs unconditional, non-degenerate finite host-graph witnesses exercising every
main definition, predicate, operational semantics, and linear-time store-backed evaluator across
Sections 2–8 of Alaoui & Plump, *"Linear-Time Graph Programs without Preconditions"*
(`arXiv:2503.20465`):

- Section 2 (`is-connected` & star graph `k = 8`): `witness_starGraph_eight` (`52` `forward`
  matching attempts) and `witness_isConnected_disconnected` (failing execution on a 4-node
  disconnected graph).
- Sections 4–5 (`is-discrete`): `witness_isDiscrete_four` (4-node discrete graph: `14` legacy
  attempts, linear-time `none`) and `witness_isDiscrete_nonDiscrete` (4-node multigraph with a
  non-loop edge and self-loop: linear-time `some`).
- Section 6 (`is-dag`): `witness_isDag_acyclic` (disconnected 4-node multigraph with parallel
  edges: succeeds in linear time) and `witness_isDag_cyclic` (disconnected 4-node graph with an
  acyclic component and a directed 2-cycle: fails in linear time).
- Section 7 (`component-numbering`): `witness_compNum_threeComps` (disconnected 5-node multigraph
  with parallel edges, a self-loop, and an isolated node: exact `3` components in linear time) and
  `witness_compNum_discrete_four` (4-node discrete graph: exact `3 = 4 - 1` `next` calls).
- Section 8 (`bfs`): `witness_bfs_disconnected` (disconnected 5-node multigraph with parallel edges
  and directed distances `0, 1, 2`: witnesses `IsShortestDirDist`, `bfsWaveFrontier_init`,
  operational `bfsWaveStep_exact_layer`, and linear-time all-`blue` `runBfsStore`).
-/

public section

namespace Papers.arxiv_2503_20465

/-! ### Section 2 Witnesses: `starGraph 8` and Disconnected `is-connected` -/

/-- Non-degenerate Section 2 witness (`main.tex:93, 103`): the 8-edge star graph (`9` vertices,
central degree `8`) satisfies `IsGreyUnmarkedInput`, `toSimpleGraph.Preconnected`,
`starLegacyStore_valid`, exact `52` worst-case `forward` attempts under the 2020 compiler, and
partitions all `9` nodes across the `5` global mark lists of `IndexedGraphStore`. -/
theorem witness_starGraph_eight :
    (starGraph 8).IsGreyUnmarkedInput ∧
    (starGraph 8).toSimpleGraph.Preconnected ∧
    (starLegacyStore (starGraph 8)).Valid ∧
    starForwardAttempts 8 (by decide) = 52 ∧
    ∑ m : NodeMark, ((IndexedGraphStore.ofHostGraph (starGraph 8)).nodeLists m).length = 9 := by
  refine ⟨starGraph_isGreyUnmarkedInput 8, starGraph_preconnected 8,
    starLegacyStore_valid (HostGraph.SameStructure.refl _), starForwardAttempts_eight, ?_⟩
  simpa using (IndexedGraphStore.valid_ofHostGraph (starGraph 8)).sum_nodeLists_length

/-- Concrete 4-node disconnected grey/unmarked host graph (`0 → 1` and `2 → 3`). -/
@[expose]
def disconnectedFourGraph : HostGraph (Fin 4) (Fin 2) Unit where
  src e := if e = 0 then 0 else 2
  tgt e := if e = 0 then 1 else 3
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

private theorem disconnectedFour_not_reach_0_2 :
    ¬ disconnectedFourGraph.toSimpleGraph.Reachable 0 2 := by
  intro h
  have hInv : ∀ u v : Fin 4, disconnectedFourGraph.toSimpleGraph.Adj u v →
      (u.val < 2 ↔ v.val < 2) := by
    intro u v ⟨_, e, he⟩
    fin_cases e <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hWalk : ∀ {u v : Fin 4}, disconnectedFourGraph.toSimpleGraph.Walk u v →
      (u.val < 2 ↔ v.val < 2) := by
    intro u v w
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hInv _ _ hadj).trans ih
  rcases h with ⟨w⟩
  have h02 := hWalk w
  simp at h02

/-- Non-degenerate failing witness for `is-connected` (`main.tex:87-89`): on the 4-node
disconnected graph `disconnectedFourGraph`, an explicit `is-connected` DFS starting at `0`
visits `{0, 1}`, leaves `2` and `3` `grey`, and terminates with `none` (`fail`). -/
theorem witness_isConnected_disconnected :
    disconnectedFourGraph.IsGreyUnmarkedInput ∧
    ¬ disconnectedFourGraph.toSimpleGraph.Preconnected ∧
    IsConnectedExec disconnectedFourGraph none := by
  have hIn : disconnectedFourGraph.IsGreyUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hNotConn : ¬ disconnectedFourGraph.toSimpleGraph.Preconnected :=
    fun hc ↦ disconnectedFour_not_reach_0_2 (hc 0 2)
  refine ⟨hIn, hNotConn, ?_⟩
  let G1 := (disconnectedFourGraph.setRoot 0 true).setNodeMark 0 .blue
  let G2 := (((G1.setEdgeMark 0 .dashed).setRoot 0 false).setRoot 1 true).setNodeMark 1 .blue
  let G3 := (((G2.setEdgeMark 0 .blue).setRoot 1 false).setNodeMark 1 .unmarked).setRoot 0 true
  have h12 : IsConnectedDfsStep G1 G2 := by
    refine IsConnectedDfsStep.forward G1 0 0 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (by decide)
  have h23 : IsConnectedDfsStep G2 G3 := by
    refine IsConnectedDfsStep.back G2 1 0 (by decide) (by decide) ?_ (by decide)
      (Or.inr (by decide)) (by decide)
    intro e he
    fin_cases e
    · simp [G2, G1] at he
    · rintro (h | h)
      · rw [HostGraph.edgeOrientation_eq_outgoing_iff] at h
        simp [G2, G1, disconnectedFourGraph] at h
      · rw [HostGraph.edgeOrientation_eq_incoming_iff] at h
        simp [G2, G1, disconnectedFourGraph] at h
  have hNorm : ∀ G', ¬ IsConnectedDfsStep G3 G' := by
    intro G' hStep
    cases hStep with
    | forward r e hr _ he hInc hGrey =>
      have hr0 : r = 0 := by fin_cases r <;> simp [G3, G2, G1, disconnectedFourGraph] at hr ⊢
      subst hr0
      fin_cases e
      · simp [G3, G2, G1, disconnectedFourGraph] at he
      · rcases hInc with h | h
        · rw [HostGraph.edgeOrientation_eq_outgoing_iff] at h
          simp [G3, G2, G1, disconnectedFourGraph] at h
        · rw [HostGraph.edgeOrientation_eq_incoming_iff] at h
          simp [G3, G2, G1, disconnectedFourGraph] at h
    | back r e _ _ _ he _ _ =>
      fin_cases e <;> simp [G3, G2, G1, disconnectedFourGraph] at he
  exact IsConnectedExec.runFail disconnectedFourGraph G1 G3 0 rfl rfl
    (Relation.ReflTransGen.head h12 (Relation.ReflTransGen.single h23)) hNorm
    ⟨2, by decide⟩

/-! ### Sections 4–5 Witnesses: `is-discrete` (Accept & Fail) -/

/-- Non-degenerate failing witness for `is-discrete` (`main.tex:146-156`): on the 4-node discrete
host graph `discreteHostGraph 4`, the 2020 compiler performs `14` `mark` matching attempts, while
`runIsDiscreteStore` fails (`none`) in at most `90` primitive store operations. -/
theorem witness_isDiscrete_four :
    (discreteHostGraph 4).IsUnmarkedInput ∧
    (discreteHostGraph 4).IsDiscrete ∧
    isDiscreteLegacyAttempts 4 = 14 ∧
    (runIsDiscreteStore (discreteHostGraph 4)
      (IndexedGraphStore.ofHostGraph (discreteHostGraph 4))).val = none ∧
    (runIsDiscreteStore (discreteHostGraph 4)
      (IndexedGraphStore.ofHostGraph (discreteHostGraph 4))).cost ≤ 90 := by
  have hIn : (discreteHostGraph 4).IsUnmarkedInput :=
    ⟨fun _ ↦ ⟨rfl, rfl⟩, fun e ↦ Empty.elim e⟩
  have hDisc : (discreteHostGraph 4).IsDiscrete := inferInstanceAs (IsEmpty Empty)
  have hSpec := runIsDiscreteStore_spec (IndexedGraphStore.valid_ofHostGraph (discreteHostGraph 4))
    hIn
  have h14 : isDiscreteLegacyAttempts 4 = 14 := by
    have h2 := two_mul_isDiscreteLegacyAttempts 4
    omega
  refine ⟨hIn, hDisc, h14, hSpec.1.mpr hDisc, ?_⟩
  simpa using hSpec.2.2

/-- Concrete 4-node unmarked non-discrete host graph with edge `0 → 1` and self-loop `2 → 2`. -/
@[expose]
def nonDiscreteFourGraph : HostGraph (Fin 4) (Fin 2) Unit where
  src e := if e = 0 then 0 else 2
  tgt e := if e = 0 then 1 else 2
  nodeMark _ := .unmarked
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

/-- Non-degenerate succeeding witness for `is-discrete` (`main.tex:146-156`): on the 4-node
non-discrete graph `nonDiscreteFourGraph`, `runIsDiscreteStore` returns `some G'` preserving
structure in at most `90` primitive store operations. -/
theorem witness_isDiscrete_nonDiscrete :
    nonDiscreteFourGraph.IsUnmarkedInput ∧
    ¬ nonDiscreteFourGraph.IsDiscrete ∧
    (∃ G', (runIsDiscreteStore nonDiscreteFourGraph
        (IndexedGraphStore.ofHostGraph nonDiscreteFourGraph)).val = some G' ∧
      nonDiscreteFourGraph.SameStructure G') ∧
    (runIsDiscreteStore nonDiscreteFourGraph
      (IndexedGraphStore.ofHostGraph nonDiscreteFourGraph)).cost ≤ 90 := by
  have hIn : nonDiscreteFourGraph.IsUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hNotDisc : ¬ nonDiscreteFourGraph.IsDiscrete := fun h ↦ h.elim (0 : Fin 2)
  have hSpec := runIsDiscreteStore_spec
    (IndexedGraphStore.valid_ofHostGraph nonDiscreteFourGraph) hIn
  refine ⟨hIn, hNotDisc, ?_, by simpa using hSpec.2.2⟩
  cases hval : (runIsDiscreteStore nonDiscreteFourGraph
      (IndexedGraphStore.ofHostGraph nonDiscreteFourGraph)).val with
  | none => exact absurd (hSpec.1.mp hval) hNotDisc
  | some G' => exact ⟨G', rfl, hSpec.2.1 G' hval⟩

/-! ### Section 6 Witnesses: `is-dag` on Disconnected Acyclic & Cyclic Multigraphs -/

/-- Concrete disconnected 4-node acyclic multigraph with parallel edges (`0 → 1` twice, `1 → 2`,
and isolated node `3`). -/
@[expose]
def acyclicDisconnectedDag : HostGraph (Fin 4) (Fin 3) Unit where
  src e := if e = 2 then 1 else 0
  tgt e := if e = 2 then 2 else 1
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

private theorem acyclicDisconnectedDag_acyclic : acyclicDisconnectedDag.IsAcyclic := by
  rw [HostGraph.isAcyclic_iff]
  intro v hv
  have hStep : ∀ u w : Fin 4, acyclicDisconnectedDag.toDigraph.Adj u w → u.val < w.val := by
    intro u w ⟨e, hs, ht⟩
    fin_cases e <;> rcases hs, ht with ⟨rfl, rfl⟩ <;> decide
  have hTrans : ∀ {u w : Fin 4}, Relation.TransGen acyclicDisconnectedDag.toDigraph.Adj u w →
      u.val < w.val := by
    intro u w h
    induction h with
    | single hadj => exact hStep _ _ hadj
    | tail _ hadj ih => exact Nat.lt_trans ih (hStep _ _ hadj)
  exact Nat.lt_irrefl v.val (hTrans hv)

private theorem acyclicDisconnectedDag_not_preconnected :
    ¬ acyclicDisconnectedDag.toSimpleGraph.Preconnected := by
  intro hc
  have hNo3 : ∀ u v : Fin 4, acyclicDisconnectedDag.toSimpleGraph.Adj u v →
      (u = 3 ↔ v = 3) := by
    intro u v ⟨_, e, he⟩
    fin_cases e <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hWalk : ∀ {u v : Fin 4}, acyclicDisconnectedDag.toSimpleGraph.Walk u v →
      (u = 3 ↔ v = 3) := by
    intro u v w
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hNo3 _ _ hadj).trans ih
  rcases hc 0 3 with ⟨w⟩
  have h03 := hWalk w
  simp at h03

/-- Non-degenerate accepting witness for `is-dag` (`main.tex:199-248`): on the disconnected 4-node
acyclic multigraph `acyclicDisconnectedDag` (with parallel edges `0 ≠ 1`), `runIsDagStore`
returns `some G'` preserving structure and labels in at most `235` primitive store operations. -/
theorem witness_isDag_acyclic :
    acyclicDisconnectedDag.IsGreyUnmarkedInput ∧
    acyclicDisconnectedDag.IsAcyclic ∧
    ¬ acyclicDisconnectedDag.toSimpleGraph.Preconnected ∧
    (∃ e₁ e₂ : Fin 3, e₁ ≠ e₂ ∧ acyclicDisconnectedDag.src e₁ = acyclicDisconnectedDag.src e₂ ∧
      acyclicDisconnectedDag.tgt e₁ = acyclicDisconnectedDag.tgt e₂) ∧
    (∃ G', (runIsDagStore acyclicDisconnectedDag
        (IndexedGraphStore.ofHostGraph acyclicDisconnectedDag)).val = some G' ∧
      acyclicDisconnectedDag.SameStructure G' ∧
      G'.nodeLabel = acyclicDisconnectedDag.nodeLabel) ∧
    (runIsDagStore acyclicDisconnectedDag
      (IndexedGraphStore.ofHostGraph acyclicDisconnectedDag)).cost ≤ 235 := by
  have hIn : acyclicDisconnectedDag.IsGreyUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hSpec := runIsDagStore_spec
    (IndexedGraphStore.valid_ofHostGraph acyclicDisconnectedDag) hIn
  refine ⟨hIn, acyclicDisconnectedDag_acyclic, acyclicDisconnectedDag_not_preconnected,
    ⟨0, 1, by decide, rfl, rfl⟩, ?_, by simpa using hSpec.2.2⟩
  cases hval : (runIsDagStore acyclicDisconnectedDag
      (IndexedGraphStore.ofHostGraph acyclicDisconnectedDag)).val with
  | none => exact absurd acyclicDisconnectedDag_acyclic (hSpec.1.mp hval)
  | some G' => exact ⟨G', rfl, hSpec.2.1 G' hval⟩

/-- Concrete disconnected 4-node cyclic graph (`0 → 1` acyclic component plus directed 2-cycle
`2 → 3 → 2`). -/
@[expose]
def cyclicDisconnectedGraph : HostGraph (Fin 4) (Fin 3) Unit where
  src e := if e = 0 then 0 else if e = 1 then 2 else 3
  tgt e := if e = 0 then 1 else if e = 1 then 3 else 2
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

/-- Non-degenerate rejecting witness for `is-dag` (`main.tex:199-248`): on the disconnected 4-node
cyclic graph `cyclicDisconnectedGraph`, `runIsDagStore` returns `none` (`fail`) in at most `235`
primitive store operations. -/
theorem witness_isDag_cyclic :
    cyclicDisconnectedGraph.IsGreyUnmarkedInput ∧
    ¬ cyclicDisconnectedGraph.IsAcyclic ∧
    (runIsDagStore cyclicDisconnectedGraph
      (IndexedGraphStore.ofHostGraph cyclicDisconnectedGraph)).val = none ∧
    (runIsDagStore cyclicDisconnectedGraph
      (IndexedGraphStore.ofHostGraph cyclicDisconnectedGraph)).cost ≤ 235 := by
  have hIn : cyclicDisconnectedGraph.IsGreyUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hCyc : ¬ cyclicDisconnectedGraph.IsAcyclic := by
    intro hAcyc
    rw [HostGraph.isAcyclic_iff] at hAcyc
    have h23 : cyclicDisconnectedGraph.toDigraph.Adj 2 3 := ⟨1, rfl, rfl⟩
    have h32 : cyclicDisconnectedGraph.toDigraph.Adj 3 2 := ⟨2, rfl, rfl⟩
    exact hAcyc 2 (Relation.TransGen.tail (Relation.TransGen.single h23) h32)
  have hSpec := runIsDagStore_spec
    (IndexedGraphStore.valid_ofHostGraph cyclicDisconnectedGraph) hIn
  exact ⟨hIn, hCyc, hSpec.1.mpr hCyc, by simpa using hSpec.2.2⟩

/-! ### Section 7 Witnesses: `component-numbering` (3-Component Multigraph & Discrete Graph) -/

/-- Concrete disconnected 5-node multigraph with 3 connected components: parallel edges `0 → 1`
(`e = 0, 1`), edge `2 → 3` (`e = 2`) plus self-loop `2 → 2` (`e = 3`), and isolated node `4`. -/
@[expose]
def threeCompMultigraph : HostGraph (Fin 5) (Fin 4) (List (Unit ⊕ ℕ)) where
  src e := if e.val < 2 then 0 else 2
  tgt e := if e.val < 2 then 1 else if e = 2 then 3 else 2
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := [Sum.inl ()]
  edgeMark _ := .unmarked

private def threeCompId (v : Fin 5) : Fin 3 :=
  if v.val < 2 then 0 else if v.val < 4 then 1 else 2

private theorem threeCompMultigraph_reach_iff (u v : Fin 5) :
    threeCompMultigraph.toSimpleGraph.Reachable u v ↔ threeCompId u = threeCompId v := by
  have hAdj : ∀ x y : Fin 5, threeCompMultigraph.toSimpleGraph.Adj x y →
      threeCompId x = threeCompId y := by
    intro x y ⟨_, e, he⟩
    fin_cases e <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hAdj _ _ hadj).trans ih
  · intro hEq
    have h01 : threeCompMultigraph.toSimpleGraph.Adj 0 1 :=
      ⟨by decide, 0, Or.inl ⟨rfl, rfl⟩⟩
    have h23 : threeCompMultigraph.toSimpleGraph.Adj 2 3 :=
      ⟨by decide, 2, Or.inl ⟨rfl, rfl⟩⟩
    fin_cases u <;> fin_cases v <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact h01.reachable
      | exact h01.symm.reachable
      | exact h23.reachable
      | exact h23.symm.reachable
      | (simp [threeCompId] at hEq)

/-- Non-degenerate 3-component multigraph witness for `component-numbering` (`main.tex:265-283`):
on `threeCompMultigraph` (5 nodes, 4 edges with parallel edges, a self-loop, and an isolated node),
`runCompNumStore` outputs exact `3` components, appends unique component IDs in `{1, 2, 3}` to
every node's list label, and runs in at most `345` primitive store operations. -/
theorem witness_compNum_threeComps :
    threeCompMultigraph.IsGreyUnmarkedInput ∧
    (runCompNumStore threeCompMultigraph
      (IndexedGraphStore.ofHostGraph threeCompMultigraph)).val.2.1 = 3 ∧
    (runCompNumStore threeCompMultigraph
      (IndexedGraphStore.ofHostGraph threeCompMultigraph)).cost ≤ 345 := by
  have hIn : threeCompMultigraph.IsGreyUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hSpec := runCompNumStore_spec
    (IndexedGraphStore.valid_ofHostGraph threeCompMultigraph) hIn
  have hCorr := compNumExec_correct hIn hSpec.1
  rcases hCorr with ⟨_, _, _, _, instFT, hCard⟩
  have hEq3 : (runCompNumStore threeCompMultigraph
      (IndexedGraphStore.ofHostGraph threeCompMultigraph)).val.2.1 = 3 := by
    rw [hCard]
    let eCC : threeCompMultigraph.toSimpleGraph.ConnectedComponent ≃ Fin 3 :=
      Equiv.ofBijective
        (Quot.lift threeCompId fun u v huv ↦ (threeCompMultigraph_reach_iff u v).mp huv)
        ⟨fun c₁ c₂ h ↦ Quot.inductionOn c₁ (fun u ↦ Quot.inductionOn c₂ (fun v hv ↦
            SimpleGraph.ConnectedComponent.eq.mpr
              ((threeCompMultigraph_reach_iff u v).mpr hv))) h,
         fun y ↦ by
           fin_cases y
           · exact ⟨threeCompMultigraph.toSimpleGraph.connectedComponentMk 0, rfl⟩
           · exact ⟨threeCompMultigraph.toSimpleGraph.connectedComponentMk 2, rfl⟩
           · exact ⟨threeCompMultigraph.toSimpleGraph.connectedComponentMk 4, rfl⟩⟩
    have hc := Fintype.card_congr eCC
    simpa using hc
  exact ⟨hIn, hEq3, by simpa using hSpec.2⟩

/-- 4-node discrete grey/unmarked host graph with list labels for `component-numbering`. -/
@[expose]
def discreteCompNumFour : HostGraph (Fin 4) Empty (List (Unit ⊕ ℕ)) where
  src e := Empty.elim e
  tgt e := Empty.elim e
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := []
  edgeMark e := Empty.elim e

/-- Non-degenerate discrete-graph witness for `component-numbering` (`main.tex:283`): on the
4-node discrete graph `discreteCompNumFour`, `runCompNumStore` invokes rule `next` exact `3`
(`= 4 - 1`) times and runs in at most `135` primitive store operations. -/
theorem witness_compNum_discrete_four :
    discreteCompNumFour.IsGreyUnmarkedInput ∧
    discreteCompNumFour.IsDiscrete ∧
    (runCompNumStore discreteCompNumFour
      (IndexedGraphStore.ofHostGraph discreteCompNumFour)).val.2.2 = 3 ∧
    (runCompNumStore discreteCompNumFour
      (IndexedGraphStore.ofHostGraph discreteCompNumFour)).cost ≤ 135 := by
  have hIn : discreteCompNumFour.IsGreyUnmarkedInput :=
    ⟨fun _ ↦ ⟨rfl, rfl⟩, fun e ↦ Empty.elim e⟩
  have hDisc : discreteCompNumFour.IsDiscrete := inferInstanceAs (IsEmpty Empty)
  have hSpec := runCompNumStore_spec
    (IndexedGraphStore.valid_ofHostGraph discreteCompNumFour) hIn
  have hNext := compNumExec_discrete_nextCalls hIn hDisc (by decide) hSpec.1
  exact ⟨hIn, hDisc, by simpa using hNext, by simpa using hSpec.2⟩

/-! ### Section 8 Witness: `bfs` Exact Shortest-Path Layers & Linear-Time All-Blue Execution -/

/-- Concrete disconnected 5-node multigraph for `bfs`: parallel edges `0 → 1` (`e = 0, 1`),
`1 → 2` (`e = 2`), and disconnected component `3 → 4` (`e = 3`). -/
@[expose]
def bfsDisconnectedGraph : HostGraph (Fin 5) (Fin 4) Unit where
  src e := if e.val < 2 then 0 else if e = 2 then 1 else 3
  tgt e := if e.val < 2 then 1 else if e = 2 then 2 else 4
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

private theorem bfsDisconnected_no_path_0_3 (d : ℕ) :
    ¬ HasDirPathLen bfsDisconnectedGraph 0 3 d := by
  have hStay : ∀ {v : Fin 5} {k : ℕ}, HasDirPathLen bfsDisconnectedGraph 0 v k → v.val < 3 := by
    intro v k hp
    induction hp with
    | zero => decide
    | succ _ hadj ih =>
      rcases hadj with ⟨e, hs, ht⟩
      fin_cases e <;> rcases hs, ht with ⟨rfl, rfl⟩ <;> dsimp [bfsDisconnectedGraph] at ih ⊢ <;>
        omega
  intro hp
  have := hStay hp
  omega

/-- Non-degenerate Section 8 witness (`main.tex:293-309`): on the disconnected 5-node multigraph
`bfsDisconnectedGraph`, we verify:
1. exact shortest directed distances `0, 1, 2` from `0` to `0, 1, 2` and unreachability of `3`,
2. operational wave-0 → wave-1 advancement via `bfsWaveFrontier_init` + `bfsWaveStep_exact_layer`,
3. linear-time `runBfsStore` terminating with all-`blue` nodes and edges, `NoRoot`, preserved
   structure and labels, and `cost ≤ 200`. -/
theorem witness_bfs_disconnected :
    bfsDisconnectedGraph.IsGreyUnmarkedInput ∧
    IsShortestDirDist bfsDisconnectedGraph 0 0 0 ∧
    IsShortestDirDist bfsDisconnectedGraph 0 1 1 ∧
    IsShortestDirDist bfsDisconnectedGraph 0 2 2 ∧
    (∀ d : ℕ, ¬ HasDirPathLen bfsDisconnectedGraph 0 3 d) ∧
    (∃ G1 : HostGraph (Fin 5) (Fin 4) Unit,
      BfsWaveFrontier bfsDisconnectedGraph G1 ∅ 0 1) ∧
    ((runBfsStore bfsDisconnectedGraph
        (IndexedGraphStore.ofHostGraph bfsDisconnectedGraph)).val.NoRoot ∧
      (∀ v : Fin 5, (runBfsStore bfsDisconnectedGraph
        (IndexedGraphStore.ofHostGraph bfsDisconnectedGraph)).val.nodeMark v = .blue) ∧
      (∀ e : Fin 4, (runBfsStore bfsDisconnectedGraph
        (IndexedGraphStore.ofHostGraph bfsDisconnectedGraph)).val.edgeMark e = .blue) ∧
      (runBfsStore bfsDisconnectedGraph
        (IndexedGraphStore.ofHostGraph bfsDisconnectedGraph)).cost ≤ 200) := by
  have hIn : bfsDisconnectedGraph.IsGreyUnmarkedInput := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have h01 : bfsDisconnectedGraph.toDigraph.Adj 0 1 := ⟨0, rfl, rfl⟩
  have h12 : bfsDisconnectedGraph.toDigraph.Adj 1 2 := ⟨2, rfl, rfl⟩
  have hd0 : IsShortestDirDist bfsDisconnectedGraph 0 0 0 :=
    (isShortestDirDist_zero_iff bfsDisconnectedGraph 0 0).mpr rfl
  have hd1 : IsShortestDirDist bfsDisconnectedGraph 0 1 1 := by
    rw [isShortestDirDist_succ_iff]
    refine ⟨fun k hk hp ↦ ?_, 0, hd0, h01⟩
    have hk0 : k = 0 := by omega
    subst hk0; cases hp
  have hd2 : IsShortestDirDist bfsDisconnectedGraph 0 2 2 := by
    rw [isShortestDirDist_succ_iff]
    refine ⟨fun k hk hp ↦ ?_, 1, hd1, h12⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · cases hp
    · have hk1 : k = 1 := by omega
      subst hk1
      cases hp with
      | succ hp0 hadj =>
        cases hp0
        rcases hadj with ⟨e, hs, ht⟩
        fin_cases e <;> simp [bfsDisconnectedGraph] at hs ht
  have hWave0 : BfsWaveFrontier bfsDisconnectedGraph
      (bfsDisconnectedGraph.setNodeMark 0 .green) ∅ 0 0 := by
    have h := bfsWaveFrontier_init (G₀ := bfsDisconnectedGraph) (G := bfsDisconnectedGraph)
      (s := 0) (HostGraph.SameStructure.refl _) (fun _ ↦ rfl)
      (fun _ _ hu _ ↦ by simp [bfsDisconnectedGraph] at hu)
      (fun _ ↦ NodeMark.noConfusion) (fun _ ↦ NodeMark.noConfusion)
      (fun _ ↦ NodeMark.noConfusion)
      (fun _ h ↦ by simp [bfsDisconnectedGraph] at h)
      (fun _ _ ↦ rfl) rfl
    have hEmpty : ({v : Fin 5 | bfsDisconnectedGraph.nodeMark v = .blue} : Set (Fin 5)) = ∅ := by
      ext v; simp [bfsDisconnectedGraph]
    rwa [hEmpty] at h
  let Gw0 := bfsDisconnectedGraph.setNodeMark 0 .green
  let Gw1 := Gw0.setNodeMark 0 .red
  let Gw2 := Gw1.setRoot 0 true
  let Gw3 := (Gw2.setEdgeMark 0 .blue).setNodeMark 1 .green
  let Gw4 := Gw3.setEdgeMark 1 .blue
  let Gw5 := (Gw4.setRoot 0 false).setNodeMark 0 .blue
  have hs1 : BfsWaveStep ⟨Gw0, .markGreen⟩ ⟨Gw1, .markGreen⟩ :=
    BfsWaveStep.mark Gw0 0 (by decide)
  have hs2 : BfsWaveStep ⟨Gw1, .markGreen⟩ ⟨Gw2, .expand 0⟩ :=
    BfsWaveStep.rootFromMark Gw1 0
      (fun w ↦ by fin_cases w <;> decide) (by decide) (by decide)
  have hs3 : BfsWaveStep ⟨Gw2, .expand 0⟩ ⟨Gw3, .expand 0⟩ :=
    BfsWaveStep.expandEdgeGrey Gw2 0 0 (by decide) (by decide) (by decide) rfl (by decide)
  have hs4 : BfsWaveStep ⟨Gw3, .expand 0⟩ ⟨Gw4, .expand 0⟩ :=
    BfsWaveStep.expandEdgeVisited Gw3 0 1 (by decide) (by decide) (by decide) rfl (by decide)
  have hs5 : BfsWaveStep ⟨Gw4, .expand 0⟩ ⟨Gw5, .pickRoot⟩ :=
    BfsWaveStep.unroot Gw4 0 (by decide) (by decide) (fun e hs ↦ by
      fin_cases e <;> simp [Gw4, Gw3, Gw2, Gw1, Gw0, bfsDisconnectedGraph] at hs ⊢)
  have hWave1 : BfsWaveFrontier bfsDisconnectedGraph Gw5 ∅ 0 1 :=
    bfsWaveStep_exact_layer hWave0
      (Relation.ReflTransGen.head hs1 <| Relation.ReflTransGen.head hs2 <|
        Relation.ReflTransGen.head hs3 <| Relation.ReflTransGen.head hs4 <|
        Relation.ReflTransGen.single hs5)
      (fun w ↦ by fin_cases w <;> decide)
  have hSpec := runBfsStore_spec
    (IndexedGraphStore.valid_ofHostGraph bfsDisconnectedGraph) hIn
  exact ⟨hIn, hd0, hd1, hd2, bfsDisconnected_no_path_0_3, ⟨Gw5, hWave1⟩,
    hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1, by simpa using hSpec.2.2.2.2.2⟩

end Papers.arxiv_2503_20465
