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

public import Papers.arxiv_2502_16506.ShareDP

/-!
# Concrete Witnesses and Non-Vacuity Examples for `ShareDP`

This module provides non-degenerate intended-domain witnesses demonstrating that every core
definition and headline theorem in `Papers.arxiv_2502_16506` is jointly satisfiable on genuine
multi-query directed graphs (not degenerate `0`, `∅`, or `Subsingleton` instances):

* `demoGraph` on `Fin 8` (modeling vertices `{a, b, c, d, e, f, g, h}` from Section 4,
  `main.tex:294, 312`) with a 3-query batch `demoQueries : Fin 3 → BatchQuery (Fin 8)`:
  * `q₀ = (0, 7)` (`a → h`), which includes the Suurballe edge-reversal trap `0 → 4 → 3 → 7`
    together with `(0, 3)` and `(4, 7)`, admitting `2` internally disjoint paths and a size-`2`
    vertex cut `{3, 4}`.
  * `q₁ = (1, 5)` (`b → f`), sharing intermediate vertex `4` (`e`) with `q₀`, admitting `2`
    internally disjoint paths and a size-`2` vertex cut `{4, 6}`.
  * `q₂ = (2, 5)` (`c → f`), sharing edge `(6, 5)` with `q₁`, admitting at most `1` path due to
    the size-`1` vertex cut `{6}`.
* `demoTrapFlow` and `demoCollapsedAugPath`: explicit verification of edge-reversal augmentation
  in both `collapsedSplitDigraph` and `fullSplitDigraph`, followed by `extractPathsOfList`.
* `shareDP_demo_spec` and `demo_validMergedState_nonvacuous`: concrete batch execution and exact
  cardinality verification (`(2, 2, 1)`) for `k = 2`.
* `cycleGraph` on `Fin 7`: explicit witness showing that split-graph augmentation can create a
  disconnected directed 3-cycle (`1 → 2 → 3 → 1`) while preserving `IsUnitVertexFlow` and clean
  path extraction via `extractPathsOfList`.
-/

public section

namespace Papers.arxiv_2502_16506

open Cslib.Algorithms.Lean.MaxFlow

section DemoInstance

/-- Concrete 8-vertex directed graph modeling `{a, b, c, d, e, f, g, h}` (`0..7`), combining the
Suurballe trap `a → e → d → h` (`0 → 4 → 3 → 7`) with multi-query paths for `(b, f)` and `(c, f)`.
-/
@[expose] def demoEdges : List (Fin 8 × Fin 8) :=
  [(0, 4), (4, 3), (3, 7), (0, 3), (4, 7),
   (1, 4), (4, 5), (1, 6), (6, 5),
   (2, 6)]

/-- Directed graph carrier for `demoEdges`. -/
@[expose] def demoGraph : Digraph (Fin 8) where
  Adj u v := (u, v) ∈ demoEdges

instance instDecidableRelDemoGraph : DecidableRel demoGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ demoEdges))

/-- Concrete 3-query batch on `demoGraph`:
`q₀ = (0, 7)`, `q₁ = (1, 5)`, and `q₂ = (2, 5)`. -/
@[expose] def demoQueries : Fin 3 → BatchQuery (Fin 8)
  | ⟨0, _⟩ => ⟨0, 7⟩
  | ⟨1, _⟩ => ⟨1, 5⟩
  | ⟨2, _⟩ => ⟨2, 5⟩

/-- Every query in `demoQueries` has distinct source and target. -/
theorem demoQueries_src_ne_tgt : ∀ q : Fin 3, (demoQueries q).src ≠ (demoQueries q).tgt := by
  decide

/-- The single trap path `0 → 4 → 3 → 7` (`a → e → d → h`) as a unit vertex flow. -/
@[expose] def demoTrapFlow : Finset (Fin 8 × Fin 8) :=
  {(0, 4), (4, 3), (3, 7)}

/-- `demoTrapFlow` is a valid unit vertex flow of value `1` with `$P$-inner` vertices `{3, 4}`. -/
theorem demoTrapFlow_spec :
    IsUnitVertexFlow demoGraph 0 7 demoTrapFlow ∧
    flowValue 0 demoTrapFlow = 1 ∧
    innerVerts 0 7 demoTrapFlow = {3, 4} := by
  refine ⟨?_, by decide, by decide⟩
  refine
    { mem_adj := by decide
      no_antiparallel := by decide
      no_in_src := by decide
      no_out_tgt := by decide
      conserve := by decide
      unit_cap := by decide }

/-- Augmenting path in the paper's collapsed split-graph `collapsedSplitDigraph` reversing `(4, 3)`
(`main.tex:294, 312`). -/
@[expose] def demoCollapsedAugPath : List (SplitVertex (Fin 8)) :=
  [.outV 0, .inV 3, .outV 4, .outV 7]

/-- Augmenting path in `fullSplitDigraph` corresponding to `demoCollapsedAugPath`. -/
@[expose] def demoFullAugPath : List (SplitVertex (Fin 8)) :=
  [.outV 0, .inV 3, .outV 4, .inV 7]

/-- `demoCollapsedAugPath` is a valid simple augmenting path in `collapsedSplitDigraph`, and
`demoFullAugPath` is its counterpart in `fullSplitDigraph`. -/
theorem demoAugPaths_isDipath :
    (collapsedSplitDigraph demoGraph 0 7 demoTrapFlow).IsDipath
      (.outV 0) (enterNode 0 7 demoTrapFlow 7) demoCollapsedAugPath ∧
    (fullSplitDigraph demoGraph 0 7 demoTrapFlow).IsDipath
      (.outV 0) (.inV 7) demoFullAugPath := by
  have henter : enterNode 0 7 demoTrapFlow 7 = .outV 7 :=
    enterNode_of_not_mem (by decide)
  constructor
  · rw [henter]
    refine ⟨by simp [demoCollapsedAugPath], rfl, rfl, ?_⟩
    simp only [demoCollapsedAugPath, List.isChain_cons_cons, List.isChain_singleton, and_true,
      collapsedSplitDigraph_adj_outV_inV, collapsedSplitDigraph_adj_inV_outV,
      collapsedSplitDigraph_adj_outV_outV]
    decide
  · refine ⟨by simp [demoFullAugPath], rfl, rfl, ?_⟩
    simp only [demoFullAugPath, List.isChain_cons_cons, List.isChain_singleton, and_true,
      fullSplitDigraph_adj_outV_inV, fullSplitDigraph_adj_inV_outV]
    decide

/-- Augmenting `demoTrapFlow` along `demoFullAugPath` cancels `(4, 3)` and produces a flow of
value `2` from which `extractPathsOfList` recovers `[[0, 3, 7], [0, 4, 7]]`. -/
theorem demoTrapFlow_augment_and_extract :
    let F₂ := augmentEdges demoTrapFlow demoFullAugPath
    IsUnitVertexFlow demoGraph 0 7 F₂ ∧
    flowValue 0 F₂ = 2 ∧
    (4, 3) ∉ F₂ ∧
    extractPathsOfList (List.finRange 8) F₂ 0 7 = [[0, 3, 7], [0, 4, 7]] := by
  have hflow := demoTrapFlow_spec.1
  have hdip := demoAugPaths_isDipath.2
  obtain ⟨hF2, hval⟩ := augmentEdges_isUnitVertexFlow_and_value hflow hdip
  refine ⟨hF2, by rw [hval, demoTrapFlow_spec.2.1], by decide, by decide⟩

/-- Explicit vertex-cut and path witnesses establishing exact maximum disjoint-path counts
`(2, 2, 1)` on `demoGraph` for `demoQueries`. -/
theorem demoQueries_exact_counts :
    (HasKDisjointPaths demoGraph 0 7 2 ∧ ¬ HasKDisjointPaths demoGraph 0 7 3) ∧
    (HasKDisjointPaths demoGraph 1 5 2 ∧ ¬ HasKDisjointPaths demoGraph 1 5 3) ∧
    (HasKDisjointPaths demoGraph 2 5 1 ∧ ¬ HasKDisjointPaths demoGraph 2 5 2) := by
  have hcut0 : demoGraph.IsVertexCut 0 7 ({3, 4} : Finset (Fin 8)) := by
    refine ⟨by decide, by decide, fun p hp => ?_⟩
    rcases p with _ | ⟨a, rest⟩
    · have hh := hp.2.1; simp at hh
    · have ha : a = 0 := Option.some.inj hp.2.1
      subst ha
      rcases rest with _ | ⟨b, rest'⟩
      · have h7 := hp.2.2.1; simp at h7
      · have hab : demoGraph.Adj 0 b := (List.isChain_cons_cons.mp hp.2.2.2).1
        have hb : b = 3 ∨ b = 4 :=
          (show ∀ x : Fin 8, demoGraph.Adj 0 x → x = 3 ∨ x = 4 by decide) b hab
        exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self,
          by rcases hb with rfl | rfl <;> decide⟩
  have hcut1 : demoGraph.IsVertexCut 1 5 ({4, 6} : Finset (Fin 8)) := by
    refine ⟨by decide, by decide, fun p hp => ?_⟩
    rcases p with _ | ⟨a, rest⟩
    · have hh := hp.2.1; simp at hh
    · have ha : a = 1 := Option.some.inj hp.2.1
      subst ha
      rcases rest with _ | ⟨b, rest'⟩
      · have h5 := hp.2.2.1; simp at h5
      · have hab : demoGraph.Adj 1 b := (List.isChain_cons_cons.mp hp.2.2.2).1
        have hb : b = 4 ∨ b = 6 :=
          (show ∀ x : Fin 8, demoGraph.Adj 1 x → x = 4 ∨ x = 6 by decide) b hab
        exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self,
          by rcases hb with rfl | rfl <;> decide⟩
  have hcut2 : demoGraph.IsVertexCut 2 5 ({6} : Finset (Fin 8)) := by
    refine ⟨by decide, by decide, fun p hp => ?_⟩
    rcases p with _ | ⟨a, rest⟩
    · have hh := hp.2.1; simp at hh
    · have ha : a = 2 := Option.some.inj hp.2.1
      subst ha
      rcases rest with _ | ⟨b, rest'⟩
      · have h5 := hp.2.2.1; simp at h5
      · have hab : demoGraph.Adj 2 b := (List.isChain_cons_cons.mp hp.2.2.2).1
        have hb : b = 6 :=
          (show ∀ x : Fin 8, demoGraph.Adj 2 x → x = 6 by decide) b hab
        subst hb
        exact ⟨6, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
  have hhas0 : HasKDisjointPaths demoGraph 0 7 2 := by
    let ps : Fin 2 → List (Fin 8) := fun i => if i.1 = 0 then [0, 3, 7] else [0, 4, 7]
    refine ⟨ps, ?_, ?_, ?_⟩
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ps] at hij
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ps] at hij
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
    · intro i
      match i with
      | ⟨0, _⟩ =>
        refine ⟨by simp [ps], rfl, rfl, ?_⟩
        simp only [ps, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide
      | ⟨1, _⟩ =>
        refine ⟨by simp [ps], rfl, rfl, ?_⟩
        simp only [ps, Nat.one_ne_zero, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton,
          and_true]
        decide
    · intro i j hij v hv1 hv2
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ =>
        exact (show ∀ x : Fin 8, x ∈ [0, 3, 7] → x ∈ [0, 4, 7] → x = 0 ∨ x = 7 by decide)
          v hv1 hv2
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exact (show ∀ x : Fin 8, x ∈ [0, 4, 7] → x ∈ [0, 3, 7] → x = 0 ∨ x = 7 by decide)
          v hv1 hv2
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  have hhas1 : HasKDisjointPaths demoGraph 1 5 2 := by
    let ps : Fin 2 → List (Fin 8) := fun i => if i.1 = 0 then [1, 4, 5] else [1, 6, 5]
    refine ⟨ps, ?_, ?_, ?_⟩
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ps] at hij
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ps] at hij
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
    · intro i
      match i with
      | ⟨0, _⟩ =>
        refine ⟨by simp [ps], rfl, rfl, ?_⟩
        simp only [ps, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide
      | ⟨1, _⟩ =>
        refine ⟨by simp [ps], rfl, rfl, ?_⟩
        simp only [ps, Nat.one_ne_zero, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton,
          and_true]
        decide
    · intro i j hij v hv1 hv2
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ =>
        exact (show ∀ x : Fin 8, x ∈ [1, 4, 5] → x ∈ [1, 6, 5] → x = 1 ∨ x = 5 by decide)
          v hv1 hv2
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exact (show ∀ x : Fin 8, x ∈ [1, 6, 5] → x ∈ [1, 4, 5] → x = 1 ∨ x = 5 by decide)
          v hv1 hv2
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  have hhas2 : HasKDisjointPaths demoGraph 2 5 1 := by
    refine ⟨fun _ => [2, 6, 5], ?_, ?_, ?_⟩
    · intro i j _
      exact Subsingleton.elim i j
    · intro _
      refine ⟨by simp, rfl, rfl, ?_⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      decide
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  refine ⟨⟨hhas0, fun h => ?_⟩, ⟨hhas1, fun h => ?_⟩, ⟨hhas2, fun h => ?_⟩⟩
  · have hle := (hasKDisjointPaths_iff_forall_isVertexCut (by decide) (by decide) 3).mp h
      {3, 4} hcut0
    have hcard : ({3, 4} : Finset (Fin 8)).card = 2 := by decide
    omega
  · have hle := (hasKDisjointPaths_iff_forall_isVertexCut (by decide) (by decide) 3).mp h
      {4, 6} hcut1
    have hcard : ({4, 6} : Finset (Fin 8)).card = 2 := by decide
    omega
  · have hle := (hasKDisjointPaths_iff_forall_isVertexCut (by decide) (by decide) 2).mp h
      {6} hcut2
    have hcard : ({6} : Finset (Fin 8)).card = 1 := by decide
    omega

/-- Non-vacuity and exact batch output lengths of `shareDP` on `demoGraph` for `k = 2`:
`q₀` returns `2` paths, `q₁` returns `2` paths, and `q₂` returns `1` path, satisfying
`IsBatchKDPResult`. -/
theorem shareDP_demo_spec :
    IsBatchKDPResult demoGraph 2 demoQueries (shareDP demoGraph demoQueries 2) ∧
    (shareDP demoGraph demoQueries 2 0).length = 2 ∧
    (shareDP demoGraph demoQueries 2 1).length = 2 ∧
    (shareDP demoGraph demoQueries 2 2).length = 1 := by
  have hres := shareDP_satisfies_batchKDP (G := demoGraph) demoQueries_src_ne_tgt 2
  refine ⟨hres, ?_, ?_, ?_⟩
  · exact (shareDP_length_eq_iff (G := demoGraph) demoQueries_src_ne_tgt 2 0).mpr
      demoQueries_exact_counts.1.1
  · exact (shareDP_length_eq_iff (G := demoGraph) demoQueries_src_ne_tgt 2 1).mpr
      demoQueries_exact_counts.2.1.1
  · obtain ⟨_, hle2, hiff2⟩ := hres 2
    have hge1 : 1 ≤ (shareDP demoGraph demoQueries 2 2).length :=
      (hiff2 1 (by omega)).mpr demoQueries_exact_counts.2.2.1
    have hlt2 : ¬ 2 ≤ (shareDP demoGraph demoQueries 2 2).length := fun hge2 =>
      demoQueries_exact_counts.2.2.2 ((hiff2 2 le_rfl).mp hge2)
    omega

/-- Joint non-vacuity of `IsValidMergedState` on a non-trivial state containing active edges
across multiple queries simultaneously. -/
theorem demo_validMergedState_nonvacuous :
    ∃ st : MergedSplitState (Fin 8) (Fin 3),
      IsValidMergedState demoGraph demoQueries st ∧
      flowValue (demoQueries 0).src (queryEdges st 0) = 2 ∧
      flowValue (demoQueries 1).src (queryEdges st 1) = 2 ∧
      flowValue (demoQueries 2).src (queryEdges st 2) = 1 := by
  obtain ⟨hst, hspec⟩ := shareDPStateOfList_spec (G := demoGraph) demoQueries_src_ne_tgt
    (verts := List.finRange 8) (fun v => List.mem_finRange v) 2
  refine ⟨shareDPStateOfList (List.finRange 8) demoGraph demoQueries 2, hst, ?_, ?_, ?_⟩
  · obtain ⟨hle, hiff⟩ := hspec 0
    exact le_antisymm hle ((hiff 2 le_rfl).mpr demoQueries_exact_counts.1.1)
  · obtain ⟨hle, hiff⟩ := hspec 1
    exact le_antisymm hle ((hiff 2 le_rfl).mpr demoQueries_exact_counts.2.1.1)
  · obtain ⟨hle, hiff⟩ := hspec 2
    have hge1 := (hiff 1 (by omega)).mpr demoQueries_exact_counts.2.2.1
    have hlt2 : ¬ 2 ≤ flowValue (demoQueries 2).src
        (queryEdges (shareDPStateOfList (List.finRange 8) demoGraph demoQueries 2) 2) :=
      fun h => demoQueries_exact_counts.2.2.2 ((hiff 2 le_rfl).mp h)
    omega

end DemoInstance

section CycleWitness

/-- 7-vertex directed graph (`s = 0`, `t = 5`) illustrating that split-graph edge cancellation
can legitimately produce a disconnected directed 3-cycle `1 → 2 → 3 → 1` alongside two disjoint
`0`–`5` paths. -/
@[expose] def cycleEdges : List (Fin 7 × Fin 7) :=
  [(0, 6), (6, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 4), (3, 1), (6, 5)]

/-- Directed graph carrier for `cycleEdges`. -/
@[expose] def cycleGraph : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ cycleEdges

instance instDecidableRelCycleGraph : DecidableRel cycleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ cycleEdges))

/-- Initial 1-path flow `0 → 6 → 1 → 2 → 3 → 4 → 5` in `cycleGraph`. -/
@[expose] def cycleInitFlow : Finset (Fin 7 × Fin 7) :=
  {(0, 6), (6, 1), (1, 2), (2, 3), (3, 4), (4, 5)}

/-- Valid augmenting path `[outV 0, inV 4, outV 3, inV 1, outV 6, inV 5]` in `fullSplitDigraph`
whose edge cancellation creates the disconnected 3-cycle `1 → 2 → 3 → 1`. -/
@[expose] def cycleAugPath : List (SplitVertex (Fin 7)) :=
  [.outV 0, .inV 4, .outV 3, .inV 1, .outV 6, .inV 5]

/-- Augmenting `cycleInitFlow` along `cycleAugPath` produces a valid unit vertex flow containing
the 3-cycle `(1, 2), (2, 3), (3, 1)`, while `extractPathsOfList` ignores the cycle and extracts
the two simple disjoint paths `[[0, 4, 5], [0, 6, 5]]`. -/
theorem cycleWitness_augment_and_extract :
    let F₂ := augmentEdges cycleInitFlow cycleAugPath
    IsUnitVertexFlow cycleGraph 0 5 F₂ ∧
    (1, 2) ∈ F₂ ∧ (2, 3) ∈ F₂ ∧ (3, 1) ∈ F₂ ∧
    extractPathsOfList (List.finRange 7) F₂ 0 5 = [[0, 4, 5], [0, 6, 5]] := by
  have hflow : IsUnitVertexFlow cycleGraph 0 5 cycleInitFlow :=
    { mem_adj := by decide
      no_antiparallel := by decide
      no_in_src := by decide
      no_out_tgt := by decide
      conserve := by decide
      unit_cap := by decide }
  have hdip : (fullSplitDigraph cycleGraph 0 5 cycleInitFlow).IsDipath
      (.outV 0) (.inV 5) cycleAugPath := by
    refine ⟨by simp [cycleAugPath], rfl, rfl, ?_⟩
    simp only [cycleAugPath, List.isChain_cons_cons, List.isChain_singleton, and_true,
      fullSplitDigraph_adj_outV_inV, fullSplitDigraph_adj_inV_outV]
    decide
  obtain ⟨hF2, _⟩ := augmentEdges_isUnitVertexFlow_and_value hflow hdip
  refine ⟨hF2, by decide, by decide, by decide, by decide⟩

end CycleWitness

end Papers.arxiv_2502_16506
