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

public import Papers.arxiv_2503_20465.CompilerStore
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded-Degree and Disconnected-Graph Complexity Analysis (`is-connected` and `is-discrete`)

Formalizes Sections 2, 4, and 5 of Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, `main.tex:83-104,
143-157`):

1. **Section 2 (`is-connected` & Star-Graph Quadratic Lower Bound, `main.tex:83-103`)**:
   - Nondeterministic GP 2 semantics and correctness of `is-connected`: fails iff the input
     host graph is disconnected (`¬ G.toSimpleGraph.Preconnected`).
   - Concrete execution on the `k`-edge star graph `starGraph k` under the 2020 compiler's
     mark-agnostic edge lists, proving that the worst-case total number of `forward` matching
     attempts equals `2 * k + ∑ i ∈ Finset.Icc 1 k, i = k * (k + 5) / 2` (`= 52` for `k = 8`,
     matching `main.tex:93, 103`), which is strictly superlinear (`Θ(|E|²)`).
2. **Sections 4 & 5 (`is-discrete` Correctness & `O(n²)` vs. `O(n)` Separation,
   `main.tex:143-157`)**:
   - Nondeterministic GP 2 semantics and correctness of `is-discrete`: fails iff the input host
     graph is discrete (`IsEmpty E`).
   - Under the 2020 compiler's single global node list, `is-discrete` on an `n`-node discrete
     graph incurs `(∑ i ∈ Finset.Icc 1 n, i) + n = n * (n + 3) / 2` `mark` matching attempts
     (`Θ(n²)`).
   - Under the enhanced `IndexedGraphStore`, `runIsDiscreteStore` solves `is-discrete` in at
     most `22 * |V| + 2` primitive store operations (`O(|V|)`).

## Main definitions

- `starGraph`: the `k`-edge star host graph with central vertex `0` and leaves `1, ..., k`.
- `starForwardAttempts`: exact sum of `LegacyGraphStore.incidentEdgeScanCost` along the
  worst-case `is-connected` DFS trace on `starGraph k`.
- `IsConnectedDfsStep`, `IsConnectedExec`: nondeterministic operational semantics of
  `is-connected`.
- `IsDiscreteLoopStep`, `IsDiscreteExec`, `runIsDiscreteStore`: nondeterministic semantics and
  `IndexedGraphStore`-backed linear-time evaluator of `is-discrete`.

## Main results

- `starForwardAttempts_eq`: `starForwardAttempts k hk = 2 * k + ∑ i ∈ Finset.Icc 1 k, i`.
- `starForwardAttempts_superlinear`: `∀ C, ∃ k ≥ 1, C * k < starForwardAttempts k hk`.
- `isConnectedExec_correct`: soundness, completeness, and structural preservation of
  `is-connected`.
- `isDiscreteExec_correct`: soundness, completeness, and structural preservation of `is-discrete`.
- `isDiscreteLegacyAttempts_eq` & `isDiscreteLegacyAttempts_superlinear`: `Θ(n²)` lower bound
  under the 2020 compiler.
- `runIsDiscreteStore_spec`: correctness and `≤ 22 * |V| + 2` linear-time bound under the
  enhanced compiler.
-/

public section

namespace Papers.arxiv_2503_20465

/-! ### Section 2: `starGraph` and 2020-Compiler Quadratic Lower Bound (`main.tex:83-103`) -/

/-- The `k`-edge star host graph on `Fin (k + 1)` with central node `0` and leaves
`e.succ` (`e : Fin k`), all nodes grey and non-rooted, and all edges unmarked
(`main.tex:93`). -/
@[expose]
def starGraph (k : ℕ) : HostGraph (Fin (k + 1)) (Fin k) Unit where
  src e := e.succ
  tgt _ := 0
  nodeMark _ := .grey
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark _ := .unmarked

/-- `starGraph k` satisfies the standard grey/unmarked input precondition. -/
theorem starGraph_isGreyUnmarkedInput (k : ℕ) : (starGraph k).IsGreyUnmarkedInput :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩

/-- `starGraph k` is connected (preconnected) for every `k`. -/
theorem starGraph_preconnected (k : ℕ) : (starGraph k).toSimpleGraph.Preconnected := by
  intro u v
  have h0 : ∀ w : Fin (k + 1), (starGraph k).toSimpleGraph.Reachable w 0 := by
    intro w
    refine Fin.cases (SimpleGraph.Reachable.refl 0) ?_ w
    intro i
    apply SimpleGraph.Adj.reachable
    exact ⟨Fin.succ_ne_zero i, i, Or.inl ⟨rfl, rfl⟩⟩
  exact (h0 u).trans (h0 v).symm

/-- Predicate tested by the `forward` rule of `is-connected` when scanning an edge `e` incident to
root `u`: `e` must be unmarked and its opposite endpoint must be marked `grey`
(`main.tex:89, 93, 103`). -/
@[expose]
def forwardEdgeMatch {V E NL : Type*} [DecidableEq V] (G : HostGraph V E NL) (u : V) (e : E) :
    Bool :=
  decide (G.edgeMark e = .unmarked ∧ G.nodeMark (G.otherEnd u e) = .grey)

/-- The 2020-compiler `LegacyGraphStore` on `starGraph k` with central edge list `[0, 1, ..., k-1]`
(worst-case visitation order in `main.tex:93, 103`). -/
@[expose]
def starLegacyStore {k : ℕ} (G : HostGraph (Fin (k + 1)) (Fin k) Unit) :
    LegacyGraphStore G where
  allNodes := List.finRange (k + 1)
  incidentList v := Fin.cases (List.finRange k) (fun i ↦ [i]) v

/-- `starLegacyStore` satisfies `LegacyGraphStore.Valid` for any graph sharing the structure of
`starGraph k`. -/
theorem starLegacyStore_valid {k : ℕ} {G : HostGraph (Fin (k + 1)) (Fin k) Unit}
    (hStruct : (starGraph k).SameStructure G) : (starLegacyStore G).Valid where
  allNodes_nodup := List.nodup_finRange (k + 1)
  mem_allNodes v := List.mem_finRange v
  incidentList_nodup v := by
    refine Fin.cases ?_ (fun i ↦ ?_) v
    · exact List.nodup_finRange k
    · exact List.nodup_singleton i
  mem_incidentList v e := by
    refine Fin.cases ?_ (fun i ↦ ?_) v
    · simp only [starLegacyStore, Fin.cases_zero, List.mem_finRange, true_iff,
        HostGraph.isIncident_iff, ← hStruct.2, starGraph]
      exact Or.inr trivial
    · simp only [starLegacyStore, Fin.cases_succ, List.mem_singleton, HostGraph.isIncident_iff,
        ← hStruct.1, ← hStruct.2, starGraph]
      constructor
      · rintro rfl
        exact Or.inl rfl
      · rintro (h | h)
        · exact Fin.succ_injective k h
        · exact absurd h.symm (Fin.succ_ne_zero i)

/-- Host graph at stage `j` (`1 ≤ j ≤ k`) of the `is-connected` DFS on `starGraph k` when the root
is back at the central vertex `0`: edge `0` is dashed (tree edge from initial leaf `1`), leaves
`1, ..., j - 1` have been visited and unmarked, and leaves `j, ..., k - 1` remain grey. -/
@[expose]
def starCenterGraph (k j : ℕ) : HostGraph (Fin (k + 1)) (Fin k) Unit where
  src e := e.succ
  tgt _ := 0
  nodeMark v :=
    Fin.cases .blue (fun i ↦
      if i.val = 0 then .blue else if i.val < j then .unmarked else .grey) v
  isRoot v := decide (v = 0)
  nodeLabel _ := ()
  edgeMark e := if e.val = 0 then .dashed else .unmarked

/-- Host graph at leaf `j` (`1 ≤ j < k`) right after `forward` moves from center `0` to leaf `j`
(where `forward` next tries the single dashed edge `e_j` and fails). -/
@[expose]
def starLeafGraph (k j : ℕ) : HostGraph (Fin (k + 1)) (Fin k) Unit where
  src e := e.succ
  tgt _ := 0
  nodeMark v :=
    Fin.cases .blue (fun i ↦
      if i.val = 0 ∨ i.val = j then .blue else if i.val < j then .unmarked else .grey) v
  isRoot v := decide (v.val = j + 1)
  nodeLabel _ := ()
  edgeMark e := if e.val = 0 ∨ e.val = j then .dashed else .unmarked

/-- Host graph right after `init` roots the initial leaf `0.succ` (before the first `forward` to
center `0`). -/
@[expose]
def starInitLeafGraph (k : ℕ) (hk : 1 ≤ k) : HostGraph (Fin (k + 1)) (Fin k) Unit :=
  ((starGraph k).setNodeMark (⟨0, hk⟩ : Fin k).succ .blue).setRoot (⟨0, hk⟩ : Fin k).succ true

/-- Host graph after `back` returns from center `0` to the initial leaf `0.succ` (center `0` is
now unmarked; the final `forward` at `0.succ` fails). -/
@[expose]
def starFinalLeafGraph (k : ℕ) : HostGraph (Fin (k + 1)) (Fin k) Unit where
  src e := e.succ
  tgt _ := 0
  nodeMark v := Fin.cases .unmarked (fun i ↦ if i.val = 0 then .blue else .unmarked) v
  isRoot v := decide (v.val = 1)
  nodeLabel _ := ()
  edgeMark _ := .unmarked

private theorem list_finRange_split {k j : ℕ} (hj : j < k) :
    List.finRange k =
      (List.finRange j).map (Fin.castLE (Nat.le_of_lt hj)) ++
        ⟨j, hj⟩ :: ((List.finRange (k - (j + 1))).map fun i ↦
          ⟨j + 1 + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [List.length_finRange]
    omega
  · intro n hn₁ hn₂
    rw [List.getElem_finRange]
    by_cases hlt : n < j
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_cons]
      split_ifs with h0
      · ext
        simp
        omega
      · simp only [List.getElem_map, List.getElem_finRange]
        ext
        simp
        omega

/-- At center `0` in `starCenterGraph k j` (`1 ≤ j < k`), the 2020 compiler performs exact `j + 1`
matching attempts for `forward` (`main.tex:93, 103`). -/
theorem starCenterGraph_scanCost_lt {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    (starLegacyStore (starCenterGraph k j)).incidentEdgeScanCost 0
        (forwardEdgeMatch (starCenterGraph k j) 0) = j + 1 := by
  rw [LegacyGraphStore.incidentEdgeScanCost_eq_listScanAttempts]
  dsimp only [starLegacyStore]
  simp only [Fin.cases_zero]
  rw [list_finRange_split hjk]
  rw [listScanAttempts_append_cons_of_prefix_false]
  · simp
  · intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    unfold forwardEdgeMatch
    have hne : (starCenterGraph k j).src (Fin.castLE (Nat.le_of_lt hjk) i) ≠ 0 :=
      Fin.succ_ne_zero (Fin.castLE (Nat.le_of_lt hjk) i)
    rw [(starCenterGraph k j).otherEnd_of_ne_src hne]
    dsimp only [starCenterGraph]
    simp only [Fin.cases_succ, Fin.val_castLE]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp [hi0, i.isLt]
  · unfold forwardEdgeMatch
    have hne : (starCenterGraph k j).src ⟨j, hjk⟩ ≠ 0 :=
      Fin.succ_ne_zero (⟨j, hjk⟩ : Fin k)
    rw [(starCenterGraph k j).otherEnd_of_ne_src hne]
    dsimp only [starCenterGraph]
    have hj0 : j ≠ 0 := by omega
    simp [hj0]

/-- At center `0` in `starCenterGraph k k`, all `k` incident edges fail `forward`, so
the 2020 compiler performs exact `k` matching attempts (`main.tex:103`). -/
theorem starCenterGraph_scanCost_eq (k : ℕ) :
    (starLegacyStore (starCenterGraph k k)).incidentEdgeScanCost 0
        (forwardEdgeMatch (starCenterGraph k k) 0) = k := by
  rw [LegacyGraphStore.incidentEdgeScanCost_eq_listScanAttempts]
  dsimp only [starLegacyStore]
  simp only [Fin.cases_zero]
  rw [listScanAttempts_eq_length_of_forall_false]
  · simp
  · intro e _
    unfold forwardEdgeMatch
    have hne : (starCenterGraph k k).src e ≠ 0 := Fin.succ_ne_zero _
    rw [(starCenterGraph k k).otherEnd_of_ne_src hne]
    dsimp only [starCenterGraph]
    simp only [Fin.cases_succ]
    by_cases he0 : e.val = 0
    · simp [he0]
    · simp [he0, e.isLt]

/-- At any leaf `j` (`j < k`) in `starLeafGraph k j`, `forward` scans the single incident edge
and fails in exact `1` attempt. -/
theorem starLeafGraph_scanCost {k j : ℕ} (hjk : j < k) :
    (starLegacyStore (starLeafGraph k j)).incidentEdgeScanCost (⟨j, hjk⟩ : Fin k).succ
        (forwardEdgeMatch (starLeafGraph k j) (⟨j, hjk⟩ : Fin k).succ) = 1 := by
  rw [LegacyGraphStore.incidentEdgeScanCost_eq_listScanAttempts]
  simpa [starLegacyStore] using listScanAttempts_singleton _ _

/-- Initial `forward` from leaf `0.succ` to center `0` takes exact `1` attempt. -/
theorem starInitLeafGraph_scanCost {k : ℕ} (hk : 1 ≤ k) :
    (starLegacyStore (starInitLeafGraph k hk)).incidentEdgeScanCost (⟨0, hk⟩ : Fin k).succ
        (forwardEdgeMatch (starInitLeafGraph k hk) (⟨0, hk⟩ : Fin k).succ) = 1 := by
  rw [LegacyGraphStore.incidentEdgeScanCost_eq_listScanAttempts]
  simpa [starLegacyStore] using listScanAttempts_singleton _ _

/-- Final failed `forward` at leaf `0.succ` takes exact `1` attempt. -/
theorem starFinalLeafGraph_scanCost {k : ℕ} (hk : 1 ≤ k) :
    (starLegacyStore (starFinalLeafGraph k)).incidentEdgeScanCost (⟨0, hk⟩ : Fin k).succ
        (forwardEdgeMatch (starFinalLeafGraph k) (⟨0, hk⟩ : Fin k).succ) = 1 := by
  rw [LegacyGraphStore.incidentEdgeScanCost_eq_listScanAttempts]
  simpa [starLegacyStore] using listScanAttempts_singleton _ _

/-- Exact total number of `forward` matching attempts performed by the 2020 compiler during the
worst-case `is-connected` execution on `starGraph k` (`k ≥ 1`, `main.tex:93, 103`): initial
forward from `l_0`, each pair of center-forward + failed leaf-forward for `j = 1 .. k - 1`,
final failed center-forward, and final failed `l_0`-forward. -/
@[expose]
def starForwardAttempts (k : ℕ) (hk : 1 ≤ k) : ℕ :=
  (starLegacyStore (starInitLeafGraph k hk)).incidentEdgeScanCost (⟨0, hk⟩ : Fin k).succ
      (forwardEdgeMatch (starInitLeafGraph k hk) (⟨0, hk⟩ : Fin k).succ) +
  (∑ j ∈ Finset.Ico 1 k,
      ((starLegacyStore (starCenterGraph k j)).incidentEdgeScanCost 0
          (forwardEdgeMatch (starCenterGraph k j) 0) +
      (if h : j < k then
        (starLegacyStore (starLeafGraph k j)).incidentEdgeScanCost (⟨j, h⟩ : Fin k).succ
          (forwardEdgeMatch (starLeafGraph k j) (⟨j, h⟩ : Fin k).succ)
      else 0))) +
  (starLegacyStore (starCenterGraph k k)).incidentEdgeScanCost 0
      (forwardEdgeMatch (starCenterGraph k k) 0) +
  (starLegacyStore (starFinalLeafGraph k)).incidentEdgeScanCost (⟨0, hk⟩ : Fin k).succ
      (forwardEdgeMatch (starFinalLeafGraph k) (⟨0, hk⟩ : Fin k).succ)

/-- Exact formula from `main.tex:103`: the worst-case number of `forward` matching attempts on a
`k`-edge star graph under the 2020 compiler is `2 * k + ∑ i ∈ Finset.Icc 1 k, i`. -/
theorem starForwardAttempts_eq {k : ℕ} (hk : 1 ≤ k) :
    starForwardAttempts k hk = 2 * k + ∑ i ∈ Finset.Icc 1 k, i := by
  unfold starForwardAttempts
  rw [starInitLeafGraph_scanCost hk, starCenterGraph_scanCost_eq k, starFinalLeafGraph_scanCost hk]
  have hsum :
      ∑ j ∈ Finset.Ico 1 k,
        ((starLegacyStore (starCenterGraph k j)).incidentEdgeScanCost 0
            (forwardEdgeMatch (starCenterGraph k j) 0) +
          if h : j < k then
            (starLegacyStore (starLeafGraph k j)).incidentEdgeScanCost (⟨j, h⟩ : Fin k).succ
              (forwardEdgeMatch (starLeafGraph k j) (⟨j, h⟩ : Fin k).succ)
          else 0) =
      ∑ j ∈ Finset.Ico 1 k, (j + 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    rw [starCenterGraph_scanCost_lt hj.1 hj.2, dite_eq_left_of_eq_true (eq_true hj.2),
      starLeafGraph_scanCost hj.2]
  rw [hsum]
  have hsplit : ∑ i ∈ Finset.Icc 1 k, i = (∑ i ∈ Finset.Ico 1 k, i) + k := by
    have : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [this, Finset.sum_insert (by simp)]
    omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  omega

private theorem two_mul_sum_Icc (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.mul_add, ih]
    ring

/-- Closed form: `2 * starForwardAttempts k hk = k * (k + 5)`. -/
theorem two_mul_starForwardAttempts {k : ℕ} (hk : 1 ≤ k) :
    2 * starForwardAttempts k hk = k * (k + 5) := by
  rw [starForwardAttempts_eq hk, Nat.mul_add, two_mul_sum_Icc]
  ring

/-- Concrete evaluation for the 8-edge star graph (`main.tex:93`): exact `52` attempts. -/
theorem starForwardAttempts_eight : starForwardAttempts 8 (by omega) = 52 := by
  have h := two_mul_starForwardAttempts (k := 8) (by omega)
  omega

/-- Superlinear (quadratic) growth of `starForwardAttempts` in `|E| = k` (`main.tex:103`): no
linear bound `C * k` holds for all star graphs. -/
theorem starForwardAttempts_superlinear (C : ℕ) :
    ∃ (k : ℕ) (hk : 1 ≤ k), C * k < starForwardAttempts k hk := by
  refine ⟨2 * C + 1, by omega, ?_⟩
  have h := two_mul_starForwardAttempts (k := 2 * C + 1) (by omega)
  nlinarith

/-! ### Section 2: Correctness of `is-connected` (`main.tex:87-89`) -/

/-- Nondeterministic DFS step relation of `is-connected` (`main.tex:89`):
- `forward`: from the unique `blue` root `r`, traverse an unmarked non-loop incident edge `e`
  to a `grey` neighbor `w`, dashing `e`, unrooting `r`, and marking/rooting `w` `blue`.
- `back`: when no `forward` applies at the `blue` root `r`, move the root back along an incident
  `dashed` edge `e` to a `blue` neighbor `p`, unmarking `r` and marking `e` `blue`. -/
inductive IsConnectedDfsStep {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    HostGraph V E NL → HostGraph V E NL → Prop
  | forward (G : HostGraph V E NL) (r : V) (e : E)
      (hRoot : G.isRoot r = true) (hMark : G.nodeMark r = .blue)
      (hEdge : G.edgeMark e = .unmarked)
      (hInc : G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming)
      (hGrey : G.nodeMark (G.otherEnd r e) = .grey) :
      IsConnectedDfsStep G
        ((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
          (G.otherEnd r e) .blue)
  | back (G : HostGraph V E NL) (r : V) (e : E)
      (hRoot : G.isRoot r = true) (hMark : G.nodeMark r = .blue)
      (hNoFwd : ∀ f : E, G.edgeMark f = .unmarked →
        G.edgeOrientation r f = some .outgoing ∨ G.edgeOrientation r f = some .incoming →
        G.nodeMark (G.otherEnd r f) ≠ .grey)
      (hEdge : G.edgeMark e = .dashed)
      (hInc : G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming)
      (hParent : G.nodeMark (G.otherEnd r e) = .blue) :
      IsConnectedDfsStep G
        ((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .unmarked).setRoot
          (G.otherEnd r e) true)

/-- Big-step nondeterministic execution of `is-connected` (`main.tex:87-89`): `init; DFS!; match`,
returning `none` (`fail`) iff a `grey` node remains after `DFS!`, and `some G'` otherwise. -/
inductive IsConnectedExec {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    HostGraph V E NL → Option (HostGraph V E NL) → Prop
  | empty (G : HostGraph V E NL) (hNoGrey : ∀ v : V, G.nodeMark v ≠ .grey) :
      IsConnectedExec G (some G)
  | runFail (G G₁ G₂ : HostGraph V E NL) (r₀ : V)
      (hGrey : G.nodeMark r₀ = .grey)
      (hInit : G₁ = (G.setRoot r₀ true).setNodeMark r₀ .blue)
      (hDfs : Relation.ReflTransGen IsConnectedDfsStep G₁ G₂)
      (hNorm : ∀ G₃, ¬ IsConnectedDfsStep G₂ G₃)
      (hRemGrey : ∃ v : V, G₂.nodeMark v = .grey) :
      IsConnectedExec G none
  | runSucceed (G G₁ G₂ : HostGraph V E NL) (r₀ : V)
      (hGrey : G.nodeMark r₀ = .grey)
      (hInit : G₁ = (G.setRoot r₀ true).setNodeMark r₀ .blue)
      (hDfs : Relation.ReflTransGen IsConnectedDfsStep G₁ G₂)
      (hNorm : ∀ G₃, ¬ IsConnectedDfsStep G₂ G₃)
      (hNoRemGrey : ∀ v : V, G₂.nodeMark v ≠ .grey) :
      IsConnectedExec G (some G₂)

private def isConnectedNodeRank : NodeMark → ℕ
  | .grey => 0
  | .blue => 1
  | _ => 2

private def isConnectedEdgeRank : EdgeMark → ℕ
  | .unmarked => 0
  | .dashed => 1
  | _ => 2

private def isConnectedPotential {V E NL : Type*} [Fintype V] [Fintype E]
    (G : HostGraph V E NL) : ℕ :=
  (∑ v : V, isConnectedNodeRank (G.nodeMark v)) + (∑ e : E, isConnectedEdgeRank (G.edgeMark e))

private theorem isConnectedPotential_le {V E NL : Type*} [Fintype V] [Fintype E]
    (G : HostGraph V E NL) :
    isConnectedPotential G ≤ 2 * Fintype.card V + 2 * Fintype.card E := by
  unfold isConnectedPotential
  have hv : ∑ v : V, isConnectedNodeRank (G.nodeMark v) ≤ 2 * Fintype.card V := by
    calc ∑ v : V, isConnectedNodeRank (G.nodeMark v)
        ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by
          cases G.nodeMark v <;> decide
      _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have he : ∑ e : E, isConnectedEdgeRank (G.edgeMark e) ≤ 2 * Fintype.card E := by
    calc ∑ e : E, isConnectedEdgeRank (G.edgeMark e)
        ≤ ∑ _e : E, 2 := Finset.sum_le_sum fun e _ ↦ by
          cases G.edgeMark e <;> decide
      _ = 2 * Fintype.card E := by simp [Nat.mul_comm]
  omega

private theorem sum_update_strict_lt {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a : α) (val : ℕ) (h : f a < val) :
    ∑ x : α, f x < ∑ x : α, Function.update f a val x := by
  have h1 : ∑ x : α, f x = f a + ∑ x ∈ Finset.univ.erase a, f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  have h2 : ∑ x : α, Function.update f a val x =
      val + ∑ x ∈ Finset.univ.erase a, f x := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update f a val) (Finset.mem_univ a)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  omega

private theorem isConnectedDfsStep_potential_lt {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G G' : HostGraph V E NL} (h : IsConnectedDfsStep G G') :
    isConnectedPotential G < isConnectedPotential G' := by
  cases h with
  | forward r e _ _ hEdge _ hGrey =>
    unfold isConnectedPotential
    have hv : ∑ v : V, isConnectedNodeRank (G.nodeMark v) <
        ∑ v : V, isConnectedNodeRank
          (((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
            (G.otherEnd r e) .blue).nodeMark v) := by
      have heq : (fun v ↦ isConnectedNodeRank
          (((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
            (G.otherEnd r e) .blue).nodeMark v)) =
          Function.update (fun v ↦ isConnectedNodeRank (G.nodeMark v)) (G.otherEnd r e) 1 := by
        ext v
        by_cases hv' : v = G.otherEnd r e <;> simp [hv', isConnectedNodeRank]
      rw [heq]
      apply sum_update_strict_lt
      simp [hGrey, isConnectedNodeRank]
    have he : ∑ f : E, isConnectedEdgeRank (G.edgeMark f) <
        ∑ f : E, isConnectedEdgeRank
          (((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
            (G.otherEnd r e) .blue).edgeMark f) := by
      have heq : (fun f ↦ isConnectedEdgeRank
          (((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
            (G.otherEnd r e) .blue).edgeMark f)) =
          Function.update (fun f ↦ isConnectedEdgeRank (G.edgeMark f)) e 1 := by
        ext f
        by_cases hf : f = e <;> simp [hf, isConnectedEdgeRank]
      rw [heq]
      apply sum_update_strict_lt
      simp [hEdge, isConnectedEdgeRank]
    omega
  | back r e _ hMark _ hEdge _ _ =>
    unfold isConnectedPotential
    have hv : ∑ v : V, isConnectedNodeRank (G.nodeMark v) <
        ∑ v : V, isConnectedNodeRank
          (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .unmarked).setRoot
            (G.otherEnd r e) true).nodeMark v) := by
      have heq : (fun v ↦ isConnectedNodeRank
          (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .unmarked).setRoot
            (G.otherEnd r e) true).nodeMark v)) =
          Function.update (fun v ↦ isConnectedNodeRank (G.nodeMark v)) r 2 := by
        ext v
        by_cases hv' : v = r <;> simp [hv', isConnectedNodeRank]
      rw [heq]
      apply sum_update_strict_lt
      simp [hMark, isConnectedNodeRank]
    have he : ∑ f : E, isConnectedEdgeRank (G.edgeMark f) <
        ∑ f : E, isConnectedEdgeRank
          (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .unmarked).setRoot
            (G.otherEnd r e) true).edgeMark f) := by
      have heq : (fun f ↦ isConnectedEdgeRank
          (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .unmarked).setRoot
            (G.otherEnd r e) true).edgeMark f)) =
          Function.update (fun f ↦ isConnectedEdgeRank (G.edgeMark f)) e 2 := by
        ext f
        by_cases hf : f = e <;> simp [hf, isConnectedEdgeRank]
      rw [heq]
      apply sum_update_strict_lt
      simp [hEdge, isConnectedEdgeRank]
    omega

/-- `IsConnectedDfsStep` terminates on every finite host graph. -/
theorem isConnectedDfsStep_terminating {V E NL : Type*} [Finite V] [Finite E]
    [DecidableEq V] [DecidableEq E] :
    Relation.Terminating (IsConnectedDfsStep (V := V) (E := E) (NL := NL)) := by
  rcases nonempty_fintype V with ⟨_⟩
  rcases nonempty_fintype E with ⟨_⟩
  have hwf : WellFounded (fun G₁ G₂ : HostGraph V E NL ↦
      2 * Fintype.card V + 2 * Fintype.card E - isConnectedPotential G₁ <
        2 * Fintype.card V + 2 * Fintype.card E - isConnectedPotential G₂) :=
    InvImage.wf _ wellFounded_lt
  refine Subrelation.wf (fun {G₁ G₂} h ↦ ?_) hwf
  have hlt := isConnectedDfsStep_potential_lt h
  have hle := isConnectedPotential_le G₁
  omega

private theorem isConnectedDfsStep_preserves_reachability {V E NL : Type*} [DecidableEq V]
    [DecidableEq E] {G₀ G G' : HostGraph V E NL} {r₀ : V}
    (hstep : IsConnectedDfsStep G G')
    (hStruct : G₀.SameStructure G)
    (hReach : ∀ v : V, G.nodeMark v ≠ .grey → G₀.toSimpleGraph.Reachable r₀ v) :
    G₀.SameStructure G' ∧ ∀ v : V, G'.nodeMark v ≠ .grey → G₀.toSimpleGraph.Reachable r₀ v := by
  cases hstep with
  | forward r e _ hMark _ hInc _ =>
    refine ⟨hStruct, fun v hv ↦ ?_⟩
    by_cases hvw : v = G.otherEnd r e
    · subst hvw
      have hr : G₀.toSimpleGraph.Reachable r₀ r := hReach r (by simp [hMark])
      have hadj : G₀.toSimpleGraph.Adj r (G.otherEnd r e) := by
        rw [hStruct.toSimpleGraph_eq]
        exact G.adj_otherEnd_of_nonLoop hInc
      exact hr.trans hadj.reachable
    · simp only [HostGraph.setNodeMark_nodeMark, hvw, ↓reduceIte, HostGraph.setRoot_nodeMark,
        HostGraph.setEdgeMark_nodeMark] at hv
      exact hReach v hv
  | back r e _ hMark _ _ _ _ =>
    refine ⟨hStruct, fun v hv ↦ ?_⟩
    by_cases hvr : v = r
    · subst hvr
      exact hReach v (by simp [hMark])
    · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hvr, ↓reduceIte,
        HostGraph.setEdgeMark_nodeMark] at hv
      exact hReach v hv

/-- Strong stack invariant for `is-connected` DFS, explicitly tracking the directed path of tree
edges `parents : List (V × E)` leading down from the current root `r`. -/
private structure IsConnectedStackInv {V E NL : Type*} [DecidableEq V]
    (G₀ G : HostGraph V E NL) (r₀ : V) : Prop where
  sameStruct : G₀.SameStructure G
  noRedGreen : ∀ v : V, G.nodeMark v = .grey ∨ G.nodeMark v = .blue ∨ G.nodeMark v = .unmarked
  reach : ∀ v : V, G.nodeMark v ≠ .grey → G₀.toSimpleGraph.Reachable r₀ v
  unmarkedClosed : ∀ u v : V, G.nodeMark u = .unmarked → G₀.toSimpleGraph.Adj u v →
    G.nodeMark v ≠ .grey
  edgeNonUnmarked : ∀ e : E, G.edgeMark e ≠ .unmarked →
    G.nodeMark (G.src e) ≠ .grey ∧ G.nodeMark (G.tgt e) ≠ .grey
  stack : ∃ (r : V) (parents : List (V × E)),
    G.UniqueRoot r ∧
    G.nodeMark r = .blue ∧
    (∀ p ∈ parents, G.nodeMark p.1 = .blue ∧ G.edgeMark p.2 = .dashed) ∧
    (∀ v : V, G.nodeMark v = .blue ↔ v = r ∨ ∃ p ∈ parents, p.1 = v) ∧
    (∀ e : E, G.edgeMark e = .dashed ↔ ∃ p ∈ parents, p.2 = e) ∧
    (parents.map Prod.fst).Nodup ∧
    r ∉ parents.map Prod.fst ∧
    (parents.map Prod.snd).Nodup ∧
    (match parents with
      | [] => True
      | (p, e) :: rest =>
          (G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming) ∧
          G.otherEnd r e = p ∧
          (∀ i : ℕ, (hi : i + 1 < ((p, e) :: rest).length) →
            let cur := ((p, e) :: rest)[i]'(by omega)
            let nxt := ((p, e) :: rest)[i + 1]'hi
            (G.edgeOrientation cur.1 nxt.2 = some .outgoing ∨
              G.edgeOrientation cur.1 nxt.2 = some .incoming) ∧
            G.otherEnd cur.1 nxt.2 = nxt.1))

private theorem isConnectedStackInv_init {V E NL : Type*} [DecidableEq V]
    {G₀ : HostGraph V E NL} (hIn : G₀.IsGreyUnmarkedInput) (r₀ : V) :
    IsConnectedStackInv G₀ ((G₀.setRoot r₀ true).setNodeMark r₀ .blue) r₀ := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, r₀, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro v
    by_cases hv : v = r₀
    · right; left; simp [hv]
    · left; simp [hv, (hIn.1 v).2]
  · intro v hv
    by_cases hv0 : v = r₀
    · subst hv0; exact SimpleGraph.Reachable.refl _
    · exfalso
      simp [hv0, (hIn.1 v).2] at hv
  · intro u _ hu
    by_cases hu0 : u = r₀
    · simp [hu0] at hu
    · simp [hu0, (hIn.1 u).2] at hu
  · intro e he
    simp [hIn.2 e] at he
  · intro v
    by_cases hv : v = r₀ <;> simp [hv, (hIn.1 v).1]
  · simp
  · intro p hp; simp at hp
  · intro v
    by_cases hv : v = r₀ <;> simp [hv, (hIn.1 v).2]
  · intro e
    simp [hIn.2 e]
  · simp
  · simp
  · simp

private theorem isConnectedStackInv_step {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ G G' : HostGraph V E NL} {r₀ : V}
    (hInv : IsConnectedStackInv G₀ G r₀) (hStep : IsConnectedDfsStep G G') :
    IsConnectedStackInv G₀ G' r₀ := by
  rcases hInv with ⟨hStruct, hNRG, hReach, hUnm, hEdgeNU, r, parents,
    hURoot, hRBlue, hParProp, hBlueIff, hDashIff, hNodupV, hNotMemR, hNodupE, hChain⟩
  cases hStep with
  | forward r' e hRoot' _ hEdge hInc hGrey =>
    have hr' : r' = r := (hURoot r').mp hRoot'
    subst r'
    set w := G.otherEnd r e
    have hw_ne_r : w ≠ r := by
      rcases hInc with ho | hi
      · exact (G.otherEnd_of_outgoing ho).2
      · exact (G.otherEnd_of_incoming hi).2
    have hw_not_blue : G.nodeMark w ≠ .blue := by simp [hGrey]
    have hw_not_par : w ∉ parents.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      rw [← hpeq] at hw_not_blue
      exact hw_not_blue (hParProp p hp).1
    have he_not_par : e ∉ parents.map Prod.snd := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have hd := (hParProp p hp).2
      rw [hpeq, hEdge] at hd
      exact EdgeMark.noConfusion hd
    have hIncSym :
        (G.edgeOrientation w e = some .outgoing ∨ G.edgeOrientation w e = some .incoming) ∧
        G.otherEnd w e = r := by
      rcases hInc with ho | hi
      · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r e).mp ho
        have hw_eq : w = G.tgt e := (G.otherEnd_of_outgoing ho).1
        refine ⟨Or.inr ?_, ?_⟩
        · rw [HostGraph.edgeOrientation_eq_incoming_iff]
          exact ⟨hw_eq.symm, by rw [h1.1]; exact hw_ne_r.symm⟩
        · rw [G.otherEnd_of_ne_src (by rw [h1.1]; exact hw_ne_r.symm), h1.1]
      · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r e).mp hi
        have hw_eq : w = G.src e := (G.otherEnd_of_incoming hi).1
        refine ⟨Or.inl ?_, ?_⟩
        · rw [HostGraph.edgeOrientation_eq_outgoing_iff]
          exact ⟨hw_eq.symm, by rw [h1.1]; exact hw_ne_r.symm⟩
        · rw [G.otherEnd_of_src hw_eq.symm, h1.1]
    have hreach' := (isConnectedDfsStep_preserves_reachability
      (IsConnectedDfsStep.forward G r e hRoot' hRBlue hEdge hInc hGrey) hStruct hReach).2
    refine ⟨hStruct, ?_, hreach', ?_, ?_, w, (r, e) :: parents, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      by_cases hvw : v = w
      · right; left; simp [hvw]
      · simp [hvw, hNRG v]
    · intro u v hu hadj
      have huw : u ≠ w := by
        rintro rfl
        simp at hu
      simp only [HostGraph.setNodeMark_nodeMark, huw, ↓reduceIte, HostGraph.setRoot_nodeMark,
        HostGraph.setEdgeMark_nodeMark] at hu
      by_cases hvw : v = w
      · simp [hvw]
      · simp only [HostGraph.setNodeMark_nodeMark, hvw, ↓reduceIte, HostGraph.setRoot_nodeMark,
          HostGraph.setEdgeMark_nodeMark]
        exact hUnm u v hu hadj
    · intro f hf
      by_cases hfe : f = e
      · subst hfe
        rcases hInc with ho | hi
        · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r f).mp ho
          have hw_eq : w = G.tgt f := (G.otherEnd_of_outgoing ho).1
          simp [h1.1, ← hw_eq, hRBlue, hw_ne_r.symm]
        · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r f).mp hi
          have hw_eq : w = G.src f := (G.otherEnd_of_incoming hi).1
          simp [h1.1, ← hw_eq, hRBlue, hw_ne_r.symm]
      · simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark,
          HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        have hprev := hEdgeNU f hf
        constructor
        · by_cases hs : G.src f = w <;> simp [hs, hprev.1]
        · by_cases ht : G.tgt f = w <;> simp [ht, hprev.2]
    · intro v
      by_cases hvw : v = w
      · simp [hvw]
      · by_cases hvr : v = r
        · simp [hvr]
        · have hf : G.isRoot v = false := by
            cases hrv : G.isRoot v
            · rfl
            · exact absurd ((hURoot v).mp hrv) hvr
          simp [hvw, hvr, hf]
    · simp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [hw_ne_r.symm, hRBlue]
      · have hp1 := hParProp p hp'
        have hpne : p.1 ≠ w := fun heq ↦ hw_not_par (List.mem_map.mpr ⟨p, hp', heq⟩)
        have hpe : p.2 ≠ e := fun heq ↦ he_not_par (List.mem_map.mpr ⟨p, hp', heq⟩)
        simp [hpne, hpe, hp1.1, hp1.2]
    · intro v
      by_cases hvw : v = w
      · simp [hvw]
      · simp only [HostGraph.setNodeMark_nodeMark, hvw, ↓reduceIte, HostGraph.setRoot_nodeMark,
          HostGraph.setEdgeMark_nodeMark, hBlueIff v, List.mem_cons, exists_eq_or_imp,
          false_or]
        rw [eq_comm (a := r)]
    · intro f
      by_cases hfe : f = e
      · simp [hfe]
      · simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark,
          HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte, hDashIff f, List.mem_cons,
          exists_eq_or_imp]
        simp [Ne.symm hfe]
    · exact List.nodup_cons.mpr ⟨hNotMemR, hNodupV⟩
    · simp [hw_ne_r, hw_not_par]
    · exact List.nodup_cons.mpr ⟨he_not_par, hNodupE⟩
    · refine ⟨hIncSym.1, hIncSym.2, fun i hi ↦ ?_⟩
      cases parents with
      | nil => simp at hi
      | cons hd tl =>
        cases i with
        | zero => exact ⟨hChain.1, hChain.2.1⟩
        | succ m =>
          have hm : m + 1 < (hd :: tl).length := by simp at hi ⊢; omega
          exact hChain.2.2 m hm
  | back r' e hRoot' _ hNoFwd hEdge hInc _ =>
    have hr' : r' = r := (hURoot r').mp hRoot'
    subst r'
    cases parents with
    | nil =>
      exfalso
      have := (hDashIff e).mp hEdge
      simp at this
    | cons hd tl =>
      rcases hd with ⟨p, e₀⟩
      have he_eq : e = e₀ := by
        rcases (hDashIff e).mp hEdge with ⟨q, hq, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exfalso
          have hIncE : G.IsIncident r q.2 :=
            (HostGraph.exists_edgeOrientation_iff G r q.2).mp
              (by rcases hInc with h | h <;> exact ⟨_, h⟩)
          have hq_idx : ∃ idx : ℕ, ∃ hidx : idx + 1 < ((p, e₀) :: tl).length,
              ((p, e₀) :: tl)[idx + 1]'hidx = q := by
            rcases List.mem_iff_getElem.mp hq' with ⟨j, hj, rfl⟩
            exact ⟨j, by simp; omega, rfl⟩
          rcases hq_idx with ⟨idx, hidx, hqeq⟩
          have hlink := hChain.2.2 idx hidx
          rw [hqeq] at hlink
          set u₁ := (((p, e₀) :: tl)[idx]'(by omega)).1
          have hu₁_mem : u₁ ∈ ((p, e₀) :: tl).map Prod.fst :=
            List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
          have hq1_mem : q.1 ∈ ((p, e₀) :: tl).map Prod.fst :=
            List.mem_map.mpr ⟨q, hq, rfl⟩
          have hr_ne_u₁ : r ≠ u₁ := fun h ↦ hNotMemR (h ▸ hu₁_mem)
          have hr_ne_q1 : r ≠ q.1 := fun h ↦ hNotMemR (h ▸ hq1_mem)
          rcases hlink.1 with ho | hi
          · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G u₁ q.2).mp ho
            have h2 := (G.otherEnd_of_outgoing ho).1
            rw [hlink.2] at h2
            rcases (HostGraph.isIncident_iff G r q.2).mp hIncE with hs | ht
            · exact hr_ne_u₁ (hs.symm.trans h1.1)
            · exact hr_ne_q1 (ht.symm.trans h2.symm)
          · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G u₁ q.2).mp hi
            have h2 := (G.otherEnd_of_incoming hi).1
            rw [hlink.2] at h2
            rcases (HostGraph.isIncident_iff G r q.2).mp hIncE with hs | ht
            · exact hr_ne_q1 (hs.symm.trans h2.symm)
            · exact hr_ne_u₁ (ht.symm.trans h1.1)
      subst he_eq
      have hp_eq : G.otherEnd r e = p := hChain.2.1
      have hp_ne_r : p ≠ r := fun h ↦ hNotMemR (by simp [h])
      have hp_blue : G.nodeMark p = .blue := (hParProp (p, e) List.mem_cons_self).1
      have hp_not_tl : p ∉ tl.map Prod.fst := (List.nodup_cons.mp hNodupV).1
      have he_not_tl : e ∉ tl.map Prod.snd := (List.nodup_cons.mp hNodupE).1
      have hreach' := (isConnectedDfsStep_preserves_reachability
        (IsConnectedDfsStep.back G r e hRoot' hRBlue hNoFwd hEdge hInc (hp_eq ▸ hp_blue))
        hStruct hReach).2
      refine ⟨hStruct, ?_, hreach', ?_, ?_, p, tl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        by_cases hvr : v = r
        · right; right; simp [hvr]
        · simp [hvr, hNRG v]
      · intro u v hu hadj
        by_cases hur : u = r
        · subst hur
          rw [hStruct.toSimpleGraph_eq] at hadj
          rcases hadj with ⟨hne, f, hf⟩
          have hIncF : G.edgeOrientation u f = some .outgoing ∨
              G.edgeOrientation u f = some .incoming := by
            rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · left; rw [HostGraph.edgeOrientation_eq_outgoing_iff]; exact ⟨hs, ht.symm ▸ hne.symm⟩
            · right; rw [HostGraph.edgeOrientation_eq_incoming_iff]; exact ⟨ht, hs.symm ▸ hne.symm⟩
          have hother : G.otherEnd u f = v := by
            rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · rw [G.otherEnd_of_src hs, ht]
            · rw [G.otherEnd_of_ne_src (by rw [hs]; exact hne.symm), hs]
          have hv_ng : G.nodeMark v ≠ .grey := by
            by_cases hfm : G.edgeMark f = .unmarked
            · rw [← hother]
              exact hNoFwd f hfm hIncF
            · have hnu := hEdgeNU f hfm
              rcases hf with ⟨_, ht⟩ | ⟨hs, _⟩
              · rw [← ht]; exact hnu.2
              · rw [← hs]; exact hnu.1
          by_cases hvr : v = u
          · exact absurd hvr.symm hne
          · simp [hvr, hv_ng]
        · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark] at hu
          by_cases hvr : v = r
          · simp [hvr]
          · simp [hvr, hUnm u v hu hadj]
      · intro f hf
        by_cases hfe : f = e
        · subst hfe
          rcases hInc with ho | hi
          · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r f).mp ho
            have h2 := (G.otherEnd_of_outgoing ho).1
            rw [hp_eq] at h2
            simp [h1.1, ← h2, hp_ne_r, hp_blue]
          · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r f).mp hi
            have h2 := (G.otherEnd_of_incoming hi).1
            rw [hp_eq] at h2
            simp [h1.1, ← h2, hp_ne_r, hp_blue]
        · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
          have hprev := hEdgeNU f hf
          constructor
          · by_cases hs : G.src f = r <;> simp [hs, hprev.1]
          · by_cases ht : G.tgt f = r <;> simp [ht, hprev.2]
      · intro v
        rw [hp_eq]
        by_cases hvp : v = p
        · simp [hvp]
        · by_cases hvr : v = r
          · simp [hvr]
          · have hf : G.isRoot v = false := by
              cases hrv : G.isRoot v
              · rfl
              · exact absurd ((hURoot v).mp hrv) hvr
            simp [hvp, hvr, hf]
      · simp [hp_ne_r, hp_blue]
      · intro q hq
        have hq1 := hParProp q (List.mem_cons_of_mem _ hq)
        have hqr : q.1 ≠ r := fun h ↦ hNotMemR (by simp [h.symm, List.mem_map.mpr ⟨q, hq, rfl⟩])
        have hqe : q.2 ≠ e := fun h ↦ he_not_tl (List.mem_map.mpr ⟨q, hq, h⟩)
        simp [hqr, hqe, hq1.1, hq1.2]
      · intro v
        by_cases hvr : v = r
        · subst hvr
          simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, ↓reduceIte,
            reduceCtorEq, false_iff, not_or, not_exists, not_and]
          refine ⟨hp_ne_r.symm, fun q hq heq ↦ ?_⟩
          exact hNotMemR (by simp [List.mem_map.mpr ⟨q, hq, heq⟩])
        · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hvr, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark, hBlueIff v, List.mem_cons, exists_eq_or_imp,
            false_or]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
      · intro f
        by_cases hfe : f = e
        · subst hfe
          simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff, not_exists,
            not_and]
          intro q hq heq
          exact he_not_tl (List.mem_map.mpr ⟨q, hq, heq⟩)
        · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte, hDashIff f, List.mem_cons,
            exists_eq_or_imp]
          simp [Ne.symm hfe]
      · exact (List.nodup_cons.mp hNodupV).2
      · exact hp_not_tl
      · exact (List.nodup_cons.mp hNodupE).2
      · cases tl with
        | nil => trivial
        | cons hd2 tl2 =>
          have h0 := hChain.2.2 0 (by simp)
          refine ⟨h0.1, h0.2, fun i hi ↦ ?_⟩
          have hi' : (i + 1) + 1 < ((p, e) :: hd2 :: tl2).length := by simp at hi ⊢; omega
          exact hChain.2.2 (i + 1) hi'

private theorem isConnected_term_characterization {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G G₁ G₂ : HostGraph V E NL} {r₀ : V}
    (hIn : G.IsGreyUnmarkedInput)
    (hInit : G₁ = (G.setRoot r₀ true).setNodeMark r₀ .blue)
    (hDfs : Relation.ReflTransGen IsConnectedDfsStep G₁ G₂)
    (hNorm : ∀ G₃, ¬ IsConnectedDfsStep G₂ G₃) :
    G.SameStructure G₂ ∧
      ((∃ v : V, G₂.nodeMark v = .grey) ↔ ¬ G.toSimpleGraph.Preconnected) := by
  subst hInit
  have hInv : IsConnectedStackInv G G₂ r₀ := by
    clear hNorm
    have h0 := isConnectedStackInv_init hIn r₀
    induction hDfs with
    | refl => exact h0
    | tail _ hstep ih => exact isConnectedStackInv_step ih hstep
  rcases hInv with ⟨hStruct, hNRG, hReach, hUnm, hEdgeNU, r, parents,
    hURoot, hRBlue, hParProp, hBlueIff, _, _, _, _, hChain⟩
  have hNoFwd : ∀ f : E, G₂.edgeMark f = .unmarked →
      G₂.edgeOrientation r f = some .outgoing ∨ G₂.edgeOrientation r f = some .incoming →
      G₂.nodeMark (G₂.otherEnd r f) ≠ .grey := by
    intro f hf hinc hgrey
    exact hNorm _ (IsConnectedDfsStep.forward G₂ r f ((hURoot r).mpr rfl) hRBlue hf hinc hgrey)
  have hParNil : parents = [] := by
    cases parents with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨p, e⟩
      exfalso
      have hp := hParProp (p, e) List.mem_cons_self
      exact hNorm _ (IsConnectedDfsStep.back G₂ r e ((hURoot r).mpr rfl) hRBlue hNoFwd
        hp.2 hChain.1 (hChain.2.1.symm ▸ hp.1))
  subst hParNil
  have hClosed : ∀ u v : V, G₂.nodeMark u ≠ .grey → G.toSimpleGraph.Adj u v →
      G₂.nodeMark v ≠ .grey := by
    intro u v hu hadj
    rcases hNRG u with hg | hb | hunm
    · exact absurd hg hu
    · have hur : u = r := by simpa using (hBlueIff u).mp hb
      subst hur
      rw [hStruct.toSimpleGraph_eq] at hadj
      rcases hadj with ⟨hne, f, hf⟩
      have hIncF : G₂.edgeOrientation u f = some .outgoing ∨
          G₂.edgeOrientation u f = some .incoming := by
        rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · left; rw [HostGraph.edgeOrientation_eq_outgoing_iff]; exact ⟨hs, ht.symm ▸ hne.symm⟩
        · right; rw [HostGraph.edgeOrientation_eq_incoming_iff]; exact ⟨ht, hs.symm ▸ hne.symm⟩
      have hother : G₂.otherEnd u f = v := by
        rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rw [G₂.otherEnd_of_src hs, ht]
        · rw [G₂.otherEnd_of_ne_src (by rw [hs]; exact hne.symm), hs]
      by_cases hfm : G₂.edgeMark f = .unmarked
      · rw [← hother]
        exact hNoFwd f hfm hIncF
      · have hnu := hEdgeNU f hfm
        rcases hf with ⟨_, ht⟩ | ⟨hs, _⟩
        · rw [← ht]; exact hnu.2
        · rw [← hs]; exact hnu.1
    · exact hUnm u v hunm hadj
  have hClosedReach : ∀ u v : V, G₂.nodeMark u ≠ .grey → G.toSimpleGraph.Reachable u v →
      G₂.nodeMark v ≠ .grey := by
    intro u v hu hreach
    rcases hreach with ⟨p⟩
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hClosed _ _ hu hadj)
  have hReachIff : ∀ v : V, G₂.nodeMark v ≠ .grey ↔ G.toSimpleGraph.Reachable r₀ v := by
    intro v
    constructor
    · exact hReach v
    · intro hr0v
      have hr0r : G.toSimpleGraph.Reachable r₀ r := hReach r (by simp [hRBlue])
      exact hClosedReach r v (by simp [hRBlue]) (hr0r.symm.trans hr0v)
  refine ⟨hStruct, ?_⟩
  constructor
  · rintro ⟨v, hv⟩ hPre
    exact (hReachIff v).mpr (hPre r₀ v) hv
  · intro hNotPre
    by_contra hNo
    push Not at hNo
    apply hNotPre
    intro u v
    exact ((hReachIff u).mp (hNo u)).symm.trans ((hReachIff v).mp (hNo v))

/-- Soundness and completeness of `is-connected` (`main.tex:87-89`): on any grey/unmarked input
host graph `G`, `is-connected` fails iff `G` is disconnected (`¬ G.toSimpleGraph.Preconnected`),
and on success outputs a structurally isomorphic host graph. -/
theorem isConnectedExec_correct {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G : HostGraph V E NL} {res : Option (HostGraph V E NL)}
    (hIn : G.IsGreyUnmarkedInput) (hExec : IsConnectedExec G res) :
    (res = none ↔ ¬ G.toSimpleGraph.Preconnected) ∧
    (∀ G', res = some G' → G.SameStructure G') := by
  cases hExec with
  | empty hNoGrey =>
    have hPre : G.toSimpleGraph.Preconnected := fun u _ ↦ absurd (hIn.1 u).2 (hNoGrey u)
    refine ⟨by simp [hPre], fun G' hEq ↦ ?_⟩
    cases hEq
    exact HostGraph.SameStructure.refl G
  | runFail G₁ G₂ r₀ _ hInit hDfs hNorm hRemGrey =>
    have ⟨_, hExGrey⟩ := isConnected_term_characterization hIn hInit hDfs hNorm
    exact ⟨by simp [hExGrey.mp hRemGrey], fun _ hEq ↦ by cases hEq⟩
  | runSucceed G₁ G₂ r₀ _ hInit hDfs hNorm hNoRemGrey =>
    have ⟨hStruct, hExGrey⟩ := isConnected_term_characterization hIn hInit hDfs hNorm
    have hNotEx : ¬ ∃ v : V, G₂.nodeMark v = .grey := by
      rintro ⟨v, hv⟩; exact hNoRemGrey v hv
    have hPre : G.toSimpleGraph.Preconnected := by
      by_contra h
      exact hNotEx (hExGrey.mpr h)
    refine ⟨by simp [hPre], fun G' hEq ↦ ?_⟩
    cases hEq
    exact hStruct

/-! ### Sections 4 & 5: `is-discrete` Correctness and `O(n²)` vs. `O(n)` Separation -/

/-- Nondeterministic loop step of `is-discrete` (`main.tex:146`): `mark` picks an arbitrary
`unmarked` node `v`, marks it `red` and roots it; if `v` is isolated (GP 2 dangling condition),
`isolated` unroots `v` and marks it `grey` (processed); otherwise `break` terminates the loop
leaving `v` as a `red` root. -/
inductive IsDiscreteLoopStep {V E NL : Type*} [DecidableEq V] :
    (HostGraph V E NL × Bool) → (HostGraph V E NL × Bool) → Prop
  | markIsolated (G : HostGraph V E NL) (v : V)
      (hUnm : G.nodeMark v = .unmarked) (hNoRoot : G.isRoot v = false)
      (hIso : ∀ e : E, ¬ G.IsIncident v e) :
      IsDiscreteLoopStep (G, false) (G.setNodeMark v .grey, false)
  | markNonIsolated (G : HostGraph V E NL) (v : V) (e : E)
      (hUnm : G.nodeMark v = .unmarked) (hNoRoot : G.isRoot v = false)
      (hInc : G.IsIncident v e) :
      IsDiscreteLoopStep (G, false) (((G.setNodeMark v .red).setRoot v true), true)

/-- Big-step nondeterministic execution of `is-discrete` (`main.tex:146`): runs the loop until
either `break` fires (on a non-isolated node) or no `unmarked` node remains, then tests `root`
(succeeding iff a `red` root exists, failing iff the graph is discrete). -/
inductive IsDiscreteExec {V E NL : Type*} [DecidableEq V] :
    HostGraph V E NL → Option (HostGraph V E NL) → Prop
  | runSucceed (G G' : HostGraph V E NL) (broke : Bool)
      (hSteps : Relation.ReflTransGen IsDiscreteLoopStep (G, false) (G', broke))
      (hNorm : ∀ st, ¬ IsDiscreteLoopStep (G', broke) st)
      (hRedRoot : ∃ v : V, G'.isRoot v = true ∧ G'.nodeMark v = .red) :
      IsDiscreteExec G (some G')
  | runFail (G G' : HostGraph V E NL) (broke : Bool)
      (hSteps : Relation.ReflTransGen IsDiscreteLoopStep (G, false) (G', broke))
      (hNorm : ∀ st, ¬ IsDiscreteLoopStep (G', broke) st)
      (hNoRedRoot : ∀ v : V, ¬ (G'.isRoot v = true ∧ G'.nodeMark v = .red)) :
      IsDiscreteExec G none

private theorem isDiscrete_inv_preserve {V E NL : Type*} [DecidableEq V]
    {G₀ G G' : HostGraph V E NL} {b b' : Bool}
    (hStep : IsDiscreteLoopStep (G, b) (G', b'))
    (hStruct : G₀.SameStructure G)
    (hInv : (b = false → G.NoRoot ∧ ∀ v, G.nodeMark v = .grey → ∀ e, ¬ G₀.IsIncident v e) ∧
            (b = true → (∃ v, G.isRoot v = true ∧ G.nodeMark v = .red) ∧ Nonempty E)) :
    G₀.SameStructure G' ∧
    ((b' = false → G'.NoRoot ∧ ∀ v, G'.nodeMark v = .grey → ∀ e, ¬ G₀.IsIncident v e) ∧
     (b' = true → (∃ v, G'.isRoot v = true ∧ G'.nodeMark v = .red) ∧ Nonempty E)) := by
  cases hStep with
  | markIsolated _ v _ _ hIso =>
    have h0 := hInv.1 rfl
    refine ⟨hStruct, ⟨fun _ ↦ ⟨h0.1, fun w hw e hinc ↦ ?_⟩, fun h ↦ Bool.noConfusion h⟩⟩
    by_cases hwv : w = v
    · subst hwv
      apply hIso e
      simpa [HostGraph.isIncident_iff, hStruct.1, hStruct.2] using hinc
    · simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte] at hw
      exact h0.2 w hw e hinc
  | markNonIsolated _ v e _ _ _ =>
    refine ⟨hStruct, ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨⟨v, by simp, by simp⟩, ⟨e⟩⟩⟩⟩

private theorem isDiscrete_term_characterization {V E NL : Type*} [DecidableEq V]
    {G G' : HostGraph V E NL} {broke : Bool}
    (hIn : G.IsUnmarkedInput)
    (hSteps : Relation.ReflTransGen IsDiscreteLoopStep (G, false) (G', broke))
    (hNorm : ∀ st, ¬ IsDiscreteLoopStep (G', broke) st) :
    G.SameStructure G' ∧
      ((∃ v : V, G'.isRoot v = true ∧ G'.nodeMark v = .red) ↔ ¬ G.IsDiscrete) := by
  have hInit : G.SameStructure G ∧
      ((false = false → G.NoRoot ∧ ∀ v, G.nodeMark v = .grey → ∀ e, ¬ G.IsIncident v e) ∧
       (false = true → (∃ v, G.isRoot v = true ∧ G.nodeMark v = .red) ∧ Nonempty E)) := by
    refine ⟨HostGraph.SameStructure.refl G,
      ⟨fun _ ↦ ⟨fun v ↦ (hIn.1 v).1, fun v hv ↦ ?_⟩, fun h ↦ Bool.noConfusion h⟩⟩
    simp [(hIn.1 v).2] at hv
  have hPres : ∀ {st₁ st₂ : HostGraph V E NL × Bool},
      Relation.ReflTransGen IsDiscreteLoopStep st₁ st₂ →
      (G.SameStructure st₁.1 ∧
        ((st₁.2 = false → st₁.1.NoRoot ∧
            ∀ v, st₁.1.nodeMark v = .grey → ∀ e, ¬ G.IsIncident v e) ∧
         (st₁.2 = true →
            (∃ v, st₁.1.isRoot v = true ∧ st₁.1.nodeMark v = .red) ∧ Nonempty E))) →
      (G.SameStructure st₂.1 ∧
        ((st₂.2 = false → st₂.1.NoRoot ∧
            ∀ v, st₂.1.nodeMark v = .grey → ∀ e, ¬ G.IsIncident v e) ∧
         (st₂.2 = true →
            (∃ v, st₂.1.isRoot v = true ∧ st₂.1.nodeMark v = .red) ∧ Nonempty E))) := by
    intro st₁ st₂ hrt
    induction hrt with
    | refl => intro h; exact h
    | tail _ hstep ih =>
      intro h
      rcases ih h with ⟨hs, hi⟩
      exact isDiscrete_inv_preserve hstep hs hi
  rcases hPres hSteps hInit with ⟨hStruct, hFalse, hTrue⟩
  refine ⟨hStruct, ?_⟩
  cases broke
  · have ⟨hNoRoot, hGreyIso⟩ := hFalse rfl
    have hNoRed : ¬ ∃ v : V, G'.isRoot v = true ∧ G'.nodeMark v = .red := by
      rintro ⟨v, hrv, _⟩
      rw [hNoRoot v] at hrv
      exact Bool.noConfusion hrv
    have hDisc : G.IsDiscrete := by
      rw [HostGraph.isDiscrete_iff_isEmpty, isEmpty_iff]
      intro e
      have hvUnm : G'.nodeMark (G.src e) ≠ .unmarked := by
        intro hu
        exact hNorm _ (IsDiscreteLoopStep.markNonIsolated G' (G.src e) e hu (hNoRoot _)
          (by rw [HostGraph.isIncident_iff, ← hStruct.1]; exact Or.inl rfl))
      have hAllGreyOrUnm : ∀ {st₁ st₂ : HostGraph V E NL × Bool},
          Relation.ReflTransGen IsDiscreteLoopStep st₁ st₂ →
          (st₁.2 = false → ∀ v, st₁.1.nodeMark v = .unmarked ∨ st₁.1.nodeMark v = .grey) →
          (st₂.2 = false → ∀ v, st₂.1.nodeMark v = .unmarked ∨ st₂.1.nodeMark v = .grey) := by
        intro st₁ st₂ hrt
        induction hrt with
        | refl => intro h; exact h
        | tail _ hstep ih =>
          intro h hb
          cases hstep with
          | markIsolated _ v _ _ _ =>
            intro w
            by_cases hwv : w = v
            · right; simp [hwv]
            · simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte]
              exact ih h rfl w
          | markNonIsolated _ _ _ _ _ _ => cases hb
      have hGrey : G'.nodeMark (G.src e) = .grey := by
        rcases hAllGreyOrUnm hSteps (fun _ v ↦ Or.inl (hIn.1 v).2) rfl (G.src e) with h | h
        · exact absurd h hvUnm
        · exact h
      exact hGreyIso (G.src e) hGrey e (Or.inl rfl)
    simp [hNoRed, hDisc]
  · have ⟨hEx, hNE⟩ := hTrue rfl
    have hNotDisc : ¬ G.IsDiscrete := by
      rw [HostGraph.isDiscrete_iff_isEmpty]
      exact not_isEmpty_iff.mpr hNE
    simp [hEx, hNotDisc]

/-- Soundness, completeness, and structural preservation of `is-discrete` (`main.tex:146`):
for every unmarked input host graph `G`, `is-discrete` fails iff `G` is discrete (`IsEmpty E`),
and succeeds iff `G` contains at least one edge (returning a structurally isomorphic graph). -/
theorem isDiscreteExec_correct {V E NL : Type*} [DecidableEq V]
    {G : HostGraph V E NL} {res : Option (HostGraph V E NL)}
    (hIn : G.IsUnmarkedInput) (hExec : IsDiscreteExec G res) :
    (res = none ↔ G.IsDiscrete) ∧ (∀ G', res = some G' → G.SameStructure G') := by
  cases hExec with
  | runSucceed G' broke hSteps hNorm hRedRoot =>
    have ⟨hStruct, hIff⟩ := isDiscrete_term_characterization hIn hSteps hNorm
    have hNotDisc : ¬ G.IsDiscrete := hIff.mp hRedRoot
    refine ⟨by simp [hNotDisc], fun G'' hEq ↦ ?_⟩
    cases hEq
    exact hStruct
  | runFail G' broke hSteps hNorm hNoRedRoot =>
    have ⟨_, hIff⟩ := isDiscrete_term_characterization hIn hSteps hNorm
    have hNoEx : ¬ ∃ v : V, G'.isRoot v = true ∧ G'.nodeMark v = .red := by
      rintro ⟨v, hv⟩; exact hNoRedRoot v hv
    have hDisc : G.IsDiscrete := by
      by_contra h
      exact hNoEx (hIff.mpr h)
    exact ⟨by simp [hDisc], fun _ hEq ↦ by cases hEq⟩

/-- Discrete host graph on `Fin n` with all nodes unmarked and non-rooted (`main.tex:149`). -/
@[expose]
def discreteHostGraph (n : ℕ) : HostGraph (Fin n) Empty Unit where
  src e := Empty.elim e
  tgt e := Empty.elim e
  nodeMark _ := .unmarked
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark e := Empty.elim e

/-- State of `discreteHostGraph n` after `i` iterations of `is-discrete` processing nodes
`0, ..., i - 1` in order (`main.tex:149`). -/
@[expose]
def discreteAfter (n i : ℕ) : HostGraph (Fin n) Empty Unit where
  src e := Empty.elim e
  tgt e := Empty.elim e
  nodeMark v := if v.val < i then .grey else .unmarked
  isRoot _ := false
  nodeLabel _ := ()
  edgeMark e := Empty.elim e

/-- 2020-compiler `LegacyGraphStore` on `discreteAfter n i` with `allNodes = [0, 1, ..., n-1]`. -/
@[expose]
def discreteLegacyStore (n i : ℕ) : LegacyGraphStore (discreteAfter n i) where
  allNodes := List.finRange n
  incidentList _ := []

/-- `discreteLegacyStore n i` satisfies `LegacyGraphStore.Valid`. -/
theorem discreteLegacyStore_valid (n i : ℕ) : (discreteLegacyStore n i).Valid where
  allNodes_nodup := List.nodup_finRange n
  mem_allNodes v := List.mem_finRange v
  incidentList_nodup _ := List.nodup_nil
  mem_incidentList _ e := Empty.elim e

/-- At iteration `i < n`, scanning the 2020 compiler's global node list for an unmarked node takes
exact `i + 1` matching attempts (`main.tex:149`). -/
theorem discreteLegacy_scanCost_lt {n i : ℕ} (hi : i < n) :
    (discreteLegacyStore n i).nodeMarkScanCost .unmarked = i + 1 := by
  rw [LegacyGraphStore.nodeMarkScanCost_eq_listScanAttempts]
  dsimp only [discreteLegacyStore]
  rw [list_finRange_split hi]
  rw [listScanAttempts_append_cons_of_prefix_false]
  · simp
  · intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    simp [discreteAfter, j.isLt]
  · simp [discreteAfter]

/-- After all `n` nodes are processed (`i = n`), the final failing `mark` scans all `n` nodes. -/
theorem discreteLegacy_scanCost_eq (n : ℕ) :
    (discreteLegacyStore n n).nodeMarkScanCost .unmarked = n := by
  rw [LegacyGraphStore.nodeMarkScanCost_eq_listScanAttempts]
  dsimp only [discreteLegacyStore]
  rw [listScanAttempts_eq_length_of_forall_false]
  · simp
  · intro x _
    simp [discreteAfter]

/-- Total 2020-compiler `mark` matching attempts for `is-discrete` on an `n`-node discrete graph
(`main.tex:149`). -/
@[expose]
def isDiscreteLegacyAttempts (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, (discreteLegacyStore n i).nodeMarkScanCost .unmarked) +
    (discreteLegacyStore n n).nodeMarkScanCost .unmarked

private theorem sum_range_succ_eq_sum_Icc (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 1) = ∑ i ∈ Finset.Icc 1 n, i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    omega

/-- Exact formula for 2020-compiler `is-discrete` matching attempts on `n` nodes:
`(∑ i ∈ Finset.Icc 1 n, i) + n`, i.e. `n * (n + 3) / 2` (`main.tex:149`). -/
theorem isDiscreteLegacyAttempts_eq (n : ℕ) :
    isDiscreteLegacyAttempts n = (∑ i ∈ Finset.Icc 1 n, i) + n := by
  unfold isDiscreteLegacyAttempts
  rw [discreteLegacy_scanCost_eq]
  congr 1
  calc ∑ i ∈ Finset.range n, (discreteLegacyStore n i).nodeMarkScanCost .unmarked
      = ∑ i ∈ Finset.range n, (i + 1) :=
        Finset.sum_congr rfl fun i hi ↦ discreteLegacy_scanCost_lt (Finset.mem_range.mp hi)
    _ = ∑ i ∈ Finset.Icc 1 n, i := sum_range_succ_eq_sum_Icc n

/-- Closed form: `2 * isDiscreteLegacyAttempts n = n * (n + 3)`. -/
theorem two_mul_isDiscreteLegacyAttempts (n : ℕ) :
    2 * isDiscreteLegacyAttempts n = n * (n + 3) := by
  rw [isDiscreteLegacyAttempts_eq, Nat.mul_add, two_mul_sum_Icc]
  ring

/-- Quadratic growth of `is-discrete` under the 2020 compiler (`main.tex:149`): no linear bound
`C * n` holds for all `n`. -/
theorem isDiscreteLegacyAttempts_superlinear (C : ℕ) :
    ∃ n : ℕ, C * n < isDiscreteLegacyAttempts n := by
  refine ⟨2 * C + 1, ?_⟩
  have h := two_mul_isDiscreteLegacyAttempts (2 * C + 1)
  nlinarith

/-! ### Section 5: Linear-Time `is-discrete` Evaluator on `IndexedGraphStore` -/

/-- Fuel-bounded `IndexedGraphStore`-backed evaluator for the loop of `is-discrete`
(`main.tex:154-156`), accumulating exact primitive store operation counts. Each iteration takes
at most `22` primitive operations:
- `findNodeByMark .unmarked` (`1`),
- `updateNodeMark .red` (`2`) + `updateRoot true` (`1`),
- `isIsolatedNode` (`15`),
- if isolated: `updateRoot false` (`1`) + `updateNodeMark .grey` (`2`). -/
def runIsDiscreteLoopStore {V E NL : Type*} [DecidableEq V] :
    (fuel : ℕ) → (G : HostGraph V E NL) → IndexedGraphStore G →
    TimedResult (Option (HostGraph V E NL))
  | 0, G, S =>
    let r := S.findRoot
    ⟨if r.val.isSome then some G else none, r.cost⟩
  | fuel + 1, G, S =>
    let q := S.findNodeByMark .unmarked
    match q.val with
    | none =>
      let r := S.findRoot
      ⟨if r.val.isSome then some G else none, q.cost + r.cost⟩
    | some v =>
      let s1 := S.updateNodeMark v .red
      let s2 := s1.val.updateRoot v true
      let iso := s2.val.isIsolatedNode v
      if iso.val then
        let s3 := s2.val.updateRoot v false
        let s4 := s3.val.updateNodeMark v .grey
        let rest := runIsDiscreteLoopStore fuel _ s4.val
        ⟨rest.val, q.cost + s1.cost + s2.cost + iso.cost + s3.cost + s4.cost + rest.cost⟩
      else
        let r := s2.val.findRoot
        ⟨if r.val.isSome then some ((G.setNodeMark v .red).setRoot v true) else none,
          q.cost + s1.cost + s2.cost + iso.cost + r.cost⟩

/-- Linear-time `IndexedGraphStore`-backed evaluator for `is-discrete` (`main.tex:154-156`) with
fuel `Fintype.card V + 1`. -/
def runIsDiscreteStore {V E NL : Type*} [Fintype V] [DecidableEq V]
    (G : HostGraph V E NL) (S : IndexedGraphStore G) :
    TimedResult (Option (HostGraph V E NL)) :=
  runIsDiscreteLoopStore (Fintype.card V + 1) G S

private def unmarkedCount {V E NL : Type*} [Fintype V] (G : HostGraph V E NL) : ℕ :=
  (Finset.univ.filter (fun v : V ↦ G.nodeMark v = .unmarked)).card

private theorem unmarkedCount_le_card {V E NL : Type*} [Fintype V] (G : HostGraph V E NL) :
    unmarkedCount G ≤ Fintype.card V :=
  Finset.card_filter_le _ _

private theorem unmarkedCount_setNodeMark_lt {V E NL : Type*} [Fintype V] [DecidableEq V]
    (G : HostGraph V E NL) {v : V} (hv : G.nodeMark v = .unmarked) {m : NodeMark}
    (hm : m ≠ .unmarked) :
    unmarkedCount (G.setNodeMark v m) + 1 = unmarkedCount G := by
  unfold unmarkedCount
  have heq : Finset.univ.filter (fun w : V ↦ (G.setNodeMark v m).nodeMark w = .unmarked) =
      (Finset.univ.filter (fun w : V ↦ G.nodeMark w = .unmarked)).erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, HostGraph.setNodeMark_nodeMark,
      Finset.mem_erase]
    by_cases hwv : w = v
    · simp [hwv, hm]
    · simp [hwv]
  rw [heq, Finset.card_erase_add_one]
  simp [hv]

private theorem runIsDiscreteLoopStore_spec {V E NL : Type*} [Fintype V] [DecidableEq V] :
    ∀ (fuel : ℕ) (G₀ G : HostGraph V E NL) (S : IndexedGraphStore G),
      S.Valid →
      G₀.SameStructure G →
      G.NoRoot →
      (∀ v : V, G.nodeMark v = .unmarked ∨ G.nodeMark v = .grey) →
      (∀ v : V, G.nodeMark v = .grey → ∀ e : E, ¬ G₀.IsIncident v e) →
      unmarkedCount G < fuel →
      ((runIsDiscreteLoopStore fuel G S).val = none ↔ G₀.IsDiscrete) ∧
      (∀ G', (runIsDiscreteLoopStore fuel G S).val = some G' → G₀.SameStructure G') ∧
      (runIsDiscreteLoopStore fuel G S).cost ≤ 22 * unmarkedCount G + 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hlt; omega
  | succ f ih =>
    intro G₀ G S hS hStruct hNoRoot hMarks hGreyIso hlt
    unfold runIsDiscreteLoopStore
    cases hq : (S.findNodeByMark .unmarked).val with
    | none =>
      have hNone : ∀ v : V, G.nodeMark v ≠ .unmarked :=
        (hS.findNodeByMark_eq_none_iff .unmarked).mp hq
      have hRootNone : S.findRoot.val = none := hS.findRoot_eq_none_iff.mpr hNoRoot
      simp only [hq, hRootNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, (fun _ h ↦ by cases h), ?_⟩
      · simp only [true_iff, HostGraph.isDiscrete_iff_isEmpty, isEmpty_iff]
        intro e
        have hg : G.nodeMark (G₀.src e) = .grey := by
          rcases hMarks (G₀.src e) with hu | hg
          · exact absurd hu (hNone _)
          · exact hg
        exact hGreyIso (G₀.src e) hg e (Or.inl rfl)
      · simp
    | some v =>
      have hvUnm : G.nodeMark v = .unmarked := hS.findNodeByMark_eq_some hq
      have hS1 : (S.updateNodeMark v .red).val.Valid := hS.updateNodeMark v .red
      have hS2 : ((S.updateNodeMark v .red).val.updateRoot v true).val.Valid :=
        hS1.updateRoot v true
      simp only [hq]
      cases hiso : (((S.updateNodeMark v .red).val.updateRoot v true).val.isIsolatedNode v).val with
      | false =>
        have hNotIso : ¬ ∀ e : E, ¬ ((G.setNodeMark v .red).setRoot v true).IsIncident v e := by
          intro hall
          have ht := (hS2.isIsolatedNode_eq_true_iff v).mpr hall
          simp [hiso] at ht
        push Not at hNotIso
        rcases hNotIso with ⟨e, _⟩
        have hRootSome : (((S.updateNodeMark v .red).val.updateRoot v true).val.findRoot).val.isSome
            = true := by
          cases hfr : (((S.updateNodeMark v .red).val.updateRoot v true).val.findRoot).val with
          | none =>
            exfalso
            have hnr := hS2.findRoot_eq_none_iff.mp hfr
            have := hnr v
            simp at this
          | some _ => rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hRootSome]
        refine ⟨?_, fun G' hG' ↦ ?_, ?_⟩
        · simp only [reduceCtorEq, false_iff, HostGraph.isDiscrete_iff_isEmpty]
          exact not_isEmpty_iff.mpr ⟨e⟩
        · cases hG'; exact hStruct
        · have hpos : 1 ≤ unmarkedCount G := by
            unfold unmarkedCount
            exact Finset.card_pos.mpr ⟨v, by simp [hvUnm]⟩
          simp only [IndexedGraphStore.findNodeByMark_cost, IndexedGraphStore.updateNodeMark_cost,
            IndexedGraphStore.updateRoot_cost, IndexedGraphStore.isIsolatedNode_cost,
            IndexedGraphStore.findRoot_cost]
          omega
      | true =>
        have hIso : ∀ e : E, ¬ ((G.setNodeMark v .red).setRoot v true).IsIncident v e :=
          (hS2.isIsolatedNode_eq_true_iff v).mp hiso
        have hS3 := hS2.updateRoot v false
        have hS4 := hS3.updateNodeMark v .grey
        set G4 := (((G.setNodeMark v .red).setRoot v true).setRoot v false).setNodeMark v .grey
        have hEqG4 : G4 = G.setNodeMark v .grey := by
          ext x <;> try rfl
          · by_cases hx : x = v <;> simp [G4, hx]
          · by_cases hx : x = v
            · subst hx
              simp only [G4, HostGraph.setNodeMark_isRoot, HostGraph.setRoot_isRoot, ↓reduceIte]
              exact (hNoRoot x).symm
            · simp [G4, hx]
        have hCnt : unmarkedCount G4 + 1 = unmarkedCount G := by
          rw [hEqG4]
          exact unmarkedCount_setNodeMark_lt G hvUnm (by decide)
        have hRec := ih G₀ G4 (((((S.updateNodeMark v .red).val.updateRoot v true).val.updateRoot
            v false).val.updateNodeMark v .grey).val) hS4 hStruct
          (by intro w; rw [hEqG4]; exact hNoRoot w)
          (by intro w; rw [hEqG4]; by_cases hw : w = v <;> simp [hw, hMarks w])
          (by
            intro w hw e hinc
            rw [hEqG4] at hw
            by_cases hwv : w = v
            · subst hwv
              apply hIso e
              simpa [HostGraph.isIncident_iff, hStruct.1, hStruct.2] using hinc
            · simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte] at hw
              exact hGreyIso w hw e hinc)
          (by omega)
        simp only [↓reduceIte]
        refine ⟨hRec.1, hRec.2.1, ?_⟩
        have hRecCost := hRec.2.2
        dsimp only [G4] at hRecCost hCnt
        simp only [IndexedGraphStore.findNodeByMark_cost, IndexedGraphStore.updateNodeMark_cost,
          IndexedGraphStore.updateRoot_cost, IndexedGraphStore.isIsolatedNode_cost]
        omega

/-- Linear-time correctness and complexity theorem for `is-discrete` under the enhanced GP 2
compiler (`main.tex:154-156`): on every unmarked input host graph `G` with valid
`IndexedGraphStore S`, `runIsDiscreteStore` fails iff `G` is discrete, preserves structure on
success, and runs in at most `22 * |V| + 2` primitive store operations (`O(|V|)`). -/
theorem runIsDiscreteStore_spec {V E NL : Type*} [Fintype V] [DecidableEq V]
    {G : HostGraph V E NL} {S : IndexedGraphStore G}
    (hS : S.Valid) (hIn : G.IsUnmarkedInput) :
    ((runIsDiscreteStore G S).val = none ↔ G.IsDiscrete) ∧
    (∀ G', (runIsDiscreteStore G S).val = some G' → G.SameStructure G') ∧
    (runIsDiscreteStore G S).cost ≤ 22 * Fintype.card V + 2 := by
  have h := runIsDiscreteLoopStore_spec (Fintype.card V + 1) G G S hS
    (HostGraph.SameStructure.refl G)
    (fun v ↦ (hIn.1 v).1)
    (fun v ↦ Or.inl (hIn.1 v).2)
    (fun v hv ↦ by simp [(hIn.1 v).2] at hv)
    (Nat.lt_succ_of_le (unmarkedCount_le_card G))
  refine ⟨h.1, h.2.1, ?_⟩
  have hle := unmarkedCount_le_card G
  exact le_trans h.2.2 (by omega)

end Papers.arxiv_2503_20465
