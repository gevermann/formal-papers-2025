module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Nafar, Michael Römer, Lin Xie, "A
   Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams for Maximum
   Weighted Independent Set Problem", arXiv:2512.15198 (v1), https://arxiv.org/abs/2512.15198v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.WeightedIndependentSet
public import PaperLib.Optimization.DecisionDiagram.Basic
public import PaperLib.Optimization.DecisionDiagram.StateTransition
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Partition.Finpartition

/-!
# Core Definitions for Decision Diagrams, MWISP, and Clustering-Based Ordering

Shared types, dynamic programming carriers, MWISP encodings, and variable-ordering / clustering
definitions for Nafar, Römer, and Xie (`arXiv:2512.15198v1`), built on canonical
`Optimization.DecisionDiagram.MDD`, `Optimization.RecursiveFormulation`, and
`SimpleGraph.maxIndepSetWeight` from `PaperLib`.
-/

public section

namespace Papers.arxiv_2512_15198

open Optimization Optimization.DecisionDiagram

/-! ### Weighted Dynamic Programming Formulations and Relaxed Layer Compilations -/

/-- Weighted binary DP formulation over `n` variables, extending `RecursiveFormulation`. -/
structure DPFormulation (n : ℕ) (State : Type*) (R : Type*)
    extends Optimization.RecursiveFormulation n State where
  /-- Immediate objective reward `g_k(S, d)` earned at layer `k` from state `S` under `d`. -/
  reward : Fin n → State → Bool → R

namespace DPFormulation

/-- Evaluates a prefix of `k` binary decisions (`k ≤ n`) from `dp.initState`. -/
@[expose] def runPrefix {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) :
    (k : ℕ) → k ≤ n → (Fin k → Bool) → State × R × Prop
  | 0, _, _ => (dp.initState, 0, True)
  | k + 1, hk, x =>
      let prev := dp.runPrefix k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)
      let idx : Fin n := ⟨k, hk⟩
      let d := x (Fin.last k)
      (dp.transition idx prev.1 d,
        prev.2.1 + dp.reward idx prev.1 d,
        prev.2.2 ∧ d ∈ dp.feasibleActions idx prev.1)

@[simp] lemma runPrefix_zero {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (h0 : 0 ≤ n) (x : Fin 0 → Bool) :
    dp.runPrefix 0 h0 x = (dp.initState, 0, True) := rfl

@[simp] lemma runPrefix_succ {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (k : ℕ) (hk : k + 1 ≤ n) (x : Fin (k + 1) → Bool) :
    dp.runPrefix (k + 1) hk x =
      let prev := dp.runPrefix k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)
      let idx : Fin n := ⟨k, hk⟩
      let d := x (Fin.last k)
      (dp.transition idx prev.1 d, prev.2.1 + dp.reward idx prev.1 d,
        prev.2.2 ∧ d ∈ dp.feasibleActions idx prev.1) := rfl

/-- Feasible binary assignments `Sol(P)` of `dp`. -/
def feasibleSet {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) : Set (Fin n → Bool) :=
  {x | (dp.runPrefix n le_rfl x).2.2}

@[simp] lemma mem_feasibleSet_iff {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (x : Fin n → Bool) :
    x ∈ dp.feasibleSet ↔ (dp.runPrefix n le_rfl x).2.2 := by rfl

/-- Objective function `z(x)` of `dp`. -/
def objectiveFn {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (x : Fin n → Bool) : R :=
  (dp.runPrefix n le_rfl x).2.1

lemma objectiveFn_def {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (x : Fin n → Bool) :
    dp.objectiveFn x = (dp.runPrefix n le_rfl x).2.1 := by rfl

/-- Evaluates a suffix of `rem` binary decisions starting at layer `start` in state `s`. -/
@[expose] def runSuffix {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) :
    (start : ℕ) → (rem : ℕ) → start + rem ≤ n → State → (Fin rem → Bool) → State × R × Prop
  | _, 0, _, s, _ => (s, 0, True)
  | start, rem + 1, hsr, s, y =>
      let idx : Fin n := ⟨start, Nat.lt_of_lt_of_le (by omega) hsr⟩
      let d := y 0
      let rest := dp.runSuffix (start + 1) rem (by omega)
        (dp.transition idx s d) (fun i ↦ y i.succ)
      (rest.1, dp.reward idx s d + rest.2.1, d ∈ dp.feasibleActions idx s ∧ rest.2.2)

@[simp] lemma runSuffix_zero {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (start : ℕ) (hs : start + 0 ≤ n)
    (s : State) (y : Fin 0 → Bool) :
    dp.runSuffix start 0 hs s y = (s, 0, True) := rfl

@[simp] lemma runSuffix_succ {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R]
    (dp : DPFormulation n State R) (start rem : ℕ) (hsr : start + (rem + 1) ≤ n)
    (s : State) (y : Fin (rem + 1) → Bool) :
    dp.runSuffix start (rem + 1) hsr s y =
      let idx : Fin n := ⟨start, Nat.lt_of_lt_of_le (by omega) hsr⟩
      let d := y 0
      let rest := dp.runSuffix (start + 1) rem (by omega)
        (dp.transition idx s d) (fun i ↦ y i.succ)
      (rest.1, dp.reward idx s d + rest.2.1, d ∈ dp.feasibleActions idx s ∧ rest.2.2) := rfl

/-- Stepwise state dominance at layer `k`: every feasible suffix `y` from `s₁` is feasible from
`s₂` with at least as large stage reward at every future step `j`. -/
def StepDominatesAt {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (k : ℕ) (s₁ s₂ : State) : Prop :=
  ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
    (dp.runSuffix k rem hkr s₁ y).2.2 →
      (dp.runSuffix k rem hkr s₂ y).2.2 ∧
        ∀ j : Fin rem,
          let idx : Fin n := ⟨k + j.1, by omega⟩
          let yPref : Fin j.1 → Bool := fun i ↦ y ⟨i.1, lt_trans i.2 j.2⟩
          dp.reward idx (dp.runSuffix k j.1 (by omega) s₁ yPref).1 (y j) ≤
            dp.reward idx (dp.runSuffix k j.1 (by omega) s₂ yPref).1 (y j)

lemma stepDominatesAt_iff {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (k : ℕ) (s₁ s₂ : State) :
    dp.StepDominatesAt k s₁ s₂ ↔
      ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
        (dp.runSuffix k rem hkr s₁ y).2.2 →
          (dp.runSuffix k rem hkr s₂ y).2.2 ∧
            ∀ j : Fin rem,
              let idx : Fin n := ⟨k + j.1, by omega⟩
              let yPref : Fin j.1 → Bool := fun i ↦ y ⟨i.1, lt_trans i.2 j.2⟩
              dp.reward idx (dp.runSuffix k j.1 (by omega) s₁ yPref).1 (y j) ≤
                dp.reward idx (dp.runSuffix k j.1 (by omega) s₂ yPref).1 (y j) := by rfl

/-- Aggregate suffix state dominance at layer `k` (`hooker2017job`). -/
def DominatesAt {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (k : ℕ) (s₁ s₂ : State) : Prop :=
  ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
    (dp.runSuffix k rem hkr s₁ y).2.2 →
      (dp.runSuffix k rem hkr s₂ y).2.2 ∧
        (dp.runSuffix k rem hkr s₁ y).2.1 ≤ (dp.runSuffix k rem hkr s₂ y).2.1

lemma dominatesAt_iff {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (k : ℕ) (s₁ s₂ : State) :
    dp.DominatesAt k s₁ s₂ ↔
      ∀ (rem : ℕ) (hkr : k + rem ≤ n) (y : Fin rem → Bool),
        (dp.runSuffix k rem hkr s₁ y).2.2 →
          (dp.runSuffix k rem hkr s₂ y).2.2 ∧
            (dp.runSuffix k rem hkr s₁ y).2.1 ≤ (dp.runSuffix k rem hkr s₂ y).2.1 := by rfl

/-- Valid merge operator `merge : State → State → State` for relaxation. -/
def ValidMergeOperator {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (merge : State → State → State) : Prop :=
  ∀ (k : ℕ) (s₁ s₂ : State),
    dp.StepDominatesAt k s₁ (merge s₁ s₂) ∧ dp.StepDominatesAt k s₂ (merge s₁ s₂)

lemma validMergeOperator_iff {n : ℕ} {State : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    (dp : DPFormulation n State R) (merge : State → State → State) :
    dp.ValidMergeOperator merge ↔
      ∀ (k : ℕ) (s₁ s₂ : State),
        dp.StepDominatesAt k s₁ (merge s₁ s₂) ∧ dp.StepDominatesAt k s₂ (merge s₁ s₂) := by rfl

/-- `BuildLayer` state step (Algorithm 1): expands `L` via `rawNextStates` and applies `reduce`
whenever cardinality exceeds `W`. -/
@[expose] def buildLayerStates {n : ℕ} {State : Type*} {R : Type*}
    (dp : DPFormulation n State R) [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) (k : Fin n) (L : Finset State) : Finset State :=
  let next := dp.rawNextStates k L
  if W < next.card then reduce next else next

lemma buildLayerStates_def {n : ℕ} {State : Type*} {R : Type*}
    (dp : DPFormulation n State R) [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) (k : Fin n) (L : Finset State) :
    dp.buildLayerStates W reduce k L =
      if W < (dp.rawNextStates k L).card then reduce (dp.rawNextStates k L)
      else dp.rawNextStates k L := rfl

/-- Top-down DP layer-state compilation (Algorithm 2) for `0 ≤ m ≤ n`. -/
@[expose] def compileTopDownStates {n : ℕ} {State : Type*} {R : Type*}
    (dp : DPFormulation n State R) [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) : (m : ℕ) → m ≤ n → Finset State
  | 0, _ => {dp.initState}
  | m + 1, hm =>
      dp.buildLayerStates W reduce ⟨m, hm⟩
        (dp.compileTopDownStates W reduce m (Nat.le_of_succ_le hm))

@[simp] lemma compileTopDownStates_zero {n : ℕ} {State : Type*} {R : Type*}
    (dp : DPFormulation n State R) [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) (h0 : 0 ≤ n) :
    dp.compileTopDownStates W reduce 0 h0 = {dp.initState} := rfl

@[simp] lemma compileTopDownStates_succ {n : ℕ} {State : Type*} {R : Type*}
    (dp : DPFormulation n State R) [DecidableEq State] (W : ℕ)
    (reduce : Finset State → Finset State) (m : ℕ) (hm : m + 1 ≤ n) :
    dp.compileTopDownStates W reduce (m + 1) hm =
      dp.buildLayerStates W reduce ⟨m, hm⟩
        (dp.compileTopDownStates W reduce m (Nat.le_of_succ_le hm)) := rfl

end DPFormulation

/-- Layered state compilation over `n` variables that is sound for DD relaxation. -/
structure ValidRelaxedLayers {n : ℕ} {State : Type*} {R : Type*}
    [AddCommMonoid R] [Preorder R] [DecidableEq State]
    (dp : DPFormulation n State R) where
  /-- Distinct states retained at each layer `0 ≤ m ≤ n`. -/
  layers : Fin (n + 1) → Finset State
  /-- Unique terminal state at layer `n`. -/
  terminalState : State
  /-- Root layer consists solely of `dp.initState`. -/
  root_eq : layers 0 = {dp.initState}
  /-- Terminal layer consists solely of `terminalState`. -/
  terminal_eq : layers (Fin.last n) = {terminalState}
  /-- Every feasible transition from layer `k` is step-dominated by a state in layer `k + 1`. -/
  step_valid : ∀ (k : Fin n) (s : State), s ∈ layers k.castSucc →
    ∀ d ∈ dp.feasibleActions k s,
      ∃ s' ∈ layers k.succ, dp.StepDominatesAt (k.1 + 1) (dp.transition k s d) s'

/-! ### Maximum Weighted Independent Set Problem (MWISP) -/

/-- Total vertex weight `∑_{v ∈ I} w(v)` of a vertex subset `I : Finset V`. -/
@[expose] def mwispWeight {V : Type*} (w : V → ℕ) (I : Finset V) : ℕ :=
  ∑ v ∈ I, w v

/-- Vertex subset selected by binary assignment `x : Fin n → Bool` under ordering `σ`. -/
@[expose] def selectionOfOrder {V : Type*} [DecidableEq V] {n : ℕ}
    (σ : Fin n ≃ V) (x : Fin n → Bool) : Finset V :=
  (Finset.univ.filter (fun i : Fin n ↦ x i = true)).image σ

/-- Feasible binary assignments for MWISP along variable ordering `σ : Fin n ≃ V`. -/
def mwispFeasibleSet {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (σ : Fin n ≃ V) : Set (Fin n → Bool) :=
  {x | G.IsIndepSet (selectionOfOrder σ x : Set V)}

@[simp] lemma mem_mwispFeasibleSet_iff {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (σ : Fin n ≃ V) (x : Fin n → Bool) :
    x ∈ mwispFeasibleSet G σ ↔ G.IsIndepSet (selectionOfOrder σ x : Set V) := by rfl

/-- Objective function for MWISP along variable ordering `σ : Fin n ≃ V`. -/
@[expose] def mwispObjectiveFn {V : Type*} [DecidableEq V] {n : ℕ}
    (w : V → ℕ) (σ : Fin n ≃ V) (x : Fin n → Bool) : ℕ :=
  mwispWeight w (selectionOfOrder σ x)

/-- DP formulation of MWISP along variable ordering `σ : Fin n ≃ V` (Section 2.1). -/
@[expose] def mwispDP {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) :
    DPFormulation n (Finset V) ℕ where
  initState := Finset.univ
  feasibleActions k S := if σ k ∈ S then {false, true} else {false}
  transition k S d := if d then (S.erase (σ k)) \ G.neighborFinset (σ k) else S.erase (σ k)
  reward k _ d := if d then w (σ k) else 0

/-- `SortObj` (SO) layer relaxation operator (Section 4, line 405). -/
noncomputable def sortObjRelax {V : Type*} [DecidableEq V] (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) : Finset (Finset V) :=
  if L.card ≤ W then L
  else
    let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
    (sorted.take (W - 1)).toFinset ∪ {(sorted.drop (W - 1)).foldl (· ∪ ·) ∅}

lemma sortObjRelax_def {V : Type*} [DecidableEq V] (W : ℕ) (score : Finset V → ℕ)
    (L : Finset (Finset V)) :
    sortObjRelax W score L =
      if L.card ≤ W then L
      else
        let sorted := L.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
        (sorted.take (W - 1)).toFinset ∪ {(sorted.drop (W - 1)).foldl (· ∪ ·) ∅} := by rfl

/-- Set of independent-set completions contained in state `S : Finset V`. -/
def mwispCompletions {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set (Finset V) :=
  {I | (I : Set V) ⊆ S ∧ G.IsIndepSet (I : Set V)}

@[simp] lemma mem_mwispCompletions_iff {V : Type*} (G : SimpleGraph V) (S I : Finset V) :
    I ∈ mwispCompletions G S ↔ (I : Set V) ⊆ S ∧ G.IsIndepSet (I : Set V) := by rfl

/-- Two MWISP states `S` and `S'` are equivalent if they admit identical completions (Def. 1). -/
def IsMWISPEquivalentStates {V : Type*} (G : SimpleGraph V) (S S' : Finset V) : Prop :=
  mwispCompletions G S = mwispCompletions G S'

lemma isMWISPEquivalentStates_iff {V : Type*} (G : SimpleGraph V) (S S' : Finset V) :
    IsMWISPEquivalentStates G S S' ↔ mwispCompletions G S = mwispCompletions G S' := by rfl

/-- A layer is reduced if no two distinct nodes carry equivalent states (Def. 1). -/
def IsReducedMWISPLayer {V : Type*} (G : SimpleGraph V) {α : Type*} (stateOf : α → Finset V) :
    Prop :=
  ∀ u v : α, IsMWISPEquivalentStates G (stateOf u) (stateOf v) → u = v

lemma isReducedMWISPLayer_iff {V : Type*} (G : SimpleGraph V) {α : Type*}
    (stateOf : α → Finset V) :
    IsReducedMWISPLayer G stateOf ↔
      ∀ u v : α, IsMWISPEquivalentStates G (stateOf u) (stateOf v) → u = v := by rfl

/-- Unfixed vertices remaining after the first `m` layers under variable ordering `σ`. -/
@[expose] def unfixedVars {V : Type*} [DecidableEq V] {n : ℕ} (σ : Fin n ≃ V) (m : ℕ) :
    Finset V :=
  (Finset.univ.filter (fun j : Fin n ↦ m ≤ j.1)).image σ

/-! ### MIN Variable Ordering and Pick-and-Sort Criterion -/

/-- MIN heuristic score of vertex `v` at layer `L`: number of states `S ∈ L` containing `v`. -/
@[expose] def minHeuristicScore {V : Type*} [DecidableEq V]
    (L : Finset (Finset V)) (v : V) : ℕ :=
  (L.filter (fun S ↦ v ∈ S)).card

/-- Selects a vertex from nonempty candidate set `U` minimizing `minHeuristicScore L`. -/
@[expose] def minSelectVar {V : Type*} [DecidableEq V] [LinearOrder V]
    (L : Finset (Finset V)) (U : Finset V) (hU : U.Nonempty) : V :=
  let m := (U.image (minHeuristicScore L)).min' (hU.image _)
  (U.filter (fun v ↦ minHeuristicScore L v = m)).min' (by
    obtain ⟨u, hu, hmu⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (U.image (minHeuristicScore L)) (hU.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmu⟩⟩)

/-- Sorting criterion for Pick-and-Sort batches: `byWeight` (`PaS`) or `byHeuristic` (`PaS-VO`). -/
inductive PaSSortCriterion where
  | byWeight
  | byHeuristic
  deriving DecidableEq

end Papers.arxiv_2512_15198
