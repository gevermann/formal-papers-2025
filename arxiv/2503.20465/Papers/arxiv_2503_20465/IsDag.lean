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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Case Study 1: Recognising Acyclic Graphs (`is-dag`)

Formalizes Section 6 of Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, `main.tex:186-257`):

- **Exact GP 2 program** `(init; DFS!; try unroot else break)!; Check` with rules `init`,
  `next_edge`, `move`, `ignore`, `set_flag`, `loop`, `back`, `unroot`, and `flag`
  (`main.tex:232-242`).
- **Invariants (`main.tex:214`)**:
  - At most one root exists throughout execution (`isDag_atMostOneRoot`).
  - Every `red` node admits a directed path to the current `red` root (`isDag_red_path_to_root`);
    hence finding an outgoing edge from the root to a `red` node witnesses a directed cycle.
- **Monotone marks & linear step bound (`main.tex:248`)**:
  - Every rule other than `flag` (invoked at most once in `Check`) strictly advances node/edge
    marks along a strict partial order (`grey < red < {blue, green}`,
    `unmarked < red < dashed < blue`), so no node or edge is ever remarked to a previously held
    mark, bounding every execution by `2 * |V| + 3 * |E| + 2` steps.
- **Full correctness (`main.tex:199-206, 242`)**:
  - For ANY finite host graph (unbounded node degree, possibly disconnected, parallel edges and
    self-loops permitted) satisfying `IsGreyUnmarkedInput`, `is-dag` terminates, succeeds iff
    `G.IsAcyclic` (`Relation.Acyclic G.toDigraph.Adj`), and on success outputs a structurally
    isomorphic host graph preserving labels.
- **Linear-time `IndexedGraphStore` evaluator (`main.tex:246-248`)**:
  - `runIsDagStore` executes every rule using `O(1)` bucket lookups and updates on
    `IndexedGraphStore`, proving exact correctness and a strict linear operation bound
    `≤ 24 * |V| + 36 * |E| + 20`.

## Main definitions

- `IsDagMode`, `IsDagState`, `IsDagStep`, `IsDagExec`: nondeterministic operational semantics
  of `is-dag`.
- `isDagNodeRank`, `isDagEdgeRank`, `isDagPotential`: monotone mark ranks and potential.
- `runIsDagStore`: concrete `IndexedGraphStore`-backed linear-time evaluator of `is-dag`.

## Main results

- `isDagStep_marks_monotone`, `isDagStep_potential_lt`, `isDagStep_terminating`: monotonicity
  of node/edge marks and termination in `≤ 2 * |V| + 3 * |E| + 2` steps.
- `isDag_atMostOneRoot`, `isDag_red_path_to_root`: the two structural invariants from
  `main.tex:214`.
- `isDagExec_correct`: soundness, completeness, and structural preservation for all
  nondeterministic executions.
- `runIsDagStore_spec`: correctness and `O(|V| + |E|)` primitive-operation bound under the
  enhanced compiler.
-/

public section

namespace Papers.arxiv_2503_20465

/-- Control location of the GP 2 program `is-dag` (`main.tex:232-242`). -/
inductive IsDagMode (V E : Type*) : Type _
  | outer
  | dfs
  | afterNextEdge (r : V) (e : E)
  | halted
  deriving DecidableEq

/-- Full configuration of `is-dag`: current host graph and control location. -/
@[ext]
structure IsDagState (V E NL : Type*) where
  /-- Current host graph. -/
  graph : HostGraph V E NL
  /-- Current control location. -/
  mode : IsDagMode V E

/-- Exact nondeterministic GP 2 rule transition relation of `is-dag` (`main.tex:232-242`), with
one constructor for every rule (`init`, `next_edge`, `move`, `ignore`, `set_flag`, `loop`,
`back`, `unroot`) plus loop exit transitions (`haltOnFlag`, `outerDone`). -/
inductive IsDagStep {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    IsDagState V E NL → IsDagState V E NL → Prop
  | init (G : HostGraph V E NL) (v : V)
      (hGrey : G.nodeMark v = .grey) (hNoRoot : G.isRoot v = false) :
      IsDagStep ⟨G, .outer⟩ ⟨(G.setRoot v true).setNodeMark v .red, .dfs⟩
  | outerDone (G : HostGraph V E NL)
      (hNoGrey : ∀ v : V, G.nodeMark v ≠ .grey) :
      IsDagStep ⟨G, .outer⟩ ⟨G, .halted⟩
  | nextEdge (G : HostGraph V E NL) (r : V) (e : E)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hEdge : G.edgeMark e = .unmarked)
      (hOut : G.edgeOrientation r e = some .outgoing) :
      IsDagStep ⟨G, .dfs⟩ ⟨G.setEdgeMark e .red, .afterNextEdge r e⟩
  | move (G : HostGraph V E NL) (r : V) (e : E)
      (hGrey : G.nodeMark (G.tgt e) = .grey) :
      IsDagStep ⟨G, .afterNextEdge r e⟩
        ⟨((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.tgt e) true).setNodeMark
          (G.tgt e) .red), .dfs⟩
  | ignore (G : HostGraph V E NL) (r : V) (e : E)
      (hBlue : G.nodeMark (G.tgt e) = .blue) :
      IsDagStep ⟨G, .afterNextEdge r e⟩ ⟨G.setEdgeMark e .blue, .dfs⟩
  | setFlag (G : HostGraph V E NL) (r : V) (e : E)
      (hRed : G.nodeMark (G.tgt e) = .red) :
      IsDagStep ⟨G, .afterNextEdge r e⟩ ⟨G.setNodeMark r .green, .dfs⟩
  | loop (G : HostGraph V E NL) (r : V) (e : E)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoOut : ∀ f : E, ¬ (G.edgeMark f = .unmarked ∧ G.edgeOrientation r f = some .outgoing))
      (hLoop : G.edgeOrientation r e = some .loop) :
      IsDagStep ⟨G, .dfs⟩ ⟨G.setNodeMark r .green, .dfs⟩
  | back (G : HostGraph V E NL) (r : V) (e : E)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoOut : ∀ f : E, ¬ (G.edgeMark f = .unmarked ∧ G.edgeOrientation r f = some .outgoing))
      (hNoLoop : ∀ f : E, G.edgeOrientation r f ≠ some .loop)
      (hDash : G.edgeMark e = .dashed)
      (hIn : G.edgeOrientation r e = some .incoming)
      (hParentRed : G.nodeMark (G.src e) = .red) :
      IsDagStep ⟨G, .dfs⟩
        ⟨((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot (G.src e) true),
          .dfs⟩
  | unroot (G : HostGraph V E NL) (r : V)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoOut : ∀ f : E, ¬ (G.edgeMark f = .unmarked ∧ G.edgeOrientation r f = some .outgoing))
      (hNoLoop : ∀ f : E, G.edgeOrientation r f ≠ some .loop)
      (hNoDash : ∀ f : E, ¬ (G.edgeMark f = .dashed ∧ G.edgeOrientation r f = some .incoming)) :
      IsDagStep ⟨G, .dfs⟩ ⟨(G.setRoot r false).setNodeMark r .blue, .outer⟩
  | haltOnFlag (G : HostGraph V E NL) (r : V)
      (hRoot : G.isRoot r = true) (hGreen : G.nodeMark r = .green) :
      IsDagStep ⟨G, .dfs⟩ ⟨G, .halted⟩

/-- Big-step nondeterministic execution of `is-dag` (`main.tex:199-206, 242`), ending with the
`Check` (`flag`) test: returns `none` iff a `green` flag exists, else `some G'`. -/
inductive IsDagExec {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    HostGraph V E NL → Option (HostGraph V E NL) → Prop
  | fail (G G' : HostGraph V E NL)
      (hRun : Relation.ReflTransGen IsDagStep ⟨G, .outer⟩ ⟨G', .halted⟩)
      (hFlag : ∃ v : V, G'.nodeMark v = .green) :
      IsDagExec G none
  | succeed (G G' : HostGraph V E NL)
      (hRun : Relation.ReflTransGen IsDagStep ⟨G, .outer⟩ ⟨G', .halted⟩)
      (hNoFlag : ∀ v : V, G'.nodeMark v ≠ .green) :
      IsDagExec G (some G')

/-! ### Monotone Mark Ranks, Potential, and Linear Step Bound (`main.tex:248`) -/

/-- Strict node-mark progression rank in `is-dag`: `grey (0) < red (1) < {blue, green} (2)`. -/
@[expose]
def isDagNodeRank : NodeMark → ℕ
  | .grey => 0
  | .red => 1
  | .blue => 2
  | .green => 2
  | .unmarked => 0

/-- Strict edge-mark progression rank in `is-dag`:
`unmarked (0) < red (1) < dashed (2) < blue (3)`. -/
@[expose]
def isDagEdgeRank : EdgeMark → ℕ
  | .unmarked => 0
  | .red => 1
  | .dashed => 2
  | .blue => 3
  | .green => 3

/-- Potential function measuring total mark progress plus halt indicator (`≤ 2|V| + 3|E| + 1`). -/
@[expose]
def isDagPotential {V E NL : Type*} [Fintype V] [Fintype E] (st : IsDagState V E NL) : ℕ :=
  (∑ v : V, isDagNodeRank (st.graph.nodeMark v)) +
  (∑ e : E, isDagEdgeRank (st.graph.edgeMark e)) +
  (match st.mode with | .halted => 1 | _ => 0)

/-- Upper bound on `isDagPotential`: at most `2 * |V| + 3 * |E| + 1`. -/
theorem isDagPotential_le {V E NL : Type*} [Fintype V] [Fintype E] (st : IsDagState V E NL) :
    isDagPotential st ≤ 2 * Fintype.card V + 3 * Fintype.card E + 1 := by
  unfold isDagPotential
  have hv : ∑ v : V, isDagNodeRank (st.graph.nodeMark v) ≤ 2 * Fintype.card V := by
    calc ∑ v : V, isDagNodeRank (st.graph.nodeMark v)
        ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by cases st.graph.nodeMark v <;> decide
      _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have he : ∑ e : E, isDagEdgeRank (st.graph.edgeMark e) ≤ 3 * Fintype.card E := by
    calc ∑ e : E, isDagEdgeRank (st.graph.edgeMark e)
        ≤ ∑ _e : E, 3 := Finset.sum_le_sum fun e _ ↦ by cases st.graph.edgeMark e <;> decide
      _ = 3 * Fintype.card E := by simp [Nat.mul_comm]
  have hm : (match st.mode with | .halted => 1 | _ => 0) ≤ 1 := by
    cases st.mode <;> simp
  cases h : st.mode <;> simp only [h] at hm ⊢ <;> omega

private theorem sum_update_lt {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a : α) (val : ℕ) (h : f a < val) :
    ∑ x : α, f x < ∑ x : α, Function.update f a val x := by
  have h1 : ∑ x : α, f x = f a + ∑ x ∈ Finset.univ.erase a, f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  have h2 : ∑ x : α, Function.update f a val x = val + ∑ x ∈ Finset.univ.erase a, f x := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update f a val) (Finset.mem_univ a)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  omega

/-- Monotonicity of node and edge marks along every `is-dag` transition (`main.tex:248`): no node
or edge is ever remarked to a strictly smaller rank. -/
theorem isDagStep_marks_monotone {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {st₁ st₂ : IsDagState V E NL} (hStep : IsDagStep st₁ st₂)
    (hEdgeRed : ∀ r e, st₁.mode = .afterNextEdge r e → st₁.graph.edgeMark e = .red)
    (hRootRed : ∀ r e, st₁.mode = .afterNextEdge r e → st₁.graph.nodeMark r = .red) :
    (∀ v : V, isDagNodeRank (st₁.graph.nodeMark v) ≤ isDagNodeRank (st₂.graph.nodeMark v)) ∧
    (∀ e : E, isDagEdgeRank (st₁.graph.edgeMark e) ≤ isDagEdgeRank (st₂.graph.edgeMark e)) := by
  cases hStep with
  | init G v hGrey _ =>
    refine ⟨fun w ↦ ?_, fun _ ↦ le_rfl⟩
    by_cases hw : w = v
    · subst hw; simp [hGrey, isDagNodeRank]
    · simp [hw]
  | outerDone _ _ => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | nextEdge G r e _ _ hEdge _ =>
    refine ⟨fun _ ↦ le_rfl, fun f ↦ ?_⟩
    by_cases hf : f = e
    · subst hf; simp [hEdge, isDagEdgeRank]
    · simp [hf]
  | move G r e hGrey =>
    have heRed : G.edgeMark e = .red := hEdgeRed r e rfl
    refine ⟨fun w ↦ ?_, fun f ↦ ?_⟩
    · by_cases hw : w = G.tgt e
      · subst hw; simp [hGrey, isDagNodeRank]
      · simp [hw]
    · by_cases hf : f = e
      · subst hf; simp [heRed, isDagEdgeRank]
      · simp [hf]
  | ignore G r e _ =>
    have heRed : G.edgeMark e = .red := hEdgeRed r e rfl
    refine ⟨fun _ ↦ le_rfl, fun f ↦ ?_⟩
    by_cases hf : f = e
    · subst hf; simp [heRed, isDagEdgeRank]
    · simp [hf]
  | setFlag G r e _ =>
    have hrRed : G.nodeMark r = .red := hRootRed r e rfl
    refine ⟨fun w ↦ ?_, fun _ ↦ le_rfl⟩
    by_cases hw : w = r
    · subst hw; simp [hrRed, isDagNodeRank]
    · simp [hw]
  | loop G r _ _ hRed _ _ =>
    refine ⟨fun w ↦ ?_, fun _ ↦ le_rfl⟩
    by_cases hw : w = r
    · subst hw; simp [hRed, isDagNodeRank]
    · simp [hw]
  | back G r e _ hRed _ _ hDash _ _ =>
    refine ⟨fun w ↦ ?_, fun f ↦ ?_⟩
    · by_cases hw : w = r
      · subst hw; simp [hRed, isDagNodeRank]
      · simp [hw]
    · by_cases hf : f = e
      · subst hf; simp [hDash, isDagEdgeRank]
      · simp [hf]
  | unroot G r _ hRed _ _ _ =>
    refine ⟨fun w ↦ ?_, fun _ ↦ le_rfl⟩
    by_cases hw : w = r
    · subst hw; simp [hRed, isDagNodeRank]
    · simp [hw]
  | haltOnFlag _ _ _ _ => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Every `is-dag` step strictly increases `isDagPotential` (`main.tex:248`). -/
theorem isDagStep_potential_lt {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {st₁ st₂ : IsDagState V E NL} (hStep : IsDagStep st₁ st₂)
    (hEdgeRed : ∀ r e, st₁.mode = .afterNextEdge r e → st₁.graph.edgeMark e = .red)
    (hRootRed : ∀ r e, st₁.mode = .afterNextEdge r e → st₁.graph.nodeMark r = .red) :
    isDagPotential st₁ < isDagPotential st₂ := by
  have ⟨hMonoV, hMonoE⟩ := isDagStep_marks_monotone hStep hEdgeRed hRootRed
  have hLeV : ∑ v : V, isDagNodeRank (st₁.graph.nodeMark v) ≤
      ∑ v : V, isDagNodeRank (st₂.graph.nodeMark v) :=
    Finset.sum_le_sum fun v _ ↦ hMonoV v
  have hLeE : ∑ e : E, isDagEdgeRank (st₁.graph.edgeMark e) ≤
      ∑ e : E, isDagEdgeRank (st₂.graph.edgeMark e) :=
    Finset.sum_le_sum fun e _ ↦ hMonoE e
  cases hStep with
  | init G v hGrey _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank (((G.setRoot v true).setNodeMark v .red).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank (((G.setRoot v true).setNodeMark v .red).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) v 1 := by
        ext w; by_cases hw : w = v <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ v 1 (by simp [hGrey, isDagNodeRank])
    omega
  | outerDone G _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    omega
  | nextEdge G r e _ _ hEdge _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have he : ∑ f : E, isDagEdgeRank (G.edgeMark f) <
        ∑ f : E, isDagEdgeRank ((G.setEdgeMark e .red).edgeMark f) := by
      have heq : (fun f ↦ isDagEdgeRank ((G.setEdgeMark e .red).edgeMark f)) =
          Function.update (fun f ↦ isDagEdgeRank (G.edgeMark f)) e 1 := by
        ext f; by_cases hf : f = e <;> simp [hf, isDagEdgeRank]
      rw [heq]; exact sum_update_lt _ e 1 (by simp [hEdge, isDagEdgeRank])
    omega
  | move G r e hGrey =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank (((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.tgt e)
          true).setNodeMark (G.tgt e) .red).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank (((((G.setEdgeMark e .dashed).setRoot r false).setRoot
            (G.tgt e) true).setNodeMark (G.tgt e) .red).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) (G.tgt e) 1 := by
        ext w; by_cases hw : w = G.tgt e <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ (G.tgt e) 1 (by simp [hGrey, isDagNodeRank])
    omega
  | ignore G r e _ =>
    have heRed : G.edgeMark e = .red := hEdgeRed r e rfl
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have he : ∑ f : E, isDagEdgeRank (G.edgeMark f) <
        ∑ f : E, isDagEdgeRank ((G.setEdgeMark e .blue).edgeMark f) := by
      have heq : (fun f ↦ isDagEdgeRank ((G.setEdgeMark e .blue).edgeMark f)) =
          Function.update (fun f ↦ isDagEdgeRank (G.edgeMark f)) e 3 := by
        ext f; by_cases hf : f = e <;> simp [hf, isDagEdgeRank]
      rw [heq]; exact sum_update_lt _ e 3 (by simp [heRed, isDagEdgeRank])
    omega
  | setFlag G r e _ =>
    have hrRed : G.nodeMark r = .red := hRootRed r e rfl
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank ((G.setNodeMark r .green).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank ((G.setNodeMark r .green).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) r 2 := by
        ext w; by_cases hw : w = r <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ r 2 (by simp [hrRed, isDagNodeRank])
    omega
  | loop G r _ _ hRed _ _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank ((G.setNodeMark r .green).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank ((G.setNodeMark r .green).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) r 2 := by
        ext w; by_cases hw : w = r <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ r 2 (by simp [hRed, isDagNodeRank])
    omega
  | back G r e _ hRed _ _ _ _ _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r
          .blue).setRoot (G.src e) true).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r
            .blue).setRoot (G.src e) true).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) r 2 := by
        ext w; by_cases hw : w = r <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ r 2 (by simp [hRed, isDagNodeRank])
    omega
  | unroot G r _ hRed _ _ _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    have hv : ∑ w : V, isDagNodeRank (G.nodeMark w) <
        ∑ w : V, isDagNodeRank (((G.setRoot r false).setNodeMark r .blue).nodeMark w) := by
      have heq : (fun w ↦ isDagNodeRank (((G.setRoot r false).setNodeMark r .blue).nodeMark w)) =
          Function.update (fun w ↦ isDagNodeRank (G.nodeMark w)) r 2 := by
        ext w; by_cases hw : w = r <;> simp [hw, isDagNodeRank]
      rw [heq]; exact sum_update_lt _ r 2 (by simp [hRed, isDagNodeRank])
    omega
  | haltOnFlag G _ _ _ =>
    dsimp only [isDagPotential] at hLeV hLeE ⊢
    omega

/-! ### Directed DFS Stack Invariant & Correctness (`main.tex:199-242`) -/

/-- Directed DFS stack invariant for `is-dag`: `parents : List (V × E)` stores the path of
`(parent, dashedEdge)` pairs whose directed `dashed` edges lead into the current root `r`. -/
private structure IsDagStack {V E NL : Type*} (G₀ G : HostGraph V E NL) (r : V)
    (parents : List (V × E)) : Prop where
  uRoot : G.UniqueRoot r
  rRed : G.nodeMark r = .red
  noGreen : ∀ v : V, G.nodeMark v ≠ .green
  parProp : ∀ p ∈ parents, G.nodeMark p.1 = .red ∧ G.edgeMark p.2 = .dashed
  redIff : ∀ v : V, G.nodeMark v = .red ↔ v = r ∨ ∃ p ∈ parents, p.1 = v
  dashIff : ∀ e : E, G.edgeMark e = .dashed ↔ ∃ p ∈ parents, p.2 = e
  nodupV : (parents.map Prod.fst).Nodup
  notMemR : r ∉ parents.map Prod.fst
  nodupE : (parents.map Prod.snd).Nodup
  chain :
    match parents with
    | [] => True
    | (p, e) :: rest =>
        G.src e = p ∧ G.tgt e = r ∧
        (∀ i : ℕ, (hi : i + 1 < ((p, e) :: rest).length) →
          let cur := ((p, e) :: rest)[i]'(by omega)
          let nxt := ((p, e) :: rest)[i + 1]'hi
          G.src nxt.2 = nxt.1 ∧ G.tgt nxt.2 = cur.1)
  pathToRoot : ∀ v : V, G.nodeMark v = .red → Relation.ReflTransGen G₀.toDigraph.Adj v r

/-- Full inductive invariant preserved by every `IsDagStep`. -/
private structure IsDagInv {V E NL : Type*} [DecidableEq V]
    (G₀ : HostGraph V E NL) (st : IsDagState V E NL) : Prop where
  sameStruct : G₀.SameStructure st.graph
  sameLabel : st.graph.nodeLabel = G₀.nodeLabel
  noUnmarkedNode : ∀ v : V, st.graph.nodeMark v ≠ .unmarked
  noGreenEdge : ∀ e : E, st.graph.edgeMark e ≠ .green
  loopUnmarked : ∀ e : E, st.graph.src e = st.graph.tgt e → st.graph.edgeMark e = .unmarked
  blueEdgeTarget : ∀ e : E, st.graph.edgeMark e = .blue →
    st.graph.nodeMark (st.graph.tgt e) = .blue
  blueOrder : ∃ (fin : V → ℕ) (bound : ℕ),
    (∀ v : V, st.graph.nodeMark v = .blue → fin v < bound) ∧
    (∀ u v : V, st.graph.nodeMark u = .blue → G₀.toDigraph.Adj u v →
      st.graph.nodeMark v = .blue ∧ fin v < fin u)
  greenCycle : (∃ v : V, st.graph.nodeMark v = .green) → ¬ G₀.IsAcyclic
  modeInv :
    match st.mode with
    | .outer =>
        st.graph.NoRoot ∧
        (∀ v : V, st.graph.nodeMark v ≠ .red) ∧
        (∀ v : V, st.graph.nodeMark v ≠ .green) ∧
        (∀ e : E, st.graph.edgeMark e ≠ .red) ∧
        (∀ e : E, st.graph.edgeMark e ≠ .dashed)
    | .dfs =>
        (∃ r : V, st.graph.UniqueRoot r ∧ st.graph.nodeMark r = .green) ∨
        ((∀ e : E, st.graph.edgeMark e ≠ .red) ∧
          ∃ (r : V) (parents : List (V × E)), IsDagStack G₀ st.graph r parents)
    | .afterNextEdge r e =>
        st.graph.edgeMark e = .red ∧
        (∀ f : E, st.graph.edgeMark f = .red → f = e) ∧
        st.graph.edgeOrientation r e = some .outgoing ∧
        ∃ parents : List (V × E), IsDagStack G₀ st.graph r parents
    | .halted =>
        st.graph.AtMostOneRoot ∧
        ((∃ v : V, st.graph.nodeMark v = .green) ∨ (∀ v : V, st.graph.nodeMark v = .blue))

private theorem isDagInv_init {V E NL : Type*} [DecidableEq V]
    {G₀ : HostGraph V E NL} (hIn : G₀.IsGreyUnmarkedInput) :
    IsDagInv G₀ ⟨G₀, .outer⟩ where
  sameStruct := HostGraph.SameStructure.refl G₀
  sameLabel := rfl
  noUnmarkedNode v := by simp [(hIn.1 v).2]
  noGreenEdge e := by simp [hIn.2 e]
  loopUnmarked e _ := hIn.2 e
  blueEdgeTarget e he := by simp [hIn.2 e] at he
  blueOrder := ⟨fun _ ↦ 0, 0, fun v hv ↦ by simp [(hIn.1 v).2] at hv,
    fun u _ hu _ ↦ by simp [(hIn.1 u).2] at hu⟩
  greenCycle := by rintro ⟨v, hv⟩; simp [(hIn.1 v).2] at hv
  modeInv := ⟨fun v ↦ (hIn.1 v).1, fun v ↦ by simp [(hIn.1 v).2],
    fun v ↦ by simp [(hIn.1 v).2], fun e ↦ by simp [hIn.2 e], fun e ↦ by simp [hIn.2 e]⟩

private theorem isDag_pop_blueOrder {V E NL : Type*} [DecidableEq V]
    {G₀ G : HostGraph V E NL} {r : V} {parents : List (V × E)}
    (hStruct : G₀.SameStructure G)
    (hNoGreenEdge : ∀ e : E, G.edgeMark e ≠ .green)
    (hNoRedEdge : ∀ e : E, G.edgeMark e ≠ .red)
    (hBlueTgt : ∀ e : E, G.edgeMark e = .blue → G.nodeMark (G.tgt e) = .blue)
    (hBlueOrder : ∃ (fin : V → ℕ) (bound : ℕ),
      (∀ v : V, G.nodeMark v = .blue → fin v < bound) ∧
      (∀ u v : V, G.nodeMark u = .blue → G₀.toDigraph.Adj u v →
        G.nodeMark v = .blue ∧ fin v < fin u))
    (hStk : IsDagStack G₀ G r parents)
    (hNoOut : ∀ f : E, ¬ (G.edgeMark f = .unmarked ∧ G.edgeOrientation r f = some .outgoing))
    (hNoLoop : ∀ f : E, G.edgeOrientation r f ≠ some .loop) :
    ∃ (fin' : V → ℕ) (bound' : ℕ),
      (∀ v : V, (G.setNodeMark r .blue).nodeMark v = .blue → fin' v < bound') ∧
      (∀ u v : V, (G.setNodeMark r .blue).nodeMark u = .blue → G₀.toDigraph.Adj u v →
        (G.setNodeMark r .blue).nodeMark v = .blue ∧ fin' v < fin' u) := by
  rcases hBlueOrder with ⟨fin, bound, hBnd, hOrd⟩
  refine ⟨Function.update fin r bound, bound + 1, ?_, ?_⟩
  · intro v hv
    by_cases hvr : v = r
    · subst hvr; simp
    · simp only [HostGraph.setNodeMark_nodeMark, hvr, ↓reduceIte] at hv
      have := hBnd v hv
      simp [hvr]; omega
  · intro u v hu hadj
    by_cases hur : u = r
    · subst hur
      rw [hStruct.toDigraph_eq] at hadj
      rcases hadj with ⟨e, hs, ht⟩
      have hne : G.tgt e ≠ u := by
        intro hEq
        apply hNoLoop e
        rw [HostGraph.edgeOrientation_eq_loop_iff]
        exact ⟨hs, hEq⟩
      have hout : G.edgeOrientation u e = some .outgoing := by
        rw [HostGraph.edgeOrientation_eq_outgoing_iff]
        exact ⟨hs, hne⟩
      have hNotUnm : G.edgeMark e ≠ .unmarked := fun h ↦ hNoOut e ⟨h, hout⟩
      have hNotDash : G.edgeMark e ≠ .dashed := by
        intro hd
        rcases (hStk.dashIff e).mp hd with ⟨p, hp, rfl⟩
        have hSrcEq : G.src p.2 = p.1 := by
          cases parents with
          | nil => simp at hp
          | cons q rest =>
            rcases q with ⟨q₁, q₂⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hStk.chain.1
            · rcases List.mem_iff_getElem.mp hp' with ⟨j, hj, rfl⟩
              exact (hStk.chain.2.2 j (by simp; omega)).1
        have hp1 : p.1 = u := hSrcEq.symm.trans hs
        exact hStk.notMemR (List.mem_map.mpr ⟨p, hp, hp1⟩)
      have hBlueE : G.edgeMark e = .blue := by
        cases hm : G.edgeMark e with
        | unmarked => exact absurd hm hNotUnm
        | dashed => exact absurd hm hNotDash
        | red => exact absurd hm (hNoRedEdge e)
        | green => exact absurd hm (hNoGreenEdge e)
        | blue => rfl
      have hvBlue : G.nodeMark v = .blue := ht ▸ hBlueTgt e hBlueE
      have hvr : v ≠ u := ht ▸ hne
      have hvLt : fin v < bound := hBnd v hvBlue
      refine ⟨by simp [hvr, hvBlue], by simp [hvr, hvLt]⟩
    · simp only [HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte] at hu
      have ⟨hvBlue, hlt⟩ := hOrd u v hu hadj
      have hvr : v ≠ r := by
        rintro rfl
        rw [hStk.rRed] at hvBlue
        exact NodeMark.noConfusion hvBlue
      refine ⟨by simp [hvr, hvBlue], by simp [hur, hvr, hlt]⟩

private theorem isDagInv_step {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st₁ st₂ : IsDagState V E NL}
    (hInv : IsDagInv G₀ st₁) (hStep : IsDagStep st₁ st₂) :
    IsDagInv G₀ st₂ := by
  rcases hInv with ⟨hStruct, hLabel, hNoUnm, hNoGrE, hLoopUnm, hBlueTgt, hBlueOrd, hGrCyc, hMode⟩
  cases hStep <;> dsimp only at *
  case init G v hGrey hNoRoot =>
    rcases hMode with ⟨hNoRoots, hNoRed, hNoGreen, hNoRedE, hNoDashE⟩
    refine ⟨hStruct, hLabel, ?_, hNoGrE, hLoopUnm, ?_, ?_, ?_, Or.inr ⟨hNoRedE, v, [], ?_⟩⟩
    · intro w; by_cases hw : w = v <;> simp [hw, hNoUnm w]
    · intro e he
      have hb := hBlueTgt e he
      have hne : G.tgt e ≠ v := by rintro hEq; rw [hEq, hGrey] at hb; exact NodeMark.noConfusion hb
      simp [hne, hb]
    · rcases hBlueOrd with ⟨fin, bound, hBnd, hOrd⟩
      refine ⟨fin, bound, fun w hw ↦ ?_, fun u w hu hadj ↦ ?_⟩
      · have hwv : w ≠ v := by rintro rfl; simp at hw
        simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte] at hw
        exact hBnd w hw
      · have huv : u ≠ v := by rintro rfl; simp at hu
        simp only [HostGraph.setNodeMark_nodeMark, huv, ↓reduceIte] at hu
        have ⟨hwB, hlt⟩ := hOrd u w hu hadj
        have hwv : w ≠ v := by rintro rfl; rw [hGrey] at hwB; exact NodeMark.noConfusion hwB
        exact ⟨by simp [hwv, hwB], hlt⟩
    · rintro ⟨w, hw⟩
      have hwv : w ≠ v := by rintro rfl; simp at hw
      simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte] at hw
      exact absurd hw (hNoGreen w)
    · refine ⟨?_, by simp, ?_, fun _ hp ↦ by simp at hp, ?_, ?_, List.nodup_nil, by simp,
        List.nodup_nil, trivial, ?_⟩
      · intro w; by_cases hw : w = v <;> simp [hw, hNoRoots w]
      · intro w; by_cases hw : w = v <;> simp [hw, hNoGreen w]
      · intro w; by_cases hw : w = v <;> simp [hw, hNoRed w]
      · intro e; simp [hNoDashE e]
      · intro w hw
        by_cases hwv : w = v
        · subst hwv; exact Relation.ReflTransGen.refl
        · simp only [HostGraph.setNodeMark_nodeMark, hwv, ↓reduceIte] at hw
          exact absurd hw (hNoRed w)
  case outerDone G hNoGrey =>
    rcases hMode with ⟨hNoRoots, hNoRed, hNoGreen, _, _⟩
    refine ⟨hStruct, hLabel, hNoUnm, hNoGrE, hLoopUnm, hBlueTgt, hBlueOrd, hGrCyc,
      hNoRoots.atMostOneRoot, Or.inr fun v ↦ ?_⟩
    cases hm : G.nodeMark v with
    | unmarked => exact absurd hm (hNoUnm v)
    | grey => exact absurd hm (hNoGrey v)
    | red => exact absurd hm (hNoRed v)
    | green => exact absurd hm (hNoGreen v)
    | blue => rfl
  case nextEdge G r e hRoot hRed hEdge hOut =>
    rcases hMode with ⟨r', hUR, hGr⟩ | ⟨hNoRedE, r', parents, hStk⟩
    · exfalso
      have hr : r = r' := (hUR r).mp hRoot
      subst hr; rw [hGr] at hRed; exact NodeMark.noConfusion hRed
    · have hr : r = r' := (hStk.uRoot r).mp hRoot
      subst hr
      have hne : G.src e ≠ G.tgt e := by
        have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r e).mp hOut
        rw [h1.1]; exact h1.2.symm
      refine ⟨hStruct, hLabel, hNoUnm, ?_, ?_, ?_, hBlueOrd, hGrCyc, by simp, ?_, hOut, parents, ?_⟩
      · intro f; by_cases hf : f = e <;> simp [hf, hNoGrE f]
      · intro f hf
        have hfe : f ≠ e := by rintro rfl; exact hne hf
        simp [hfe, hLoopUnm f hf]
      · intro f hf
        have hfe : f ≠ e := by rintro rfl; simp at hf
        simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hBlueTgt f hf
      · intro f hf
        by_contra hfe
        simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hNoRedE f hf
      · refine ⟨hStk.uRoot, hStk.rRed, hStk.noGreen, ?_, hStk.redIff, ?_, hStk.nodupV,
          hStk.notMemR, hStk.nodupE, ?_, hStk.pathToRoot⟩
        · intro p hp
          have hp' := hStk.parProp p hp
          have hpe : p.2 ≠ e := by
            rintro hEq; rw [hEq, hEdge] at hp'; exact EdgeMark.noConfusion hp'.2
          exact ⟨hp'.1, by simp [hpe, hp'.2]⟩
        · intro f
          by_cases hfe : f = e
          · subst hfe
            simp only [HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff,
              not_exists, not_and]
            intro p hp heq
            have hd := (hStk.parProp p hp).2
            rw [heq, hEdge] at hd
            exact EdgeMark.noConfusion hd
          · simp [hfe, hStk.dashIff f]
        · cases parents with
          | nil => trivial
          | cons hd tl => exact hStk.chain
  case move G r e hGrey =>
    rcases hMode with ⟨heRed, hUniqRed, hOut, parents, hStk⟩
    have hOut' := (HostGraph.edgeOrientation_eq_outgoing_iff G r e).mp hOut
    set w := G.tgt e
    have hw_ne_r : w ≠ r := hOut'.2
    have hw_not_par : w ∉ parents.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have hpr := (hStk.parProp p hp).1
      rw [hpeq, hGrey] at hpr
      exact NodeMark.noConfusion hpr
    have he_not_par : e ∉ parents.map Prod.snd := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have hpd := (hStk.parProp p hp).2
      rw [hpeq, heRed] at hpd
      exact EdgeMark.noConfusion hpd
    refine ⟨hStruct, hLabel, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, w, (r, e) :: parents, ?_⟩⟩
    · intro x; by_cases hx : x = w <;> simp [hx, hNoUnm x]
    · intro f; by_cases hf : f = e <;> simp [hf, hNoGrE f]
    · intro f hf
      have hfe : f ≠ e := by
        rintro rfl
        simp only [HostGraph.setNodeMark_src, HostGraph.setRoot_src, HostGraph.setEdgeMark_src,
          HostGraph.setNodeMark_tgt, HostGraph.setRoot_tgt, HostGraph.setEdgeMark_tgt] at hf
        rw [hOut'.1] at hf; exact hw_ne_r hf.symm
      simp [hfe, hLoopUnm f hf]
    · intro f hf
      have hfe : f ≠ e := by rintro rfl; simp at hf
      simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark,
        HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
      have hb := hBlueTgt f hf
      have hne : G.tgt f ≠ w := by rintro hEq; rw [hEq, hGrey] at hb; exact NodeMark.noConfusion hb
      simp [hne, hb]
    · rcases hBlueOrd with ⟨fin, bound, hBnd, hOrd⟩
      refine ⟨fin, bound, fun x hx ↦ ?_, fun u x hu hadj ↦ ?_⟩
      · have hxw : x ≠ w := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeMark_nodeMark, hxw, ↓reduceIte, HostGraph.setRoot_nodeMark,
          HostGraph.setEdgeMark_nodeMark] at hx
        exact hBnd x hx
      · have huw : u ≠ w := by rintro rfl; simp at hu
        simp only [HostGraph.setNodeMark_nodeMark, huw, ↓reduceIte, HostGraph.setRoot_nodeMark,
          HostGraph.setEdgeMark_nodeMark] at hu
        have ⟨hxB, hlt⟩ := hOrd u x hu hadj
        have hxw : x ≠ w := by rintro rfl; rw [hGrey] at hxB; exact NodeMark.noConfusion hxB
        exact ⟨by simp [hxw, hxB], hlt⟩
    · rintro ⟨x, hx⟩
      have hxw : x ≠ w := by rintro rfl; simp at hx
      simp only [HostGraph.setNodeMark_nodeMark, hxw, ↓reduceIte, HostGraph.setRoot_nodeMark,
        HostGraph.setEdgeMark_nodeMark] at hx
      exact absurd hx (hStk.noGreen x)
    · intro f hf
      by_cases hfe : f = e
      · simp [hfe] at hf
      · simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark,
          HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hfe (hUniqRed f hf)
    · refine ⟨?_, by simp, ?_, ?_, ?_, ?_, List.nodup_cons.mpr ⟨hStk.notMemR, hStk.nodupV⟩,
        by simp [hw_ne_r, hw_not_par], List.nodup_cons.mpr ⟨he_not_par, hStk.nodupE⟩, ?_, ?_⟩
      · intro x
        by_cases hxw : x = w
        · simp [hxw]
        · by_cases hxr : x = r
          · simp [hxr]
          · have hf : G.isRoot x = false := by
              cases hrx : G.isRoot x
              · rfl
              · exact absurd ((hStk.uRoot x).mp hrx) hxr
            simp [hxw, hxr, hf]
      · intro x; by_cases hxw : x = w <;> simp [hxw, hStk.noGreen x]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp [hw_ne_r.symm, hStk.rRed]
        · have hp1 := hStk.parProp p hp'
          have hpx : p.1 ≠ w := fun h ↦ hw_not_par (List.mem_map.mpr ⟨p, hp', h⟩)
          have hpe : p.2 ≠ e := fun h ↦ he_not_par (List.mem_map.mpr ⟨p, hp', h⟩)
          simp [hpx, hpe, hp1.1, hp1.2]
      · intro x
        by_cases hxw : x = w
        · simp [hxw]
        · simp only [HostGraph.setNodeMark_nodeMark, hxw, ↓reduceIte, HostGraph.setRoot_nodeMark,
            HostGraph.setEdgeMark_nodeMark, hStk.redIff x, List.mem_cons, exists_eq_or_imp,
            false_or]
          rw [eq_comm (a := r)]
      · intro f
        by_cases hfe : f = e
        · simp [hfe]
        · simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark,
            HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte, hStk.dashIff f, List.mem_cons,
            exists_eq_or_imp]
          simp [Ne.symm hfe]
      · refine ⟨hOut'.1, rfl, fun i hi ↦ ?_⟩
        cases parents with
        | nil => simp at hi
        | cons hd tl =>
          cases i with
          | zero => exact ⟨hStk.chain.1, hStk.chain.2.1⟩
          | succ m => exact hStk.chain.2.2 m (by simp at hi ⊢; omega)
      · intro x hx
        by_cases hxw : x = w
        · subst hxw; exact Relation.ReflTransGen.refl
        · simp only [HostGraph.setNodeMark_nodeMark, hxw, ↓reduceIte, HostGraph.setRoot_nodeMark,
            HostGraph.setEdgeMark_nodeMark] at hx
          have hxr : Relation.ReflTransGen G₀.toDigraph.Adj x r := hStk.pathToRoot x hx
          have hrw : G₀.toDigraph.Adj r w := by
            rw [hStruct.toDigraph_eq]
            exact ⟨e, hOut'.1, rfl⟩
          exact Relation.ReflTransGen.tail hxr hrw
  case ignore G r e hBlue =>
    rcases hMode with ⟨heRed, hUniqRed, hOut, parents, hStk⟩
    have hOut' := (HostGraph.edgeOrientation_eq_outgoing_iff G r e).mp hOut
    refine ⟨hStruct, hLabel, hNoUnm, ?_, ?_, ?_, hBlueOrd, hGrCyc, Or.inr ⟨?_, r, parents, ?_⟩⟩
    · intro f; by_cases hf : f = e <;> simp [hf, hNoGrE f]
    · intro f hf
      have hfe : f ≠ e := by
        rintro rfl
        simp only [HostGraph.setEdgeMark_src, HostGraph.setEdgeMark_tgt] at hf
        rw [hOut'.1] at hf; exact hOut'.2 hf.symm
      simp [hfe, hLoopUnm f hf]
    · intro f hf
      by_cases hfe : f = e
      · subst hfe; exact hBlue
      · simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hBlueTgt f hf
    · intro f hf
      by_cases hfe : f = e
      · simp [hfe] at hf
      · simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hfe (hUniqRed f hf)
    · refine ⟨hStk.uRoot, hStk.rRed, hStk.noGreen, ?_, hStk.redIff, ?_, hStk.nodupV,
        hStk.notMemR, hStk.nodupE, ?_, hStk.pathToRoot⟩
      · intro p hp
        have hp' := hStk.parProp p hp
        have hpe : p.2 ≠ e := by
          rintro hEq; rw [hEq, heRed] at hp'; exact EdgeMark.noConfusion hp'.2
        exact ⟨hp'.1, by simp [hpe, hp'.2]⟩
      · intro f
        by_cases hfe : f = e
        · subst hfe
          simp only [HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff,
            not_exists, not_and]
          intro p hp heq
          have hd := (hStk.parProp p hp).2
          rw [heq, heRed] at hd
          exact EdgeMark.noConfusion hd
        · simp [hfe, hStk.dashIff f]
      · cases parents with
        | nil => trivial
        | cons hd tl => exact hStk.chain
  case setFlag G r e hRedTgt =>
    rcases hMode with ⟨_, _, hOut, parents, hStk⟩
    have hOut' := (HostGraph.edgeOrientation_eq_outgoing_iff G r e).mp hOut
    have hCyc : ¬ G₀.IsAcyclic := by
      rw [HostGraph.isAcyclic_iff]
      push Not
      refine ⟨r, ?_⟩
      have hadj : G₀.toDigraph.Adj r (G.tgt e) := by
        rw [hStruct.toDigraph_eq]; exact ⟨e, hOut'.1, rfl⟩
      have hpath : Relation.ReflTransGen G₀.toDigraph.Adj (G.tgt e) r :=
        hStk.pathToRoot (G.tgt e) hRedTgt
      exact Relation.TransGen.head' hadj hpath
    refine ⟨hStruct, hLabel, ?_, hNoGrE, hLoopUnm, ?_, ?_, fun _ ↦ hCyc,
      Or.inl ⟨r, hStk.uRoot, by simp⟩⟩
    · intro x; by_cases hx : x = r <;> simp [hx, hNoUnm x]
    · intro f hf
      have hb := hBlueTgt f hf
      have hne : G.tgt f ≠ r := by
        rintro hEq; rw [hEq, hStk.rRed] at hb; exact NodeMark.noConfusion hb
      simp [hne, hb]
    · rcases hBlueOrd with ⟨fin, bound, hBnd, hOrd⟩
      refine ⟨fin, bound, fun x hx ↦ ?_, fun u x hu hadj ↦ ?_⟩
      · have hxr : x ≠ r := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte] at hx
        exact hBnd x hx
      · have hur : u ≠ r := by rintro rfl; simp at hu
        simp only [HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte] at hu
        have ⟨hxB, hlt⟩ := hOrd u x hu hadj
        have hxr : x ≠ r := by rintro rfl; rw [hStk.rRed] at hxB; exact NodeMark.noConfusion hxB
        exact ⟨by simp [hxr, hxB], hlt⟩
  case loop G r e hRoot hRed _ hLoop =>
    rcases hMode with ⟨r', hUR, hGr⟩ | ⟨_, r', parents, hStk⟩
    · exfalso
      have hr : r = r' := (hUR r).mp hRoot
      subst hr; rw [hGr] at hRed; exact NodeMark.noConfusion hRed
    · have hr : r = r' := (hStk.uRoot r).mp hRoot
      subst hr
      have hLoop' := (HostGraph.edgeOrientation_eq_loop_iff G r e).mp hLoop
      have hCyc : ¬ G₀.IsAcyclic := by
        rw [HostGraph.isAcyclic_iff]
        push Not
        refine ⟨r, Relation.TransGen.single ?_⟩
        rw [hStruct.toDigraph_eq]
        exact ⟨e, hLoop'.1, hLoop'.2⟩
      refine ⟨hStruct, hLabel, ?_, hNoGrE, hLoopUnm, ?_, ?_, fun _ ↦ hCyc,
        Or.inl ⟨r, hStk.uRoot, by simp⟩⟩
      · intro x; by_cases hx : x = r <;> simp [hx, hNoUnm x]
      · intro f hf
        have hb := hBlueTgt f hf
        have hne : G.tgt f ≠ r := by
          rintro hEq; rw [hEq, hStk.rRed] at hb; exact NodeMark.noConfusion hb
        simp [hne, hb]
      · rcases hBlueOrd with ⟨fin, bound, hBnd, hOrd⟩
        refine ⟨fin, bound, fun x hx ↦ ?_, fun u x hu hadj ↦ ?_⟩
        · have hxr : x ≠ r := by rintro rfl; simp at hx
          simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte] at hx
          exact hBnd x hx
        · have hur : u ≠ r := by rintro rfl; simp at hu
          simp only [HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte] at hu
          have ⟨hxB, hlt⟩ := hOrd u x hu hadj
          have hxr : x ≠ r := by rintro rfl; rw [hStk.rRed] at hxB; exact NodeMark.noConfusion hxB
          exact ⟨by simp [hxr, hxB], hlt⟩
  case back G r e hRoot hRed hNoOut hNoLoop hDash hIn _ =>
    rcases hMode with ⟨r', hUR, hGr⟩ | ⟨hNoRedE, r', parents, hStk⟩
    · exfalso
      have hr : r = r' := (hUR r).mp hRoot
      subst hr; rw [hGr] at hRed; exact NodeMark.noConfusion hRed
    · have hr : r = r' := (hStk.uRoot r).mp hRoot
      subst hr
      have hIn' := (HostGraph.edgeOrientation_eq_incoming_iff G r e).mp hIn
      cases parents with
      | nil =>
        exfalso
        have := (hStk.dashIff e).mp hDash
        simp at this
      | cons hd tl =>
        rcases hd with ⟨p, e₀⟩
        have he_eq : e = e₀ := by
          rcases (hStk.dashIff e).mp hDash with ⟨q, hq, rfl⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · rfl
          · exfalso
            rcases List.mem_iff_getElem.mp hq' with ⟨j, hj, rfl⟩
            have htgt := (hStk.chain.2.2 j (by simp; omega)).2
            simp only [List.getElem_cons_succ] at htgt
            have hmem : (((p, e₀) :: tl)[j]'(by simp; omega)).1 ∈ ((p, e₀) :: tl).map Prod.fst :=
              List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
            exact hStk.notMemR (by rw [← hIn'.1, htgt]; exact hmem)
        subst he_eq
        have hp_eq : G.src e = p := hStk.chain.1
        have hp_ne_r : p ≠ r := fun h ↦ hStk.notMemR (by simp [h])
        have hp_red : G.nodeMark p = .red := (hStk.parProp (p, e) List.mem_cons_self).1
        have hp_not_tl : p ∉ tl.map Prod.fst := (List.nodup_cons.mp hStk.nodupV).1
        have he_not_tl : e ∉ tl.map Prod.snd := (List.nodup_cons.mp hStk.nodupE).1
        have hPop := isDag_pop_blueOrder hStruct hNoGrE hNoRedE hBlueTgt hBlueOrd hStk
          hNoOut hNoLoop
        refine ⟨hStruct, hLabel, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, p, tl, ?_⟩⟩
        · intro x; by_cases hx : x = r <;> simp [hx, hNoUnm x]
        · intro f; by_cases hf : f = e <;> simp [hf, hNoGrE f]
        · intro f hf
          have hfe : f ≠ e := by
            rintro rfl
            simp only [HostGraph.setRoot_src, HostGraph.setNodeMark_src, HostGraph.setEdgeMark_src,
              HostGraph.setRoot_tgt, HostGraph.setNodeMark_tgt, HostGraph.setEdgeMark_tgt] at hf
            rw [hIn'.1] at hf; exact hIn'.2 hf
          simp [hfe, hLoopUnm f hf]
        · intro f hf
          by_cases hfe : f = e
          · subst hfe; simp [hIn'.1]
          · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
              HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
            have hb := hBlueTgt f hf
            by_cases ht : G.tgt f = r <;> simp [ht, hb]
        · rcases hPop with ⟨fin', bound', hBnd', hOrd'⟩
          exact ⟨fin', bound', hBnd', hOrd'⟩
        · rintro ⟨x, hx⟩
          have hxr : x ≠ r := by rintro rfl; simp at hx
          simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark] at hx
          exact absurd hx (hStk.noGreen x)
        · intro f hf
          by_cases hfe : f = e
          · simp [hfe] at hf
          · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
              HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
            exact hNoRedE f hf
        · refine ⟨?_, by simp [hp_ne_r, hp_red], ?_, ?_, ?_, ?_,
            (List.nodup_cons.mp hStk.nodupV).2, hp_not_tl,
            (List.nodup_cons.mp hStk.nodupE).2, ?_, ?_⟩
          · intro x
            rw [hp_eq]
            by_cases hxp : x = p
            · simp [hxp]
            · by_cases hxr : x = r
              · simp [hxr]
              · have hf : G.isRoot x = false := by
                  cases hrx : G.isRoot x
                  · rfl
                  · exact absurd ((hStk.uRoot x).mp hrx) hxr
                simp [hxp, hxr, hf]
          · intro x; by_cases hxr : x = r <;> simp [hxr, hStk.noGreen x]
          · intro q hq
            have hq1 := hStk.parProp q (List.mem_cons_of_mem _ hq)
            have hqr : q.1 ≠ r := fun h ↦
              hStk.notMemR (by simp [h.symm, List.mem_map.mpr ⟨q, hq, rfl⟩])
            have hqe : q.2 ≠ e := fun h ↦ he_not_tl (List.mem_map.mpr ⟨q, hq, h⟩)
            simp [hqr, hqe, hq1.1, hq1.2]
          · intro x
            by_cases hxr : x = r
            · subst hxr
              simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, ↓reduceIte,
                reduceCtorEq, false_iff, not_or, not_exists, not_and]
              refine ⟨hp_ne_r.symm, fun q hq heq ↦ ?_⟩
              exact hStk.notMemR (by simp [List.mem_map.mpr ⟨q, hq, heq⟩])
            · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr,
              ↓reduceIte,
                HostGraph.setEdgeMark_nodeMark, hStk.redIff x, List.mem_cons, exists_eq_or_imp,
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
                HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte, hStk.dashIff f, List.mem_cons,
                exists_eq_or_imp]
              simp [Ne.symm hfe]
          · cases tl with
            | nil => trivial
            | cons hd2 tl2 =>
              have h0 := hStk.chain.2.2 0 (by simp)
              refine ⟨h0.1, h0.2, fun i hi ↦ ?_⟩
              exact hStk.chain.2.2 (i + 1) (by simp at hi ⊢; omega)
          · intro x hx
            have hxr : x ≠ r := by rintro rfl; simp at hx
            simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
              HostGraph.setEdgeMark_nodeMark] at hx
            have hmem : x = p ∨ ∃ q ∈ tl, q.1 = x := by
              rcases (hStk.redIff x).mp hx with rfl | ⟨q, hq, rfl⟩
              · exact absurd rfl hxr
              · rcases List.mem_cons.mp hq with rfl | hq'
                · exact Or.inl rfl
                · exact Or.inr ⟨q, hq', rfl⟩
            rcases hmem with rfl | ⟨q, hq, rfl⟩
            · exact Relation.ReflTransGen.refl
            · rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
              have hReachIdx : ∀ m : ℕ, (hm : m < tl.length) →
                  Relation.ReflTransGen G₀.toDigraph.Adj (tl[m]'hm).1 p := by
                intro m
                induction m with
                | zero =>
                  intro hm
                  have hstep0 := hStk.chain.2.2 0 (by simp; omega)
                  have hadj : G₀.toDigraph.Adj (tl[0]'hm).1 p := by
                    rw [hStruct.toDigraph_eq]
                    exact ⟨(tl[0]'hm).2, hstep0.1, hstep0.2⟩
                  exact Relation.ReflTransGen.single hadj
                | succ k ih =>
                  intro hm
                  have hstepk := hStk.chain.2.2 (k + 1) (by simp; omega)
                  have hadj : G₀.toDigraph.Adj (tl[k + 1]'hm).1 (tl[k]'(by omega)).1 := by
                    rw [hStruct.toDigraph_eq]
                    exact ⟨(tl[k + 1]'hm).2, hstepk.1, hstepk.2⟩
                  exact Relation.ReflTransGen.head hadj (ih (by omega))
              exact hReachIdx idx hidx
  case unroot G r hRoot hRed hNoOut hNoLoop hNoDash =>
    rcases hMode with ⟨r', hUR, hGr⟩ | ⟨hNoRedE, r', parents, hStk⟩
    · exfalso
      have hr : r = r' := (hUR r).mp hRoot
      subst hr; rw [hGr] at hRed; exact NodeMark.noConfusion hRed
    · have hr : r = r' := (hStk.uRoot r).mp hRoot
      subst hr
      have hParNil : parents = [] := by
        cases parents with
        | nil => rfl
        | cons hd tl =>
          rcases hd with ⟨p, e⟩
          exfalso
          have hp := hStk.parProp (p, e) List.mem_cons_self
          have hne : p ≠ r := fun h ↦ hStk.notMemR (by simp [h])
          have hin : G.edgeOrientation r e = some .incoming := by
            rw [HostGraph.edgeOrientation_eq_incoming_iff]
            exact ⟨hStk.chain.2.1, hStk.chain.1.symm ▸ hne⟩
          exact hNoDash e ⟨hp.2, hin⟩
      subst hParNil
      have hPop := isDag_pop_blueOrder hStruct hNoGrE hNoRedE hBlueTgt hBlueOrd hStk
        hNoOut hNoLoop
      refine ⟨hStruct, hLabel, ?_, hNoGrE, hLoopUnm, ?_, ?_, ?_, ?_, ?_, ?_, hNoRedE, ?_⟩
      · intro x; by_cases hx : x = r <;> simp [hx, hNoUnm x]
      · intro f hf
        have hb := hBlueTgt f hf
        by_cases ht : G.tgt f = r <;> simp [ht, hb]
      · rcases hPop with ⟨fin', bound', hBnd', hOrd'⟩
        exact ⟨fin', bound', hBnd', hOrd'⟩
      · rintro ⟨x, hx⟩
        have hxr : x ≠ r := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte] at hx
        exact absurd hx (hStk.noGreen x)
      · intro x
        by_cases hxr : x = r
        · simp [hxr]
        · have hf : G.isRoot x = false := by
            cases hrx : G.isRoot x
            · rfl
            · exact absurd ((hStk.uRoot x).mp hrx) hxr
          simp [hxr, hf]
      · intro x
        by_cases hxr : x = r
        · simp [hxr]
        · simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte, HostGraph.setRoot_nodeMark]
          intro hr'
          have := (hStk.redIff x).mp hr'
          simp [hxr] at this
      · intro x; by_cases hxr : x = r <;> simp [hxr, hStk.noGreen x]
      · intro e he
        have := (hStk.dashIff e).mp he
        simp at this
  case haltOnFlag G r hRoot hGreen =>
    rcases hMode with ⟨r', hUR, _⟩ | ⟨_, _, _, hStk⟩
    · exact ⟨hStruct, hLabel, hNoUnm, hNoGrE, hLoopUnm, hBlueTgt, hBlueOrd, hGrCyc,
        hUR.atMostOneRoot, Or.inl ⟨r, hGreen⟩⟩
    · exact absurd hGreen (hStk.noGreen r)

private theorem isDagInv_reachable {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : IsDagState V E NL}
    (hIn : G₀.IsGreyUnmarkedInput)
    (hRun : Relation.ReflTransGen IsDagStep ⟨G₀, .outer⟩ st) :
    IsDagInv G₀ st := by
  have h0 := isDagInv_init hIn
  induction hRun with
  | refl => exact h0
  | tail _ hstep ih => exact isDagInv_step ih hstep

/-- **At-most-one-root invariant (`main.tex:214`)**: throughout every execution of `is-dag`,
the host graph contains at most one rooted node. -/
theorem isDag_atMostOneRoot {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : IsDagState V E NL}
    (hIn : G₀.IsGreyUnmarkedInput)
    (hRun : Relation.ReflTransGen IsDagStep ⟨G₀, .outer⟩ st) :
    st.graph.AtMostOneRoot := by
  have hInv := isDagInv_reachable hIn hRun
  cases hm : st.mode with
  | outer =>
    have h := hInv.modeInv
    rw [hm] at h
    exact h.1.atMostOneRoot
  | dfs =>
    have h := hInv.modeInv
    rw [hm] at h
    rcases h with ⟨_, hUR, _⟩ | ⟨_, _, _, hStk⟩
    · exact hUR.atMostOneRoot
    · exact hStk.uRoot.atMostOneRoot
  | afterNextEdge r e =>
    have h := hInv.modeInv
    rw [hm] at h
    rcases h.2.2.2 with ⟨_, hStk⟩
    exact hStk.uRoot.atMostOneRoot
  | halted =>
    have h := hInv.modeInv
    rw [hm] at h
    exact h.1

/-- **Red-stack directed-path invariant (`main.tex:214`)**: whenever `u` is a `red` root during
an execution of `is-dag`, every `red` node `v` admits a directed path from `v` to `u` in `G₀`.
Consequently, any directed edge from `u` to a `red` node `v` witnesses a directed cycle. -/
theorem isDag_red_path_to_root {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : IsDagState V E NL} {u v : V}
    (hIn : G₀.IsGreyUnmarkedInput)
    (hRun : Relation.ReflTransGen IsDagStep ⟨G₀, .outer⟩ st)
    (hNotHalted : st.mode ≠ .halted)
    (hRoot : st.graph.isRoot u = true) (hURed : st.graph.nodeMark u = .red)
    (hVRed : st.graph.nodeMark v = .red) :
    Relation.ReflTransGen G₀.toDigraph.Adj v u := by
  have hInv := isDagInv_reachable hIn hRun
  cases hm : st.mode with
  | halted => exact absurd hm hNotHalted
  | outer =>
    have h := hInv.modeInv
    rw [hm] at h
    exact absurd hURed (h.2.1 u)
  | dfs =>
    have h := hInv.modeInv
    rw [hm] at h
    rcases h with ⟨r, hUR, hGr⟩ | ⟨_, r, _, hStk⟩
    · have hu : u = r := (hUR u).mp hRoot
      subst hu; rw [hGr] at hURed; exact NodeMark.noConfusion hURed
    · have hu : u = r := (hStk.uRoot u).mp hRoot
      subst hu; exact hStk.pathToRoot v hVRed
  | afterNextEdge r e =>
    have h := hInv.modeInv
    rw [hm] at h
    rcases h.2.2.2 with ⟨_, hStk⟩
    have hu : u = r := (hStk.uRoot u).mp hRoot
    subst hu; exact hStk.pathToRoot v hVRed

/-- **Headline Correctness Theorem for `is-dag` (`main.tex:199-206, 242`)**: for every
grey/unmarked input host graph `G` (arbitrary degrees, possibly disconnected, parallel edges
and self-loops permitted), every terminating nondeterministic execution of `is-dag` succeeds
iff `G.IsAcyclic` (`Relation.Acyclic G.toDigraph.Adj`), fails iff `¬ G.IsAcyclic`, and on
success outputs a structurally isomorphic host graph preserving all node labels. -/
theorem isDagExec_correct {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G : HostGraph V E NL} {res : Option (HostGraph V E NL)}
    (hIn : G.IsGreyUnmarkedInput) (hExec : IsDagExec G res) :
    (res = none ↔ ¬ G.IsAcyclic) ∧
    (∀ G', res = some G' → G.SameStructure G' ∧ G'.nodeLabel = G.nodeLabel) := by
  cases hExec with
  | fail G' hRun hFlag =>
    have hInv := isDagInv_reachable hIn hRun
    have hNotAcyc : ¬ G.IsAcyclic := hInv.greenCycle hFlag
    exact ⟨by simp [hNotAcyc], fun _ hEq ↦ by cases hEq⟩
  | succeed G' hRun hNoFlag =>
    have hInv := isDagInv_reachable hIn hRun
    have hAllBlue : ∀ v : V, G'.nodeMark v = .blue := by
      rcases hInv.modeInv.2 with ⟨v, hv⟩ | hAll
      · exact absurd hv (hNoFlag v)
      · exact hAll
    have hAcyc : G.IsAcyclic := by
      rcases hInv.blueOrder with ⟨fin, _, _, hOrd⟩
      have hDec : ∀ {x y : V}, Relation.TransGen G.toDigraph.Adj x y → fin y < fin x := by
        intro x y htr
        induction htr with
        | single hadj => exact (hOrd _ _ (hAllBlue _) hadj).2
        | tail _ hadj ih => exact lt_trans (hOrd _ _ (hAllBlue _) hadj).2 ih
      rw [HostGraph.isAcyclic_iff]
      intro v hloop
      exact Nat.lt_irrefl _ (hDec hloop)
    refine ⟨by simp [hAcyc], fun G'' hEq ↦ ?_⟩
    cases hEq
    exact ⟨hInv.sameStruct, hInv.sameLabel⟩

/-! ### Linear-Time `IndexedGraphStore` Evaluator for `is-dag` (`main.tex:246-248`) -/

/-- One `O(1)` step of `is-dag` executed directly on `IndexedGraphStore`, returning the updated
state/store (or `none` when halted) together with its exact primitive operation count (`≤ 13`). -/
def isDagStoreStep {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : IsDagState V E NL) (S : IndexedGraphStore st.graph) :
    TimedResult (Option (Σ st' : IsDagState V E NL, IndexedGraphStore st'.graph)) :=
  match st with
  | ⟨_, .halted⟩ => ⟨none, 0⟩
  | ⟨G, .outer⟩ =>
    let q := S.findNodeByMark .grey
    match q.val with
    | none => ⟨some ⟨⟨G, .halted⟩, S⟩, q.cost⟩
    | some v =>
      let s1 := S.updateRoot v true
      let s2 := s1.val.updateNodeMark v .red
      ⟨some ⟨⟨(G.setRoot v true).setNodeMark v .red, .dfs⟩, s2.val⟩, q.cost + s1.cost + s2.cost⟩
  | ⟨G, .dfs⟩ =>
    let qr := S.findRoot
    match qr.val with
    | none => ⟨some ⟨⟨G, .halted⟩, S⟩, qr.cost⟩
    | some r =>
      if G.nodeMark r == .green then
        ⟨some ⟨⟨G, .halted⟩, S⟩, qr.cost + 1⟩
      else
        let qout := S.findIncidentEdge r .unmarked .outgoing
        match qout.val with
        | some e =>
          let s1 := S.updateEdgeMark e .red
          ⟨some ⟨⟨G.setEdgeMark e .red, .afterNextEdge r e⟩, s1.val⟩,
            qr.cost + 1 + qout.cost + s1.cost⟩
        | none =>
          let qloop := S.findIncidentEdge r .unmarked .loop
          match qloop.val with
          | some _ =>
            let s1 := S.updateNodeMark r .green
            ⟨some ⟨⟨G.setNodeMark r .green, .dfs⟩, s1.val⟩,
              qr.cost + 1 + qout.cost + qloop.cost + s1.cost⟩
          | none =>
            let qback := S.findIncidentEdge r .dashed .incoming
            match qback.val with
            | some e =>
              let s1 := S.updateEdgeMark e .blue
              let s2 := s1.val.updateRoot r false
              let s3 := s2.val.updateNodeMark r .blue
              let s4 := s3.val.updateRoot (G.src e) true
              ⟨some ⟨⟨((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot
                (G.src e) true), .dfs⟩, s4.val⟩,
                qr.cost + 1 + qout.cost + qloop.cost + qback.cost +
                  s1.cost + s2.cost + s3.cost + s4.cost⟩
            | none =>
              let s1 := S.updateRoot r false
              let s2 := s1.val.updateNodeMark r .blue
              ⟨some ⟨⟨(G.setRoot r false).setNodeMark r .blue, .outer⟩, s2.val⟩,
                qr.cost + 1 + qout.cost + qloop.cost + qback.cost + s1.cost + s2.cost⟩
  | ⟨G, .afterNextEdge r e⟩ =>
    match G.nodeMark (G.tgt e) with
    | .grey =>
      let s1 := S.updateEdgeMark e .dashed
      let s2 := s1.val.updateRoot r false
      let s3 := s2.val.updateRoot (G.tgt e) true
      let s4 := s3.val.updateNodeMark (G.tgt e) .red
      ⟨some ⟨⟨((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.tgt e) true).setNodeMark
        (G.tgt e) .red), .dfs⟩, s4.val⟩, 1 + s1.cost + s2.cost + s3.cost + s4.cost⟩
    | .blue =>
      let s1 := S.updateEdgeMark e .blue
      ⟨some ⟨⟨G.setEdgeMark e .blue, .dfs⟩, s1.val⟩, 1 + s1.cost⟩
    | _ =>
      let s1 := S.updateNodeMark r .green
      ⟨some ⟨⟨G.setNodeMark r .green, .dfs⟩, s1.val⟩, 1 + s1.cost⟩

/-- Every single step of `isDagStoreStep` takes at most 13 primitive store operations (`O(1)`). -/
theorem isDagStoreStep_cost_le {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : IsDagState V E NL) (S : IndexedGraphStore st.graph) :
    (isDagStoreStep st S).cost ≤ 13 := by
  rcases st with ⟨G, mode⟩
  cases mode with
  | halted => simp [isDagStoreStep]
  | outer =>
    unfold isDagStoreStep
    dsimp only
    cases (S.findNodeByMark .grey).val <;> simp
  | dfs =>
    unfold isDagStoreStep
    dsimp only
    cases S.findRoot.val with
    | none => simp
    | some r =>
      dsimp only
      split_ifs
      · simp
      · cases (S.findIncidentEdge r .unmarked .outgoing).val with
        | some e => simp
        | none =>
          cases (S.findIncidentEdge r .unmarked .loop).val with
          | some e => simp
          | none =>
            cases (S.findIncidentEdge r .dashed .incoming).val with
            | some e => simp
            | none => simp
  | afterNextEdge r e =>
    unfold isDagStoreStep
    dsimp only
    cases G.nodeMark (G.tgt e) <;> simp

/-- Fuel-bounded execution loop of `is-dag` on `IndexedGraphStore`. -/
def runIsDagLoopStore {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    (fuel : ℕ) → (st : IsDagState V E NL) → IndexedGraphStore st.graph →
    TimedResult (Option (HostGraph V E NL))
  | 0, st, S =>
    let qf := S.findNodeByMark .green
    ⟨if qf.val.isSome then none else some st.graph, qf.cost⟩
  | fuel + 1, st, S =>
    let step := isDagStoreStep st S
    match step.val with
    | none =>
      let qf := S.findNodeByMark .green
      ⟨if qf.val.isSome then none else some st.graph, step.cost + qf.cost⟩
    | some ⟨st', S'⟩ =>
      let rest := runIsDagLoopStore fuel st' S'
      ⟨rest.val, step.cost + rest.cost⟩

/-- Linear-time `IndexedGraphStore`-backed evaluator for `is-dag` (`main.tex:246-248`) with
fuel `2 * |V| + 3 * |E| + 2`. -/
def runIsDagStore {V E NL : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : HostGraph V E NL) (S : IndexedGraphStore G) :
    TimedResult (Option (HostGraph V E NL)) :=
  runIsDagLoopStore (2 * Fintype.card V + 3 * Fintype.card E + 2) ⟨G, .outer⟩ S

private theorem isDagStoreStep_sound {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : IsDagState V E NL} {S : IndexedGraphStore st.graph}
    (hInv : IsDagInv G₀ st) (hS : S.Valid) :
    match (isDagStoreStep st S).val with
    | none => st.mode = .halted
    | some ⟨st', S'⟩ => IsDagStep st st' ∧ S'.Valid := by
  rcases st with ⟨G, mode⟩
  cases mode with
  | halted => rfl
  | outer =>
    unfold isDagStoreStep
    rcases hInv.modeInv with ⟨hNoRoots, _, _, _, _⟩
    cases hq : (S.findNodeByMark .grey).val with
    | none =>
      simp only [hq]
      exact ⟨IsDagStep.outerDone G ((hS.findNodeByMark_eq_none_iff .grey).mp hq), hS⟩
    | some v =>
      simp only [hq]
      refine ⟨IsDagStep.init G v (hS.findNodeByMark_eq_some hq) (hNoRoots v),
        (hS.updateRoot v true).updateNodeMark v .red⟩
  | dfs =>
    unfold isDagStoreStep
    cases hqr : S.findRoot.val with
    | none =>
      exfalso
      have hnr := hS.findRoot_eq_none_iff.mp hqr
      rcases hInv.modeInv with ⟨r, hUR, _⟩ | ⟨_, r, _, hStk⟩
      · have := (hUR r).mpr rfl; rw [hnr r] at this; exact Bool.noConfusion this
      · have := (hStk.uRoot r).mpr rfl; rw [hnr r] at this; exact Bool.noConfusion this
    | some r =>
      have hrRoot : G.isRoot r = true := hS.findRoot_eq_some hqr
      simp only [hqr]
      by_cases hGr : G.nodeMark r = .green
      · have hbeq : (G.nodeMark r == .green) = true := by simp [hGr]
        simp only [hbeq, ↓reduceIte]
        exact ⟨IsDagStep.haltOnFlag G r hrRoot hGr, hS⟩
      · have hbeq : (G.nodeMark r == .green) = false := by simp [hGr]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hRed : G.nodeMark r = .red := by
          rcases hInv.modeInv with ⟨r', hUR, hG'⟩ | ⟨_, r', _, hStk⟩
          · have : r = r' := (hUR r).mp hrRoot; subst this; exact absurd hG' hGr
          · have : r = r' := (hStk.uRoot r).mp hrRoot; subst this; exact hStk.rRed
        cases hqout : (S.findIncidentEdge r .unmarked .outgoing).val with
        | some e =>
          have ⟨hem, heo⟩ := hS.findIncidentEdge_eq_some hqout
          exact ⟨IsDagStep.nextEdge G r e hrRoot hRed hem heo, hS.updateEdgeMark e .red⟩
        | none =>
          have hNoOut : ∀ f : E, ¬ (G.edgeMark f = .unmarked ∧
              G.edgeOrientation r f = some .outgoing) :=
            (hS.findIncidentEdge_eq_none_iff r .unmarked .outgoing).mp hqout
          cases hqloop : (S.findIncidentEdge r .unmarked .loop).val with
          | some e =>
            have ⟨_, hlo⟩ := hS.findIncidentEdge_eq_some hqloop
            exact ⟨IsDagStep.loop G r e hrRoot hRed hNoOut hlo, hS.updateNodeMark r .green⟩
          | none =>
            have hNoUnmLoop := (hS.findIncidentEdge_eq_none_iff r .unmarked .loop).mp hqloop
            have hNoLoop : ∀ f : E, G.edgeOrientation r f ≠ some .loop := by
              intro f hlf
              have hst := (HostGraph.edgeOrientation_eq_loop_iff G r f).mp hlf
              exact hNoUnmLoop f ⟨hInv.loopUnmarked f (hst.1.trans hst.2.symm), hlf⟩
            cases hqback : (S.findIncidentEdge r .dashed .incoming).val with
            | some e =>
              have ⟨hed, hei⟩ := hS.findIncidentEdge_eq_some hqback
              have hParRed : G.nodeMark (G.src e) = .red := by
                rcases hInv.modeInv with ⟨r', hUR, hG'⟩ | ⟨_, r', parents, hStk⟩
                · have : r = r' := (hUR r).mp hrRoot; subst this; exact absurd hG' hGr
                · rcases (hStk.dashIff e).mp hed with ⟨p, hp, rfl⟩
                  have hSrcEq : G.src p.2 = p.1 := by
                    cases parents with
                    | nil => simp at hp
                    | cons q rest =>
                      rcases q with ⟨q₁, q₂⟩
                      rcases List.mem_cons.mp hp with rfl | hp'
                      · exact hStk.chain.1
                      · rcases List.mem_iff_getElem.mp hp' with ⟨j, hj, rfl⟩
                        exact (hStk.chain.2.2 j (by simp; omega)).1
                  rw [hSrcEq]; exact (hStk.parProp p hp).1
              exact ⟨IsDagStep.back G r e hrRoot hRed hNoOut hNoLoop hed hei hParRed,
                (((hS.updateEdgeMark e .blue).updateRoot r false).updateNodeMark r .blue).updateRoot
                  (G.src e) true⟩
            | none =>
              have hNoDash := (hS.findIncidentEdge_eq_none_iff r .dashed .incoming).mp hqback
              exact ⟨IsDagStep.unroot G r hrRoot hRed hNoOut hNoLoop hNoDash,
                (hS.updateRoot r false).updateNodeMark r .blue⟩
  | afterNextEdge r e =>
    unfold isDagStoreStep
    rcases hInv.modeInv with ⟨_, _, _, parents, hStk⟩
    cases hm : G.nodeMark (G.tgt e) with
    | grey =>
      simp only [hm]
      exact ⟨IsDagStep.move G r e hm,
        (((hS.updateEdgeMark e .dashed).updateRoot r false).updateRoot (G.tgt e)
          true).updateNodeMark (G.tgt e) .red⟩
    | blue =>
      simp only [hm]
      exact ⟨IsDagStep.ignore G r e hm, hS.updateEdgeMark e .blue⟩
    | red =>
      simp only [hm]
      exact ⟨IsDagStep.setFlag G r e hm, hS.updateNodeMark r .green⟩
    | unmarked => exact absurd hm (hInv.noUnmarkedNode (G.tgt e))
    | green => exact absurd hm (hStk.noGreen (G.tgt e))

private theorem runIsDagLoopStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] :
    ∀ (fuel : ℕ) (G₀ : HostGraph V E NL) (st : IsDagState V E NL) (S : IndexedGraphStore st.graph),
      G₀.IsGreyUnmarkedInput →
      Relation.ReflTransGen IsDagStep ⟨G₀, .outer⟩ st →
      S.Valid →
      (2 * Fintype.card V + 3 * Fintype.card E + 1) - isDagPotential st < fuel →
      IsDagExec G₀ (runIsDagLoopStore fuel st S).val ∧
      (runIsDagLoopStore fuel st S).cost ≤
        13 * ((2 * Fintype.card V + 3 * Fintype.card E + 1) - isDagPotential st) + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ f ih =>
    intro G₀ st S hIn hRun hS hlt
    have hInv := isDagInv_reachable hIn hRun
    have hSound := isDagStoreStep_sound hInv hS
    have hCostLe := isDagStoreStep_cost_le st S
    unfold runIsDagLoopStore
    cases hstep : (isDagStoreStep st S).val with
    | none =>
      rw [hstep] at hSound
      rcases st with ⟨Gcur, mode⟩
      dsimp only at hSound
      subst hSound
      simp only [hstep]
      cases hqf : (S.findNodeByMark .green).val with
      | none =>
        have hNoGr := (hS.findNodeByMark_eq_none_iff .green).mp hqf
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hstep0 : (isDagStoreStep ⟨Gcur, .halted⟩ S).cost = 0 := rfl
        refine ⟨IsDagExec.succeed G₀ Gcur hRun hNoGr, ?_⟩
        rw [hstep0, IndexedGraphStore.findNodeByMark_cost]
        omega
      | some v =>
        have hvGr := hS.findNodeByMark_eq_some hqf
        simp only [Option.isSome_some, ↓reduceIte]
        have hstep0 : (isDagStoreStep ⟨Gcur, .halted⟩ S).cost = 0 := rfl
        refine ⟨IsDagExec.fail G₀ Gcur hRun ⟨v, hvGr⟩, ?_⟩
        rw [hstep0, IndexedGraphStore.findNodeByMark_cost]
        omega
    | some next =>
      rcases next with ⟨st', S'⟩
      rw [hstep] at hSound
      rcases hSound with ⟨hIsStep, hS'⟩
      have hPotLt : isDagPotential st < isDagPotential st' := by
        apply isDagStep_potential_lt hIsStep
        · intro r e hm
          have h := hInv.modeInv; rw [hm] at h; exact h.1
        · intro r e hm
          have h := hInv.modeInv; rw [hm] at h; rcases h.2.2.2 with ⟨_, hStk⟩; exact hStk.rRed
      have hPotLe' := isDagPotential_le st'
      have hRec := ih G₀ st' S' hIn (Relation.ReflTransGen.tail hRun hIsStep) hS' (by omega)
      simp only [hstep]
      refine ⟨hRec.1, ?_⟩
      omega

/-- **Headline Linear-Time Complexity & Correctness Theorem for `is-dag`**
(`main.tex:205, 246-248`): on every grey/unmarked finite host graph `G` with valid
`IndexedGraphStore S`, `runIsDagStore` produces a valid `IsDagExec` outcome (succeeding iff
`G.IsAcyclic`, preserving structure and node labels) in at most `26 * |V| + 39 * |E| + 14`
primitive store operations (`O(|V| + |E|)`) regardless of maximum node degree or connectedness. -/
theorem runIsDagStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : HostGraph V E NL} {S : IndexedGraphStore G}
    (hS : S.Valid) (hIn : G.IsGreyUnmarkedInput) :
    ((runIsDagStore G S).val = none ↔ ¬ G.IsAcyclic) ∧
    (∀ G', (runIsDagStore G S).val = some G' → G.SameStructure G' ∧ G'.nodeLabel = G.nodeLabel) ∧
    (runIsDagStore G S).cost ≤ 26 * Fintype.card V + 39 * Fintype.card E + 14 := by
  have h := runIsDagLoopStore_spec (2 * Fintype.card V + 3 * Fintype.card E + 2) G ⟨G, .outer⟩ S
    hIn Relation.ReflTransGen.refl hS (by omega)
  have hCorr := isDagExec_correct hIn h.1
  refine ⟨hCorr.1, hCorr.2, ?_⟩
  exact le_trans h.2 (by omega)

end Papers.arxiv_2503_20465
