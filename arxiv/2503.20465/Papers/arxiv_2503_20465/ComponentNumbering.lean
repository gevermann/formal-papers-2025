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
# Case Study 2: Numbering Connected Components (`component-numbering`)

Formalizes Section 7 of Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, `main.tex:260-284`):

- **Exact GP 2 program** (`main.tex:265-279`):
  - `init` roots an arbitrary `grey` node, marks it `red`, and appends `1` to its list label.
  - Undirected `DFS!` (`next_edge`, `move`, `ignore`, `back`) propagates the current component
    identifier throughout the connected component.
  - `next` unroots the current root (marking it `blue`), roots an arbitrary remaining `grey`
    node (found in `O(1)` via `nodeLists .grey`), marks it `red`, and appends `curId + 1` to
    its list label; repeats with `DFS!` until no `grey` node remains.
  - `unroot` unroots the sole remaining root (marking it `blue`).
- **Full correctness (`main.tex:265-272`)**:
  - For ANY finite host graph `HostGraph V E (List (NL ⊕ ℕ))` satisfying `IsGreyUnmarkedInput`
    (unbounded degree, disconnected, parallel edges and self-loops permitted), every execution
    terminates and returns a structurally isomorphic host graph `G'` where a component ID
    `cid v : ℕ` is appended to each node's list label (`G'.nodeLabel v = G.nodeLabel v ++
    [Sum.inr (cid v)]`) such that `cid u = cid v ↔ G.toSimpleGraph.Reachable u v`, establishing
    an exact 1-indexed numbering `{1, ..., Fintype.card G.toSimpleGraph.ConnectedComponent}`.
- **Discrete-graph `next`-call count (`main.tex:283`)**:
  - On any discrete graph (`IsEmpty E`) with `n = Fintype.card V ≥ 1` nodes, `next` is invoked
    exact `n - 1` times.
- **Linear-time complexity (`main.tex:283`)**:
  - `runCompNumStore` executes every rule in `O(1)` primitive operations on `IndexedGraphStore`,
    achieving total cost `≤ 30 * |V| + 45 * |E| + 15`.

## Main definitions

- `CompNumMode`, `CompNumState`, `CompNumStep`, `CompNumExec`: nondeterministic operational
  semantics of `component-numbering`, including exact `nextCalls` counter.
- `compNumPotential`: monotone mark-progress potential bounding total steps by `2|V| + 3|E| + 1`.
- `runCompNumStore`: concrete `IndexedGraphStore`-backed linear-time evaluator.

## Main results

- `compNumExec_correct`: structural preservation, list-label append, exact reachability
  characterization `cid u = cid v ↔ G.toSimpleGraph.Reachable u v`, and exact component count
  `numComps = Fintype.card G.toSimpleGraph.ConnectedComponent`.
- `compNumExec_discrete_nextCalls`: on any discrete graph with `n ≥ 1` nodes, `next` is invoked
  exact `n - 1` times (`main.tex:283`).
- `runCompNumStore_spec`: correctness and `O(|V| + |E|)` primitive-operation bound under the
  enhanced compiler.
-/

public section

namespace Papers.arxiv_2503_20465

/-- Control location of the GP 2 program `component-numbering` (`main.tex:277-279`). -/
inductive CompNumMode (V E : Type*) : Type _
  | start
  | dfs
  | afterNextEdge (r : V) (e : E)
  | halted
  deriving DecidableEq

/-- Full configuration of `component-numbering`: current host graph with list labels, control
location, current component identifier `curId`, and number of `next` rule invocations
`nextCalls` (`main.tex:277-283`). -/
@[ext]
structure CompNumState (V E NL : Type*) where
  /-- Current host graph whose node labels are lists over `NL ⊕ ℕ`. -/
  graph : HostGraph V E (List (NL ⊕ ℕ))
  /-- Current control location. -/
  mode : CompNumMode V E
  /-- Current component identifier (`0` before `init`, `≥ 1` during execution). -/
  curId : ℕ
  /-- Number of times the `next` rule has been applied (`main.tex:283`). -/
  nextCalls : ℕ

/-- Exact nondeterministic GP 2 rule transition relation of `component-numbering`
(`main.tex:277-279`): `init`, `emptyDone`, undirected `next_edge`, `move`, `ignore`, `back`,
`next`, and `unroot`. -/
inductive CompNumStep {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    CompNumState V E NL → CompNumState V E NL → Prop
  | init (G : HostGraph V E (List (NL ⊕ ℕ))) (v : V)
      (hGrey : G.nodeMark v = .grey) (hNoRoot : G.isRoot v = false) :
      CompNumStep ⟨G, .start, 0, 0⟩
        ⟨((G.setRoot v true).setNodeMark v .red).setNodeLabel v (G.nodeLabel v ++ [Sum.inr 1]),
          .dfs, 1, 0⟩
  | emptyDone (G : HostGraph V E (List (NL ⊕ ℕ)))
      (hNoGrey : ∀ v : V, G.nodeMark v ≠ .grey) :
      CompNumStep ⟨G, .start, 0, 0⟩ ⟨G, .halted, 0, 0⟩
  | nextEdge (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (e : E) (c nc : ℕ)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hEdge : G.edgeMark e = .unmarked)
      (hInc : G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming) :
      CompNumStep ⟨G, .dfs, c, nc⟩ ⟨G.setEdgeMark e .red, .afterNextEdge r e, c, nc⟩
  | move (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (e : E) (c nc : ℕ)
      (hGrey : G.nodeMark (G.otherEnd r e) = .grey) :
      CompNumStep ⟨G, .afterNextEdge r e, c, nc⟩
        ⟨(((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e) true).setNodeMark
          (G.otherEnd r e) .red).setNodeLabel (G.otherEnd r e)
          (G.nodeLabel (G.otherEnd r e) ++ [Sum.inr c])), .dfs, c, nc⟩
  | ignore (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (e : E) (c nc : ℕ)
      (hNotGrey : G.nodeMark (G.otherEnd r e) ≠ .grey) :
      CompNumStep ⟨G, .afterNextEdge r e, c, nc⟩ ⟨G.setEdgeMark e .blue, .dfs, c, nc⟩
  | back (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (e : E) (c nc : ℕ)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoUnm : ∀ f : E, G.edgeMark f = .unmarked →
        G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
      (hDash : G.edgeMark e = .dashed)
      (hInc : G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming)
      (hParentRed : G.nodeMark (G.otherEnd r e) = .red) :
      CompNumStep ⟨G, .dfs, c, nc⟩
        ⟨((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot
          (G.otherEnd r e) true), .dfs, c, nc⟩
  | next (G : HostGraph V E (List (NL ⊕ ℕ))) (r w : V) (c nc : ℕ)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoUnm : ∀ f : E, G.edgeMark f = .unmarked →
        G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
      (hNoDash : ∀ f : E, G.edgeMark f = .dashed →
        G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
      (hGrey : G.nodeMark w = .grey) :
      CompNumStep ⟨G, .dfs, c, nc⟩
        ⟨(((((G.setRoot r false).setNodeMark r .blue).setRoot w true).setNodeMark w
          .red).setNodeLabel w (G.nodeLabel w ++ [Sum.inr (c + 1)])), .dfs, c + 1, nc + 1⟩
  | unroot (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (c nc : ℕ)
      (hRoot : G.isRoot r = true) (hRed : G.nodeMark r = .red)
      (hNoUnm : ∀ f : E, G.edgeMark f = .unmarked →
        G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
      (hNoDash : ∀ f : E, G.edgeMark f = .dashed →
        G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
      (hNoGrey : ∀ v : V, G.nodeMark v ≠ .grey) :
      CompNumStep ⟨G, .dfs, c, nc⟩ ⟨(G.setRoot r false).setNodeMark r .blue, .halted, c, nc⟩

/-- Big-step nondeterministic execution of `component-numbering` (`main.tex:265-279`). -/
inductive CompNumExec {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    HostGraph V E (List (NL ⊕ ℕ)) → HostGraph V E (List (NL ⊕ ℕ)) → ℕ → ℕ → Prop
  | run (G G' : HostGraph V E (List (NL ⊕ ℕ))) (numComps nextCalls : ℕ)
      (hRun : Relation.ReflTransGen CompNumStep ⟨G, .start, 0, 0⟩
        ⟨G', .halted, numComps, nextCalls⟩) :
      CompNumExec G G' numComps nextCalls

/-! ### Monotone Potential & Step Bound (`main.tex:283`) -/

/-- Node mark progression rank in `component-numbering`: `grey (0) < red (1) < blue (2)`. -/
@[expose]
def compNumNodeRank : NodeMark → ℕ
  | .grey => 0
  | .red => 1
  | .blue => 2
  | _ => 2

/-- Edge mark progression rank in `component-numbering`:
`unmarked (0) < red (1) < dashed (2) < blue (3)`. -/
@[expose]
def compNumEdgeRank : EdgeMark → ℕ
  | .unmarked => 0
  | .red => 1
  | .dashed => 2
  | _ => 3

/-- Potential function bounding total `CompNumStep` count (`≤ 2 * |V| + 3 * |E| + 1`). -/
@[expose]
def compNumPotential {V E NL : Type*} [Fintype V] [Fintype E] (st : CompNumState V E NL) : ℕ :=
  (∑ v : V, compNumNodeRank (st.graph.nodeMark v)) +
  (∑ e : E, compNumEdgeRank (st.graph.edgeMark e)) +
  (match st.mode with | .halted => 1 | _ => 0)

/-- Upper bound on `compNumPotential`. -/
theorem compNumPotential_le {V E NL : Type*} [Fintype V] [Fintype E]
    (st : CompNumState V E NL) :
    compNumPotential st ≤ 2 * Fintype.card V + 3 * Fintype.card E + 1 := by
  unfold compNumPotential
  have hv : ∑ v : V, compNumNodeRank (st.graph.nodeMark v) ≤ 2 * Fintype.card V := by
    calc ∑ v : V, compNumNodeRank (st.graph.nodeMark v)
        ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by cases st.graph.nodeMark v <;> decide
      _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have he : ∑ e : E, compNumEdgeRank (st.graph.edgeMark e) ≤ 3 * Fintype.card E := by
    calc ∑ e : E, compNumEdgeRank (st.graph.edgeMark e)
        ≤ ∑ _e : E, 3 := Finset.sum_le_sum fun e _ ↦ by cases st.graph.edgeMark e <;> decide
      _ = 3 * Fintype.card E := by simp [Nat.mul_comm]
  cases st.mode <;> dsimp only <;> omega

private theorem sum_update_lt' {α : Type*} [Fintype α] [DecidableEq α]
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

private theorem sum_nodeRank_lt_of_mono {V : Type*} [Fintype V]
    (f g : V → NodeMark) (v : V)
    (hlt : compNumNodeRank (f v) < compNumNodeRank (g v))
    (hle : ∀ x : V, compNumNodeRank (f x) ≤ compNumNodeRank (g x)) :
    ∑ x : V, compNumNodeRank (f x) < ∑ x : V, compNumNodeRank (g x) := by
  classical
  calc ∑ x : V, compNumNodeRank (f x)
      < ∑ x : V, Function.update (fun x ↦ compNumNodeRank (f x)) v (compNumNodeRank (g v)) x :=
        sum_update_lt' _ v _ hlt
    _ ≤ ∑ x : V, compNumNodeRank (g x) := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x = v
        · subst hx; simp
        · simp [hx, hle x]

private theorem sum_edgeRank_lt_of_mono {E : Type*} [Fintype E]
    (f g : E → EdgeMark) (e : E)
    (hlt : compNumEdgeRank (f e) < compNumEdgeRank (g e))
    (hle : ∀ x : E, compNumEdgeRank (f x) ≤ compNumEdgeRank (g x)) :
    ∑ x : E, compNumEdgeRank (f x) < ∑ x : E, compNumEdgeRank (g x) := by
  classical
  calc ∑ x : E, compNumEdgeRank (f x)
      < ∑ x : E, Function.update (fun x ↦ compNumEdgeRank (f x)) e (compNumEdgeRank (g e)) x :=
        sum_update_lt' _ e _ hlt
    _ ≤ ∑ x : E, compNumEdgeRank (g x) := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x = e
        · subst hx; simp
        · simp [hx, hle x]

/-- Every `CompNumStep` strictly increases `compNumPotential`. -/
theorem compNumStep_potential_lt {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {st₁ st₂ : CompNumState V E NL} (hStep : CompNumStep st₁ st₂)
    (hEdgeRed : ∀ r e, st₁.mode = .afterNextEdge r e → st₁.graph.edgeMark e = .red) :
    compNumPotential st₁ < compNumPotential st₂ := by
  cases hStep with
  | init G v hGrey _ =>
    dsimp only [compNumPotential]
    have hv := sum_nodeRank_lt_of_mono G.nodeMark
      (((G.setRoot v true).setNodeMark v .red).setNodeLabel v
        (G.nodeLabel v ++ [Sum.inr 1])).nodeMark v
      (by simp [hGrey, compNumNodeRank])
      (fun x ↦ by by_cases hx : x = v <;> simp [hx, hGrey, compNumNodeRank])
    simp only [HostGraph.setNodeLabel_edgeMark, HostGraph.setNodeMark_edgeMark,
      HostGraph.setRoot_edgeMark]
    omega
  | emptyDone G _ =>
    dsimp only [compNumPotential]; omega
  | nextEdge G r e c nc _ _ hEdge _ =>
    dsimp only [compNumPotential]
    have he := sum_edgeRank_lt_of_mono G.edgeMark (G.setEdgeMark e .red).edgeMark e
      (by simp [hEdge, compNumEdgeRank])
      (fun x ↦ by by_cases hx : x = e <;> simp [hx, hEdge, compNumEdgeRank])
    simp only [HostGraph.setEdgeMark_nodeMark]
    omega
  | move G r e c nc hGrey =>
    have heRed : G.edgeMark e = .red := hEdgeRed r e rfl
    dsimp only [compNumPotential]
    have hv := sum_nodeRank_lt_of_mono G.nodeMark
      ((((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e)
        true).setNodeMark (G.otherEnd r e) .red).setNodeLabel (G.otherEnd r e)
        (G.nodeLabel (G.otherEnd r e) ++ [Sum.inr c])).nodeMark) (G.otherEnd r e)
      (by simp [hGrey, compNumNodeRank])
      (fun x ↦ by by_cases hx : x = G.otherEnd r e <;> simp [hx, hGrey, compNumNodeRank])
    have he : ∑ f : E, compNumEdgeRank (G.edgeMark f) ≤
        ∑ f : E, compNumEdgeRank
          ((((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e)
            true).setNodeMark (G.otherEnd r e) .red).setNodeLabel (G.otherEnd r e)
            (G.nodeLabel (G.otherEnd r e) ++ [Sum.inr c])).edgeMark f) :=
      Finset.sum_le_sum fun f _ ↦ by by_cases hf : f = e <;> simp [hf, heRed, compNumEdgeRank]
    omega
  | ignore G r e c nc _ =>
    have heRed : G.edgeMark e = .red := hEdgeRed r e rfl
    dsimp only [compNumPotential]
    have he := sum_edgeRank_lt_of_mono G.edgeMark (G.setEdgeMark e .blue).edgeMark e
      (by simp [heRed, compNumEdgeRank])
      (fun x ↦ by by_cases hx : x = e <;> simp [hx, heRed, compNumEdgeRank])
    simp only [HostGraph.setEdgeMark_nodeMark]
    omega
  | back G r e c nc _ hRed _ hDash _ _ =>
    dsimp only [compNumPotential]
    have hv := sum_nodeRank_lt_of_mono G.nodeMark
      (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot
        (G.otherEnd r e) true).nodeMark) r
      (by simp [hRed, compNumNodeRank])
      (fun x ↦ by by_cases hx : x = r <;> simp [hx, hRed, compNumNodeRank])
    have he : ∑ f : E, compNumEdgeRank (G.edgeMark f) ≤
        ∑ f : E, compNumEdgeRank
          (((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot
            (G.otherEnd r e) true).edgeMark f) :=
      Finset.sum_le_sum fun f _ ↦ by by_cases hf : f = e <;> simp [hf, hDash, compNumEdgeRank]
    omega
  | next G r w c nc _ hRed _ _ hGrey =>
    have hwr : w ≠ r := by rintro rfl; rw [hRed] at hGrey; exact NodeMark.noConfusion hGrey
    dsimp only [compNumPotential]
    have hv := sum_nodeRank_lt_of_mono G.nodeMark
      ((((((G.setRoot r false).setNodeMark r .blue).setRoot w true).setNodeMark w
        .red).setNodeLabel w (G.nodeLabel w ++ [Sum.inr (c + 1)])).nodeMark) r
      (by simp [hwr.symm, hRed, compNumNodeRank])
      (fun x ↦ by
        by_cases hxw : x = w
        · subst hxw; simp [hGrey, compNumNodeRank]
        · by_cases hxr : x = r
          · subst hxr; simp [hxw, hRed, compNumNodeRank]
          · simp [hxw, hxr])
    simp only [HostGraph.setNodeLabel_edgeMark, HostGraph.setNodeMark_edgeMark,
      HostGraph.setRoot_edgeMark]
    omega
  | unroot G r c nc _ hRed _ _ _ =>
    dsimp only [compNumPotential]
    have hv := sum_nodeRank_lt_of_mono G.nodeMark
      (((G.setRoot r false).setNodeMark r .blue).nodeMark) r
      (by simp [hRed, compNumNodeRank])
      (fun x ↦ by by_cases hx : x = r <;> simp [hx, hRed, compNumNodeRank])
    simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark]
    omega

/-! ### Undirected DFS Stack & Connected-Component Invariant (`main.tex:265-283`) -/

/-- Undirected DFS stack invariant for `component-numbering`. -/
private structure CompNumStack {V E NL : Type*} [DecidableEq V]
    (G : HostGraph V E (List (NL ⊕ ℕ))) (r : V) (parents : List (V × E)) : Prop where
  uRoot : G.UniqueRoot r
  rRed : G.nodeMark r = .red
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
        (G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming) ∧
        G.otherEnd r e = p ∧
        (∀ i : ℕ, (hi : i + 1 < ((p, e) :: rest).length) →
          let cur := ((p, e) :: rest)[i]'(by omega)
          let nxt := ((p, e) :: rest)[i + 1]'hi
          (G.edgeOrientation cur.1 nxt.2 = some .outgoing ∨
            G.edgeOrientation cur.1 nxt.2 = some .incoming) ∧
          G.otherEnd cur.1 nxt.2 = nxt.1)

private theorem CompNumStack.dash_head_eq {V E NL : Type*} [DecidableEq V]
    {G : HostGraph V E (List (NL ⊕ ℕ))} {r p : V} {e₀ e : E} {tl : List (V × E)}
    (hStk : CompNumStack G r ((p, e₀) :: tl))
    (hDash : G.edgeMark e = .dashed)
    (hInc : G.edgeOrientation r e = some .outgoing ∨ G.edgeOrientation r e = some .incoming) :
    e = e₀ := by
  rcases (hStk.dashIff e).mp hDash with ⟨q, hq, rfl⟩
  rcases List.mem_cons.mp hq with rfl | hq'
  · rfl
  · exfalso
    have hIncE : G.IsIncident r q.2 :=
      (HostGraph.exists_edgeOrientation_iff G r q.2).mp (by rcases hInc with h | h <;> exact ⟨_, h⟩)
    rcases List.mem_iff_getElem.mp hq' with ⟨j, hj, rfl⟩
    have hlink := hStk.chain.2.2 j (by simp; omega)
    simp only [List.getElem_cons_succ] at hlink
    set u₁ := (((p, e₀) :: tl)[j]'(by simp; omega)).1
    have hu₁_mem : u₁ ∈ ((p, e₀) :: tl).map Prod.fst :=
      List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    have hq1_mem : (tl[j]'hj).1 ∈ ((p, e₀) :: tl).map Prod.fst :=
      List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.getElem_mem hj), rfl⟩
    have hr_ne_u₁ : r ≠ u₁ := fun h ↦ hStk.notMemR (h ▸ hu₁_mem)
    have hr_ne_q1 : r ≠ (tl[j]'hj).1 := fun h ↦ hStk.notMemR (h ▸ hq1_mem)
    rcases hlink.1 with ho | hi
    · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G u₁ (tl[j]'hj).2).mp ho
      have h2 := (G.otherEnd_of_outgoing ho).1
      rw [hlink.2] at h2
      rcases (HostGraph.isIncident_iff G r (tl[j]'hj).2).mp hIncE with hs | ht
      · exact hr_ne_u₁ (hs.symm.trans h1.1)
      · exact hr_ne_q1 (ht.symm.trans h2.symm)
    · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G u₁ (tl[j]'hj).2).mp hi
      have h2 := (G.otherEnd_of_incoming hi).1
      rw [hlink.2] at h2
      rcases (HostGraph.isIncident_iff G r (tl[j]'hj).2).mp hIncE with hs | ht
      · exact hr_ne_q1 (hs.symm.trans h2.symm)
      · exact hr_ne_u₁ (ht.symm.trans h1.1)

/-- Full inductive invariant preserved by every `CompNumStep`. -/
private structure CompNumInv {V E NL : Type*} [DecidableEq V]
    (G₀ : HostGraph V E (List (NL ⊕ ℕ))) (st : CompNumState V E NL) : Prop where
  sameStruct : G₀.SameStructure st.graph
  validMarks : ∀ v : V, st.graph.nodeMark v = .grey ∨ st.graph.nodeMark v = .red ∨
    st.graph.nodeMark v = .blue
  edgeDone : ∀ e : E, st.graph.edgeMark e ≠ .unmarked → st.graph.edgeMark e ≠ .red →
    st.graph.nodeMark (st.graph.src e) ≠ .grey ∧ st.graph.nodeMark (st.graph.tgt e) ≠ .grey
  blueClosed : ∀ u v : V, st.graph.nodeMark u = .blue → G₀.toSimpleGraph.Adj u v →
    st.graph.nodeMark v ≠ .grey
  numbering : ∃ cid : V → Option ℕ,
    (∀ v : V, st.graph.nodeMark v = .grey →
      cid v = none ∧ st.graph.nodeLabel v = G₀.nodeLabel v) ∧
    (∀ v : V, st.graph.nodeMark v ≠ .grey →
      ∃ k : ℕ, cid v = some k ∧ 1 ≤ k ∧ k ≤ st.curId ∧
        st.graph.nodeLabel v = G₀.nodeLabel v ++ [Sum.inr k]) ∧
    (∀ u v : V, ∀ k : ℕ, cid u = some k → cid v = some k → G₀.toSimpleGraph.Reachable u v) ∧
    (∀ u v : V, ∀ k₁ k₂ : ℕ, cid u = some k₁ → cid v = some k₂ →
      G₀.toSimpleGraph.Reachable u v → k₁ = k₂) ∧
    (∀ v : V, st.graph.nodeMark v = .red → cid v = some st.curId) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ st.curId → ∃ v : V, cid v = some k)
  countRel : (st.curId = 0 → st.nextCalls = 0) ∧ (1 ≤ st.curId → st.curId = st.nextCalls + 1)
  modeInv :
    match st.mode with
    | .start =>
        st.curId = 0 ∧ st.nextCalls = 0 ∧ st.graph.NoRoot ∧
        (∀ v : V, st.graph.nodeMark v = .grey) ∧ (∀ e : E, st.graph.edgeMark e = .unmarked)
    | .dfs =>
        1 ≤ st.curId ∧ (∀ e : E, st.graph.edgeMark e ≠ .red) ∧
        ∃ (r : V) (parents : List (V × E)), CompNumStack st.graph r parents
    | .afterNextEdge r e =>
        1 ≤ st.curId ∧ st.graph.edgeMark e = .red ∧
        (∀ f : E, st.graph.edgeMark f = .red → f = e) ∧
        (st.graph.edgeOrientation r e = some .outgoing ∨
          st.graph.edgeOrientation r e = some .incoming) ∧
        ∃ parents : List (V × E), CompNumStack st.graph r parents
    | .halted =>
        st.graph.NoRoot ∧ (∀ v : V, st.graph.nodeMark v = .blue)

private theorem compNumInv_init {V E NL : Type*} [DecidableEq V]
    {G₀ : HostGraph V E (List (NL ⊕ ℕ))} (hIn : G₀.IsGreyUnmarkedInput) :
    CompNumInv G₀ ⟨G₀, .start, 0, 0⟩ where
  sameStruct := HostGraph.SameStructure.refl G₀
  validMarks v := Or.inl (hIn.1 v).2
  edgeDone e he _ := absurd (hIn.2 e) he
  blueClosed u _ hu _ := by simp [(hIn.1 u).2] at hu
  numbering := ⟨fun _ ↦ none, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun v hv ↦ absurd (hIn.1 v).2 hv,
    (fun _ _ _ h ↦ by cases h),
    (fun _ _ _ _ h ↦ by cases h),
    (fun v hv ↦ by simp [(hIn.1 v).2] at hv),
    (fun k h1 h0 ↦ by dsimp only at h0; omega)⟩
  countRel := ⟨fun _ ↦ rfl, (fun h ↦ by dsimp only at h; omega)⟩
  modeInv := ⟨rfl, rfl, fun v ↦ (hIn.1 v).1, fun v ↦ (hIn.1 v).2, fun e ↦ hIn.2 e⟩

private theorem compNum_nonGrey_of_adj_at_root {V E NL : Type*} [DecidableEq V]
    {G₀ G : HostGraph V E (List (NL ⊕ ℕ))} {r v : V}
    (hStruct : G₀.SameStructure G)
    (hNoRedE : ∀ e : E, G.edgeMark e ≠ .red)
    (hEdgeDone : ∀ e : E, G.edgeMark e ≠ .unmarked → G.edgeMark e ≠ .red →
      G.nodeMark (G.src e) ≠ .grey ∧ G.nodeMark (G.tgt e) ≠ .grey)
    (hNoUnm : ∀ f : E, G.edgeMark f = .unmarked →
      G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
    (hadj : G₀.toSimpleGraph.Adj r v) :
    G.nodeMark v ≠ .grey := by
  rw [hStruct.toSimpleGraph_eq] at hadj
  rcases hadj with ⟨hne, f, hf⟩
  have hInc : G.edgeOrientation r f = some .outgoing ∨ G.edgeOrientation r f = some .incoming := by
    rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · left; rw [HostGraph.edgeOrientation_eq_outgoing_iff]; exact ⟨hs, ht.symm ▸ hne.symm⟩
    · right; rw [HostGraph.edgeOrientation_eq_incoming_iff]; exact ⟨ht, hs.symm ▸ hne.symm⟩
  have hfm : G.edgeMark f ≠ .unmarked := fun h ↦ by
    rcases hInc with ho | hi
    · exact (hNoUnm f h).1 ho
    · exact (hNoUnm f h).2 hi
  have hnu := hEdgeDone f hfm (hNoRedE f)
  rcases hf with ⟨_, ht⟩ | ⟨hs, _⟩
  · rw [← ht]; exact hnu.2
  · rw [← hs]; exact hnu.1

private theorem compNum_closed_reach {V E NL : Type*} [DecidableEq V]
    {G₀ G : HostGraph V E (List (NL ⊕ ℕ))} {r : V}
    (hStruct : G₀.SameStructure G)
    (hMarks : ∀ v : V, G.nodeMark v = .grey ∨ G.nodeMark v = .red ∨ G.nodeMark v = .blue)
    (hNoRedE : ∀ e : E, G.edgeMark e ≠ .red)
    (hEdgeDone : ∀ e : E, G.edgeMark e ≠ .unmarked → G.edgeMark e ≠ .red →
      G.nodeMark (G.src e) ≠ .grey ∧ G.nodeMark (G.tgt e) ≠ .grey)
    (hBlueCl : ∀ u v : V, G.nodeMark u = .blue → G₀.toSimpleGraph.Adj u v → G.nodeMark v ≠ .grey)
    (hRedOnly : ∀ v : V, G.nodeMark v = .red → v = r)
    (hNoUnm : ∀ f : E, G.edgeMark f = .unmarked →
      G.edgeOrientation r f ≠ some .outgoing ∧ G.edgeOrientation r f ≠ some .incoming)
    {u v : V} (hu : G.nodeMark u ≠ .grey) (hreach : G₀.toSimpleGraph.Reachable u v) :
    G.nodeMark v ≠ .grey := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact hu
  | @cons x y _ hadj _ ih =>
    apply ih
    rcases hMarks x with hg | hr | hb
    · exact absurd hg hu
    · have hxr := hRedOnly x hr
      subst hxr
      exact compNum_nonGrey_of_adj_at_root hStruct hNoRedE hEdgeDone hNoUnm hadj
    · exact hBlueCl x y hb hadj

private theorem uniqueRoot_swap {V E NL : Type*} [DecidableEq V]
    {G : HostGraph V E NL} {r w : V} (hu : G.UniqueRoot r) :
    ((G.setRoot r false).setRoot w true).UniqueRoot w := by
  intro x
  by_cases hxw : x = w
  · simp [hxw]
  · by_cases hxr : x = r
    · simp [hxr]
    · have hf : G.isRoot x = false := by
        cases hrx : G.isRoot x
        · rfl
        · exact absurd ((hu x).mp hrx) hxr
      simp [hxw, hxr, hf]

private theorem parents_nil_of_noDash {V E NL : Type*} [DecidableEq V]
    {G : HostGraph V E (List (NL ⊕ ℕ))} {r : V} {parents : List (V × E)}
    (hStk : CompNumStack G r parents)
    (hNoDash : ∀ e : E, G.edgeMark e = .dashed →
      G.edgeOrientation r e ≠ some .outgoing ∧ G.edgeOrientation r e ≠ some .incoming) :
    parents = [] := by
  cases parents with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨p, e⟩
    exfalso
    have hp := hStk.parProp (p, e) List.mem_cons_self
    rcases hStk.chain.1 with ho | hi
    · exact (hNoDash e hp.2).1 ho
    · exact (hNoDash e hp.2).2 hi

private theorem compNumInv_step {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E (List (NL ⊕ ℕ))} {st₁ st₂ : CompNumState V E NL}
    (hInv : CompNumInv G₀ st₁) (hStep : CompNumStep st₁ st₂) :
    CompNumInv G₀ st₂ := by
  rcases hInv with ⟨hStruct, hMarks, hEdgeDone, hBlueCl, hNum, hCnt, hMode⟩
  cases hStep <;> dsimp only at *
  case init G v hGrey hNoRoot =>
    rcases hMode with ⟨_, _, hNoRoots, hAllGrey, hAllUnm⟩
    refine ⟨hStruct, ?_, ?_, ?_, ?_, ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ rfl⟩,
      le_rfl, fun e ↦ by simp [hAllUnm e], v, [], ?_⟩
    · intro x; by_cases hx : x = v <;> simp [hx, hAllGrey x]
    · intro e he _; simp [hAllUnm e] at he
    · intro u _ hu _; by_cases huv : u = v <;> simp [huv, hAllGrey u] at hu
    · rcases hNum with ⟨cid, hGr, _, _, _, _, _⟩
      refine ⟨Function.update cid v (some 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxv : x ≠ v := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeLabel_nodeLabel, hxv, ↓reduceIte,
          HostGraph.setNodeMark_nodeLabel, HostGraph.setRoot_nodeLabel, Function.update_of_ne hxv]
        exact hGr x (hAllGrey x)
      · intro x hx
        have hxv : x = v := by by_contra hne; simp [hne, hAllGrey x] at hx
        subst hxv
        exact ⟨1, by simp, le_rfl, le_rfl, by simp [(hGr x (hAllGrey x)).2]⟩
      · intro x y k hx hy
        have hx0 : x = v := by
          by_contra hne; rw [Function.update_of_ne hne, (hGr x (hAllGrey x)).1] at hx; cases hx
        have hy0 : y = v := by
          by_contra hne; rw [Function.update_of_ne hne, (hGr y (hAllGrey y)).1] at hy; cases hy
        subst hx0; subst hy0; exact SimpleGraph.Reachable.refl _
      · intro x y k₁ k₂ hx hy _
        have hx0 : x = v := by
          by_contra hne; rw [Function.update_of_ne hne, (hGr x (hAllGrey x)).1] at hx; cases hx
        have hy0 : y = v := by
          by_contra hne; rw [Function.update_of_ne hne, (hGr y (hAllGrey y)).1] at hy; cases hy
        subst hx0; subst hy0
        simp only [Function.update_self, Option.some.injEq] at hx hy
        exact hx.symm.trans hy
      · intro x hx
        have hxv : x = v := by by_contra hne; simp [hne, hAllGrey x] at hx
        subst hxv; simp
      · intro k h1 hk1
        dsimp only at hk1
        have hk : k = 1 := by omega
        subst hk; exact ⟨v, by simp⟩
    · refine ⟨?_, by simp, fun _ hp ↦ by simp at hp, ?_, ?_, List.nodup_nil, by simp,
        List.nodup_nil, trivial⟩
      · intro x; by_cases hx : x = v <;> simp [hx, hNoRoots x]
      · intro x; by_cases hx : x = v <;> simp [hx, hAllGrey x]
      · intro e; simp [hAllUnm e]
  case emptyDone G hNoGrey =>
    rcases hMode with ⟨_, _, hNoRoots, hAllGrey, _⟩
    exact ⟨hStruct, hMarks, hEdgeDone, hBlueCl, hNum, hCnt, hNoRoots,
      fun v ↦ absurd (hAllGrey v) (hNoGrey v)⟩
  case nextEdge G r e c nc hRoot hRed hEdge hInc =>
    rcases hMode with ⟨hc1, hNoRedE, r', parents, hStk⟩
    have hr : r = r' := (hStk.uRoot r).mp hRoot
    subst hr
    refine ⟨hStruct, hMarks, ?_, hBlueCl, hNum, hCnt, hc1, by simp, ?_, hInc, parents, ?_⟩
    · intro f hfu hfr
      have hfe : f ≠ e := by rintro rfl; simp at hfr
      simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hfu hfr
      exact hEdgeDone f hfu hfr
    · intro f hf
      by_contra hfe
      simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
      exact hNoRedE f hf
    · refine ⟨hStk.uRoot, hStk.rRed, ?_, hStk.redIff, ?_, hStk.nodupV, hStk.notMemR,
        hStk.nodupE, ?_⟩
      · intro p hp
        have hp1 := hStk.parProp p hp
        have hpe : p.2 ≠ e := by
          rintro hEq; rw [hEq, hEdge] at hp1; exact EdgeMark.noConfusion hp1.2
        exact ⟨hp1.1, by simp [hpe, hp1.2]⟩
      · intro f
        by_cases hfe : f = e
        · subst hfe
          simp only [HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff,
            not_exists, not_and]
          intro p hp heq
          have hd := (hStk.parProp p hp).2
          rw [heq, hEdge] at hd; exact EdgeMark.noConfusion hd
        · simp [hfe, hStk.dashIff f]
      · cases parents with
        | nil => trivial
        | cons hd tl => exact hStk.chain
  case move G r e c nc hGrey =>
    rcases hMode with ⟨hc1, heRed, hUniqRed, hInc, parents, hStk⟩
    set w := G.otherEnd r e
    have hw_ne_r : w ≠ r := by
      rcases hInc with ho | hi
      · exact (G.otherEnd_of_outgoing ho).2
      · exact (G.otherEnd_of_incoming hi).2
    have hw_not_par : w ∉ parents.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have hpr := (hStk.parProp p hp).1
      rw [hpeq, hGrey] at hpr; exact NodeMark.noConfusion hpr
    have he_not_par : e ∉ parents.map Prod.snd := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      have hpd := (hStk.parProp p hp).2
      rw [hpeq, heRed] at hpd; exact EdgeMark.noConfusion hpd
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
    have hadjRW : G₀.toSimpleGraph.Adj r w := by
      rw [hStruct.toSimpleGraph_eq]
      exact G.adj_otherEnd_of_nonLoop hInc
    refine ⟨hStruct, ?_, ?_, ?_, ?_, hCnt, hc1, ?_, w, (r, e) :: parents, ?_⟩
    · intro x; by_cases hx : x = w <;> simp [hx, hMarks x]
    · intro f hfu hfr
      by_cases hfe : f = e
      · subst hfe
        rcases hInc with ho | hi
        · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r f).mp ho
          have hw_eq : w = G.tgt f := (G.otherEnd_of_outgoing ho).1
          simp [h1.1, ← hw_eq, hStk.rRed, hw_ne_r.symm]
        · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r f).mp hi
          have hw_eq : w = G.src f := (G.otherEnd_of_incoming hi).1
          simp [h1.1, ← hw_eq, hStk.rRed, hw_ne_r.symm]
      · simp only [HostGraph.setNodeLabel_edgeMark, HostGraph.setNodeMark_edgeMark,
          HostGraph.setRoot_edgeMark, HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hfu hfr
        have hp := hEdgeDone f hfu hfr
        exact ⟨by by_cases hs : G.src f = w <;> simp [hs, hp.1],
               by by_cases ht : G.tgt f = w <;> simp [ht, hp.2]⟩
    · intro u v hu hadj
      have huw : u ≠ w := by rintro rfl; simp at hu
      simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, huw, ↓reduceIte,
        HostGraph.setRoot_nodeMark, HostGraph.setEdgeMark_nodeMark] at hu
      by_cases hvw : v = w <;> simp [hvw, hBlueCl u v hu hadj]
    · rcases hNum with ⟨cid, hGr, hNG, hSame, hDiff, hRedCid, hSurj⟩
      have hrCid : cid r = some c := hRedCid r hStk.rRed
      refine ⟨Function.update cid w (some c), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxw : x ≠ w := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw, ↓reduceIte,
          HostGraph.setRoot_nodeMark, HostGraph.setEdgeMark_nodeMark] at hx
        simp only [HostGraph.setNodeLabel_nodeLabel, hxw, ↓reduceIte,
          HostGraph.setNodeMark_nodeLabel, HostGraph.setRoot_nodeLabel,
          HostGraph.setEdgeMark_nodeLabel, Function.update_of_ne hxw]
        exact hGr x hx
      · intro x hx
        by_cases hxw : x = w
        · subst hxw
          exact ⟨c, by simp, hc1, le_rfl, by simp [(hGr w hGrey).2]⟩
        · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw,
            ↓reduceIte, HostGraph.setRoot_nodeMark, HostGraph.setEdgeMark_nodeMark] at hx
          rcases hNG x hx with ⟨k, hk, h1, hle, hlbl⟩
          exact ⟨k, by simp [hxw, hk], h1, hle, by simp [hxw, hlbl]⟩
      · intro x y k hx hy
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · subst hxw; subst hyw; exact SimpleGraph.Reachable.refl _
        · subst hxw
          simp only [Function.update_self, Option.some.injEq] at hx; subst hx
          rw [Function.update_of_ne hyw] at hy
          exact hadjRW.symm.reachable.trans (hSame r y c hrCid hy)
        · subst hyw
          simp only [Function.update_self, Option.some.injEq] at hy; subst hy
          rw [Function.update_of_ne hxw] at hx
          exact (hSame x r c hx hrCid).trans hadjRW.reachable
        · rw [Function.update_of_ne hxw] at hx; rw [Function.update_of_ne hyw] at hy
          exact hSame x y k hx hy
      · intro x y k₁ k₂ hx hy hreach
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · subst hxw; subst hyw
          simp only [Function.update_self, Option.some.injEq] at hx hy; exact hx.symm.trans hy
        · subst hxw
          simp only [Function.update_self, Option.some.injEq] at hx
          rw [Function.update_of_ne hyw] at hy; rw [← hx]
          exact hDiff r y c k₂ hrCid hy (hadjRW.reachable.trans hreach)
        · subst hyw
          simp only [Function.update_self, Option.some.injEq] at hy
          rw [Function.update_of_ne hxw] at hx; rw [← hy]
          exact hDiff x r k₁ c hx hrCid (hreach.trans hadjRW.symm.reachable)
        · rw [Function.update_of_ne hxw] at hx; rw [Function.update_of_ne hyw] at hy
          exact hDiff x y k₁ k₂ hx hy hreach
      · intro x hx
        by_cases hxw : x = w
        · subst hxw; simp
        · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw,
            ↓reduceIte, HostGraph.setRoot_nodeMark, HostGraph.setEdgeMark_nodeMark] at hx
          rw [Function.update_of_ne hxw]; exact hRedCid x hx
      · intro k h1 hle
        rcases hSurj k h1 hle with ⟨x, hx⟩
        have hxw : x ≠ w := by rintro rfl; rw [(hGr w hGrey).1] at hx; cases hx
        exact ⟨x, by rw [Function.update_of_ne hxw]; exact hx⟩
    · intro f hf
      by_cases hfe : f = e
      · simp [hfe] at hf
      · simp only [HostGraph.setNodeLabel_edgeMark, HostGraph.setNodeMark_edgeMark,
          HostGraph.setRoot_edgeMark, HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hfe (hUniqRed f hf)
    · refine ⟨?_, by simp, ?_, ?_, ?_, List.nodup_cons.mpr ⟨hStk.notMemR, hStk.nodupV⟩,
        by simp [hw_ne_r, hw_not_par], List.nodup_cons.mpr ⟨he_not_par, hStk.nodupE⟩, ?_⟩
      · intro x
        simpa using uniqueRoot_swap hStk.uRoot (w := w) x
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
        · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw,
            ↓reduceIte, HostGraph.setRoot_nodeMark, HostGraph.setEdgeMark_nodeMark, hStk.redIff x,
            List.mem_cons, exists_eq_or_imp, false_or]
          rw [eq_comm (a := r)]
      · intro f
        by_cases hfe : f = e
        · simp [hfe]
        · simp only [HostGraph.setNodeLabel_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setRoot_edgeMark, HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte,
            hStk.dashIff f, List.mem_cons, exists_eq_or_imp]
          simp [Ne.symm hfe]
      · refine ⟨hIncSym.1, hIncSym.2, fun i hi ↦ ?_⟩
        cases parents with
        | nil => simp at hi
        | cons hd tl =>
          cases i with
          | zero => exact ⟨hStk.chain.1, hStk.chain.2.1⟩
          | succ m => exact hStk.chain.2.2 m (by simp at hi ⊢; omega)
  case ignore G r e c nc hNotGrey =>
    rcases hMode with ⟨hc1, heRed, hUniqRed, hInc, parents, hStk⟩
    refine ⟨hStruct, hMarks, ?_, hBlueCl, hNum, hCnt, hc1, ?_, r, parents, ?_⟩
    · intro f hfu hfr
      by_cases hfe : f = e
      · subst hfe
        rcases hInc with ho | hi
        · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r f).mp ho
          have h2 : G.otherEnd r f = G.tgt f := (G.otherEnd_of_outgoing ho).1
          exact ⟨by simp [h1.1, hStk.rRed], by simpa [h2] using hNotGrey⟩
        · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r f).mp hi
          have h2 : G.otherEnd r f = G.src f := (G.otherEnd_of_incoming hi).1
          exact ⟨by simpa [h2] using hNotGrey, by simp [h1.1, hStk.rRed]⟩
      · simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hfu hfr
        exact hEdgeDone f hfu hfr
    · intro f hf
      by_cases hfe : f = e
      · simp [hfe] at hf
      · simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hfe (hUniqRed f hf)
    · refine ⟨hStk.uRoot, hStk.rRed, ?_, hStk.redIff, ?_, hStk.nodupV, hStk.notMemR,
        hStk.nodupE, ?_⟩
      · intro p hp
        have hp1 := hStk.parProp p hp
        have hpe : p.2 ≠ e := by
          rintro hEq; rw [hEq, heRed] at hp1; exact EdgeMark.noConfusion hp1.2
        exact ⟨hp1.1, by simp [hpe, hp1.2]⟩
      · intro f
        by_cases hfe : f = e
        · subst hfe
          simp only [HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff,
            not_exists, not_and]
          intro p hp heq
          have hd := (hStk.parProp p hp).2
          rw [heq, heRed] at hd; exact EdgeMark.noConfusion hd
        · simp [hfe, hStk.dashIff f]
      · cases parents with
        | nil => trivial
        | cons hd tl => exact hStk.chain
  case back G r e c nc hRoot hRed hNoUnm hDash hInc _ =>
    rcases hMode with ⟨hc1, hNoRedE, r', parents, hStk⟩
    have hr : r = r' := (hStk.uRoot r).mp hRoot
    subst hr
    cases parents with
    | nil =>
      exfalso; have := (hStk.dashIff e).mp hDash; simp at this
    | cons hd tl =>
      rcases hd with ⟨p, e₀⟩
      have he_eq : e = e₀ := hStk.dash_head_eq hDash hInc
      subst he_eq
      have hp_eq : G.otherEnd r e = p := hStk.chain.2.1
      have hp_ne_r : p ≠ r := fun h ↦ hStk.notMemR (by simp [h])
      have hp_red : G.nodeMark p = .red := (hStk.parProp (p, e) List.mem_cons_self).1
      have hp_not_tl : p ∉ tl.map Prod.fst := (List.nodup_cons.mp hStk.nodupV).1
      have he_not_tl : e ∉ tl.map Prod.snd := (List.nodup_cons.mp hStk.nodupE).1
      refine ⟨hStruct, ?_, ?_, ?_, ?_, hCnt, hc1, ?_, p, tl, ?_⟩
      · intro x; by_cases hx : x = r <;> simp [hx, hMarks x]
      · intro f hfu hfr
        by_cases hfe : f = e
        · subst hfe
          rcases hInc with ho | hi
          · have h1 := (HostGraph.edgeOrientation_eq_outgoing_iff G r f).mp ho
            have h2 := (G.otherEnd_of_outgoing ho).1; rw [hp_eq] at h2
            simp [h1.1, ← h2, hp_ne_r, hp_red]
          · have h1 := (HostGraph.edgeOrientation_eq_incoming_iff G r f).mp hi
            have h2 := (G.otherEnd_of_incoming hi).1; rw [hp_eq] at h2
            simp [h1.1, ← h2, hp_ne_r, hp_red]
        · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hfu hfr
          have hp := hEdgeDone f hfu hfr
          exact ⟨by by_cases hs : G.src f = r <;> simp [hs, hp.1],
                 by by_cases ht : G.tgt f = r <;> simp [ht, hp.2]⟩
      · intro u v hu hadj
        by_cases hur : u = r
        · subst hur
          have hvng := compNum_nonGrey_of_adj_at_root hStruct hNoRedE hEdgeDone hNoUnm hadj
          by_cases hvr : v = u <;> simp [hvr, hvng]
        · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark] at hu
          by_cases hvr : v = r <;> simp [hvr, hBlueCl u v hu hadj]
      · rcases hNum with ⟨cid, hGr, hNG, hSame, hDiff, hRedCid, hSurj⟩
        refine ⟨cid, ?_, ?_, hSame, hDiff, ?_, hSurj⟩
        · intro x hx
          have hxr : x ≠ r := by rintro rfl; simp at hx
          simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark] at hx
          exact hGr x hx
        · intro x hx
          by_cases hxr : x = r
          · subst hxr; exact hNG x (by simp [hRed])
          · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
              HostGraph.setEdgeMark_nodeMark] at hx
            exact hNG x hx
        · intro x hx
          have hxr : x ≠ r := by rintro rfl; simp at hx
          simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
            HostGraph.setEdgeMark_nodeMark] at hx
          exact hRedCid x hx
      · intro f hf
        by_cases hfe : f = e
        · simp [hfe] at hf
        · simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
            HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
          exact hNoRedE f hf
      · refine ⟨?_, by simp [hp_ne_r, hp_red], ?_, ?_, ?_,
          (List.nodup_cons.mp hStk.nodupV).2, hp_not_tl,
          (List.nodup_cons.mp hStk.nodupE).2, ?_⟩
        · intro x
          rw [hp_eq]
          simpa using uniqueRoot_swap hStk.uRoot (w := p) x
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
          · simp only [HostGraph.setRoot_nodeMark, HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
              HostGraph.setEdgeMark_nodeMark, hStk.redIff x, List.mem_cons, exists_eq_or_imp,
              false_or]
            exact ⟨fun | .inl rfl => .inl rfl | .inr h => .inr h,
                   fun | .inl rfl => .inl rfl | .inr h => .inr h⟩
        · intro f
          by_cases hfe : f = e
          · subst hfe
            simp only [HostGraph.setRoot_edgeMark, HostGraph.setNodeMark_edgeMark,
              HostGraph.setEdgeMark_edgeMark, ↓reduceIte, reduceCtorEq, false_iff, not_exists,
              not_and]
            intro q hq heq; exact he_not_tl (List.mem_map.mpr ⟨q, hq, heq⟩)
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
  case next G r w c nc hRoot hRed hNoUnm hNoDash hGrey =>
    rcases hMode with ⟨hc1, hNoRedE, r', parents, hStk⟩
    have hr : r = r' := (hStk.uRoot r).mp hRoot
    subst hr
    have hParNil : parents = [] := parents_nil_of_noDash hStk hNoDash
    subst hParNil
    have hRedOnly : ∀ x : V, G.nodeMark x = .red → x = r := fun x hx ↦ by
      simpa using (hStk.redIff x).mp hx
    have hwr : w ≠ r := by rintro rfl; rw [hRed] at hGrey; exact NodeMark.noConfusion hGrey
    refine ⟨hStruct, ?_, ?_, ?_, ?_,
      ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ by dsimp only; have := hCnt.2 hc1; omega⟩,
      by dsimp only; omega, hNoRedE, w, [], ?_⟩
    · intro x; by_cases hxw : x = w; · simp [hxw]
      by_cases hxr : x = r
      · simp [hxr, hwr.symm]
      · simp [hxw, hxr, hMarks x]
    · intro f hfu hfr
      have hp := hEdgeDone f hfu hfr
      refine ⟨?_, ?_⟩
      · by_cases hsw : G.src f = w; · simp [hsw]
        by_cases hsr : G.src f = r
        · simp [hsr, hwr.symm]
        · simp [hsw, hsr, hp.1]
      · by_cases htw : G.tgt f = w; · simp [htw]
        by_cases htr : G.tgt f = r
        · simp [htr, hwr.symm]
        · simp [htw, htr, hp.2]
    · intro u v hu hadj
      have huw : u ≠ w := by rintro rfl; simp at hu
      by_cases hur : u = r
      · subst hur
        have hvng := compNum_nonGrey_of_adj_at_root hStruct hNoRedE hEdgeDone hNoUnm hadj
        by_cases hvw : v = w; · simp [hvw]
        by_cases hvr : v = u
        · simp [hvr, hwr.symm]
        · simp [hvw, hvr, hvng]
      · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, huw, hur,
          ↓reduceIte, HostGraph.setRoot_nodeMark] at hu
        have hvng := hBlueCl u v hu hadj
        by_cases hvw : v = w; · simp [hvw]
        by_cases hvr : v = r
        · simp [hvr, hwr.symm]
        · simp [hvw, hvr, hvng]
    · rcases hNum with ⟨cid, hGr, hNG, hSame, hDiff, _, hSurj⟩
      refine ⟨Function.update cid w (some (c + 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxw : x ≠ w := by rintro rfl; simp at hx
        have hxr : x ≠ r := by rintro rfl; simp [hwr.symm] at hx
        simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw, hxr,
          ↓reduceIte, HostGraph.setRoot_nodeMark] at hx
        simp only [HostGraph.setNodeLabel_nodeLabel, hxw, ↓reduceIte,
          HostGraph.setNodeMark_nodeLabel, HostGraph.setRoot_nodeLabel, Function.update_of_ne hxw]
        exact hGr x hx
      · intro x hx
        by_cases hxw : x = w
        · subst hxw
          exact ⟨c + 1, by simp, by omega, le_rfl, by simp [(hGr x hGrey).2]⟩
        · by_cases hxr : x = r
          · subst hxr
            rcases hNG x (by simp [hRed]) with ⟨k, hk, h1, hle, hlbl⟩
            exact ⟨k, by simp [hxw, hk], h1, by dsimp only; omega, by simp [hxw, hlbl]⟩
          · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw, hxr,
              ↓reduceIte, HostGraph.setRoot_nodeMark] at hx
            rcases hNG x hx with ⟨k, hk, h1, hle, hlbl⟩
            exact ⟨k, by simp [hxw, hk], h1, by dsimp only; omega, by simp [hxw, hlbl]⟩
      · intro x y k hx hy
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · subst hxw; subst hyw; exact SimpleGraph.Reachable.refl _
        · subst hxw
          simp only [Function.update_self, Option.some.injEq] at hx
          rw [Function.update_of_ne hyw] at hy
          exfalso
          have hyng : G.nodeMark y ≠ .grey := by
            intro hg; rw [(hGr y hg).1] at hy; cases hy
          rcases hNG y hyng with ⟨k', hk', _, hle, _⟩
          rw [hy, Option.some.injEq] at hk'; omega
        · subst hyw
          simp only [Function.update_self, Option.some.injEq] at hy
          rw [Function.update_of_ne hxw] at hx
          exfalso
          have hxng : G.nodeMark x ≠ .grey := by
            intro hg; rw [(hGr x hg).1] at hx; cases hx
          rcases hNG x hxng with ⟨k', hk', _, hle, _⟩
          rw [hx, Option.some.injEq] at hk'; omega
        · rw [Function.update_of_ne hxw] at hx; rw [Function.update_of_ne hyw] at hy
          exact hSame x y k hx hy
      · intro x y k₁ k₂ hx hy hreach
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · subst hxw; subst hyw
          simp only [Function.update_self, Option.some.injEq] at hx hy; exact hx.symm.trans hy
        · subst hxw
          rw [Function.update_of_ne hyw] at hy
          exfalso
          have hyng : G.nodeMark y ≠ .grey := by
            intro hg; rw [(hGr y hg).1] at hy; cases hy
          exact compNum_closed_reach hStruct hMarks hNoRedE hEdgeDone hBlueCl hRedOnly hNoUnm
            hyng hreach.symm hGrey
        · subst hyw
          rw [Function.update_of_ne hxw] at hx
          exfalso
          have hxng : G.nodeMark x ≠ .grey := by
            intro hg; rw [(hGr x hg).1] at hx; cases hx
          exact compNum_closed_reach hStruct hMarks hNoRedE hEdgeDone hBlueCl hRedOnly hNoUnm
            hxng hreach hGrey
        · rw [Function.update_of_ne hxw] at hx; rw [Function.update_of_ne hyw] at hy
          exact hDiff x y k₁ k₂ hx hy hreach
      · intro x hx
        by_cases hxw : x = w
        · subst hxw; simp
        · exfalso
          by_cases hxr : x = r
          · subst hxr; simp [hxw] at hx
          · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw, hxr,
              ↓reduceIte, HostGraph.setRoot_nodeMark] at hx
            exact hxr (hRedOnly x hx)
      · intro k h1 hle
        dsimp only at hle
        by_cases hkc : k = c + 1
        · subst hkc; exact ⟨w, by simp⟩
        · rcases hSurj k h1 (by omega) with ⟨x, hx⟩
          have hxw : x ≠ w := by rintro rfl; rw [(hGr x hGrey).1] at hx; cases hx
          exact ⟨x, by rw [Function.update_of_ne hxw]; exact hx⟩
    · refine ⟨?_, by simp, fun _ hp ↦ by simp at hp, ?_, ?_, List.nodup_nil, by simp,
        List.nodup_nil, trivial⟩
      · intro x
        simpa using uniqueRoot_swap hStk.uRoot (w := w) x
      · intro x
        by_cases hxw : x = w
        · simp [hxw]
        · by_cases hxr : x = r
          · subst hxr; simp [hxw]
          · simp only [HostGraph.setNodeLabel_nodeMark, HostGraph.setNodeMark_nodeMark, hxw, hxr,
              ↓reduceIte, HostGraph.setRoot_nodeMark, hStk.redIff x, List.not_mem_nil, false_and,
              exists_false, or_false]
      · intro f
        have := hStk.dashIff f
        simpa using this
  case unroot G r c nc hRoot hRed hNoUnm hNoDash hNoGrey =>
    rcases hMode with ⟨hc1, hNoRedE, r', parents, hStk⟩
    have hr : r = r' := (hStk.uRoot r).mp hRoot
    subst hr
    have hParNil : parents = [] := parents_nil_of_noDash hStk hNoDash
    subst hParNil
    have hRedOnly : ∀ x : V, G.nodeMark x = .red → x = r := fun x hx ↦ by
      simpa using (hStk.redIff x).mp hx
    refine ⟨hStruct, ?_, ?_, ?_, ?_, hCnt, ?_, ?_⟩
    · intro x; by_cases hx : x = r <;> simp [hx, hMarks x]
    · intro f hfu hfr
      have hp := hEdgeDone f hfu hfr
      exact ⟨by by_cases hs : G.src f = r <;> simp [hs, hp.1],
             by by_cases ht : G.tgt f = r <;> simp [ht, hp.2]⟩
    · intro u v hu hadj
      by_cases hur : u = r
      · subst hur
        have hvng := compNum_nonGrey_of_adj_at_root hStruct hNoRedE hEdgeDone hNoUnm hadj
        by_cases hvr : v = u <;> simp [hvr, hvng]
      · simp only [HostGraph.setNodeMark_nodeMark, hur, ↓reduceIte,
          HostGraph.setRoot_nodeMark] at hu
        by_cases hvr : v = r <;> simp [hvr, hBlueCl u v hu hadj]
    · rcases hNum with ⟨cid, hGr, hNG, hSame, hDiff, _, hSurj⟩
      refine ⟨cid, ?_, ?_, hSame, hDiff, ?_, hSurj⟩
      · intro x hx
        have hxr : x ≠ r := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
          HostGraph.setRoot_nodeMark] at hx
        exact absurd hx (hNoGrey x)
      · intro x _; exact hNG x (hNoGrey x)
      · intro x hx
        have hxr : x ≠ r := by rintro rfl; simp at hx
        simp only [HostGraph.setNodeMark_nodeMark, hxr, ↓reduceIte,
          HostGraph.setRoot_nodeMark] at hx
        exact absurd (hRedOnly x hx) hxr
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
        rcases hMarks x with hg | hr' | hb
        · exact absurd hg (hNoGrey x)
        · exact absurd (hRedOnly x hr') hxr
        · exact hb

private theorem compNumInv_reachable {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E (List (NL ⊕ ℕ))} {st : CompNumState V E NL}
    (hIn : G₀.IsGreyUnmarkedInput)
    (hRun : Relation.ReflTransGen CompNumStep ⟨G₀, .start, 0, 0⟩ st) :
    CompNumInv G₀ st := by
  have h0 := compNumInv_init hIn
  induction hRun with
  | refl => exact h0
  | tail _ hstep ih => exact compNumInv_step ih hstep

/-- **Headline Correctness Theorem for `component-numbering` (`main.tex:265-272`)**: on every
grey/unmarked host graph `G` (unbounded degree, disconnected, parallel edges and self-loops
permitted), every execution terminates with a structurally isomorphic graph `G'` and a
component-ID map `cid : V → ℕ` such that:
1. every node label has `Sum.inr (cid v)` appended,
2. `cid u = cid v ↔ G.toSimpleGraph.Reachable u v` (unique identifier per connected component),
3. `cid` surjects onto `{1, ..., numComps}` where
   `numComps = Fintype.card G.toSimpleGraph.ConnectedComponent`. -/
theorem compNumExec_correct {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G G' : HostGraph V E (List (NL ⊕ ℕ))} {numComps nextCalls : ℕ}
    (hIn : G.IsGreyUnmarkedInput)
    (hExec : CompNumExec G G' numComps nextCalls) :
    G.SameStructure G' ∧
    G'.NoRoot ∧
    (∀ v : V, G'.nodeMark v = .blue) ∧
    (∃ cid : V → ℕ,
      (∀ v : V, G'.nodeLabel v = G.nodeLabel v ++ [Sum.inr (cid v)]) ∧
      (∀ u v : V, cid u = cid v ↔ G.toSimpleGraph.Reachable u v) ∧
      (∀ v : V, 1 ≤ cid v ∧ cid v ≤ numComps) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ numComps → ∃ v : V, cid v = k)) ∧
    (∃ _ : Fintype G.toSimpleGraph.ConnectedComponent,
      numComps = Fintype.card G.toSimpleGraph.ConnectedComponent) := by
  cases hExec with
  | run hRun =>
    have hInv := compNumInv_reachable hIn hRun
    rcases hInv.modeInv with ⟨hNoRoot, hAllBlue⟩
    rcases hInv.numbering with ⟨cidOpt, _, hNG, hSame, hDiff, _, hSurj⟩
    dsimp only at hNoRoot hAllBlue hNG hSurj
    have hTotal : ∀ v : V, ∃ k : ℕ, cidOpt v = some k ∧ 1 ≤ k ∧ k ≤ numComps ∧
        G'.nodeLabel v = G.nodeLabel v ++ [Sum.inr k] :=
      fun v ↦ hNG v (by simp [hAllBlue v])
    let cid : V → ℕ := fun v ↦ (cidOpt v).getD 0
    have hCidSome : ∀ v : V, cidOpt v = some (cid v) := by
      intro v; rcases hTotal v with ⟨k, hk, _, _, _⟩; simp [cid, hk]
    have hLbl : ∀ v : V, G'.nodeLabel v = G.nodeLabel v ++ [Sum.inr (cid v)] := by
      intro v; rcases hTotal v with ⟨k, hk, _, _, hl⟩
      have hkv : cid v = k := by simp [cid, hk]
      rw [hkv]; exact hl
    have hBnd : ∀ v : V, 1 ≤ cid v ∧ cid v ≤ numComps := by
      intro v; rcases hTotal v with ⟨k, hk, h1, hle, _⟩
      have hkv : cid v = k := by simp [cid, hk]
      rw [hkv]; exact ⟨h1, hle⟩
    have hReachIff : ∀ u v : V, cid u = cid v ↔ G.toSimpleGraph.Reachable u v := by
      intro u v
      exact ⟨fun heq ↦ hSame u v (cid u) (hCidSome u) (heq ▸ hCidSome v),
             fun hreach ↦ hDiff u v (cid u) (cid v) (hCidSome u) (hCidSome v) hreach⟩
    have hSurj' : ∀ k : ℕ, 1 ≤ k → k ≤ numComps → ∃ v : V, cid v = k := by
      intro k h1 hle; rcases hSurj k h1 hle with ⟨v, hv⟩; exact ⟨v, by simp [cid, hv]⟩
    let toFin : G.toSimpleGraph.ConnectedComponent → Fin numComps :=
      Quot.lift (fun v ↦ ⟨cid v - 1, by have := hBnd v; omega⟩) (by
        intro u v huv
        ext
        have heq := (hReachIff u v).mpr huv
        simp [heq])
    have hBij : Function.Bijective toFin := by
      constructor
      · intro c₁ c₂ hEq
        refine Quot.inductionOn c₁ (fun u ↦ Quot.inductionOn c₂ (fun v h ↦ ?_)) hEq
        apply SimpleGraph.ConnectedComponent.eq.mpr
        apply (hReachIff u v).mp
        have hval : cid u - 1 = cid v - 1 := congrArg Fin.val h
        have hu := (hBnd u).1; have hv := (hBnd v).1; omega
      · intro y
        rcases hSurj' (y.val + 1) (by omega) (by omega) with ⟨v, hv⟩
        refine ⟨G.toSimpleGraph.connectedComponentMk v, ?_⟩
        ext; change cid v - 1 = y.val; omega
    let eCC : G.toSimpleGraph.ConnectedComponent ≃ Fin numComps := Equiv.ofBijective toFin hBij
    let instFintypeCC : Fintype G.toSimpleGraph.ConnectedComponent := Fintype.ofEquiv _ eCC.symm
    refine ⟨hInv.sameStruct, hNoRoot, hAllBlue, ⟨cid, hLbl, hReachIff, hBnd, hSurj'⟩,
      instFintypeCC, ?_⟩
    have hcard := Fintype.card_congr eCC
    simpa using hcard.symm

/-- **Discrete-graph `next`-call theorem (`main.tex:283`)**: on any discrete host graph
(`IsEmpty E`) with `n = Fintype.card V ≥ 1` nodes, `component-numbering` invokes the `next`
rule exact `n - 1` times. -/
theorem compNumExec_discrete_nextCalls {V E NL : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G G' : HostGraph V E (List (NL ⊕ ℕ))} {numComps nextCalls : ℕ}
    (hIn : G.IsGreyUnmarkedInput) (hDisc : G.IsDiscrete) (hPos : 1 ≤ Fintype.card V)
    (hExec : CompNumExec G G' numComps nextCalls) :
    nextCalls = Fintype.card V - 1 := by
  have ⟨_, _, _, ⟨cid, _, hReachIff, hBnd, hSurj⟩, _⟩ := compNumExec_correct hIn hExec
  cases hExec with
  | run hRun =>
    have hInv := compNumInv_reachable hIn hRun
    have hInj : Function.Injective cid := by
      intro u v hEq
      have hreach := (hReachIff u v).mp hEq
      rcases hreach with ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ =>
        rcases hadj with ⟨_, e, _⟩
        exact hDisc.elim e
    let eV : V ≃ Fin numComps := Equiv.ofBijective
      (fun v ↦ ⟨cid v - 1, by have := hBnd v; omega⟩)
      ⟨fun u v h ↦ hInj (by
          have hu := (hBnd u).1; have hv := (hBnd v).1
          have hval : cid u - 1 = cid v - 1 := congrArg Fin.val h; omega),
       fun y ↦ by
         rcases hSurj (y.val + 1) (by omega) (by omega) with ⟨v, hv⟩
         exact ⟨v, by ext; simp [hv]⟩⟩
    have hNumEq : numComps = Fintype.card V := by
      have := Fintype.card_congr eV
      simpa using this.symm
    have hCnt := hInv.countRel.2 (by dsimp only; omega)
    dsimp only at hCnt
    omega

/-! ### Linear-Time `IndexedGraphStore` Evaluator for `component-numbering` (`main.tex:283`) -/

/-- One `O(1)` step of `component-numbering` executed directly on `IndexedGraphStore`, returning
the updated state/store (or `none` when halted) together with its exact primitive operation count
(`≤ 15`). -/
def compNumStoreStep {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : CompNumState V E NL) (S : IndexedGraphStore st.graph) :
    TimedResult (Option (Σ st' : CompNumState V E NL, IndexedGraphStore st'.graph)) :=
  match st with
  | ⟨_, .halted, _, _⟩ => ⟨none, 0⟩
  | ⟨G, .start, _, _⟩ =>
    let q := S.findNodeByMark .grey
    match q.val with
    | none => ⟨some ⟨⟨G, .halted, 0, 0⟩, S⟩, q.cost⟩
    | some v =>
      let s1 := S.updateRoot v true
      let s2 := s1.val.updateNodeMark v .red
      let s3 := s2.val.updateNodeLabel v (G.nodeLabel v ++ [Sum.inr 1])
      ⟨some ⟨⟨((G.setRoot v true).setNodeMark v .red).setNodeLabel v
          (G.nodeLabel v ++ [Sum.inr 1]), .dfs, 1, 0⟩, s3.val⟩,
        q.cost + s1.cost + s2.cost + s3.cost⟩
  | ⟨G, .dfs, c, nc⟩ =>
    let qr := S.findRoot
    match qr.val with
    | none => ⟨some ⟨⟨G, .halted, c, nc⟩, S⟩, qr.cost⟩
    | some r =>
      let qunm := S.findNonLoopIncidentEdge r .unmarked
      match qunm.val with
      | some e =>
        let s1 := S.updateEdgeMark e .red
        ⟨some ⟨⟨G.setEdgeMark e .red, .afterNextEdge r e, c, nc⟩, s1.val⟩,
          qr.cost + qunm.cost + s1.cost⟩
      | none =>
        let qdash := S.findNonLoopIncidentEdge r .dashed
        match qdash.val with
        | some e =>
          let s1 := S.updateEdgeMark e .blue
          let s2 := s1.val.updateRoot r false
          let s3 := s2.val.updateNodeMark r .blue
          let s4 := s3.val.updateRoot (G.otherEnd r e) true
          ⟨some ⟨⟨((((G.setEdgeMark e .blue).setRoot r false).setNodeMark r .blue).setRoot
              (G.otherEnd r e) true), .dfs, c, nc⟩, s4.val⟩,
            qr.cost + qunm.cost + qdash.cost + s1.cost + s2.cost + s3.cost + s4.cost⟩
        | none =>
          let qgrey := S.findNodeByMark .grey
          match qgrey.val with
          | some w =>
            let s1 := S.updateRoot r false
            let s2 := s1.val.updateNodeMark r .blue
            let s3 := s2.val.updateRoot w true
            let s4 := s3.val.updateNodeMark w .red
            let s5 := s4.val.updateNodeLabel w (G.nodeLabel w ++ [Sum.inr (c + 1)])
            ⟨some ⟨⟨(((((G.setRoot r false).setNodeMark r .blue).setRoot w true).setNodeMark w
                .red).setNodeLabel w (G.nodeLabel w ++ [Sum.inr (c + 1)])), .dfs, c + 1, nc + 1⟩,
              s5.val⟩,
              qr.cost + qunm.cost + qdash.cost + qgrey.cost +
                s1.cost + s2.cost + s3.cost + s4.cost + s5.cost⟩
          | none =>
            let s1 := S.updateRoot r false
            let s2 := s1.val.updateNodeMark r .blue
            ⟨some ⟨⟨(G.setRoot r false).setNodeMark r .blue, .halted, c, nc⟩, s2.val⟩,
              qr.cost + qunm.cost + qdash.cost + qgrey.cost + s1.cost + s2.cost⟩
  | ⟨G, .afterNextEdge r e, c, nc⟩ =>
    if G.nodeMark (G.otherEnd r e) == .grey then
      let s1 := S.updateEdgeMark e .dashed
      let s2 := s1.val.updateRoot r false
      let s3 := s2.val.updateRoot (G.otherEnd r e) true
      let s4 := s3.val.updateNodeMark (G.otherEnd r e) .red
      let s5 := s4.val.updateNodeLabel (G.otherEnd r e)
        (G.nodeLabel (G.otherEnd r e) ++ [Sum.inr c])
      ⟨some ⟨⟨(((((G.setEdgeMark e .dashed).setRoot r false).setRoot (G.otherEnd r e)
          true).setNodeMark (G.otherEnd r e) .red).setNodeLabel (G.otherEnd r e)
          (G.nodeLabel (G.otherEnd r e) ++ [Sum.inr c])), .dfs, c, nc⟩, s5.val⟩,
        1 + s1.cost + s2.cost + s3.cost + s4.cost + s5.cost⟩
    else
      let s1 := S.updateEdgeMark e .blue
      ⟨some ⟨⟨G.setEdgeMark e .blue, .dfs, c, nc⟩, s1.val⟩, 1 + s1.cost⟩

/-- Every single step of `compNumStoreStep` takes at most 15 primitive store operations (`O(1)`). -/
theorem compNumStoreStep_cost_le {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : CompNumState V E NL) (S : IndexedGraphStore st.graph) :
    (compNumStoreStep st S).cost ≤ 15 := by
  rcases st with ⟨G, mode, c, nc⟩
  cases mode with
  | halted => simp [compNumStoreStep]
  | start =>
    unfold compNumStoreStep; dsimp only
    cases (S.findNodeByMark .grey).val <;> simp
  | dfs =>
    unfold compNumStoreStep; dsimp only
    cases S.findRoot.val with
    | none => simp
    | some r =>
      dsimp only
      have h1 := S.findNonLoopIncidentEdge_cost_le r .unmarked
      have h2 := S.findNonLoopIncidentEdge_cost_le r .dashed
      cases (S.findNonLoopIncidentEdge r .unmarked).val with
      | some e =>
        simp only [IndexedGraphStore.findRoot_cost, IndexedGraphStore.updateEdgeMark_cost]; omega
      | none =>
        cases (S.findNonLoopIncidentEdge r .dashed).val with
        | some e =>
          simp only [IndexedGraphStore.findRoot_cost, IndexedGraphStore.updateEdgeMark_cost,
            IndexedGraphStore.updateRoot_cost, IndexedGraphStore.updateNodeMark_cost]; omega
        | none =>
          cases (S.findNodeByMark .grey).val with
          | some w =>
            simp only [IndexedGraphStore.findRoot_cost, IndexedGraphStore.findNodeByMark_cost,
              IndexedGraphStore.updateRoot_cost, IndexedGraphStore.updateNodeMark_cost,
              IndexedGraphStore.updateNodeLabel_cost]; omega
          | none =>
            simp only [IndexedGraphStore.findRoot_cost, IndexedGraphStore.findNodeByMark_cost,
              IndexedGraphStore.updateRoot_cost, IndexedGraphStore.updateNodeMark_cost]; omega
  | afterNextEdge r e =>
    unfold compNumStoreStep; dsimp only
    split_ifs <;> simp

/-- Fuel-bounded execution loop of `component-numbering` on `IndexedGraphStore`. -/
def runCompNumLoopStore {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    (fuel : ℕ) → (st : CompNumState V E NL) → IndexedGraphStore st.graph →
    TimedResult (HostGraph V E (List (NL ⊕ ℕ)) × ℕ × ℕ)
  | 0, st, _ => ⟨(st.graph, st.curId, st.nextCalls), 0⟩
  | fuel + 1, st, S =>
    let step := compNumStoreStep st S
    match step.val with
    | none => ⟨(st.graph, st.curId, st.nextCalls), step.cost⟩
    | some ⟨st', S'⟩ =>
      let rest := runCompNumLoopStore fuel st' S'
      ⟨rest.val, step.cost + rest.cost⟩

/-- Linear-time `IndexedGraphStore`-backed evaluator for `component-numbering` (`main.tex:283`)
with fuel `2 * |V| + 3 * |E| + 2`. -/
def runCompNumStore {V E NL : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : HostGraph V E (List (NL ⊕ ℕ))) (S : IndexedGraphStore G) :
    TimedResult (HostGraph V E (List (NL ⊕ ℕ)) × ℕ × ℕ) :=
  runCompNumLoopStore (2 * Fintype.card V + 3 * Fintype.card E + 2) ⟨G, .start, 0, 0⟩ S

private theorem compNumStoreStep_sound {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E (List (NL ⊕ ℕ))} {st : CompNumState V E NL}
    {S : IndexedGraphStore st.graph}
    (hInv : CompNumInv G₀ st) (hS : S.Valid) :
    match (compNumStoreStep st S).val with
    | none => st.mode = .halted
    | some ⟨st', S'⟩ => CompNumStep st st' ∧ S'.Valid := by
  rcases st with ⟨G, mode, c, nc⟩
  cases mode with
  | halted => rfl
  | start =>
    unfold compNumStoreStep; dsimp only
    rcases hInv.modeInv with ⟨hc0, hnc0, hNoRoots, _, _⟩
    dsimp only at hc0 hnc0
    subst hc0; subst hnc0
    cases hq : (S.findNodeByMark .grey).val with
    | none =>
      exact ⟨CompNumStep.emptyDone G ((hS.findNodeByMark_eq_none_iff .grey).mp hq), hS⟩
    | some v =>
      exact ⟨CompNumStep.init G v (hS.findNodeByMark_eq_some hq) (hNoRoots v),
        ((hS.updateRoot v true).updateNodeMark v .red).updateNodeLabel v _⟩
  | dfs =>
    unfold compNumStoreStep; dsimp only
    rcases hInv.modeInv with ⟨_, _, r', parents, hStk⟩
    cases hqr : S.findRoot.val with
    | none =>
      exfalso
      have hnr := hS.findRoot_eq_none_iff.mp hqr
      have := (hStk.uRoot r').mpr rfl
      rw [hnr r'] at this; exact Bool.noConfusion this
    | some r =>
      dsimp only
      have hrRoot : G.isRoot r = true := hS.findRoot_eq_some hqr
      have hrEq : r = r' := (hStk.uRoot r).mp hrRoot
      subst hrEq
      have hrRed : G.nodeMark r = .red := hStk.rRed
      cases hqunm : (S.findNonLoopIncidentEdge r .unmarked).val with
      | some e =>
        dsimp only
        have ⟨hem, heo⟩ := hS.findNonLoopIncidentEdge_eq_some hqunm
        exact ⟨CompNumStep.nextEdge G r e c nc hrRoot hrRed hem heo, hS.updateEdgeMark e .red⟩
      | none =>
        dsimp only
        have hNoUnm := (hS.findNonLoopIncidentEdge_eq_none_iff r .unmarked).mp hqunm
        cases hqdash : (S.findNonLoopIncidentEdge r .dashed).val with
        | some e =>
          dsimp only
          have ⟨hed, hei⟩ := hS.findNonLoopIncidentEdge_eq_some hqdash
          have hParRed : G.nodeMark (G.otherEnd r e) = .red := by
            cases parents with
            | nil => exfalso; have := (hStk.dashIff e).mp hed; simp at this
            | cons hd tl =>
              rcases hd with ⟨p, e₀⟩
              have heq := hStk.dash_head_eq hed hei
              subst heq
              rw [hStk.chain.2.1]; exact (hStk.parProp (p, e) List.mem_cons_self).1
          exact ⟨CompNumStep.back G r e c nc hrRoot hrRed hNoUnm hed hei hParRed,
            (((hS.updateEdgeMark e .blue).updateRoot r false).updateNodeMark r .blue).updateRoot
              (G.otherEnd r e) true⟩
        | none =>
          dsimp only
          have hNoDash := (hS.findNonLoopIncidentEdge_eq_none_iff r .dashed).mp hqdash
          cases hqgrey : (S.findNodeByMark .grey).val with
          | some w =>
            dsimp only
            exact ⟨CompNumStep.next G r w c nc hrRoot hrRed hNoUnm hNoDash
                (hS.findNodeByMark_eq_some hqgrey),
              ((((hS.updateRoot r false).updateNodeMark r .blue).updateRoot w true).updateNodeMark
                w .red).updateNodeLabel w _⟩
          | none =>
            dsimp only
            exact ⟨CompNumStep.unroot G r c nc hrRoot hrRed hNoUnm hNoDash
                ((hS.findNodeByMark_eq_none_iff .grey).mp hqgrey),
              (hS.updateRoot r false).updateNodeMark r .blue⟩
  | afterNextEdge r e =>
    unfold compNumStoreStep; dsimp only
    by_cases hGr : G.nodeMark (G.otherEnd r e) = .grey
    · have hbeq : (G.nodeMark (G.otherEnd r e) == .grey) = true := by simp [hGr]
      simp only [hbeq, ↓reduceIte]
      exact ⟨CompNumStep.move G r e c nc hGr,
        ((((hS.updateEdgeMark e .dashed).updateRoot r false).updateRoot (G.otherEnd r e)
          true).updateNodeMark (G.otherEnd r e) .red).updateNodeLabel (G.otherEnd r e) _⟩
    · have hbeq : (G.nodeMark (G.otherEnd r e) == .grey) = false := by simp [hGr]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨CompNumStep.ignore G r e c nc hGr, hS.updateEdgeMark e .blue⟩

private theorem runCompNumLoopStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] :
    ∀ (fuel : ℕ) (G₀ : HostGraph V E (List (NL ⊕ ℕ))) (st : CompNumState V E NL)
      (S : IndexedGraphStore st.graph),
      G₀.IsGreyUnmarkedInput →
      Relation.ReflTransGen CompNumStep ⟨G₀, .start, 0, 0⟩ st →
      S.Valid →
      (2 * Fintype.card V + 3 * Fintype.card E + 1) - compNumPotential st < fuel →
      CompNumExec G₀ (runCompNumLoopStore fuel st S).val.1
        (runCompNumLoopStore fuel st S).val.2.1 (runCompNumLoopStore fuel st S).val.2.2 ∧
      (runCompNumLoopStore fuel st S).cost ≤
        15 * ((2 * Fintype.card V + 3 * Fintype.card E + 1) - compNumPotential st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ f ih =>
    intro G₀ st S hIn hRun hS hlt
    have hInv := compNumInv_reachable hIn hRun
    have hSound := compNumStoreStep_sound hInv hS
    have hCostLe := compNumStoreStep_cost_le st S
    unfold runCompNumLoopStore
    cases hstep : (compNumStoreStep st S).val with
    | none =>
      rw [hstep] at hSound
      rcases st with ⟨Gcur, mode, c, nc⟩
      dsimp only at hSound
      subst hSound
      simp only [hstep]
      have hstep0 : (compNumStoreStep ⟨Gcur, .halted, c, nc⟩ S).cost = 0 := rfl
      refine ⟨CompNumExec.run G₀ Gcur c nc hRun, ?_⟩
      rw [hstep0]
      omega
    | some next =>
      rcases next with ⟨st', S'⟩
      rw [hstep] at hSound
      rcases hSound with ⟨hIsStep, hS'⟩
      have hPotLt : compNumPotential st < compNumPotential st' := by
        apply compNumStep_potential_lt hIsStep
        intro r e hm
        have h := hInv.modeInv; rw [hm] at h; exact h.2.1
      have hPotLe' := compNumPotential_le st'
      have hRec := ih G₀ st' S' hIn (Relation.ReflTransGen.tail hRun hIsStep) hS' (by omega)
      simp only [hstep]
      refine ⟨hRec.1, ?_⟩
      omega

/-- **Headline Linear-Time Complexity & Correctness Theorem for `component-numbering`**
(`main.tex:265-283`): on every grey/unmarked finite host graph `G` with valid
`IndexedGraphStore S`, `runCompNumStore` produces a valid `CompNumExec` output numbering all
connected components uniquely in `{1, ..., #components}` in at most
`30 * |V| + 45 * |E| + 15` primitive store operations (`O(|V| + |E|)`). -/
theorem runCompNumStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : HostGraph V E (List (NL ⊕ ℕ))} {S : IndexedGraphStore G}
    (hS : S.Valid) (hIn : G.IsGreyUnmarkedInput) :
    CompNumExec G (runCompNumStore G S).val.1
      (runCompNumStore G S).val.2.1 (runCompNumStore G S).val.2.2 ∧
    (runCompNumStore G S).cost ≤ 30 * Fintype.card V + 45 * Fintype.card E + 15 := by
  have h := runCompNumLoopStore_spec (2 * Fintype.card V + 3 * Fintype.card E + 2) G
    ⟨G, .start, 0, 0⟩ S hIn Relation.ReflTransGen.refl hS (by omega)
  exact ⟨h.1, le_trans h.2 (by omega)⟩

end Papers.arxiv_2503_20465
