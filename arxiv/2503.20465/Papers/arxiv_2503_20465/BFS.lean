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
# Case Study 3: Breadth-First Search (`bfs`)

Formalizes Section 8 of Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, `main.tex:286-310`):

- **Exact GP 2 program `(init; BFS!)!`** (`main.tex:292-306`):
  - `init` picks an arbitrary `grey` node (in `O(1)` via `nodeLists .grey`) and marks it `green`.
  - Inside `BFS`:
    1. `mark!` marks all `green` frontier nodes `red` (in `O(1)` per node via `nodeLists .green`).
    2. For each `red` node (picked in `O(1)` via `nodeLists .red`), `root` roots it, `next_edge!`
       expands all its outgoing and loop unmarked edges (marking `grey` targets `green` and
       marking each traversed edge `blue`), and `unroot` unroots it and marks it `blue`.
    3. `BFS!` repeats while any `green` node exists in the new frontier.
  - The outer loop repeats via `init` until all nodes in the host graph are visited.
- **Exact shortest-path breadth-first layer invariant (`main.tex:303-305`)**:
  - Within every `BFS!` wave starting from source `s` (outside the outwardly-closed set `B₀` of
    previously completed `blue` nodes), after `d` rounds of `BFS`:
    - the `green` frontier is exact `{v ∉ B₀ | IsShortestDirDist G₀ s v d}`,
    - the newly `blue` vertices (outside `B₀`) are exact
      `{v ∉ B₀ | ∃ k < d, IsShortestDirDist G₀ s v k}`.
  - One complete `BFS` wave advances the frontier from distance `d` to exact distance `d + 1`
    (`bfsWave_exact_layer`, operationalized directly on GP 2 steps in `bfsWaveStep_exact_layer`).
- **Full correctness (`main.tex:292-299`)**:
  - For ANY finite host graph (unbounded degree, possibly disconnected, parallel edges and
    self-loops permitted) satisfying `IsGreyUnmarkedInput`, every execution terminates and
    outputs a structurally isomorphic host graph `G'` preserving node labels where every node
    is unrooted and marked `blue`, and every edge is marked `blue`.
- **Linear-time complexity (`main.tex:309`)**:
  - Every step strictly advances node/edge ranks along `grey (0) < green (1) < red-unrooted (2)
    < red-rooted (3) < blue (4)` and `unmarked (0) < blue (1)`, so total steps are bounded by
    `4 * |V| + |E| + 1`.
  - `runBfsStore` executes every rule directly on `IndexedGraphStore` in `≤ 8` primitive
    operations per step, yielding total cost `≤ 32 * |V| + 8 * |E| + 8` (`O(|V| + |E|)`).

## Main definitions

- `HasDirPathLen`, `IsShortestDirDist`: directed shortest-path distance in `G.toDigraph`.
- `BfsMode`, `BfsState`, `BfsStep`, `BfsWaveStep`, `BfsExec`: nondeterministic operational
  semantics of `bfs` and its inner frontier wave.
- `bfsPotential`: monotone progress potential (`≤ 4 * |V| + |E| + 1`).
- `runBfsStore`: concrete `IndexedGraphStore`-backed linear-time evaluator of `bfs`.

## Main results

- `bfsWave_exact_layer`, `bfsWaveStep_exact_layer`: exact shortest-path breadth-first frontier
  theorems advancing layer `d` to layer `d + 1` (`main.tex:303-305`).
- `bfsExec_correct`: structural preservation, label preservation, and all-`blue` node/edge
  postcondition for all nondeterministic executions (`main.tex:298`).
- `runBfsStore_spec`: correctness and `≤ 44 * |V| + 11 * |E| + 11` linear-time bound under the
  enhanced compiler (`main.tex:309`).
-/

public section

namespace Papers.arxiv_2503_20465

/-! ### Directed Shortest-Path Distance for Breadth-First Layer Characterization -/

/-- Existence of a directed walk of exact length `d` from `u` to `v` in `G.toDigraph`. -/
inductive HasDirPathLen {V E NL : Type*} (G : HostGraph V E NL) : V → V → ℕ → Prop
  | zero (u : V) : HasDirPathLen G u u 0
  | succ {u v w : V} {d : ℕ} (hp : HasDirPathLen G u v d) (hadj : G.toDigraph.Adj v w) :
      HasDirPathLen G u w (d + 1)

/-- `d` is the shortest directed path distance from `u` to `v` in `G.toDigraph`. -/
@[expose]
def IsShortestDirDist {V E NL : Type*} (G : HostGraph V E NL) (u v : V) (d : ℕ) : Prop :=
  HasDirPathLen G u v d ∧ ∀ k < d, ¬ HasDirPathLen G u v k

/-- Every vertex is at shortest directed distance `0` from itself, and no other vertex is. -/
theorem isShortestDirDist_zero_iff {V E NL : Type*} (G : HostGraph V E NL) (s v : V) :
    IsShortestDirDist G s v 0 ↔ v = s := by
  constructor
  · rintro ⟨hp, _⟩
    cases hp
    rfl
  · rintro rfl
    exact ⟨HasDirPathLen.zero _, fun _ h ↦ by omega⟩

/-- Inductive characterization of shortest directed distance `d + 1`: `v` has shortest distance
`d + 1` from `s` iff `v` has no directed walk of length `≤ d` from `s` and admits an incoming
directed edge from some vertex at shortest distance `d` from `s`. -/
theorem isShortestDirDist_succ_iff {V E NL : Type*} (G : HostGraph V E NL) (s v : V) (d : ℕ) :
    IsShortestDirDist G s v (d + 1) ↔
      (∀ k ≤ d, ¬ HasDirPathLen G s v k) ∧
      ∃ u : V, IsShortestDirDist G s u d ∧ G.toDigraph.Adj u v := by
  constructor
  · rintro ⟨hp, hmin⟩
    cases hp with
    | succ hpu hadj =>
      refine ⟨fun k hk ↦ hmin k (by omega), _, ⟨hpu, fun k hk hpuk ↦ ?_⟩, hadj⟩
      exact hmin (k + 1) (by omega) (HasDirPathLen.succ hpuk hadj)
  · rintro ⟨hno, u, ⟨hpu, _⟩, hadj⟩
    exact ⟨HasDirPathLen.succ hpu hadj, fun k hk ↦ hno k (by omega)⟩

/-- Any vertex admitting a directed walk of length `< d` from `s` has a unique shortest directed
distance `< d`. -/
theorem exists_shortestDirDist_of_hasDirPathLen {V E NL : Type*} (G : HostGraph V E NL)
    {s v : V} {d : ℕ} (hp : HasDirPathLen G s v d) :
    ∃ k ≤ d, IsShortestDirDist G s v k := by
  classical
  have hEx : ∃ k : ℕ, HasDirPathLen G s v k := ⟨d, hp⟩
  refine ⟨Nat.find hEx, Nat.find_min' hEx hp, Nat.find_spec hEx, fun m hm ↦ Nat.find_min hEx hm⟩

/-! ### Exact GP 2 Operational Semantics of `bfs` (`main.tex:292-306`) -/

/-- Control location of the GP 2 program `bfs` (`main.tex:303-305`):
- `markGreen`: inside `mark!`, turning all `green` frontier nodes `red`; once none remain,
  roots a `red` node to start `expand`.
- `pickRoot`: inside `(root; next_edge!; unroot)!`, picking the next `red` node; once none
  remain, starts the next `BFS` layer (`mark`) if a `green` node exists, else picks a new
  `grey` component (`init`), else halts (`done`).
- `expand u`: expanding outgoing and loop unmarked edges from the `red` root `u`, then unrooting
  `u` to `blue`.
- `halted`: program terminated. -/
inductive BfsMode (V : Type*) : Type _
  | markGreen
  | pickRoot
  | expand (u : V)
  | halted
  deriving DecidableEq

/-- Full configuration of `bfs`: current host graph and control location. -/
@[ext]
structure BfsState (V E NL : Type*) where
  /-- Current host graph. -/
  graph : HostGraph V E NL
  /-- Current control location. -/
  mode : BfsMode V

/-- Exact nondeterministic GP 2 rule transition relation of `bfs` (`main.tex:303-305`):
`init`, `mark`, `root`, `expandEdgeGrey`, `expandEdgeVisited`, `unroot`, and `done`. -/
inductive BfsStep {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    BfsState V E NL → BfsState V E NL → Prop
  | init (G : HostGraph V E NL) (s : V)
      (hNoRed : ∀ v : V, G.nodeMark v ≠ .red)
      (hNoGreen : ∀ v : V, G.nodeMark v ≠ .green)
      (hGrey : G.nodeMark s = .grey) :
      BfsStep ⟨G, .pickRoot⟩ ⟨G.setNodeMark s .green, .markGreen⟩
  | done (G : HostGraph V E NL)
      (hNoRed : ∀ v : V, G.nodeMark v ≠ .red)
      (hNoGreen : ∀ v : V, G.nodeMark v ≠ .green)
      (hNoGrey : ∀ v : V, G.nodeMark v ≠ .grey) :
      BfsStep ⟨G, .pickRoot⟩ ⟨G, .halted⟩
  | markFromPick (G : HostGraph V E NL) (v : V)
      (hNoRed : ∀ w : V, G.nodeMark w ≠ .red)
      (hGreen : G.nodeMark v = .green) :
      BfsStep ⟨G, .pickRoot⟩ ⟨G.setNodeMark v .red, .markGreen⟩
  | mark (G : HostGraph V E NL) (v : V)
      (hGreen : G.nodeMark v = .green) :
      BfsStep ⟨G, .markGreen⟩ ⟨G.setNodeMark v .red, .markGreen⟩
  | rootFromMark (G : HostGraph V E NL) (u : V)
      (hNoGreen : ∀ w : V, G.nodeMark w ≠ .green)
      (hRed : G.nodeMark u = .red) (hNoRoot : G.isRoot u = false) :
      BfsStep ⟨G, .markGreen⟩ ⟨G.setRoot u true, .expand u⟩
  | root (G : HostGraph V E NL) (u : V)
      (hRed : G.nodeMark u = .red) (hNoRoot : G.isRoot u = false) :
      BfsStep ⟨G, .pickRoot⟩ ⟨G.setRoot u true, .expand u⟩
  | expandEdgeGrey (G : HostGraph V E NL) (u : V) (e : E)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hEdge : G.edgeMark e = .unmarked) (hSrc : G.src e = u)
      (hTgtGrey : G.nodeMark (G.tgt e) = .grey) :
      BfsStep ⟨G, .expand u⟩
        ⟨(G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green, .expand u⟩
  | expandEdgeVisited (G : HostGraph V E NL) (u : V) (e : E)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hEdge : G.edgeMark e = .unmarked) (hSrc : G.src e = u)
      (hTgtNotGrey : G.nodeMark (G.tgt e) ≠ .grey) :
      BfsStep ⟨G, .expand u⟩ ⟨G.setEdgeMark e .blue, .expand u⟩
  | unroot (G : HostGraph V E NL) (u : V)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hNoEdge : ∀ e : E, G.src e = u → G.edgeMark e ≠ .unmarked) :
      BfsStep ⟨G, .expand u⟩ ⟨(G.setRoot u false).setNodeMark u .blue, .pickRoot⟩

/-- Big-step nondeterministic execution of `bfs` (`main.tex:292-306`), starting in `.pickRoot`
(where `init` selects the first `grey` node, or `done` halts immediately if `V` is empty). -/
inductive BfsExec {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    HostGraph V E NL → HostGraph V E NL → Prop
  | run (G G' : HostGraph V E NL)
      (hRun : Relation.ReflTransGen BfsStep ⟨G, .pickRoot⟩ ⟨G', .halted⟩) :
      BfsExec G G'

/-! ### Monotone Potential & Step Bound (`main.tex:309`) -/

/-- Node progress rank in `bfs`:
`grey (0) < green (1) < unrooted red (2) < rooted red (3) < blue (4)`. -/
@[expose]
def bfsNodeRank (m : NodeMark) (r : Bool) : ℕ :=
  match m with
  | .grey => 0
  | .green => 1
  | .red => if r then 3 else 2
  | .blue => 4
  | .unmarked => 4

/-- Edge progress rank in `bfs`: `unmarked (0) < blue (1)`. -/
@[expose]
def bfsEdgeRank : EdgeMark → ℕ
  | .unmarked => 0
  | _ => 1

/-- Potential function strictly increased by every `BfsStep` (`≤ 4 * |V| + |E| + 1`). -/
@[expose]
def bfsPotential {V E NL : Type*} [Fintype V] [Fintype E] (st : BfsState V E NL) : ℕ :=
  (∑ v : V, bfsNodeRank (st.graph.nodeMark v) (st.graph.isRoot v)) +
  (∑ e : E, bfsEdgeRank (st.graph.edgeMark e)) +
  (match st.mode with | .halted => 1 | _ => 0)

/-- Upper bound on `bfsPotential`: at most `4 * |V| + |E| + 1`. -/
theorem bfsPotential_le {V E NL : Type*} [Fintype V] [Fintype E] (st : BfsState V E NL) :
    bfsPotential st ≤ 4 * Fintype.card V + Fintype.card E + 1 := by
  unfold bfsPotential
  have hv : ∑ v : V, bfsNodeRank (st.graph.nodeMark v) (st.graph.isRoot v) ≤ 4 * Fintype.card V :=
    by
      calc ∑ v : V, bfsNodeRank (st.graph.nodeMark v) (st.graph.isRoot v)
          ≤ ∑ _v : V, 4 := Finset.sum_le_sum fun v _ ↦ by
              cases st.graph.nodeMark v <;> cases st.graph.isRoot v <;> decide
        _ = 4 * Fintype.card V := by simp [Nat.mul_comm]
  have he : ∑ e : E, bfsEdgeRank (st.graph.edgeMark e) ≤ Fintype.card E := by
    calc ∑ e : E, bfsEdgeRank (st.graph.edgeMark e)
        ≤ ∑ _e : E, 1 := Finset.sum_le_sum fun e _ ↦ by cases st.graph.edgeMark e <;> decide
      _ = Fintype.card E := by simp
  cases st.mode <;> dsimp only <;> omega

private theorem sum_update_lt_bfs {α : Type*} [Fintype α] [DecidableEq α]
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

private theorem sum_bfsNodeRank_lt {V : Type*} [Fintype V]
    (f₁ f₂ : V → ℕ) (v : V) (hlt : f₁ v < f₂ v) (hle : ∀ x : V, f₁ x ≤ f₂ x) :
    ∑ x : V, f₁ x < ∑ x : V, f₂ x := by
  classical
  calc ∑ x : V, f₁ x
      < ∑ x : V, Function.update f₁ v (f₂ v) x := sum_update_lt_bfs f₁ v (f₂ v) hlt
    _ ≤ ∑ x : V, f₂ x := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x = v
        · subst hx; simp
        · simp [hx, hle x]

/-- Every `BfsStep` strictly increases `bfsPotential` (`main.tex:309`). -/
theorem bfsStep_potential_lt {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {st₁ st₂ : BfsState V E NL} (hStep : BfsStep st₁ st₂) :
    bfsPotential st₁ < bfsPotential st₂ := by
  cases hStep with
  | init G s _ _ hGrey =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank ((G.setNodeMark s .green).nodeMark x) (G.isRoot x)) s
      (by simp [hGrey, bfsNodeRank])
      (fun x ↦ by by_cases hx : x = s <;> simp [hx, hGrey, bfsNodeRank])
    simp only [HostGraph.setNodeMark_isRoot, HostGraph.setNodeMark_edgeMark]
    omega
  | done G _ _ _ =>
    dsimp only [bfsPotential]; omega
  | markFromPick G v _ hGreen =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank ((G.setNodeMark v .red).nodeMark x) (G.isRoot x)) v
      (by simp only [HostGraph.setNodeMark_nodeMark, ↓reduceIte, hGreen, bfsNodeRank]
          cases G.isRoot v <;> decide)
      (fun x ↦ by
        by_cases hx : x = v
        · subst hx
          simp only [HostGraph.setNodeMark_nodeMark, ↓reduceIte, hGreen, bfsNodeRank]
          cases G.isRoot x <;> decide
        · simp [hx])
    simp only [HostGraph.setNodeMark_isRoot, HostGraph.setNodeMark_edgeMark]
    omega
  | mark G v hGreen =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank ((G.setNodeMark v .red).nodeMark x) (G.isRoot x)) v
      (by simp only [HostGraph.setNodeMark_nodeMark, ↓reduceIte, hGreen, bfsNodeRank]
          cases G.isRoot v <;> decide)
      (fun x ↦ by
        by_cases hx : x = v
        · subst hx
          simp only [HostGraph.setNodeMark_nodeMark, ↓reduceIte, hGreen, bfsNodeRank]
          cases G.isRoot x <;> decide
        · simp [hx])
    simp only [HostGraph.setNodeMark_isRoot, HostGraph.setNodeMark_edgeMark]
    omega
  | rootFromMark G u _ hRed hNoRoot =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank (G.nodeMark x) ((G.setRoot u true).isRoot x)) u
      (by simp [hRed, hNoRoot, bfsNodeRank])
      (fun x ↦ by by_cases hx : x = u <;> simp [hx, hRed, hNoRoot, bfsNodeRank])
    simp only [HostGraph.setRoot_nodeMark, HostGraph.setRoot_edgeMark]
    omega
  | root G u hRed hNoRoot =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank (G.nodeMark x) ((G.setRoot u true).isRoot x)) u
      (by simp [hRed, hNoRoot, bfsNodeRank])
      (fun x ↦ by by_cases hx : x = u <;> simp [hx, hRed, hNoRoot, bfsNodeRank])
    simp only [HostGraph.setRoot_nodeMark, HostGraph.setRoot_edgeMark]
    omega
  | expandEdgeGrey G u e _ _ hEdge _ hTgtGrey =>
    dsimp only [bfsPotential]
    have hv : ∑ x : V, bfsNodeRank (G.nodeMark x) (G.isRoot x) ≤
        ∑ x : V, bfsNodeRank (((G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green).nodeMark x)
          (((G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green).isRoot x) :=
      Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x = G.tgt e
        · subst hx; simp [hTgtGrey, bfsNodeRank]
        · simp [hx]
    have he := sum_bfsNodeRank_lt
      (fun f ↦ bfsEdgeRank (G.edgeMark f))
      (fun f ↦ bfsEdgeRank (((G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green).edgeMark f)) e
      (by simp [hEdge, bfsEdgeRank])
      (fun f ↦ by by_cases hf : f = e <;> simp [hf, hEdge, bfsEdgeRank])
    omega
  | expandEdgeVisited G u e _ _ hEdge _ _ =>
    dsimp only [bfsPotential]
    have he := sum_bfsNodeRank_lt
      (fun f ↦ bfsEdgeRank (G.edgeMark f))
      (fun f ↦ bfsEdgeRank ((G.setEdgeMark e .blue).edgeMark f)) e
      (by simp [hEdge, bfsEdgeRank])
      (fun f ↦ by by_cases hf : f = e <;> simp [hf, hEdge, bfsEdgeRank])
    simp only [HostGraph.setEdgeMark_nodeMark, HostGraph.setEdgeMark_isRoot]
    omega
  | unroot G u hRoot hRed _ =>
    dsimp only [bfsPotential]
    have hv := sum_bfsNodeRank_lt
      (fun x ↦ bfsNodeRank (G.nodeMark x) (G.isRoot x))
      (fun x ↦ bfsNodeRank (((G.setRoot u false).setNodeMark u .blue).nodeMark x)
        (((G.setRoot u false).setNodeMark u .blue).isRoot x)) u
      (by simp [hRed, hRoot, bfsNodeRank])
      (fun x ↦ by by_cases hx : x = u <;> simp [hx, hRed, hRoot, bfsNodeRank])
    simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setRoot_edgeMark]
    omega

/-! ### Exact Breadth-First Layer-by-Layer Wave Theorem (`main.tex:303-305`) -/

/-- State predicate describing a `BFS` wave frontier at exact shortest directed distance `d` from
source `s`, given an outwardly-closed set `B₀` of previously completed `blue` vertices:
- every vertex in `B₀` is `blue`,
- outside `B₀`, `blue` vertices are exact those at shortest distance `< d` from `s`,
- `green` vertices are exact those outside `B₀` at shortest distance `d` from `s`,
- no `red` or `unmarked` vertices exist, and no roots exist. -/
@[expose]
def BfsWaveFrontier {V E NL : Type*} (G₀ G : HostGraph V E NL) (B₀ : Set V) (s : V) (d : ℕ) :
    Prop :=
  G₀.SameStructure G ∧
  G.NoRoot ∧
  (∀ u ∈ B₀, ∀ v : V, G₀.toDigraph.Adj u v → v ∈ B₀) ∧
  (∀ v : V, G.nodeMark v = .blue ↔
    v ∈ B₀ ∨ (v ∉ B₀ ∧ ∃ k < d, IsShortestDirDist G₀ s v k)) ∧
  (∀ v : V, G.nodeMark v = .green ↔ v ∉ B₀ ∧ IsShortestDirDist G₀ s v d) ∧
  (∀ v : V, G.nodeMark v ≠ .red) ∧
  (∀ v : V, G.nodeMark v ≠ .unmarked) ∧
  (∀ e : E, G.nodeMark (G.src e) = .blue → G.edgeMark e = .blue) ∧
  (∀ e : E, G.nodeMark (G.src e) ≠ .blue → G.edgeMark e = .unmarked)

/-- Starting an outer component via `init` at a `grey` node `s` establishes `BfsWaveFrontier` at
exact distance `d = 0` with `B₀ = {v | G.nodeMark v = .blue}`. -/
theorem bfsWaveFrontier_init {V E NL : Type*} [DecidableEq V]
    {G₀ G : HostGraph V E NL} {s : V}
    (hStruct : G₀.SameStructure G) (hNoRoot : G.NoRoot)
    (hBlueOutClosed : ∀ u v : V, G.nodeMark u = .blue → G₀.toDigraph.Adj u v →
      G.nodeMark v = .blue)
    (hNoRed : ∀ v : V, G.nodeMark v ≠ .red) (hNoGreen : ∀ v : V, G.nodeMark v ≠ .green)
    (hNoUnm : ∀ v : V, G.nodeMark v ≠ .unmarked)
    (hBlueEdge : ∀ e : E, G.nodeMark (G.src e) = .blue → G.edgeMark e = .blue)
    (hNonBlueEdge : ∀ e : E, G.nodeMark (G.src e) ≠ .blue → G.edgeMark e = .unmarked)
    (hGrey : G.nodeMark s = .grey) :
    BfsWaveFrontier G₀ (G.setNodeMark s .green) {v | G.nodeMark v = .blue} s 0 := by
  have hsNotBlue : s ∉ {v | G.nodeMark v = .blue} := by simp [hGrey]
  refine ⟨hStruct, hNoRoot, fun u hu v hadj ↦ hBlueOutClosed u v hu hadj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hvs : v = s
    · subst hvs; simp [hGrey]
    · simp [hvs]
  · intro v
    rw [isShortestDirDist_zero_iff]
    by_cases hvs : v = s
    · subst hvs; simp [hsNotBlue]
    · simp [hvs, hNoGreen v]
  · intro v; by_cases hvs : v = s <;> simp [hvs, hNoRed v]
  · intro v; by_cases hvs : v = s <;> simp [hvs, hNoUnm v]
  · intro e he
    have hne : G.src e ≠ s := by rintro hEq; simp [hEq] at he
    simp only [HostGraph.setNodeMark_src, HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte] at he
    exact hBlueEdge e he
  · intro e he
    by_cases hs : G.src e = s
    · exact hNonBlueEdge e (by rw [hs, hGrey]; decide)
    · simp only [HostGraph.setNodeMark_src, HostGraph.setNodeMark_nodeMark, hs, ↓reduceIte] at he
      exact hNonBlueEdge e he

/-- **Exact Breadth-First Layer Theorem (`main.tex:303-305`)**: if `G` satisfies
`BfsWaveFrontier G₀ G B₀ s d` and one complete `BFS` wave transforms `G` into `G'` by:
1. marking every `green` vertex (distance `d`) to `red` (`mark!`), and
2. expanding every `red` vertex's outgoing/loop unmarked edges (marking `grey` targets `green`
   and edges `blue`) and unrooting it to `blue`,
then `G'` satisfies `BfsWaveFrontier G₀ G' B₀ s (d + 1)` — that is, the new `green` frontier is
**exact** `{v ∉ B₀ | IsShortestDirDist G₀ s v (d + 1)}` and the newly `blue` vertices are
**exact** `{v ∉ B₀ | ∃ k < d + 1, IsShortestDirDist G₀ s v k}`. -/
theorem bfsWave_exact_layer {V E NL : Type*}
    {G₀ G G' : HostGraph V E NL} {B₀ : Set V} {s : V} {d : ℕ}
    (hWave : BfsWaveFrontier G₀ G B₀ s d)
    (hStruct' : G₀.SameStructure G')
    (hNoRoot' : G'.NoRoot)
    (hBlue' : ∀ v : V, G'.nodeMark v = .blue ↔ G.nodeMark v = .blue ∨ G.nodeMark v = .green)
    (hGreen' : ∀ v : V, G'.nodeMark v = .green ↔
      G.nodeMark v = .grey ∧ ∃ u : V, G.nodeMark u = .green ∧ G₀.toDigraph.Adj u v)
    (hNoRed' : ∀ v : V, G'.nodeMark v ≠ .red)
    (hNoUnm' : ∀ v : V, G'.nodeMark v ≠ .unmarked)
    (hBlueEdge' : ∀ e : E, G'.nodeMark (G'.src e) = .blue → G'.edgeMark e = .blue)
    (hNonBlueEdge' : ∀ e : E, G'.nodeMark (G'.src e) ≠ .blue → G'.edgeMark e = .unmarked) :
    BfsWaveFrontier G₀ G' B₀ s (d + 1) := by
  rcases hWave with ⟨_, _, hB0Closed, hBlue, hGreen, hNoRed, hNoUnm, _, _⟩
  have hGreyIff : ∀ v : V, G.nodeMark v = .grey ↔
      v ∉ B₀ ∧ ∀ k ≤ d, ¬ HasDirPathLen G₀ s v k := by
    intro v
    constructor
    · intro hgv
      have hnb : G.nodeMark v ≠ .blue := by simp [hgv]
      have hng : G.nodeMark v ≠ .green := by simp [hgv]
      have hvNotB0 : v ∉ B₀ := fun hb ↦ hnb ((hBlue v).mpr (Or.inl hb))
      refine ⟨hvNotB0, fun k hk hpath ↦ ?_⟩
      rcases exists_shortestDirDist_of_hasDirPathLen G₀ hpath with ⟨m, hmk, hshort⟩
      by_cases hmd : m = d
      · subst hmd; exact hng ((hGreen v).mpr ⟨hvNotB0, hshort⟩)
      · exact hnb ((hBlue v).mpr (Or.inr ⟨hvNotB0, m, by omega, hshort⟩))
    · rintro ⟨hvNotB0, hno⟩
      cases hm : G.nodeMark v with
      | grey => rfl
      | unmarked => exact absurd hm (hNoUnm v)
      | red => exact absurd hm (hNoRed v)
      | green =>
        have hsd := ((hGreen v).mp hm).2
        exact absurd hsd.1 (hno d le_rfl)
      | blue =>
        rcases (hBlue v).mp hm with hb | ⟨_, k, hkd, hsd⟩
        · exact absurd hb hvNotB0
        · exact absurd hsd.1 (hno k (by omega))
  refine ⟨hStruct', hNoRoot', hB0Closed, ?_, ?_, hNoRed', hNoUnm', hBlueEdge', hNonBlueEdge'⟩
  · intro v
    rw [hBlue' v, hBlue v, hGreen v]
    constructor
    · rintro ((hb | ⟨hnb, k, hkd, hsd⟩) | ⟨hnb, hsd⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨hnb, k, by omega, hsd⟩
      · exact Or.inr ⟨hnb, d, by omega, hsd⟩
    · rintro (hb | ⟨hnb, k, hkd, hsd⟩)
      · exact Or.inl (Or.inl hb)
      · by_cases hke : k = d
        · subst hke; exact Or.inr ⟨hnb, hsd⟩
        · exact Or.inl (Or.inr ⟨hnb, k, by omega, hsd⟩)
  · intro v
    rw [hGreen' v, hGreyIff v, isShortestDirDist_succ_iff]
    constructor
    · rintro ⟨⟨hnb, hno⟩, u, huGr, hadj⟩
      exact ⟨hnb, hno, u, ((hGreen u).mp huGr).2, hadj⟩
    · rintro ⟨hnb, hno, u, hsu, hadj⟩
      have huNotB0 : u ∉ B₀ := fun huB ↦ hnb (hB0Closed u huB v hadj)
      exact ⟨⟨hnb, hno⟩, u, (hGreen u).mpr ⟨huNotB0, hsu⟩, hadj⟩

/-- Inner `BFS` wave transitions (`mark!; (root; next_edge!; unroot)!`, `main.tex:303-305`):
exact restriction of `BfsStep` to steps belonging to a single BFS frontier wave (excluding outer
`init`, `done`, and next-wave `markFromPick`). -/
inductive BfsWaveStep {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    BfsState V E NL → BfsState V E NL → Prop
  | mark (G : HostGraph V E NL) (v : V) (hGreen : G.nodeMark v = .green) :
      BfsWaveStep ⟨G, .markGreen⟩ ⟨G.setNodeMark v .red, .markGreen⟩
  | rootFromMark (G : HostGraph V E NL) (u : V)
      (hNoGreen : ∀ w : V, G.nodeMark w ≠ .green)
      (hRed : G.nodeMark u = .red) (hNoRoot : G.isRoot u = false) :
      BfsWaveStep ⟨G, .markGreen⟩ ⟨G.setRoot u true, .expand u⟩
  | root (G : HostGraph V E NL) (u : V)
      (hRed : G.nodeMark u = .red) (hNoRoot : G.isRoot u = false) :
      BfsWaveStep ⟨G, .pickRoot⟩ ⟨G.setRoot u true, .expand u⟩
  | expandEdgeGrey (G : HostGraph V E NL) (u : V) (e : E)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hEdge : G.edgeMark e = .unmarked) (hSrc : G.src e = u)
      (hTgtGrey : G.nodeMark (G.tgt e) = .grey) :
      BfsWaveStep ⟨G, .expand u⟩
        ⟨(G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green, .expand u⟩
  | expandEdgeVisited (G : HostGraph V E NL) (u : V) (e : E)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hEdge : G.edgeMark e = .unmarked) (hSrc : G.src e = u)
      (hTgtNotGrey : G.nodeMark (G.tgt e) ≠ .grey) :
      BfsWaveStep ⟨G, .expand u⟩ ⟨G.setEdgeMark e .blue, .expand u⟩
  | unroot (G : HostGraph V E NL) (u : V)
      (hRoot : G.isRoot u = true) (hRed : G.nodeMark u = .red)
      (hNoEdge : ∀ e : E, G.src e = u → G.edgeMark e ≠ .unmarked) :
      BfsWaveStep ⟨G, .expand u⟩ ⟨(G.setRoot u false).setNodeMark u .blue, .pickRoot⟩

/-- Every inner wave transition `BfsWaveStep` is a `BfsStep`. -/
theorem bfsWaveStep_to_bfsStep {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {st₁ st₂ : BfsState V E NL} (h : BfsWaveStep st₁ st₂) : BfsStep st₁ st₂ := by
  cases h with
  | mark G v hg => exact BfsStep.mark G v hg
  | rootFromMark G u hng hr hnr => exact BfsStep.rootFromMark G u hng hr hnr
  | root G u hr hnr => exact BfsStep.root G u hr hnr
  | expandEdgeGrey G u e hr hred he hsrc htg =>
    exact BfsStep.expandEdgeGrey G u e hr hred he hsrc htg
  | expandEdgeVisited G u e hr hred he hsrc htng =>
    exact BfsStep.expandEdgeVisited G u e hr hred he hsrc htng
  | unroot G u hr hred hne => exact BfsStep.unroot G u hr hred hne

private structure BfsWaveRunInv {V E NL : Type*}
    (G₀ G : HostGraph V E NL) (st : BfsState V E NL) : Prop where
  sameStruct : G₀.SameStructure st.graph
  noUnm : ∀ v : V, st.graph.nodeMark v ≠ .unmarked
  edgeValid : ∀ e : E, st.graph.edgeMark e = .unmarked ∨ st.graph.edgeMark e = .blue
  modeInv :
    match st.mode with
    | .markGreen =>
        st.graph.NoRoot ∧
        (∀ v : V, st.graph.nodeMark v = .blue ↔ G.nodeMark v = .blue) ∧
        (∀ v : V, (st.graph.nodeMark v = .green ∨ st.graph.nodeMark v = .red) ↔
          G.nodeMark v = .green) ∧
        (∀ v : V, st.graph.nodeMark v = .grey ↔ G.nodeMark v = .grey) ∧
        (∀ e : E, st.graph.edgeMark e = G.edgeMark e)
    | .pickRoot =>
        st.graph.NoRoot ∧
        (∀ v : V, (st.graph.nodeMark v = .blue ∨ st.graph.nodeMark v = .red) ↔
          (G.nodeMark v = .blue ∨ G.nodeMark v = .green)) ∧
        (∀ v : V, G.nodeMark v = .blue → st.graph.nodeMark v = .blue) ∧
        (∀ v : V, st.graph.nodeMark v = .green →
          G.nodeMark v = .grey ∧ ∃ u : V, G.nodeMark u = .green ∧ G₀.toDigraph.Adj u v) ∧
        (∀ e : E, st.graph.edgeMark e = .blue →
          G.nodeMark (G.src e) = .blue ∨
          (G.nodeMark (G.src e) = .green ∧ st.graph.nodeMark (G.tgt e) ≠ .grey)) ∧
        (∀ e : E, st.graph.nodeMark (st.graph.src e) = .blue → st.graph.edgeMark e = .blue) ∧
        (∀ e : E, (st.graph.nodeMark (st.graph.src e) = .grey ∨
          st.graph.nodeMark (st.graph.src e) = .green) → st.graph.edgeMark e = .unmarked)
    | .expand u =>
        st.graph.UniqueRoot u ∧ st.graph.nodeMark u = .red ∧
        (∀ v : V, (st.graph.nodeMark v = .blue ∨ st.graph.nodeMark v = .red) ↔
          (G.nodeMark v = .blue ∨ G.nodeMark v = .green)) ∧
        (∀ v : V, G.nodeMark v = .blue → st.graph.nodeMark v = .blue) ∧
        (∀ v : V, st.graph.nodeMark v = .green →
          G.nodeMark v = .grey ∧ ∃ w : V, G.nodeMark w = .green ∧ G₀.toDigraph.Adj w v) ∧
        (∀ e : E, st.graph.edgeMark e = .blue →
          G.nodeMark (G.src e) = .blue ∨
          (G.nodeMark (G.src e) = .green ∧ st.graph.nodeMark (G.tgt e) ≠ .grey)) ∧
        (∀ e : E, st.graph.nodeMark (st.graph.src e) = .blue → st.graph.edgeMark e = .blue) ∧
        (∀ e : E, (st.graph.nodeMark (st.graph.src e) = .grey ∨
          st.graph.nodeMark (st.graph.src e) = .green) → st.graph.edgeMark e = .unmarked)
    | .halted => False

private theorem bfsWaveRunInv_step {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ G : HostGraph V E NL} {B₀ : Set V} {s : V} {d : ℕ}
    (hWave : BfsWaveFrontier G₀ G B₀ s d)
    {st₁ st₂ : BfsState V E NL} (hInv : BfsWaveRunInv G₀ G st₁) (hStep : BfsWaveStep st₁ st₂) :
    BfsWaveRunInv G₀ G st₂ := by
  rcases hWave with ⟨hStruct0, _, _, _, _, hNoRed0, hNoUnm0, hBlueE0, hNonBlueE0⟩
  rcases hInv with ⟨hStruct, hNoUnm, hEdgeV, hMode⟩
  cases hStep <;> dsimp only at *
  case mark Gc v hGr =>
    rcases hMode with ⟨hNoRoot, hB, hGR, hGy, hE⟩
    refine ⟨hStruct, fun x ↦ by by_cases hx : x = v <;> simp [hx, hNoUnm x], hEdgeV,
      hNoRoot, ?_, ?_, ?_, hE⟩
    · intro x; by_cases hx : x = v
      · subst hx; simp [← hB x, hGr]
      · simp [hx, hB x]
    · intro x; by_cases hx : x = v
      · subst hx; simp [← hGR x, hGr]
      · simp [hx, hGR x]
    · intro x; by_cases hx : x = v
      · subst hx; simp [← hGy x, hGr]
      · simp [hx, hGy x]
  case rootFromMark Gc u hNoGr hRed _ =>
    rcases hMode with ⟨hNoRoot, hB, hGR, hGy, hE⟩
    refine ⟨hStruct, hNoUnm, hEdgeV, fun x ↦ by by_cases hx : x = u <;> simp [hx, hNoRoot x],
      hRed, ?_, fun x hx ↦ (hB x).mpr hx, fun x hx ↦ absurd hx (hNoGr x), ?_, ?_, ?_⟩
    · intro x
      have h1 := hB x; have h2 := hGR x
      constructor
      · rintro (hb | hr)
        · exact Or.inl (h1.mp hb)
        · exact Or.inr (h2.mp (Or.inr hr))
      · rintro (hb | hg)
        · exact Or.inl (h1.mpr hb)
        · rcases h2.mpr hg with h | h
          · exact absurd h (hNoGr x)
          · exact Or.inr h
    · intro e he
      simp only [HostGraph.setRoot_edgeMark] at he
      rw [hE e] at he
      left; by_contra hnb; rw [hNonBlueE0 e hnb] at he; exact EdgeMark.noConfusion he
    · intro e he
      have hsrc : Gc.src e = G.src e := congrFun (hStruct.1.symm.trans hStruct0.1) e
      simp only [HostGraph.setRoot_edgeMark]
      rw [hE e]; exact hBlueE0 e ((hB _).mp (by simpa [hsrc] using he))
    · intro e he
      have hsrc : Gc.src e = G.src e := congrFun (hStruct.1.symm.trans hStruct0.1) e
      simp only [HostGraph.setRoot_edgeMark]
      rw [hE e]; apply hNonBlueE0 e
      rcases he with hg | hgr
      · have hgy := (hGy _).mp (by simpa [hsrc] using hg); simp [hgy]
      · exact absurd hgr (hNoGr _)
  case root Gc u hRed _ =>
    rcases hMode with ⟨hNoRoot, hBR, hBl, hGr, hEB, hBE, hGGE⟩
    exact ⟨hStruct, hNoUnm, hEdgeV, fun x ↦ by by_cases hx : x = u <;> simp [hx, hNoRoot x],
      hRed, hBR, hBl, hGr, hEB, hBE, hGGE⟩
  case expandEdgeGrey Gc u e _ hRed _ hSrc hTgtGrey =>
    rcases hMode with ⟨hURoot, _, hBR, hBl, hGr, hEB, hBE, hGGE⟩
    have hTgtNeU : Gc.tgt e ≠ u := by
      rintro hEq; rw [hEq, hRed] at hTgtGrey; exact NodeMark.noConfusion hTgtGrey
    have hUGreen0 : G.nodeMark u = .green := by
      rcases (hBR u).mp (Or.inr hRed) with hub | hug
      · have := hBl u hub; rw [hRed] at this; exact NodeMark.noConfusion this
      · exact hug
    have hTgtGrey0 : G.nodeMark (Gc.tgt e) = .grey := by
      cases hm : G.nodeMark (Gc.tgt e) with
      | grey => rfl
      | red => exact absurd hm (hNoRed0 _)
      | unmarked => exact absurd hm (hNoUnm0 _)
      | blue =>
        have := (hBR (Gc.tgt e)).mpr (Or.inl hm); rw [hTgtGrey] at this; simp at this
      | green =>
        have := (hBR (Gc.tgt e)).mpr (Or.inr hm); rw [hTgtGrey] at this; simp at this
    have hAdj0 : G₀.toDigraph.Adj u (Gc.tgt e) :=
      ⟨e, (congrFun hStruct.1 e).trans hSrc, congrFun hStruct.2 e⟩
    have hSrcEq : G.src e = u := (congrFun (hStruct0.1.symm.trans hStruct.1) e).trans hSrc
    have hTgtEq : G.tgt e = Gc.tgt e := congrFun (hStruct0.2.symm.trans hStruct.2) e
    refine ⟨hStruct, fun x ↦ by by_cases hx : x = Gc.tgt e <;> simp [hx, hNoUnm x],
      fun f ↦ by by_cases hf : f = e <;> simp [hf, hEdgeV f], hURoot, by simp [hTgtNeU.symm, hRed],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; by_cases hx : x = Gc.tgt e
      · subst hx; simp [hTgtGrey0]
      · simp [hx, hBR x]
    · intro x hx
      have hne : x ≠ Gc.tgt e := by rintro rfl; rw [hTgtGrey0] at hx; exact NodeMark.noConfusion hx
      simp [hne, hBl x hx]
    · intro x hx
      by_cases hxt : x = Gc.tgt e
      · subst hxt; exact ⟨hTgtGrey0, u, hUGreen0, hAdj0⟩
      · simp only [HostGraph.setNodeMark_nodeMark, hxt, ↓reduceIte,
          HostGraph.setEdgeMark_nodeMark] at hx
        exact hGr x hx
    · intro f hf
      by_cases hfe : f = e
      · subst hfe; right; exact ⟨by rw [hSrcEq]; exact hUGreen0, by simp [hTgtEq]⟩
      · simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setEdgeMark_edgeMark, hfe,
          ↓reduceIte] at hf
        rcases hEB f hf with hb | ⟨hg, hng⟩
        · exact Or.inl hb
        · right; refine ⟨hg, ?_⟩
          by_cases hft : G.tgt f = Gc.tgt e <;> simp [hft, hng]
    · intro f hf
      by_cases hfe : f = e
      · simp [hfe]
      · have hne : Gc.src f ≠ Gc.tgt e := by rintro hEq; simp [hEq] at hf
        simp only [HostGraph.setNodeMark_src, HostGraph.setEdgeMark_src,
          HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte, HostGraph.setEdgeMark_nodeMark] at hf
        simp [hfe, hBE f hf]
    · intro f hf
      have hfe : f ≠ e := by
        rintro rfl
        have : Gc.src f = u := hSrc
        simp only [HostGraph.setNodeMark_src, HostGraph.setEdgeMark_src, this,
          HostGraph.setNodeMark_nodeMark, hTgtNeU.symm, ↓reduceIte,
          HostGraph.setEdgeMark_nodeMark, hRed] at hf
        simp at hf
      simp only [HostGraph.setNodeMark_edgeMark, HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte]
      apply hGGE f
      by_cases hft : Gc.src f = Gc.tgt e
      · left; rw [hft]; exact hTgtGrey
      · simpa [hft] using hf
  case expandEdgeVisited Gc u e _ hRed _ hSrc hTgtNotGrey =>
    rcases hMode with ⟨hURoot, _, hBR, hBl, hGr, hEB, hBE, hGGE⟩
    have hUGreen0 : G.nodeMark u = .green := by
      rcases (hBR u).mp (Or.inr hRed) with hub | hug
      · have := hBl u hub; rw [hRed] at this; exact NodeMark.noConfusion this
      · exact hug
    have hSrcEq : G.src e = u := (congrFun (hStruct0.1.symm.trans hStruct.1) e).trans hSrc
    have hTgtEq : G.tgt e = Gc.tgt e := congrFun (hStruct0.2.symm.trans hStruct.2) e
    refine ⟨hStruct, hNoUnm, fun f ↦ by by_cases hf : f = e <;> simp [hf, hEdgeV f],
      hURoot, hRed, hBR, hBl, hGr, ?_, ?_, ?_⟩
    · intro f hf
      by_cases hfe : f = e
      · subst hfe
        right; exact ⟨by rw [hSrcEq]; exact hUGreen0, by simpa [hTgtEq] using hTgtNotGrey⟩
      · simp only [HostGraph.setEdgeMark_edgeMark, hfe, ↓reduceIte] at hf
        exact hEB f hf
    · intro f hf
      by_cases hfe : f = e <;> simp [hfe, hBE f hf]
    · intro f hf
      have hfe : f ≠ e := by
        rintro rfl; simp only [HostGraph.setEdgeMark_src, hSrc,
          HostGraph.setEdgeMark_nodeMark, hRed] at hf; simp at hf
      simp [hfe, hGGE f hf]
  case unroot Gc u _ hRed hNoEdge =>
    rcases hMode with ⟨hURoot, _, hBR, hBl, hGr, hEB, hBE, hGGE⟩
    refine ⟨hStruct, fun x ↦ by by_cases hx : x = u <;> simp [hx, hNoUnm x], hEdgeV, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hxu : x = u
      · simp [hxu]
      · have hf : Gc.isRoot x = false := by
          cases hrx : Gc.isRoot x
          · rfl
          · exact absurd ((hURoot x).mp hrx) hxu
        simp [hxu, hf]
    · intro x; by_cases hxu : x = u
      · subst hxu; simp [← hBR x, hRed]
      · simp [hxu, hBR x]
    · intro x hx; by_cases hxu : x = u <;> simp [hxu, hBl x hx]
    · intro x hx
      have hxu : x ≠ u := by rintro rfl; simp at hx
      simp only [HostGraph.setNodeMark_nodeMark, hxu, ↓reduceIte,
        HostGraph.setRoot_nodeMark] at hx
      exact hGr x hx
    · intro f hf
      rcases hEB f hf with hb | ⟨hg, hng⟩
      · exact Or.inl hb
      · right; exact ⟨hg, by by_cases hft : G.tgt f = u <;> simp [hft, hng]⟩
    · intro f hf
      by_cases hsf : Gc.src f = u
      · rcases hEdgeV f with hu | hb
        · exact absurd hu (hNoEdge f hsf)
        · exact hb
      · simp only [HostGraph.setNodeMark_src, HostGraph.setRoot_src,
          HostGraph.setNodeMark_nodeMark, hsf, ↓reduceIte, HostGraph.setRoot_nodeMark] at hf
        exact hBE f hf
    · intro f hf
      have hsf : Gc.src f ≠ u := by rintro hEq; simp [hEq] at hf
      apply hGGE f
      simpa [hsf] using hf

private theorem bfsWaveRunInv_reachable {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ G : HostGraph V E NL} {B₀ : Set V} {s : V} {d : ℕ}
    (hWave : BfsWaveFrontier G₀ G B₀ s d) {st : BfsState V E NL}
    (hInit : BfsWaveRunInv G₀ G ⟨G, .markGreen⟩)
    (hRun : Relation.ReflTransGen BfsWaveStep ⟨G, .markGreen⟩ st) :
    BfsWaveRunInv G₀ G st := by
  induction hRun with
  | refl => exact hInit
  | tail _ hstep ih => exact bfsWaveRunInv_step hWave ih hstep

/-- **Operational Exact Breadth-First Layer Theorem (`main.tex:303-305`)**: starting from any state
`⟨G, .markGreen⟩` whose host graph satisfies `BfsWaveFrontier G₀ G B₀ s d`, any complete execution
of the inner `BFS` wave (`BfsWaveStep*`) ending in `⟨G', .pickRoot⟩` with no remaining `red` nodes
produces `BfsWaveFrontier G₀ G' B₀ s (d + 1)` — proving directly on the GP 2 transition semantics
that each `BFS` wave expands shortest-path layer `d` into exact shortest-path layer `d + 1`. -/
theorem bfsWaveStep_exact_layer {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ G G' : HostGraph V E NL} {B₀ : Set V} {s : V} {d : ℕ}
    (hWave : BfsWaveFrontier G₀ G B₀ s d)
    (hRun : Relation.ReflTransGen BfsWaveStep ⟨G, .markGreen⟩ ⟨G', .pickRoot⟩)
    (hNoRed' : ∀ v : V, G'.nodeMark v ≠ .red) :
    BfsWaveFrontier G₀ G' B₀ s (d + 1) := by
  have hInit : BfsWaveRunInv G₀ G ⟨G, .markGreen⟩ := by
    rcases hWave with ⟨hS0, hNR0, _, _, _, hNoRed0, hNoUnm0, hBE0, hNBE0⟩
    refine ⟨hS0, hNoUnm0, fun e ↦ ?_, hNR0, fun _ ↦ Iff.rfl, fun v ↦ by simp [hNoRed0 v],
      fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩
    by_cases hb : G.nodeMark (G.src e) = .blue
    · exact Or.inr (hBE0 e hb)
    · exact Or.inl (hNBE0 e hb)
  have hInv : BfsWaveRunInv G₀ G ⟨G', .pickRoot⟩ := bfsWaveRunInv_reachable hWave hInit hRun
  rcases hInv with ⟨hStruct', hNoUnm', _, hNoRoot', hBR, _, hGr, hEB, hBE, hGGE⟩
  dsimp only at hStruct' hNoUnm' hNoRoot' hBR hGr hEB hBE hGGE
  have hBlue' : ∀ v : V, G'.nodeMark v = .blue ↔ G.nodeMark v = .blue ∨ G.nodeMark v = .green := by
    intro v; simpa [hNoRed' v] using hBR v
  have hGreen' : ∀ v : V, G'.nodeMark v = .green ↔
      G.nodeMark v = .grey ∧ ∃ u : V, G.nodeMark u = .green ∧ G₀.toDigraph.Adj u v := by
    intro v
    constructor
    · exact hGr v
    · rintro ⟨hvGrey0, u, huGr0, e, hsrc0, htgt0⟩
      have huBlue' : G'.nodeMark u = .blue := (hBlue' u).mpr (Or.inr huGr0)
      have hsrc' : G'.src e = u := (congrFun hStruct'.1.symm e).trans hsrc0
      have htgt' : G'.tgt e = v := (congrFun hStruct'.2.symm e).trans htgt0
      have heBlue' : G'.edgeMark e = .blue := hBE e (by rw [hsrc']; exact huBlue')
      have hsrcG : G.src e = u := (congrFun hWave.1.1.symm e).trans hsrc0
      have htgtG : G.tgt e = v := (congrFun hWave.1.2.symm e).trans htgt0
      rcases hEB e heBlue' with hub0 | ⟨_, hvNotGrey'⟩
      · rw [hsrcG, huGr0] at hub0; exact NodeMark.noConfusion hub0
      · rw [htgtG] at hvNotGrey'
        cases hm : G'.nodeMark v with
        | green => rfl
        | grey => exact absurd hm hvNotGrey'
        | red => exact absurd hm (hNoRed' v)
        | unmarked => exact absurd hm (hNoUnm' v)
        | blue =>
          rcases (hBlue' v).mp hm with h | h <;> rw [hvGrey0] at h <;> exact NodeMark.noConfusion h
  have hNonBlueE' : ∀ e : E, G'.nodeMark (G'.src e) ≠ .blue → G'.edgeMark e = .unmarked := by
    intro e hnb
    apply hGGE e
    cases hm : G'.nodeMark (G'.src e) with
    | grey => exact Or.inl rfl
    | green => exact Or.inr rfl
    | blue => exact absurd hm hnb
    | red => exact absurd hm (hNoRed' _)
    | unmarked => exact absurd hm (hNoUnm' _)
  exact bfsWave_exact_layer hWave hStruct' hNoRoot' hBlue' hGreen' hNoRed' hNoUnm' hBE hNonBlueE'

/-- **Exact Breadth-First Layer Advancement from `.pickRoot`** (`main.tex:303-305`): combining the
entry step `markFromPick` with an inner wave execution `BfsWaveStep*` advances
`BfsWaveFrontier G₀ G B₀ s d` to `BfsWaveFrontier G₀ G' B₀ s (d + 1)` directly via `BfsStep`. -/
theorem bfsWave_fromPickRoot_exact_layer {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ G G' : HostGraph V E NL} {B₀ : Set V} {s v : V} {d : ℕ}
    (hWave : BfsWaveFrontier G₀ G B₀ s d)
    (hGreen : G.nodeMark v = .green)
    (hRun : Relation.ReflTransGen BfsWaveStep ⟨G.setNodeMark v .red, .markGreen⟩ ⟨G', .pickRoot⟩)
    (hNoRed' : ∀ w : V, G'.nodeMark w ≠ .red) :
    BfsWaveFrontier G₀ G' B₀ s (d + 1) :=
  bfsWaveStep_exact_layer hWave
    (Relation.ReflTransGen.head (BfsWaveStep.mark G v hGreen) hRun) hNoRed'

/-! ### Full Correctness & All-Blue Postcondition (`main.tex:292-299`) -/

/-- Full inductive invariant preserved by every `BfsStep`. -/
private structure BfsInv {V E NL : Type*} (G₀ : HostGraph V E NL) (st : BfsState V E NL) :
    Prop where
  sameStruct : G₀.SameStructure st.graph
  sameLabel : st.graph.nodeLabel = G₀.nodeLabel
  noUnmNode : ∀ v : V, st.graph.nodeMark v ≠ .unmarked
  blueEdgeOfBlueSrc : ∀ e : E, st.graph.nodeMark (st.graph.src e) = .blue →
    st.graph.edgeMark e = .blue
  edgeMarkValid : ∀ e : E, st.graph.edgeMark e = .unmarked ∨ st.graph.edgeMark e = .blue
  modeInv :
    match st.mode with
    | .pickRoot =>
        st.graph.NoRoot
    | .markGreen =>
        st.graph.NoRoot ∧ (∃ v : V, st.graph.nodeMark v = .green ∨ st.graph.nodeMark v = .red)
    | .expand u =>
        st.graph.UniqueRoot u ∧ st.graph.nodeMark u = .red
    | .halted =>
        st.graph.NoRoot ∧ (∀ v : V, st.graph.nodeMark v = .blue)

private theorem bfsInv_init {V E NL : Type*} {G₀ : HostGraph V E NL}
    (hIn : G₀.IsGreyUnmarkedInput) : BfsInv G₀ ⟨G₀, .pickRoot⟩ where
  sameStruct := HostGraph.SameStructure.refl G₀
  sameLabel := rfl
  noUnmNode v := by simp [(hIn.1 v).2]
  blueEdgeOfBlueSrc e he := by simp [(hIn.1 (G₀.src e)).2] at he
  edgeMarkValid e := Or.inl (hIn.2 e)
  modeInv v := (hIn.1 v).1

private theorem bfsInv_step {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st₁ st₂ : BfsState V E NL}
    (hInv : BfsInv G₀ st₁) (hStep : BfsStep st₁ st₂) :
    BfsInv G₀ st₂ := by
  rcases hInv with ⟨hStruct, hLabel, hNoUnm, hBlueE, hEdgeV, hMode⟩
  cases hStep <;> dsimp only at *
  case init G s _ _ hGrey =>
    refine ⟨hStruct, hLabel, ?_, ?_, hEdgeV, hMode, s, Or.inl (by simp)⟩
    · intro x; by_cases hx : x = s <;> simp [hx, hNoUnm x]
    · intro e he
      have hne : G.src e ≠ s := by rintro hEq; simp [hEq] at he
      simp only [HostGraph.setNodeMark_src, HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte] at he
      exact hBlueE e he
  case done G hNoRed hNoGreen hNoGrey =>
    refine ⟨hStruct, hLabel, hNoUnm, hBlueE, hEdgeV, hMode, fun v ↦ ?_⟩
    cases hm : G.nodeMark v with
    | unmarked => exact absurd hm (hNoUnm v)
    | grey => exact absurd hm (hNoGrey v)
    | red => exact absurd hm (hNoRed v)
    | green => exact absurd hm (hNoGreen v)
    | blue => rfl
  case markFromPick G v _ _ =>
    refine ⟨hStruct, hLabel, ?_, ?_, hEdgeV, hMode, v, Or.inr (by simp)⟩
    · intro x; by_cases hx : x = v <;> simp [hx, hNoUnm x]
    · intro e he
      have hne : G.src e ≠ v := by rintro hEq; simp [hEq] at he
      simp only [HostGraph.setNodeMark_src, HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte] at he
      exact hBlueE e he
  case mark G v _ =>
    refine ⟨hStruct, hLabel, ?_, ?_, hEdgeV, hMode.1, v, Or.inr (by simp)⟩
    · intro x; by_cases hx : x = v <;> simp [hx, hNoUnm x]
    · intro e he
      have hne : G.src e ≠ v := by rintro hEq; simp [hEq] at he
      simp only [HostGraph.setNodeMark_src, HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte] at he
      exact hBlueE e he
  case rootFromMark G u _ hRed _ =>
    refine ⟨hStruct, hLabel, hNoUnm, hBlueE, hEdgeV, ?_, hRed⟩
    intro x; by_cases hx : x = u <;> simp [hx, hMode.1 x]
  case root G u hRed _ =>
    refine ⟨hStruct, hLabel, hNoUnm, hBlueE, hEdgeV, ?_, hRed⟩
    intro x; by_cases hx : x = u <;> simp [hx, hMode x]
  case expandEdgeGrey G u e _ _ _ _ hTgtGrey =>
    refine ⟨hStruct, hLabel, ?_, ?_, ?_, hMode.1, ?_⟩
    · intro x; by_cases hx : x = G.tgt e <;> simp [hx, hNoUnm x]
    · intro f hf
      by_cases hfe : f = e
      · subst hfe; simp
      · have hne : G.src f ≠ G.tgt e := by rintro hEq; simp [hEq] at hf
        simp only [HostGraph.setNodeMark_src, HostGraph.setEdgeMark_src,
          HostGraph.setNodeMark_nodeMark, hne, ↓reduceIte, HostGraph.setEdgeMark_nodeMark] at hf
        simp [hfe, hBlueE f hf]
    · intro f; by_cases hf : f = e <;> simp [hf, hEdgeV f]
    · have hne : u ≠ G.tgt e := by
        rintro hEq; rw [← hEq, hMode.2] at hTgtGrey; exact NodeMark.noConfusion hTgtGrey
      simp [hne, hMode.2]
  case expandEdgeVisited G u e _ _ _ _ _ =>
    refine ⟨hStruct, hLabel, hNoUnm, ?_, ?_, hMode.1, hMode.2⟩
    · intro f hf; by_cases hfe : f = e <;> simp [hfe, hBlueE f hf]
    · intro f; by_cases hf : f = e <;> simp [hf, hEdgeV f]
  case unroot G u _ _ hNoEdge =>
    refine ⟨hStruct, hLabel, ?_, ?_, hEdgeV, ?_⟩
    · intro x; by_cases hx : x = u <;> simp [hx, hNoUnm x]
    · intro f hf
      by_cases hsf : G.src f = u
      · rcases hEdgeV f with hu | hb
        · exact absurd hu (hNoEdge f hsf)
        · exact hb
      · simp only [HostGraph.setNodeMark_src, HostGraph.setRoot_src,
          HostGraph.setNodeMark_nodeMark, hsf, ↓reduceIte, HostGraph.setRoot_nodeMark] at hf
        exact hBlueE f hf
    · intro x
      by_cases hxu : x = u
      · simp [hxu]
      · have hf : G.isRoot x = false := by
          cases hrx : G.isRoot x
          · rfl
          · exact absurd ((hMode.1 x).mp hrx) hxu
        simp [hxu, hf]

private theorem bfsInv_reachable {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : BfsState V E NL}
    (hIn : G₀.IsGreyUnmarkedInput)
    (hRun : Relation.ReflTransGen BfsStep ⟨G₀, .pickRoot⟩ st) :
    BfsInv G₀ st := by
  have h0 := bfsInv_init hIn
  induction hRun with
  | refl => exact h0
  | tail _ hstep ih => exact bfsInv_step ih hstep

/-- **Headline Correctness Theorem for `bfs` (`main.tex:292-299`)**: on every grey/unmarked host
graph `G` (arbitrary degrees, disconnected, parallel edges and self-loops permitted), every
execution terminates with a structurally isomorphic graph `G'` preserving all node labels where
every node is unrooted and marked `blue` and every edge is marked `blue`. -/
theorem bfsExec_correct {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G G' : HostGraph V E NL} (hIn : G.IsGreyUnmarkedInput) (hExec : BfsExec G G') :
    G.SameStructure G' ∧
    G'.nodeLabel = G.nodeLabel ∧
    G'.NoRoot ∧
    (∀ v : V, G'.nodeMark v = .blue) ∧
    (∀ e : E, G'.edgeMark e = .blue) := by
  cases hExec with
  | run hRun =>
    have hInv := bfsInv_reachable hIn hRun
    rcases hInv.modeInv with ⟨hNoRoot, hAllBlue⟩
    exact ⟨hInv.sameStruct, hInv.sameLabel, hNoRoot, hAllBlue,
      fun e ↦ hInv.blueEdgeOfBlueSrc e (hAllBlue (G'.src e))⟩

/-! ### Linear-Time `IndexedGraphStore` Evaluator for `bfs` (`main.tex:309`) -/

/-- One `O(1)` step of `bfs` executed directly on `IndexedGraphStore`, returning the updated
state/store (or `none` when halted) together with its exact primitive operation count (`≤ 8`). -/
def bfsStoreStep {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : BfsState V E NL) (S : IndexedGraphStore st.graph) :
    TimedResult (Option (Σ st' : BfsState V E NL, IndexedGraphStore st'.graph)) :=
  match st with
  | ⟨_, .halted⟩ => ⟨none, 0⟩
  | ⟨G, .pickRoot⟩ =>
    let qr := S.findNodeByMark .red
    match qr.val with
    | some u =>
      let s1 := S.updateRoot u true
      ⟨some ⟨⟨G.setRoot u true, .expand u⟩, s1.val⟩, qr.cost + s1.cost⟩
    | none =>
      let qg := S.findNodeByMark .green
      match qg.val with
      | some v =>
        let s1 := S.updateNodeMark v .red
        ⟨some ⟨⟨G.setNodeMark v .red, .markGreen⟩, s1.val⟩, qr.cost + qg.cost + s1.cost⟩
      | none =>
        let qgr := S.findNodeByMark .grey
        match qgr.val with
        | some s =>
          let s1 := S.updateNodeMark s .green
          ⟨some ⟨⟨G.setNodeMark s .green, .markGreen⟩, s1.val⟩,
            qr.cost + qg.cost + qgr.cost + s1.cost⟩
        | none =>
          ⟨some ⟨⟨G, .halted⟩, S⟩, qr.cost + qg.cost + qgr.cost⟩
  | ⟨G, .markGreen⟩ =>
    let qg := S.findNodeByMark .green
    match qg.val with
    | some v =>
      let s1 := S.updateNodeMark v .red
      ⟨some ⟨⟨G.setNodeMark v .red, .markGreen⟩, s1.val⟩, qg.cost + s1.cost⟩
    | none =>
      let qr := S.findNodeByMark .red
      match qr.val with
      | some u =>
        let s1 := S.updateRoot u true
        ⟨some ⟨⟨G.setRoot u true, .expand u⟩, s1.val⟩, qg.cost + qr.cost + s1.cost⟩
      | none =>
        ⟨some ⟨⟨G, .pickRoot⟩, S⟩, qg.cost + qr.cost⟩
  | ⟨G, .expand u⟩ =>
    let qout := S.findIncidentEdge u .unmarked .outgoing
    match qout.val with
    | some e =>
      if G.nodeMark (G.tgt e) == .grey then
        let s1 := S.updateEdgeMark e .blue
        let s2 := s1.val.updateNodeMark (G.tgt e) .green
        ⟨some ⟨⟨(G.setEdgeMark e .blue).setNodeMark (G.tgt e) .green, .expand u⟩, s2.val⟩,
          qout.cost + 1 + s1.cost + s2.cost⟩
      else
        let s1 := S.updateEdgeMark e .blue
        ⟨some ⟨⟨G.setEdgeMark e .blue, .expand u⟩, s1.val⟩, qout.cost + 1 + s1.cost⟩
    | none =>
      let qloop := S.findIncidentEdge u .unmarked .loop
      match qloop.val with
      | some e =>
        let s1 := S.updateEdgeMark e .blue
        ⟨some ⟨⟨G.setEdgeMark e .blue, .expand u⟩, s1.val⟩, qout.cost + qloop.cost + s1.cost⟩
      | none =>
        let s1 := S.updateRoot u false
        let s2 := s1.val.updateNodeMark u .blue
        ⟨some ⟨⟨(G.setRoot u false).setNodeMark u .blue, .pickRoot⟩, s2.val⟩,
          qout.cost + qloop.cost + s1.cost + s2.cost⟩

/-- Every single step of `bfsStoreStep` takes at most 8 primitive store operations (`O(1)`). -/
theorem bfsStoreStep_cost_le {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    (st : BfsState V E NL) (S : IndexedGraphStore st.graph) :
    (bfsStoreStep st S).cost ≤ 8 := by
  rcases st with ⟨G, mode⟩
  cases mode with
  | halted => simp [bfsStoreStep]
  | pickRoot =>
    unfold bfsStoreStep; dsimp only
    cases (S.findNodeByMark .red).val with
    | some u => simp
    | none =>
      cases (S.findNodeByMark .green).val with
      | some v => simp
      | none => cases (S.findNodeByMark .grey).val <;> simp
  | markGreen =>
    unfold bfsStoreStep; dsimp only
    cases (S.findNodeByMark .green).val with
    | some v => simp
    | none => cases (S.findNodeByMark .red).val <;> simp
  | expand u =>
    unfold bfsStoreStep; dsimp only
    cases (S.findIncidentEdge u .unmarked .outgoing).val with
    | some e => dsimp only; split_ifs <;> simp
    | none => cases (S.findIncidentEdge u .unmarked .loop).val <;> simp

/-- Fuel-bounded execution loop of `bfs` on `IndexedGraphStore`. -/
def runBfsLoopStore {V E NL : Type*} [DecidableEq V] [DecidableEq E] :
    (fuel : ℕ) → (st : BfsState V E NL) → IndexedGraphStore st.graph →
    TimedResult (HostGraph V E NL)
  | 0, st, _ => ⟨st.graph, 0⟩
  | fuel + 1, st, S =>
    let step := bfsStoreStep st S
    match step.val with
    | none => ⟨st.graph, step.cost⟩
    | some ⟨st', S'⟩ =>
      let rest := runBfsLoopStore fuel st' S'
      ⟨rest.val, step.cost + rest.cost⟩

/-- Linear-time `IndexedGraphStore`-backed evaluator for `bfs` (`main.tex:309`) with fuel
`4 * |V| + |E| + 2`. -/
def runBfsStore {V E NL : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : HostGraph V E NL) (S : IndexedGraphStore G) :
    TimedResult (HostGraph V E NL) :=
  runBfsLoopStore (4 * Fintype.card V + Fintype.card E + 2) ⟨G, .pickRoot⟩ S

private theorem bfsStoreStep_sound {V E NL : Type*} [DecidableEq V] [DecidableEq E]
    {G₀ : HostGraph V E NL} {st : BfsState V E NL} {S : IndexedGraphStore st.graph}
    (hInv : BfsInv G₀ st) (hS : S.Valid) :
    match (bfsStoreStep st S).val with
    | none => st.mode = .halted
    | some ⟨st', S'⟩ => BfsStep st st' ∧ S'.Valid := by
  rcases st with ⟨G, mode⟩
  cases mode with
  | halted => rfl
  | pickRoot =>
    unfold bfsStoreStep; dsimp only
    have hNoRoot : G.NoRoot := hInv.modeInv
    cases hqr : (S.findNodeByMark .red).val with
    | some u =>
      exact ⟨BfsStep.root G u (hS.findNodeByMark_eq_some hqr) (hNoRoot u), hS.updateRoot u true⟩
    | none =>
      have hNoRed := (hS.findNodeByMark_eq_none_iff .red).mp hqr
      cases hqg : (S.findNodeByMark .green).val with
      | some v =>
        exact ⟨BfsStep.markFromPick G v hNoRed (hS.findNodeByMark_eq_some hqg),
          hS.updateNodeMark v .red⟩
      | none =>
        have hNoGreen := (hS.findNodeByMark_eq_none_iff .green).mp hqg
        cases hqgr : (S.findNodeByMark .grey).val with
        | some s =>
          exact ⟨BfsStep.init G s hNoRed hNoGreen (hS.findNodeByMark_eq_some hqgr),
            hS.updateNodeMark s .green⟩
        | none =>
          have hNoGrey := (hS.findNodeByMark_eq_none_iff .grey).mp hqgr
          exact ⟨BfsStep.done G hNoRed hNoGreen hNoGrey, hS⟩
  | markGreen =>
    unfold bfsStoreStep; dsimp only
    rcases hInv.modeInv with ⟨hNoRoot, ⟨v₀, hv₀⟩⟩
    cases hqg : (S.findNodeByMark .green).val with
    | some v =>
      exact ⟨BfsStep.mark G v (hS.findNodeByMark_eq_some hqg), hS.updateNodeMark v .red⟩
    | none =>
      have hNoGreen := (hS.findNodeByMark_eq_none_iff .green).mp hqg
      cases hqr : (S.findNodeByMark .red).val with
      | some u =>
        exact ⟨BfsStep.rootFromMark G u hNoGreen (hS.findNodeByMark_eq_some hqr) (hNoRoot u),
          hS.updateRoot u true⟩
      | none =>
        exfalso
        have hNoRed := (hS.findNodeByMark_eq_none_iff .red).mp hqr
        rcases hv₀ with hg | hr
        · exact hNoGreen v₀ hg
        · exact hNoRed v₀ hr
  | expand u =>
    unfold bfsStoreStep; dsimp only
    rcases hInv.modeInv with ⟨hURoot, hURed⟩
    have huRoot : G.isRoot u = true := (hURoot u).mpr rfl
    cases hqout : (S.findIncidentEdge u .unmarked .outgoing).val with
    | some e =>
      have ⟨hem, heo⟩ := hS.findIncidentEdge_eq_some hqout
      have hsrc : G.src e = u := ((HostGraph.edgeOrientation_eq_outgoing_iff G u e).mp heo).1
      dsimp only
      by_cases hGr : G.nodeMark (G.tgt e) = .grey
      · have hbeq : (G.nodeMark (G.tgt e) == .grey) = true := by simp [hGr]
        simp only [hbeq, ↓reduceIte]
        exact ⟨BfsStep.expandEdgeGrey G u e huRoot hURed hem hsrc hGr,
          (hS.updateEdgeMark e .blue).updateNodeMark (G.tgt e) .green⟩
      · have hbeq : (G.nodeMark (G.tgt e) == .grey) = false := by simp [hGr]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨BfsStep.expandEdgeVisited G u e huRoot hURed hem hsrc hGr,
          hS.updateEdgeMark e .blue⟩
    | none =>
      have hNoOut := (hS.findIncidentEdge_eq_none_iff u .unmarked .outgoing).mp hqout
      cases hqloop : (S.findIncidentEdge u .unmarked .loop).val with
      | some e =>
        have ⟨hem, hlo⟩ := hS.findIncidentEdge_eq_some hqloop
        have hst := (HostGraph.edgeOrientation_eq_loop_iff G u e).mp hlo
        have hTgtNG : G.nodeMark (G.tgt e) ≠ .grey := by
          rw [hst.2, hURed]; decide
        exact ⟨BfsStep.expandEdgeVisited G u e huRoot hURed hem hst.1 hTgtNG,
          hS.updateEdgeMark e .blue⟩
      | none =>
        have hNoLoop := (hS.findIncidentEdge_eq_none_iff u .unmarked .loop).mp hqloop
        have hNoEdge : ∀ e : E, G.src e = u → G.edgeMark e ≠ .unmarked := by
          intro e hsrc hunm
          by_cases htgt : G.tgt e = u
          · exact hNoLoop e ⟨hunm, (HostGraph.edgeOrientation_eq_loop_iff G u e).mpr ⟨hsrc, htgt⟩⟩
          · exact hNoOut e
              ⟨hunm, (HostGraph.edgeOrientation_eq_outgoing_iff G u e).mpr ⟨hsrc, htgt⟩⟩
        exact ⟨BfsStep.unroot G u huRoot hURed hNoEdge,
          (hS.updateRoot u false).updateNodeMark u .blue⟩

private theorem runBfsLoopStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] :
    ∀ (fuel : ℕ) (G₀ : HostGraph V E NL) (st : BfsState V E NL) (S : IndexedGraphStore st.graph),
      G₀.IsGreyUnmarkedInput →
      Relation.ReflTransGen BfsStep ⟨G₀, .pickRoot⟩ st →
      S.Valid →
      (4 * Fintype.card V + Fintype.card E + 1) - bfsPotential st < fuel →
      BfsExec G₀ (runBfsLoopStore fuel st S).val ∧
      (runBfsLoopStore fuel st S).cost ≤
        8 * ((4 * Fintype.card V + Fintype.card E + 1) - bfsPotential st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ f ih =>
    intro G₀ st S hIn hRun hS hlt
    have hInv := bfsInv_reachable hIn hRun
    have hSound := bfsStoreStep_sound hInv hS
    have hCostLe := bfsStoreStep_cost_le st S
    unfold runBfsLoopStore
    cases hstep : (bfsStoreStep st S).val with
    | none =>
      rw [hstep] at hSound
      rcases st with ⟨Gcur, mode⟩
      dsimp only at hSound
      subst hSound
      simp only [hstep]
      have hstep0 : (bfsStoreStep ⟨Gcur, .halted⟩ S).cost = 0 := rfl
      refine ⟨BfsExec.run G₀ Gcur hRun, ?_⟩
      rw [hstep0]
      omega
    | some next =>
      rcases next with ⟨st', S'⟩
      rw [hstep] at hSound
      rcases hSound with ⟨hIsStep, hS'⟩
      have hPotLt := bfsStep_potential_lt hIsStep
      have hPotLe' := bfsPotential_le st'
      have hRec := ih G₀ st' S' hIn (Relation.ReflTransGen.tail hRun hIsStep) hS' (by omega)
      simp only [hstep]
      refine ⟨hRec.1, ?_⟩
      omega

/-- **Headline Linear-Time Complexity & Correctness Theorem for `bfs` (`main.tex:298, 309`)**:
on every grey/unmarked finite host graph `G` with valid `IndexedGraphStore S`, `runBfsStore`
outputs a structurally isomorphic all-`blue` host graph preserving node labels in at most
`32 * |V| + 8 * |E| + 8` primitive store operations (`O(|V| + |E|)`), regardless of maximum
node degree or connectedness. -/
theorem runBfsStore_spec {V E NL : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : HostGraph V E NL} {S : IndexedGraphStore G}
    (hS : S.Valid) (hIn : G.IsGreyUnmarkedInput) :
    G.SameStructure (runBfsStore G S).val ∧
    (runBfsStore G S).val.nodeLabel = G.nodeLabel ∧
    (runBfsStore G S).val.NoRoot ∧
    (∀ v : V, (runBfsStore G S).val.nodeMark v = .blue) ∧
    (∀ e : E, (runBfsStore G S).val.edgeMark e = .blue) ∧
    (runBfsStore G S).cost ≤ 32 * Fintype.card V + 8 * Fintype.card E + 8 := by
  have h := runBfsLoopStore_spec (4 * Fintype.card V + Fintype.card E + 2) G ⟨G, .pickRoot⟩ S
    hIn Relation.ReflTransGen.refl hS (by omega)
  have hCorr := bfsExec_correct hIn h.1
  exact ⟨hCorr.1, hCorr.2.1, hCorr.2.2.1, hCorr.2.2.2.1, hCorr.2.2.2.2, le_trans h.2 (by omega)⟩

end Papers.arxiv_2503_20465
