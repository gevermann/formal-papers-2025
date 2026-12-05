module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Binary Weight Allocation
   for Multi-Objective Path Optimization: Efficient Earliest and Latest Path Discovery in
   Network Systems", arXiv:2504.04499, https://arxiv.org/abs/2504.04499. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_04499/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev

/-!
# Core Definitions for Binary Weight Allocation and BAT Path Optimization

This module establishes the foundational definitions and semantic API for Wei-Chang Yeh's
*Binary Weight Allocation for Multi-Objective Path Optimization: Efficient Earliest and Latest
Path Discovery in Network Systems* (`arXiv:2504.04499`, Sections 2, 4, and 5).

## Main definitions

* `Papers.arxiv_2504_04499.StateVec`: binary state vectors `Fin m → Bool` (`false` = failed `0`,
  `true` = functioning `1`) encoding subsets of `m` indexed arcs (Section 2.2).
* `Papers.arxiv_2504_04499.batLt`: the Binary-Addition-Tree (BAT) strict order `≪` comparing
  coordinates from highest index to lowest (Sections 1, 2.2, 2.3).
* `Papers.arxiv_2504_04499.lexLt`: the left-to-right lexicographical strict order on binary
  state vectors, which governs the complementary weight allocation `2^(m - i)`.
* `Papers.arxiv_2504_04499.earliestArcWeight`, `Papers.arxiv_2504_04499.latestArcWeight`:
  binary arc weights `2^(i - 1)` and `2^(m - i)` in 0-based `Fin m` indexing (Section 5.2).
* `Papers.arxiv_2504_04499.BinaryStateNetwork`: undirected simple binary-state network
  `G(V, E)` with bijectively indexed arcs `Fin m ≃ G.edgeSet` (no parallel arcs or self-loops)
  and distinguished source and sink vertices (Sections 2.2 and 2.4).
* `Papers.arxiv_2504_04499.BinaryStateNetwork.subgraph`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.IsConnectedVec`: active-arc subgraph `G(X)` and
  source-to-sink connectivity of a state vector `X` (Sections 2.2 and 2.3).
* `Papers.arxiv_2504_04499.BinaryStateNetwork.walkWeight`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.walkVec`: total arc weight and binary indicator
  vector of a walk or simple path.
* `Papers.arxiv_2504_04499.BinaryStateNetwork.IsFirstConnectedVec`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.IsForwardMinCut`: the first connected vector
  `X_FC` and forward minimum cut sets (Section 4.2).
* `Papers.arxiv_2504_04499.BinaryStateNetwork.IsMinWeightPath`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.IsEarliestPath`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.IsLatestPath`,
  `Papers.arxiv_2504_04499.BinaryStateNetwork.IsLexMinPath`: optimal path characterizations
  (Sections 5.1 and 5.5).
-/

public section

namespace Papers.arxiv_2504_04499

/-! ### Binary State Vectors, BAT Ordering, and Binary Weight Allocations -/

/-- A binary state vector `X = (x₁, ..., xₘ)` of length `m` (`main.tex:82`), where `false`
denotes a failed/excluded arc (`0`) and `true` denotes a functioning/included arc (`1`). -/
abbrev StateVec (m : ℕ) : Type := Fin m → Bool

/-- The Binary-Addition-Tree (BAT) strict order `X ≪ Y` (`main.tex:29, 107, 116`): there exists
an index `i : Fin m` such that `X i = false`, `Y i = true`, and `X j = Y j` for all `j > i`. -/
def batLt {m : ℕ} (X Y : StateVec m) : Prop :=
  ∃ i : Fin m, X i = false ∧ Y i = true ∧ ∀ j : Fin m, i < j → X j = Y j

/-- The forward (left-to-right) lexicographical strict order on `StateVec m`: there exists an
index `i : Fin m` such that `X i = false`, `Y i = true`, and `X j = Y j` for all `j < i`. -/
def lexLt {m : ℕ} (X Y : StateVec m) : Prop :=
  ∃ i : Fin m, X i = false ∧ Y i = true ∧ ∀ j : Fin m, j < i → X j = Y j

/-- Earliest-path binary weight `W(aᵢ) = 2^(i - 1)` for 0-based arc index `i : Fin m`
(`main.tex:260, 279`). -/
@[expose] def earliestArcWeight {m : ℕ} (i : Fin m) : ℕ := 2 ^ i.val

/-- Latest-path complementary binary weight `W(aᵢ) = 2^(m - i)` for 0-based arc index
`i : Fin m`, i.e., `2^(m - 1 - i.val)` (`main.tex:261, 306`). -/
@[expose] def latestArcWeight {m : ℕ} (i : Fin m) : ℕ := 2 ^ (m - 1 - i.val)

/-- Total weight `∑_{X(aᵢ) = 1} w(aᵢ)` of a binary state vector `X` under arc weight function
`w : Fin m → ℕ`. -/
def vecWeight {m : ℕ} (w : Fin m → ℕ) (X : StateVec m) : ℕ :=
  ∑ i : Fin m, if X i = true then w i else 0

/-- Binary integer value `∑_{i=1}^m X(aᵢ) 2^(i - 1)` of a state vector `X` under the earliest-path
weight allocation (`main.tex:348`). -/
abbrev earliestVecWeight {m : ℕ} (X : StateVec m) : ℕ :=
  vecWeight earliestArcWeight X

/-- Complementary binary integer value `∑_{i=1}^m X(aᵢ) 2^(m - i)` of a state vector `X` under the
latest-path weight allocation (`main.tex:306, 368`). -/
abbrev latestVecWeight {m : ℕ} (X : StateVec m) : ℕ :=
  vecWeight latestArcWeight X

/-- Characterization of `batLt` by its highest differing coordinate. -/
theorem batLt_iff {m : ℕ} {X Y : StateVec m} :
    batLt X Y ↔ ∃ i : Fin m, X i = false ∧ Y i = true ∧ ∀ j : Fin m, i < j → X j = Y j := by
  rfl

/-- Characterization of `lexLt` by its lowest differing coordinate. -/
theorem lexLt_iff {m : ℕ} {X Y : StateVec m} :
    lexLt X Y ↔ ∃ i : Fin m, X i = false ∧ Y i = true ∧ ∀ j : Fin m, j < i → X j = Y j := by
  rfl

/-- Explicit power-of-two formula for `earliestArcWeight`. -/
theorem earliestArcWeight_eq_two_pow {m : ℕ} (i : Fin m) :
    earliestArcWeight i = 2 ^ i.val := by
  rfl

/-- Explicit power-of-two formula for `latestArcWeight`. -/
theorem latestArcWeight_eq_two_pow {m : ℕ} (i : Fin m) :
    latestArcWeight i = 2 ^ (m - 1 - i.val) := by
  rfl

/-- Every earliest arc weight `2^i` is strictly positive (`main.tex:334`). -/
theorem earliestArcWeight_pos {m : ℕ} (i : Fin m) : 0 < earliestArcWeight i :=
  Nat.two_pow_pos i.val

/-- Every latest arc weight `2^(m - 1 - i)` is strictly positive (`main.tex:365`). -/
theorem latestArcWeight_pos {m : ℕ} (i : Fin m) : 0 < latestArcWeight i :=
  Nat.two_pow_pos (m - 1 - i.val)

/-- Reversing arc indices transforms `latestArcWeight` into `earliestArcWeight`. -/
theorem latestArcWeight_eq_earliestArcWeight_rev {m : ℕ} (i : Fin m) :
    latestArcWeight i = earliestArcWeight i.rev := by
  simp only [latestArcWeight, earliestArcWeight, Fin.val_rev]
  congr 1
  omega

/-- Evaluating `vecWeight` as a `Finset.univ` sum of selected arc weights. -/
theorem vecWeight_eq_sum {m : ℕ} (w : Fin m → ℕ) (X : StateVec m) :
    vecWeight w X = ∑ i : Fin m, if X i = true then w i else 0 := by
  rfl

/-- Evaluating `earliestVecWeight` as a `Finset.univ` sum. -/
theorem earliestVecWeight_eq_sum {m : ℕ} (X : StateVec m) :
    earliestVecWeight X = ∑ i : Fin m, if X i = true then earliestArcWeight i else 0 :=
  vecWeight_eq_sum earliestArcWeight X

/-- Evaluating `latestVecWeight` as a `Finset.univ` sum. -/
theorem latestVecWeight_eq_sum {m : ℕ} (X : StateVec m) :
    latestVecWeight X = ∑ i : Fin m, if X i = true then latestArcWeight i else 0 :=
  vecWeight_eq_sum latestArcWeight X

/-- The all-false (zero) vector has weight `0`. -/
@[simp] theorem vecWeight_false {m : ℕ} (w : Fin m → ℕ) :
    vecWeight w (fun _ ↦ false) = 0 := by
  simp [vecWeight]

/-- `vecWeight` is monotone with respect to pointwise inclusion of active arcs. -/
theorem vecWeight_mono {m : ℕ} {w : Fin m → ℕ} {X Y : StateVec m}
    (hXY : ∀ i : Fin m, X i = true → Y i = true) :
    vecWeight w X ≤ vecWeight w Y := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hX : X i = true
  · simp [hX, hXY i hX]
  · simp [hX]

/-- Single-arc indicator vector weight equals the arc's weight. -/
@[simp] theorem vecWeight_single {m : ℕ} (w : Fin m → ℕ) (i₀ : Fin m) :
    vecWeight w (fun i ↦ decide (i = i₀)) = w i₀ := by
  simp [vecWeight]

/-- Earliest weight of a single-arc indicator vector is `2^i₀`. -/
theorem earliestVecWeight_single {m : ℕ} (i₀ : Fin m) :
    earliestVecWeight (fun i ↦ decide (i = i₀)) = 2 ^ i₀.val :=
  vecWeight_single earliestArcWeight i₀

/-- Latest weight of a single-arc indicator vector is `2^(m - 1 - i₀)`. -/
theorem latestVecWeight_single {m : ℕ} (i₀ : Fin m) :
    latestVecWeight (fun i ↦ decide (i = i₀)) = 2 ^ (m - 1 - i₀.val) :=
  vecWeight_single latestArcWeight i₀

/-! ### Binary-State Networks and Subgraphs -/

/-- An undirected binary-state network `G(V, E)` (`main.tex:79-81, 98, 127-129`) modeled over
Mathlib's `SimpleGraph V` (automatically forbidding self-loops and parallel edges) together with a
bijective arc indexing `arc : Fin m ≃ graph.edgeSet` and distinguished source and sink vertices. -/
@[ext]
structure BinaryStateNetwork (V : Type*) (m : ℕ) where
  /-- Underlying undirected simple graph (no self-loops, no parallel arcs). -/
  graph : SimpleGraph V
  /-- Bijective enumeration `a₁, ..., aₘ` of the edge set of `graph`. -/
  arc : Fin m ≃ graph.edgeSet
  /-- Source node (node `1` in the paper). -/
  source : V
  /-- Sink / target node (node `n` in the paper). -/
  sink : V

namespace BinaryStateNetwork

variable {V : Type*} {m : ℕ}

/-- The arc index `i : Fin m` of an edge `s(u, v)` present in `N.graph`. -/
def arcIndex (N : BinaryStateNetwork V m) {u v : V} (h : N.graph.Adj u v) : Fin m :=
  N.arc.symm ⟨s(u, v), h⟩

/-- The `arcIndex` of an edge is symmetric in its endpoints. -/
theorem arcIndex_symm (N : BinaryStateNetwork V m) {u v : V} (h : N.graph.Adj u v) :
    N.arcIndex h.symm = N.arcIndex h := by
  simp [arcIndex, Sym2.eq_swap]

/-- Applying `N.arc` to `N.arcIndex h` recovers the edge `s(u, v)`. -/
@[simp] theorem arc_arcIndex (N : BinaryStateNetwork V m) {u v : V} (h : N.graph.Adj u v) :
    (N.arc (N.arcIndex h) : Sym2 V) = s(u, v) := by
  simp [arcIndex]

/-- Characterization of equality with `N.arcIndex h`. -/
theorem arcIndex_eq_iff (N : BinaryStateNetwork V m) {u v : V} (h : N.graph.Adj u v)
    (i : Fin m) :
    N.arcIndex h = i ↔ (N.arc i : Sym2 V) = s(u, v) := by
  constructor
  · intro hi
    rw [← hi, arc_arcIndex]
  · intro hi
    apply N.arc.injective
    exact Subtype.ext (by simpa [arcIndex] using hi.symm)

/-- The active-arc subgraph `G(X) = G(V, {a ∈ E | X(a) = 1})` associated with binary state vector
`X` (`main.tex:99`). -/
def subgraph (N : BinaryStateNetwork V m) (X : StateVec m) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ i : Fin m, X i = true ∧ (N.arc i : Sym2 V) = e}

/-- Adjacency in `N.subgraph X` holds iff `u` and `v` are adjacent in `N.graph` via an active arc
of `X`. -/
theorem subgraph_adj_iff (N : BinaryStateNetwork V m) (X : StateVec m) {u v : V} :
    (N.subgraph X).Adj u v ↔ ∃ h : N.graph.Adj u v, X (N.arcIndex h) = true := by
  rw [subgraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨i, hXi, hi⟩, _⟩
    have hadj : N.graph.Adj u v := by
      have hmem : (N.arc i : Sym2 V) ∈ N.graph.edgeSet := (N.arc i).property
      simpa [hi] using hmem
    refine ⟨hadj, ?_⟩
    have hidx : N.arcIndex hadj = i := (N.arcIndex_eq_iff hadj i).mpr hi
    simpa [hidx] using hXi
  · rintro ⟨h, hX⟩
    exact ⟨⟨N.arcIndex h, hX, N.arc_arcIndex h⟩, h.ne⟩

/-- Every active-arc subgraph `G(X)` is a subgraph of `N.graph`. -/
theorem subgraph_le (N : BinaryStateNetwork V m) (X : StateVec m) :
    N.subgraph X ≤ N.graph := by
  intro u v h
  exact ((N.subgraph_adj_iff X).mp h).1

/-- `G(X)` is monotone in the binary state vector `X`. -/
theorem subgraph_mono (N : BinaryStateNetwork V m) {X Y : StateVec m}
    (hXY : ∀ i : Fin m, X i = true → Y i = true) :
    N.subgraph X ≤ N.subgraph Y := by
  intro u v huv
  rcases (N.subgraph_adj_iff X).mp huv with ⟨h, hX⟩
  exact (N.subgraph_adj_iff Y).mpr ⟨h, hXY _ hX⟩

/-- Turning all arcs on yields the full network graph `N.graph`. -/
@[simp] theorem subgraph_allTrue (N : BinaryStateNetwork V m) :
    N.subgraph (fun _ ↦ true) = N.graph := by
  ext u v
  simp [subgraph_adj_iff]

/-- Turning all arcs off yields the empty graph `⊥`. -/
@[simp] theorem subgraph_allFalse (N : BinaryStateNetwork V m) :
    N.subgraph (fun _ ↦ false) = ⊥ := by
  ext u v
  simp [subgraph_adj_iff]

/-- A binary state vector `X` is connected iff `G(X)` contains at least one path from `N.source`
to `N.sink` (`main.tex:112-114`). -/
def IsConnectedVec (N : BinaryStateNetwork V m) (X : StateVec m) : Prop :=
  (N.subgraph X).Reachable N.source N.sink

/-- Characterization of `IsConnectedVec`. -/
theorem isConnectedVec_iff (N : BinaryStateNetwork V m) (X : StateVec m) :
    N.IsConnectedVec X ↔ (N.subgraph X).Reachable N.source N.sink := by
  rfl

/-- Connectivity of state vectors is monotone with respect to pointwise arc inclusion. -/
theorem IsConnectedVec.mono {N : BinaryStateNetwork V m} {X Y : StateVec m}
    (hX : N.IsConnectedVec X) (hXY : ∀ i : Fin m, X i = true → Y i = true) :
    N.IsConnectedVec Y :=
  SimpleGraph.Reachable.mono (N.subgraph_mono hXY) hX

/-- The all-true vector is connected iff `N.source` and `N.sink` are reachable in `N.graph`. -/
theorem isConnectedVec_allTrue_iff (N : BinaryStateNetwork V m) :
    N.IsConnectedVec (fun _ ↦ true) ↔ N.graph.Reachable N.source N.sink := by
  simp [IsConnectedVec]

/-- The all-false vector is disconnected whenever `N.source ≠ N.sink`. -/
theorem not_isConnectedVec_allFalse (N : BinaryStateNetwork V m) (hne : N.source ≠ N.sink) :
    ¬ N.IsConnectedVec (fun _ ↦ false) := by
  intro ⟨w⟩
  rw [subgraph_allFalse] at w
  exact hne (SimpleGraph.Walk.nil_of_bot w).eq

/-! ### Walk Weights and Indicator Vectors -/

/-- Total weight `∑_{a ∈ P} w(a)` of a walk `p` in `N.graph` under arc weights `w : Fin m → ℕ`
(`main.tex:25, 250`). -/
def walkWeight (N : BinaryStateNetwork V m) (w : Fin m → ℕ) :
    ∀ {u v : V}, N.graph.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons h q => w (N.arcIndex h) + N.walkWeight w q

/-- The empty walk has weight `0`. -/
@[simp] theorem walkWeight_nil (N : BinaryStateNetwork V m) (w : Fin m → ℕ) (u : V) :
    N.walkWeight w (.nil : N.graph.Walk u u) = 0 := by
  rfl

/-- Weight of a `cons` walk adds the leading arc weight to the tail weight. -/
@[simp] theorem walkWeight_cons (N : BinaryStateNetwork V m) (w : Fin m → ℕ) {u v z : V}
    (h : N.graph.Adj u v) (q : N.graph.Walk v z) :
    N.walkWeight w (.cons h q) = w (N.arcIndex h) + N.walkWeight w q := by
  rfl

/-- Weight is additive along walk concatenation. -/
@[simp] theorem walkWeight_append (N : BinaryStateNetwork V m) (w : Fin m → ℕ) {u v z : V}
    (p : N.graph.Walk u v) (q : N.graph.Walk v z) :
    N.walkWeight w (p.append q) = N.walkWeight w p + N.walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Nat.add_assoc]

/-- Binary arc-indicator vector `X_P` of a walk `p`: entry `i` is `true` iff arc `aᵢ` is traversed
by `p` (`main.tex:252, 337`). Computable for arbitrary vertex types `V`. -/
def walkVec (N : BinaryStateNetwork V m) :
    ∀ {u v : V}, N.graph.Walk u v → StateVec m
  | _, _, .nil => fun _ ↦ false
  | _, _, .cons h q =>
      let idx := N.arcIndex h
      fun i ↦ (i == idx) || N.walkVec q i

/-- The empty walk has the all-false indicator vector. -/
@[simp] theorem walkVec_nil (N : BinaryStateNetwork V m) (u : V) (i : Fin m) :
    N.walkVec (.nil : N.graph.Walk u u) i = false := by
  rfl

/-- Indicator vector of a `cons` walk sets the leading arc bit to `true`. -/
@[simp] theorem walkVec_cons (N : BinaryStateNetwork V m) {u v z : V}
    (h : N.graph.Adj u v) (q : N.graph.Walk v z) (i : Fin m) :
    N.walkVec (.cons h q) i = ((i == N.arcIndex h) || N.walkVec q i) := by
  rfl

/-- Arc `i` is active in `N.walkVec p` iff the corresponding edge `N.arc i` lies in `p.edges`. -/
theorem walkVec_eq_true_iff (N : BinaryStateNetwork V m) {u v : V}
    (p : N.graph.Walk u v) (i : Fin m) :
    N.walkVec p i = true ↔ (N.arc i : Sym2 V) ∈ p.edges := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [walkVec_cons, Bool.or_eq_true, beq_iff_eq, SimpleGraph.Walk.edges_cons,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | hmem)
      · exact Or.inl (N.arc_arcIndex h)
      · exact Or.inr hmem
    · rintro (heq | hmem)
      · exact Or.inl ((N.arcIndex_eq_iff h i).mpr heq).symm
      · exact Or.inr hmem

/-- Every walk `p` in `N.graph` lifts to a walk in the active-arc subgraph `G(X_p)`. -/
def liftWalkToSubgraph (N : BinaryStateNetwork V m) {u v : V} (p : N.graph.Walk u v) :
    (N.subgraph (N.walkVec p)).Walk u v :=
  p.transfer (N.subgraph (N.walkVec p)) fun e he ↦ by
    obtain ⟨a, b⟩ := e
    have hadj : N.graph.Adj a b := p.adj_of_mem_edges he
    exact (N.subgraph_adj_iff (N.walkVec p)).mpr
      ⟨hadj, (N.walkVec_eq_true_iff p (N.arcIndex hadj)).mpr (by simpa using he)⟩

/-- The indicator vector of any source-to-sink walk is a connected state vector. -/
theorem isConnectedVec_walkVec (N : BinaryStateNetwork V m) (p : N.graph.Walk N.source N.sink) :
    N.IsConnectedVec (N.walkVec p) :=
  ⟨N.liftWalkToSubgraph p⟩

/-! ### First Connected Vector, Forward Minimum Cuts, and Optimal Path Predicates -/

/-- The first connected vector `X_FC` (`main.tex:214`): a connected state vector such that every
strictly earlier vector in BAT order `≪` is disconnected. -/
def IsFirstConnectedVec (N : BinaryStateNetwork V m) (X : StateVec m) : Prop :=
  N.IsConnectedVec X ∧ ∀ Y : StateVec m, batLt Y X → ¬ N.IsConnectedVec Y

/-- Subvector `X(1:k)` in which the first `k` arcs follow `X` and all remaining arcs `j ≥ k` are
assumed functioning (`true`) (`main.tex:218`). -/
def prefixVec {m : ℕ} (X : StateVec m) (k : ℕ) : StateVec m :=
  fun i ↦ if i.val < k then X i else true

/-- A forward minimum cut at index `k` (`main.tex:218`): `G(X(1:k+1))` is disconnected while
`G(X(1:k))` is connected (using 0-based `k : Fin m` for 1-based position `k + 1`). -/
def IsForwardMinCut (N : BinaryStateNetwork V m) (X : StateVec m) (k : Fin m) : Prop :=
  ¬ N.IsConnectedVec (prefixVec X (k.val + 1)) ∧ N.IsConnectedVec (prefixVec X k.val)

/-- A simple `source`-`sink` path `p` is a minimum-weight path under `w` if its weight is `≤` the
weight of every `source`-`sink` walk in `N.graph` (`main.tex:25, 250, 334`). -/
def IsMinWeightPath (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    (p : N.graph.Path N.source N.sink) : Prop :=
  ∀ q : N.graph.Walk N.source N.sink, N.walkWeight w p.1 ≤ N.walkWeight w q

/-- A simple `source`-`sink` path `p` is the earliest path in BAT ordering (`main.tex:252, 336`)
if its indicator vector strictly precedes every other simple `source`-`sink` path under `≪`. -/
def IsEarliestPath (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) : Prop :=
  ∀ q : N.graph.Path N.source N.sink, q ≠ p → batLt (N.walkVec p.1) (N.walkVec q.1)

/-- A simple `source`-`sink` path `p` is the latest path in BAT ordering (`main.tex:254, 367`)
if every other simple `source`-`sink` path strictly precedes `p` under `≪`. -/
def IsLatestPath (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) : Prop :=
  ∀ q : N.graph.Path N.source N.sink, q ≠ p → batLt (N.walkVec q.1) (N.walkVec p.1)

/-- A simple `source`-`sink` path `p` is left-to-right lexicographically minimal if its indicator
vector strictly precedes every other simple `source`-`sink` path under `lexLt`. -/
def IsLexMinPath (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) : Prop :=
  ∀ q : N.graph.Path N.source N.sink, q ≠ p → lexLt (N.walkVec p.1) (N.walkVec q.1)

/-- On coordinates strictly below `k`, `prefixVec X k` agrees with `X`. -/
theorem prefixVec_of_lt {m : ℕ} (X : StateVec m) {k : ℕ} {i : Fin m} (hi : i.val < k) :
    prefixVec X k i = X i := by
  simp [prefixVec, hi]

/-- On coordinates `≥ k`, `prefixVec X k` is functioning (`true`). -/
theorem prefixVec_of_ge {m : ℕ} (X : StateVec m) {k : ℕ} {i : Fin m} (hi : k ≤ i.val) :
    prefixVec X k i = true := by
  simp [prefixVec, Nat.not_lt.mpr hi]

/-- Setting `k = 0` in `prefixVec` yields the all-functioning vector. -/
@[simp] theorem prefixVec_zero {m : ℕ} (X : StateVec m) :
    prefixVec X 0 = fun _ ↦ true := by
  funext i
  simp [prefixVec]

/-- Characterization of `IsFirstConnectedVec`. -/
theorem isFirstConnectedVec_iff (N : BinaryStateNetwork V m) (X : StateVec m) :
    N.IsFirstConnectedVec X ↔
      N.IsConnectedVec X ∧ ∀ Y : StateVec m, batLt Y X → ¬ N.IsConnectedVec Y := by
  rfl

/-- Characterization of `IsForwardMinCut`. -/
theorem isForwardMinCut_iff (N : BinaryStateNetwork V m) (X : StateVec m) (k : Fin m) :
    N.IsForwardMinCut X k ↔
      ¬ N.IsConnectedVec (prefixVec X (k.val + 1)) ∧ N.IsConnectedVec (prefixVec X k.val) := by
  rfl

/-- Characterization of `IsMinWeightPath`. -/
theorem isMinWeightPath_iff (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    (p : N.graph.Path N.source N.sink) :
    N.IsMinWeightPath w p ↔
      ∀ q : N.graph.Walk N.source N.sink, N.walkWeight w p.1 ≤ N.walkWeight w q := by
  rfl

/-- Characterization of `IsEarliestPath`. -/
theorem isEarliestPath_iff (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) :
    N.IsEarliestPath p ↔
      ∀ q : N.graph.Path N.source N.sink, q ≠ p → batLt (N.walkVec p.1) (N.walkVec q.1) := by
  rfl

/-- Characterization of `IsLatestPath`. -/
theorem isLatestPath_iff (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) :
    N.IsLatestPath p ↔
      ∀ q : N.graph.Path N.source N.sink, q ≠ p → batLt (N.walkVec q.1) (N.walkVec p.1) := by
  rfl

/-- Characterization of `IsLexMinPath`. -/
theorem isLexMinPath_iff (N : BinaryStateNetwork V m) (p : N.graph.Path N.source N.sink) :
    N.IsLexMinPath p ↔
      ∀ q : N.graph.Path N.source N.sink, q ≠ p → lexLt (N.walkVec p.1) (N.walkVec q.1) := by
  rfl

/-- Reversing the arc enumeration `a₁, ..., aₘ` of `N` to `aₘ, ..., a₁`. -/
@[expose] def reverseArcs (N : BinaryStateNetwork V m) : BinaryStateNetwork V m where
  graph := N.graph
  arc := Fin.revPerm.trans N.arc
  source := N.source
  sink := N.sink

/-- The underlying graph of `N.reverseArcs` is `N.graph`. -/
@[simp] theorem reverseArcs_graph (N : BinaryStateNetwork V m) :
    N.reverseArcs.graph = N.graph := by
  rfl

/-- The source of `N.reverseArcs` is `N.source`. -/
@[simp] theorem reverseArcs_source (N : BinaryStateNetwork V m) :
    N.reverseArcs.source = N.source := by
  rfl

/-- The sink of `N.reverseArcs` is `N.sink`. -/
@[simp] theorem reverseArcs_sink (N : BinaryStateNetwork V m) :
    N.reverseArcs.sink = N.sink := by
  rfl

/-- Arc `i` of `N.reverseArcs` is arc `i.rev` of `N`. -/
@[simp] theorem reverseArcs_arc (N : BinaryStateNetwork V m) (i : Fin m) :
    N.reverseArcs.arc i = N.arc i.rev := by
  rfl

/-- The arc index in `N.reverseArcs` is the reversed arc index in `N`. -/
@[simp] theorem reverseArcs_arcIndex (N : BinaryStateNetwork V m) {u v : V}
    (h : N.graph.Adj u v) :
    N.reverseArcs.arcIndex h = (N.arcIndex h).rev := by
  apply (N.reverseArcs.arcIndex_eq_iff h (N.arcIndex h).rev).mpr
  simp

/-- The latest-path walk weight on `N` equals the earliest-path walk weight on `N.reverseArcs`. -/
theorem walkWeight_latest_eq_reverseArcs_earliest (N : BinaryStateNetwork V m) {u v : V}
    (p : N.graph.Walk u v) :
    N.walkWeight latestArcWeight p = N.reverseArcs.walkWeight earliestArcWeight p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    change latestArcWeight (N.arcIndex h) + N.walkWeight latestArcWeight q =
      earliestArcWeight (N.reverseArcs.arcIndex h) + N.reverseArcs.walkWeight earliestArcWeight q
    rw [reverseArcs_arcIndex, latestArcWeight_eq_earliestArcWeight_rev, ih]

/-- The indicator vector of `p` in `N.reverseArcs` is the coordinate reversal of `N.walkVec p`. -/
theorem walkVec_reverseArcs (N : BinaryStateNetwork V m) {u v : V}
    (p : N.graph.Walk u v) (i : Fin m) :
    N.reverseArcs.walkVec p i = N.walkVec p i.rev := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    change ((i == N.reverseArcs.arcIndex h) || N.reverseArcs.walkVec q i) =
      ((i.rev == N.arcIndex h) || N.walkVec q i.rev)
    rw [reverseArcs_arcIndex, ih]
    have hbeq : (i == (N.arcIndex h).rev) = (i.rev == N.arcIndex h) := by
      by_cases hi : i = (N.arcIndex h).rev
      · subst hi; simp
      · have hi' : i.rev ≠ N.arcIndex h := fun h' ↦ hi (by simpa using congrArg Fin.rev h')
        simp [hi, hi']
    rw [hbeq]

end BinaryStateNetwork

end Papers.arxiv_2504_04499
