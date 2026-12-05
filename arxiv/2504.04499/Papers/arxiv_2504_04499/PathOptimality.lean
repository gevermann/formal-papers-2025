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

public import Papers.arxiv_2504_04499.Defs
import Papers.arxiv_2504_04499.BatOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sublists

/-!
# Path Optimality, First Connected Vector, Theorems 1–3, and Corollary 1 (Earliest Part)

This module formalizes the graph-theoretic core of `arXiv:2504.04499` (Sections 4.2, 5.1, 5.2,
and 5.5):

* Walk weights under positive arc weights achieve their minimum strictly on simple paths, and
  coincide with `vecWeight` on trails and simple paths.
* A simple `source`-`sink` path is uniquely determined by its binary arc indicator vector, so
  both `earliestArcWeight` and `latestArcWeight` assign unique total weights to distinct simple
  paths (Section 5.2).
* **Theorem 1** (`main.tex:333`) & **Theorem 2** (`main.tex:336`): minimizing earliest weights
  `2^(i - 1)` uniquely yields the BAT-earliest simple `source`-`sink` path, whose indicator
  vector is the unique first connected vector `X_FC` (Section 4.2), guaranteeing that every state
  vector strictly earlier in BAT order `≪` is disconnected (Region 1).
* **Theorem 3** (`main.tex:364`): minimizing latest weights `2^(m - i)` yields a unique valid
  simple `source`-`sink` path, characterized precisely as the left-to-right lexicographically
  minimal path (equivalently, the BAT-earliest path on reversed arc indices) rather than the
  BAT-latest path (Theorem 4 is refuted in `Counterexamples.lean`).
* **True BAT-latest simple path & Region 3**: every connected network admits a unique BAT-latest
  simple path `P_lat`, after which no vector is a simple path.
* **Corollary 1 (earliest-path part)** (`main.tex:370-377`): for any two simple paths (in
  particular of equal arc count or equal traditional distance), BAT precedence coincides with
  strictly smaller earliest binary weight.

## Main results

* `Papers.arxiv_2504_04499.BinaryStateNetwork.theorem1_earliest_path_exists`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.theorem2_earliest_path_is_bat_earliest`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.isFirstConnectedVec_walkVec_of_isEarliestPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.not_isConnectedVec_of_batLt_earliestPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.theorem3_latest_path_exists`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.isMinWeightPath_latest_iff_isLexMinPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.exists_unique_isLatestPath`
* `Papers.arxiv_2504_04499.BinaryStateNetwork.corollary1_earliest_iff`
-/

public section

namespace Papers.arxiv_2504_04499

namespace BinaryStateNetwork

variable {V : Type*} {m : ℕ}

/-! ### Walk Weights, Sublists, and Simple Path Uniqueness -/

/-- Auxiliary edge weight on `Sym2 V`, returning `w (arc.symm ⟨e, h⟩)` for `e ∈ N.graph.edgeSet`
and `0` otherwise. -/
private noncomputable def edgeWeight (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    (e : Sym2 V) : ℕ :=
  let _ := Classical.propDecidable (e ∈ N.graph.edgeSet)
  if h : e ∈ N.graph.edgeSet then w (N.arc.symm ⟨e, h⟩) else 0

private theorem edgeWeight_arc (N : BinaryStateNetwork V m) (w : Fin m → ℕ) (i : Fin m) :
    edgeWeight N w (N.arc i : Sym2 V) = w i := by
  have hmem : (N.arc i : Sym2 V) ∈ N.graph.edgeSet := (N.arc i).property
  simp only [edgeWeight, hmem, ↓reduceDIte]
  congr 1
  exact N.arc.symm_apply_apply i

private theorem edgeWeight_adj (N : BinaryStateNetwork V m) (w : Fin m → ℕ) {u v : V}
    (h : N.graph.Adj u v) :
    edgeWeight N w s(u, v) = w (N.arcIndex h) := by
  rw [← N.arc_arcIndex h, edgeWeight_arc]

private theorem walkWeight_eq_sum_edges (N : BinaryStateNetwork V m) (w : Fin m → ℕ) {u v : V}
    (p : N.graph.Walk u v) :
    N.walkWeight w p = (p.edges.map (edgeWeight N w)).sum := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [walkWeight_cons, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      edgeWeight_adj, ih]

private theorem list_sum_le_of_sublist {α : Type*} (f : α → ℕ) {l₁ l₂ : List α}
    (hsub : List.Sublist l₁ l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_sum_lt_of_sublist_length_lt {α : Type*} {f : α → ℕ} {l₁ l₂ : List α}
    (hsub : List.Sublist l₁ l₂) (hlen : l₁.length < l₂.length) (hpos : ∀ a ∈ l₂, 0 < f a) :
    (l₁.map f).sum < (l₂.map f).sum := by
  induction hsub with
  | slnil => simp at hlen
  | cons a hsub' _ =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 < f a := hpos a List.mem_cons_self
    have hle := list_sum_le_of_sublist f hsub'
    omega
  | cons_cons a _ ih =>
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen
    simp only [List.map_cons, List.sum_cons]
    have hlt := ih hlen fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)
    omega

/-- Bypassing cycles to obtain a simple path `p.toPath` never increases walk weight. -/
theorem walkWeight_toPath_le [DecidableEq V] (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    {u v : V} (p : N.graph.Walk u v) :
    N.walkWeight w p.toPath.1 ≤ N.walkWeight w p := by
  rw [walkWeight_eq_sum_edges, walkWeight_eq_sum_edges]
  exact list_sum_le_of_sublist (edgeWeight N w) p.edges_bypass_sublist_edges

/-- Under strictly positive arc weights, any non-simple walk has strictly larger weight than its
simple subpath `p.toPath`. -/
theorem walkWeight_toPath_lt_of_not_isPath [DecidableEq V] (N : BinaryStateNetwork V m)
    {w : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i) {u v : V} {p : N.graph.Walk u v}
    (hnp : ¬ p.IsPath) :
    N.walkWeight w p.toPath.1 < N.walkWeight w p := by
  rw [walkWeight_eq_sum_edges, walkWeight_eq_sum_edges]
  have hsub : List.Sublist p.bypass.edges p.edges := p.edges_bypass_sublist_edges
  have hlen_lt : p.bypass.length < p.length :=
    Nat.lt_of_not_ge fun h ↦
      hnp (p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp h))
  have hedges_lt : p.bypass.edges.length < p.edges.length := by
    simp only [SimpleGraph.Walk.length_edges]
    exact hlen_lt
  refine list_sum_lt_of_sublist_length_lt hsub hedges_lt fun e he ↦ ?_
  have hmem : e ∈ N.graph.edgeSet := p.edges_subset_edgeSet he
  simp only [edgeWeight, hmem, ↓reduceDIte]
  exact hw _

/-- Under strictly positive arc weights, every minimum-weight walk from `source` to `sink` is a
simple path (`main.tex:334, 365`). -/
theorem isPath_of_isMinWeightWalk (N : BinaryStateNetwork V m) {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) {p : N.graph.Walk N.source N.sink}
    (hmin : ∀ q : N.graph.Walk N.source N.sink, N.walkWeight w p ≤ N.walkWeight w q) :
    p.IsPath := by
  classical
  by_contra hnp
  have hlt := N.walkWeight_toPath_lt_of_not_isPath hw hnp
  have hle := hmin p.toPath.1
  omega

/-- For any trail (no repeated edges), `walkWeight` equals `vecWeight` of its indicator vector
(`main.tex:348`). -/
theorem walkWeight_eq_vecWeight_of_isTrail (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    {u v : V} {p : N.graph.Walk u v} (ht : p.IsTrail) :
    N.walkWeight w p = vecWeight w (N.walkVec p) := by
  classical
  rw [walkWeight_eq_sum_edges, vecWeight_eq_sum]
  have hlist : (p.edges.map (edgeWeight N w)).sum = ∑ e ∈ p.edges.toFinset, edgeWeight N w e := by
    rw [List.sum_toFinset _ ht.edges_nodup]
  rw [hlist]
  have hfilter :
      (∑ i : Fin m, if N.walkVec p i = true then w i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ N.walkVec p i = true), w i := by
    rw [Finset.sum_filter]
  rw [hfilter]
  refine (Finset.sum_bij (fun i _ ↦ (N.arc i : Sym2 V)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact List.mem_toFinset.mpr ((N.walkVec_eq_true_iff p i).mp hi)
  · intro i₁ _ i₂ _ h
    exact N.arc.injective (Subtype.ext h)
  · intro e he
    have he' : e ∈ p.edges := List.mem_toFinset.mp he
    have hmem : e ∈ N.graph.edgeSet := p.edges_subset_edgeSet he'
    let i : Fin m := N.arc.symm ⟨e, hmem⟩
    have hi_arc : (N.arc i : Sym2 V) = e := by
      simp [i]
    refine ⟨i, ?_, hi_arc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (N.walkVec_eq_true_iff p i).mpr (hi_arc.symm ▸ he')
  · intro i _
    exact (edgeWeight_arc N w i).symm

/-- For every simple path, `walkWeight` equals `vecWeight` of its indicator vector
(`main.tex:348`). -/
theorem walkWeight_eq_vecWeight_of_isPath (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    {u v : V} (p : N.graph.Path u v) :
    N.walkWeight w p.1 = vecWeight w (N.walkVec p.1) :=
  N.walkWeight_eq_vecWeight_of_isTrail w p.2.isTrail

/-- For every simple path, its earliest walk weight equals `earliestVecWeight (N.walkVec p)`. -/
theorem walkWeight_earliest_eq_earliestVecWeight (N : BinaryStateNetwork V m) {u v : V}
    (p : N.graph.Path u v) :
    N.walkWeight earliestArcWeight p.1 = earliestVecWeight (N.walkVec p.1) :=
  N.walkWeight_eq_vecWeight_of_isPath earliestArcWeight p

/-- For every simple path, its latest walk weight equals `latestVecWeight (N.walkVec p)`. -/
theorem walkWeight_latest_eq_latestVecWeight (N : BinaryStateNetwork V m) {u v : V}
    (p : N.graph.Path u v) :
    N.walkWeight latestArcWeight p.1 = latestVecWeight (N.walkVec p.1) :=
  N.walkWeight_eq_vecWeight_of_isPath latestArcWeight p

/-- Auxiliary induction: two simple walks with the same endpoints and the same edge membership are
equal. -/
private theorem walk_eq_of_isPath_of_mem_edges_iff {G : SimpleGraph V} :
    ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath →
      (∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ q.edges) → p = q
  | _, _, .nil, .nil, _, _, _ => rfl
  | u, _, .nil, .cons h' q', _, _, heq => by
    have hmem : s(u, _) ∈ (SimpleGraph.Walk.cons h' q').edges := List.mem_cons_self
    have := (heq _).mpr hmem
    simp at this
  | u, _, .cons h p', .nil, _, _, heq => by
    have hmem : s(u, _) ∈ (SimpleGraph.Walk.cons h p').edges := List.mem_cons_self
    have := (heq _).mp hmem
    simp at this
  | u, _, .cons (v := w₁) h₁ p', .cons (v := w₂) h₂ q', hp, hq, heq => by
    have hu_not_p' : u ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hu_not_q' : u ∉ q'.support := by
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hmem_p : s(u, w₂) ∈ (SimpleGraph.Walk.cons h₁ p').edges :=
      (heq s(u, w₂)).mpr List.mem_cons_self
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_p
    have hw_eq : w₂ = w₁ := by
      rcases hmem_p with hs | hmem_tail
      · have hmem_sym : w₂ ∈ s(u, w₁) := by
          rw [← hs]
          exact Sym2.mem_mk_right u w₂
        rcases Sym2.mem_iff.mp hmem_sym with hwu | hww
        · exact absurd hwu.symm h₂.ne
        · exact hww
      · exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hmem_tail) hu_not_p'
    subst hw_eq
    have hp'_path : p'.IsPath := hp.of_cons
    have hq'_path : q'.IsPath := hq.of_cons
    have hnotin_p' : s(u, w₂) ∉ p'.edges :=
      fun hm ↦ hu_not_p' (SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hm)
    have hnotin_q' : s(u, w₂) ∉ q'.edges :=
      fun hm ↦ hu_not_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges q' hm)
    have heq' : ∀ e : Sym2 V, e ∈ p'.edges ↔ e ∈ q'.edges := by
      intro e
      by_cases hes : e = s(u, w₂)
      · subst hes
        exact ⟨fun hm ↦ absurd hm hnotin_p', fun hm ↦ absurd hm hnotin_q'⟩
      · have h := heq e
        simpa [SimpleGraph.Walk.edges_cons, hes] using h
    have hpq' : p' = q' := walk_eq_of_isPath_of_mem_edges_iff p' q' hp'_path hq'_path heq'
    subst hpq'
    rfl

/-- Distinct simple `u`-`v` paths in a simple binary-state network have distinct binary arc
indicator vectors. -/
theorem walkVec_path_injective (N : BinaryStateNetwork V m) (u v : V) :
    Function.Injective (fun p : N.graph.Path u v ↦ N.walkVec p.1) := by
  intro p q hvec
  dsimp only at hvec
  apply Subtype.ext
  refine walk_eq_of_isPath_of_mem_edges_iff p.1 q.1 p.2 q.2 fun e ↦ ?_
  by_cases hmem : e ∈ N.graph.edgeSet
  · let i : Fin m := N.arc.symm ⟨e, hmem⟩
    have hi : (N.arc i : Sym2 V) = e := by simp [i]
    rw [← hi, ← N.walkVec_eq_true_iff p.1 i, ← N.walkVec_eq_true_iff q.1 i, hvec]
  · exact ⟨fun h ↦ absurd (p.1.edges_subset_edgeSet h) hmem,
      fun h ↦ absurd (q.1.edges_subset_edgeSet h) hmem⟩

/-- Distinct simple paths have distinct total earliest weights (Section 5.2, `main.tex:263`). -/
theorem earliestWeight_path_injective (N : BinaryStateNetwork V m) (u v : V) :
    Function.Injective (fun p : N.graph.Path u v ↦ N.walkWeight earliestArcWeight p.1) := by
  intro p q h
  dsimp only at h
  rw [N.walkWeight_eq_vecWeight_of_isPath earliestArcWeight p,
    N.walkWeight_eq_vecWeight_of_isPath earliestArcWeight q] at h
  exact N.walkVec_path_injective u v (earliestVecWeight_injective h)

/-- Distinct simple paths have distinct total latest weights (Section 5.2, `main.tex:263`). -/
theorem latestWeight_path_injective (N : BinaryStateNetwork V m) (u v : V) :
    Function.Injective (fun p : N.graph.Path u v ↦ N.walkWeight latestArcWeight p.1) := by
  intro p q h
  dsimp only at h
  rw [N.walkWeight_eq_vecWeight_of_isPath latestArcWeight p,
    N.walkWeight_eq_vecWeight_of_isPath latestArcWeight q] at h
  exact N.walkVec_path_injective u v (latestVecWeight_injective h)

/-! ### Existence and Uniqueness of Minimum-Weight Paths -/

/-- Whenever `source` and `sink` are connected in `N.graph`, a minimum-weight simple path exists
for any nonnegative weight function `w : Fin m → ℕ`. -/
theorem exists_isMinWeightPath (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃ p : N.graph.Path N.source N.sink, N.IsMinWeightPath w p := by
  classical
  have hex : ∃ k : ℕ, ∃ q : N.graph.Walk N.source N.sink, N.walkWeight w q = k := by
    rcases hreach with ⟨q⟩
    exact ⟨N.walkWeight w q, q, rfl⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨q₀, hq₀⟩ := Nat.find_spec hex
  refine ⟨q₀.toPath, (N.isMinWeightPath_iff w q₀.toPath).mpr fun q ↦ ?_⟩
  have hle₁ : N.walkWeight w q₀.toPath.1 ≤ N.walkWeight w q₀ := N.walkWeight_toPath_le w q₀
  have hle₂ : k₀ ≤ N.walkWeight w q := Nat.find_min' hex ⟨q, rfl⟩
  omega

/-- Whenever `w` assigns distinct weights to distinct simple `source`-`sink` paths, the
minimum-weight simple path is unique. -/
theorem exists_unique_isMinWeightPath_of_inj (N : BinaryStateNetwork V m) (w : Fin m → ℕ)
    (hreach : N.graph.Reachable N.source N.sink)
    (hinj : Function.Injective (fun p : N.graph.Path N.source N.sink ↦ N.walkWeight w p.1)) :
    ∃! p : N.graph.Path N.source N.sink, N.IsMinWeightPath w p := by
  obtain ⟨p, hp⟩ := N.exists_isMinWeightPath w hreach
  refine ⟨p, hp, fun q hq ↦ hinj (le_antisymm
    ((N.isMinWeightPath_iff w q).mp hq p.1) ((N.isMinWeightPath_iff w p).mp hp q.1))⟩

/-! ### Theorem 1 and Theorem 2 (Section 5.5.1) -/

/-- **Theorem 1** (`main.tex:333`): Under earliest binary weight allocation `W(aᵢ) = 2^(i - 1)`,
whenever `source` and `sink` are connected in `N.graph`, there exists a unique minimum-weight
simple path from `source` to `sink`. -/
theorem theorem1_earliest_path_exists (N : BinaryStateNetwork V m)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃! p : N.graph.Path N.source N.sink, N.IsMinWeightPath earliestArcWeight p :=
  N.exists_unique_isMinWeightPath_of_inj earliestArcWeight hreach
    (N.earliestWeight_path_injective N.source N.sink)

/-- **Theorem 1** under Assumption 2 (`N.graph.Connected`, `main.tex:128, 333`). -/
theorem theorem1_earliest_path_exists_of_connected (N : BinaryStateNetwork V m)
    (hconn : N.graph.Connected) :
    ∃! p : N.graph.Path N.source N.sink, N.IsMinWeightPath earliestArcWeight p :=
  N.theorem1_earliest_path_exists (hconn N.source N.sink)

/-- **Theorem 2 (biconditional)** (`main.tex:336`): A simple `source`-`sink` path minimizes
earliest binary weight `2^(i - 1)` iff it is the earliest simple path in the BAT ordering `≪`. -/
theorem isMinWeightPath_earliest_iff_isEarliestPath (N : BinaryStateNetwork V m)
    (p : N.graph.Path N.source N.sink) :
    N.IsMinWeightPath earliestArcWeight p ↔ N.IsEarliestPath p := by
  classical
  rw [N.isMinWeightPath_iff, N.isEarliestPath_iff]
  constructor
  · intro hmin q hne
    rw [batLt_iff_earliestVecWeight_lt,
      ← N.walkWeight_earliest_eq_earliestVecWeight p,
      ← N.walkWeight_earliest_eq_earliestVecWeight q]
    have hle : N.walkWeight earliestArcWeight p.1 ≤ N.walkWeight earliestArcWeight q.1 := hmin q.1
    have hneW : N.walkWeight earliestArcWeight p.1 ≠ N.walkWeight earliestArcWeight q.1 :=
      fun h ↦ hne (N.earliestWeight_path_injective N.source N.sink h).symm
    exact lt_of_le_of_ne hle hneW
  · intro hearl q
    have hle_toPath :
        N.walkWeight earliestArcWeight q.toPath.1 ≤ N.walkWeight earliestArcWeight q :=
      N.walkWeight_toPath_le earliestArcWeight q
    by_cases hqp : q.toPath = p
    · rw [hqp] at hle_toPath
      exact hle_toPath
    · have hlt := batLt_iff_earliestVecWeight_lt.mp (hearl q.toPath hqp)
      rw [← N.walkWeight_earliest_eq_earliestVecWeight p,
        ← N.walkWeight_earliest_eq_earliestVecWeight q.toPath] at hlt
      omega

/-- **Theorem 2** (`main.tex:336`): Any simple `source`-`sink` path minimizing earliest binary
weights `2^(i - 1)` is the earliest path in the BAT ordering `≪`. -/
theorem theorem2_earliest_path_is_bat_earliest (N : BinaryStateNetwork V m)
    {p : N.graph.Path N.source N.sink} (hmin : N.IsMinWeightPath earliestArcWeight p) :
    N.IsEarliestPath p :=
  (N.isMinWeightPath_earliest_iff_isEarliestPath p).mp hmin

/-- Existence and uniqueness of the BAT-earliest simple `source`-`sink` path whenever `source`
and `sink` are connected. -/
theorem exists_unique_isEarliestPath (N : BinaryStateNetwork V m)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃! p : N.graph.Path N.source N.sink, N.IsEarliestPath p := by
  obtain ⟨p, hp, huniq⟩ := N.theorem1_earliest_path_exists hreach
  exact ⟨p, (N.isMinWeightPath_earliest_iff_isEarliestPath p).mp hp,
    fun q hq ↦ huniq q ((N.isMinWeightPath_earliest_iff_isEarliestPath q).mpr hq)⟩

/-! ### First Connected Vector `X_FC`, Region 1, and Forward Minimum Cuts (Section 4.2) -/

/-- Any walk in the subgraph `G(X)` transfers to a walk in `N.graph` whose active arcs are a
subset of the active arcs of `X`. -/
theorem exists_walk_in_graph_of_subgraph (N : BinaryStateNetwork V m) {X : StateVec m} {u v : V}
    (w : (N.subgraph X).Walk u v) :
    ∃ p : N.graph.Path u v, ∀ i : Fin m, N.walkVec p.1 i = true → X i = true := by
  classical
  let wG : N.graph.Walk u v := w.mapLe (N.subgraph_le X)
  refine ⟨wG.toPath, fun i hi ↦ ?_⟩
  have hmem_toPath : (N.arc i : Sym2 V) ∈ wG.toPath.1.edges :=
    (N.walkVec_eq_true_iff wG.toPath.1 i).mp hi
  have hmem_wG : (N.arc i : Sym2 V) ∈ wG.edges :=
    SimpleGraph.Walk.edges_toPath_subset_edges wG hmem_toPath
  have hmem_w : (N.arc i : Sym2 V) ∈ w.edges := by
    simpa [wG] using hmem_wG
  rcases h : (N.arc i : Sym2 V) with ⟨a, b⟩
  have hmem_ab : s(a, b) ∈ w.edges := by
    have hs : (N.arc i : Sym2 V) = s(a, b) := h
    rwa [← hs]
  have hadj_sub : (N.subgraph X).Adj a b := w.adj_of_mem_edges hmem_ab
  rcases (N.subgraph_adj_iff X).mp hadj_sub with ⟨hadj, hX⟩
  have hidx : N.arcIndex hadj = i := (N.arcIndex_eq_iff hadj i).mpr h
  simpa [hidx] using hX

/-- The binary indicator vector of the earliest simple path is the first connected vector `X_FC`
(`main.tex:121, 214, 252`). -/
theorem isFirstConnectedVec_walkVec_of_isEarliestPath (N : BinaryStateNetwork V m)
    {p : N.graph.Path N.source N.sink} (hp : N.IsEarliestPath p) :
    N.IsFirstConnectedVec (N.walkVec p.1) := by
  rw [N.isFirstConnectedVec_iff]
  refine ⟨N.isConnectedVec_walkVec p.1, fun Y hYlt hYconn ↦ ?_⟩
  rcases (N.isConnectedVec_iff Y).mp hYconn with ⟨w⟩
  obtain ⟨q, hq_sub⟩ := N.exists_walk_in_graph_of_subgraph w
  have hle_qY : earliestVecWeight (N.walkVec q.1) ≤ earliestVecWeight Y := vecWeight_mono hq_sub
  have hlt_Yp : earliestVecWeight Y < earliestVecWeight (N.walkVec p.1) :=
    batLt_iff_earliestVecWeight_lt.mp hYlt
  have hlt_qp : earliestVecWeight (N.walkVec q.1) < earliestVecWeight (N.walkVec p.1) :=
    lt_of_le_of_lt hle_qY hlt_Yp
  have hmin := (N.isMinWeightPath_iff earliestArcWeight p).mp
    ((N.isMinWeightPath_earliest_iff_isEarliestPath p).mpr hp)
  have hle_pq : earliestVecWeight (N.walkVec p.1) ≤ earliestVecWeight (N.walkVec q.1) := by
    rw [← N.walkWeight_earliest_eq_earliestVecWeight p,
      ← N.walkWeight_earliest_eq_earliestVecWeight q]
    exact hmin q.1
  omega

/-- Region 1 (guaranteed disconnection, `main.tex:34, 56, 214`): every binary state vector
strictly preceding the earliest path in BAT order `≪` is disconnected. -/
theorem not_isConnectedVec_of_batLt_earliestPath (N : BinaryStateNetwork V m)
    {p : N.graph.Path N.source N.sink} (hp : N.IsEarliestPath p) {X : StateVec m}
    (hX : batLt X (N.walkVec p.1)) :
    ¬ N.IsConnectedVec X :=
  ((N.isFirstConnectedVec_iff _).mp (N.isFirstConnectedVec_walkVec_of_isEarliestPath hp)).2 X hX

/-- Existence and uniqueness of the first connected vector `X_FC` (`main.tex:214`). -/
theorem exists_unique_isFirstConnectedVec (N : BinaryStateNetwork V m)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃! X : StateVec m, N.IsFirstConnectedVec X := by
  obtain ⟨p, hp, _⟩ := N.exists_unique_isEarliestPath hreach
  refine ⟨N.walkVec p.1, N.isFirstConnectedVec_walkVec_of_isEarliestPath hp, fun Y hY ↦ ?_⟩
  rcases (N.isFirstConnectedVec_iff Y).mp hY with ⟨hYconn, hYmin⟩
  rcases batLt_trichotomous Y (N.walkVec p.1) with hlt | heq | hgt
  · exact absurd hYconn (N.not_isConnectedVec_of_batLt_earliestPath hp hlt)
  · exact heq
  · exact absurd (N.isConnectedVec_walkVec p.1) (hYmin (N.walkVec p.1) hgt)

/-- The unique first connected vector `X_FC` coincides with the indicator vector of the unique
earliest simple path (`main.tex:121, 252`). -/
theorem isFirstConnectedVec_eq_walkVec_earliestPath (N : BinaryStateNetwork V m)
    {X : StateVec m} {p : N.graph.Path N.source N.sink}
    (hX : N.IsFirstConnectedVec X) (hp : N.IsEarliestPath p) :
    X = N.walkVec p.1 := by
  rcases (N.isFirstConnectedVec_iff X).mp hX with ⟨hXconn, hXmin⟩
  rcases batLt_trichotomous X (N.walkVec p.1) with hlt | heq | hgt
  · exact absurd hXconn (N.not_isConnectedVec_of_batLt_earliestPath hp hlt)
  · exact heq
  · exact absurd (N.isConnectedVec_walkVec p.1) (hXmin (N.walkVec p.1) hgt)

/-- At any forward minimum cut `k` of `X` (`main.tex:218`), the critical arc `a_k` must be failed
(`X k = false`). -/
theorem isForwardMinCut_arc_false (N : BinaryStateNetwork V m) {X : StateVec m} {k : Fin m}
    (hcut : N.IsForwardMinCut X k) :
    X k = false := by
  rcases (N.isForwardMinCut_iff X k).mp hcut with ⟨hdisc, hconn⟩
  cases hXk : X k
  · rfl
  · exfalso
    have heq : prefixVec X (k.val + 1) = prefixVec X k.val := by
      funext i
      by_cases hlt : i.val < k.val
      · rw [prefixVec_of_lt X (by omega : i.val < k.val + 1), prefixVec_of_lt X hlt]
      · by_cases heqk : i.val = k.val
        · have hik : i = k := Fin.ext heqk
          subst hik
          rw [prefixVec_of_lt X (by omega), prefixVec_of_ge X le_rfl, hXk]
        · rw [prefixVec_of_ge X (by omega), prefixVec_of_ge X (by omega)]
    exact hdisc (heq ▸ hconn)

/-! ### Theorem 3 and Exact Characterization of Latest-Path Weights (Section 5.5.2) -/

/-- **Theorem 3** (`main.tex:364`): Under latest binary weight allocation `W(aᵢ) = 2^(m - i)`,
whenever `source` and `sink` are connected in `N.graph`, there exists a unique minimum-weight
simple path from `source` to `sink`. -/
theorem theorem3_latest_path_exists (N : BinaryStateNetwork V m)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃! p : N.graph.Path N.source N.sink, N.IsMinWeightPath latestArcWeight p :=
  N.exists_unique_isMinWeightPath_of_inj latestArcWeight hreach
    (N.latestWeight_path_injective N.source N.sink)

/-- **Theorem 3** under Assumption 2 (`N.graph.Connected`, `main.tex:128, 364`). -/
theorem theorem3_latest_path_exists_of_connected (N : BinaryStateNetwork V m)
    (hconn : N.graph.Connected) :
    ∃! p : N.graph.Path N.source N.sink, N.IsMinWeightPath latestArcWeight p :=
  N.theorem3_latest_path_exists (hconn N.source N.sink)

/-- **Exact characterization of the latest-path weight allocation**: a simple `source`-`sink` path
minimizes `W(aᵢ) = 2^(m - i)` iff it is minimal in the *forward* (left-to-right) lexicographical
order `lexLt` (and *not* maximal in BAT order `≪`, as disproved in `Counterexamples.lean`). -/
theorem isMinWeightPath_latest_iff_isLexMinPath (N : BinaryStateNetwork V m)
    (p : N.graph.Path N.source N.sink) :
    N.IsMinWeightPath latestArcWeight p ↔ N.IsLexMinPath p := by
  classical
  rw [N.isMinWeightPath_iff, N.isLexMinPath_iff]
  constructor
  · intro hmin q hne
    rw [lexLt_iff_latestVecWeight_lt,
      ← N.walkWeight_latest_eq_latestVecWeight p,
      ← N.walkWeight_latest_eq_latestVecWeight q]
    have hle : N.walkWeight latestArcWeight p.1 ≤ N.walkWeight latestArcWeight q.1 := hmin q.1
    have hneW : N.walkWeight latestArcWeight p.1 ≠ N.walkWeight latestArcWeight q.1 :=
      fun h ↦ hne (N.latestWeight_path_injective N.source N.sink h).symm
    exact lt_of_le_of_ne hle hneW
  · intro hlex q
    have hle_toPath :
        N.walkWeight latestArcWeight q.toPath.1 ≤ N.walkWeight latestArcWeight q :=
      N.walkWeight_toPath_le latestArcWeight q
    by_cases hqp : q.toPath = p
    · rw [hqp] at hle_toPath
      exact hle_toPath
    · have hlt := lexLt_iff_latestVecWeight_lt.mp (hlex q.toPath hqp)
      rw [← N.walkWeight_latest_eq_latestVecWeight p,
        ← N.walkWeight_latest_eq_latestVecWeight q.toPath] at hlt
      omega

/-- Minimizing latest weights `2^(m - i)` on `N` is equivalent to finding the BAT-earliest simple
path on the arc-reversed network `N.reverseArcs`. -/
theorem isMinWeightPath_latest_iff_reverseArcs_earliest (N : BinaryStateNetwork V m)
    (p : N.graph.Path N.source N.sink) :
    N.IsMinWeightPath latestArcWeight p ↔ N.reverseArcs.IsEarliestPath p := by
  let p' : N.reverseArcs.graph.Path N.reverseArcs.source N.reverseArcs.sink := p
  rw [← N.reverseArcs.isMinWeightPath_earliest_iff_isEarliestPath p',
    N.isMinWeightPath_iff, N.reverseArcs.isMinWeightPath_iff earliestArcWeight p']
  constructor
  · intro h q
    have hq : N.walkWeight latestArcWeight p.1 ≤ N.walkWeight latestArcWeight q := h q
    rwa [N.walkWeight_latest_eq_reverseArcs_earliest p.1,
      N.walkWeight_latest_eq_reverseArcs_earliest q] at hq
  · intro h q
    have hq : N.reverseArcs.walkWeight earliestArcWeight p.1 ≤
        N.reverseArcs.walkWeight earliestArcWeight q := h q
    rwa [← N.walkWeight_latest_eq_reverseArcs_earliest p.1,
      ← N.walkWeight_latest_eq_reverseArcs_earliest q] at hq

/-! ### True BAT-Latest Simple Path and Region 3 (Guaranteed No Simple Paths) -/

/-- Existence and uniqueness of the true BAT-latest simple `source`-`sink` path `P_lat` whenever
`source` and `sink` are connected (`main.tex:254`). -/
theorem exists_unique_isLatestPath (N : BinaryStateNetwork V m)
    (hreach : N.graph.Reachable N.source N.sink) :
    ∃! p : N.graph.Path N.source N.sink, N.IsLatestPath p := by
  classical
  let S : Finset ℕ := (Finset.range (2 ^ m)).filter fun k ↦
    ∃ q : N.graph.Path N.source N.sink, earliestVecWeight (N.walkVec q.1) = k
  have hS : S.Nonempty := by
    rcases hreach with ⟨w⟩
    refine ⟨earliestVecWeight (N.walkVec w.toPath.1), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (earliestVecWeight_lt_two_pow _), w.toPath, rfl⟩
  let kmax : ℕ := S.max' hS
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS
  obtain ⟨p, hp_val⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hp_lat : N.IsLatestPath p := by
    rw [N.isLatestPath_iff]
    intro q hne
    rw [batLt_iff_earliestVecWeight_lt, hp_val]
    have hq_mem : earliestVecWeight (N.walkVec q.1) ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (earliestVecWeight_lt_two_pow _), q, rfl⟩
    have hle : earliestVecWeight (N.walkVec q.1) ≤ kmax := Finset.le_max' S _ hq_mem
    have hneW : earliestVecWeight (N.walkVec q.1) ≠ kmax := by
      intro heq
      rw [← hp_val] at heq
      exact hne (N.walkVec_path_injective N.source N.sink (earliestVecWeight_injective heq))
    exact lt_of_le_of_ne hle hneW
  refine ⟨p, hp_lat, fun q hq ↦ ?_⟩
  by_contra hne
  exact batLt_asymm ((N.isLatestPath_iff p).mp hp_lat q hne)
    ((N.isLatestPath_iff q).mp hq p (Ne.symm hne))

/-- Region 3 (guaranteed no simple paths, `main.tex:56, 120, 254`): no binary state vector
strictly following the true BAT-latest simple path `P_lat` in BAT order `≪` is the indicator
vector of a simple `source`-`sink` path. -/
theorem not_isSimplePathVec_of_batLt_latestPath (N : BinaryStateNetwork V m)
    {p : N.graph.Path N.source N.sink} (hp : N.IsLatestPath p) {X : StateVec m}
    (hX : batLt (N.walkVec p.1) X) :
    ¬ ∃ q : N.graph.Path N.source N.sink, N.walkVec q.1 = X := by
  rintro ⟨q, hq⟩
  subst hq
  by_cases hqp : q = p
  · subst hqp
    exact batLt_irrefl _ hX
  · exact batLt_asymm ((N.isLatestPath_iff p).mp hp q hqp) hX

/-! ### Corollary 1 (Earliest-Path Part, `main.tex:370-377`) -/

/-- **Corollary 1 (earliest-path part, general form)** (`main.tex:370-377`): for any two simple
`source`-`sink` paths `p` and `q`, `p` precedes `q` in BAT ordering iff `p` has strictly smaller
earliest binary weight. -/
theorem corollary1_earliest_iff (N : BinaryStateNetwork V m)
    (p q : N.graph.Path N.source N.sink) :
    batLt (N.walkVec p.1) (N.walkVec q.1) ↔
      N.walkWeight earliestArcWeight p.1 < N.walkWeight earliestArcWeight q.1 := by
  rw [N.walkWeight_earliest_eq_earliestVecWeight p,
    N.walkWeight_earliest_eq_earliestVecWeight q,
    batLt_iff_earliestVecWeight_lt]

/-- **Corollary 1 (earliest-path part, restricted to any path family `S`)** (`main.tex:370`):
within any subset `S` of simple `source`-`sink` paths (in particular, all simple paths of a fixed
arc count or fixed traditional distance), a path `p ∈ S` is earliest in `S` under BAT order `≪`
iff `p` minimizes earliest binary weight on `S`. -/
theorem corollary1_earliest_min_on_set (N : BinaryStateNetwork V m)
    (S : Set (N.graph.Path N.source N.sink)) {p : N.graph.Path N.source N.sink} :
    (∀ q ∈ S, q ≠ p → batLt (N.walkVec p.1) (N.walkVec q.1)) ↔
      ∀ q ∈ S, N.walkWeight earliestArcWeight p.1 ≤ N.walkWeight earliestArcWeight q.1 := by
  constructor
  · intro h q hq
    by_cases hqp : q = p
    · subst hqp
      exact le_rfl
    · exact le_of_lt ((N.corollary1_earliest_iff p q).mp (h q hq hqp))
  · intro h q hq hne
    apply (N.corollary1_earliest_iff p q).mpr
    have hle : N.walkWeight earliestArcWeight p.1 ≤ N.walkWeight earliestArcWeight q.1 := h q hq
    have hneW : N.walkWeight earliestArcWeight p.1 ≠ N.walkWeight earliestArcWeight q.1 :=
      fun heq ↦ hne (N.earliestWeight_path_injective N.source N.sink heq).symm
    exact lt_of_le_of_ne hle hneW

end BinaryStateNetwork

end Papers.arxiv_2504_04499
