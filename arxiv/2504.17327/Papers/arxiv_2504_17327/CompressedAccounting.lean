module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.BottleneckChains
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log

/-!
# Repaired Bottleneck-Compressed Dijkstra: State, Invariant, and Linearization Accounting

Defines repaired Algorithm 2 (`compressedDijkstra`), its structural and amortized comparison
invariant `CompInv`, and the two standalone linearization-counting bounds:

* `expSearch_segments_log_bound`: `∑ r ∈ E_exp, Nat.log 2 (len r + 1) ≤ Nat.log 2 ℓ(G, s)`.
* `comp_popped_intervals_log_bound`:
  `∑_{v ∈ S_comp} Nat.log 2 (b'_v - a'_v) ≤ 11 * Nat.log 2 ℓ(G, s)`.
-/

public section

namespace Papers.arxiv_2504_17327

universe u
section CompressedDijkstra

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Execution state of repaired Bottleneck-Compressed Dijkstra (`compressedDijkstra`). -/
structure CompState (V : Type u) : Type u where
  /-- Timestamp-optimal `BucketHeap` storing active frontier vertices. -/
  heap : BucketHeap V ℝ
  /-- Tentative / finalized distance `dist[v]`. -/
  dist : V → WithTop ℝ
  /-- Exploration-tree parent `parent[v]`. -/
  parent : V → Option V
  /-- Heap push time `a'_v` for vertices pushed into `heap` (`none` if never pushed). -/
  pushTime : V → Option ℕ
  /-- Heap pop time `b'_v` for vertices popped from `heap` (`none` if not popped from `heap`). -/
  popTime : V → Option ℕ
  /-- Chain head `u_0 ∈ S_comp ∪ {s}` for skipped bottleneck vertices (self for `S_comp ∪ {s}`). -/
  chainHead : V → V
  /-- Offset `r` along the skipped bottleneck segment (`0` for `S_comp ∪ {s}`). -/
  chainOffset : V → ℕ
  /-- Sequence of output vertices in extraction order. -/
  popped : List V
  /-- Total edge-weight comparisons performed so far. -/
  compCost : ℕ

/-! ## Helper combinatorial lemmas for the comparison accounting -/

omit [DecidableEq V] in
/-- Static bound on the number of bottleneck chain heads (`≠ s`), i.e., bottleneck vertices
`u ≠ s` whose preceding BFS level `hopDist G s u - 1` is non-bottleneck:
at most `nonBottleneckCount G s`. -/
theorem card_chain_heads_le_nonBottleneck (G : Digraph V) {s : V}
    (hreach : AllReachable G s)
    [DecidablePred fun u : V ↦
      u ≠ s ∧ IsBottleneckVertex G s u ∧ (bfsLevel G s (hopDist G s u - 1)).card ≠ 1] :
    (Finset.univ.filter fun u : V ↦
      u ≠ s ∧ IsBottleneckVertex G s u ∧ (bfsLevel G s (hopDist G s u - 1)).card ≠ 1).card ≤
      nonBottleneckCount G s := by
  classical
  let H := Finset.univ.filter fun u : V ↦
    u ≠ s ∧ IsBottleneckVertex G s u ∧ (bfsLevel G s (hopDist G s u - 1)).card ≠ 1
  suffices H.card ≤ nonBottleneckCount G s by
    simpa only [Finset.filter_congr_decidable] using this
  let K := (Finset.range (bfsDepth G s)).filter fun k ↦ 2 ≤ (bfsLevel G s k).card
  have hHK : H.card ≤ K.card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ hopDist G s u - 1) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, H, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hpos : 0 < hopDist G s u := by
        by_contra h0
        exact hu.1 (eq_of_hopDist_zero G (AllReachable.to_reachable G hreach u) (by omega))
      have hlt : hopDist G s u - 1 < bfsDepth G s :=
        lt_of_lt_of_le (by omega) (hopDist_lt_bfsDepth G s u).le
      have hge1 : 1 ≤ (bfsLevel G s (hopDist G s u - 1)).card :=
        Finset.card_pos.mpr (bfsLevel_nonempty G hreach hlt)
      simp only [Finset.mem_coe, K, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, by omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, H, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hp1 : 0 < hopDist G s u₁ := by
        by_contra h0
        exact hu₁.1 (eq_of_hopDist_zero G (AllReachable.to_reachable G hreach u₁) (by omega))
      have hp2 : 0 < hopDist G s u₂ := by
        by_contra h0
        exact hu₂.1 (eq_of_hopDist_zero G (AllReachable.to_reachable G hreach u₂) (by omega))
      dsimp only at heq
      exact eq_of_isBottleneckVertex G hu₂.2.1 (by omega)
  have hK_le : K.card ≤ Fintype.card V - bfsDepth G s := by
    have hsum_all := sum_card_bfsLevel G s
    have hge1 : ∀ k ∈ Finset.range (bfsDepth G s), 1 ≤ (bfsLevel G s k).card := fun k hk ↦
      Finset.card_pos.mpr (bfsLevel_nonempty G hreach (Finset.mem_range.mp hk))
    have hsum_ge : bfsDepth G s + K.card ≤
        ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card := by
      have h1 :
          ∑ k ∈ Finset.range (bfsDepth G s), (1 + if 2 ≤ (bfsLevel G s k).card then 1 else 0) ≤
          ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have := hge1 k hk
        split_ifs with h2 <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.card_filter] at h1
      exact h1
    omega
  exact hHK.trans (hK_le.trans (nonBottleneckCount_bounds G hreach).1)

omit [DecidableEq V] in
/-- Every outgoing edge `(u, v)` from an intermediate bottleneck vertex `u` (whose successor level
`hopDist G s u + 1` is also a bottleneck level with unique vertex `u'`) with `v ≠ u'` either goes
to a non-bottleneck vertex or to a bottleneck vertex `v` with `spDist G w s v ≤ spDist G w s u`. -/
theorem bottleneck_nonnext_edge_cases {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u u' v : V} (hreach : AllReachable G s)
    (hu' : IsBottleneckVertex G s u')
    (hstep : hopDist G s u' = hopDist G s u + 1) (huv : G.Adj u v) (hne : v ≠ u') :
    ¬ IsBottleneckVertex G s v ∨ (IsBottleneckVertex G s v ∧ spDist G w s v ≤ spDist G w s u) := by
  by_cases hbv : IsBottleneckVertex G s v
  · right
    have hhop_le : hopDist G s v ≤ hopDist G s u + 1 :=
      hopDist_adj_le G (AllReachable.to_reachable G hreach u) huv
    have hhop_ne : hopDist G s v ≠ hopDist G s u' := fun heq ↦
      hne (eq_of_isBottleneckVertex G hu' heq)
    have hhop_u : hopDist G s v ≤ hopDist G s u := by omega
    exact ⟨hbv, bottleneck_spDist_le G hw hreach hbv hhop_u⟩
  · exact Or.inl hbv

omit [Fintype V] [DecidableEq V] in
/-- Under `HasDistinctDists G w s`, `parent` of `compressedDijkstra` agrees with `dijkstraRun`'s
`parent`: for every `v ≠ s`, `parent v` is the unique vertex minimizing `spDist G w s` among
in-neighbors of `v` (`{u | G.Adj u v}`). -/
private theorem parent_unique_of_distinct {G : Digraph V} {w : V → V → ℝ}
    {s v u₁ u₂ : V} (hdist : HasDistinctDists G w s)
    (hadj₁ : G.Adj u₁ v) (hadj₂ : G.Adj u₂ v)
    (hmin₁ : ∀ x, G.Adj x v → spDist G w s u₁ ≤ spDist G w s x)
    (hmin₂ : ∀ x, G.Adj x v → spDist G w s u₂ ≤ spDist G w s x) : u₁ = u₂ :=
  HasDistinctDists.injective G hdist (le_antisymm (hmin₁ u₂ hadj₂) (hmin₂ u₁ hadj₁))

/-- Every edge `(u, v)` with `G.Adj u v`, `spDist G w s u < spDist G w s v`, and `u` NOT the
minimum-distance in-neighbor of `v` is a repaired `IsForwardEdge G w s u v`. -/
theorem isForwardEdge_of_lt_inNeighbor {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u v p : V} (hreach : AllReachable G s)
    (hadj : G.Adj u v) (huv : spDist G w s u < spDist G w s v)
    (hp_adj : G.Adj p v) (hp_lt : spDist G w s p < spDist G w s u) :
    IsForwardEdge G w s u v := by
  classical
  rw [isForwardEdge_iff]
  refine ⟨hadj, huv, fun hpar ↦ ?_⟩
  have hvs : v ≠ s := fun h ↦ by
    subst h
    rw [spDist_self G hw] at huv
    linarith [spDist_nonneg G hw (AllReachable.to_reachable G hreach u)]
  let S_le := Finset.univ.filter fun x : V ↦ spDist G w s x ≤ spDist G w s p
  have hk_le : S_le.card ≤ Fintype.card V := Finset.card_le_univ _
  have hinv_k := dijkstraLoop_inv (mem_defaultAdjList_iff G) hw hreach hk_le
  set stk := dijkstraLoop (defaultAdjList G) w S_le.card (dijkstraInit s)
  have hp_in_k : p ∈ stk.popped := by
    by_contra hp_not
    have hsub : stk.popped.toFinset ⊆ S_le.erase p := by
      intro x hx
      have hx_pop : x ∈ stk.popped := List.mem_toFinset.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxp ↦ hp_not (hxp ▸ hx_pop),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_k.popped_le_unpopped x hx_pop p hp_not⟩⟩
    have hcard_le := Finset.card_le_card hsub
    have hp_S : p ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [List.toFinset_card_of_nodup hinv_k.popped_nodup, hinv_k.popped_len,
      Finset.card_erase_of_mem hp_S] at hcard_le
    have hpos : 0 < S_le.card := Finset.card_pos.mpr ⟨p, hp_S⟩
    omega
  have hu_not_k : u ∉ stk.popped := by
    intro hu_in
    have hsub : insert u S_le ⊆ stk.popped.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact List.mem_toFinset.mpr hu_in
      · by_contra hx_not
        have hx_le := (Finset.mem_filter.mp hxS).2
        have hu_le := hinv_k.popped_le_unpopped u hu_in x
          (fun h ↦ hx_not (List.mem_toFinset.mpr h))
        linarith
    have hu_not_S : u ∉ S_le := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; linarith
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not_S,
      List.toFinset_card_of_nodup hinv_k.popped_nodup, hinv_k.popped_len] at hcard_le
    omega
  have hdv_ne_top : stk.dist v ≠ ⊤ := fun htop ↦ by
    have hrel := hinv_k.popped_edges_relaxed p hp_in_k v hp_adj
    rw [htop] at hrel
    exact not_le_of_gt (WithTop.coe_lt_top _) hrel
  cases hpush_k : stk.pushTime v with
  | none => exact hdv_ne_top ((hinv_k.pushTime_none_iff v).mp hpush_k)
  | some a_v =>
    obtain ⟨q, hq_in, hq_par, _, _, _, _⟩ := hinv_k.parent_spec v hvs a_v hpush_k
    have hsplit : dijkstraRun G w s =
        dijkstraLoop (defaultAdjList G) w (Fintype.card V - S_le.card) stk := by
      rw [dijkstraRun_eq_loop]
      have hcard : Fintype.card V = S_le.card + (Fintype.card V - S_le.card) := by omega
      conv_lhs => rw [hcard]
      exact dijkstraLoop_add (defaultAdjList G) w S_le.card (Fintype.card V - S_le.card)
        (dijkstraInit s)
    have hpar_eq : (dijkstraRun G w s).parent v = some q := by
      rw [hsplit, dijkstraLoop_parent_eq_of_ne_top (defaultAdjList G) w v _ stk hdv_ne_top, hq_par]
    rw [hpar_eq] at hpar
    injection hpar with hqu
    exact hu_not_k (hqu ▸ hq_in)

/-! ## Loop invariant, correctness, and `O(m_f + log ℓ)` comparison bound -/

/-- Structural, tree, exponential-search, and amortized comparison invariant for
`compressedDijkstra`. -/
structure CompInv (G : Digraph V) (w : V → V → ℝ) (s : V) (st : CompState V) : Prop where
  /-- Underlying `BucketHeap` satisfies Invariant 1 + `SuffixMinInv`. -/
  heap_inv : st.heap.BucketInv
  /-- Output list is non-empty (starts with `s`) and duplicate-free. -/
  popped_nodup : st.popped.Nodup
  /-- Source `s` is already popped. -/
  source_popped : s ∈ st.popped
  /-- Source `s` has no parent and was never pushed to `st.heap`. -/
  source_parent : st.parent s = none
  source_unpushed : st.pushTime s = none
  /-- Popped vertices appear in strictly increasing `spDist G w s` order. -/
  popped_sorted : ∀ i j (hi : i < st.popped.length) (hj : j < st.popped.length),
    i < j → spDist G w s st.popped[i] < spDist G w s st.popped[j]
  /-- Every popped vertex has strictly smaller `spDist` than every unpopped vertex. -/
  popped_lt_unpopped : ∀ u ∈ st.popped, ∀ v ∉ st.popped, spDist G w s u < spDist G w s v
  /-- Every popped vertex has exact shortest-path distance. -/
  popped_dist : ∀ v ∈ st.popped, st.dist v = (spDist G w s v : WithTop ℝ)
  /-- Every finite tentative distance is an upper bound on `spDist G w s`. -/
  dist_ge_spDist : ∀ v (d : ℝ), st.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d
  /-- Every outgoing edge `(u, v)` from a popped vertex has been relaxed. -/
  popped_edges_relaxed : ∀ u ∈ st.popped, ∀ v, G.Adj u v →
    st.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)
  /-- `heap.entries` matches `{v ∉ st.popped | st.dist v ≠ ⊤}` exactly. -/
  heap_entries_iff : ∀ v a d, ((v, a), d) ∈ st.heap.entries ↔
    v ∉ st.popped ∧ st.pushTime v = some a ∧ st.dist v = (d : WithTop ℝ)
  /-- Every unpopped discovered vertex has `pushTime = some a`. -/
  unpopped_disc_pushed : ∀ v, v ∉ st.popped → st.dist v ≠ ⊤ → (st.pushTime v).isSome
  /-- Every pushed vertex has `dist v ≠ ⊤` and `pushTime < heap.time`. -/
  pushed_dist_ne_top : ∀ v a, st.pushTime v = some a → st.dist v ≠ ⊤ ∧ a < st.heap.time
  /-- Distinct pushed vertices received distinct push times. -/
  pushTime_inj : ∀ u v a, st.pushTime u = some a → st.pushTime v = some a → u = v
  /-- Heap clock equals the number of pushed vertices. -/
  time_eq_pushed : st.heap.time = (Finset.univ.filter fun v ↦ (st.pushTime v).isSome).card
  /-- `popTime` is defined iff `v` was pushed AND popped, with `a'_v < b'_v ≤ st.heap.time`. -/
  popTime_iff : ∀ v, (st.popTime v).isSome ↔ (st.pushTime v).isSome ∧ v ∈ st.popped
  popTime_bounds : ∀ v a b, st.pushTime v = some a → st.popTime v = some b →
    a < b ∧ b ≤ st.heap.time
  /-- Exploration-tree & chain-head invariant:
  1. Every discovered `v ≠ s` has `parent v = some p` with `p ∈ st.popped`, `G.Adj p v`, and
     `spDist G w s p < spDist G w s v`.
  2. If `v` was pushed (`pushTime v = some a`), then `chainHead v = v`, `chainOffset v = 0`,
     and its parent's chain head `h = st.chainHead p` is either `s` (unpushed) or a pushed+popped
     vertex with `b'_h ≤ a`.
  3. If `v ≠ s` was skipped (`v ∈ st.popped ∧ pushTime v = none`), then `v` is a bottleneck vertex,
     `chainHead v = chainHead p`, `chainOffset v = chainOffset p + 1 < Fintype.card V`, and
     `chainHead v` is either `s` or pushed+popped. -/
  tree_spec : ∀ v, v ≠ s → st.dist v ≠ ⊤ →
    ∃ p ∈ st.popped, st.parent v = some p ∧ G.Adj p v ∧
      spDist G w s p < spDist G w s v ∧
      (∀ a, st.pushTime v = some a →
        st.chainHead v = v ∧ st.chainOffset v = 0 ∧
        (st.chainHead p = s ∨ ∃ b, st.popTime (st.chainHead p) = some b ∧ b ≤ a)) ∧
      (st.pushTime v = none →
        v ∈ st.popped ∧ IsBottleneckVertex G s v ∧
        hopDist G s v = hopDist G s p + 1 ∧
        st.chainHead v = st.chainHead p ∧ st.chainOffset v = st.chainOffset p + 1 ∧
        st.chainOffset v < Fintype.card V)
  /-- Source `s` has `chainHead s = s` and `chainOffset s = 0`. -/
  source_chain : st.chainHead s = s ∧ st.chainOffset s = 0
  /-- Witness for exponential searches, pushed-vertex classification, and comparison budget. -/
  comp_account :
    ∃ (expDone : Finset V) (pending : Option V)
      (seg : V → ℕ × List V),
      (∀ r ∈ expDone, r ∈ st.popped ∧ ¬ IsBottleneckVertex G s r) ∧
      (∀ r, pending = some r → r ∉ st.popped ∧ ¬ IsBottleneckVertex G s r ∧
        r ∉ expDone ∧ ∃ a_r d_r, ((r, a_r), d_r) ∈ st.heap.entries ∧
          ∀ q ∈ st.heap.entries, d_r ≤ q.2) ∧
      (∀ r ∈ expDone ∪ pending.toFinset,
        let len := (seg r).1
        let lst := (seg r).2
        lst.length = len + 1 ∧
        (∀ i (hi : i < lst.length), lst[i] ∈ st.popped) ∧
        (∀ i j (hi : i < lst.length) (hj : j < lst.length),
          i < j → spDist G w s lst[i] < spDist G w s lst[j]) ∧
        (∀ i (hi : i < lst.length), spDist G w s lst[i] < spDist G w s r) ∧
        (∀ p, st.parent r = some p → spDist G w s p < spDist G w s (lst.getD 0 s)) ∧
        (∀ x : V, spDist G w s (lst.getD 0 s) < spDist G w s x →
          spDist G w s x < spDist G w s r → x ∈ lst)) ∧
      (∀ r₁ ∈ expDone ∪ pending.toFinset, ∀ r₂ ∈ expDone ∪ pending.toFinset, r₁ ≠ r₂ →
        spDist G w s r₁ < spDist G w s ((seg r₂).2.getD 0 s) ∨
        spDist G w s r₂ < spDist G w s ((seg r₁).2.getD 0 s)) ∧
      (∀ v, (st.pushTime v).isSome →
        ¬ IsBottleneckVertex G s v ∨
        (v ≠ s ∧ IsBottleneckVertex G s v ∧ (bfsLevel G s (hopDist G s v - 1)).card ≠ 1) ∨
        (∃ r ∈ expDone ∪ pending.toFinset,
          st.parent v = some ((seg r).2.getD (seg r).1 s) ∧
          IsBottleneckVertex G s v ∧
          hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1) ∨
        (∃ p, st.parent v = some p ∧ IsBottleneckVertex G s p ∧
          IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 ∧
          ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj p y ∧
            (st.parent y = some p ∨ IsForwardEdge G w s p y))) ∧
      (st.compCost + st.heap.potential ≤
        28 * st.heap.time +
        15 * (@Finset.filter _ (fun e : V × V ↦
          e.1 ∈ st.popped ∧ IsForwardEdge G w s e.1 e.2) (Classical.decPred _) Finset.univ).card +
        3 * (expDone ∪ pending.toFinset).card +
        2 * ∑ r ∈ expDone ∪ pending.toFinset, Nat.log 2 ((seg r).1 + 1) +
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st.popTime v).isSome),
          (8 * Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0) + 11))

/-- Every edge `(u, v)` from an already-popped vertex `u` to an unpopped vertex `v` that was
ALREADY discovered before `u` is processed is a repaired forward edge `IsForwardEdge G w s u v`. -/
theorem isForwardEdge_of_in_heap {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u v p : V} (hreach : AllReachable G s)
    (hadj : G.Adj u v) (huv : spDist G w s u < spDist G w s v)
    (hp_adj : G.Adj p v) (hp_lt : spDist G w s p < spDist G w s u) :
    IsForwardEdge G w s u v :=
  isForwardEdge_of_lt_inNeighbor hw hreach hadj huv hp_adj hp_lt

/-- Midpoint perturbation lemma: given disjoint exponential-search segments for `E_exp`,
`∏ r ∈ E_exp, (len r + 1) ≤ numLinearizations G s`, hence
`∑ r ∈ E_exp, Nat.log 2 (len r + 1) ≤ Nat.log 2 (numLinearizations G s)`. -/
theorem expSearch_segments_log_bound (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    (par : {v : V // v ≠ s} → V)
    (hpar_adj : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1)
    (hpar_lt : ∀ v : {v : V // v ≠ s}, spDist G w s (par v) < spDist G w s v.1)
    (E_exp : Finset V) (seg : V → ℕ × List V)
    (hE_ne_s : ∀ r ∈ E_exp, r ≠ s)
    (hseg : ∀ r ∈ E_exp,
      let len := (seg r).1
      let lst := (seg r).2
      lst.length = len + 1 ∧
      (∀ i j (hi : i < lst.length) (hj : j < lst.length),
        i < j → spDist G w s lst[i] < spDist G w s lst[j]) ∧
      (∀ i (hi : i < lst.length), spDist G w s lst[i] < spDist G w s r) ∧
      (∀ hr : r ≠ s, spDist G w s (par ⟨r, hr⟩) < spDist G w s (lst.getD 0 s)) ∧
      (∀ x : V, spDist G w s (lst.getD 0 s) < spDist G w s x →
        spDist G w s x < spDist G w s r → x ∈ lst))
    (hdisj : ∀ r₁ ∈ E_exp, ∀ r₂ ∈ E_exp, r₁ ≠ r₂ →
      spDist G w s r₁ < spDist G w s ((seg r₂).2.getD 0 s) ∨
      spDist G w s r₂ < spDist G w s ((seg r₁).2.getD 0 s)) :
    ∑ r ∈ E_exp, Nat.log 2 ((seg r).1 + 1) ≤ Nat.log 2 (numLinearizations G s) := by
  classical
  -- Inject `Π r ∈ E_exp, Fin ((seg r).1 + 1)` into `linearizations G s`!
  let choices := Fintype.piFinset fun r : V ↦
    if r ∈ E_exp then Finset.range ((seg r).1 + 1) else {0}
  have hchoices_card : choices.card = ∏ r ∈ E_exp, ((seg r).1 + 1) := by
    rw [Fintype.card_piFinset]
    calc ∏ r : V, (if r ∈ E_exp then Finset.range ((seg r).1 + 1) else ({0} : Finset ℕ)).card
        = ∏ r : V, (if r ∈ E_exp then (seg r).1 + 1 else 1) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          by_cases hr : r ∈ E_exp <;> simp [hr]
      _ = ∏ r ∈ E_exp, ((seg r).1 + 1) := by rw [Finset.prod_ite_mem, Finset.univ_inter]
  let rkOf (q : V → ℕ) (v : V) : ℝ :=
    if hv : v ∈ E_exp then
      if hlt : q v < (seg v).1 then
        (spDist G w s ((seg v).2.getD (q v) s) +
          spDist G w s ((seg v).2.getD (q v + 1) s)) / 2
      else spDist G w s v
    else spDist G w s v
  have hget_eq : ∀ r ∈ E_exp, ∀ i (hi : i < (seg r).2.length),
      (seg r).2.getD i s = (seg r).2[i]'hi := fun r _ i hi ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hrk_le : ∀ q ∈ choices, ∀ v, rkOf q v ≤ spDist G w s v := by
    intro q _ v
    dsimp only [rkOf]
    by_cases hv : v ∈ E_exp
    · simp only [hv, ↓reduceDIte]
      by_cases hlt : q v < (seg v).1
      · simp only [hlt, ↓reduceDIte]
        obtain ⟨hlen, _, hlt_r, _, _⟩ := hseg v hv
        have h1 : q v < (seg v).2.length := by omega
        have h2 : q v + 1 < (seg v).2.length := by omega
        rw [hget_eq v hv (q v) h1, hget_eq v hv (q v + 1) h2]
        linarith [hlt_r (q v) h1, hlt_r (q v + 1) h2]
      · simp [hlt]
    · simp [hv]
  have hrk_gt_head : ∀ q ∈ choices, ∀ r ∈ E_exp,
      spDist G w s ((seg r).2.getD 0 s) < rkOf q r := by
    intro q _ r hr
    obtain ⟨hlen, hmono, hlt_r, _, _⟩ := hseg r hr
    have h0 : 0 < (seg r).2.length := by omega
    dsimp only [rkOf]
    simp only [hr, ↓reduceDIte]
    by_cases hlt : q r < (seg r).1
    · simp only [hlt, ↓reduceDIte]
      have h1 : q r < (seg r).2.length := by omega
      have h2 : q r + 1 < (seg r).2.length := by omega
      rw [hget_eq r hr 0 h0, hget_eq r hr (q r) h1, hget_eq r hr (q r + 1) h2]
      have h0le : spDist G w s (seg r).2[0] ≤ spDist G w s (seg r).2[q r] := by
        rcases Nat.eq_zero_or_pos (q r) with hq0 | hqpos
        · simp [hq0]
        · exact (hmono 0 (q r) h0 h1 hqpos).le
      have hlt1 : spDist G w s (seg r).2[q r] < spDist G w s (seg r).2[q r + 1] :=
        hmono (q r) (q r + 1) h1 h2 (by omega)
      linarith
    · simp only [hlt, ↓reduceDIte]
      rw [hget_eq r hr 0 h0]
      exact hlt_r 0 h0
  have hrk_inj : ∀ q ∈ choices, Function.Injective (rkOf q) := by
    intro q hq x y hxy
    -- Every `r ∈ E_exp` has `rkOf q r ∈ (spDist head_r, spDist r]`, and if `q r < len`, strictly
    -- between consecutive `lst[q r]` and `lst[q r + 1]`, where NO other `spDist` lies!
    have hno_hit : ∀ r ∈ E_exp, q r < (seg r).1 → ∀ z : V, z ∉ E_exp →
        rkOf q r ≠ spDist G w s z := by
      intro r hr hlt z _ heq
      obtain ⟨hlen, hmono, hlt_r, _, hcov⟩ := hseg r hr
      have h0 : 0 < (seg r).2.length := by omega
      have h1 : q r < (seg r).2.length := by omega
      have h2 : q r + 1 < (seg r).2.length := by omega
      dsimp only [rkOf] at heq
      simp only [hr, hlt, ↓reduceDIte] at heq
      rw [hget_eq r hr (q r) h1, hget_eq r hr (q r + 1) h2] at heq
      have hstep := hmono (q r) (q r + 1) h1 h2 (by omega)
      have hz_gt : spDist G w s (seg r).2[q r] < spDist G w s z := by linarith
      have hz_lt : spDist G w s z < spDist G w s (seg r).2[q r + 1] := by linarith
      have hz_gt0 : spDist G w s ((seg r).2.getD 0 s) < spDist G w s z := by
        rw [hget_eq r hr 0 h0]
        rcases Nat.eq_zero_or_pos (q r) with hq0 | hqpos
        · simpa [hq0] using hz_gt
        · exact (hmono 0 (q r) h0 h1 hqpos).trans hz_gt
      have hz_lt_r : spDist G w s z < spDist G w s r := hz_lt.trans (hlt_r (q r + 1) h2)
      have hz_mem : z ∈ (seg r).2 := hcov z hz_gt0 hz_lt_r
      obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz_mem
      rw [← hzk] at hz_gt hz_lt
      have hk_gt : q r < k := by
        by_contra hle
        rcases eq_or_lt_of_le (show k ≤ q r by omega) with rfl | hklt
        · linarith
        · linarith [hmono k (q r) hk h1 hklt]
      have hk_lt : k < q r + 1 := by
        by_contra hge
        rcases eq_or_lt_of_le (show q r + 1 ≤ k by omega) with rfl | hkgt
        · linarith
        · linarith [hmono (q r + 1) k h2 hk hkgt]
      omega
    by_cases hx : x ∈ E_exp <;> by_cases hy : y ∈ E_exp
    · by_contra hne
      rcases hdisj x hx y hy hne with h1 | h2
      · linarith [hrk_le q hq x, hrk_gt_head q hq y hy]
      · linarith [hrk_le q hq y, hrk_gt_head q hq x hx]
    · dsimp only [rkOf] at hxy
      simp only [hy, ↓reduceDIte] at hxy
      by_cases hlt : q x < (seg x).1
      · exact (hno_hit x hx hlt y hy (by
          dsimp only [rkOf]; simp only [hx, hlt, ↓reduceDIte]; simpa [hx, hlt] using hxy)).elim
      · simp only [hx, hlt, ↓reduceDIte] at hxy
        exact HasDistinctDists.injective G hdist hxy
    · dsimp only [rkOf] at hxy
      simp only [hx, ↓reduceDIte] at hxy
      by_cases hlt : q y < (seg y).1
      · exact (hno_hit y hy hlt x hx (by
          dsimp only [rkOf]; simp only [hy, hlt, ↓reduceDIte]; simpa [hy, hlt] using hxy.symm)).elim
      · simp only [hy, hlt, ↓reduceDIte] at hxy
        exact HasDistinctDists.injective G hdist hxy
    · dsimp only [rkOf] at hxy
      simp only [hx, hy, ↓reduceDIte] at hxy
      exact HasDistinctDists.injective G hdist hxy
  -- Build linearization `L_q ∈ linearizations G s` for each `q ∈ choices`!
  have hlin_q : ∀ q ∈ choices,
      ∃ L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s},
        L ∈ linearizations G s ∧ StrictMono (fun k ↦ rkOf q (L k).1) := by
    intro q hq
    have hrs : rkOf q s = 0 := by
      have hs_not : s ∉ E_exp := fun h ↦ hE_ne_s s h rfl
      simp [rkOf, hs_not, spDist_self G hw]
    have hr_nn : ∀ v, 0 ≤ rkOf q v := fun v ↦ by
      by_cases hv : v ∈ E_exp
      · linarith [hrk_gt_head q hq v hv,
          spDist_nonneg G hw (AllReachable.to_reachable G hreach ((seg v).2.getD 0 s))]
      · simp only [rkOf, hv, ↓reduceDIte]
        exact spDist_nonneg G hw (AllReachable.to_reachable G hreach v)
    have hr_lt : ∀ v : {v : V // v ≠ s}, rkOf q (par v) < rkOf q v.1 := fun v ↦ by
      by_cases hv : v.1 ∈ E_exp
      · obtain ⟨_, _, _, hpar_head, _⟩ := hseg v.1 hv
        exact lt_of_le_of_lt (hrk_le q hq (par v))
          ((hpar_head v.2).trans (hrk_gt_head q hq v.1 hv))
      · have hv_eq : rkOf q v.1 = spDist G w s v.1 := by simp [rkOf, hv]
        rw [hv_eq]
        exact lt_of_le_of_lt (hrk_le q hq (par v)) (hpar_lt v)
    let M : ℝ := (Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (rkOf q)) + 1
    have hM : ∀ v, rkOf q v < M := fun v ↦
      lt_add_of_le_of_pos (Finset.le_sup' (rkOf q) (Finset.mem_univ v)) zero_lt_one
    obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
      spDist_eq_rank_of_arborescence G par hpar_adj (rkOf q) hrs hr_nn hr_lt M hM
    have hdist' : HasDistinctDists G w' s := HasDistinctDists.mk G fun a b hab ↦ by
      dsimp only at hab
      rw [hw'_dist a, hw'_dist b] at hab
      exact hrk_inj q hq hab
    refine ⟨distOrder G hdist',
      (mem_linearizations_iff G s _).mpr
        ((isLinearization_iff G).mpr ⟨w', hw'_pos, hdist', distOrder_spec G hdist'⟩), ?_⟩
    intro i j hij
    have hlt := IsDistOrder.strictMono G (distOrder_spec G hdist') hij
    dsimp only at hlt ⊢
    rwa [hw'_dist, hw'_dist] at hlt
  let mapQ (q : V → ℕ) : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} :=
    if hq : q ∈ choices then Classical.choose (hlin_q q hq) else (Fintype.equivFin _).symm
  have hprod_le_ell : choices.card ≤ numLinearizations G s := by
    rw [numLinearizations_eq]
    refine Finset.card_le_card_of_injOn mapQ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe] at hq ⊢
      simp only [mapQ, hq, ↓reduceDIte]
      exact (Classical.choose_spec (hlin_q q hq)).1
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe] at hq₁ hq₂
      have hm1 : StrictMono (fun k ↦ rkOf q₁ (mapQ q₁ k).1) := by
        simp only [mapQ, hq₁, ↓reduceDIte]; exact (Classical.choose_spec (hlin_q q₁ hq₁)).2
      have hm2 : StrictMono (fun k ↦ rkOf q₂ (mapQ q₂ k).1) := by
        simp only [mapQ, hq₂, ↓reduceDIte]; exact (Classical.choose_spec (hlin_q q₂ hq₂)).2
      funext r
      by_cases hr : r ∈ E_exp
      · have hq1_le : q₁ r ≤ (seg r).1 := by
          have := (Fintype.mem_piFinset.mp hq₁) r
          simp only [hr, ↓reduceIte, Finset.mem_range] at this; omega
        have hq2_le : q₂ r ≤ (seg r).1 := by
          have := (Fintype.mem_piFinset.mp hq₂) r
          simp only [hr, ↓reduceIte, Finset.mem_range] at this; omega
        obtain ⟨hlen, hmono, hlt_r, _, _⟩ := hseg r hr
        -- For every `i < len + 1` with `i ≥ 1`, `lst[i] ∉ E_exp` and `lst[i] ≠ s`, and
        -- `i ≤ q r ↔ rkOf q lst[i] < rkOf q r`!
        have hlst_not_E : ∀ i (hi : i < (seg r).2.length), (seg r).2[i] ∉ E_exp := fun i hi hE ↦ by
          have hne : (seg r).2[i] ≠ r := fun he ↦ by
            have := hlt_r i hi; rw [he] at this; linarith
          rcases hdisj (seg r).2[i] hE r hr hne with h1 | h2
          · have h0 : 0 < (seg r).2.length := by omega
            rw [hget_eq r hr 0 h0] at h1
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · linarith
            · linarith [hmono 0 i h0 hi hipos]
          · have h0' : 0 < (seg (seg r).2[i]).2.length := by
              obtain ⟨hl', _, _, _, _⟩ := hseg (seg r).2[i] hE; omega
            have hlt1 := (hseg (seg r).2[i] hE).2.2.1 0 h0'
            rw [hget_eq _ hE 0 h0'] at h2
            linarith [hlt_r i hi]
        have hlst_ne_s : ∀ i (hi : i < (seg r).2.length), 1 ≤ i → (seg r).2[i] ≠ s := by
          intro i hi h1 heq_s
          have h0 : 0 < (seg r).2.length := by omega
          have hlt0 := hmono 0 i h0 hi (by omega)
          rw [heq_s, spDist_self G hw] at hlt0
          linarith [spDist_nonneg G hw (AllReachable.to_reachable G hreach (seg r).2[0])]
        have hchar : ∀ q ∈ choices, q r ≤ (seg r).1 →
            ∀ i (hi : i < (seg r).2.length) (h1 : 1 ≤ i),
              ((mapQ q).symm ⟨(seg r).2[i]'hi, hlst_ne_s i hi h1⟩ <
                (mapQ q).symm ⟨r, hE_ne_s r hr⟩ ↔ i ≤ q r) := by
          intro q hq hqle i hi h1
          have hmq : StrictMono (fun k ↦ rkOf q (mapQ q k).1) := by
            simp only [mapQ, hq, ↓reduceDIte]; exact (Classical.choose_spec (hlin_q q hq)).2
          have hlt_iff : (mapQ q).symm ⟨(seg r).2[i]'hi, hlst_ne_s i hi h1⟩ <
              (mapQ q).symm ⟨r, hE_ne_s r hr⟩ ↔ rkOf q (seg r).2[i] < rkOf q r := by
            constructor
            · intro h; simpa using hmq h
            · intro h
              by_contra hnot; push Not at hnot
              have hle := hmq.monotone hnot
              simp only [Equiv.apply_symm_apply] at hle
              linarith
          rw [hlt_iff]
          have hnotE : (seg r).2[i] ∉ E_exp := hlst_not_E i hi
          dsimp only [rkOf]
          simp only [hnotE, hr, ↓reduceDIte]
          by_cases hltq : q r < (seg r).1
          · simp only [hltq, ↓reduceDIte]
            have hq1 : q r < (seg r).2.length := by omega
            have hq2 : q r + 1 < (seg r).2.length := by omega
            rw [hget_eq r hr (q r) hq1, hget_eq r hr (q r + 1) hq2]
            have hstep := hmono (q r) (q r + 1) hq1 hq2 (by omega)
            constructor
            · intro hlt_r'
              by_contra hgt
              have hge : q r + 1 ≤ i := by omega
              rcases eq_or_lt_of_le hge with rfl | hgt'
              · linarith
              · linarith [hmono (q r + 1) i hq2 hi hgt']
            · intro hile
              rcases eq_or_lt_of_le hile with rfl | hilt
              · linarith
              · linarith [hmono i (q r) hi hq1 hilt]
          · simp only [hltq, ↓reduceDIte]
            have hqeq : q r = (seg r).1 := by omega
            exact ⟨fun _ ↦ by omega, fun _ ↦ hlt_r i hi⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hi : q₁ r + 1 < (seg r).2.length := by omega
          have h2 := (hchar q₂ hq₂ hq2_le (q₁ r + 1) hi (by omega)).mpr (by omega)
          rw [← heq] at h2
          have h1 := (hchar q₁ hq₁ hq1_le (q₁ r + 1) hi (by omega)).mp h2
          omega
        · have hi : q₂ r + 1 < (seg r).2.length := by omega
          have h1 := (hchar q₁ hq₁ hq1_le (q₂ r + 1) hi (by omega)).mpr (by omega)
          rw [heq] at h1
          have h2 := (hchar q₂ hq₂ hq2_le (q₂ r + 1) hi (by omega)).mp h1
          omega
      · have h1 := (Fintype.mem_piFinset.mp hq₁) r
        have h2 := (Fintype.mem_piFinset.mp hq₂) r
        simp only [hr, ↓reduceIte, Finset.mem_singleton] at h1 h2
        exact h1.trans h2.symm
  rw [hchoices_card] at hprod_le_ell
  have hpow : 2 ^ (∑ r ∈ E_exp, Nat.log 2 ((seg r).1 + 1)) ≤ numLinearizations G s := by
    calc 2 ^ (∑ r ∈ E_exp, Nat.log 2 ((seg r).1 + 1))
        = ∏ r ∈ E_exp, 2 ^ (Nat.log 2 ((seg r).1 + 1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ r ∈ E_exp, ((seg r).1 + 1) :=
          Finset.prod_le_prod fun r _ ↦ Nat.pow_log_le_self 2 (by omega)
      _ ≤ numLinearizations G s := hprod_le_ell
  exact (Nat.le_log_iff_pow_le (by omega) (ne_of_gt (numLinearizations_pos G hreach))).mpr hpow

/-- Interval linearization bound on `compressedDijkstra`'s OWN pushed vertices `S_comp`:
`∑_{v ∈ S_comp} Nat.log 2 (b'_v - a'_v) ≤ 11 * Nat.log 2 (numLinearizations G s)`. -/
theorem comp_popped_intervals_log_bound (G : Digraph V) {w : V → V → ℝ}
    {s : V} (hreach : AllReachable G s) (st : CompState V)
    (hinv : CompInv G w s st) (hall : ∀ v : V, v ∈ st.popped) :
    ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st.popTime v).isSome),
      Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0) ≤
      11 * Nat.log 2 (numLinearizations G s) := by
  classical
  set S_comp := Finset.univ.filter fun v : V ↦ (st.pushTime v).isSome
  have hS_eq : (Finset.univ.filter fun v : V ↦ (st.popTime v).isSome) = S_comp := by
    ext v; simp [S_comp, hinv.popTime_iff v, hall v]
  rw [hS_eq]
  set k := S_comp.card
  have htime_k : st.heap.time = k := hinv.time_eq_pushed
  have hts : ∀ v : S_comp,
      (st.pushTime v.1).getD 0 < (st.popTime v.1).getD 0 ∧
      (st.popTime v.1).getD 0 ≤ k := fun v ↦ by
    have hv_push : (st.pushTime v.1).isSome := (Finset.mem_filter.mp v.2).2
    have hv_pop : (st.popTime v.1).isSome := (hinv.popTime_iff v.1).mpr ⟨hv_push, hall v.1⟩
    cases hp : st.pushTime v.1 with
    | none => simp [hp] at hv_push
    | some a =>
      cases hq : st.popTime v.1 with
      | none => simp [hq] at hv_pop
      | some b =>
        obtain ⟨hab, hbt⟩ := hinv.popTime_bounds v.1 a b hp hq
        exact ⟨hab, htime_k ▸ hbt⟩
  let toIdx : S_comp → Fin k := fun v ↦ ⟨(st.pushTime v.1).getD 0, by
    have hv_push : (st.pushTime v.1).isSome := (Finset.mem_filter.mp v.2).2
    cases hp : st.pushTime v.1 with
    | none => simp [hp] at hv_push
    | some a =>
      have := (hinv.pushed_dist_ne_top v.1 a hp).2
      simp only [Option.getD_some]; omega⟩
  have htoIdx_inj : Function.Injective toIdx := by
    intro u v huv
    have hval : (st.pushTime u.1).getD 0 = (st.pushTime v.1).getD 0 := congrArg Fin.val huv
    have hu_push : (st.pushTime u.1).isSome := (Finset.mem_filter.mp u.2).2
    have hv_push : (st.pushTime v.1).isSome := (Finset.mem_filter.mp v.2).2
    cases hu : st.pushTime u.1 with
    | none => simp [hu] at hu_push
    | some au =>
      cases hv : st.pushTime v.1 with
      | none => simp [hv] at hv_push
      | some av =>
        simp only [hu, hv, Option.getD_some] at hval
        exact Subtype.ext (hinv.pushTime_inj u.1 v.1 au hu (hval ▸ hv))
  let toIdxEquiv : S_comp ≃ Fin k :=
    Equiv.ofBijective toIdx ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨htoIdx_inj, by simp [k]⟩)
  let e : Fin k ≃ S_comp := toIdxEquiv.symm
  have he_push : ∀ i : Fin k, (st.pushTime (e i).1).getD 0 = i.1 := fun i ↦
    congrArg Fin.val (toIdxEquiv.apply_symm_apply i)
  let b : Fin k → ℕ := fun i ↦ (st.popTime (e i).1).getD 0
  have hb_lo : ∀ i : Fin k, i.1 + 1 ≤ b i := fun i ↦ by
    dsimp only [b]; have := (hts (e i)).1; have := he_push i; omega
  have hb_hi : ∀ i : Fin k, b i ≤ k := fun i ↦ (hts (e i)).2
  have hprod6 := prod_shifted_intervals_le_card_pow_six hb_lo hb_hi
  rw [← card_finIntervalLinearizations_eq] at hprod6
  -- Inject `Z' = finIntervalLinearizations (fun i ↦ i) (fun i ↦ b i)` into `linearizations G s`!
  set Z' := finIntervalLinearizations (fun i : Fin k ↦ (i.1 : ℝ)) (fun i : Fin k ↦ (b i : ℝ))
  have hZ'_le_ell : Z'.card ≤ numLinearizations G s := by
    have hlin_L' : ∀ L' ∈ Z',
        ∃ L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s},
          L ∈ linearizations G s ∧
          ∀ i j : Fin k, i < j →
            L.symm ⟨(e (L' i)).1, fun hs ↦ by
              have hp : (st.pushTime s).isSome := hs ▸ (Finset.mem_filter.mp (e (L' i)).2).2
              rw [hinv.source_unpushed] at hp; simp at hp⟩ <
            L.symm ⟨(e (L' j)).1, fun hs ↦ by
              have hp : (st.pushTime s).isSome := hs ▸ (Finset.mem_filter.mp (e (L' j)).2).2
              rw [hinv.source_unpushed] at hp; simp at hp⟩ := by
      intro L' hL'
      rw [mem_finIntervalLinearizations_iff, realizesFinOrder_iff] at hL'
      obtain ⟨r', hr'_bd, hr'_mono⟩ := hL'
      have hall_disc : ∀ v : V, st.dist v ≠ ⊤ := fun v htop ↦ by
        have := hinv.popped_dist v (hall v); rw [htop] at this; cases this
      let par : {v : V // v ≠ s} → V := fun v ↦
        Classical.choose (hinv.tree_spec v.1 v.2 (hall_disc v.1))
      have hpar_spec : ∀ v : {v : V // v ≠ s},
          st.parent v.1 = some (par v) ∧ G.Adj (par v) v.1 ∧
          (∀ a, st.pushTime v.1 = some a →
            st.chainHead v.1 = v.1 ∧ st.chainOffset v.1 = 0 ∧
            (st.chainHead (par v) = s ∨
              ∃ bp, st.popTime (st.chainHead (par v)) = some bp ∧ bp ≤ a)) ∧
          (st.pushTime v.1 = none →
            hopDist G s v.1 = hopDist G s (par v) + 1 ∧
            st.chainHead v.1 = st.chainHead (par v) ∧
            st.chainOffset v.1 = st.chainOffset (par v) + 1 ∧
            st.chainOffset v.1 < Fintype.card V) := fun v ↦ by
        have hs := Classical.choose_spec (hinv.tree_spec v.1 v.2 (hall_disc v.1))
        exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1, fun hn ↦
          let t := hs.2.2.2.2.2 hn; ⟨t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩⟩
      -- Assign integer rank `0` to `s`, `(L'.symm (e.symm ⟨h, _⟩)).1 + 1` to `h ∈ S_comp`,
      -- plus `chainOffset v / (|V| + 1)`!
      let headRank (h : V) : ℕ :=
        if hh : h ∈ S_comp then (L'.symm (e.symm ⟨h, hh⟩)).1 + 1 else 0
      let rk (v : V) : ℝ :=
        (headRank (st.chainHead v) : ℝ) +
          (st.chainOffset v : ℝ) / ((Fintype.card V : ℝ) + 1)
      have hrk_s : rk s = 0 := by
        have hs_not : s ∉ S_comp := by simp [S_comp, hinv.source_unpushed]
        simp [rk, headRank, hinv.source_chain.1, hinv.source_chain.2, hs_not]
      have hrk_nn : ∀ v, 0 ≤ rk v := fun _ ↦ by dsimp only [rk]; positivity
      have hrk_lt : ∀ v : {v : V // v ≠ s}, rk (par v) < rk v.1 := fun v ↦ by
        obtain ⟨_, _, hpush_v, hskip_v⟩ := hpar_spec v
        cases hpv : st.pushTime v.1 with
        | none =>
          obtain ⟨_, hhead, hoff, _⟩ := hskip_v hpv
          dsimp only [rk]
          rw [hhead, hoff]
          have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
          have hlt : (st.chainOffset (par v) : ℝ) / ((Fintype.card V : ℝ) + 1) <
              ((st.chainOffset (par v) + 1 : ℕ) : ℝ) / ((Fintype.card V : ℝ) + 1) := by
            apply div_lt_div_of_pos_right _ hpos
            exact_mod_cast Nat.lt_succ_self _
          linarith
        | some a_v =>
          obtain ⟨hhead_v, hoff_v, hhead_p⟩ := hpush_v a_v hpv
          have hv_in : v.1 ∈ S_comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpv]⟩
          have hoff_p_lt : st.chainOffset (par v) < Fintype.card V := by
            by_cases hps : par v = s
            · rw [hps, hinv.source_chain.2]; exact Fintype.card_pos_iff.mpr ⟨s⟩
            · cases hpp : st.pushTime (par v) with
              | none => exact (hpar_spec ⟨par v, hps⟩).2.2.2 hpp |>.2.2.2
              | some ap =>
                rw [((hpar_spec ⟨par v, hps⟩).2.2.1 ap hpp).2.1]
                exact Fintype.card_pos_iff.mpr ⟨s⟩
          have hfrac_lt : (st.chainOffset (par v) : ℝ) / ((Fintype.card V : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            have : (st.chainOffset (par v) : ℝ) < (Fintype.card V : ℝ) := by
              exact_mod_cast hoff_p_lt
            linarith
          have hhr_lt : headRank (st.chainHead (par v)) < headRank v.1 := by
            rcases hhead_p with hs_eq | ⟨bp, hbp, hbp_le⟩
            · have hs_not : s ∉ S_comp := by simp [S_comp, hinv.source_unpushed]
              simp only [headRank, hs_eq, hs_not, hv_in, ↓reduceDIte]
              omega
            · set h := st.chainHead (par v)
              have hh_pop : (st.popTime h).isSome := by simp [hbp]
              have hh_push : (st.pushTime h).isSome := ((hinv.popTime_iff h).mp hh_pop).1
              have hh_in : h ∈ S_comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_push⟩
              simp only [headRank, hh_in, hv_in, ↓reduceDIte]
              -- `r' (e.symm h) ≤ b (e.symm h) = bp ≤ a_v = (e.symm v).1 ≤ r' (e.symm v)`!
              have hbh : b (e.symm ⟨h, hh_in⟩) = bp := by
                simp only [b, Equiv.apply_symm_apply, hbp, Option.getD_some]
              have hav : (e.symm ⟨v.1, hv_in⟩).1 = a_v := by
                have := he_push (e.symm ⟨v.1, hv_in⟩)
                simp only [Equiv.apply_symm_apply, hpv, Option.getD_some] at this
                exact this.symm
              have hne_hv : e.symm ⟨h, hh_in⟩ ≠ e.symm ⟨v.1, hv_in⟩ := by
                intro heq
                have hhv : h = v.1 := congrArg Subtype.val (e.symm.injective heq)
                rw [hhv] at hbp
                have := (hinv.popTime_bounds v.1 a_v bp hpv hbp).1
                omega
              have hr_le : r' (e.symm ⟨h, hh_in⟩) ≤ r' (e.symm ⟨v.1, hv_in⟩) := by
                have h1 := (hr'_bd (e.symm ⟨h, hh_in⟩)).2
                have h2 := (hr'_bd (e.symm ⟨v.1, hv_in⟩)).1
                rw [hbh] at h1; rw [hav] at h2
                have h3 : (bp : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast hbp_le
                linarith
              have hr_ne : r' (e.symm ⟨h, hh_in⟩) ≠ r' (e.symm ⟨v.1, hv_in⟩) := fun heq ↦ by
                have h1 : r' (L' (L'.symm (e.symm ⟨h, hh_in⟩))) =
                    r' (L' (L'.symm (e.symm ⟨v.1, hv_in⟩))) := by simpa using heq
                exact hne_hv (L'.symm.injective (hr'_mono.injective h1))
              have hidx_lt : L'.symm (e.symm ⟨h, hh_in⟩) < L'.symm (e.symm ⟨v.1, hv_in⟩) := by
                by_contra hnot; push Not at hnot
                have hge := hr'_mono.monotone hnot
                simp only [Equiv.apply_symm_apply] at hge
                exact (not_le_of_gt (lt_of_le_of_ne hr_le hr_ne)) hge
              have hnat : (L'.symm (e.symm ⟨h, hh_in⟩)).1 < (L'.symm (e.symm ⟨v.1, hv_in⟩)).1 :=
                hidx_lt
              omega
          dsimp only [rk]
          rw [hhead_v, hoff_v]
          have hhr_R : (headRank (st.chainHead (par v)) : ℝ) + 1 ≤ (headRank v.1 : ℝ) := by
            exact_mod_cast (by omega : headRank (st.chainHead (par v)) + 1 ≤ headRank v.1)
          simp only [Nat.cast_zero, zero_div, add_zero]
          linarith
      -- `rk` is injective on `V`!
      have hrk_inj : Function.Injective rk := by
        intro x y hxy
        have hoff_lt : ∀ z : V, st.chainOffset z < Fintype.card V := fun z ↦ by
          by_cases hzs : z = s
          · rw [hzs, hinv.source_chain.2]; exact Fintype.card_pos_iff.mpr ⟨s⟩
          · cases hpz : st.pushTime z with
            | none => exact (hpar_spec ⟨z, hzs⟩).2.2.2 hpz |>.2.2.2
            | some az =>
              rw [((hpar_spec ⟨z, hzs⟩).2.2.1 az hpz).2.1]
              exact Fintype.card_pos_iff.mpr ⟨s⟩
        -- Scale by `|V| + 1` to get `headRank * (|V| + 1) + offset` equality in `ℕ`!
        have hsc : headRank (st.chainHead x) * (Fintype.card V + 1) + st.chainOffset x =
            headRank (st.chainHead y) * (Fintype.card V + 1) + st.chainOffset y := by
          have hpos : ((Fintype.card V : ℝ) + 1) ≠ 0 := by positivity
          have hmul : rk x * ((Fintype.card V : ℝ) + 1) = rk y * ((Fintype.card V : ℝ) + 1) :=
            congrArg (· * ((Fintype.card V : ℝ) + 1)) hxy
          dsimp only [rk] at hmul
          rw [add_mul, add_mul, div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at hmul
          exact_mod_cast hmul
        have hox := hoff_lt x
        have hoy := hoff_lt y
        have hoff_eq : st.chainOffset x = st.chainOffset y := by
          have hmod := congrArg (· % (Fintype.card V + 1)) hsc
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          exact hmod
        have hhr_eq : headRank (st.chainHead x) = headRank (st.chainHead y) := by
          have h1 : headRank (st.chainHead x) * (Fintype.card V + 1) =
              headRank (st.chainHead y) * (Fintype.card V + 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) h1
        have hhead_eq : st.chainHead x = st.chainHead y := by
          have hhead_in : ∀ z : V, st.chainHead z = s ∨ st.chainHead z ∈ S_comp := by
            intro z
            suffices ∀ o (z : V), st.chainOffset z = o →
                st.chainHead z = s ∨ st.chainHead z ∈ S_comp from
              this _ z rfl
            intro o
            induction o with
            | zero =>
              intro z ho
              by_cases hzs : z = s
              · exact Or.inl (hzs ▸ hinv.source_chain.1)
              · cases hpz : st.pushTime z with
                | none =>
                  have h1 := ((hpar_spec ⟨z, hzs⟩).2.2.2 hpz).2.2.1
                  dsimp only at h1; omega
                | some az =>
                  rw [((hpar_spec ⟨z, hzs⟩).2.2.1 az hpz).1]
                  exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpz]⟩)
            | succ o ih =>
              intro z ho
              by_cases hzs : z = s
              · rw [hzs, hinv.source_chain.2] at ho; omega
              · cases hpz : st.pushTime z with
                | some az =>
                  rw [((hpar_spec ⟨z, hzs⟩).2.2.1 az hpz).2.1] at ho; omega
                | none =>
                  obtain ⟨_, hhz, hoz, _⟩ := (hpar_spec ⟨z, hzs⟩).2.2.2 hpz
                  dsimp only at hhz hoz
                  rw [hhz]
                  exact ih (par ⟨z, hzs⟩) (by omega)
          rcases hhead_in x with hx_s | hx_S <;> rcases hhead_in y with hy_s | hy_S
          · exact hx_s.trans hy_s.symm
          · have hs_not : s ∉ S_comp := by simp [S_comp, hinv.source_unpushed]
            simp only [headRank, hx_s, hs_not, hy_S, ↓reduceDIte] at hhr_eq
            omega
          · have hs_not : s ∉ S_comp := by simp [S_comp, hinv.source_unpushed]
            simp only [headRank, hy_s, hs_not, hx_S, ↓reduceDIte] at hhr_eq
            omega
          · simp only [headRank, hx_S, hy_S, ↓reduceDIte] at hhr_eq
            have h1 : L'.symm (e.symm ⟨st.chainHead x, hx_S⟩) =
                L'.symm (e.symm ⟨st.chainHead y, hy_S⟩) := Fin.ext (by omega)
            exact congrArg Subtype.val (e.symm.injective (L'.symm.injective h1))
        -- Same `chainHead` and `chainOffset` -> equal vertices (by bottleneck uniqueness).
        by_cases ho0 : st.chainOffset x = 0
        · have hx_eq : st.chainHead x = x := by
            by_cases hxs : x = s
            · exact hxs ▸ hinv.source_chain.1
            · cases hpx : st.pushTime x with
              | none =>
                have h1 := ((hpar_spec ⟨x, hxs⟩).2.2.2 hpx).2.2.1
                dsimp only at h1; omega
              | some ax => exact ((hpar_spec ⟨x, hxs⟩).2.2.1 ax hpx).1
          have hy_eq : st.chainHead y = y := by
            by_cases hys : y = s
            · exact hys ▸ hinv.source_chain.1
            · cases hpy : st.pushTime y with
              | none =>
                have h1 := ((hpar_spec ⟨y, hys⟩).2.2.2 hpy).2.2.1
                dsimp only at h1; omega
              | some ay => exact ((hpar_spec ⟨y, hys⟩).2.2.1 ay hpy).1
          rw [← hx_eq, ← hy_eq, hhead_eq]
        · have hhop_bot : ∀ (o : ℕ) (z : V), st.chainOffset z = o → 0 < o →
              IsBottleneckVertex G s z ∧
                hopDist G s z = hopDist G s (st.chainHead z) + o := by
            intro o
            induction o with
            | zero => intro _ _ h0; omega
            | succ o ih =>
              intro z ho _
              have hzs : z ≠ s := fun h ↦ by rw [h, hinv.source_chain.2] at ho; omega
              have hpz : st.pushTime z = none := by
                cases h : st.pushTime z with
                | none => rfl
                | some az => rw [((hpar_spec ⟨z, hzs⟩).2.2.1 az h).2.1] at ho; omega
              have hbz : IsBottleneckVertex G s z :=
                ((Classical.choose_spec (hinv.tree_spec z hzs (hall_disc z))).2.2.2.2.2 hpz).2.1
              obtain ⟨hhop_step, hhz, hoz, _⟩ := (hpar_spec ⟨z, hzs⟩).2.2.2 hpz
              dsimp only at hhop_step hhz hoz
              refine ⟨hbz, ?_⟩
              cases o with
              | zero =>
                have hp0 : st.chainOffset (par ⟨z, hzs⟩) = 0 := by omega
                have hpeq : st.chainHead (par ⟨z, hzs⟩) = par ⟨z, hzs⟩ := by
                  by_cases hps : par ⟨z, hzs⟩ = s
                  · rw [hps]; exact hinv.source_chain.1
                  · cases hpp : st.pushTime (par ⟨z, hzs⟩) with
                    | none =>
                      have h1 := ((hpar_spec ⟨par ⟨z, hzs⟩, hps⟩).2.2.2 hpp).2.2.1
                      dsimp only at h1; omega
                    | some ap => exact ((hpar_spec ⟨par ⟨z, hzs⟩, hps⟩).2.2.1 ap hpp).1
                rw [hhz, hpeq]
                exact hhop_step
              | succ o' =>
                obtain ⟨_, hhp⟩ := ih (par ⟨z, hzs⟩) (by omega) (by omega)
                rw [hhz]
                omega
          obtain ⟨_, hhx⟩ := hhop_bot (st.chainOffset x) x rfl (by omega)
          obtain ⟨hby, hhy⟩ := hhop_bot (st.chainOffset y) y rfl (by omega)
          exact eq_of_isBottleneckVertex G hby (by rw [hhx, hhy, hhead_eq, hoff_eq])
      let M : ℝ := (Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ rk) + 1
      have hM : ∀ v, rk v < M := fun v ↦
        lt_add_of_le_of_pos (Finset.le_sup' rk (Finset.mem_univ v)) zero_lt_one
      obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
        spDist_eq_rank_of_arborescence G par (fun v ↦ (hpar_spec v).2.1) rk hrk_s hrk_nn hrk_lt M hM
      have hdist' : HasDistinctDists G w' s := HasDistinctDists.mk G fun a b hab ↦ by
        dsimp only at hab; rw [hw'_dist a, hw'_dist b] at hab; exact hrk_inj hab
      refine ⟨distOrder G hdist',
        (mem_linearizations_iff G s _).mpr
          ((isLinearization_iff G).mpr ⟨w', hw'_pos, hdist', distOrder_spec G hdist'⟩),
        fun i j hij ↦ ?_⟩
      by_contra hnot; push Not at hnot
      have hge := (IsDistOrder.strictMono G (distOrder_spec G hdist')).monotone hnot
      simp only [Equiv.apply_symm_apply, hw'_dist] at hge
      have hri : rk (e (L' i)).1 = (i.1 + 1 : ℝ) := by
        have h1 : (e (L' i)).1 ∈ S_comp := (e (L' i)).2
        have hne : (e (L' i)).1 ≠ s := fun hs ↦ by
          have hp := (Finset.mem_filter.mp h1).2; rw [hs, hinv.source_unpushed] at hp; simp at hp
        cases hp : st.pushTime (e (L' i)).1 with
        | none => have := (Finset.mem_filter.mp h1).2; simp [hp] at this
        | some a =>
          obtain ⟨hh, ho, _⟩ := (hpar_spec ⟨(e (L' i)).1, hne⟩).2.2.1 a hp
          dsimp only [rk]
          rw [hh, ho]
          simp [headRank, h1]
      have hrj : rk (e (L' j)).1 = (j.1 + 1 : ℝ) := by
        have h1 : (e (L' j)).1 ∈ S_comp := (e (L' j)).2
        have hne : (e (L' j)).1 ≠ s := fun hs ↦ by
          have hp := (Finset.mem_filter.mp h1).2; rw [hs, hinv.source_unpushed] at hp; simp at hp
        cases hp : st.pushTime (e (L' j)).1 with
        | none => have := (Finset.mem_filter.mp h1).2; simp [hp] at this
        | some a =>
          obtain ⟨hh, ho, _⟩ := (hpar_spec ⟨(e (L' j)).1, hne⟩).2.2.1 a hp
          dsimp only [rk]
          rw [hh, ho]
          simp [headRank, h1]
      rw [hri, hrj] at hge
      have : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
      linarith
    let Ψ (L' : Fin k ≃ Fin k) : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} :=
      if hL' : L' ∈ Z' then Classical.choose (hlin_L' L' hL') else (Fintype.equivFin _).symm
    rw [numLinearizations_eq]
    refine Finset.card_le_card_of_injOn Ψ ?_ ?_
    · intro L' hL'
      simp only [Finset.mem_coe] at hL' ⊢
      simp only [Ψ, hL', ↓reduceDIte]
      exact (Classical.choose_spec (hlin_L' L' hL')).1
    · intro L₁ hL₁ L₂ hL₂ heq
      simp only [Finset.mem_coe] at hL₁ hL₂
      have hm1 := (Classical.choose_spec (hlin_L' L₁ hL₁)).2
      have hm2 := (Classical.choose_spec (hlin_L' L₂ hL₂)).2
      have hψ1 : Ψ L₁ = Classical.choose (hlin_L' L₁ hL₁) := by simp [Ψ, hL₁]
      have hψ2 : Ψ L₂ = Classical.choose (hlin_L' L₂ hL₂) := by simp [Ψ, hL₂]
      rw [← hψ1, heq, hψ2] at hm1
      have hcomp : StrictMono (L₁.trans L₂.symm) := fun a b hab ↦ by
        by_contra hnot; push Not at hnot
        rcases eq_or_lt_of_le hnot with heq' | hlt'
        · have := congrArg L₂ heq'; simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
          exact (ne_of_lt hab) (L₁.injective this.symm)
        · have h1 := hm1 a b hab
          have h2 := hm2 (L₂.symm (L₁ b)) (L₂.symm (L₁ a)) hlt'
          simp only [Equiv.apply_symm_apply] at h2
          exact (not_lt_of_gt h1) h2
      apply Equiv.ext
      intro i
      have hid := strictMono_fin_eq_id hcomp i
      have := congrArg L₂ hid
      simpa using this
  -- Convert `∏ (b i - i) ≤ ℓ^6` into `∑ Nat.log 2 (b'_v - a'_v) ≤ 11 * Nat.log 2 ℓ`!
  have hprod_S : ∏ v ∈ S_comp, ((st.popTime v).getD 0 - (st.pushTime v).getD 0) ≤
      numLinearizations G s ^ 6 := by
    have hbij : ∏ v ∈ S_comp, ((st.popTime v).getD 0 - (st.pushTime v).getD 0) =
        ∏ i : Fin k, (b i - i.1) := by
      symm
      refine Finset.prod_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2)
        (fun i j _ _ h ↦ e.injective (Subtype.ext h))
        (fun v hv ↦ ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩)
        (fun i _ ↦ by dsimp only [b]; rw [he_push i])
    rw [hbij]
    exact hprod6.trans (Nat.pow_le_pow_left hZ'_le_ell 6)
  have hpow_sum : 2 ^ (∑ v ∈ S_comp, Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0)) ≤
      numLinearizations G s ^ 6 := by
    calc 2 ^ (∑ v ∈ S_comp, Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0))
        = ∏ v ∈ S_comp, 2 ^ (Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ v ∈ S_comp, ((st.popTime v).getD 0 - (st.pushTime v).getD 0) := by
          refine Finset.prod_le_prod fun v hv ↦ ?_
          have hlt := (hts ⟨v, hv⟩).1
          dsimp only at hlt
          exact Nat.pow_log_le_self 2 (by omega)
      _ ≤ numLinearizations G s ^ 6 := hprod_S
  set S_log := ∑ v ∈ S_comp, Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0)
  have hell_ge1 : 1 ≤ numLinearizations G s := numLinearizations_pos G hreach
  by_cases hell1 : numLinearizations G s = 1
  · rw [hell1] at hpow_sum ⊢
    have hS0 : S_log = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ S_log := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ S_log := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hS0]
  · have hell_ge2 : 2 ≤ numLinearizations G s := by omega
    have hlog_ge1 : 1 ≤ Nat.log 2 (numLinearizations G s) :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hell_ge2)
    have hlt_pow : numLinearizations G s < 2 ^ (Nat.log 2 (numLinearizations G s) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have hlt6 : numLinearizations G s ^ 6 <
        2 ^ (6 * (Nat.log 2 (numLinearizations G s) + 1)) := by
      calc numLinearizations G s ^ 6
          < (2 ^ (Nat.log 2 (numLinearizations G s) + 1)) ^ 6 :=
            Nat.pow_lt_pow_left hlt_pow (by omega)
        _ = 2 ^ (6 * (Nat.log 2 (numLinearizations G s) + 1)) := by rw [← pow_mul, mul_comm]
    have hS_lt : S_log < 6 * (Nat.log 2 (numLinearizations G s) + 1) :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow_sum hlt6)
    omega

end CompressedDijkstra

end Papers.arxiv_2504_17327
