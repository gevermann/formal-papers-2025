module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13869.SpiraSearch

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Correctness and Running Time of `ClusterOrCycle` (`arXiv:2507.13869`)

Proves tree-path reconstruction, acyclicity of the shortest-path parent tree, full correctness,
and `O(|CL_V(u)| log n)` running time for Algorithm 2 (`ClusterOrCycle(u)`, Lemma
`L-ClusterOrCycle`, `main.tex:385-386`), unconditionally under standard Lean axioms.

## Main results

- `clusterOrCycle_tree_path`: exact distances and shortest-path parent tree on discovered vertices.
- `clusterOrCycle_cycle_sound`: soundness of any cycle triplet returned by `ClusterOrCycle(u)`.
- `clusterOrCycle_acyclic`: Clause 1 of Lemma `L-ClusterOrCycle` (acyclic `CL(u)`).
- `clusterOrCycle_ball_cycle`: Clause 2a of Lemma `L-ClusterOrCycle` (`CL_{≤R}(u)` has a cycle).
- `clusterOrCycle_openBall_covered`: Clause 2b of Lemma `L-ClusterOrCycle` (acyclic `CL_{<r}(u)`).
- `clusterOrCycle_time_le`: `O(|CL_V(u)| log n)` running time bound.
- `clusterOrCycle_lemma`: combined statement of Lemma `L-ClusterOrCycle` (`main.tex:385-386`).
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib.Algorithms.Lean

universe u

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Reconstruct a simple shortest path from `u` to `v ∈ st.discovered` inside `CL_{≤lastKey}(u)`
whose last edge agrees with `st.parent v`. -/
private lemma exists_tree_path_of_spira {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} {u : V} {st : ClusterState V}
    (hinv : SpiraInv W H init u st) :
    ∀ v ∈ st.discovered,
      ∃ p : W.graph.Walk u v,
        p.IsPath ∧
        walkLength W.weight p = vertexDist W.graph W.weight u v ∧
        (∀ x y : V, s(x, y) ∈ p.edges → (clusterBallGraph W H u st.lastKey).Adj x y) ∧
        (∀ a : V, ∀ (ha : W.graph.Adj a v) (q₀ : W.graph.Walk u a),
          p = q₀.concat ha → st.parent v = some a) := by
  classical
  have hgen : ∀ (m : ℕ) (v : V), v ∈ st.discovered →
      (st.discovered.filter fun x ↦
        vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u v).card ≤ m →
      ∃ p : W.graph.Walk u v,
        p.IsPath ∧
        walkLength W.weight p = vertexDist W.graph W.weight u v ∧
        (∀ x y : V, s(x, y) ∈ p.edges → (clusterBallGraph W H u st.lastKey).Adj x y) ∧
        (∀ a : V, ∀ (ha : W.graph.Adj a v) (q₀ : W.graph.Walk u a),
          p = q₀.concat ha → st.parent v = some a) := by
    intro m
    induction m with
    | zero =>
      intro v hv hcard
      by_cases hvu : v = u
      · subst hvu
        refine ⟨.nil, .nil, by simp [vertexDist_self W.weight_nonneg], fun _ _ h ↦ by simp at h,
          fun a ha q₀ heq ↦ ?_⟩
        have := congrArg Walk.length heq
        simp at this
      · exfalso
        obtain ⟨p, hp_mem, _, hdart, hdist⟩ := hinv.parent_tree v hv hvu
        have hlt : vertexDist W.graph W.weight u p < vertexDist W.graph W.weight u v := by
          linarith [W.weight_pos (isClusterDart_iff.mp hdart).1]
        have hpos : 0 < (st.discovered.filter fun x ↦
            vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u v).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hlt⟩⟩
        omega
    | succ m ih =>
      intro v hv hcard
      by_cases hvu : v = u
      · subst hvu
        refine ⟨.nil, .nil, by simp [vertexDist_self W.weight_nonneg], fun _ _ h ↦ by simp at h,
          fun a ha q₀ heq ↦ ?_⟩
        have := congrArg Walk.length heq
        simp at this
      · obtain ⟨p, hp_mem, hpar, hdart, hdist⟩ := hinv.parent_tree v hv hvu
        have hadj_pv : W.graph.Adj p v := (isClusterDart_iff.mp hdart).1
        have hlt : vertexDist W.graph W.weight u p < vertexDist W.graph W.weight u v := by
          linarith [W.weight_pos hadj_pv]
        have hssub : (st.discovered.filter fun x ↦
            vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u p) ⊂
            (st.discovered.filter fun x ↦
            vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hlt⟩
          · have hmem : p ∈ st.discovered.filter fun x ↦
                vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u v :=
              Finset.mem_filter.mpr ⟨hp_mem, hlt⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hcard_p : (st.discovered.filter fun x ↦
            vertexDist W.graph W.weight u x < vertexDist W.graph W.weight u p).card ≤ m := by
          have := Finset.card_lt_card hssub; omega
        obtain ⟨q, -, hq_len, hq_ball, -⟩ := ih p hp_mem hcard_p
        let p' : W.graph.Walk u v := q.concat hadj_pv
        have hp'_len : walkLength W.weight p' = vertexDist W.graph W.weight u v := by
          dsimp only [p']
          rw [Walk.concat_eq_append, walkLength_append, walkLength_toWalk, hq_len, hdist]
        have hp'_path : p'.IsPath := isPath_of_walkLength_eq_vertexDist hp'_len
        refine ⟨p', hp'_path, hp'_len, ?_, ?_⟩
        · intro x y hxy
          dsimp only [p'] at hxy
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hxy
          rcases hxy with hq_mem | heq
          · exact hq_ball x y hq_mem
          · have hkey_le := hinv.parent_key_le v hv p hpar
            rw [Sym2.eq_iff] at heq
            rw [clusterBallGraph_adj_iff]
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hdart, hkey_le⟩
            · exact Or.inr ⟨hdart, hkey_le⟩
        · intro a ha q₀ heq
          have hpen : p = a := by
            have hsup := congrArg Walk.support heq
            simp only [p', Walk.support_concat] at hsup
            have hrev := congrArg List.reverse hsup
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append] at hrev
            have htail := congrArg List.tail hrev
            simp only [List.tail_cons] at htail
            have hhead := congrArg List.head? htail
            have hq_end : q.support.reverse.head? = some p := by
              rw [← List.getLast?_eq_head?_reverse,
                List.getLast?_eq_some_getLast (Walk.support_ne_nil q), Walk.getLast_support]
            have hq0_end : q₀.support.reverse.head? = some a := by
              rw [← List.getLast?_eq_head?_reverse,
                List.getLast?_eq_some_getLast (Walk.support_ne_nil q₀), Walk.getLast_support]
            rw [hq_end, hq0_end, Option.some.injEq] at hhead
            exact hhead
          subst hpen
          exact hpar
  intro v hv
  exact hgen st.discovered.card v hv (Finset.card_filter_le _ _)

/-- The parent edges of `SpiraInv` form an acyclic graph. -/
private lemma parent_edges_acyclic {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} {u : V} {st : ClusterState V}
    (hinv : SpiraInv W H init u st) :
    let T : SimpleGraph V :=
      { Adj := fun a b ↦
          a ∈ st.discovered ∧ b ∈ st.discovered ∧ (st.parent b = some a ∨ st.parent a = some b)
        symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
        loopless := ⟨fun a ⟨ha, _, h⟩ ↦ by
          rcases h with h1 | h1 <;>
          · by_cases hau : a = u
            · subst hau; rw [hinv.parent_root] at h1; cases h1
            · obtain ⟨p, _, hp, hdart, _⟩ := hinv.parent_tree a ha hau
              rw [hp, Option.some.injEq] at h1
              subst h1
              exact (isClusterDart_iff.mp hdart).1.ne rfl⟩ }
    T.IsAcyclic := by
  classical
  intro T v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
  obtain ⟨x, hx_fin, hx_max⟩ :=
    c.support.toFinset.exists_max_image (fun y ↦ vertexDist W.graph W.weight u y) hne
  have hx_mem : x ∈ c.support := List.mem_toFinset.mp hx_fin
  let cr : T.Walk x x := c.rotate x hx_mem
  have hcr_cyc : cr.IsCycle := hc.rotate hx_mem
  have hcr_sup : ∀ y ∈ cr.support, y ∈ c.support := fun y hy ↦
    (Walk.mem_support_rotate_iff c x hx_mem).mp hy
  cases hcr_eq : cr with
  | nil => rw [hcr_eq] at hcr_cyc; exact absurd .nil hcr_cyc.not_nil
  | @cons _ y₁ _ hxy₁ p =>
    have hcr_rev_cyc : cr.reverse.IsCycle := hcr_cyc.reverse
    cases hrev_eq : cr.reverse with
    | nil => rw [hrev_eq] at hcr_rev_cyc; exact absurd .nil hcr_rev_cyc.not_nil
    | @cons _ y₂ _ hxy₂ p' =>
      have hy₁_sup : y₁ ∈ c.support := hcr_sup y₁ (by rw [hcr_eq]; simp)
      have hy₂_sup : y₂ ∈ c.support := hcr_sup y₂ (by
        have : y₂ ∈ cr.reverse.support := by rw [hrev_eq]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at this)
      have hle₁ : vertexDist W.graph W.weight u y₁ ≤ vertexDist W.graph W.weight u x :=
        hx_max y₁ (List.mem_toFinset.mpr hy₁_sup)
      have hle₂ : vertexDist W.graph W.weight u y₂ ≤ vertexDist W.graph W.weight u x :=
        hx_max y₂ (List.mem_toFinset.mpr hy₂_sup)
      have hpar_of_le : ∀ {y : V}, T.Adj x y →
          vertexDist W.graph W.weight u y ≤ vertexDist W.graph W.weight u x →
          st.parent x = some y := by
        intro y ⟨hx_d, hy_d, hor⟩ hle
        rcases hor with hpy | hpx
        · exfalso
          have hyu : y ≠ u := fun h ↦ by subst h; rw [hinv.parent_root] at hpy; cases hpy
          obtain ⟨p0, _, hp0, hdart, hdist⟩ := hinv.parent_tree y hy_d hyu
          rw [hpy, Option.some.injEq] at hp0
          subst hp0
          linarith [W.weight_pos (isClusterDart_iff.mp hdart).1]
        · exact hpx
      have h1 : st.parent x = some y₁ := hpar_of_le hxy₁ hle₁
      have h2 : st.parent x = some y₂ := hpar_of_le hxy₂ hle₂
      have hy12 : y₁ = y₂ := Option.some.inj (h1.symm.trans h2)
      subst hy12
      have hlen3 : 3 ≤ cr.length := hcr_cyc.three_le_length
      have hnd : cr.edges.Nodup := hcr_cyc.isTrail.edges_nodup
      have hfirst : cr.edges = s(x, y₁) :: p.edges := by rw [hcr_eq, Walk.edges_cons]
      have hlast_mem : s(x, y₁) ∈ p.edges := by
        have hrev_edges : cr.edges.reverse = s(x, y₁) :: p'.edges := by
          rw [← Walk.edges_reverse, hrev_eq, Walk.edges_cons]
        have h1' : (s(x, y₁) :: p.edges).reverse = s(x, y₁) :: p'.edges := by
          rw [← hfirst, hrev_edges]
        rw [List.reverse_cons] at h1'
        cases hp_rev : p.edges.reverse with
        | nil =>
          have hp_nil : p.edges = [] := List.reverse_eq_nil_iff.mp hp_rev
          have hplen : p.length = 0 := by rw [← Walk.length_edges, hp_nil]; rfl
          have hcr_len : cr.length = p.length + 1 := by rw [hcr_eq]; simp
          omega
        | cons e es =>
          rw [hp_rev, List.cons_append, List.cons.injEq] at h1'
          have : e ∈ p.edges.reverse := by rw [hp_rev]; exact List.mem_cons_self
          rw [List.mem_reverse, h1'.1] at this
          exact this
      rw [hfirst, List.nodup_cons] at hnd
      exact hnd.1 hlast_mem

/-- Helper: any detected cycle witness under `SpiraInv` reconstructs a genuine simple cycle in
`clusterBallGraph W H u st.lastKey` of length at most `tr.bound`. -/
private lemma spira_cycle_in_ball {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} {u : V} {st : ClusterState V}
    (hinv : SpiraInv W H init u st) {tr : CycleTriplet V} (htr : st.cycleFound = some tr) :
    tr.root = u ∧
    tr.bound ≤ 2 * st.lastKey ∧
    ∃ c : W.graph.Walk tr.snd tr.snd,
      c.IsCycle ∧
      walkLength W.weight c ≤ tr.bound ∧
      ∀ x y : V, s(x, y) ∈ c.edges → (clusterBallGraph W H u st.lastKey).Adj x y := by
  obtain ⟨hroot, hfst_d, hsnd_d, hdart, hpar1, hpar2, hkey_le, hbound⟩ := hinv.cycle_spec tr htr
  have hsnd_le : vertexDist W.graph W.weight u tr.snd ≤ st.lastKey :=
    hinv.dist_le_lastKey tr.snd hsnd_d
  obtain ⟨p₁, hp₁_path, hp₁_len, hp₁_ball, hp₁_last⟩ := exists_tree_path_of_spira hinv tr.fst hfst_d
  obtain ⟨p₂, hp₂_path, hp₂_len, hp₂_ball, hp₂_last⟩ := exists_tree_path_of_spira hinv tr.snd hsnd_d
  have hnot₁ : s(tr.fst, tr.snd) ∉ p₁.edges :=
    not_mem_edges_of_isPath_last_ne hp₁_path fun a ha q₀ heq hcontra ↦
      hpar1 (hcontra ▸ hp₁_last a ha q₀ heq)
  have hnot₂ : s(tr.fst, tr.snd) ∉ p₂.edges := by
    rw [Sym2.eq_swap]
    exact not_mem_edges_of_isPath_last_ne hp₂_path fun a ha q₀ heq hcontra ↦
      hpar2 (hcontra ▸ hp₂_last a ha q₀ heq)
  obtain ⟨c, hc_cyc, hc_len, hc_edges⟩ :=
    exists_cycle_of_two_paths_and_edge (isClusterDart_iff.mp hdart).1 p₁ p₂ hnot₁ hnot₂
  refine ⟨hroot, by linarith, c, hc_cyc, by linarith, fun x y hxy ↦ ?_⟩
  rcases hc_edges s(x, y) hxy with heq | hp1 | hp2
  · rw [Sym2.eq_iff] at heq
    rw [clusterBallGraph_adj_iff]
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hdart, hkey_le⟩
    · exact Or.inr ⟨hdart, hkey_le⟩
  · exact hp₁_ball x y hp1
  · exact hp₂_ball x y hp2

/-- Helper: if `st.cycleFound = some tr` under `SpiraInv`, then `CL_{≤st.lastKey}(u)` is not
acyclic. -/
private lemma not_isAcyclic_clusterBall_of_cycleFound {k : ℕ} {W : WeightedGraph V}
    {H : VertexHierarchy V k} {init : InitializedGraph W H} {u : V} {st : ClusterState V}
    (hinv : SpiraInv W H init u st) {tr : CycleTriplet V} (htr : st.cycleFound = some tr) :
    ¬ (clusterBallGraph W H u st.lastKey).IsAcyclic := by
  intro hacyc
  obtain ⟨_, _, c, hc_cyc, _, hc_ball⟩ := spira_cycle_in_ball hinv htr
  have hmem : ∀ e ∈ c.edges, e ∈ (clusterBallGraph W H u st.lastKey).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact hc_ball x y he
  exact hacyc (c.transfer (clusterBallGraph W H u st.lastKey) hmem)
    ((Walk.isCycle_transfer hmem).mpr hc_cyc)

/-- Master invariant + termination + time theorem for `clusterLoop` and `clusterOrCycle`. -/
private lemma clusterOrCycle_final_inv {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) (u : V) :
    let stFinal := clusterFinalState init u
    SpiraInv W H init u stFinal ∧
    (stFinal.cycleFound.isSome ∨
      (stFinal.discovered.filter fun v ↦ (stFinal.heap v).isSome) = ∅) ∧
    (clusterOrCycle init u).time ≤
      32 * (clusterVertices W H u).card * logBound (Fintype.card V) := by
  classical
  set st0 := clusterInitialState u
  obtain ⟨h0_disc, h0_dist, h0_par, h0_cur, h0_heap, h0_back, h0_lk, h0_cyc⟩ :=
    clusterInitialState_fields u
  have hst1 := relaxNext_preserves_inv hinit (u := u) (v := u) (st := st0) h0_cyc
    ⟨h0_disc.symm ▸ Finset.mem_singleton_self u,
      h0_disc.symm ▸ Finset.singleton_subset_iff.mpr (self_mem_clusterVertices u),
      h0_back.symm ▸ Finset.empty_subset _,
      fun x ↦ by
        rw [h0_dist, h0_disc]; simp only [Finset.mem_singleton]
        split_ifs with hx
        · subst hx; simp [vertexDist_self W.weight_nonneg]
        · rfl,
      by rw [h0_par],
      fun _ _ ↦ by rw [h0_par],
      fun x hx hxu ↦ absurd (Finset.mem_singleton.mp (h0_disc ▸ hx)) hxu,
      fun _ _ _ h ↦ (by rw [h0_par] at h; cases h),
      fun x hx ↦ (by
        have hxu : x = u := Finset.mem_singleton.mp (h0_disc ▸ hx)
        rw [h0_lk, hxu, vertexDist_self W.weight_nonneg]),
      (by rw [h0_lk]),
      fun _ _ ↦ (by rw [h0_heap]),
      fun _ _ _ _ h ↦ (by rw [h0_heap] at h; cases h),
      fun x hx hxu ↦ absurd (Finset.mem_singleton.mp (h0_disc ▸ hx)) hxu,
      fun _ _ _ h ↦ (by rw [h0_par] at h; cases h),
      fun _ h ↦ (by rw [h0_back] at h; cases h),
      fun a b hdart hlt ↦ by
        exfalso
        rw [h0_lk] at hlt
        have h1 := vertexDist_nonneg W.weight_nonneg u a
        have h2 := W.weight_pos (isClusterDart_iff.mp hdart).1
        linarith,
      fun x _ hlt ↦ by
        exfalso; rw [h0_lk] at hlt; linarith [vertexDist_nonneg W.weight_nonneg u x]⟩
    (h0_disc.symm ▸ Finset.mem_singleton_self u)
    (fun _ _ hlt _ ↦ by rw [h0_cur] at hlt; simp at hlt)
    (fun j hj _ hdart_j ↦ by
      rw [h0_lk]
      linarith [vertexDist_nonneg W.weight_nonneg u u,
        W.weight_pos (isClusterDart_iff.mp hdart_j).1])
  rcases hst1 with ⟨hinv1, hdisc1, hback1, _, _, htm1⟩
  have hfix_cyc : ∀ (s : ClusterState V) (n : ℕ), s.cycleFound.isSome →
      (clusterLoop init u n s).ret = s ∧ (clusterLoop init u n s).time = 0 := by
    intro s n
    induction n with
    | zero => intro _; rw [clusterLoop_zero]; simp
    | succ n' ihn =>
      intro hs
      rw [clusterLoop_succ, clusterStep_eq_pure_of_cycleFound init u hs, pure_bind]
      exact ihn hs
  have hfix_emp : ∀ (s : ClusterState V) (n : ℕ), ¬ s.cycleFound.isSome →
      (s.discovered.filter fun v ↦ (s.heap v).isSome) = ∅ →
      (clusterLoop init u n s).ret = s ∧ (clusterLoop init u n s).time = 0 := by
    intro s n
    induction n with
    | zero => intro _ _; rw [clusterLoop_zero]; simp
    | succ n' ihn =>
      intro hs1 hs2
      rw [clusterLoop_succ, clusterStep_eq_pure_of_active_empty init u hs1 hs2, pure_bind]
      exact ihn hs1 hs2
  set M := 2 * (clusterVertices W H u).card + 1
  have hloop : ∀ (t : ℕ) (st : ClusterState V), SpiraInv W H init u st →
      let stF := (clusterLoop init u t st).ret
      SpiraInv W H init u stF ∧
      (st.discovered.card + st.backSkipped.card + t ≥ M →
        stF.cycleFound.isSome ∨ (stF.discovered.filter fun v ↦ (stF.heap v).isSome) = ∅) ∧
      (clusterLoop init u t st).time ≤
        (M - (st.discovered.card + st.backSkipped.card)) *
          (11 * logBound (Fintype.card V) + 2) := by
    intro t
    induction t with
    | zero =>
      intro st hinv
      rw [clusterLoop_zero, TimeM.ret_pure, TimeM.time_pure]
      refine ⟨hinv, fun hge ↦ ?_, Nat.zero_le _⟩
      exfalso
      have h1 : st.discovered.card ≤ (clusterVertices W H u).card := Finset.card_le_card hinv.sub_cl
      have h2 : st.backSkipped.card ≤ (clusterVertices W H u).card :=
        Finset.card_le_card (hinv.back_sub.trans hinv.sub_cl)
      omega
    | succ t ih =>
      intro st hinv
      obtain ⟨hinv', hsub_d, hsub_b, _, hstop_c, hstop_e, hact_step⟩ := clusterStep_spec hinit hinv
      obtain ⟨hinvF, htermF, htimeF⟩ := ih (clusterStep init u st).ret hinv'
      rw [clusterLoop_succ, TimeM.ret_bind, TimeM.time_bind]
      have hcard_le : st.discovered.card + st.backSkipped.card ≤
          2 * (clusterVertices W H u).card := by
        have h1 : st.discovered.card ≤ (clusterVertices W H u).card :=
          Finset.card_le_card hinv.sub_cl
        have h2 : st.backSkipped.card ≤ (clusterVertices W H u).card :=
          Finset.card_le_card (hinv.back_sub.trans hinv.sub_cl)
        omega
      by_cases hcyc : st.cycleFound.isSome
      · obtain ⟨heq, htm0⟩ := hstop_c hcyc
        obtain ⟨hret_eq, htm_eq⟩ := hfix_cyc st t hcyc
        rw [heq, htm0, hret_eq, htm_eq]
        exact ⟨hinv, fun _ ↦ Or.inl hcyc, by simp⟩
      · by_cases hemp : (st.discovered.filter fun v ↦ (st.heap v).isSome) = ∅
        · obtain ⟨heq, htm0⟩ := hstop_e hemp
          obtain ⟨hret_eq, htm_eq⟩ := hfix_emp st t hcyc hemp
          rw [heq, htm0, hret_eq, htm_eq]
          exact ⟨hinv, fun _ ↦ Or.inr hemp, by simp⟩
        · have hact_ne : (st.discovered.filter fun v ↦ (st.heap v).isSome).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨htm_step, hprog⟩ := hact_step hcyc hact_ne
          rcases hprog with hcyc' | hinc
          · obtain ⟨hret_eq, htm_eq⟩ := hfix_cyc (clusterStep init u st).ret t hcyc'
            rw [hret_eq, htm_eq, add_zero]
            refine ⟨hinv', fun _ ↦ Or.inl hcyc', ?_⟩
            have hpos_rem : 1 ≤ M - (st.discovered.card + st.backSkipped.card) := by omega
            calc (clusterStep init u st).time
                ≤ 1 * (11 * logBound (Fintype.card V) + 2) := by omega
              _ ≤ (M - (st.discovered.card + st.backSkipped.card)) *
                    (11 * logBound (Fintype.card V) + 2) := Nat.mul_le_mul_right _ hpos_rem
          · refine ⟨hinvF, fun hge ↦ htermF (by omega), ?_⟩
            have hrem_eq : M - (st.discovered.card + st.backSkipped.card) =
                (M - ((clusterStep init u st).ret.discovered.card +
                  (clusterStep init u st).ret.backSkipped.card)) + 1 := by omega
            rw [hrem_eq, add_mul, one_mul]
            omega
  obtain ⟨hinvF, htermF, htimeF⟩ := hloop (2 * Fintype.card V + 1) _ hinv1
  have hcl_le : (clusterVertices W H u).card ≤ Fintype.card V := Finset.card_le_univ _
  have hcl_pos : 1 ≤ (clusterVertices W H u).card :=
    Finset.card_pos.mpr ⟨u, self_mem_clusterVertices u⟩
  have hlog_pos : 1 ≤ logBound (Fintype.card V) := one_le_logBound _
  have hfuel : (relaxNext init u u st0).ret.discovered.card +
      (relaxNext init u u st0).ret.backSkipped.card + (2 * Fintype.card V + 1) ≥ M := by
    rw [hdisc1, hback1, h0_disc, h0_back]; dsimp only [M]; simp; omega
  refine ⟨(clusterFinalState_eq init u).symm ▸ hinvF,
    (clusterFinalState_eq init u).symm ▸ (htermF hfuel), ?_⟩
  rw [clusterOrCycle_time_eq]
  change (relaxNext init u u st0).time +
      (clusterLoop init u (2 * Fintype.card V + 1) (relaxNext init u u st0).ret).time ≤ _
  have hrem_le : M - ((relaxNext init u u st0).ret.discovered.card +
      (relaxNext init u u st0).ret.backSkipped.card) = 2 * (clusterVertices W H u).card := by
    rw [hdisc1, hback1, h0_disc, h0_back]; dsimp only [M]; simp
  rw [hrem_le] at htimeF
  have h1 : 2 * (clusterVertices W H u).card * (11 * logBound (Fintype.card V) + 2) =
      22 * ((clusterVertices W H u).card * logBound (Fintype.card V)) +
        4 * (clusterVertices W H u).card := by ring
  have h2 : (clusterVertices W H u).card ≤
      (clusterVertices W H u).card * logBound (Fintype.card V) :=
    Nat.le_mul_of_pos_right _ hlog_pos
  have h3 : logBound (Fintype.card V) ≤
      (clusterVertices W H u).card * logBound (Fintype.card V) :=
    Nat.le_mul_of_pos_left _ hcl_pos
  have h4 : 1 ≤ (clusterVertices W H u).card * logBound (Fintype.card V) :=
    le_trans hlog_pos h3
  have h5 : 32 * (clusterVertices W H u).card * logBound (Fintype.card V) =
      32 * ((clusterVertices W H u).card * logBound (Fintype.card V)) := by ring
  omega

/-- Every discovered vertex of `clusterOrCycle` has exact distance and a valid shortest-path
witness whose last edge agrees with `parent`. -/
theorem clusterOrCycle_tree_path {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) (u : V) :
    let res := (clusterOrCycle init u).ret
    res.discovered ⊆ clusterVertices W H u ∧
    (∀ v : V, res.dist v =
      if v ∈ res.discovered then some (vertexDist W.graph W.weight u v) else none) ∧
    res.parent u = none ∧
    (∀ v ∈ res.discovered,
      ∃ p : W.graph.Walk u v,
        p.IsPath ∧
        walkLength W.weight p = vertexDist W.graph W.weight u v ∧
        (∀ a : V, ∀ (ha : W.graph.Adj a v) (q₀ : W.graph.Walk u a),
          p = q₀.concat ha → res.parent v = some a)) := by
  obtain ⟨hinvF, _, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq]
  refine ⟨hinvF.sub_cl, hinvF.dist_spec, hinvF.parent_root, fun v hv ↦ ?_⟩
  obtain ⟨p, hp_path, hp_len, _, hp_last⟩ := exists_tree_path_of_spira hinvF v hv
  exact ⟨p, hp_path, hp_len, hp_last⟩

/-- Every parent pointer set by `clusterOrCycle` corresponds to a tight cluster dart between
discovered vertices. -/
theorem clusterOrCycle_parent_spec {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u v a : V}
    (hpar : (clusterOrCycle init u).ret.parent v = some a) :
    v ∈ (clusterOrCycle init u).ret.discovered ∧
    a ∈ (clusterOrCycle init u).ret.discovered ∧
    IsClusterDart W H u a v ∧
    vertexDist W.graph W.weight u a + W.weight s(a, v) = vertexDist W.graph W.weight u v := by
  obtain ⟨hinvF, _, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq] at hpar ⊢
  dsimp only at hpar ⊢
  have hv_disc : v ∈ (clusterFinalState init u).discovered := by
    by_contra hnot
    rw [hinvF.parent_not_mem v hnot] at hpar
    cases hpar
  have hvu : v ≠ u := by
    intro h
    subst h
    rw [hinvF.parent_root] at hpar
    cases hpar
  obtain ⟨p, hp_disc, hp_eq, hdart, hdist⟩ := hinvF.parent_tree v hv_disc hvu
  rw [hpar, Option.some.injEq] at hp_eq
  subst hp_eq
  exact ⟨hv_disc, hp_disc, hdart, hdist⟩

/-- Whenever `clusterOrCycle init u` returns a cycle witness `tr`, it reconstructs a genuine simple
cycle in `W.graph` of length at most `tr.bound`. -/
theorem clusterOrCycle_cycle_sound {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u : V} {tr : CycleTriplet V}
    (htr : (clusterOrCycle init u).ret.cycleFound = some tr) :
    tr.root = u ∧
    ∃ c : W.graph.Walk tr.snd tr.snd, c.IsCycle ∧ walkLength W.weight c ≤ tr.bound := by
  obtain ⟨hinvF, _, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq] at htr
  obtain ⟨hroot, _, c, hc_cyc, hc_len, _⟩ := spira_cycle_in_ball hinvF htr
  exact ⟨hroot, c, hc_cyc, hc_len⟩

/-- Clause 1 of **Lemma `L-ClusterOrCycle`** (`main.tex:385`): if `CL(u)` is acyclic, then
`ClusterOrCycle(u)` returns no cycle, discovers all vertices of `CL_V(u)`, exact distances
`δ(u, v)`, and a shortest-path tree spanning `CL_V(u)`. -/
theorem clusterOrCycle_acyclic {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u : V}
    (hacyc : (clusterGraph W H u).IsAcyclic) :
    let res := (clusterOrCycle init u).ret
    res.cycleFound = none ∧
    res.discovered = clusterVertices W H u ∧
    (∀ v ∈ clusterVertices W H u, res.dist v = some (vertexDist W.graph W.weight u v)) := by
  obtain ⟨hinvF, htermF, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq]
  set stF := clusterFinalState init u
  have hnone : stF.cycleFound = none := by
    by_contra hne
    obtain ⟨tr, htr⟩ := Option.ne_none_iff_exists'.mp hne
    exact not_isAcyclic_clusterBall_of_cycleFound hinvF htr
      (hacyc.anti (clusterBallGraph_le_clusterGraph u stF.lastKey))
  have hemp : (stF.discovered.filter fun v ↦ (stF.heap v).isSome) = ∅ := by
    rcases htermF with hsome | hemp
    · rw [hnone] at hsome; simp at hsome
    · exact hemp
  have hdisc_eq : stF.discovered = clusterVertices W H u := by
    refine Finset.Subset.antisymm hinvF.sub_cl fun x hx ↦ ?_
    by_contra hx_not
    obtain ⟨a, w', key', ha_h, _⟩ :=
      exists_heap_le_of_not_discovered hinit hinvF hnone hx hx_not
    have ha_disc : a ∈ stF.discovered := by
      by_contra hnot; rw [hinvF.heap_not_mem a hnot] at ha_h; cases ha_h
    have ha_in : a ∈ stF.discovered.filter fun v ↦ (stF.heap v).isSome :=
      Finset.mem_filter.mpr ⟨ha_disc, by simp [ha_h]⟩
    rw [hemp] at ha_in
    exact Finset.notMem_empty a ha_in
  refine ⟨hnone, hdisc_eq, fun v hv ↦ ?_⟩
  dsimp only
  rw [hinvF.dist_spec v, hdisc_eq]
  simp [hv]

/-- Clause 2a of **Lemma `L-ClusterOrCycle`** (`main.tex:385`): if `CL_{≤R}(u)` contains a cycle,
then `ClusterOrCycle(u)` returns a cycle witness `(u, v, w)` with `bound ≤ 2 * R` reconstructing
a genuine simple cycle inside `CL_{≤R}(u)` of length at most `2 * R`. -/
theorem clusterOrCycle_ball_cycle {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u : V} {R : ℝ}
    (hcyc : ¬ (clusterBallGraph W H u R).IsAcyclic) :
    ∃ tr : CycleTriplet V,
      (clusterOrCycle init u).ret.cycleFound = some tr ∧
      tr.root = u ∧
      tr.bound ≤ 2 * R ∧
      ∃ c : W.graph.Walk tr.snd tr.snd,
        c.IsCycle ∧
        walkLength W.weight c ≤ tr.bound ∧
        ∀ x y : V, s(x, y) ∈ c.edges → (clusterBallGraph W H u R).Adj x y := by
  obtain ⟨hinvF, htermF, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq]
  set stF := clusterFinalState init u
  have hsome : stF.cycleFound.isSome := by
    by_cases hcs : stF.cycleFound.isSome
    · exact hcs
    · exfalso
      have hemp : (stF.discovered.filter fun v ↦ (stF.heap v).isSome) = ∅ :=
        htermF.resolve_left hcs
      have hnone : stF.cycleFound = none := Option.not_isSome_iff_eq_none.mp hcs
      have hT_acyc := parent_edges_acyclic hinvF
      have hsub : clusterBallGraph W H u R ≤
          { Adj := fun a b ↦
              a ∈ stF.discovered ∧ b ∈ stF.discovered ∧
              (stF.parent b = some a ∨ stF.parent a = some b)
            symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
            loopless := ⟨fun a ⟨ha, _, h⟩ ↦ by
              rcases h with h1 | h1 <;>
              · by_cases hau : a = u
                · subst hau; rw [hinvF.parent_root] at h1; cases h1
                · obtain ⟨p, _, hp, hdart, _⟩ := hinvF.parent_tree a ha hau
                  rw [hp, Option.some.injEq] at h1; subst h1
                  exact (isClusterDart_iff.mp hdart).1.ne rfl⟩ } := by
        intro a b hab
        have hdart_or : IsClusterDart W H u a b ∨ IsClusterDart W H u b a :=
          clusterGraph_adj_iff.mp (clusterBallGraph_le_clusterGraph u R hab)
        have hdisc_all : ∀ x ∈ clusterVertices W H u, x ∈ stF.discovered := by
          intro x hx
          by_contra hx_not
          obtain ⟨z, _, _, hz_h, _⟩ :=
            exists_heap_le_of_not_discovered hinit hinvF hnone hx hx_not
          have hz_d : z ∈ stF.discovered := by
            by_contra hnot; rw [hinvF.heap_not_mem z hnot] at hz_h; cases hz_h
          have hz_in : z ∈ stF.discovered.filter fun v ↦ (stF.heap v).isSome :=
            Finset.mem_filter.mpr ⟨hz_d, by simp [hz_h]⟩
          rw [hemp] at hz_in
          exact Finset.notMem_empty z hz_in
        rcases hdart_or with h1 | h2
        · have ha_d := hdisc_all a (isClusterDart_endpoints_mem h1).1
          have ha_none : stF.heap a = none := by
            by_contra hne
            have ha_in : a ∈ stF.discovered.filter fun v ↦ (stF.heap v).isSome :=
              Finset.mem_filter.mpr ⟨ha_d, Option.isSome_iff_ne_none.mpr hne⟩
            rw [hemp] at ha_in
            exact Finset.notMem_empty a ha_in
          have hsp := hinvF.heap_cursor_spec hnone a ha_d
          rw [ha_none] at hsp
          exact ⟨ha_d, (hsp b h1).1, (hsp b h1).2⟩
        · have hb_d := hdisc_all b (isClusterDart_endpoints_mem h2).1
          have hb_none : stF.heap b = none := by
            by_contra hne
            have hb_in : b ∈ stF.discovered.filter fun v ↦ (stF.heap v).isSome :=
              Finset.mem_filter.mpr ⟨hb_d, Option.isSome_iff_ne_none.mpr hne⟩
            rw [hemp] at hb_in
            exact Finset.notMem_empty b hb_in
          have hsp := hinvF.heap_cursor_spec hnone b hb_d
          rw [hb_none] at hsp
          exact ⟨(hsp a h2).1, hb_d, (hsp a h2).2.symm⟩
      exact hcyc (hT_acyc.anti hsub)
  rcases Option.isSome_iff_exists.mp hsome with ⟨tr, htr⟩
  have hlk_le : stF.lastKey ≤ R := by
    by_contra hgt
    have hR_lt : R < stF.lastKey := not_le.mp hgt
    have hT_acyc := parent_edges_acyclic hinvF
    exact hcyc (hT_acyc.anti fun a b hab ↦ by
      rw [clusterBallGraph_adj_iff] at hab
      rcases hab with ⟨h1, hle1⟩ | ⟨h2, hle2⟩
      · exact hinvF.dart_below_lastKey_in_tree a b h1 (lt_of_le_of_lt hle1 hR_lt)
      · obtain ⟨hb_d, ha_d, hpar⟩ :=
          hinvF.dart_below_lastKey_in_tree b a h2 (lt_of_le_of_lt hle2 hR_lt)
        exact ⟨ha_d, hb_d, hpar.symm⟩)
  obtain ⟨hroot, hbound_le, c, hc_cyc, hc_len, hc_ball⟩ := spira_cycle_in_ball hinvF htr
  refine ⟨tr, htr, hroot, by linarith, c, hc_cyc, hc_len, fun x y hxy ↦
    clusterBallGraph_mono u hlk_le (hc_ball x y hxy)⟩

/-- Clause 2b of **Lemma `L-ClusterOrCycle`** (`main.tex:385`): if `CL_{<r}(u)` is acyclic, then
`ClusterOrCycle(u)` discovers every vertex `x ∈ CL_V(u)` with `δ(u, x) < r`, along with exact
distances and shortest-path parent tree edges. -/
theorem clusterOrCycle_openBall_covered {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) {u : V} {r : ℝ}
    (hacyc : (clusterOpenBallGraph W H u r).IsAcyclic) :
    ∀ x ∈ clusterVertices W H u, vertexDist W.graph W.weight u x < r →
      x ∈ (clusterOrCycle init u).ret.discovered ∧
      (clusterOrCycle init u).ret.dist x = some (vertexDist W.graph W.weight u x) := by
  obtain ⟨hinvF, htermF, _⟩ := clusterOrCycle_final_inv hinit u
  rw [clusterOrCycle_ret_eq]
  set stF := clusterFinalState init u
  intro x hx_cl hx_lt
  have hx_disc : x ∈ stF.discovered := by
    by_cases hcs : stF.cycleFound.isSome
    · rcases Option.isSome_iff_exists.mp hcs with ⟨tr, htr⟩
      have hr_le : r ≤ stF.lastKey := by
        by_contra hlt
        have hlk_lt : stF.lastKey < r := not_le.mp hlt
        have hsub : clusterBallGraph W H u stF.lastKey ≤ clusterOpenBallGraph W H u r := by
          intro a b hab
          rw [clusterBallGraph_adj_iff] at hab
          rw [clusterOpenBallGraph_adj_iff]
          rcases hab with ⟨h1, hle1⟩ | ⟨h2, hle2⟩
          · exact Or.inl ⟨h1, lt_of_le_of_lt hle1 hlk_lt⟩
          · exact Or.inr ⟨h2, lt_of_le_of_lt hle2 hlk_lt⟩
        exact not_isAcyclic_clusterBall_of_cycleFound hinvF htr (hacyc.anti hsub)
      exact hinvF.dist_below_lastKey_mem x hx_cl (lt_of_lt_of_le hx_lt hr_le)
    · have hemp : (stF.discovered.filter fun v ↦ (stF.heap v).isSome) = ∅ :=
        htermF.resolve_left hcs
      have hnone : stF.cycleFound = none := Option.not_isSome_iff_eq_none.mp hcs
      by_contra hx_not
      obtain ⟨a, _, _, ha_h, _⟩ :=
        exists_heap_le_of_not_discovered hinit hinvF hnone hx_cl hx_not
      have ha_d : a ∈ stF.discovered := by
        by_contra hnot; rw [hinvF.heap_not_mem a hnot] at ha_h; cases ha_h
      have ha_in : a ∈ stF.discovered.filter fun v ↦ (stF.heap v).isSome :=
        Finset.mem_filter.mpr ⟨ha_d, by simp [ha_h]⟩
      rw [hemp] at ha_in
      exact Finset.notMem_empty a ha_in
  refine ⟨hx_disc, ?_⟩
  dsimp only
  rw [hinvF.dist_spec x]
  simp [hx_disc]

/-- Running time of `ClusterOrCycle(u)` (`main.tex:386`):
`O(|CL_V(u)| log n)` (`≤ 32 * |CL_V(u)| * logBound n`). -/
theorem clusterOrCycle_time_le {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) (u : V) :
    (clusterOrCycle init u).time ≤
      32 * (clusterVertices W H u).card * logBound (Fintype.card V) :=
  (clusterOrCycle_final_inv hinit u).2.2

/-- **Lemma `L-ClusterOrCycle`** (`main.tex:385-386`): combined statement covering the acyclic
case, the smallest-cycle-radius `r > 0` case, shortest-path tree recovery on `CL(u) ∩ G_{<r}(u)`,
and the `O(|CL_V(u)| log n)` running time. -/
theorem clusterOrCycle_lemma {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {init : InitializedGraph W H} (hinit : ValidInit W H init) (u : V) :
    ((clusterGraph W H u).IsAcyclic →
      (clusterOrCycle init u).ret.cycleFound = none ∧
      (clusterOrCycle init u).ret.discovered = clusterVertices W H u ∧
      ∀ v ∈ clusterVertices W H u,
        (clusterOrCycle init u).ret.dist v = some (vertexDist W.graph W.weight u v)) ∧
    (∀ r : ℝ, IsMinClusterCycleRadius W H u r →
      (∃ tr : CycleTriplet V,
        (clusterOrCycle init u).ret.cycleFound = some tr ∧
        tr.root = u ∧ tr.bound ≤ 2 * r ∧
        ∃ c : W.graph.Walk tr.snd tr.snd,
          c.IsCycle ∧ walkLength W.weight c ≤ tr.bound ∧
          ∀ x y : V, s(x, y) ∈ c.edges → (clusterBallGraph W H u r).Adj x y) ∧
      (∀ x ∈ clusterVertices W H u, vertexDist W.graph W.weight u x < r →
        x ∈ (clusterOrCycle init u).ret.discovered ∧
        (clusterOrCycle init u).ret.dist x = some (vertexDist W.graph W.weight u x))) ∧
    (clusterOrCycle init u).time ≤
      32 * (clusterVertices W H u).card * logBound (Fintype.card V) :=
  ⟨fun hacyc ↦ clusterOrCycle_acyclic hinit hacyc,
   fun _ hr ↦
     let ⟨_, hball, hopen⟩ := isMinClusterCycleRadius_iff.mp hr
     ⟨clusterOrCycle_ball_cycle hinit hball, clusterOrCycle_openBall_covered hinit hopen⟩,
   clusterOrCycle_time_le hinit u⟩

end Papers.arxiv_2507_13869
