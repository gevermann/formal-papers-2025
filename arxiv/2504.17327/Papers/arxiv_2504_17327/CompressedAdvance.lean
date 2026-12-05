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

public import Papers.arxiv_2504_17327.CompressedSteps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Bottleneck-Chain Advancement (`advanceFrom`) and Invariant Preservation

Defines `advanceFrom` — the core bottleneck-chain compression step of repaired Algorithm 2
(`main.tex:548-570`) — and proves its master invariant preservation theorem `advanceFrom_inv`,
handling:
1. Non-bottleneck relaxation (`compRelaxNeighbors`),
2. Zero-skip bottleneck relaxation (`p = 0`),
3. Full bottleneck-chain skip + relaxation (`peekMin = none` or `d(u_p) < dMin`), and
4. Exponential-search bottleneck-chain split (`dMin ≤ d(u_p)`), pushing `u_{j+1}` via
   `compRelaxEdge` and recording `pending := some wMin`.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section Advance

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Process a freshly finalized vertex `u` (at exact distance `du`), either relaxing its neighbors
directly or compressing its maximal bottleneck chain via `findChainStop`, `peekMin`, and
`expSearch`. -/
noncomputable def advanceFrom (G : Digraph V) (w : V → V → ℝ) (s u : V) (du : ℝ)
    (st : CompState V) : CompState V := by
  classical
  exact if IsBottleneckVertex G s u then
    let ch := bottleneckChainFrom G s u
    let p := findChainStop G s st.popped ch
    if p = 0 then
      compRelaxNeighbors w u du (compAdjList G u) st
    else
      let (pk?, cPeek) := st.heap.peekMin
      let dp := chainDist w ch du p
      match pk? with
      | none =>
        let st₁ := skipChainPrefix w ch du u p st
        let up := ch.getD p u
        compRelaxNeighbors w up dp (compAdjList G up) st₁
      | some (_, dMin) =>
        if dp < dMin then
          let st₁ := skipChainPrefix w ch du u p { st with compCost := st.compCost + cPeek + 1 }
          let up := ch.getD p u
          compRelaxNeighbors w up dp (compAdjList G up) st₁
        else
          let (j, cExp) := expSearch (chainDistExt w ch du) p dMin
          let st₁ := skipChainPrefix w ch du u j
            { st with compCost := st.compCost + cPeek + 1 + cExp }
          let uj := ch.getD j u
          let uj1 := ch.getD (j + 1) u
          compRelaxEdge w uj (chainDist w ch du j) st₁ uj1
  else
    compRelaxNeighbors w u du (compAdjList G u) st

/-- A valid `BucketHeap` with `size = 0` contains no entries. -/
theorem bucketHeap_entries_nil_of_size_zero {α : Type u} {K : Type*} [LinearOrder K]
    {H : BucketHeap α K} (hinv : H.BucketInv) (hsz : H.size = 0) :
    ∀ q ∈ H.entries, False := by
  intro q hq
  have h1 := (BucketHeap.entries_perm_flatten_buckets H).subset hq
  obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp h1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [BucketHeap.bucketEntries_eq] at hql
  obtain ⟨l₂, hl₂, hql₂⟩ := List.mem_flatten.mp hql
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl₂
  have hve := hinv.heaps_valid i hi e he
  have hpos_e : 0 < e.heap.size := by
    rw [← hve.heap_valid.length_entries]; exact List.length_pos_of_mem hql₂
  have hge1 : e.heap.size ≤ (H.buckets[i].map fun u ↦ u.heap.size).sum :=
    FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hge2 : (H.buckets[i].map fun u ↦ u.heap.size).sum ≤ H.size := by
    rw [BucketHeap.size_eq]
    exact FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨H.buckets[i], List.getElem_mem hi, rfl⟩)
  omega

/-- Helper turning a finished `compRelaxNeighbors` sweep from `z` into a full `CompInv`. -/
private theorem finish_relax_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s z : V} (hreach : AllReachable G s)
    {st₁ : CompState V} (hinv₁ : PreRelaxInv G w s z st₁)
    (hpar_z : ∀ x, st₁.parent x ≠ some z)
    (expDone : Finset V) (seg : V → ℕ × List V)
    (hexpDone : ∀ r ∈ expDone, r ∈ st₁.popped ∧ ¬ IsBottleneckVertex G s r)
    (hseg : ∀ r ∈ expDone,
      let len := (seg r).1
      let lst := (seg r).2
      lst.length = len + 1 ∧
      (∀ i (hi : i < lst.length), lst[i] ∈ st₁.popped) ∧
      (∀ i j (hi : i < lst.length) (hj : j < lst.length),
        i < j → spDist G w s lst[i] < spDist G w s lst[j]) ∧
      (∀ i (hi : i < lst.length), spDist G w s lst[i] < spDist G w s r) ∧
      (∀ p, st₁.parent r = some p → spDist G w s p < spDist G w s (lst.getD 0 s)) ∧
      (∀ x : V, spDist G w s (lst.getD 0 s) < spDist G w s x →
        spDist G w s x < spDist G w s r → x ∈ lst))
    (hdisj : ∀ r₁ ∈ expDone, ∀ r₂ ∈ expDone, r₁ ≠ r₂ →
      spDist G w s r₁ < spDist G w s ((seg r₂).2.getD 0 s) ∨
      spDist G w s r₂ < spDist G w s ((seg r₁).2.getD 0 s))
    (hclass : ∀ v, (st₁.pushTime v).isSome →
      ¬ IsBottleneckVertex G s v ∨
      (v ≠ s ∧ IsBottleneckVertex G s v ∧ (bfsLevel G s (hopDist G s v - 1)).card ≠ 1) ∨
      (∃ r ∈ expDone,
        st₁.parent v = some ((seg r).2.getD (seg r).1 s) ∧
        IsBottleneckVertex G s v ∧
        hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1) ∨
      (∃ p, st₁.parent v = some p ∧ IsBottleneckVertex G s p ∧
        IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 ∧
        ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj p y ∧
          (st₁.parent y = some p ∨ IsForwardEdge G w s p y)))
    (hbot_witness : ∀ v, G.Adj z v → v ∉ st₁.popped → IsBottleneckVertex G s v →
      IsBottleneckVertex G s z →
      ∃ y, G.Adj z y ∧ y ∉ st₁.popped ∧ ¬ IsBottleneckVertex G s y)
    (hbudget :
      st₁.compCost + st₁.heap.potential ≤
        28 * st₁.heap.time +
        15 * (@Finset.filter _ (fun e : V × V ↦
          e.1 ∈ st₁.popped ∧ e.1 ≠ z ∧ IsForwardEdge G w s e.1 e.2)
          (Classical.decPred _) Finset.univ).card +
        3 * expDone.card +
        2 * ∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) +
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₁.popTime v).isSome),
          (8 * Nat.log 2 ((st₁.popTime v).getD 0 - (st₁.pushTime v).getD 0) + 11)) :
    let st' := compRelaxNeighbors w z (spDist G w s z) (compAdjList G z) st₁
    CompInv G w s st' ∧
    (∀ x, st'.dist x = ⊤ → st'.parent x = none) ∧
    st'.popped = st₁.popped := by
  classical
  have hrel := compRelaxNeighbors_spec hw hreach (compAdjList G z) st₁ hinv₁
    (compAdjList_nodup G z) (fun v hv ↦ (mem_compAdjList_iff G z v).mp hv)
    (fun v _ ↦ hpar_z v)
  set st' := compRelaxNeighbors w z (spDist G w s z) (compAdjList G z) st₁
  obtain ⟨hinv', hpop', hpt', ht_le, hrel_z, _, hkeep', hnew', hcost'⟩ := hrel
  have hkeep_pop : ∀ x ∈ st₁.popped,
      st'.parent x = st₁.parent x ∧ st'.pushTime x = st₁.pushTime x := fun x hx ↦ by
    have hne : st₁.dist x ≠ ⊤ := by rw [hinv₁.popped_dist x hx]; simp
    exact ⟨(hkeep' x hne).1, (hkeep' x hne).2.1⟩
  have hkeep_push : ∀ x, (st₁.pushTime x).isSome →
      st'.parent x = st₁.parent x ∧ st'.pushTime x = st₁.pushTime x := fun x hx ↦ by
    have hne : st₁.dist x ≠ ⊤ := by
      cases hp : st₁.pushTime x with
      | none => simp [hp] at hx
      | some a => exact (hinv₁.pushed_dist_ne_top x a hp).1
    exact ⟨(hkeep' x hne).1, (hkeep' x hne).2.1⟩
  have hfwd_sum :
      (Finset.univ.filter fun e : V × V ↦
        e.1 ∈ st₁.popped ∧ e.1 ≠ z ∧ IsForwardEdge G w s e.1 e.2).card +
      ((compAdjList G z).toFinset.filter fun v ↦ IsForwardEdge G w s z v).card ≤
      (Finset.univ.filter fun e : V × V ↦
        e.1 ∈ st'.popped ∧ IsForwardEdge G w s e.1 e.2).card := by
    let A := Finset.univ.filter fun e : V × V ↦
      e.1 ∈ st₁.popped ∧ e.1 ≠ z ∧ IsForwardEdge G w s e.1 e.2
    let B := ((compAdjList G z).toFinset.filter fun v ↦ IsForwardEdge G w s z v).map
      ⟨fun v ↦ (z, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hB_card : B.card =
        ((compAdjList G z).toFinset.filter fun v ↦ IsForwardEdge G w s z v).card :=
      Finset.card_map _
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [B, Finset.mem_map] at heB
      obtain ⟨v, _, rfl⟩ := heB
      exact (Finset.mem_filter.mp heA).2.2.1 rfl
    have hsub : A ∪ B ⊆ Finset.univ.filter fun e : V × V ↦
        e.1 ∈ st'.popped ∧ IsForwardEdge G w s e.1 e.2 := by
      intro e he
      rcases Finset.mem_union.mp he with heA | heB
      · obtain ⟨he1, _, he2⟩ := (Finset.mem_filter.mp heA).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop'.symm ▸ he1, he2⟩
      · simp only [B, Finset.mem_map] at heB
        obtain ⟨v, hv, rfl⟩ := heB
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hpop'.symm ▸ hinv₁.u_in_popped, (Finset.mem_filter.mp hv).2⟩
    rw [← hB_card, ← Finset.card_union_of_disjoint hdisjAB]
    exact Finset.card_le_card hsub
  have hpop_sum_eq :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₁.popTime v).isSome),
        (8 * Nat.log 2 ((st₁.popTime v).getD 0 - (st₁.pushTime v).getD 0) + 11) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st'.popTime v).isSome),
        (8 * Nat.log 2 ((st'.popTime v).getD 0 - (st'.pushTime v).getD 0) + 11) := by
    rw [hpt']
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_pop : v ∈ st₁.popped := ((hinv₁.popTime_iff v).mp (Finset.mem_filter.mp hv).2).2
    rw [(hkeep_pop v hv_pop).2]
  refine ⟨⟨hinv'.heap_inv, hinv'.popped_nodup, hinv'.source_popped, hinv'.source_parent,
    hinv'.source_unpushed, hinv'.popped_sorted, hinv'.popped_lt_unpopped, hinv'.popped_dist,
    hinv'.dist_ge_spDist, ?_, hinv'.heap_entries_iff, hinv'.unpopped_disc_pushed,
    hinv'.pushed_dist_ne_top, hinv'.pushTime_inj, hinv'.time_eq_pushed, hinv'.popTime_iff,
    hinv'.popTime_bounds, hinv'.tree_spec, hinv'.source_chain, ?_⟩,
    hinv'.dist_top_parent_none, hpop'⟩
  · intro x hx y hxy
    by_cases hxz : x = z
    · subst hxz; exact hrel_z y ((mem_compAdjList_iff G x y).mpr hxy)
    · exact hinv'.other_edges_relaxed x hx hxz y hxy
  · refine ⟨expDone, none, seg,
      fun r hr ↦ ⟨hpop'.symm ▸ (hexpDone r hr).1, (hexpDone r hr).2⟩,
      (fun _ h ↦ by cases h), ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [Option.toFinset_none, Finset.union_empty] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hseg r hr
      refine ⟨h1, fun i hi ↦ hpop'.symm ▸ h2 i hi, h3, h4, fun p hp ↦ ?_, h6⟩
      rw [(hkeep_pop r (hexpDone r hr).1).1] at hp
      exact h5 p hp
    · intro r₁ hr₁ r₂ hr₂ hne
      simp only [Option.toFinset_none, Finset.union_empty] at hr₁ hr₂
      exact hdisj r₁ hr₁ r₂ hr₂ hne
    · intro v hv
      simp only [Option.toFinset_none, Finset.union_empty]
      rcases hnew' v hv with hv_old | ⟨hv_adj, hv_par⟩
      · rcases hclass v hv_old with h1 | h2 | ⟨r, hr, hpar_r, hbv, hhop⟩ |
            ⟨p, hpar_p, hbp, hbv, hhop, y, hy_nb, hpy, hy_case⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨r, hr, (hkeep_push v hv_old).1.trans hpar_r, hbv, hhop⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨p, (hkeep_push v hv_old).1.trans hpar_p, hbp, hbv, hhop,
            y, hy_nb, hpy, ?_⟩))
          rcases hy_case with hy_par | hy_fwd
          · left
            have hy_ne_top : st₁.dist y ≠ ⊤ := fun htop ↦ by
              rw [hinv₁.dist_top_parent_none y htop] at hy_par; cases hy_par
            exact (hkeep' y hy_ne_top).1.trans hy_par
          · exact Or.inr hy_fwd
      · by_cases hbv : IsBottleneckVertex G s v
        · have hv_adj' : G.Adj z v := (mem_compAdjList_iff G z v).mp hv_adj
          have hv_np : v ∉ st₁.popped := fun hmem ↦ by
            have := (hkeep_pop v hmem).1
            rw [hv_par] at this
            exact hpar_z v this.symm
          have hv_ne_s : v ≠ s := fun h ↦ hv_np (h ▸ hinv₁.source_popped)
          have hsp_lt : spDist G w s z < spDist G w s v :=
            hinv₁.popped_lt_unpopped z hinv₁.u_in_popped v hv_np
          have hhop_step : hopDist G s v = hopDist G s z + 1 := by
            have h1 := hopDist_adj_le G (AllReachable.to_reachable G hreach z) hv_adj'
            have h2 : hopDist G s z < hopDist G s v := by
              by_contra hge
              exact not_le_of_gt hsp_lt (bottleneck_spDist_le G hw hreach hbv (by omega))
            omega
          by_cases hcard : (bfsLevel G s (hopDist G s v - 1)).card = 1
          · have hbz : IsBottleneckVertex G s z := by
              rw [isBottleneckVertex_iff]
              have : hopDist G s v - 1 = hopDist G s z := by omega
              rwa [← this]
            obtain ⟨y, hzy, hy_np, hy_nb⟩ := hbot_witness v hv_adj' hv_np hbv hbz
            refine Or.inr (Or.inr (Or.inr ⟨z, hv_par, hbz, hbv, hhop_step, y, hy_nb, hzy, ?_⟩))
            by_cases hdy_top : st₁.dist y = ⊤
            · left
              have hy_unpushed : st₁.pushTime y = none := by
                cases hp : st₁.pushTime y with
                | none => rfl
                | some a => exact ((hinv₁.pushed_dist_ne_top y a hp).1 hdy_top).elim
              have hy_dist' : st'.dist y ≠ ⊤ := fun htop ↦ by
                have := hrel_z y ((mem_compAdjList_iff G z y).mpr hzy)
                rw [htop] at this; exact not_le_of_gt (WithTop.coe_lt_top _) this
              have hy_push' : (st'.pushTime y).isSome :=
                hinv'.unpopped_disc_pushed y (hpop'.symm ▸ hy_np) hy_dist'
              rcases hnew' y hy_push' with hy_old | ⟨_, hy_par'⟩
              · simp [hy_unpushed] at hy_old
              · exact hy_par'
            · right
              have hy_ne_s : y ≠ s := fun h ↦ hy_np (h ▸ hinv₁.source_popped)
              obtain ⟨q, hq_pop, hq_par, hq_adj, _, _, _⟩ := hinv₁.tree_spec y hy_ne_s hdy_top
              have hqz : q ≠ z := fun h ↦ hpar_z y (h ▸ hq_par)
              exact isForwardEdge_of_in_heap hw hreach hzy
                (hinv₁.popped_lt_unpopped z hinv₁.u_in_popped y hy_np)
                hq_adj (hinv₁.u_max_popped q hq_pop hqz)
          · exact Or.inr (Or.inl ⟨hv_ne_s, hbv, hcard⟩)
        · exact Or.inl hbv
    · simp only [Option.toFinset_none, Finset.union_empty]
      rw [← hpop_sum_eq]
      have hbd1 : (@Finset.filter _ (fun e : V × V ↦
            e.1 ∈ st₁.popped ∧ e.1 ≠ z ∧ IsForwardEdge G w s e.1 e.2)
            (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun e : V × V ↦
            e.1 ∈ st₁.popped ∧ e.1 ≠ z ∧ IsForwardEdge G w s e.1 e.2) :=
        Finset.filter_congr_decidable _ _ _
      have hbd2 : (@Finset.filter _ (fun e : V × V ↦
            e.1 ∈ st'.popped ∧ IsForwardEdge G w s e.1 e.2)
            (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun e : V × V ↦
            e.1 ∈ st'.popped ∧ IsForwardEdge G w s e.1 e.2) :=
        Finset.filter_congr_decidable _ _ _
      rw [hbd1] at hbudget
      rw [hbd2]
      omega

/-- Shared helper for the two full-chain skip + relax branches (`peekMin = none` and
`dp < dMin`): skips `ch[1..p]` and relaxes `compAdjList G ch[p]`. -/
private theorem skip_full_and_relax_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u : V} (hreach : AllReachable G s)
    (hbu : IsBottleneckVertex G s u) {st₀ : CompState V}
    (hinv₀ : PreRelaxInv G w s u st₀)
    (hhead₀ : st₀.chainHead u = u) (hoff₀ : st₀.chainOffset u = 0)
    (hpar_u : ∀ x, st₀.parent x ≠ some u)
    {p : ℕ} (hp_pos : 0 < p) (hp_lt : p < (bottleneckChainFrom G s u).length)
    (hstop : ∀ r < p, ∀ hr : r < (bottleneckChainFrom G s u).length,
      ¬ hasUnpoppedNonBottleneckEdge G s st₀.popped (bottleneckChainFrom G s u)[r])
    (hheap_gt : ∀ q ∈ st₀.heap.entries,
      spDist G w s ((bottleneckChainFrom G s u)[p]'hp_lt) < q.2)
    (expDone : Finset V) (seg : V → ℕ × List V)
    (hexpDone : ∀ r ∈ expDone, r ∈ st₀.popped ∧ ¬ IsBottleneckVertex G s r)
    (hseg : ∀ r ∈ expDone,
      let len := (seg r).1
      let lst := (seg r).2
      lst.length = len + 1 ∧
      (∀ i (hi : i < lst.length), lst[i] ∈ st₀.popped) ∧
      (∀ i j (hi : i < lst.length) (hj : j < lst.length),
        i < j → spDist G w s lst[i] < spDist G w s lst[j]) ∧
      (∀ i (hi : i < lst.length), spDist G w s lst[i] < spDist G w s r) ∧
      (∀ q, st₀.parent r = some q → spDist G w s q < spDist G w s (lst.getD 0 s)) ∧
      (∀ x : V, spDist G w s (lst.getD 0 s) < spDist G w s x →
        spDist G w s x < spDist G w s r → x ∈ lst))
    (hdisj : ∀ r₁ ∈ expDone, ∀ r₂ ∈ expDone, r₁ ≠ r₂ →
      spDist G w s r₁ < spDist G w s ((seg r₂).2.getD 0 s) ∨
      spDist G w s r₂ < spDist G w s ((seg r₁).2.getD 0 s))
    (hclass : ∀ v, (st₀.pushTime v).isSome →
      ¬ IsBottleneckVertex G s v ∨
      (v ≠ s ∧ IsBottleneckVertex G s v ∧ (bfsLevel G s (hopDist G s v - 1)).card ≠ 1) ∨
      (∃ r ∈ expDone,
        st₀.parent v = some ((seg r).2.getD (seg r).1 s) ∧
        IsBottleneckVertex G s v ∧
        hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1) ∨
      (∃ q, st₀.parent v = some q ∧ IsBottleneckVertex G s q ∧
        IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s q + 1 ∧
        ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj q y ∧
          (st₀.parent y = some q ∨ IsForwardEdge G w s q y)))
    (hbot_wit_p : ∀ (st₁ : CompState V),
      (∀ x, x ∈ st₁.popped ↔
        x ∈ st₀.popped ∨ x ∈ ((bottleneckChainFrom G s u).take (p + 1)).drop 1) →
      ∀ v, G.Adj ((bottleneckChainFrom G s u)[p]'hp_lt) v → v ∉ st₁.popped →
      IsBottleneckVertex G s v → IsBottleneckVertex G s ((bottleneckChainFrom G s u)[p]'hp_lt) →
      ∃ y, G.Adj ((bottleneckChainFrom G s u)[p]'hp_lt) y ∧
        y ∉ st₁.popped ∧ ¬ IsBottleneckVertex G s y)
    (hbudget :
      st₀.compCost + st₀.heap.potential ≤
        28 * st₀.heap.time +
        15 * (@Finset.filter _ (fun e : V × V ↦
          e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
          (Classical.decPred _) Finset.univ).card +
        3 * expDone.card +
        2 * ∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) +
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₀.popTime v).isSome),
          (8 * Nat.log 2 ((st₀.popTime v).getD 0 - (st₀.pushTime v).getD 0) + 11)) :
    let ch := bottleneckChainFrom G s u
    let st₁ := skipChainPrefix w ch (spDist G w s u) u p st₀
    let up := ch.getD p u
    let st' := compRelaxNeighbors w up (chainDist w ch (spDist G w s u) p) (compAdjList G up) st₁
    CompInv G w s st' ∧
    (∀ x, st'.dist x = ⊤ → st'.parent x = none) ∧
    st₀.popped.length ≤ st'.popped.length := by
  classical
  let ch := bottleneckChainFrom G s u
  obtain ⟨hlen1, h0, hitem, _⟩ := bottleneckChainFrom_spec hbu
  change 1 ≤ ch.length at hlen1
  change ∀ h0 : 0 < ch.length, ch[0] = u at h0
  change ∀ i (hi : i < ch.length),
    IsBottleneckVertex G s ch[i] ∧ hopDist G s ch[i] = hopDist G s u + i at hitem
  have hch_mono : ∀ a b (ha : a < ch.length) (hb : b < ch.length),
      a < b → spDist G w s ch[a] < spDist G w s ch[b] := fun a b ha hb hab ↦ by
    have hsm := chainDistExt_strictMono hw hreach hbu hab
    rw [chainDistExt_eq ha, chainDistExt_eq hb,
      chainDist_eq_spDist hw hreach hbu a ha,
      chainDist_eq_spDist hw hreach hbu b hb] at hsm
    exact hsm
  have hgap := chain_prefix_threshold_gap hw hreach hbu hinv₀ le_rfl hp_lt hstop
    (thresh := spDist G w s (ch[p]'hp_lt))
    (fun q hq ↦ (hheap_gt q hq).le)
    (fun _ hlt ↦ by omega) (fun _ _ ↦ rfl)
  have hskip_hyp : ∀ x ∉ st₀.popped,
      spDist G w s (ch[p]'hp_lt) < spDist G w s x ∨
      ∃ r, ∃ (hr : r ≤ p), x = ch[r]'(Nat.lt_of_le_of_lt hr hp_lt) := fun x hx ↦ by
    by_cases hex : ∃ r, ∃ (hr : r ≤ p), x = ch[r]'(Nat.lt_of_le_of_lt hr hp_lt)
    · exact Or.inr hex
    · push Not at hex
      exact Or.inl ((hgap x hx hex).2 rfl hheap_gt)
  have hsk := skipChainPrefix_spec hw hreach hbu hinv₀ hhead₀ hoff₀ hpar_u hp_lt hstop
    p le_rfl hskip_hyp
  set st₁ := skipChainPrefix w ch (spDist G w s u) u p st₀
  obtain ⟨hinv₁, hheap₁, hpt₁, hpush₁, hcost₁, hpop₁, hkeep₁, _, hpar₁⟩ := hsk
  have hup_eq : ch.getD p u = ch[p]'hp_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]; rfl
  have hdp_eq : chainDist w ch (spDist G w s u) p = spDist G w s (ch[p]'hp_lt) :=
    chainDist_eq_spDist hw hreach hbu p hp_lt
  dsimp only
  rw [hup_eq, hdp_eq]
  have hpop_sub : ∀ x ∈ st₀.popped, x ∈ st₁.popped := fun x hx ↦ by
    rw [hpop₁]; exact List.mem_append_left _ hx
  have hkeep_pop₀ : ∀ x ∈ st₀.popped, st₁.parent x = st₀.parent x := fun x hx ↦ by
    have hnot_drop : x ∉ (ch.take (p + 1)).drop 1 := fun hmem ↦ by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop, List.length_take] at hi
      simp only [List.getElem_drop, List.getElem_take] at hget
      have hsm := hch_mono 0 (1 + i) (by omega) (by omega) (by omega)
      rw [h0 (by omega), hget] at hsm
      by_cases hxu : x = u
      · rw [hxu] at hsm; linarith
      · linarith [hinv₀.u_max_popped x hx hxu]
    exact (hkeep₁ x hnot_drop).2.1
  have hkeep_push₀ : ∀ x, (st₀.pushTime x).isSome → st₁.parent x = st₀.parent x := by
    intro x hx
    have hnot_drop : x ∉ (ch.take (p + 1)).drop 1 := fun hmem ↦ by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop, List.length_take] at hi
      simp only [List.getElem_drop, List.getElem_take] at hget
      have htop : st₀.dist (ch[1 + i]'(by omega)) = ⊤ :=
        chain_succ_dist_top hw hreach hbu hinv₀ hpar_u (by omega) (by omega)
      rw [hget] at htop
      cases hpx : st₀.pushTime x with
      | none => simp [hpx] at hx
      | some a => exact (hinv₀.pushed_dist_ne_top x a hpx).1 htop
    exact (hkeep₁ x hnot_drop).2.1
  have hfwd_mono :
      (Finset.univ.filter fun e : V × V ↦
        e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2).card ≤
      (Finset.univ.filter fun e : V × V ↦
        e.1 ∈ st₁.popped ∧ e.1 ≠ ch[p]'hp_lt ∧ IsForwardEdge G w s e.1 e.2).card := by
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨he1, _, he2⟩ := (Finset.mem_filter.mp he).2
    have hne_chp : e.1 ≠ ch[p]'hp_lt := fun h ↦ by
      have hsm := hch_mono 0 p (by omega) hp_lt hp_pos
      rw [h0 (by omega), ← h] at hsm
      by_cases heu : e.1 = u
      · rw [heu] at hsm; linarith
      · linarith [hinv₀.u_max_popped e.1 he1 heu]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop_sub e.1 he1, hne_chp, he2⟩
  have hfin := finish_relax_inv hw hreach hinv₁ hpar₁ expDone seg
    (fun r hr ↦ ⟨hpop_sub r (hexpDone r hr).1, (hexpDone r hr).2⟩)
    (fun r hr ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hseg r hr
      exact ⟨h1, fun i hi ↦ hpop_sub _ (h2 i hi), h3, h4,
        fun q hq ↦ h5 q ((hkeep_pop₀ r (hexpDone r hr).1) ▸ hq), h6⟩)
    hdisj
    (fun v hv ↦ by
      rw [hpush₁] at hv
      rcases hclass v hv with h1 | h2 | ⟨r, hr, hpar_r, hbv, hhop⟩ |
          ⟨q, hpar_q, hbq, hbv, hhop, y, hy_nb, hqy, hy_case⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨r, hr, (hkeep_push₀ v hv).trans hpar_r, hbv, hhop⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨q, (hkeep_push₀ v hv).trans hpar_q, hbq, hbv, hhop,
          y, hy_nb, hqy, ?_⟩))
        rcases hy_case with hy_par | hy_fwd
        · left
          have hynot : y ∉ (ch.take (p + 1)).drop 1 := fun hmem ↦ by
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
            simp only [List.length_drop, List.length_take] at hi
            simp only [List.getElem_drop, List.getElem_take] at hget
            exact hy_nb (hget ▸ (hitem (1 + i) (by omega)).1)
          exact (hkeep₁ y hynot).2.1.trans hy_par
        · exact Or.inr hy_fwd)
    (hbot_wit_p st₁ (fun x ↦ by rw [hpop₁, List.mem_append]))
    (by
      rw [hcost₁, hheap₁, hpt₁, hpush₁]
      dsimp only [ch] at hfwd_mono
      have hbd1 : (@Finset.filter _ (fun e : V × V ↦
            e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
            (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun e : V × V ↦
            e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2) :=
        Finset.filter_congr_decidable _ _ _
      have hbd2 : (@Finset.filter _ (fun e : V × V ↦
            e.1 ∈ st₁.popped ∧ e.1 ≠ (bottleneckChainFrom G s u)[p] ∧
              IsForwardEdge G w s e.1 e.2)
            (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun e : V × V ↦
            e.1 ∈ st₁.popped ∧ e.1 ≠ (bottleneckChainFrom G s u)[p] ∧
              IsForwardEdge G w s e.1 e.2) :=
        Finset.filter_congr_decidable _ _ _
      rw [hbd1] at hbudget
      rw [hbd2]
      omega)
  exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2, hpop₁, List.length_append]; omega⟩

/-- Master invariant preservation lemma for `advanceFrom`: handles non-bottleneck relaxation,
zero-skip bottleneck relaxation, full bottleneck-chain skip + relaxation, and exponential-search
bottleneck-chain split (`pending := some wMin`). -/
theorem advanceFrom_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u : V} (hreach : AllReachable G s)
    {st₀ : CompState V} (hinv₀ : PreRelaxInv G w s u st₀)
    (hhead₀ : st₀.chainHead u = u) (hoff₀ : st₀.chainOffset u = 0)
    (hpar_u : ∀ x, st₀.parent x ≠ some u)
    (expDone : Finset V) (seg : V → ℕ × List V) (extraSlack : ℕ)
    (hexpDone : ∀ r ∈ expDone, r ∈ st₀.popped ∧ ¬ IsBottleneckVertex G s r)
    (hseg : ∀ r ∈ expDone,
      let len := (seg r).1
      let lst := (seg r).2
      lst.length = len + 1 ∧
      (∀ i (hi : i < lst.length), lst[i] ∈ st₀.popped) ∧
      (∀ i j (hi : i < lst.length) (hj : j < lst.length),
        i < j → spDist G w s lst[i] < spDist G w s lst[j]) ∧
      (∀ i (hi : i < lst.length), spDist G w s lst[i] < spDist G w s r) ∧
      (∀ p, st₀.parent r = some p → spDist G w s p < spDist G w s (lst.getD 0 s)) ∧
      (∀ x : V, spDist G w s (lst.getD 0 s) < spDist G w s x →
        spDist G w s x < spDist G w s r → x ∈ lst))
    (hdisj : ∀ r₁ ∈ expDone, ∀ r₂ ∈ expDone, r₁ ≠ r₂ →
      spDist G w s r₁ < spDist G w s ((seg r₂).2.getD 0 s) ∨
      spDist G w s r₂ < spDist G w s ((seg r₁).2.getD 0 s))
    (hclass : ∀ v, (st₀.pushTime v).isSome →
      ¬ IsBottleneckVertex G s v ∨
      (v ≠ s ∧ IsBottleneckVertex G s v ∧ (bfsLevel G s (hopDist G s v - 1)).card ≠ 1) ∨
      (∃ r ∈ expDone,
        st₀.parent v = some ((seg r).2.getD (seg r).1 s) ∧
        IsBottleneckVertex G s v ∧
        hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1) ∨
      (∃ p, st₀.parent v = some p ∧ IsBottleneckVertex G s p ∧
        IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 ∧
        ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj p y ∧
          (st₀.parent y = some p ∨ IsForwardEdge G w s p y)))
    (hbudget :
      st₀.compCost + st₀.heap.potential + extraSlack ≤
        28 * st₀.heap.time +
        15 * (@Finset.filter _ (fun e : V × V ↦
          e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
          (Classical.decPred _) Finset.univ).card +
        3 * expDone.card +
        2 * ∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) +
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₀.popTime v).isSome),
          (8 * Nat.log 2 ((st₀.popTime v).getD 0 - (st₀.pushTime v).getD 0) + 11))
    (hslack : 0 < st₀.heap.size → 2 ≤ extraSlack) :
    let st' := advanceFrom G w s u (spDist G w s u) st₀
    CompInv G w s st' ∧
    (∀ x, st'.dist x = ⊤ → st'.parent x = none) ∧
    st₀.popped.length ≤ st'.popped.length := by
  classical
  unfold advanceFrom
  by_cases hbu : IsBottleneckVertex G s u
  · simp only [hbu, ↓reduceIte]
    let ch := bottleneckChainFrom G s u
    let p := findChainStop G s st₀.popped ch
    obtain ⟨hlen1, h0, hitem, hmax⟩ := bottleneckChainFrom_spec hbu
    change 1 ≤ ch.length at hlen1
    change ∀ h0 : 0 < ch.length, ch[0] = u at h0
    change ∀ i (hi : i < ch.length),
      IsBottleneckVertex G s ch[i] ∧ hopDist G s ch[i] = hopDist G s u + i at hitem
    change hopDist G s u + ch.length < bfsDepth G s →
      (bfsLevel G s (hopDist G s u + ch.length)).card ≠ 1 at hmax
    obtain ⟨hp_lt, hp_cond, hstop⟩ :=
      findChainStop_spec hlen1 (G := G) (s := s) (popped := st₀.popped)
    change p < ch.length at hp_lt
    change p + 1 = ch.length ∨ hasUnpoppedNonBottleneckEdge G s st₀.popped (ch[p]'hp_lt) at hp_cond
    change ∀ r < p, ∀ hr : r < ch.length,
      ¬ hasUnpoppedNonBottleneckEdge G s st₀.popped ch[r] at hstop
    have hch_len_eq : ch.length = (bottleneckChainFrom G s u).length := rfl
    have hp_val_eq : p = findChainStop G s st₀.popped (bottleneckChainFrom G s u) := rfl
    have hch_mono : ∀ a b (ha : a < ch.length) (hb : b < ch.length),
        a < b → spDist G w s ch[a] < spDist G w s ch[b] := fun a b ha hb hab ↦ by
      have hsm := chainDistExt_strictMono hw hreach hbu hab
      rw [chainDistExt_eq ha, chainDistExt_eq hb,
        chainDist_eq_spDist hw hreach hbu a ha,
        chainDist_eq_spDist hw hreach hbu b hb] at hsm
      exact hsm
    -- If `ch[p]` has an unpopped bottleneck neighbor `v`, then `p + 1 < ch.length`, giving a stop.
    have hbot_wit_p : ∀ (st₁ : CompState V),
        (∀ x, x ∈ st₁.popped ↔ x ∈ st₀.popped ∨ x ∈ (ch.take (p + 1)).drop 1) →
        ∀ v, G.Adj (ch[p]'hp_lt) v → v ∉ st₁.popped → IsBottleneckVertex G s v →
        IsBottleneckVertex G s (ch[p]'hp_lt) →
        ∃ y, G.Adj (ch[p]'hp_lt) y ∧ y ∉ st₁.popped ∧ ¬ IsBottleneckVertex G s y := by
      intro st₁ hpop_iff v hzv hv_np hbv _
      have hsp_lt : spDist G w s (ch[p]'hp_lt) < spDist G w s v := by
        have hv_np₀ : v ∉ st₀.popped := fun h ↦ hv_np ((hpop_iff v).mpr (Or.inl h))
        by_cases hp0 : p = 0
        · have hch0 : ch[p]'hp_lt = u := by simp only [hp0]; exact h0 (by omega)
          rw [hch0]
          exact hinv₀.popped_lt_unpopped u hinv₀.u_in_popped v hv_np₀
        · have h2 : hopDist G s (ch[p]'hp_lt) < hopDist G s v := by
            by_contra hge
            have hle_p : hopDist G s v ≤ hopDist G s (ch[p]'hp_lt) := by omega
            have hle_u : hopDist G s v ≤ hopDist G s u + p := by
              rw [(hitem p hp_lt).2] at hle_p; exact hle_p
            by_cases hlt_u : hopDist G s v < hopDist G s u
            · have hlt := bottleneck_spDist_lt G hw hreach hbv hlt_u.le
                (fun h ↦ by subst h; omega)
              linarith [hinv₀.popped_lt_unpopped u hinv₀.u_in_popped v hv_np₀]
            · set idx := hopDist G s v - hopDist G s u
              have hidx_le : idx ≤ p := by omega
              have hidx_lt : idx < ch.length := by omega
              have hv_eq : v = ch[idx]'hidx_lt :=
                eq_of_isBottleneckVertex G (hitem idx hidx_lt).1
                  (by rw [(hitem idx hidx_lt).2]; omega)
              by_cases hr0 : idx = 0
              · have hvu : v = u := by rw [hv_eq]; simp only [hr0]; exact h0 (by omega)
                exact hv_np₀ (hvu ▸ hinv₀.u_in_popped)
              · apply hv_np
                rw [hpop_iff]; right
                rw [List.mem_iff_getElem]
                refine ⟨idx - 1, by simp; omega, ?_⟩
                simp only [List.getElem_drop, List.getElem_take]
                have hidx_eq : 1 + (idx - 1) = idx := by omega
                simp only [hidx_eq, hv_eq]
          exact bottleneck_spDist_lt G hw hreach (hitem p hp_lt).1 h2.le
            (fun h ↦ by rw [h] at h2; omega)
      have hhop_v : hopDist G s v = hopDist G s u + (p + 1) := by
        have h1 := hopDist_adj_le G (AllReachable.to_reachable G hreach (ch[p]'hp_lt)) hzv
        have h2 : hopDist G s (ch[p]'hp_lt) < hopDist G s v := by
          by_contra hge
          exact not_le_of_gt hsp_lt (bottleneck_spDist_le G hw hreach hbv (by omega))
        rw [(hitem p hp_lt).2] at h1 h2; omega
      have hp1_lt : p + 1 < ch.length := by
        by_contra hge
        have heq : p + 1 = ch.length := by omega
        have hlt_d : hopDist G s u + ch.length < bfsDepth G s := by
          rw [← heq, ← hhop_v]; exact hopDist_lt_bfsDepth G s v
        have hne1 := hmax hlt_d
        have hc1 := (isBottleneckVertex_iff G s v).mp hbv
        rw [hhop_v, heq] at hc1
        exact hne1 hc1
      rcases hp_cond with hlast | hedge
      · omega
      · obtain ⟨y, hpy, hy_np₀, hy_nb⟩ := (hasUnpoppedNonBottleneckEdge_iff G s _ _).mp hedge
        refine ⟨y, hpy, fun hy_pop₁ ↦ ?_, hy_nb⟩
        rcases (hpop_iff y).mp hy_pop₁ with h0' | hdrop
        · exact hy_np₀ h0'
        · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hdrop
          simp only [List.length_drop, List.length_take] at hi
          simp only [List.getElem_drop, List.getElem_take] at hget
          exact hy_nb (hget ▸ (hitem (1 + i) (by omega)).1)
    by_cases hp0 : p = 0
    · have hp0' : findChainStop G s st₀.popped (bottleneckChainFrom G s u) = 0 := hp0
      simp only [hp0', ↓reduceIte]
      have hch0 : ch[p]'hp_lt = u := by simp only [hp0]; exact h0 (by omega)
      have hfin := finish_relax_inv hw hreach hinv₀ hpar_u expDone seg hexpDone hseg hdisj hclass
        (fun v hv1 hv2 hv3 hv4 ↦ by
          rw [← hch0] at hv1 hv4 ⊢
          exact hbot_wit_p st₀ (fun x ↦ by
            have hnil : (ch.take (p + 1)).drop 1 = [] := by
              rw [hp0, List.drop_eq_nil_iff]; simp
            simp [hnil]) v hv1 hv2 hv3 hv4)
        (by omega)
      exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2]⟩
    · have hp0' : findChainStop G s st₀.popped (bottleneckChainFrom G s u) ≠ 0 := hp0
      simp only [hp0', ↓reduceIte]
      have hp_pos : 0 < p := by omega
      have hpeek := BucketHeap.peekMin_spec hinv₀.heap_inv
      rcases hpk : st₀.heap.peekMin with ⟨pk?, cPeek⟩
      rw [hpk] at hpeek
      dsimp only at hpeek
      cases pk? with
      | none =>
        have hsz0 : st₀.heap.size = 0 := by
          by_contra hpos
          obtain ⟨_, _, _, hsome, _, _, _⟩ := hpeek.2 (by omega)
          cases hsome
        have hent_nil : ∀ q ∈ st₀.heap.entries, False :=
          bucketHeap_entries_nil_of_size_zero hinv₀.heap_inv hsz0
        exact skip_full_and_relax_inv hw hreach hbu hinv₀ hhead₀ hoff₀ hpar_u hp_pos hp_lt hstop
          (fun q hq ↦ (hent_nil q hq).elim) expDone seg hexpDone hseg hdisj hclass hbot_wit_p
          (by omega)
      | some pair =>
        rcases pair with ⟨⟨wMin, aW⟩, dMin⟩
        have hpos : 0 < st₀.heap.size := by
          by_contra h0'
          have := (hpeek.1 (by omega)).1
          cases this
        obtain ⟨x', a', d', hsome, hcPeek, hw_mem, hw_min⟩ := hpeek.2 hpos
        injection hsome with hpair
        injection hpair with h1 h2; injection h1 with hxw haw
        subst x'; subst a'; subst d'
        have hsl2 : 2 ≤ extraSlack := hslack hpos
        have hdp_eq : chainDist w ch (spDist G w s u) p = spDist G w s (ch[p]'hp_lt) :=
          chainDist_eq_spDist hw hreach hbu p hp_lt
        by_cases hcmp : chainDist w ch (spDist G w s u) p < dMin
        · have hcmp' : chainDist w (bottleneckChainFrom G s u) (spDist G w s u)
              (findChainStop G s st₀.popped (bottleneckChainFrom G s u)) < dMin := hcmp
          simp only [hcmp', ↓reduceIte]
          let st₀' : CompState V := { st₀ with compCost := st₀.compCost + cPeek + 1 }
          have hinv₀' : PreRelaxInv G w s u st₀' :=
            ⟨hinv₀.heap_inv, hinv₀.popped_nodup, hinv₀.source_popped, hinv₀.source_parent,
             hinv₀.source_unpushed, hinv₀.u_in_popped, hinv₀.u_max_popped, hinv₀.popped_sorted,
             hinv₀.popped_lt_unpopped, hinv₀.popped_dist, hinv₀.dist_ge_spDist,
             hinv₀.other_edges_relaxed, hinv₀.heap_entries_iff, hinv₀.unpopped_disc_pushed,
             hinv₀.pushed_dist_ne_top, hinv₀.pushTime_inj, hinv₀.time_eq_pushed,
             hinv₀.popTime_iff, hinv₀.popTime_bounds, hinv₀.tree_spec, hinv₀.source_chain,
             hinv₀.u_head_ready, hinv₀.dist_top_parent_none⟩
          exact skip_full_and_relax_inv hw hreach hbu hinv₀' hhead₀ hoff₀ hpar_u hp_pos hp_lt hstop
            (fun q hq ↦ by linarith [hw_min q hq, hdp_eq]) expDone seg hexpDone hseg hdisj hclass
            hbot_wit_p (by dsimp only [st₀']; omega)
        · -- Subcase 2c (`dMin ≤ dp`): `expSearch`, skip `ch[1..j]`, and relax `ch[j+1]`.
          have hcmp' : ¬ chainDist w (bottleneckChainFrom G s u) (spDist G w s u)
              (findChainStop G s st₀.popped (bottleneckChainFrom G s u)) < dMin := hcmp
          simp only [hcmp', ↓reduceIte]
          obtain ⟨hw_np₀, hw_push₀, hw_dist₀⟩ := (hinv₀.heap_entries_iff wMin aW dMin).mp hw_mem
          have hdu_lt_dMin : spDist G w s u < dMin :=
            lt_of_lt_of_le (hinv₀.popped_lt_unpopped u hinv₀.u_in_popped wMin hw_np₀)
              (hinv₀.dist_ge_spDist wMin dMin hw_dist₀)
          have hf0 : chainDistExt w ch (spDist G w s u) 0 < dMin := by
            rw [chainDistExt_eq (by omega), chainDist_eq_spDist hw hreach hbu 0 (by omega),
              h0 (by omega)]
            exact hdu_lt_dMin
          have hfp : dMin ≤ chainDistExt w ch (spDist G w s u) p := by
            rw [chainDistExt_eq hp_lt]; exact not_lt.mp hcmp
          have hexp := expSearch_spec (chainDistExt_strictMono hw hreach hbu) (by omega : 1 ≤ p)
            hf0 hfp
          rcases hes : expSearch (chainDistExt w ch (spDist G w s u)) p dMin with ⟨j, cExp⟩
          rw [hes] at hexp
          dsimp only at hexp
          obtain ⟨hj_lt_p, hfj_lt, hdMin_le_j1, hcExp⟩ := hexp
          rw [chainDistExt_eq (by omega),
            chainDist_eq_spDist hw hreach hbu j (by omega)] at hfj_lt
          rw [chainDistExt_eq (by omega),
            chainDist_eq_spDist hw hreach hbu (j + 1) (by omega)] at hdMin_le_j1
          have hgap := chain_prefix_threshold_gap hw hreach hbu hinv₀ (by omega : j ≤ p) hp_lt
            hstop (thresh := dMin) hw_min (fun _ _ ↦ hdMin_le_j1) (fun _ h ↦ by omega)
          have hskip_hyp : ∀ x ∉ st₀.popped,
              spDist G w s (ch[j]'(by omega)) < spDist G w s x ∨
              ∃ r, ∃ (hr : r ≤ j), x = ch[r]'(Nat.lt_of_le_of_lt (hr.trans (by omega)) hp_lt) := by
            intro x hx
            by_cases hex : ∃ r, ∃ (hr : r ≤ j), x = ch[r]'(by omega)
            · exact Or.inr hex
            · push Not at hex
              exact Or.inl (lt_of_lt_of_le hfj_lt (hgap x hx hex).1)
          let st₀' : CompState V := { st₀ with compCost := st₀.compCost + cPeek + 1 + cExp }
          have hinv₀' : PreRelaxInv G w s u st₀' :=
            ⟨hinv₀.heap_inv, hinv₀.popped_nodup, hinv₀.source_popped, hinv₀.source_parent,
             hinv₀.source_unpushed, hinv₀.u_in_popped, hinv₀.u_max_popped, hinv₀.popped_sorted,
             hinv₀.popped_lt_unpopped, hinv₀.popped_dist, hinv₀.dist_ge_spDist,
             hinv₀.other_edges_relaxed, hinv₀.heap_entries_iff, hinv₀.unpopped_disc_pushed,
             hinv₀.pushed_dist_ne_top, hinv₀.pushTime_inj, hinv₀.time_eq_pushed,
             hinv₀.popTime_iff, hinv₀.popTime_bounds, hinv₀.tree_spec, hinv₀.source_chain,
             hinv₀.u_head_ready, hinv₀.dist_top_parent_none⟩
          have hsk := skipChainPrefix_spec hw hreach hbu hinv₀' hhead₀ hoff₀ hpar_u hp_lt hstop
            j (by omega) hskip_hyp
          set st₁ := skipChainPrefix w ch (spDist G w s u) u j st₀'
          obtain ⟨hinv₁, hheap₁, hpt₁, hpush₁, hcost₁, hpop₁, hkeep₁, _, hpar₁⟩ := hsk
          set uj := ch[j]'(by omega)
          set uj1 := ch[j + 1]'(by omega)
          have huj_eq : ch.getD j u = uj := by
            simp [uj, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < ch.length)]
          have huj1_eq : ch.getD (j + 1) u = uj1 := by
            simp [uj1, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j + 1 < ch.length)]
          have hdj_eq : chainDist w ch (spDist G w s u) j = spDist G w s uj :=
            chainDist_eq_spDist hw hreach hbu j (by omega)
          have hadj_j : G.Adj uj uj1 :=
            bottleneck_consecutive_adj G hreach (hitem j (by omega)).1
              (by rw [(hitem j (by omega)).2, (hitem (j + 1) (by omega)).2]; omega)
          have hsp_j_add : spDist G w s uj1 = spDist G w s uj + w uj uj1 :=
            bottleneck_spDist_eq_add G hw hreach (hitem j (by omega)).1
              (hitem (j + 1) (by omega)).1
              (by rw [(hitem j (by omega)).2, (hitem (j + 1) (by omega)).2]; omega)
          have huj1_not_drop : uj1 ∉ (ch.take (j + 1)).drop 1 := fun hmem ↦ by
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
            simp only [List.length_drop, List.length_take] at hi
            simp only [List.getElem_drop, List.getElem_take] at hget
            have hsm := hch_mono (1 + i) (j + 1) (by omega) (by omega) (by omega)
            rw [hget] at hsm
            linarith
          have huj1_top₀ : st₀.dist uj1 = ⊤ :=
            chain_succ_dist_top hw hreach hbu hinv₀ hpar_u (by omega) (by omega)
          have huj1_top₁ : st₁.dist uj1 = ⊤ := (hkeep₁ uj1 huj1_not_drop).1.trans huj1_top₀
          dsimp only
          rw [huj_eq, huj1_eq, hdj_eq]
          have hre := compRelaxEdge_spec hw hreach hinv₁ hadj_j (hpar₁ uj1)
          set st₂ := compRelaxEdge w uj (spDist G w s uj) st₁ uj1
          obtain ⟨hinv₂, hpop₂, hpt₂, _, hrel_j1, _, hkeep₂, _, hnew₂, _, htop_spec⟩ := hre
          obtain ⟨htime₂, hcost_pot₂, _, _, hent₂⟩ := htop_spec huj1_top₁
          have hall_rel₂ : ∀ x ∈ st₂.popped, ∀ y, G.Adj x y →
              st₂.dist y ≤ ((spDist G w s x + w x y : ℝ) : WithTop ℝ) := by
            intro x hx y hxy
            by_cases hxj : x = uj
            · subst x
              by_cases hyj1 : y = uj1
              · subst y; exact hrel_j1
              · rcases bottleneck_nonnext_edge_cases hw hreach (hitem (j + 1) (by omega)).1
                    (by rw [(hitem j (by omega)).2, (hitem (j + 1) (by omega)).2]; omega)
                    hxy hyj1 with hnb | ⟨_, hle_uj⟩
                · have hy_pop₀ : y ∈ st₀.popped := by
                    by_contra hy_np
                    exact hstop j hj_lt_p (by omega)
                      ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr ⟨y, hxy, hy_np, hnb⟩)
                  have hy_pop₂ : y ∈ st₂.popped := by
                    rw [hpop₂, hpop₁]; exact List.mem_append_left _ hy_pop₀
                  rw [hinv₂.popped_dist y hy_pop₂]
                  exact WithTop.coe_le_coe.mpr
                    (spDist_triangle G hw (AllReachable.to_reachable G hreach uj) hxy)
                · have hy_pop₂ : y ∈ st₂.popped := by
                    by_contra hy_np
                    linarith [hinv₂.popped_lt_unpopped uj hinv₂.u_in_popped y hy_np]
                  rw [hinv₂.popped_dist y hy_pop₂]
                  exact WithTop.coe_le_coe.mpr
                    (spDist_triangle G hw (AllReachable.to_reachable G hreach uj) hxy)
            · exact hinv₂.other_edges_relaxed x hx hxj y hxy
          have hw_mem₂ : ((wMin, aW), dMin) ∈ st₂.heap.entries :=
            (hent₂ _).mpr (Or.inr (hheap₁.symm ▸ hw_mem))
          have hw_min₂ : ∀ q ∈ st₂.heap.entries, dMin ≤ q.2 := by
            intro q hq
            rcases (hent₂ q).mp hq with rfl | hq'
            · dsimp only; linarith
            · exact hw_min q (hheap₁ ▸ hq')
          obtain ⟨hdMin_eq, _⟩ := heap_min_is_spDist_min hw hreach hinv₂.source_popped
            hinv₂.dist_ge_spDist hall_rel₂ hinv₂.heap_entries_iff hinv₂.unpopped_disc_pushed
            hw_mem₂ hw_min₂
          have hw_nb : ¬ IsBottleneckVertex G s wMin := by
            intro hbw
            have hlt_u : spDist G w s u < spDist G w s wMin := by rw [← hdMin_eq]; exact hdu_lt_dMin
            have hle_p : spDist G w s wMin ≤ spDist G w s (ch[p]'hp_lt) := by
              rw [← hdMin_eq, ← hdp_eq]; exact not_lt.mp hcmp
            have hh1 : hopDist G s u < hopDist G s wMin := by
              by_contra hge
              exact not_le_of_gt hlt_u (bottleneck_spDist_le G hw hreach hbw (by omega))
            have hh2 : hopDist G s wMin ≤ hopDist G s (ch[p]'hp_lt) := by
              by_contra hge
              have hlt := bottleneck_spDist_lt G hw hreach (v := wMin) (hitem p hp_lt).1 (by omega)
                (fun h ↦ by rw [h] at hge; omega)
              linarith
            have hh2' : hopDist G s wMin ≤ hopDist G s u + p := by
              rw [(hitem p hp_lt).2] at hh2; exact hh2
            set r := hopDist G s wMin - hopDist G s u
            have hr1 : 1 ≤ r := by omega
            have hr_lt : r < ch.length := by omega
            have hw_eq_r : wMin = ch[r]'hr_lt :=
              eq_of_isBottleneckVertex G (hitem r hr_lt).1 (by rw [(hitem r hr_lt).2]; omega)
            have htop_w : st₀.dist (ch[r]'hr_lt) = ⊤ :=
              chain_succ_dist_top hw hreach hbu hinv₀ hpar_u hr1 hr_lt
            rw [← hw_eq_r, hw_dist₀] at htop_w
            cases htop_w
          have hw_np₂ : wMin ∉ st₂.popped := ((hinv₂.heap_entries_iff wMin aW dMin).mp hw_mem₂).1
          have hw_not_exp : wMin ∉ expDone := fun h ↦ hw_np₀ (hexpDone wMin h).1
          let seg' : V → ℕ × List V := Function.update seg wMin (j, ch.take (j + 1))
          have hpop_sub : ∀ x ∈ st₀.popped, x ∈ st₂.popped := fun x hx ↦ by
            rw [hpop₂, hpop₁]; exact List.mem_append_left _ hx
          have hkeep_pop₀ : ∀ x ∈ st₀.popped, st₂.parent x = st₀.parent x := fun x hx ↦ by
            have hnot_drop : x ∉ (ch.take (j + 1)).drop 1 := fun hmem ↦ by
              obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
              simp only [List.length_drop, List.length_take] at hi
              simp only [List.getElem_drop, List.getElem_take] at hget
              have hsm := hch_mono 0 (1 + i) (by omega) (by omega) (by omega)
              rw [h0 (by omega), hget] at hsm
              by_cases hxu : x = u
              · rw [hxu] at hsm; linarith
              · linarith [hinv₀.u_max_popped x hx hxu]
            have hne_top₁ : st₁.dist x ≠ ⊤ := by
              rw [hinv₁.popped_dist x (by rw [hpop₁]; exact List.mem_append_left _ hx)]; simp
            exact (hkeep₂ x hne_top₁).1.trans (hkeep₁ x hnot_drop).2.1
          have hkeep_push₀ : ∀ x, (st₀.pushTime x).isSome →
              st₂.parent x = st₀.parent x ∧ st₂.pushTime x = st₀.pushTime x := fun x hx ↦ by
            have hnot_drop : x ∉ (ch.take (j + 1)).drop 1 := fun hmem ↦ by
              obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
              simp only [List.length_drop, List.length_take] at hi
              simp only [List.getElem_drop, List.getElem_take] at hget
              have htop : st₀.dist (ch[1 + i]'(by omega)) = ⊤ :=
                chain_succ_dist_top hw hreach hbu hinv₀ hpar_u (by omega) (by omega)
              rw [hget] at htop
              cases hpx : st₀.pushTime x with
              | none => simp [hpx] at hx
              | some a => exact (hinv₀.pushed_dist_ne_top x a hpx).1 htop
            have hne_top₁ : st₁.dist x ≠ ⊤ := by
              rw [← hpush₁] at hx
              cases hpx : st₁.pushTime x with
              | none => simp [hpx] at hx
              | some a => exact (hinv₁.pushed_dist_ne_top x a hpx).1
            exact ⟨(hkeep₂ x hne_top₁).1.trans (hkeep₁ x hnot_drop).2.1,
              (hkeep₂ x hne_top₁).2.1.trans (by rw [hpush₁])⟩
          refine ⟨⟨hinv₂.heap_inv, hinv₂.popped_nodup, hinv₂.source_popped, hinv₂.source_parent,
            hinv₂.source_unpushed, hinv₂.popped_sorted, hinv₂.popped_lt_unpopped, hinv₂.popped_dist,
            hinv₂.dist_ge_spDist, hall_rel₂, hinv₂.heap_entries_iff, hinv₂.unpopped_disc_pushed,
            hinv₂.pushed_dist_ne_top, hinv₂.pushTime_inj, hinv₂.time_eq_pushed, hinv₂.popTime_iff,
            hinv₂.popTime_bounds, hinv₂.tree_spec, hinv₂.source_chain, ?_⟩,
            hinv₂.dist_top_parent_none,
            by rw [hpop₂, hpop₁, List.length_append]; dsimp only [st₀']; omega⟩
          refine ⟨expDone, some wMin, seg',
            fun r hr ↦ ⟨hpop_sub r (hexpDone r hr).1, (hexpDone r hr).2⟩,
            fun r hr ↦ by
              injection hr with hrw; subst r
              exact ⟨hw_np₂, hw_nb, hw_not_exp, aW, dMin, hw_mem₂, hw_min₂⟩,
            ?_, ?_, ?_, ?_⟩
          · intro r hr
            simp only [Option.toFinset_some, Finset.mem_union, Finset.mem_singleton] at hr
            rcases hr with hr_old | hr_eq
            · have hrne : r ≠ wMin := fun h ↦ hw_not_exp (h ▸ hr_old)
              simp only [seg', Function.update_of_ne hrne]
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hseg r hr_old
              exact ⟨h1, fun i hi ↦ hpop_sub _ (h2 i hi), h3, h4,
                fun q hq ↦ h5 q ((hkeep_pop₀ r (hexpDone r hr_old).1) ▸ hq), h6⟩
            · subst r
              simp only [seg', Function.update_self]
              have hlen_t : (ch.take (j + 1)).length = j + 1 := by simp; omega
              have hget0 : (ch.take (j + 1)).getD 0 s = u := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                simp [h0 (by omega)]
              refine ⟨hlen_t, fun i hi ↦ ?_, fun a b ha hb hab ↦ ?_, fun i hi ↦ ?_,
                fun q hq ↦ ?_, fun x hxu hxw ↦ ?_⟩
              · rw [List.getElem_take]
                by_cases hi0 : i = 0
                · subst hi0; rw [h0 (by omega)]; exact hpop_sub u hinv₀.u_in_popped
                · rw [hpop₂, hpop₁]; apply List.mem_append_right
                  rw [List.mem_iff_getElem]
                  refine ⟨i - 1, by simp; omega, ?_⟩
                  simp only [List.getElem_drop, List.getElem_take]
                  congr 1; omega
              · simp only [List.getElem_take]
                exact hch_mono a b (by omega) (by omega) hab
              · simp only [List.getElem_take]
                rw [← hdMin_eq]
                by_cases hij : i = j
                · subst hij; exact hfj_lt
                · exact (hch_mono i j (by omega) (by omega) (by omega)).trans hfj_lt
              · rw [hget0]
                have hw_par₀ : st₀.parent wMin = some q := by
                  have hps_w : (st₀.pushTime wMin).isSome := by simp [hw_push₀]
                  exact (hkeep_push₀ wMin hps_w).1.symm.trans hq
                have hw_ne_s : wMin ≠ s := fun h ↦ hw_np₀ (h ▸ hinv₀.source_popped)
                obtain ⟨q', hq'_pop, hq'_par, _, _, _, _⟩ :=
                  hinv₀.tree_spec wMin hw_ne_s (by rw [hw_dist₀]; simp)
                rw [hw_par₀] at hq'_par; injection hq'_par with hqq; subst q'
                exact hinv₀.u_max_popped q hq'_pop (fun h ↦ hpar_u wMin (h ▸ hw_par₀))
              · rw [hget0] at hxu
                rw [← hdMin_eq] at hxw
                have hx_np₀ : x ∉ st₀.popped := fun hmem ↦ by
                  by_cases hxeu : x = u
                  · rw [hxeu] at hxu; linarith
                  · linarith [hinv₀.u_max_popped x hmem hxeu]
                by_contra hx_not_in
                have hx_nch : ∀ r (hr : r ≤ j), x ≠ ch[r]'(by omega) := fun r hr hxr ↦ by
                  apply hx_not_in
                  rw [List.mem_iff_getElem]
                  exact ⟨r, by omega, by rw [List.getElem_take]; exact hxr.symm⟩
                linarith [(hgap x hx_np₀ hx_nch).1]
          · intro r₁ hr₁ r₂ hr₂ hne
            simp only [Option.toFinset_some, Finset.mem_union, Finset.mem_singleton] at hr₁ hr₂
            have hget0_w : (seg' wMin).2.getD 0 s = u := by
              simp only [seg', Function.update_self]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
              simp [h0 (by omega)]
            rcases hr₁ with h1 | hr1_eq <;> rcases hr₂ with h2 | hr2_eq
            · have hne1 : r₁ ≠ wMin := fun h ↦ hw_not_exp (h ▸ h1)
              have hne2 : r₂ ≠ wMin := fun h ↦ hw_not_exp (h ▸ h2)
              simp only [seg', Function.update_of_ne hne1, Function.update_of_ne hne2]
              exact hdisj r₁ h1 r₂ h2 hne
            · subst r₂; left; rw [hget0_w]
              have hr1_pop := (hexpDone r₁ h1).1
              have hr1_ne_u : r₁ ≠ u := fun h ↦ (hexpDone r₁ h1).2 (h ▸ hbu)
              exact hinv₀.u_max_popped r₁ hr1_pop hr1_ne_u
            · subst r₁; right; rw [hget0_w]
              have hr2_pop := (hexpDone r₂ h2).1
              have hr2_ne_u : r₂ ≠ u := fun h ↦ (hexpDone r₂ h2).2 (h ▸ hbu)
              exact hinv₀.u_max_popped r₂ hr2_pop hr2_ne_u
            · exact (hne (hr1_eq.trans hr2_eq.symm)).elim
          · intro v hv
            simp only [Option.toFinset_some]
            rcases hnew₂ v hv with hv_old | ⟨hv_eq, hv_par⟩
            · rw [hpush₁] at hv_old
              rcases hclass v hv_old with h1 | h2 | ⟨r, hr, hpar_r, hbv, hhop⟩ |
                  ⟨q, hpar_q, hbq, hbv, hhop, y, hy_nb, hqy, hy_case⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · have hrne : r ≠ wMin := fun h ↦ hw_not_exp (h ▸ hr)
                refine Or.inr (Or.inr (Or.inl ⟨r, Finset.mem_union_left _ hr, ?_, hbv, ?_⟩))
                · simp only [seg', Function.update_of_ne hrne]
                  exact (hkeep_push₀ v hv_old).1.trans hpar_r
                · simp only [seg', Function.update_of_ne hrne]; exact hhop
              · refine Or.inr (Or.inr (Or.inr ⟨q, (hkeep_push₀ v hv_old).1.trans hpar_q,
                  hbq, hbv, hhop, y, hy_nb, hqy, ?_⟩))
                rcases hy_case with hy_par | hy_fwd
                · left
                  have hynot : y ∉ (ch.take (j + 1)).drop 1 := fun hmem ↦ by
                    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
                    simp only [List.length_drop, List.length_take] at hi
                    simp only [List.getElem_drop, List.getElem_take] at hget
                    exact hy_nb (hget ▸ (hitem (1 + i) (by omega)).1)
                  have hy_ne_top₀ : st₀.dist y ≠ ⊤ := fun htop ↦ by
                    rw [hinv₀.dist_top_parent_none y htop] at hy_par; cases hy_par
                  have hy_ne_top₁ : st₁.dist y ≠ ⊤ := by
                    rw [(hkeep₁ y hynot).1]; exact hy_ne_top₀
                  exact (hkeep₂ y hy_ne_top₁).1.trans ((hkeep₁ y hynot).2.1.trans hy_par)
                · exact Or.inr hy_fwd
            · subst v
              refine Or.inr (Or.inr (Or.inl ⟨wMin, Finset.mem_union_right _ (by simp), ?_,
                (hitem (j + 1) (by omega)).1, ?_⟩))
              · simp only [seg', Function.update_self]
                have hgetj : (ch.take (j + 1)).getD j s = uj := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
                  simp [uj]
                rw [hgetj]; exact hv_par
              · simp only [seg', Function.update_self]
                have hgetj : (ch.take (j + 1)).getD j s = uj := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
                  simp [uj]
                rw [hgetj, (hitem j (by omega)).2, (hitem (j + 1) (by omega)).2]; omega
          · have hfwd_mono :
                (Finset.univ.filter fun e : V × V ↦
                  e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2).card ≤
                (Finset.univ.filter fun e : V × V ↦
                  e.1 ∈ st₂.popped ∧ IsForwardEdge G w s e.1 e.2).card := by
              refine Finset.card_le_card fun e he ↦ ?_
              obtain ⟨he1, _, he2⟩ := (Finset.mem_filter.mp he).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop_sub e.1 he1, he2⟩
            have hcard_u : (expDone ∪ (some wMin).toFinset).card = expDone.card + 1 := by
              rw [Option.toFinset_some, Finset.union_comm, Finset.singleton_union,
                Finset.card_insert_of_notMem hw_not_exp]
            have hsum_u : ∑ r ∈ expDone ∪ (some wMin).toFinset, Nat.log 2 ((seg' r).1 + 1) =
                (∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1)) + Nat.log 2 (j + 1) := by
              rw [Option.toFinset_some, Finset.union_comm, Finset.singleton_union,
                Finset.sum_insert hw_not_exp]
              have hcong : ∑ r ∈ expDone, Nat.log 2 ((seg' r).1 + 1) =
                  ∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hrne : r ≠ wMin := fun h ↦ hw_not_exp (h ▸ hr)
                simp [seg', hrne]
              rw [hcong]
              simp only [seg', Function.update_self, add_comm]
            have hpop_sum_eq :
                ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₀.popTime v).isSome),
                  (8 * Nat.log 2 ((st₀.popTime v).getD 0 - (st₀.pushTime v).getD 0) + 11) =
                ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₂.popTime v).isSome),
                  (8 * Nat.log 2 ((st₂.popTime v).getD 0 - (st₂.pushTime v).getD 0) + 11) := by
              rw [hpt₂, hpt₁]
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hv_ps : (st₀.pushTime v).isSome :=
                ((hinv₀.popTime_iff v).mp (Finset.mem_filter.mp hv).2).1
              rw [(hkeep_push₀ v hv_ps).2]
            rw [hheap₁] at htime₂
            rw [hcost₁, hheap₁] at hcost_pot₂
            dsimp only [st₀'] at hcost_pot₂ htime₂
            rw [hcard_u, hsum_u, ← hpop_sum_eq, htime₂]
            have hbd1 : (@Finset.filter _ (fun e : V × V ↦
                  e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
                  (Classical.decPred _) Finset.univ) =
                (Finset.univ.filter fun e : V × V ↦
                  e.1 ∈ st₀.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2) :=
              Finset.filter_congr_decidable _ _ _
            have hbd2 : (@Finset.filter _ (fun e : V × V ↦
                  e.1 ∈ st₂.popped ∧ IsForwardEdge G w s e.1 e.2)
                  (Classical.decPred _) Finset.univ) =
                (Finset.univ.filter fun e : V × V ↦
                  e.1 ∈ st₂.popped ∧ IsForwardEdge G w s e.1 e.2) :=
              Finset.filter_congr_decidable _ _ _
            rw [hbd1] at hbudget
            rw [hbd2]
            omega
  · -- Non-bottleneck `u`: just relax `compAdjList G u`!
    simp only [hbu, ↓reduceIte]
    have hfin := finish_relax_inv hw hreach hinv₀ hpar_u expDone seg hexpDone hseg hdisj hclass
      (fun _ _ _ _ hbz ↦ (hbu hbz).elim) (by omega)
    exact ⟨hfin.1, hfin.2.1, by rw [hfin.2.2]⟩

end Advance

end Papers.arxiv_2504_17327
