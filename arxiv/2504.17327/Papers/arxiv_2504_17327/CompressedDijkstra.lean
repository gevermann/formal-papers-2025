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

public import Papers.arxiv_2504_17327.CompressedAdvance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Repaired Bottleneck-Compressed Dijkstra and Theorem `\ref{theo:dijkstra_compressed_comparisons}`

Formalizes the repaired bottleneck-compressed variant of Algorithm 2 (`main.tex:548-570`),
proving full shortest-path correctness (`compressedDijkstra_correct`,
`compressedDijkstra_isDistOrder`) and the unconditional `O(m_f + log ℓ)` comparison bound
(`compressedDijkstra_comparisons`, Theorem `\ref{theo:dijkstra_compressed_comparisons}`,
`main.tex:608-610`):
```
(compressedDijkstra G w s).compCost ≤
  54 * forwardEdgeCount G w s + 408 * Nat.log 2 (numLinearizations G s)
```
with zero additive constant (exact `0` comparisons when `m_f = 0` and `ℓ(G, s) = 1`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section Algorithm

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Initial state of repaired Bottleneck-Compressed Dijkstra: finalizes `s` at distance `0` and
immediately advances from `s` (`0` heap ops and `0` comparisons if `n̄ = 0`). -/
noncomputable def compInit (G : Digraph V) (w : V → V → ℝ) (s : V) : CompState V :=
  let st₀ : CompState V :=
    { heap := BucketHeap.empty
      dist := Function.update (fun _ ↦ (⊤ : WithTop ℝ)) s (0 : ℝ)
      parent := fun _ ↦ none
      pushTime := fun _ ↦ none
      popTime := fun _ ↦ none
      chainHead := fun _ ↦ s
      chainOffset := fun _ ↦ 0
      popped := [s]
      compCost := 0 }
  advanceFrom G w s s 0 st₀

/-- Single main-loop iteration: pop the minimum vertex from `st.heap` and call `advanceFrom`. -/
noncomputable def compStep (G : Digraph V) (w : V → V → ℝ) (s : V)
    (st : CompState V) : CompState V :=
  if st.heap.size = 0 then st
  else
    let (p?, H', _, cPop) := st.heap.pop
    match p? with
    | none => st
    | some ((u, _), du) =>
      let st₁ : CompState V :=
        { st with
          heap := H'
          popTime := Function.update st.popTime u (some st.heap.time)
          popped := st.popped ++ [u]
          compCost := st.compCost + cPop }
      advanceFrom G w s u du st₁

/-- Run `k` iterations of `compStep`. -/
noncomputable def compLoop (G : Digraph V) (w : V → V → ℝ) (s : V) :
    ℕ → CompState V → CompState V
  | 0, st => st
  | k + 1, st => compLoop G w s k (compStep G w s st)

/-- Repaired Bottleneck-Compressed Dijkstra (repaired Algorithm 2, `main.tex:548-570`). -/
noncomputable def compressedDijkstra (G : Digraph V) (w : V → V → ℝ) (s : V) : CompState V :=
  compLoop G w s (Fintype.card V) (compInit G w s)

end Algorithm

/-! ## Loop invariant preservation: `compInit`, `compStep`, `compLoop` -/

section Invariant

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Initial state `compInit G w s` satisfies `CompInv` and has `popped.length ≥ 1`. -/
private theorem compInit_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) :
    let st := compInit G w s
    CompInv G w s st ∧ (∀ x, st.dist x = ⊤ → st.parent x = none) ∧ 1 ≤ st.popped.length := by
  classical
  let st₀ : CompState V :=
    { heap := BucketHeap.empty
      dist := Function.update (fun _ ↦ (⊤ : WithTop ℝ)) s (0 : ℝ)
      parent := fun _ ↦ none
      pushTime := fun _ ↦ none
      popTime := fun _ ↦ none
      chainHead := fun _ ↦ s
      chainOffset := fun _ ↦ 0
      popped := [s]
      compCost := 0 }
  have hinv₀ : PreRelaxInv G w s s st₀ := by
    refine ⟨BucketHeap.empty_inv, List.nodup_singleton s, List.mem_singleton_self s, rfl, rfl,
      List.mem_singleton_self s, fun x hx hxs ↦ (hxs (List.mem_singleton.mp hx)).elim,
      (fun i j hi hj hij ↦ by simp [st₀] at hi hj; omega),
      (fun x hx y hy ↦ by
        simp only [st₀, List.mem_singleton] at hx hy
        subst x
        rw [spDist_self G hw]
        have hy_ne : y ≠ s := hy
        obtain ⟨q, _, hqy, hdist_eq⟩ :=
          exists_pred_spDist_eq G hw (AllReachable.to_reachable G hreach y) hy_ne
        linarith [spDist_nonneg G hw (AllReachable.to_reachable G hreach q),
          IsPosWeight.pos G hw hqy]),
      (fun x hx ↦ by
        simp only [st₀, List.mem_singleton] at hx; subst x
        simp [st₀, spDist_self G hw]),
      (fun x d hd ↦ by
        dsimp only [st₀] at hd
        by_cases hxs : x = s
        · subst x; simp only [Function.update_self, WithTop.coe_eq_coe] at hd
          rw [spDist_self G hw, ← hd]
        · simp [hxs] at hd),
      fun x hx hxs ↦ (hxs (List.mem_singleton.mp hx)).elim,
      (fun x a d ↦ by
        simp only [st₀, BucketHeap.entries_empty, List.not_mem_nil, false_iff, not_and]
        intro _ h; cases h),
      (fun x hx hne ↦ by
        simp only [st₀, List.mem_singleton] at hx
        simp [st₀, hx] at hne),
      (fun _ _ h ↦ by cases h),
      (fun _ _ _ h ↦ by cases h),
      (by simp [st₀, BucketHeap.time_empty]),
      (fun _ ↦ by simp [st₀]),
      (fun _ _ _ h ↦ by cases h),
      (fun x hxs hne ↦ by simp [st₀, hxs] at hne),
      ⟨rfl, rfl⟩, Or.inl rfl, fun _ _ ↦ rfl⟩
  have hres := advanceFrom_inv hw hreach hinv₀ rfl rfl (fun _ h ↦ by cases h)
    ∅ (fun _ ↦ (0, [])) 0
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by simp [st₀] at h)
    (by simp [st₀, BucketHeap.potential_empty, BucketHeap.time_empty])
    (fun h ↦ by simp [st₀, BucketHeap.size_empty] at h)
  rw [spDist_self G hw s] at hres
  unfold compInit
  change CompInv G w s (advanceFrom G w s s 0 st₀) ∧ _ ∧ _
  exact ⟨hres.1, hres.2.1, by simpa [st₀] using hres.2.2⟩

/-- One step `compStep` preserves `CompInv` and strictly increases `popped.length` whenever
not all vertices have been popped yet. -/
private theorem compStep_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    {st : CompState V} (hinv : CompInv G w s st)
    (htop_par : ∀ x, st.dist x = ⊤ → st.parent x = none) :
    let st' := compStep G w s st
    CompInv G w s st' ∧
    (∀ x, st'.dist x = ⊤ → st'.parent x = none) ∧
    (st.popped.length < Fintype.card V → st.popped.length + 1 ≤ st'.popped.length) ∧
    (st.popped.length = Fintype.card V → st'.popped.length = Fintype.card V) := by
  classical
  by_cases hsz0 : st.heap.size = 0
  · have hall : ∀ v : V, v ∈ st.popped := by
      by_contra hnot; push Not at hnot
      obtain ⟨v, hv_np⟩ := hnot
      obtain ⟨walk⟩ := Reachable.nonempty G (AllReachable.to_reachable G hreach v)
      have hex_edge : ∀ {a b : V} (p : DirWalk G a b), a ∈ st.popped → b ∉ st.popped →
          ∃ x ∈ st.popped, ∃ y ∉ st.popped, G.Adj x y := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact (hb ha).elim
        | cons huv rest ih =>
          intro ha hb
          rename_i u' v' w'
          by_cases hv' : v' ∈ st.popped
          · exact ih hv' hb
          · exact ⟨u', ha, v', hv', huv⟩
      obtain ⟨x, hx_pop, y, hy_np, hxy⟩ := hex_edge walk hinv.source_popped hv_np
      have hrel := hinv.popped_edges_relaxed x hx_pop y hxy
      have hdy_ne : st.dist y ≠ ⊤ := fun htop ↦ by
        rw [htop] at hrel; exact not_le_of_gt (WithTop.coe_lt_top _) hrel
      have hy_ps := hinv.unpopped_disc_pushed y hy_np hdy_ne
      cases hay : st.pushTime y with
      | none => simp [hay] at hy_ps
      | some ay =>
        cases hdy : st.dist y with
        | top => exact hdy_ne hdy
        | coe dy =>
          have hmem := (hinv.heap_entries_iff y ay dy).mpr ⟨hy_np, hay, hdy⟩
          exact bucketHeap_entries_nil_of_size_zero hinv.heap_inv hsz0 _ hmem
    have hcard : st.popped.length = Fintype.card V := by
      have h1 : st.popped.toFinset = Finset.univ := by ext v; simp [hall v]
      rw [← List.toFinset_card_of_nodup hinv.popped_nodup, h1, Finset.card_univ]
    unfold compStep
    simp only [hsz0, ↓reduceIte]
    exact ⟨hinv, htop_par, fun h ↦ by omega, fun _ ↦ hcard⟩
  · have hpos : 0 < st.heap.size := by omega
    have hps := BucketHeap.pop_spec hinv.heap_inv hpos
    unfold compStep
    simp only [hsz0, ↓reduceIte]
    rcases hp : st.heap.pop with ⟨p?, H', tPop, cPop⟩
    rw [hp] at hps
    dsimp only at hps
    obtain ⟨u, au, du, hp_eq, hu_mem, hu_min, hau_lt, hH'_inv, hH'_time, _, hH'_perm, _,
      hH'_comp⟩ := hps
    subst hp_eq
    dsimp only
    obtain ⟨hu_np, hu_push, hu_dist⟩ := (hinv.heap_entries_iff u au du).mp hu_mem
    obtain ⟨hdu_eq, hu_sp_min⟩ := heap_min_is_spDist_min hw hreach hinv.source_popped
      hinv.dist_ge_spDist hinv.popped_edges_relaxed hinv.heap_entries_iff
      hinv.unpopped_disc_pushed hu_mem hu_min
    subst hdu_eq
    have hu_ne_s : u ≠ s := fun h ↦ hu_np (h ▸ hinv.source_popped)
    obtain ⟨_, _, _, _, _, hu_chain_fn, _⟩ :=
      hinv.tree_spec u hu_ne_s (by rw [hu_dist]; simp)
    obtain ⟨hhead_u, hoff_u, _⟩ := hu_chain_fn au hu_push
    set st₁ : CompState V :=
      { st with
        heap := H'
        popTime := Function.update st.popTime u (some st.heap.time)
        popped := st.popped ++ [u]
        compCost := st.compCost + cPop }
    have hpar_u : ∀ x, st₁.parent x ≠ some u := fun x hpar ↦ by
      have hne_top : st.dist x ≠ ⊤ := fun htop ↦ by rw [htop_par x htop] at hpar; cases hpar
      have hxs : x ≠ s := fun h ↦ by rw [h, hinv.source_parent] at hpar; cases hpar
      obtain ⟨q, hq_pop, hq_par, _, _, _, _⟩ := hinv.tree_spec x hxs hne_top
      rw [hpar] at hq_par; injection hq_par with hqu
      exact hu_np (hqu ▸ hq_pop)
    have hu_lt_unpop : ∀ y ∉ st₁.popped, spDist G w s u < spDist G w s y := fun y hy ↦ by
      have hy_np : y ∉ st.popped := fun h ↦ hy (List.mem_append_left _ h)
      have hyu : y ≠ u := fun h ↦ hy (List.mem_append_right _ (by simp [h]))
      rcases eq_or_lt_of_le (hu_sp_min y hy_np) with heq | hlt
      · exact (hyu (HasDistinctDists.injective G hdist heq.symm)).elim
      · exact hlt
    have hinv₁ : PreRelaxInv G w s u st₁ := by
      refine ⟨hH'_inv,
        List.nodup_append.mpr ⟨hinv.popped_nodup, List.nodup_singleton u,
          fun a ha b hb hab ↦ hu_np (by
            simp only [List.mem_singleton] at hb; rw [← hb, ← hab]; exact ha)⟩,
        List.mem_append_left _ hinv.source_popped, hinv.source_parent, hinv.source_unpushed,
        List.mem_append_right _ (by simp),
        (fun x hx hxu ↦ by
          rcases List.mem_append.mp hx with hx₀ | hx₁
          · exact hinv.popped_lt_unpopped x hx₀ u hu_np
          · simp only [List.mem_singleton] at hx₁; exact (hxu hx₁).elim),
        (fun i j hi hj hij ↦ ?_),
        (fun x hx y hy ↦ by
          rcases List.mem_append.mp hx with hx₀ | hx₁
          · exact (hinv.popped_lt_unpopped x hx₀ u hu_np).trans (hu_lt_unpop y hy)
          · simp only [List.mem_singleton] at hx₁; subst hx₁; exact hu_lt_unpop y hy),
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx₀ | hx₁
          · exact hinv.popped_dist x hx₀
          · simp only [List.mem_singleton] at hx₁; subst hx₁; exact hu_dist),
        hinv.dist_ge_spDist,
        (fun x hx hxu y hy ↦ by
          rcases List.mem_append.mp hx with hx₀ | hx₁
          · exact hinv.popped_edges_relaxed x hx₀ y hy
          · simp only [List.mem_singleton] at hx₁; exact (hxu hx₁).elim),
        (fun x ax d ↦ ?_),
        fun x hx hne ↦ hinv.unpopped_disc_pushed x (fun h ↦ hx (List.mem_append_left _ h)) hne,
        (fun x ax hax ↦ by
          have := hinv.pushed_dist_ne_top x ax hax; exact ⟨this.1, by dsimp only [st₁]; omega⟩),
        hinv.pushTime_inj, hH'_time.trans hinv.time_eq_pushed,
        (fun x ↦ by
          by_cases hxu : x = u
          · subst x; simp [st₁, hu_push]
          · simp [st₁, hxu, hinv.popTime_iff x]),
        (fun x ax bx hax hbx ↦ by
          dsimp only [st₁] at hbx ⊢
          by_cases hxu : x = u
          · subst x
            simp only [Function.update_self, Option.some.injEq] at hbx; subst hbx
            rw [hu_push] at hax; injection hax with ha_eq; subst ha_eq
            exact ⟨hau_lt, by omega⟩
          · simp only [Function.update_of_ne hxu] at hbx
            have := hinv.popTime_bounds x ax bx hax hbx
            exact ⟨this.1, by omega⟩),
        (fun x hxs hne ↦ ?_),
        hinv.source_chain,
        Or.inr ⟨st.heap.time, by simp [st₁, hhead_u], by dsimp only [st₁]; omega⟩,
        htop_par⟩
      · simp only [st₁, List.length_append, List.length_singleton] at hi hj
        by_cases hj_last : j = st.popped.length
        · subst hj_last
          dsimp only [st₁]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact hinv.popped_lt_unpopped _ (List.getElem_mem (by omega)) u hu_np
        · dsimp only [st₁]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hinv.popped_sorted i j (by omega) (by omega) hij
      · constructor
        · intro hmem
          have hmem₀ : ((x, ax), d) ∈ st.heap.entries :=
            hH'_perm.symm.subset (List.mem_cons_of_mem _ hmem)
          obtain ⟨hx_np, hpx, hdx⟩ := (hinv.heap_entries_iff x ax d).mp hmem₀
          have hxu : x ≠ u := fun h ↦ by
            subst x
            have hnd := hinv.heap_inv.elem_nodup
            have hperm_map : (st.heap.entries.map fun p ↦ p.1.1).Perm
                (u :: (H'.entries.map fun p ↦ p.1.1)) := by simpa using hH'_perm.map (·.1.1)
            have hnot_in := (List.nodup_cons.mp (hperm_map.nodup_iff.mp hnd)).1
            exact hnot_in (List.mem_map.mpr ⟨((u, ax), d), hmem, rfl⟩)
          exact ⟨by simp [st₁, hx_np, hxu], hpx, hdx⟩
        · rintro ⟨hx_np, hpx, hdx⟩
          have hx_np₀ : x ∉ st.popped := fun h ↦ hx_np (List.mem_append_left _ h)
          have hxu : x ≠ u := fun h ↦ hx_np (List.mem_append_right _ (by simp [h]))
          have hmem₀ := (hinv.heap_entries_iff x ax d).mpr ⟨hx_np₀, hpx, hdx⟩
          rcases List.mem_cons.mp (hH'_perm.subset hmem₀) with heq | hmem'
          · injection heq with h1 _; injection h1 with h2 _; exact (hxu h2).elim
          · exact hmem'
      · obtain ⟨q, hq_pop, hq_par, hq_adj, hq_lt, hq_push, hq_skip⟩ := hinv.tree_spec x hxs hne
        refine ⟨q, List.mem_append_left _ hq_pop, hq_par, hq_adj, hq_lt, fun a ha ↦ ?_,
          fun hn ↦ ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hq_push a ha
          refine ⟨h1, h2, ?_⟩
          rcases h3 with hs | ⟨b, hb, hba⟩
          · exact Or.inl hs
          · right
            have hne_u : st.chainHead q ≠ u := fun h ↦ by
              have hpop_u : (st.popTime u).isSome := by rw [← h, hb]; rfl
              exact hu_np ((hinv.popTime_iff u).mp hpop_u).2
            exact ⟨b, by simp [st₁, hne_u, hb], hba⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq_skip hn
          exact ⟨List.mem_append_left _ h1, h2, h3, h4, h5, h6⟩
    obtain ⟨expDone, pending, seg, hexpDone, hpend, hseg, hdisj, hclass, hbud⟩ := hinv.comp_account
    have hpend_eq : ∀ r, pending = some r → r = u := fun r hr ↦ by
      obtain ⟨hr_np, _, _, ar, dr, hr_mem, hr_min⟩ := hpend r hr
      obtain ⟨_, hr_sp_min⟩ := heap_min_is_spDist_min hw hreach hinv.source_popped
        hinv.dist_ge_spDist hinv.popped_edges_relaxed hinv.heap_entries_iff
        hinv.unpopped_disc_pushed hr_mem hr_min
      have heq_sp : spDist G w s r = spDist G w s u :=
        le_antisymm (hr_sp_min u hu_np) (hu_sp_min r hr_np)
      exact HasDistinctDists.injective G hdist heq_sp
    let expDone' : Finset V := expDone ∪ pending.toFinset
    have hexpDone' : ∀ r ∈ expDone', r ∈ st₁.popped ∧ ¬ IsBottleneckVertex G s r := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with h1 | h2
      · exact ⟨List.mem_append_left _ (hexpDone r h1).1, (hexpDone r h1).2⟩
      · cases hp' : pending with
        | none => simp [hp'] at h2
        | some r₀ =>
          simp only [hp', Option.toFinset_some, Finset.mem_singleton] at h2; subst r
          have hr₀_eq : r₀ = u := hpend_eq r₀ hp'
          exact ⟨hr₀_eq ▸ List.mem_append_right _ (by simp), (hpend r₀ hp').2.1⟩
    have hu_not_popTime : ¬ (st.popTime u).isSome := fun h ↦ hu_np ((hinv.popTime_iff u).mp h).2
    have hpop_sum_step :
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ (st₁.popTime v).isSome),
          (8 * Nat.log 2 ((st₁.popTime v).getD 0 - (st₁.pushTime v).getD 0) + 11)) =
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ (st.popTime v).isSome),
          (8 * Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0) + 11)) +
        (8 * Nat.log 2 (st.heap.time - au) + 11) := by
      have hset : (Finset.univ.filter fun v : V ↦ (st₁.popTime v).isSome) =
          insert u (Finset.univ.filter fun v : V ↦ (st.popTime v).isSome) := by
        ext x; by_cases hxu : x = u <;> simp [st₁, hxu]
      rw [hset, Finset.sum_insert (by simp [hu_not_popTime])]
      have hcong : ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st.popTime v).isSome),
          (8 * Nat.log 2 ((st₁.popTime v).getD 0 - (st₁.pushTime v).getD 0) + 11) =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ (st.popTime v).isSome),
          (8 * Nat.log 2 ((st.popTime v).getD 0 - (st.pushTime v).getD 0) + 11) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvu : v ≠ u := fun h ↦ hu_not_popTime (h ▸ (Finset.mem_filter.mp hv).2)
        simp [st₁, hvu]
      rw [hcong, add_comm]
      simp [st₁, hu_push]
    have hfwd_eq :
        (Finset.univ.filter fun e : V × V ↦
          e.1 ∈ st.popped ∧ IsForwardEdge G w s e.1 e.2) =
        (Finset.univ.filter fun e : V × V ↦
          e.1 ∈ st₁.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, st₁, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, fun h ↦ hu_np (h ▸ h1), h2⟩
      · rintro ⟨h1 | h1, hne, h2⟩
        · exact ⟨h1, h2⟩
        · exact (hne h1).elim
    have hres := advanceFrom_inv hw hreach hinv₁ hhead_u hoff_u hpar_u expDone' seg 2
      hexpDone'
      (fun r hr ↦ by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hseg r hr
        exact ⟨h1, fun i hi ↦ List.mem_append_left _ (h2 i hi), h3, h4, h5, h6⟩)
      hdisj hclass
      (by
        rw [hpop_sum_step]
        dsimp only [st₁, expDone']
        rw [hH'_time]
        have hbd1 : (@Finset.filter _ (fun e : V × V ↦
              e.1 ∈ st.popped ∧ IsForwardEdge G w s e.1 e.2)
              (Classical.decPred _) Finset.univ) =
            (Finset.univ.filter fun e : V × V ↦
              e.1 ∈ st.popped ∧ IsForwardEdge G w s e.1 e.2) :=
          Finset.filter_congr_decidable _ _ _
        have hbd2 : (@Finset.filter _ (fun e : V × V ↦
              e.1 ∈ st₁.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
              (Classical.decPred _) Finset.univ) =
            (Finset.univ.filter fun e : V × V ↦
              e.1 ∈ st₁.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2) :=
          Finset.filter_congr_decidable _ _ _
        rw [hbd1] at hbud
        change _ ≤ _ + 15 * (@Finset.filter _ (fun e : V × V ↦
              e.1 ∈ st₁.popped ∧ e.1 ≠ u ∧ IsForwardEdge G w s e.1 e.2)
              (Classical.decPred _) Finset.univ).card + _ + _ + _
        rw [hbd2, ← hfwd_eq]
        omega)
      (fun _ ↦ le_rfl)
    refine ⟨hres.1, hres.2.1, fun _ ↦ ?_, fun hcard ↦ ?_⟩
    · have := hres.2.2; simp only [st₁, List.length_append, List.length_singleton] at this; omega
    · have hle : (advanceFrom G w s u (spDist G w s u) st₁).popped.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hres.1.popped_nodup]
        exact Finset.card_le_univ _
      have hge := hres.2.2
      simp only [st₁, List.length_append, List.length_singleton] at hge hle
      omega

/-- Induction over `k` steps of `compLoop`. -/
private theorem compLoop_inv {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s) :
    ∀ (k : ℕ) (st : CompState V),
      CompInv G w s st → (∀ x, st.dist x = ⊤ → st.parent x = none) →
      let st' := compLoop G w s k st
      CompInv G w s st' ∧
      (∀ x, st'.dist x = ⊤ → st'.parent x = none) ∧
      min (Fintype.card V) (st.popped.length + k) ≤ st'.popped.length := by
  intro k
  induction k with
  | zero =>
    intro st hinv htp
    exact ⟨hinv, htp, by simp [compLoop]⟩
  | succ k ih =>
    intro st hinv htp
    obtain ⟨hinv₁, htp₁, hinc, hkeep⟩ := compStep_inv hw hreach hdist hinv htp
    obtain ⟨hinv₂, htp₂, hlen₂⟩ := ih (compStep G w s st) hinv₁ htp₁
    refine ⟨hinv₂, htp₂, ?_⟩
    by_cases hlt : st.popped.length < Fintype.card V
    · have h1 := hinc hlt
      have : min (Fintype.card V) (st.popped.length + (k + 1)) ≤
          min (Fintype.card V) ((compStep G w s st).popped.length + k) := by omega
      exact this.trans hlen₂
    · have hle : st.popped.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hinv.popped_nodup]
        exact Finset.card_le_univ _
      have heq := hkeep (by omega)
      have : min (Fintype.card V) (st.popped.length + (k + 1)) ≤
          min (Fintype.card V) ((compStep G w s st).popped.length + k) := by omega
      exact this.trans hlen₂

end Invariant

/-! ## Correctness and Theorem `\ref{theo:dijkstra_compressed_comparisons}` (`main.tex:608-610`) -/

section MainTheorems

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Full shortest-path correctness of repaired Bottleneck-Compressed Dijkstra
(`compressedDijkstra`): every vertex is extracted exactly once in strictly increasing `spDist`
order, with exact finalized distance `spDist G w s v`. -/
theorem compressedDijkstra_correct (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s) :
    let res := compressedDijkstra G w s
    res.popped.length = Fintype.card V ∧
    res.popped.Nodup ∧
    (∀ v : V, v ∈ res.popped) ∧
    (∀ v : V, res.dist v = (spDist G w s v : WithTop ℝ)) ∧
    (∀ i j (hi : i < res.popped.length) (hj : j < res.popped.length),
      i < j → spDist G w s res.popped[i] < spDist G w s res.popped[j]) := by
  obtain ⟨hinv₀, htp₀, hlen₀⟩ := compInit_inv hw hreach
  obtain ⟨hinv, _, hlen⟩ :=
    compLoop_inv hw hreach hdist (Fintype.card V) (compInit G w s) hinv₀ htp₀
  dsimp only [compressedDijkstra]
  set res := compLoop G w s (Fintype.card V) (compInit G w s)
  have hle : res.popped.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hinv.popped_nodup]
    exact Finset.card_le_univ _
  have hlen_eq : res.popped.length = Fintype.card V := by omega
  have hall : ∀ v : V, v ∈ res.popped := fun v ↦ by
    have hcard : res.popped.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hinv.popped_nodup, hlen_eq]
    have huniv : res.popped.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  exact ⟨hlen_eq, hinv.popped_nodup, hall, fun v ↦ hinv.popped_dist v (hall v), hinv.popped_sorted⟩

/-- Under `HasDistinctDists`, the tail of `(compressedDijkstra G w s).popped` (after `s`) realizes
the unique shortest-path distance ordering `IsDistOrder G w s`. -/
theorem compressedDijkstra_isDistOrder (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s) :
    ∃ L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s},
      IsDistOrder G w s L ∧
      ∀ i : Fin (Fintype.card {v : V // v ≠ s}),
        (L i).1 = (compressedDijkstra G w s).popped[i.1 + 1]'(by
          have hlen := (compressedDijkstra_correct G hw hreach hdist).1
          have hcard : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
            rw [Fintype.card_subtype,
              show Finset.univ.filter (fun v : V ↦ v ≠ s) = Finset.univ.erase s from by
                ext x; simp,
              Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
            have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
          omega) := by
  obtain ⟨hlen, hnd, hall, _, hsort⟩ := compressedDijkstra_correct G hw hreach hdist
  set res := compressedDijkstra G w s
  have hcard_ne : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun v : V ↦ v ≠ s) = Finset.univ.erase s from by ext x; simp,
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
  have hpos_len : 0 < res.popped.length := by rw [hlen]; exact Fintype.card_pos_iff.mpr ⟨s⟩
  have h0_eq : res.popped[0]'hpos_len = s := by
    by_contra hne
    obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp (hall s)
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hne (by simpa [h0] using hjs)
    have hlt := hsort 0 j hpos_len hj hj_pos
    rw [hjs, spDist_self G hw] at hlt
    linarith [spDist_nonneg G hw (AllReachable.to_reachable G hreach (res.popped[0]'hpos_len))]
  let f : Fin (Fintype.card {v : V // v ≠ s}) → {v : V // v ≠ s} := fun i ↦
    ⟨res.popped[i.1 + 1]'(by omega), fun hs ↦ by
      have hlt := hsort 0 (i.1 + 1) hpos_len (by omega) (by omega)
      rw [h0_eq, hs] at hlt; linarith⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval : res.popped[i.1 + 1]'(by omega) = res.popped[j.1 + 1]'(by omega) :=
      congrArg Subtype.val hij
    have heq : (⟨i.1 + 1, by omega⟩ : Fin res.popped.length) = ⟨j.1 + 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hval
    have hfin := congrArg Fin.val heq
    dsimp only at hfin
    exact Fin.ext (by omega)
  let L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨L, IsDistOrder.mk G fun i j hij ↦ hsort (i.1 + 1) (j.1 + 1) (by omega) (by omega)
    (by omega), fun _ ↦ rfl⟩

/-- Theorem `\ref{theo:dijkstra_compressed_comparisons}` (`main.tex:608-610`):
repaired Bottleneck-Compressed Dijkstra (`compressedDijkstra`) performs at most
`54 * m_f(G, s, w) + 408 * Nat.log 2 ℓ(G, s)` edge-weight comparisons on every directed graph `G`
with positive edge weights `w` and distinct shortest-path distances (with zero additive constant:
exact `0` comparisons when `m_f = 0` and `ℓ(G, s) = 1`). -/
theorem compressedDijkstra_comparisons (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s) :
    (compressedDijkstra G w s).compCost ≤
      54 * forwardEdgeCount G w s + 408 * Nat.log 2 (numLinearizations G s) := by
  classical
  obtain ⟨hinv₀, htp₀, hlen₀⟩ := compInit_inv hw hreach
  obtain ⟨hinv, _, hlen⟩ :=
    compLoop_inv hw hreach hdist (Fintype.card V) (compInit G w s) hinv₀ htp₀
  dsimp only [compressedDijkstra]
  set res := compLoop G w s (Fintype.card V) (compInit G w s)
  have hle : res.popped.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hinv.popped_nodup]; exact Finset.card_le_univ _
  have hlen_eq : res.popped.length = Fintype.card V := by omega
  have hall : ∀ v : V, v ∈ res.popped := fun v ↦ by
    have hcard : res.popped.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hinv.popped_nodup, hlen_eq]
    exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ v)
  obtain ⟨expDone, pending, seg, hexpDone, hpend, hseg, hdisj, hclass, hbud⟩ := hinv.comp_account
  have hpend_none : pending = none := by
    cases hp : pending with
    | none => rfl
    | some r => exact ((hpend r hp).1 (hall r)).elim
  subst hpend_none
  simp only [Option.toFinset_none, Finset.union_empty] at hseg hdisj hclass hbud
  -- Bound 1: `C1.card ≤ 2 * (|V| - d)` and `expDone.card ≤ C1.card`.
  let C1 := Finset.univ.filter fun v : V ↦ ¬ IsBottleneckVertex G s v
  have hC1_le_diff : C1.card ≤ 2 * (Fintype.card V - bfsDepth G s) := by
    have hge1 : ∀ k ∈ Finset.range (bfsDepth G s), 1 ≤ (bfsLevel G s k).card := fun k hk ↦
      Finset.card_pos.mpr (bfsLevel_nonempty G hreach (Finset.mem_range.mp hk))
    have hsum_all := sum_card_bfsLevel G s
    have hdiff : Fintype.card V - bfsDepth G s =
        ∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1) := by
      have hadd : (∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1)) +
          bfsDepth G s = Fintype.card V := by
        calc (∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1)) + bfsDepth G s
            = ∑ k ∈ Finset.range (bfsDepth G s), (((bfsLevel G s k).card - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          _ = ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card :=
              Finset.sum_congr rfl fun k hk ↦ by have := hge1 k hk; omega
          _ = Fintype.card V := hsum_all
      omega
    have hC1_sum : C1.card = ∑ k ∈ Finset.range (bfsDepth G s),
        if (bfsLevel G s k).card = 1 then 0 else (bfsLevel G s k).card := by
      rw [Finset.card_filter]
      have hsplit : ∀ v : V, (if ¬ IsBottleneckVertex G s v then (1 : ℕ) else 0) =
          ∑ k ∈ Finset.range (bfsDepth G s),
            if hopDist G s v = k ∧ (bfsLevel G s k).card ≠ 1 then 1 else 0 := fun v ↦ by
        rw [Finset.sum_eq_single (hopDist G s v)]
        · by_cases h1 : (bfsLevel G s (hopDist G s v)).card = 1 <;>
            simp [isBottleneckVertex_iff, h1]
        · intro k _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (hopDist_lt_bfsDepth G s v))).elim
      rw [Finset.sum_congr rfl (fun v _ ↦ hsplit v), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : (bfsLevel G s k).card = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        rw [← Finset.card_filter]
        congr 1; ext v; simp [mem_bfsLevel_iff]
    rw [hC1_sum, hdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have := hge1 k hk
    split_ifs <;> omega
  have hexp_le_C1 : expDone.card ≤ C1.card := Finset.card_le_card fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hexpDone r hr).2⟩
  -- Bound 2: `res.heap.time ≤ 3 * C1.card + nonBottleneckCount G s + forwardEdgeCount G w s`.
  have htime_le : res.heap.time ≤
      3 * C1.card + nonBottleneckCount G s + forwardEdgeCount G w s := by
    rw [hinv.time_eq_pushed]
    let S_push := Finset.univ.filter fun v : V ↦ (res.pushTime v).isSome
    let C2 := Finset.univ.filter fun v : V ↦
      v ≠ s ∧ IsBottleneckVertex G s v ∧ (bfsLevel G s (hopDist G s v - 1)).card ≠ 1
    let C3 := S_push.filter fun v ↦
      ∃ r ∈ expDone, res.parent v = some ((seg r).2.getD (seg r).1 s) ∧
        IsBottleneckVertex G s v ∧
        hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1
    let C4a := S_push.filter fun v ↦
      ∃ p, res.parent v = some p ∧ IsBottleneckVertex G s p ∧
        IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 ∧
        ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj p y ∧ res.parent y = some p
    let C4b := S_push.filter fun v ↦
      ∃ p, res.parent v = some p ∧ IsBottleneckVertex G s p ∧
        IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 ∧
        ∃ y, ¬ IsBottleneckVertex G s y ∧ G.Adj p y ∧ IsForwardEdge G w s p y
    have hcover : S_push ⊆ C1 ∪ C2 ∪ C3 ∪ C4a ∪ C4b := by
      intro v hv
      have hv_ps : (res.pushTime v).isSome := (Finset.mem_filter.mp hv).2
      rcases hclass v hv_ps with h1 | h2 | h3 | ⟨p, h1, h2, h3, h4, y, hy1, hy2, hy3 | hy4⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h3⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hv, p, h1, h2, h3, h4, y, hy1, hy2, hy3⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hv, p, h1, h2, h3, h4, y, hy1, hy2, hy4⟩)
    have hC2 : C2.card ≤ nonBottleneckCount G s := card_chain_heads_le_nonBottleneck G hreach
    have hC3 : C3.card ≤ expDone.card := by
      have hex : ∀ v ∈ C3, ∃ r ∈ expDone,
          res.parent v = some ((seg r).2.getD (seg r).1 s) ∧
          IsBottleneckVertex G s v ∧
          hopDist G s v = hopDist G s ((seg r).2.getD (seg r).1 s) + 1 :=
        fun v hv ↦ (Finset.mem_filter.mp hv).2
      refine Finset.card_le_card_of_injOn
        (fun v ↦ if hv : v ∈ C3 then Classical.choose (hex v hv) else s)
        (fun v hv ↦ by
          simp only [Finset.mem_coe] at hv ⊢
          simp only [hv, ↓reduceDIte]
          exact (Classical.choose_spec (hex v hv)).1)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          simp only [Finset.mem_coe] at hv₁ hv₂
          simp only [hv₁, hv₂, ↓reduceDIte] at heq
          have h1 := (Classical.choose_spec (hex v₁ hv₁)).2
          have h2 := (Classical.choose_spec (hex v₂ hv₂)).2
          rw [heq] at h1
          exact eq_of_isBottleneckVertex G h2.2.1 (h1.2.2.trans h2.2.2.symm))
    have hC4a : C4a.card ≤ C1.card := by
      have hex : ∀ v ∈ C4a, ∃ y ∈ C1, ∃ p, res.parent v = some p ∧ res.parent y = some p ∧
          IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s p + 1 := fun v hv ↦ by
        obtain ⟨p, hp1, _, hp3, hp4, y, hy1, _, hy3⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩, p, hp1, hy3, hp3, hp4⟩
      refine Finset.card_le_card_of_injOn
        (fun v ↦ if hv : v ∈ C4a then Classical.choose (hex v hv) else s)
        (fun v hv ↦ by
          simp only [Finset.mem_coe] at hv ⊢
          simp only [hv, ↓reduceDIte]
          exact (Classical.choose_spec (hex v hv)).1)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          simp only [Finset.mem_coe] at hv₁ hv₂
          simp only [hv₁, hv₂, ↓reduceDIte] at heq
          obtain ⟨_, p₁, _, hy1, _, hh1⟩ := Classical.choose_spec (hex v₁ hv₁)
          obtain ⟨_, p₂, _, hy2, hb2, hh2⟩ := Classical.choose_spec (hex v₂ hv₂)
          rw [heq] at hy1
          rw [hy1] at hy2; injection hy2 with hp_eq
          exact eq_of_isBottleneckVertex G hb2 (hh1.trans (by rw [hh2, hp_eq])))
    have hC4b : C4b.card ≤ forwardEdgeCount G w s := by
      let F := Finset.univ.filter fun e : V × V ↦ IsForwardEdge G w s e.1 e.2
      have hex : ∀ v ∈ C4b, ∃ e ∈ F, res.parent v = some e.1 ∧
          IsBottleneckVertex G s v ∧ hopDist G s v = hopDist G s e.1 + 1 := fun v hv ↦ by
        obtain ⟨p, hp1, _, hp3, hp4, y, _, _, hy4⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨(p, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy4⟩, hp1, hp3, hp4⟩
      have hcard_le : C4b.card ≤ F.card :=
        Finset.card_le_card_of_injOn
          (fun v ↦ if hv : v ∈ C4b then Classical.choose (hex v hv) else (s, s))
          (fun v hv ↦ by
            simp only [Finset.mem_coe] at hv ⊢
            simp only [hv, ↓reduceDIte]
            exact (Classical.choose_spec (hex v hv)).1)
          (fun v₁ hv₁ v₂ hv₂ heq ↦ by
            simp only [Finset.mem_coe] at hv₁ hv₂
            simp only [hv₁, hv₂, ↓reduceDIte] at heq
            obtain ⟨_, _, _, hh1⟩ := Classical.choose_spec (hex v₁ hv₁)
            obtain ⟨_, _, hb2, hh2⟩ := Classical.choose_spec (hex v₂ hv₂)
            rw [heq] at hh1
            exact eq_of_isBottleneckVertex G hb2 (hh1.trans hh2.symm))
      rwa [← forwardEdgeCount_eq G w s] at hcard_le
    have hle1 := Finset.card_le_card hcover
    have hle2 := Finset.card_union_le (C1 ∪ C2 ∪ C3 ∪ C4a) C4b
    have hle3 := Finset.card_union_le (C1 ∪ C2 ∪ C3) C4a
    have hle4 := Finset.card_union_le (C1 ∪ C2) C3
    have hle5 := Finset.card_union_le C1 C2
    have hS_eq : S_push.card = (Finset.univ.filter fun v : V ↦ (res.pushTime v).isSome).card := rfl
    omega
  -- Bound 3: `∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) ≤ Nat.log 2 ℓ`.
  have hexp_log : ∑ r ∈ expDone, Nat.log 2 ((seg r).1 + 1) ≤ Nat.log 2 (numLinearizations G s) := by
    have hall_disc : ∀ v : V, res.dist v ≠ ⊤ := fun v htop ↦ by
      have := hinv.popped_dist v (hall v); rw [htop] at this; cases this
    let par : {v : V // v ≠ s} → V := fun v ↦
      Classical.choose (hinv.tree_spec v.1 v.2 (hall_disc v.1))
    refine expSearch_segments_log_bound G hw hreach hdist par
      (fun v ↦ (Classical.choose_spec (hinv.tree_spec v.1 v.2 (hall_disc v.1))).2.2.1)
      (fun v ↦ (Classical.choose_spec (hinv.tree_spec v.1 v.2 (hall_disc v.1))).2.2.2.1)
      expDone seg
      (fun r hr hEq ↦ (hexpDone r hr).2 (hEq ▸
        (isBottleneckVertex_iff G s s).mpr
          (by rw [hopDist_self G s, bfsLevel_zero G hreach, Finset.card_singleton])))
      (fun r hr ↦ by
        obtain ⟨h1, _, h3, h4, h5, h6⟩ := hseg r hr
        exact ⟨h1, h3, h4, fun hrne ↦ h5 _
          (Classical.choose_spec (hinv.tree_spec r hrne (hall_disc r))).2.1, h6⟩)
      hdisj
  -- Bound 4: `∑_{popTime.isSome} Nat.log 2 (b'_v - a'_v) ≤ 11 * Nat.log 2 ℓ`.
  have hpop_set_eq : (Finset.univ.filter fun v : V ↦ (res.popTime v).isSome) =
      (Finset.univ.filter fun v : V ↦ (res.pushTime v).isSome) := by
    ext v; simp [hinv.popTime_iff v, hall v]
  have hpop_log : ∑ v ∈ Finset.univ.filter (fun v : V ↦ (res.pushTime v).isSome),
      Nat.log 2 ((res.popTime v).getD 0 - (res.pushTime v).getD 0) ≤
      11 * Nat.log 2 (numLinearizations G s) := by
    rw [← hpop_set_eq]
    exact comp_popped_intervals_log_bound G hreach res hinv hall
  -- Bound 5: `|V| - d ≤ Nat.log 2 ℓ` and `nonBottleneckCount G s ≤ 2 * Nat.log 2 ℓ`.
  have hdiff_log : Fintype.card V - bfsDepth G s ≤ Nat.log 2 (numLinearizations G s) :=
    (long_path_lower_bound G hreach).2.1
  have hnb_log : nonBottleneckCount G s ≤ 2 * Nat.log 2 (numLinearizations G s) :=
    (long_path_lower_bound G hreach).2.2.2
  -- Bound 6: `poppedFwd.card ≤ forwardEdgeCount G w s`.
  have hfwd_le : (Finset.univ.filter fun e : V × V ↦
      e.1 ∈ res.popped ∧ IsForwardEdge G w s e.1 e.2).card ≤ forwardEdgeCount G w s := by
    rw [forwardEdgeCount_eq]
    exact Finset.card_le_card fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
  have hsum_split :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ (res.popTime v).isSome),
        (8 * Nat.log 2 ((res.popTime v).getD 0 - (res.pushTime v).getD 0) + 11) =
      8 * (∑ v ∈ Finset.univ.filter (fun v : V ↦ (res.pushTime v).isSome),
        Nat.log 2 ((res.popTime v).getD 0 - (res.pushTime v).getD 0)) + 11 * res.heap.time := by
    rw [hpop_set_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      hinv.time_eq_pushed, mul_comm _ 11]
  have hbd_res : (@Finset.filter _ (fun e : V × V ↦
        e.1 ∈ res.popped ∧ IsForwardEdge G w s e.1 e.2)
        (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun e : V × V ↦
        e.1 ∈ res.popped ∧ IsForwardEdge G w s e.1 e.2) :=
    Finset.filter_congr_decidable _ _ _
  rw [hbd_res, hsum_split] at hbud
  omega

end MainTheorems

end Papers.arxiv_2504_17327
