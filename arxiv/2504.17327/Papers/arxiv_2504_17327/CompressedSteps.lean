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

public import Papers.arxiv_2504_17327.CompressedAccounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Repaired Bottleneck-Compressed Dijkstra: Edge Relaxation and Chain-Skip Primitives

Defines `compAdjList`, `compRelaxEdge`, `compRelaxNeighbors`, `skipChainPrefix`, the intermediate
invariant `PreRelaxInv`, and their structural & amortized comparison specifications used by
`CompressedDijkstra.lean` to prove Theorem `\ref{theo:dijkstra_compressed_comparisons}`.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section Algorithm

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Duplicate-free adjacency list of `G` at vertex `u`. -/
noncomputable def compAdjList (G : Digraph V) (u : V) : List V := by
  classical
  exact (Finset.univ.filter fun v ↦ G.Adj u v).toList

omit [DecidableEq V] in
theorem compAdjList_nodup (G : Digraph V) (u : V) : (compAdjList G u).Nodup := by
  classical
  unfold compAdjList
  exact Finset.nodup_toList _

omit [DecidableEq V] in
theorem mem_compAdjList_iff (G : Digraph V) (u v : V) :
    v ∈ compAdjList G u ↔ G.Adj u v := by
  classical
  unfold compAdjList
  simp

/-- Relax a single outgoing edge `(u, v)` from finalized vertex `u` at distance `du`. -/
noncomputable def compRelaxEdge (w : V → V → ℝ) (u : V) (du : ℝ)
    (st : CompState V) (v : V) : CompState V :=
  match st.dist v with
  | ⊤ =>
    let a := st.heap.time
    let (H', _, c) := st.heap.push v (du + w u v)
    { st with
      heap := H'
      dist := Function.update st.dist v ((du + w u v : ℝ) : WithTop ℝ)
      parent := Function.update st.parent v (some u)
      pushTime := Function.update st.pushTime v (some a)
      chainHead := Function.update st.chainHead v v
      chainOffset := Function.update st.chainOffset v 0
      compCost := st.compCost + c }
  | (dv : ℝ) =>
    if v ∈ st.popped then st
    else
      match st.pushTime v with
      | none => st
      | some a =>
        if du + w u v < dv then
          let (H', _, c) := st.heap.decreaseKey v a (du + w u v)
          { st with
            heap := H'
            dist := Function.update st.dist v ((du + w u v : ℝ) : WithTop ℝ)
            compCost := st.compCost + 1 + c }
        else
          { st with compCost := st.compCost + 1 }

/-- Relax a list of neighbors of finalized vertex `u` at distance `du`. -/
noncomputable def compRelaxNeighbors (w : V → V → ℝ) (u : V) (du : ℝ) :
    List V → CompState V → CompState V
  | [], st => st
  | v :: vs, st => compRelaxNeighbors w u du vs (compRelaxEdge w u du st v)

/-- Skip `k` consecutive bottleneck vertices `ch[1], ..., ch[k]` along a chain starting at
`u = ch[0]` (`0` comparisons, additions only). -/
noncomputable def skipChainPrefix (w : V → V → ℝ) (ch : List V) (d₀ : ℝ) (u : V) :
    ℕ → CompState V → CompState V
  | 0, st => st
  | k + 1, st =>
    let st₁ := skipChainPrefix w ch d₀ u k st
    match ch[k]?, ch[k + 1]? with
    | some prev, some curr =>
      let dk := chainDist w ch d₀ (k + 1)
      { st₁ with
        dist := Function.update st₁.dist curr (dk : WithTop ℝ)
        parent := Function.update st₁.parent curr (some prev)
        chainHead := Function.update st₁.chainHead curr u
        chainOffset := Function.update st₁.chainOffset curr (k + 1)
        popped := st₁.popped ++ [curr] }
    | _, _ => st₁

end Algorithm

/-! ## Structural lemmas for `compRelaxNeighbors` and `skipChainPrefix` -/

section Proofs

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Basic structural invariants preserved during a single `compRelaxNeighbors` sweep from a
freshly finalized vertex `u` (`u` is the last element of `st.popped`). -/
structure PreRelaxInv (G : Digraph V) (w : V → V → ℝ) (s u : V)
    (st : CompState V) : Prop where
  heap_inv : st.heap.BucketInv
  popped_nodup : st.popped.Nodup
  source_popped : s ∈ st.popped
  source_parent : st.parent s = none
  source_unpushed : st.pushTime s = none
  u_in_popped : u ∈ st.popped
  u_max_popped : ∀ x ∈ st.popped, x ≠ u → spDist G w s x < spDist G w s u
  popped_sorted : ∀ i j (hi : i < st.popped.length) (hj : j < st.popped.length),
    i < j → spDist G w s st.popped[i] < spDist G w s st.popped[j]
  popped_lt_unpopped : ∀ x ∈ st.popped, ∀ y ∉ st.popped, spDist G w s x < spDist G w s y
  popped_dist : ∀ x ∈ st.popped, st.dist x = (spDist G w s x : WithTop ℝ)
  dist_ge_spDist : ∀ x (d : ℝ), st.dist x = (d : WithTop ℝ) → spDist G w s x ≤ d
  other_edges_relaxed : ∀ x ∈ st.popped, x ≠ u → ∀ y, G.Adj x y →
    st.dist y ≤ ((spDist G w s x + w x y : ℝ) : WithTop ℝ)
  heap_entries_iff : ∀ x a d, ((x, a), d) ∈ st.heap.entries ↔
    x ∉ st.popped ∧ st.pushTime x = some a ∧ st.dist x = (d : WithTop ℝ)
  unpopped_disc_pushed : ∀ x, x ∉ st.popped → st.dist x ≠ ⊤ → (st.pushTime x).isSome
  pushed_dist_ne_top : ∀ x a, st.pushTime x = some a → st.dist x ≠ ⊤ ∧ a < st.heap.time
  pushTime_inj : ∀ x y a, st.pushTime x = some a → st.pushTime y = some a → x = y
  time_eq_pushed : st.heap.time = (Finset.univ.filter fun x ↦ (st.pushTime x).isSome).card
  popTime_iff : ∀ x, (st.popTime x).isSome ↔ (st.pushTime x).isSome ∧ x ∈ st.popped
  popTime_bounds : ∀ x a b, st.pushTime x = some a → st.popTime x = some b →
    a < b ∧ b ≤ st.heap.time
  tree_spec : ∀ x, x ≠ s → st.dist x ≠ ⊤ →
    ∃ p ∈ st.popped, st.parent x = some p ∧ G.Adj p x ∧
      spDist G w s p < spDist G w s x ∧
      (∀ a, st.pushTime x = some a →
        st.chainHead x = x ∧ st.chainOffset x = 0 ∧
        (st.chainHead p = s ∨ ∃ b, st.popTime (st.chainHead p) = some b ∧ b ≤ a)) ∧
      (st.pushTime x = none →
        x ∈ st.popped ∧ IsBottleneckVertex G s x ∧
        hopDist G s x = hopDist G s p + 1 ∧
        st.chainHead x = st.chainHead p ∧ st.chainOffset x = st.chainOffset p + 1 ∧
        st.chainOffset x < Fintype.card V)
  source_chain : st.chainHead s = s ∧ st.chainOffset s = 0
  u_head_ready : st.chainHead u = s ∨
    ∃ b, st.popTime (st.chainHead u) = some b ∧ b ≤ st.heap.time
  dist_top_parent_none : ∀ x, st.dist x = ⊤ → st.parent x = none

private theorem mem_updateEntries_of_mem_eq' {β : Type u} {K : Type*} [DecidableEq β]
    {x : β} {oldKey newKey : K} {l : List (β × K)} (h : (x, oldKey) ∈ l) :
    (x, newKey) ∈ updateEntries x newKey l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have hfst := map_fst_updateEntries x newKey ((x, oldKey) :: ps)
      have hx_in : x ∈ (updateEntries x newKey ((x, oldKey) :: ps)).map Prod.fst := by
        rw [hfst]; simp
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hx_in
      obtain ⟨r, _, ⟨_, rfl⟩ | ⟨hrne, rfl⟩⟩ := mem_updateEntries_elim hq
      · exact hq
      · exact (hrne hq1).elim
    · have hsplit : updateEntries x newKey (p :: ps) =
          updateEntries x newKey [p] ++ updateEntries x newKey ps :=
        updateEntries_append x newKey [p] ps
      rw [hsplit]
      exact List.mem_append_right _ (ih h)

private theorem mem_updateEntries_of_mem_ne' {β : Type u} {K : Type*} [DecidableEq β]
    {x : β} {newKey : K} {l : List (β × K)} {p : β × K} (hp : p ∈ l) (hne : p.1 ≠ x) :
    p ∈ updateEntries x newKey l := by
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    have hsplit : updateEntries x newKey (q :: qs) =
        updateEntries x newKey [q] ++ updateEntries x newKey qs :=
      updateEntries_append x newKey [q] qs
    rw [hsplit]
    rcases List.mem_cons.mp hp with rfl | hp
    · have hnot : x ∉ [p].map Prod.fst := by simp [Ne.symm hne]
      rw [updateEntries_eq_of_not_mem hnot]; simp
    · exact List.mem_append_right _ (ih hp)

/-- Single-edge relaxation step: preserves `PreRelaxInv`, relaxes `(u, v)`, keeps `popped` and
`popTime` unchanged, preserves already-discovered vertices' metadata, and increases
`compCost + heap.potential` by at most `28 * Δtime + 15 * [fwd(u,v)]`. -/
theorem compRelaxEdge_spec {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u v : V} (hreach : AllReachable G s)
    {st : CompState V} (hinv : PreRelaxInv G w s u st)
    (hadj : G.Adj u v) (hpar_ne : st.parent v ≠ some u) :
    let st' := compRelaxEdge w u (spDist G w s u) st v
    PreRelaxInv G w s u st' ∧
    st'.popped = st.popped ∧
    st'.popTime = st.popTime ∧
    st.heap.time ≤ st'.heap.time ∧
    st'.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ) ∧
    (∀ x, st'.dist x ≤ st.dist x) ∧
    (∀ x, st.dist x ≠ ⊤ →
      st'.parent x = st.parent x ∧ st'.pushTime x = st.pushTime x ∧
      st'.chainHead x = st.chainHead x ∧ st'.chainOffset x = st.chainOffset x) ∧
    (∀ x, x ≠ v →
      st'.parent x = st.parent x ∧ st'.pushTime x = st.pushTime x ∧
      st'.chainHead x = st.chainHead x ∧ st'.chainOffset x = st.chainOffset x) ∧
    (∀ x, (st'.pushTime x).isSome → (st.pushTime x).isSome ∨ (x = v ∧ st'.parent v = some u)) ∧
    (st'.compCost + st'.heap.potential ≤
      st.compCost + st.heap.potential + 28 * (st'.heap.time - st.heap.time) +
        @ite ℕ (IsForwardEdge G w s u v) (Classical.propDecidable _) 15 0) ∧
    (st.dist v = ⊤ →
      st'.heap.time = st.heap.time + 1 ∧
      st'.compCost + st'.heap.potential ≤ st.compCost + st.heap.potential + 28 ∧
      st'.dist v = ((spDist G w s u + w u v : ℝ) : WithTop ℝ) ∧
      st'.parent v = some u ∧
      ∀ q, q ∈ st'.heap.entries ↔
        q = ((v, st.heap.time), spDist G w s u + w u v) ∨ q ∈ st.heap.entries) := by
  classical
  have hdu_tri : spDist G w s v ≤ spDist G w s u + w u v :=
    spDist_triangle G hw (AllReachable.to_reachable G hreach u) hadj
  unfold compRelaxEdge
  cases hdv : st.dist v with
  | top =>
    dsimp only
    have hv_not_pop : v ∉ st.popped := fun hv ↦ by
      have := hinv.popped_dist v hv; rw [hdv] at this; cases this
    have hv_ne_s : v ≠ s := fun h ↦ hv_not_pop (h ▸ hinv.source_popped)
    have hv_unpushed : st.pushTime v = none := by
      cases hp : st.pushTime v with
      | none => rfl
      | some a => exact ((hinv.pushed_dist_ne_top v a hp).1 hdv).elim
    have hv_fresh : v ∉ st.heap.entries.map fun p ↦ p.1.1 := by
      intro hmem
      obtain ⟨⟨⟨x, a⟩, d⟩, hq, hxq⟩ := List.mem_map.mp hmem
      dsimp only at hxq; subst x
      have := (hinv.heap_entries_iff v a d).mp hq
      rw [hdv] at this; cases this.2.2
    have hps := BucketHeap.push_spec (k := spDist G w s u + w u v) hinv.heap_inv hv_fresh
    rcases hpush : st.heap.push v (spDist G w s u + w u v) with ⟨H', tPush, cPush⟩
    rw [hpush] at hps
    dsimp only at hps
    obtain ⟨hH'_inv, hH'_time, _, hH'_ent, _, hH'_comp⟩ := hps
    dsimp only
    have htime_eq : H'.time = (Finset.univ.filter fun x ↦
        (Function.update st.pushTime v (some st.heap.time) x).isSome).card := by
      have hset : (Finset.univ.filter fun x ↦
            (Function.update st.pushTime v (some st.heap.time) x).isSome) =
          insert v (Finset.univ.filter fun x ↦ (st.pushTime x).isSome) := by
        ext x; by_cases hxv : x = v <;> simp [hxv]
      rw [hset, Finset.card_insert_of_notMem (by simp [hv_unpushed]), ← hinv.time_eq_pushed]
      exact hH'_time
    refine ⟨?_, rfl, rfl, by omega, by simp, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
      fun x hx ↦ ?_, by omega, fun _ ↦ ⟨hH'_time, by omega, by simp, by simp, fun q ↦ by
        rw [hH'_ent.mem_iff, List.mem_cons]⟩⟩
    · refine ⟨hH'_inv, hinv.popped_nodup, hinv.source_popped,
        by simp [hv_ne_s.symm, hinv.source_parent],
        by simp [hv_ne_s.symm, hinv.source_unpushed],
        hinv.u_in_popped, hinv.u_max_popped, hinv.popped_sorted, hinv.popped_lt_unpopped,
        fun x hx ↦ by
          have hxv : x ≠ v := fun h ↦ hv_not_pop (h ▸ hx)
          simp [hxv, hinv.popped_dist x hx],
        fun x d hd ↦ by
          by_cases hxv : x = v
          · subst x
            simp only [Function.update_self, WithTop.coe_eq_coe] at hd
            rw [← hd]; exact hdu_tri
          · simp only [Function.update_of_ne hxv] at hd
            exact hinv.dist_ge_spDist x d hd,
        fun x hx hxu y hxy ↦ by
          by_cases hyv : y = v
          · subst y; simp only [Function.update_self]
            have h1 := hinv.other_edges_relaxed x hx hxu v hxy
            rw [hdv] at h1; exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
          · simp only [Function.update_of_ne hyv]
            exact hinv.other_edges_relaxed x hx hxu y hxy,
        fun x a d ↦ ?_,
        fun x hx hne ↦ ?_,
        fun x a ha ↦ ?_,
        fun x y a hx hy ↦ ?_,
        htime_eq,
        fun x ↦ ?_,
        fun x a b ha hb ↦ ?_,
        fun x hxs hne ↦ ?_,
        ⟨by simp [hv_ne_s.symm, hinv.source_chain.1],
         by simp [hv_ne_s.symm, hinv.source_chain.2]⟩,
        ?_,
        fun x hx ↦ by
          by_cases hxv : x = v
          · subst x; simp at hx
          · simp only [Function.update_of_ne hxv] at hx ⊢
            exact hinv.dist_top_parent_none x hx⟩
      · rw [hH'_ent.mem_iff, List.mem_cons]
        constructor
        · rintro (heq | hmem)
          · injection heq with h1 h2; injection h1 with hxv hat; subst x; subst a; subst h2
            simp [hv_not_pop]
          · obtain ⟨h1, h2, h3⟩ := (hinv.heap_entries_iff x a d).mp hmem
            have hxv : x ≠ v := fun h ↦ by rw [h, hdv] at h3; cases h3
            simp [hxv, h1, h2, h3]
        · rintro ⟨hx_np, hpx, hdx⟩
          by_cases hxv : x = v
          · subst x
            simp only [Function.update_self, Option.some.injEq] at hpx
            simp only [Function.update_self, WithTop.coe_eq_coe] at hdx
            left; rw [hpx, hdx]
          · simp only [Function.update_of_ne hxv] at hpx hdx
            exact Or.inr ((hinv.heap_entries_iff x a d).mpr ⟨hx_np, hpx, hdx⟩)
      · by_cases hxv : x = v
        · subst x; simp
        · simp only [Function.update_of_ne hxv] at hne ⊢
          exact hinv.unpopped_disc_pushed x hx hne
      · by_cases hxv : x = v
        · subst x
          simp only [Function.update_self, Option.some.injEq] at ha
          subst ha
          exact ⟨by simp, by dsimp only; omega⟩
        · simp only [Function.update_of_ne hxv] at ha ⊢
          have := hinv.pushed_dist_ne_top x a ha
          exact ⟨this.1, by omega⟩
      · by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact hxv.trans hyv.symm
        · subst x; simp only [Function.update_self, Option.some.injEq] at hx
          simp only [Function.update_of_ne hyv] at hy; subst hx
          exact ((hinv.pushed_dist_ne_top y st.heap.time hy).2.ne rfl).elim
        · subst y; simp only [Function.update_self, Option.some.injEq] at hy
          simp only [Function.update_of_ne hxv] at hx; subst hy
          exact ((hinv.pushed_dist_ne_top x st.heap.time hx).2.ne rfl).elim
        · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv] at hx hy
          exact hinv.pushTime_inj x y a hx hy
      · by_cases hxv : x = v
        · subst x
          have hnp : st.popTime v = none := by
            cases h : st.popTime v with
            | none => rfl
            | some b => exact (hv_not_pop ((hinv.popTime_iff v).mp (by simp [h])).2).elim
          simp [hv_not_pop, hnp]
        · simp [hxv, hinv.popTime_iff x]
      · by_cases hxv : x = v
        · subst x
          dsimp only at hb
          have h1 : (st.popTime v).isSome := by simp [hb]
          exact (hv_not_pop ((hinv.popTime_iff v).mp h1).2).elim
        · simp only [Function.update_of_ne hxv] at ha
          have := hinv.popTime_bounds x a b ha hb
          exact ⟨this.1, by dsimp only; omega⟩
      · by_cases hxv : x = v
        · subst x
          refine ⟨u, hinv.u_in_popped, by simp, hadj,
            hinv.popped_lt_unpopped u hinv.u_in_popped v hv_not_pop, ?_, ?_⟩
          · intro a ha
            simp only [Function.update_self, Option.some.injEq] at ha; subst ha
            have huv_ne : u ≠ v := fun h ↦ hv_not_pop (h ▸ hinv.u_in_popped)
            simp only [Function.update_self, Function.update_of_ne huv_ne]
            exact ⟨trivial, trivial, hinv.u_head_ready⟩
          · intro hnone; simp at hnone
        · simp only [Function.update_of_ne hxv] at hne
          obtain ⟨p, hp_in, hp_par, hp_adj, hp_lt, hp_push, hp_skip⟩ := hinv.tree_spec x hxs hne
          have hpv : p ≠ v := fun h ↦ hv_not_pop (h ▸ hp_in)
          refine ⟨p, hp_in, by simp [hxv, hp_par], hp_adj, hp_lt, ?_, ?_⟩
          · intro a ha; simp only [Function.update_of_ne hxv] at ha
            obtain ⟨h1, h2, h3⟩ := hp_push a ha
            exact ⟨by simp [hxv, h1], by simp [hxv, h2],
              by simp only [Function.update_of_ne hpv]; exact h3⟩
          · intro hn; simp only [Function.update_of_ne hxv] at hn
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp_skip hn
            exact ⟨h1, h2, h3, by simp [hxv, hpv, h4], by simp [hxv, hpv, h5],
              by simp [hxv, h6]⟩
      · have huv_ne : u ≠ v := fun h ↦ hv_not_pop (h ▸ hinv.u_in_popped)
        simp only [Function.update_of_ne huv_ne]
        rcases hinv.u_head_ready with hs | ⟨b, hb, hble⟩
        · exact Or.inl hs
        · exact Or.inr ⟨b, hb, by omega⟩
    · by_cases hxv : x = v
      · subst x; rw [hdv]; simp
      · simp [hxv]
    · have hxv : x ≠ v := fun h ↦ hx (h ▸ hdv)
      simp [hxv]
    · simp [hx]
    · by_cases hxv : x = v
      · subst x; exact Or.inr ⟨rfl, by simp⟩
      · simp only [Function.update_of_ne hxv] at hx; exact Or.inl hx
  | coe dv =>
    dsimp only
    by_cases hv_pop : v ∈ st.popped
    · simp only [hv_pop, ↓reduceIte]
      have hdv_eq : dv = spDist G w s v := by
        have := hinv.popped_dist v hv_pop; rw [hdv] at this; exact WithTop.coe_eq_coe.mp this
      refine ⟨hinv, trivial, trivial, le_rfl, ?_, fun _ ↦ le_rfl,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ h ↦ Or.inl h, by omega,
        fun htop ↦ by simp at htop⟩
      rw [hdv, hdv_eq]; exact WithTop.coe_le_coe.mpr hdu_tri
    · simp only [hv_pop, ↓reduceIte]
      have hv_ne_s : v ≠ s := fun h ↦ hv_pop (h ▸ hinv.source_popped)
      have hdv_ne_top : st.dist v ≠ ⊤ := by rw [hdv]; simp
      have hv_pushed : (st.pushTime v).isSome := hinv.unpopped_disc_pushed v hv_pop hdv_ne_top
      cases hpushv : st.pushTime v with
      | none => simp [hpushv] at hv_pushed
      | some a =>
        dsimp only
        obtain ⟨p, hp_in, hp_par, hp_adj, _, _, _⟩ := hinv.tree_spec v hv_ne_s hdv_ne_top
        have hpu : p ≠ u := fun h ↦ hpar_ne (h ▸ hp_par)
        have hsp_p_lt : spDist G w s p < spDist G w s u := hinv.u_max_popped p hp_in hpu
        have hsp_u_lt : spDist G w s u < spDist G w s v :=
          hinv.popped_lt_unpopped u hinv.u_in_popped v hv_pop
        have hfwd : IsForwardEdge G w s u v :=
          isForwardEdge_of_in_heap hw hreach hadj hsp_u_lt hp_adj hsp_p_lt
        have hmem_heap : ((v, a), dv) ∈ st.heap.entries :=
          (hinv.heap_entries_iff v a dv).mpr ⟨hv_pop, hpushv, hdv⟩
        by_cases hcmp : spDist G w s u + w u v < dv
        · simp only [hcmp, ↓reduceIte]
          have hds := BucketHeap.decreaseKey_spec hinv.heap_inv hmem_heap (le_of_lt hcmp)
          rcases hdec : st.heap.decreaseKey v a (spDist G w s u + w u v) with ⟨H', tDec, cDec⟩
          rw [hdec] at hds
          dsimp only at hds
          obtain ⟨hH'_inv, hH'_time, _, hH'_ent, _, hH'_comp⟩ := hds
          dsimp only
          have hdist_le : ∀ x, Function.update st.dist v
              ((spDist G w s u + w u v : ℝ) : WithTop ℝ) x ≤ st.dist x := by
            intro x
            by_cases hxv : x = v
            · subst x; rw [hdv, Function.update_self]; exact WithTop.coe_le_coe.mpr (le_of_lt hcmp)
            · simp [hxv]
          refine ⟨?_, trivial, trivial, by omega, by simp, hdist_le,
            fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ h ↦ Or.inl h, by simp [hfwd]; omega,
            fun htop ↦ by simp at htop⟩
          refine ⟨hH'_inv, hinv.popped_nodup, hinv.source_popped, hinv.source_parent,
            hinv.source_unpushed, hinv.u_in_popped, hinv.u_max_popped, hinv.popped_sorted,
            hinv.popped_lt_unpopped,
            fun x hx ↦ by
              have hxv : x ≠ v := fun h ↦ hv_pop (h ▸ hx)
              simp [hxv, hinv.popped_dist x hx],
            fun x d hd ↦ by
              by_cases hxv : x = v
              · subst x
                simp only [Function.update_self, WithTop.coe_eq_coe] at hd
                rw [← hd]; exact hdu_tri
              · simp only [Function.update_of_ne hxv] at hd
                exact hinv.dist_ge_spDist x d hd,
            fun x hx hxu y hxy ↦ (hdist_le y).trans (hinv.other_edges_relaxed x hx hxu y hxy),
            fun x ax d ↦ ?_,
            fun x hx hne ↦ by
              by_cases hxv : x = v
              · subst x; exact hv_pushed
              · simp only [Function.update_of_ne hxv] at hne
                exact hinv.unpopped_disc_pushed x hx hne,
            fun x ax hax ↦ by
              have := hinv.pushed_dist_ne_top x ax hax
              refine ⟨?_, by dsimp only; omega⟩
              by_cases hxv : x = v
              · subst x; simp
              · simp [hxv, this.1],
            hinv.pushTime_inj, hH'_time.trans hinv.time_eq_pushed, hinv.popTime_iff,
            fun x ax bx hax hbx ↦ by
              have := hinv.popTime_bounds x ax bx hax hbx; exact ⟨this.1, by dsimp only; omega⟩,
            fun x hxs hne ↦ by
              have hne_old : st.dist x ≠ ⊤ := by
                by_cases hxv : x = v
                · subst x; exact hdv_ne_top
                · simpa [hxv] using hne
              exact hinv.tree_spec x hxs hne_old,
            hinv.source_chain,
            by rcases hinv.u_head_ready with h | ⟨b, hb, hle⟩
               · exact Or.inl h
               · exact Or.inr ⟨b, hb, by dsimp only; omega⟩,
            fun x hx ↦ by
              by_cases hxv : x = v
              · subst x; simp at hx
              · simp only [Function.update_of_ne hxv] at hx
                exact hinv.dist_top_parent_none x hx⟩
          · rw [hH'_ent.mem_iff]
            constructor
            · intro hmem
              obtain ⟨q, hq, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩ := mem_updateEntries_elim hmem
              · rcases q with ⟨⟨qx, qa⟩, qd⟩
                simp only [Prod.mk.injEq] at hq1 hq2
                obtain ⟨rfl, rfl⟩ := hq1
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq2
                simp [hv_pop, hpushv]
              · rcases q with ⟨⟨qx, qa⟩, qd⟩
                injection hq2 with hq2a hq2b
                injection hq2a with hqx hqa
                subst hqx hqa hq2b
                obtain ⟨h1, h2, h3⟩ := (hinv.heap_entries_iff x ax d).mp hq
                have hqxv : x ≠ v := fun h ↦ by
                  have ha_eq : ax = a := by
                    rw [h, hpushv] at h2; injection h2 with h2'; exact h2'.symm
                  exact hq1 (Prod.ext h ha_eq)
                simp [hqxv, h1, h2, h3]
            · rintro ⟨hx_np, hpx, hdx⟩
              by_cases hxv : x = v
              · subst x
                rw [hpushv] at hpx; injection hpx with ha_eq; subst ha_eq
                simp only [Function.update_self, WithTop.coe_eq_coe] at hdx
                subst hdx
                exact mem_updateEntries_of_mem_eq' hmem_heap
              · simp only [Function.update_of_ne hxv] at hdx
                have hq := (hinv.heap_entries_iff x ax d).mpr ⟨hx_np, hpx, hdx⟩
                exact mem_updateEntries_of_mem_ne' hq (fun h ↦ hxv (congrArg Prod.fst h))
        · simp only [hcmp, ↓reduceIte]
          have hle : spDist G w s u + w u v ≥ dv := not_lt.mp hcmp
          refine ⟨⟨hinv.heap_inv, hinv.popped_nodup, hinv.source_popped, hinv.source_parent,
              hinv.source_unpushed, hinv.u_in_popped, hinv.u_max_popped, hinv.popped_sorted,
              hinv.popped_lt_unpopped, hinv.popped_dist, hinv.dist_ge_spDist,
              hinv.other_edges_relaxed, hinv.heap_entries_iff, hinv.unpopped_disc_pushed,
              hinv.pushed_dist_ne_top, hinv.pushTime_inj, hinv.time_eq_pushed, hinv.popTime_iff,
              hinv.popTime_bounds, hinv.tree_spec, hinv.source_chain, hinv.u_head_ready,
              hinv.dist_top_parent_none⟩,
            trivial, trivial, le_rfl, by rw [hdv]; exact WithTop.coe_le_coe.mpr hle, fun _ ↦ le_rfl,
            fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ h ↦ Or.inl h, by simp [hfwd]; omega,
            fun htop ↦ by simp at htop⟩

/-- Full specification of `compRelaxNeighbors` over a duplicate-free neighbor list `vs` of `u`. -/
theorem compRelaxNeighbors_spec {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u : V} (hreach : AllReachable G s) :
    ∀ (vs : List V) (st : CompState V),
      PreRelaxInv G w s u st →
      vs.Nodup →
      (∀ v ∈ vs, G.Adj u v) →
      (∀ v ∈ vs, st.parent v ≠ some u) →
      let st' := compRelaxNeighbors w u (spDist G w s u) vs st
      PreRelaxInv G w s u st' ∧
      st'.popped = st.popped ∧
      st'.popTime = st.popTime ∧
      st.heap.time ≤ st'.heap.time ∧
      (∀ v ∈ vs, st'.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ)) ∧
      (∀ x, st'.dist x ≤ st.dist x) ∧
      (∀ x, st.dist x ≠ ⊤ →
        st'.parent x = st.parent x ∧ st'.pushTime x = st.pushTime x ∧
        st'.chainHead x = st.chainHead x ∧ st'.chainOffset x = st.chainOffset x) ∧
      (∀ x, (st'.pushTime x).isSome →
        (st.pushTime x).isSome ∨ (x ∈ vs ∧ st'.parent x = some u)) ∧
      (st'.compCost + st'.heap.potential ≤
        st.compCost + st.heap.potential + 28 * (st'.heap.time - st.heap.time) +
          15 * (@Finset.filter _ (fun v ↦ IsForwardEdge G w s u v)
            (Classical.decPred _) vs.toFinset).card) := by
  classical
  intro vs
  induction vs with
  | nil =>
    intro st hinv _ _ _
    dsimp only [compRelaxNeighbors]
    refine ⟨hinv, rfl, rfl, le_rfl, (fun _ h ↦ by cases h), fun _ ↦ le_rfl,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ h ↦ Or.inl h, by simp⟩
  | cons v rest ih =>
    intro st hinv hnd hadj hpar
    dsimp only [compRelaxNeighbors]
    obtain ⟨hv_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have h1 := compRelaxEdge_spec hw hreach hinv (hadj v List.mem_cons_self)
      (hpar v List.mem_cons_self)
    set st₁ := compRelaxEdge w u (spDist G w s u) st v
    obtain ⟨hinv₁, hpop₁, hpt₁, ht₁, hdv₁, hle₁, hkeep₁, hne₁, hnew₁, hcost₁, _⟩ := h1
    have hpar₁ : ∀ x ∈ rest, st₁.parent x ≠ some u := fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hv_not_rest (h ▸ hx)
      rw [(hne₁ x hxv).1]
      exact hpar x (List.mem_cons_of_mem _ hx)
    have h2 := ih st₁ hinv₁ hnd_rest (fun x hx ↦ hadj x (List.mem_cons_of_mem _ hx)) hpar₁
    set st₂ := compRelaxNeighbors w u (spDist G w s u) rest st₁
    obtain ⟨hinv₂, hpop₂, hpt₂, ht₂, hrel₂, hle₂, hkeep₂, hnew₂, hcost₂⟩ := h2
    have hcard_split :
        ((v :: rest).toFinset.filter fun x ↦ IsForwardEdge G w s u x).card =
        (rest.toFinset.filter fun x ↦ IsForwardEdge G w s u x).card +
          if IsForwardEdge G w s u v then 1 else 0 := by
      have hsub : (v :: rest).toFinset = insert v rest.toFinset := by simp
      rw [hsub, Finset.filter_insert]
      by_cases hf : IsForwardEdge G w s u v
      · simp only [hf, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hv_not_rest])]
      · simp [hf]
    refine ⟨hinv₂, hpop₂.trans hpop₁, hpt₂.trans hpt₁, ht₁.trans ht₂, fun x hx ↦ ?_,
      fun x ↦ (hle₂ x).trans (hle₁ x), fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with hxv | hx
      · subst x; exact (hle₂ v).trans hdv₁
      · exact hrel₂ x hx
    · have hx₁ : st₁.dist x ≠ ⊤ := fun htop ↦ hx (top_unique (htop ▸ hle₁ x))
      have hk1 := hkeep₁ x hx
      have hk2 := hkeep₂ x hx₁
      exact ⟨hk2.1.trans hk1.1, hk2.2.1.trans hk1.2.1, hk2.2.2.1.trans hk1.2.2.1,
        hk2.2.2.2.trans hk1.2.2.2⟩
    · rcases hnew₂ x hx with hx₁ | ⟨hx_rest, hx_par⟩
      · rcases hnew₁ x hx₁ with hx₀ | ⟨hxv, hv_par⟩
        · exact Or.inl hx₀
        · subst x
          have hv_ne_top : st₁.dist v ≠ ⊤ := fun htop ↦ by
            rw [htop] at hdv₁; exact not_le_of_gt (WithTop.coe_lt_top _) hdv₁
          exact Or.inr ⟨List.mem_cons_self, (hkeep₂ v hv_ne_top).1.trans hv_par⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hx_rest, hx_par⟩
    · rw [hcard_split]
      split_ifs at hcost₁ ⊢ <;> omega

omit [DecidableEq V] in
/-- Every in-neighbor `q` of a bottleneck vertex `v` whose preceding level `hopDist v - 1` is also
a bottleneck vertex `u` with `spDist q < spDist v` must equal `u`. -/
theorem bottleneck_pred_eq {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u v q : V} (hreach : AllReachable G s)
    (hu : IsBottleneckVertex G s u) (hv : IsBottleneckVertex G s v)
    (hstep : hopDist G s v = hopDist G s u + 1)
    (hqv : G.Adj q v) (hql : spDist G w s q < spDist G w s v) : q = u := by
  have h1 : hopDist G s v ≤ hopDist G s q + 1 :=
    hopDist_adj_le G (AllReachable.to_reachable G hreach q) hqv
  have h2 : hopDist G s q < hopDist G s v := by
    by_contra hge
    exact not_le_of_gt hql (bottleneck_spDist_le G hw hreach hv (by omega))
  exact eq_of_isBottleneckVertex G hu (by omega)

omit [Fintype V] [DecidableEq V] in
/-- Every vertex `x ∉ st.popped` with `spDist G w s x` minimal among unpopped vertices has its
shortest-path predecessor `q` in `st.popped`, hence has `st.dist x = spDist G w s x`. -/
theorem min_unpopped_dist_eq [Finite V] {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s x : V} (hreach : AllReachable G s) {st : CompState V}
    (hs_pop : s ∈ st.popped)
    (hge : ∀ v (d : ℝ), st.dist v = (d : WithTop ℝ) → spDist G w s v ≤ d)
    (hrel : ∀ u ∈ st.popped, ∀ v, G.Adj u v →
      st.dist v ≤ ((spDist G w s u + w u v : ℝ) : WithTop ℝ))
    (hx_not : x ∉ st.popped)
    (hx_min : ∀ y ∉ st.popped, spDist G w s x ≤ spDist G w s y) :
    st.dist x = (spDist G w s x : WithTop ℝ) := by
  have hxs : x ≠ s := fun h ↦ hx_not (h ▸ hs_pop)
  obtain ⟨q, _, hqx, hdist_eq⟩ :=
    exists_pred_spDist_eq G hw (AllReachable.to_reachable G hreach x) hxs
  have hq_pop : q ∈ st.popped := by
    by_contra hq_not
    have := hx_min q hq_not
    linarith [IsPosWeight.pos G hw hqx]
  have hle := hrel q hq_pop x hqx
  rw [← hdist_eq] at hle
  cases hdx : st.dist x with
  | top => rw [hdx] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  | coe dx =>
    rw [hdx] at hle
    have h1 := WithTop.coe_le_coe.mp hle
    have h2 := hge x dx hdx
    exact congrArg WithTop.some (le_antisymm h1 h2)

omit [Fintype V] [DecidableEq V] in
/-- If `v` is the minimum-key vertex in `st.heap` (under `popped_edges_relaxed` and
`heap_entries_iff`), then `d_v = spDist G w s v` and `v` minimizes `spDist` over unpopped nodes. -/
theorem heap_min_is_spDist_min [Finite V] {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s v : V} {a : ℕ} {dv : ℝ} (hreach : AllReachable G s) {st : CompState V}
    (hs_pop : s ∈ st.popped)
    (hge : ∀ x (d : ℝ), st.dist x = (d : WithTop ℝ) → spDist G w s x ≤ d)
    (hrel : ∀ u ∈ st.popped, ∀ y, G.Adj u y →
      st.dist y ≤ ((spDist G w s u + w u y : ℝ) : WithTop ℝ))
    (hiff : ∀ x ax d, ((x, ax), d) ∈ st.heap.entries ↔
      x ∉ st.popped ∧ st.pushTime x = some ax ∧ st.dist x = (d : WithTop ℝ))
    (hpush : ∀ x, x ∉ st.popped → st.dist x ≠ ⊤ → (st.pushTime x).isSome)
    (hv_mem : ((v, a), dv) ∈ st.heap.entries)
    (hv_min : ∀ q ∈ st.heap.entries, dv ≤ q.2) :
    dv = spDist G w s v ∧ ∀ y ∉ st.popped, spDist G w s v ≤ spDist G w s y := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hv_np, _, hv_dist⟩ := (hiff v a dv).mp hv_mem
  have hU_ne : (Finset.univ.filter fun y : V ↦ y ∉ st.popped).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_np⟩⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    Finset.exists_min_image _ (fun y ↦ spDist G w s y) hU_ne
  have hy₀_np : y₀ ∉ st.popped := (Finset.mem_filter.mp hy₀_mem).2
  have hy₀_all : ∀ y ∉ st.popped, spDist G w s y₀ ≤ spDist G w s y := fun y hy ↦
    hy₀_min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hy₀_dist : st.dist y₀ = (spDist G w s y₀ : WithTop ℝ) :=
    min_unpopped_dist_eq hw hreach hs_pop hge hrel hy₀_np hy₀_all
  have hy₀_ps : (st.pushTime y₀).isSome := hpush y₀ hy₀_np (by rw [hy₀_dist]; simp)
  cases hay : st.pushTime y₀ with
  | none => simp [hay] at hy₀_ps
  | some ay =>
    have hy₀_heap : ((y₀, ay), spDist G w s y₀) ∈ st.heap.entries :=
      (hiff y₀ ay (spDist G w s y₀)).mpr ⟨hy₀_np, hay, hy₀_dist⟩
    have hdv_le : dv ≤ spDist G w s y₀ := hv_min _ hy₀_heap
    have hsp_le : spDist G w s v ≤ dv := hge v dv hv_dist
    have hy₀_le_v : spDist G w s y₀ ≤ spDist G w s v := hy₀_all v hv_np
    have heq : dv = spDist G w s v := by linarith
    refine ⟨heq, fun y hy ↦ ?_⟩
    have := hy₀_all y hy
    linarith

/-- Structural specification of `skipChainPrefix`: skipping `k` consecutive bottleneck vertices
`ch[1..k]` along `ch = bottleneckChainFrom G s u` (with `k ≤ p = findChainStop ...`) preserves
`PreRelaxInv` at the new chain endpoint `ch[k]` with `0` comparisons and `0` heap changes! -/
theorem skipChainPrefix_spec {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s u : V} (hreach : AllReachable G s)
    (hb : IsBottleneckVertex G s u) {st₀ : CompState V}
    (hinv₀ : PreRelaxInv G w s u st₀)
    (hhead₀ : st₀.chainHead u = u) (hoff₀ : st₀.chainOffset u = 0)
    (hpar_u : ∀ x, st₀.parent x ≠ some u)
    {p : ℕ} (hp_lt : p < (bottleneckChainFrom G s u).length)
    (hstop : ∀ r < p, ∀ hr : r < (bottleneckChainFrom G s u).length,
      ¬ hasUnpoppedNonBottleneckEdge G s st₀.popped (bottleneckChainFrom G s u)[r]) :
    let ch := bottleneckChainFrom G s u
    ∀ k (hk : k ≤ p),
      (∀ x ∉ st₀.popped,
        spDist G w s (ch[k]'(Nat.lt_of_le_of_lt hk hp_lt)) < spDist G w s x ∨
        ∃ r, ∃ (hr : r ≤ k), x = ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk) hp_lt)) →
      let st' := skipChainPrefix w ch (spDist G w s u) u k st₀
      PreRelaxInv G w s (ch[k]'(Nat.lt_of_le_of_lt hk hp_lt)) st' ∧
      st'.heap = st₀.heap ∧
      st'.popTime = st₀.popTime ∧
      st'.pushTime = st₀.pushTime ∧
      st'.compCost = st₀.compCost ∧
      st'.popped = st₀.popped ++ (ch.take (k + 1)).drop 1 ∧
      (∀ x, x ∉ (ch.take (k + 1)).drop 1 →
        st'.dist x = st₀.dist x ∧ st'.parent x = st₀.parent x ∧
        st'.chainHead x = st₀.chainHead x ∧ st'.chainOffset x = st₀.chainOffset x) ∧
      (∀ r (hr : r ≤ k),
        st'.dist (ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk) hp_lt)) =
          (spDist G w s (ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk) hp_lt)) : WithTop ℝ) ∧
        st'.chainHead (ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk) hp_lt)) = u ∧
        st'.chainOffset (ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk) hp_lt)) = r) ∧
      (∀ x, st'.parent x ≠ some (ch[k]'(Nat.lt_of_le_of_lt hk hp_lt))) := by
  obtain ⟨hlen1, h0, hitem, _⟩ := bottleneckChainFrom_spec hb
  set ch := bottleneckChainFrom G s u
  have hch_len_le : ch.length ≤ Fintype.card V := by
    have hlt_d := hopDist_lt_bfsDepth G s (ch[ch.length - 1]'(by omega))
    have hhop := (hitem (ch.length - 1) (by omega)).2
    have hdep_le : bfsDepth G s ≤ Fintype.card V := by
      have hsum := sum_card_bfsLevel G s
      have hge1 : bfsDepth G s ≤ ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card := by
        calc bfsDepth G s = ∑ _k ∈ Finset.range (bfsDepth G s), 1 := by simp
          _ ≤ ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card :=
            Finset.sum_le_sum fun k hk ↦
              Finset.card_pos.mpr (bfsLevel_nonempty G hreach (Finset.mem_range.mp hk))
      omega
    omega
  have hch_mono : ∀ i j (hi : i < ch.length) (hj : j < ch.length),
      i < j → spDist G w s ch[i] < spDist G w s ch[j] := fun i j hi hj hij ↦ by
    have hi_sp := chainDist_eq_spDist hw hreach hb i hi
    have hj_sp := chainDist_eq_spDist hw hreach hb j hj
    have hsm := chainDistExt_strictMono hw hreach hb hij
    rw [chainDistExt_eq hi, chainDistExt_eq hj, hi_sp, hj_sp] at hsm
    exact hsm
  have hch_ne_st0 : ∀ r (hr : r < ch.length), 1 ≤ r → ch[r] ∉ st₀.popped := fun r hr hr1 hmem ↦ by
    have hlt : spDist G w s u < spDist G w s ch[r] := by
      have := hch_mono 0 r (by omega) hr (by omega)
      rwa [h0 (by omega)] at this
    by_cases heq : ch[r] = u
    · rw [heq] at hlt; linarith
    · linarith [hinv₀.u_max_popped ch[r] hmem heq]
  dsimp only
  intro k hk
  induction k with
  | zero =>
    intro _
    have htake : (ch.take 1).drop 1 = [] := by
      rw [List.drop_eq_nil_iff]; simp
    have hch0 : ch[0]'(by omega) = u := h0 (by omega)
    dsimp only [skipChainPrefix]
    refine ⟨by rw [hch0]; exact hinv₀, rfl, rfl, rfl, rfl,
      by simp, fun x _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
      fun r hr ↦ ?_, fun x ↦ by rw [hch0]; exact hpar_u x⟩
    have hr0 : r = 0 := by omega
    subst hr0
    rw [hch0]
    exact ⟨hinv₀.popped_dist u hinv₀.u_in_popped, hhead₀, hoff₀⟩
  | succ k ih =>
    intro hlt_unpop
    have hk_le_p : k ≤ p := by omega
    have hlt_k : ∀ x ∉ st₀.popped,
        spDist G w s (ch[k]'(Nat.lt_of_le_of_lt hk_le_p hp_lt)) < spDist G w s x ∨
        ∃ r, ∃ (hr : r ≤ k), x = ch[r]'(Nat.lt_of_le_of_lt (hr.trans hk_le_p) hp_lt) := by
      intro x hx
      rcases hlt_unpop x hx with hgt | ⟨r, hr, rfl⟩
      · exact Or.inl ((hch_mono k (k + 1) (by omega) (by omega) (by omega)).trans hgt)
      · by_cases hrk : r ≤ k
        · exact Or.inr ⟨r, hrk, rfl⟩
        · have hreq : r = k + 1 := by omega
          subst hreq
          exact Or.inl (hch_mono k (k + 1) (by omega) (by omega) (by omega))
    obtain ⟨hinv₁, hheap₁, hpt₁, hpush₁, hcost₁, hpop₁, hkeep₁, hchain₁, hpar₁⟩ := ih hk_le_p hlt_k
    set st₁ := skipChainPrefix w ch (spDist G w s u) u k st₀
    set prev := ch[k]'(by omega)
    set curr := ch[k + 1]'(by omega)
    have hdk_eq : chainDist w ch (spDist G w s u) (k + 1) = spDist G w s curr :=
      chainDist_eq_spDist hw hreach hb (k + 1) (by omega)
    have hcurr_not_drop : curr ∉ (ch.take (k + 1)).drop 1 := by
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop, List.length_take] at hi
      simp only [List.getElem_drop, List.getElem_take] at hget
      have hlt := hch_mono (1 + i) (k + 1) (by omega) (by omega) (by omega)
      rw [hget] at hlt; linarith
    have hcurr_not_pop₁ : curr ∉ st₁.popped := by
      rw [hpop₁, List.mem_append]
      rintro (h | h)
      · exact hch_ne_st0 (k + 1) (by omega) (by omega) h
      · exact hcurr_not_drop h
    have hcurr_ne_s : curr ≠ s := fun h ↦ hcurr_not_pop₁ (h ▸ hinv₁.source_popped)
    have hcurr_top₀ : st₀.dist curr = ⊤ := by
      by_contra hne
      obtain ⟨q, hq_pop, _, hq_adj, hq_lt, _, _⟩ := hinv₀.tree_spec curr hcurr_ne_s hne
      have hq_eq : q = prev := bottleneck_pred_eq hw hreach (hitem k (by omega)).1
        (hitem (k + 1) (by omega)).1
        (by rw [(hitem k (by omega)).2, (hitem (k + 1) (by omega)).2]; omega)
        hq_adj hq_lt
      subst hq_eq
      by_cases hk0 : k = 0
      · subst hk0
        have hprev_u : prev = u := h0 (by omega)
        obtain ⟨q', _, hq'_par, hq'_adj, hq'_lt, _, _⟩ := hinv₀.tree_spec curr hcurr_ne_s hne
        have hq'_eq : q' = u := hprev_u ▸ bottleneck_pred_eq hw hreach (hitem 0 (by omega)).1
          (hitem 1 (by omega)).1 (by rw [(hitem 0 (by omega)).2, (hitem 1 (by omega)).2])
          hq'_adj hq'_lt
        exact hpar_u curr (hq'_eq ▸ hq'_par)
      · exact hch_ne_st0 k (by omega) (by omega) hq_pop
    have hcurr_top₁ : st₁.dist curr = ⊤ := (hkeep₁ curr hcurr_not_drop).1.trans hcurr_top₀
    have hcurr_unpushed : st₁.pushTime curr = none := by
      cases hp : st₁.pushTime curr with
      | none => rfl
      | some a => exact ((hinv₁.pushed_dist_ne_top curr a hp).1 hcurr_top₁).elim
    have hprev_adj_curr : G.Adj prev curr :=
      bottleneck_consecutive_adj G hreach (hitem k (by omega)).1
        (by rw [(hitem k (by omega)).2, (hitem (k + 1) (by omega)).2]; omega)
    have hprev_lt_curr : spDist G w s prev < spDist G w s curr :=
      hch_mono k (k + 1) (by omega) (by omega) (by omega)
    have htake_step : (ch.take (k + 1 + 1)).drop 1 = (ch.take (k + 1)).drop 1 ++ [curr] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.drop_append_of_le_length (by simp; omega)]
    have hskip_eq : skipChainPrefix w ch (spDist G w s u) u (k + 1) st₀ =
        { st₁ with
          dist := Function.update st₁.dist curr (spDist G w s curr : WithTop ℝ)
          parent := Function.update st₁.parent curr (some prev)
          chainHead := Function.update st₁.chainHead curr u
          chainOffset := Function.update st₁.chainOffset curr (k + 1)
          popped := st₁.popped ++ [curr] } := by
      unfold skipChainPrefix
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      dsimp only
      rw [hdk_eq]
    rw [hskip_eq]
    -- Show every outgoing edge `(prev, y)` is relaxed!
    have hprev_relaxed : ∀ y, G.Adj prev y →
        Function.update st₁.dist curr (spDist G w s curr : WithTop ℝ) y ≤
          ((spDist G w s prev + w prev y : ℝ) : WithTop ℝ) := by
      intro y hy
      by_cases hyc : y = curr
      · subst hyc; simp only [Function.update_self]
        exact WithTop.coe_le_coe.mpr
          (spDist_triangle G hw (AllReachable.to_reachable G hreach prev) hy)
      · simp only [Function.update_of_ne hyc]
        rcases bottleneck_nonnext_edge_cases hw hreach (hitem (k + 1) (by omega)).1
            (by rw [(hitem k (by omega)).2, (hitem (k + 1) (by omega)).2]; omega) hy hyc with
            hnb | ⟨hbv, hle_prev⟩
        · have hy_pop₀ : y ∈ st₀.popped := by
            by_contra hy_np
            exact hstop k (by omega) (by omega)
              ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr ⟨y, hy, hy_np, hnb⟩)
          have hy_pop₁ : y ∈ st₁.popped := by rw [hpop₁]; exact List.mem_append_left _ hy_pop₀
          rw [hinv₁.popped_dist y hy_pop₁]
          exact WithTop.coe_le_coe.mpr
            (spDist_triangle G hw (AllReachable.to_reachable G hreach prev) hy)
        · have hy_pop₁ : y ∈ st₁.popped := by
            by_contra hy_np
            have := hinv₁.popped_lt_unpopped prev hinv₁.u_in_popped y hy_np
            linarith
          rw [hinv₁.popped_dist y hy_pop₁]
          exact WithTop.coe_le_coe.mpr
            (spDist_triangle G hw (AllReachable.to_reachable G hreach prev) hy)
    have hpop_lt_new : ∀ x ∈ st₁.popped ++ [curr], ∀ y ∉ st₁.popped ++ [curr],
        spDist G w s x < spDist G w s y := by
      intro x hx y hy
      have hy_np₁ : y ∉ st₁.popped := fun h ↦ hy (List.mem_append_left _ h)
      have hy_ne_c : y ≠ curr := fun h ↦ hy (List.mem_append_right _ (by simp [h]))
      have hy_np₀ : y ∉ st₀.popped := fun h ↦ hy_np₁ (by rw [hpop₁]; exact List.mem_append_left _ h)
      have hcurr_lt_y : spDist G w s curr < spDist G w s y := by
        rcases hlt_unpop y hy_np₀ with hgt | ⟨r, hr, rfl⟩
        · exact hgt
        · exfalso
          by_cases hr0 : r = 0
          · subst hr0; exact hy_np₀ (by rw [h0 (by omega)]; exact hinv₀.u_in_popped)
          · by_cases hrk : r ≤ k
            · apply hy_np₁
              rw [hpop₁]; apply List.mem_append_right
              rw [List.mem_iff_getElem]
              refine ⟨r - 1, by simp; omega, ?_⟩
              simp only [List.getElem_drop, List.getElem_take]
              congr 1; omega
            · have : r = k + 1 := by omega
              subst this; exact hy_ne_c rfl
      rcases List.mem_append.mp hx with hx₁ | hxc
      · by_cases hxp : x = prev
        · subst hxp; exact hprev_lt_curr.trans hcurr_lt_y
        · exact (hinv₁.u_max_popped x hx₁ hxp).trans (hprev_lt_curr.trans hcurr_lt_y)
      · simp only [List.mem_singleton] at hxc; subst hxc; exact hcurr_lt_y
    refine ⟨?_, hheap₁, hpt₁, hpush₁, hcost₁,
      by rw [hpop₁, htake_step, List.append_assoc], fun x hx ↦ ?_, fun r hr ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨hinv₁.heap_inv,
        List.nodup_append.mpr ⟨hinv₁.popped_nodup, List.nodup_singleton _,
          fun a ha b hb hab ↦ hcurr_not_pop₁ (by
            simp only [List.mem_singleton] at hb; rw [← hb, ← hab]; exact ha)⟩,
        List.mem_append_left _ hinv₁.source_popped,
        by simp [hcurr_ne_s.symm, hinv₁.source_parent],
        hinv₁.source_unpushed,
        List.mem_append_right _ (by simp),
        fun x hx hxc ↦ by
          rcases List.mem_append.mp hx with hx₁ | hx₂
          · by_cases hxp : x = prev
            · subst hxp; exact hprev_lt_curr
            · exact (hinv₁.u_max_popped x hx₁ hxp).trans hprev_lt_curr
          · simp only [List.mem_singleton] at hx₂; exact (hxc hx₂).elim,
        fun i j hi hj hij ↦ ?_,
        hpop_lt_new,
        fun x hx ↦ by
          rcases List.mem_append.mp hx with hx₁ | hx₂
          · have hxc : x ≠ curr := fun h ↦ hcurr_not_pop₁ (h ▸ hx₁)
            simp [hxc, hinv₁.popped_dist x hx₁]
          · simp only [List.mem_singleton] at hx₂; subst hx₂; simp,
        fun x d hd ↦ by
          by_cases hxc : x = curr
          · subst hxc; simp only [Function.update_self, WithTop.coe_eq_coe] at hd; rw [← hd]
          · simp only [Function.update_of_ne hxc] at hd; exact hinv₁.dist_ge_spDist x d hd,
        fun x hx hxc y hy ↦ by
          rcases List.mem_append.mp hx with hx₁ | hx₂
          · by_cases hxp : x = prev
            · subst hxp; exact hprev_relaxed y hy
            · by_cases hyc : y = curr
              · subst hyc; simp only [Function.update_self]
                exact WithTop.coe_le_coe.mpr
                  (spDist_triangle G hw (AllReachable.to_reachable G hreach x) hy)
              · simp only [Function.update_of_ne hyc]
                exact hinv₁.other_edges_relaxed x hx₁ hxp y hy
          · simp only [List.mem_singleton] at hx₂; exact (hxc hx₂).elim,
        fun x a d ↦ ?_,
        fun x hx hne ↦ by
          have hxc : x ≠ curr := fun h ↦ hx (List.mem_append_right _ (by simp [h]))
          have hx₁ : x ∉ st₁.popped := fun h ↦ hx (List.mem_append_left _ h)
          simp only [Function.update_of_ne hxc] at hne
          exact hinv₁.unpopped_disc_pushed x hx₁ hne,
        fun x a ha ↦ by
          have hxc : x ≠ curr := fun h ↦ by rw [h, hcurr_unpushed] at ha; cases ha
          simp only [Function.update_of_ne hxc]
          exact hinv₁.pushed_dist_ne_top x a ha,
        hinv₁.pushTime_inj, hinv₁.time_eq_pushed,
        fun x ↦ by
          by_cases hxc : x = curr
          · subst hxc; simp [hinv₁.popTime_iff curr, hcurr_unpushed]
          · simp [hxc, hinv₁.popTime_iff x],
        hinv₁.popTime_bounds,
        fun x hxs hne ↦ ?_,
        ⟨by simp [hcurr_ne_s.symm, hinv₁.source_chain.1],
         by simp [hcurr_ne_s.symm, hinv₁.source_chain.2]⟩,
        by
          have h1 := (hchain₁ k le_rfl).2.1
          simp only [Function.update_self]
          have h2 : st₁.chainHead prev = u := h1
          have hr := hinv₁.u_head_ready
          rwa [h2] at hr,
        fun x hx ↦ by
          by_cases hxc : x = curr
          · subst hxc; simp at hx
          · simp only [Function.update_of_ne hxc] at hx ⊢
            exact hinv₁.dist_top_parent_none x hx⟩
      · simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hj_last : j = st₁.popped.length
        · subst hj_last
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, List.getElem_singleton]
          have hxi : st₁.popped[i]'(by omega) ∈ st₁.popped := List.getElem_mem (by omega)
          by_cases hxp : st₁.popped[i]'(by omega) = prev
          · rw [hxp]; exact hprev_lt_curr
          · exact (hinv₁.u_max_popped _ hxi hxp).trans hprev_lt_curr
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hinv₁.popped_sorted i j (by omega) (by omega) hij
      · rw [hinv₁.heap_entries_iff x a d]
        constructor
        · rintro ⟨hx_np, hpx, hdx⟩
          have hxc : x ≠ curr := fun h ↦ by rw [h, hcurr_unpushed] at hpx; cases hpx
          exact ⟨by simp [hx_np, hxc], hpx, by simp [hxc, hdx]⟩
        · rintro ⟨hx_np, hpx, hdx⟩
          have hxc : x ≠ curr := fun h ↦ by rw [h, hcurr_unpushed] at hpx; cases hpx
          exact ⟨fun h ↦ hx_np (List.mem_append_left _ h), hpx, by simpa [hxc] using hdx⟩
      · by_cases hxc : x = curr
        · subst hxc
          refine ⟨prev, List.mem_append_left _ hinv₁.u_in_popped, by simp, hprev_adj_curr,
            hprev_lt_curr, (fun a ha ↦ by dsimp only at ha; rw [hcurr_unpushed] at ha; cases ha),
            fun _ ↦ ?_⟩
          have hpc : prev ≠ curr := fun h ↦ hcurr_not_pop₁ (h ▸ hinv₁.u_in_popped)
          obtain ⟨_, hch_prev, hoff_prev⟩ := hchain₁ k le_rfl
          have hch_p : st₁.chainHead prev = u := hch_prev
          have hoff_p : st₁.chainOffset prev = k := hoff_prev
          exact ⟨List.mem_append_right _ (by simp), (hitem (k + 1) (by omega)).1,
            by rw [(hitem k (by omega)).2, (hitem (k + 1) (by omega)).2]; omega,
            by simp [hpc, hch_p], by simp [hpc, hoff_p], by simp; omega⟩
        · simp only [Function.update_of_ne hxc] at hne
          obtain ⟨q, hq_pop, hq_par, hq_adj, hq_lt, hq_push, hq_skip⟩ := hinv₁.tree_spec x hxs hne
          have hqc : q ≠ curr := fun h ↦ hcurr_not_pop₁ (h ▸ hq_pop)
          refine ⟨q, List.mem_append_left _ hq_pop, by simp [hxc, hq_par], hq_adj, hq_lt,
            fun a ha ↦ ?_, fun hn ↦ ?_⟩
          · obtain ⟨h1, h2, h3⟩ := hq_push a ha
            exact ⟨by simp [hxc, h1], by simp [hxc, h2],
              by simp only [Function.update_of_ne hqc]; exact h3⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq_skip hn
            exact ⟨List.mem_append_left _ h1, h2, h3, by simp [hxc, hqc, h4],
              by simp [hxc, hqc, h5], by simp [hxc, h6]⟩
    · rw [htake_step, List.mem_append, List.mem_singleton] at hx
      push Not at hx
      have hk := hkeep₁ x hx.1
      simp [hx.2, hk]
    · by_cases hrk : r ≤ k
      · have hne : (bottleneckChainFrom G s u)[r]'(by omega) ≠ curr := fun h ↦ by
          have := hch_mono r (k + 1) (by omega) (by omega) (by omega)
          rw [h] at this; linarith
        simp only [Function.update_of_ne hne]
        exact hchain₁ r hrk
      · have hreq : r = k + 1 := by omega
        subst hreq
        change Function.update st₁.dist curr (spDist G w s curr : WithTop ℝ) curr =
            (spDist G w s curr : WithTop ℝ) ∧
          Function.update st₁.chainHead curr u curr = u ∧
          Function.update st₁.chainOffset curr (k + 1) curr = k + 1
        simp
    · by_cases hxc : x = curr
      · subst hxc
        simp only [Function.update_self]
        intro h
        injection h with hpc
        exact hcurr_not_pop₁ (hpc ▸ hinv₁.u_in_popped)
      · simp only [Function.update_of_ne hxc]
        intro hpar_c
        have hne_top : st₁.dist x ≠ ⊤ := fun htop ↦ by
          rw [hinv₁.dist_top_parent_none x htop] at hpar_c; cases hpar_c
        have hxs : x ≠ s := fun h ↦ by rw [h, hinv₁.source_parent] at hpar_c; cases hpar_c
        obtain ⟨q, hq_pop, hq_par, _, _, _, _⟩ := hinv₁.tree_spec x hxs hne_top
        rw [hpar_c] at hq_par; injection hq_par with hqc
        exact hcurr_not_pop₁ (hqc ▸ hq_pop)

omit [DecidableEq V] in
/-- Every strict chain successor `ch[r]` (`1 ≤ r < ch.length`) is still undiscovered
(`st₀.dist ch[r] = ⊤`) when `u = ch[0]` is freshly finalized. -/
theorem chain_succ_dist_top {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u : V} (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u)
    {st₀ : CompState V} (hinv₀ : PreRelaxInv G w s u st₀)
    (hpar_u : ∀ x, st₀.parent x ≠ some u)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < (bottleneckChainFrom G s u).length) :
    st₀.dist (bottleneckChainFrom G s u)[r] = ⊤ := by
  obtain ⟨_, h0, hitem, _⟩ := bottleneckChainFrom_spec hb
  set ch := bottleneckChainFrom G s u
  have hlt_u : spDist G w s u < spDist G w s ch[r] := by
    have hsm := chainDistExt_strictMono hw hreach hb (by omega : 0 < r)
    rw [chainDistExt_eq (by omega), chainDistExt_eq hr,
      chainDist_eq_spDist hw hreach hb 0 (by omega),
      chainDist_eq_spDist hw hreach hb r hr, h0 (by omega)] at hsm
    exact hsm
  have hnot_pop : ch[r] ∉ st₀.popped := fun hmem ↦ by
    by_cases heq : ch[r] = u
    · rw [heq] at hlt_u; linarith
    · linarith [hinv₀.u_max_popped ch[r] hmem heq]
  have hne_s : ch[r] ≠ s := fun h ↦ hnot_pop (h ▸ hinv₀.source_popped)
  by_contra hne
  obtain ⟨q, hq_pop, hq_par, hq_adj, hq_lt, _, _⟩ := hinv₀.tree_spec ch[r] hne_s hne
  have hq_eq : q = ch[r - 1]'(by omega) :=
    bottleneck_pred_eq hw hreach (hitem (r - 1) (by omega)).1 (hitem r hr).1
      (by rw [(hitem (r - 1) (by omega)).2, (hitem r hr).2]; omega) hq_adj hq_lt
  subst hq_eq
  by_cases hr1' : r = 1
  · subst hr1'
    have hch0 : ch[0]'(by omega) = u := h0 (by omega)
    exact hpar_u ch[1] (hch0 ▸ hq_par)
  · have hlt2 : spDist G w s u < spDist G w s (ch[r - 1]'(by omega)) := by
      have hsm := chainDistExt_strictMono hw hreach hb (by omega : 0 < r - 1)
      rw [chainDistExt_eq (by omega), chainDistExt_eq (by omega),
        chainDist_eq_spDist hw hreach hb 0 (by omega),
        chainDist_eq_spDist hw hreach hb (r - 1) (by omega), h0 (by omega)] at hsm
      exact hsm
    by_cases heq : ch[r - 1]'(by omega) = u
    · rw [heq] at hlt2; linarith
    · linarith [hinv₀.u_max_popped _ hq_pop heq]

omit [DecidableEq V] in
/-- Unified threshold-gap lemma for bottleneck chains: if every entry in `st₀.heap` has key
`≥ thresh` (resp. `> thresh`), and every `r < p` has no unpopped non-bottleneck outgoing edge,
then every unpopped vertex `x ∉ st₀.popped` outside `{ch[0], ..., ch[k]}` satisfies
`thresh ≤ spDist G w s x` (when `k < p` and `thresh ≤ spDist G w s ch[k + 1]`) or
`spDist G w s ch[k] < spDist G w s x` (when `∀ q ∈ st₀.heap.entries, spDist ch[k] < q.2`). -/
theorem chain_prefix_threshold_gap {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u : V} (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u)
    {st₀ : CompState V} (hinv₀ : PreRelaxInv G w s u st₀)
    {p k : ℕ} (hkp : k ≤ p) (hp_lt : p < (bottleneckChainFrom G s u).length)
    (hstop : ∀ r < p, ∀ hr : r < (bottleneckChainFrom G s u).length,
      ¬ hasUnpoppedNonBottleneckEdge G s st₀.popped (bottleneckChainFrom G s u)[r])
    {thresh : ℝ}
    (hheap_ge : ∀ q ∈ st₀.heap.entries, thresh ≤ q.2)
    (hnext_ge : ∀ h : k + 1 < (bottleneckChainFrom G s u).length,
      k < p → thresh ≤ spDist G w s (bottleneckChainFrom G s u)[k + 1])
    (hkeq : ∀ h : k < (bottleneckChainFrom G s u).length,
      k = p → thresh = spDist G w s (bottleneckChainFrom G s u)[k]) :
    let ch := bottleneckChainFrom G s u
    ∀ x ∉ st₀.popped,
      (∀ r (hr : r ≤ k), x ≠ ch[r]'(Nat.lt_of_le_of_lt (hr.trans hkp) hp_lt)) →
      thresh ≤ spDist G w s x ∧ (k = p →
        (∀ q ∈ st₀.heap.entries, thresh < q.2) → thresh < spDist G w s x) := by
  classical
  obtain ⟨_, h0, hitem, _⟩ := bottleneckChainFrom_spec hb
  set ch := bottleneckChainFrom G s u
  have h1 : ∀ x ∉ st₀.popped,
      (∀ r (hr : r ≤ k), x ≠ ch[r]'(Nat.lt_of_le_of_lt (hr.trans hkp) hp_lt)) →
      thresh ≤ spDist G w s x := by
    by_contra hnot; push Not at hnot
    let S := Finset.univ.filter fun x : V ↦
      x ∉ st₀.popped ∧ (∀ r (hr : r ≤ k), x ≠ ch[r]'(by omega)) ∧ spDist G w s x < thresh
    have hSne : S.Nonempty := by
      obtain ⟨x, hx1, hx2, hx3⟩ := hnot
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, hx3⟩⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image S (fun x ↦ spDist G w s x) hSne
    obtain ⟨hx₀_np, hx₀_nch, hx₀_lt⟩ := (Finset.mem_filter.mp hx₀_mem).2
    have hx₀_ne_s : x₀ ≠ s := fun h ↦ hx₀_np (h ▸ hinv₀.source_popped)
    obtain ⟨q, _, hqx, hdist_eq⟩ :=
      exists_pred_spDist_eq G hw (AllReachable.to_reachable G hreach x₀) hx₀_ne_s
    have hq_lt : spDist G w s q < spDist G w s x₀ := by linarith [IsPosWeight.pos G hw hqx]
    have hq_not_S : q ∉ S := fun hqS ↦ not_le_of_gt hq_lt (hx₀_min q hqS)
    have hq_cases : q ∈ st₀.popped ∨ ∃ r, ∃ (hr : r ≤ k), q = ch[r]'(by omega) := by
      by_contra hneither; push Not at hneither
      exact hq_not_S (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hneither.1, hneither.2, hq_lt.trans hx₀_lt⟩)
    have hchain_case : ∀ r (hr : r ≤ k), q = ch[r]'(by omega) → False := by
      intro r hr hqr
      by_cases hrk : r < k
      · have hnb := hstop r (by omega) (by omega)
        have hbx₀ : IsBottleneckVertex G s x₀ := by
          by_contra hnotb
          exact hnb ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr ⟨x₀, hqr ▸ hqx, hx₀_np, hnotb⟩)
        have hne_next : x₀ ≠ ch[r + 1]'(by omega) := hx₀_nch (r + 1) (by omega)
        rcases bottleneck_nonnext_edge_cases hw hreach (hitem (r + 1) (by omega)).1
            (by rw [(hitem r (by omega)).2, (hitem (r + 1) (by omega)).2]; omega)
            (hqr ▸ hqx) hne_next with hnotb | ⟨_, hle_r⟩
        · exact hnotb hbx₀
        · rw [← hqr] at hle_r; linarith
      · have hreq : r = k := by omega
        subst r
        by_cases hkp' : k < p
        · have hnb := hstop k hkp' (by omega)
          have hbx₀ : IsBottleneckVertex G s x₀ := by
            by_contra hnotb
            exact hnb ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr
              ⟨x₀, hqr ▸ hqx, hx₀_np, hnotb⟩)
          by_cases hnext : x₀ = ch[k + 1]'(by omega)
          · have := hnext_ge (by omega) hkp'; rw [← hnext] at this; linarith
          · rcases bottleneck_nonnext_edge_cases hw hreach (hitem (k + 1) (by omega)).1
                (by rw [(hitem k (by omega)).2, (hitem (k + 1) (by omega)).2]; omega)
                (hqr ▸ hqx) hnext with hnotb | ⟨_, hle_k⟩
            · exact hnotb hbx₀
            · rw [← hqr] at hle_k; linarith
        · have hkeq' : k = p := by omega
          have hth := hkeq (by omega) hkeq'
          rw [← hqr] at hth; linarith
    rcases hq_cases with hq_pop | ⟨r, hr, hqr⟩
    · by_cases hqu : q = u
      · exact hchain_case 0 (Nat.zero_le k) (by rw [h0 (by omega), hqu])
      · have hrel := hinv₀.other_edges_relaxed q hq_pop hqu x₀ hqx
        rw [← hdist_eq] at hrel
        cases hdx : st₀.dist x₀ with
        | top => rw [hdx] at hrel; exact not_le_of_gt (WithTop.coe_lt_top _) hrel
        | coe dx =>
          rw [hdx] at hrel
          have hdx_le : dx ≤ spDist G w s x₀ := WithTop.coe_le_coe.mp hrel
          have hps := hinv₀.unpopped_disc_pushed x₀ hx₀_np (by rw [hdx]; simp)
          cases ha : st₀.pushTime x₀ with
          | none => simp [ha] at hps
          | some a =>
            have hmem := (hinv₀.heap_entries_iff x₀ a dx).mpr ⟨hx₀_np, ha, hdx⟩
            linarith [hheap_ge _ hmem]
    · exact hchain_case r hr hqr
  dsimp only
  intro x hx hx_nch
  refine ⟨h1 x hx hx_nch, fun hkp_eq hheap_gt ↦ ?_⟩
  have hle := h1 x hx hx_nch
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hxs : x ≠ s := fun h ↦ hx (h ▸ hinv₀.source_popped)
    obtain ⟨q, _, hqx, hdist_eq⟩ :=
      exists_pred_spDist_eq G hw (AllReachable.to_reachable G hreach x) hxs
    have hq_lt : spDist G w s q < thresh := by rw [heq]; linarith [IsPosWeight.pos G hw hqx]
    have hq_cases : q ∈ st₀.popped ∨ ∃ r, ∃ (hr : r ≤ k), q = ch[r]'(by omega) := by
      by_contra hneither; push Not at hneither
      linarith [h1 q hneither.1 hneither.2]
    rcases hq_cases with hq_pop | ⟨r, hr, hqr⟩
    · by_cases hqu : q = u
      · have hr0 : 0 < p := by
          by_contra h0p
          have hp0 : p = 0 := by omega
          have hk0 : k = 0 := by omega
          have hth := hkeq (by omega) hkp_eq
          have hch0 : ch[k]'(by omega) = u := by subst hk0; exact h0 (by omega)
          rw [hch0] at hth; rw [hqu] at hq_lt; linarith
        have hnb := hstop 0 hr0 (by omega)
        have hbx : IsBottleneckVertex G s x := by
          by_contra hnotb
          exact hnb ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr
            ⟨x, by rw [h0 (by omega)]; exact hqu ▸ hqx, hx, hnotb⟩)
        have hne1 : x ≠ ch[1]'(by omega) := hx_nch 1 (by omega)
        rcases bottleneck_nonnext_edge_cases hw hreach (hitem 1 (by omega)).1
            (by rw [(hitem 0 (by omega)).2, (hitem 1 (by omega)).2])
            (by rw [h0 (by omega)]; exact hqu ▸ hqx) hne1 with hnotb | ⟨_, hle0⟩
        · exact hnotb hbx
        · rw [h0 (by omega), ← hqu] at hle0; linarith [IsPosWeight.pos G hw hqx]
      · have hrel := hinv₀.other_edges_relaxed q hq_pop hqu x hqx
        rw [← hdist_eq] at hrel
        cases hdx : st₀.dist x with
        | top => rw [hdx] at hrel; exact not_le_of_gt (WithTop.coe_lt_top _) hrel
        | coe dx =>
          rw [hdx] at hrel
          have hdx_le : dx ≤ spDist G w s x := WithTop.coe_le_coe.mp hrel
          have hps := hinv₀.unpopped_disc_pushed x hx (by rw [hdx]; simp)
          cases ha : st₀.pushTime x with
          | none => simp [ha] at hps
          | some a =>
            have hmem := (hinv₀.heap_entries_iff x a dx).mpr ⟨hx, ha, hdx⟩
            linarith [hheap_gt _ hmem]
    · have hr_lt : r < p := by
        by_contra hge
        have hreq : r = k := by omega
        subst r
        have hth := hkeq (by omega) hkp_eq
        rw [← hqr] at hth; linarith
      have hnb := hstop r hr_lt (by omega)
      have hbx : IsBottleneckVertex G s x := by
        by_contra hnotb
        exact hnb ((hasUnpoppedNonBottleneckEdge_iff G s _ _).mpr ⟨x, hqr ▸ hqx, hx, hnotb⟩)
      have hne1 : x ≠ ch[r + 1]'(by omega) := hx_nch (r + 1) (by omega)
      rcases bottleneck_nonnext_edge_cases hw hreach (hitem (r + 1) (by omega)).1
          (by rw [(hitem r (by omega)).2, (hitem (r + 1) (by omega)).2]; omega)
          (hqr ▸ hqx) hne1 with hnotb | ⟨_, hler⟩
      · exact hnotb hbx
      · rw [← hqr] at hler; linarith [IsPosWeight.pos G hw hqx]
  · exact hlt

end Proofs

end Papers.arxiv_2504_17327
