module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.BinomialHeapDefs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Binomial Heap Forest with Lazy Tags: Linking and Root-List Merging

This module implements and verifies the structural binomial-heap primitives underlying `meld`,
`insert`, and `deleteVertex` in Appendix A (`app:lazy_tag`, `main.tex:682-705`) and Table 1
(`table:operation`, `main.tex:342-359`):

* `link`: `O(1)` (`time = 1`) linking of two equal-order binomial trees with Appendix A negative
  tag pushdown `tag(a) := tag(a) - tag(b)`.
* `insertRoot`: `O(log n)` ripple-carry insertion of a single root into a sorted root list.
* `mergeRoots`: `O(log n)` ripple-carry merge of two sorted root lists.
* `recomputeMinRoot`: `O(log n)` scan to refresh the cached minimum-key root slot.

## Main results

* `Papers.arxiv_2503_11526.BinomialHeap.link_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.insertRoot_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.mergeRoots_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.recomputeMinRoot_spec`
-/

public section

namespace Papers.arxiv_2503_11526.BinomialHeap

open Cslib.Algorithms.Lean

universe u

variable {n : ℕ} {K : Type u} [AddCommGroup K] [LinearOrder K]

private theorem perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### `link` (`O(1)` with Appendix A negative tag pushdown) -/

/-- **Appendix A linking with negative pushdown (`app:lazy_tag`, `main.tex:688`)**:
Links two binomial trees of equal order `k` in `O(1)` time (`1` tick). If root `a` has larger
effective key than root `b`, `a` becomes a child of `b` with `tag(a) := tag(a) - tag(b)`. -/
def link (nodes : ℕ → Node n K) (a b : ℕ) : TimeM ℕ (ℕ × (ℕ → Node n K)) :=
  let na := nodes a
  let nb := nodes b
  if na.rawKey + na.tag ≤ nb.rawKey + nb.tag then
    let nb' : Node n K := { nb with parent := some a, tag := nb.tag - na.tag }
    let na' : Node n K := { na with order := na.order + 1, children := b :: na.children }
    ⟨(a, updateNode (updateNode nodes b nb') a na'), 1⟩
  else
    let na' : Node n K := { na with parent := some b, tag := na.tag - nb.tag }
    let nb' : Node n K := { nb with order := nb.order + 1, children := a :: nb.children }
    ⟨(b, updateNode (updateNode nodes a na') b nb'), 1⟩

private theorem link_attach_helper {nodes : ℕ → Node n K}
    {t₁ t₂ : LazyTree n K}
    (hbin₁ : t₁.IsBinomial) (hbin₂ : t₂.IsBinomial) (hord : t₁.order = t₂.order)
    (hrep₁ : t₁.Represents nodes none) (hrep₂ : t₂.Represents nodes none)
    (hmh₁ : t₁.IsMinHeap 0) (hmh₂ : t₂.IsMinHeap 0)
    (hnd : (t₁.slots ++ t₂.slots).Nodup)
    (hle : t₁.rootEffKey 0 ≤ t₂.rootEffKey 0) :
    let t₂' := t₂.shiftTag (-t₁.tag)
    let t := LazyTree.mk t₁.slot t₁.vertex t₁.rawKey t₁.tag (t₁.order + 1) (t₂' :: t₁.children)
    let n₁ := nodes t₁.slot
    let n₂ := nodes t₂.slot
    let nodes' := updateNode
      (updateNode nodes t₂.slot { n₂ with parent := some t₁.slot, tag := n₂.tag - n₁.tag })
      t₁.slot { n₁ with order := n₁.order + 1, children := t₂.slot :: n₁.children }
    t.IsBinomial ∧ t.Represents nodes' none ∧ t.IsMinHeap 0 ∧
      t.slots.Perm (t₁.slots ++ t₂.slots) ∧
      t.vertices.Perm (t₁.vertices ++ t₂.vertices) ∧
      (t.entries 0).Perm (t₁.entries 0 ++ t₂.entries 0) ∧
      (∀ s ∉ t₁.slots ++ t₂.slots, nodes' s = nodes s) ∧
      (∀ s, (nodes' s).vertex = (nodes s).vertex) := by
  cases t₁ with
  | mk s₁ v₁ rk₁ tg₁ o₁ cs₁ =>
    cases t₂ with
    | mk s₂ v₂ rk₂ tg₂ o₂ cs₂ =>
      simp only [LazyTree.slot_mk, LazyTree.vertex_mk, LazyTree.rawKey_mk, LazyTree.tag_mk,
        LazyTree.order_mk, LazyTree.children_mk] at hord ⊢
      subst hord
      set t₂' := (LazyTree.mk s₂ v₂ rk₂ tg₂ o₁ cs₂).shiftTag (-tg₁)
      set t := LazyTree.mk s₁ v₁ rk₁ tg₁ (o₁ + 1) (t₂' :: cs₁)
      set n₁ := nodes s₁
      set n₂ := nodes s₂
      set nodes' := updateNode
        (updateNode nodes s₂ { n₂ with parent := some s₁, tag := n₂.tag - n₁.tag })
        s₁ { n₁ with order := n₁.order + 1, children := s₂ :: n₁.children }
      obtain ⟨ho₁, hcb₁⟩ := LazyTree.isBinomial_mk_iff.mp hbin₁
      obtain ⟨ho₂, hcb₂⟩ := LazyTree.isBinomial_mk_iff.mp hbin₂
      obtain ⟨hn₁, hcr₁⟩ := LazyTree.represents_mk_iff.mp hrep₁
      obtain ⟨hn₂, hcr₂⟩ := LazyTree.represents_mk_iff.mp hrep₂
      have hnd_split := List.nodup_append.mp hnd
      have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hnd_split.2.2 s₁ (by simp) s₂ (by simp) h
      have hns₁_cs₁ : ∀ c ∈ cs₁, ∀ s ∈ c.slots, s ≠ s₁ ∧ s ≠ s₂ := by
        intro c hc s hs
        have hnd₁ := hnd_split.1
        rw [LazyTree.slots_mk, List.nodup_cons] at hnd₁
        have hs_in_c : s ∈ (cs₁.map LazyTree.slots).flatten :=
          List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hs⟩
        have hs_in_t₁ : s ∈ (LazyTree.mk s₁ v₁ rk₁ tg₁ o₁ cs₁).slots := by
          simp [hs_in_c]
        exact ⟨fun h ↦ hnd₁.1 (h ▸ hs_in_c),
          fun h ↦ hnd_split.2.2 s hs_in_t₁ s₂ (by simp) h⟩
      have hns₂_cs₂ : ∀ c ∈ cs₂, ∀ s ∈ c.slots, s ≠ s₁ ∧ s ≠ s₂ := by
        intro c hc s hs
        have hnd₂ := hnd_split.2.1
        rw [LazyTree.slots_mk, List.nodup_cons] at hnd₂
        have hs_in_c : s ∈ (cs₂.map LazyTree.slots).flatten :=
          List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hs⟩
        have hs_in_t₂ : s ∈ (LazyTree.mk s₂ v₂ rk₂ tg₂ o₁ cs₂).slots := by
          simp [hs_in_c]
        exact ⟨fun h ↦ hnd_split.2.2 s₁ (by simp) s hs_in_t₂ h.symm,
          fun h ↦ hnd₂.1 (h ▸ hs_in_c)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [LazyTree.isBinomial_mk_iff]
        refine ⟨by simp [ho₁, t₂'], ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hbin₂.shiftTag (-tg₁)
        · exact hcb₁ c hc'
      · rw [LazyTree.represents_mk_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [nodes', n₁, n₂]
          rw [updateNode_self, hn₁]
          simp [t₂']
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · dsimp only [t₂']
            rw [LazyTree.shiftTag_mk, LazyTree.represents_mk_iff]
            refine ⟨?_, fun d hd ↦ (hcr₂ d hd).of_agree fun s hs ↦ ?_⟩
            · dsimp only [nodes', n₁, n₂]
              rw [updateNode_ne _ (Ne.symm hs₁₂), updateNode_self, hn₁, hn₂]
              simp [sub_eq_add_neg]
            · obtain ⟨h1, h2⟩ := hns₂_cs₂ d hd s hs
              dsimp only [nodes', n₁, n₂]
              rw [updateNode_ne _ h1, updateNode_ne _ h2]
          · exact (hcr₁ c hc').of_agree fun s hs ↦ by
              obtain ⟨h1, h2⟩ := hns₁_cs₁ c hc' s hs
              dsimp only [nodes', n₁, n₂]
              rw [updateNode_ne _ h1, updateNode_ne _ h2]
      · rw [LazyTree.isMinHeap_mk_iff]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · have htag_cancel : tg₂ + -tg₁ + (tg₁ + 0) = tg₂ + 0 := by abel
          refine ⟨?_, ?_⟩
          · dsimp only [t₂']
            simp only [LazyTree.shiftTag_mk, LazyTree.rootEffKey_mk, htag_cancel]
            exact hle
          · dsimp only [t₂']
            rw [LazyTree.shiftTag_mk, LazyTree.isMinHeap_mk_iff]
            rw [LazyTree.isMinHeap_mk_iff] at hmh₂
            simpa only [htag_cancel] using hmh₂
        · exact (LazyTree.isMinHeap_mk_iff.mp hmh₁) c hc'
      · simp only [t, t₂', LazyTree.slots_mk, List.map_cons, List.flatten_cons,
          LazyTree.slots_shiftTag]
        exact List.Perm.cons s₁ List.perm_append_comm
      · simp only [t, t₂', LazyTree.vertices_mk, List.map_cons, List.flatten_cons,
          LazyTree.vertices_shiftTag]
        exact List.Perm.cons v₁ List.perm_append_comm
      · have hent : (t₂'.entries (tg₁ + 0)) =
            (LazyTree.mk s₂ v₂ rk₂ tg₂ o₁ cs₂).entries 0 := by
          dsimp only [t₂']
          rw [show tg₁ + 0 = 0 + tg₁ by abel, LazyTree.entries_add_acc,
            LazyTree.entries_shiftTag, List.map_map]
          have hcomp : ((fun p : Fin n × K ↦ (p.1, p.2 + tg₁)) ∘
              (fun p : Fin n × K ↦ (p.1, p.2 + -tg₁))) = id := by
            funext ⟨a, b⟩; simp
          simp [hcomp]
        simp only [t, LazyTree.entries_mk, List.map_cons, List.flatten_cons, hent]
        exact List.Perm.cons _ List.perm_append_comm
      · intro s hs
        simp only [List.mem_append, not_or] at hs
        have h1 : s ≠ s₁ := fun h ↦ hs.1 (h ▸ by simp)
        have h2 : s ≠ s₂ := fun h ↦ hs.2 (h ▸ by simp)
        dsimp only [nodes']
        rw [updateNode_ne _ h1, updateNode_ne _ h2]
      · intro s
        dsimp only [nodes', n₁, n₂]
        by_cases h1 : s = s₁
        · subst h1; simp
        · rw [updateNode_ne _ h1]
          by_cases h2 : s = s₂
          · subst h2; simp
          · rw [updateNode_ne _ h2]

/-- Exact specification of Appendix A `link` (`O(1)` time, negative pushdown, exact permutation of
slots, vertices, and effective-key entries). -/
theorem link_spec {nodes : ℕ → Node n K} {t₁ t₂ : LazyTree n K}
    (hbin₁ : t₁.IsBinomial) (hbin₂ : t₂.IsBinomial) (hord : t₁.order = t₂.order)
    (hrep₁ : t₁.Represents nodes none) (hrep₂ : t₂.Represents nodes none)
    (hmh₁ : t₁.IsMinHeap 0) (hmh₂ : t₂.IsMinHeap 0)
    (hnd : (t₁.slots ++ t₂.slots).Nodup) :
    let res := link nodes t₁.slot t₂.slot
    res.time = 1 ∧
      ∃ t : LazyTree n K,
        t.slot = res.ret.1 ∧
        t.order = t₁.order + 1 ∧
        t.IsBinomial ∧
        t.Represents res.ret.2 none ∧
        t.IsMinHeap 0 ∧
        t.slots.Perm (t₁.slots ++ t₂.slots) ∧
        t.vertices.Perm (t₁.vertices ++ t₂.vertices) ∧
        (t.entries 0).Perm (t₁.entries 0 ++ t₂.entries 0) ∧
        (∀ s ∉ t₁.slots ++ t₂.slots, res.ret.2 s = nodes s) ∧
        (∀ s, (res.ret.2 s).vertex = (nodes s).vertex) := by
  have hn₁ := hrep₁.root_eq
  have hn₂ := hrep₂.root_eq
  unfold link
  dsimp only
  split_ifs with hle
  · have hle' : t₁.rootEffKey 0 ≤ t₂.rootEffKey 0 := by
      rw [LazyTree.rootEffKey_zero, LazyTree.rootEffKey_zero]
      simpa [hn₁, hn₂] using hle
    obtain ⟨hb, hr, hm, hsl, hv, he, hag, hve⟩ :=
      link_attach_helper hbin₁ hbin₂ hord hrep₁ hrep₂ hmh₁ hmh₂ hnd hle'
    exact ⟨rfl, LazyTree.mk t₁.slot t₁.vertex t₁.rawKey t₁.tag (t₁.order + 1)
      (t₂.shiftTag (-t₁.tag) :: t₁.children), by simp, by simp, hb, hr, hm, hsl, hv, he, hag, hve⟩
  · have hle' : t₂.rootEffKey 0 ≤ t₁.rootEffKey 0 := by
      rw [LazyTree.rootEffKey_zero, LazyTree.rootEffKey_zero]
      exact le_of_not_ge (by simpa [hn₁, hn₂] using hle)
    have hnd' : (t₂.slots ++ t₁.slots).Nodup := (List.perm_append_comm.nodup_iff).mp hnd
    obtain ⟨hb, hr, hm, hsl, hv, he, hag, hve⟩ :=
      link_attach_helper hbin₂ hbin₁ hord.symm hrep₂ hrep₁ hmh₂ hmh₁ hnd' hle'
    refine ⟨rfl, LazyTree.mk t₂.slot t₂.vertex t₂.rawKey t₂.tag (t₂.order + 1)
      (t₁.shiftTag (-t₂.tag) :: t₂.children), by simp, by simp [hord], hb, hr, hm,
      hsl.trans List.perm_append_comm, hv.trans List.perm_append_comm,
      he.trans List.perm_append_comm, ?_, hve⟩
    intro s hs
    exact hag s (fun h ↦ hs (List.perm_append_comm.subset h))

/-! ### `insertRoot` (`O(log n)` ripple-carry single-root insertion) -/

/-- Insert a single root `c` into a strictly-increasing-order root list `rs`, carrying via `link`
whenever orders collide. -/
def insertRoot : ℕ → List ℕ → (ℕ → Node n K) → TimeM ℕ (List ℕ × (ℕ → Node n K))
  | c, [], nodes => ⟨([c], nodes), 1⟩
  | c, r :: rs, nodes =>
      if (nodes c).order < (nodes r).order then
        ⟨(c :: r :: rs, nodes), 1⟩
      else if (nodes r).order < (nodes c).order then
        let res := insertRoot c rs nodes
        ⟨(r :: res.ret.1, res.ret.2), 1 + res.time⟩
      else
        let lk := link nodes c r
        let res := insertRoot lk.ret.1 rs lk.ret.2
        ⟨res.ret, 1 + lk.time + res.time⟩

/-- Specification of `insertRoot`: preserves all binomial/heap invariants, produces a
strictly-increasing-order list with exact permutations of slots/vertices/entries, respects lower
bounds on orders, leaves external slots untouched, and runs in `≤ 2 * ts.length + 1` steps. -/
theorem insertRoot_spec {nodes : ℕ → Node n K}
    {tc : LazyTree n K} {ts : List (LazyTree n K)}
    (hinc : OrdersStrictInc ts)
    (hc : tc.IsBinomial ∧ tc.Represents nodes none ∧ tc.IsMinHeap 0)
    (hts : ∀ t ∈ ts, t.IsBinomial ∧ t.Represents nodes none ∧ t.IsMinHeap 0)
    (hnd : ((tc :: ts).flatMap LazyTree.slots).Nodup) :
    let res := insertRoot tc.slot (ts.map LazyTree.slot) nodes
    res.time ≤ 2 * ts.length + 1 ∧
      ∃ ts' : List (LazyTree n K),
        res.ret.1 = ts'.map LazyTree.slot ∧
        OrdersStrictInc ts' ∧
        (∀ t ∈ ts', t.IsBinomial ∧ t.Represents res.ret.2 none ∧ t.IsMinHeap 0) ∧
        (ts'.flatMap LazyTree.slots).Perm ((tc :: ts).flatMap LazyTree.slots) ∧
        (ts'.flatMap LazyTree.vertices).Perm ((tc :: ts).flatMap LazyTree.vertices) ∧
        (ts'.flatMap (LazyTree.entries 0)).Perm ((tc :: ts).flatMap (LazyTree.entries 0)) ∧
        (∀ m, m ≤ tc.order → (∀ t ∈ ts, m ≤ t.order) → ∀ t' ∈ ts', m ≤ t'.order) ∧
        (∀ s ∉ (tc :: ts).flatMap LazyTree.slots, res.ret.2 s = nodes s) ∧
        (∀ s, (res.ret.2 s).vertex = (nodes s).vertex) := by
  induction ts generalizing tc nodes with
  | nil =>
    refine ⟨le_rfl, [tc], rfl, ordersStrictInc_singleton tc, ?_, List.Perm.refl _,
      List.Perm.refl _, List.Perm.refl _, ?_, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    · intro t ht; rw [List.mem_singleton.mp ht]; exact hc
    · intro m hm _ t' ht'; rw [List.mem_singleton.mp ht']; exact hm
  | cons t₀ ts ih =>
    have hnd_c : (tc.slots ++ (t₀.slots ++ ts.flatMap LazyTree.slots)).Nodup := by
      simpa [List.flatMap_cons, List.append_assoc] using hnd
    have hord_c : (nodes tc.slot).order = tc.order := by rw [hc.2.1.root_eq]
    have ht₀ := hts t₀ List.mem_cons_self
    have hord₀ : (nodes t₀.slot).order = t₀.order := by rw [ht₀.2.1.root_eq]
    obtain ⟨ht₀_lt, hinc_ts⟩ := ordersStrictInc_cons_iff.mp hinc
    unfold insertRoot
    simp only [List.map_cons, hord_c, hord₀]
    split_ifs with hlt hgt
    · refine ⟨by simp, tc :: t₀ :: ts, rfl, ?_, ?_, List.Perm.refl _, List.Perm.refl _,
        List.Perm.refl _, ?_, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      · rw [ordersStrictInc_cons_iff]
        refine ⟨fun t ht ↦ ?_, hinc⟩
        rcases List.mem_cons.mp ht with heq | ht'
        · rw [heq]; exact hlt
        · exact lt_trans hlt (ht₀_lt t ht')
      · intro t ht
        rcases List.mem_cons.mp ht with heq | ht'
        · rw [heq]; exact hc
        · exact hts t ht'
      · intro m hmc hmts t' ht'
        rcases List.mem_cons.mp ht' with heq | ht''
        · rw [heq]; exact hmc
        · exact hmts t' ht''
    · have hnd_rec : ((tc :: ts).flatMap LazyTree.slots).Nodup := by
        rw [List.flatMap_cons]
        have hperm : (tc.slots ++ ts.flatMap LazyTree.slots ++ t₀.slots).Perm
            (tc.slots ++ (t₀.slots ++ ts.flatMap LazyTree.slots)) := by
          rw [List.append_assoc]
          exact List.Perm.append_left tc.slots List.perm_append_comm
        exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd_c)).1
      obtain ⟨htime, ts', hroots', hinc', hvalid', hsl', hv', he', hmin', hag', hve'⟩ :=
        ih hinc_ts hc (fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)) hnd_rec
      have ht₀_rep' : t₀.Represents (insertRoot tc.slot (ts.map LazyTree.slot) nodes).ret.2 none :=
        ht₀.2.1.of_agree fun s hs ↦ hag' s fun hmem ↦ by
          rw [List.flatMap_cons, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · exact (List.nodup_append.mp hnd_c).2.2 s h1 s (List.mem_append_left _ hs) rfl
          · have hnd_tail := (List.nodup_append.mp hnd_c).2.1
            exact (List.nodup_append.mp hnd_tail).2.2 s hs s h2 rfl
      refine ⟨by simp only [List.length_cons]; omega, t₀ :: ts', by simp [hroots'], ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, hve'⟩
      · rw [ordersStrictInc_cons_iff]
        refine ⟨fun t' ht' ↦ ?_, hinc'⟩
        have hle := hmin' (t₀.order + 1) (by omega)
          (fun t ht ↦ Nat.succ_le_of_lt (ht₀_lt t ht)) t' ht'
        omega
      · intro t ht
        rcases List.mem_cons.mp ht with heq | ht'
        · rw [heq]; exact ⟨ht₀.1, ht₀_rep', ht₀.2.2⟩
        · exact hvalid' t ht'
      · simp only [List.flatMap_cons]
        refine (List.Perm.append_left t₀.slots hsl').trans ?_
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      · simp only [List.flatMap_cons]
        refine (List.Perm.append_left t₀.vertices hv').trans ?_
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      · simp only [List.flatMap_cons]
        refine (List.Perm.append_left (t₀.entries 0) he').trans ?_
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      · intro m hmc hmts t' ht'
        rcases List.mem_cons.mp ht' with heq | ht''
        · rw [heq]; exact hmts t₀ List.mem_cons_self
        · exact hmin' m hmc (fun t ht ↦ hmts t (List.mem_cons_of_mem _ ht)) t' ht''
      · intro s hs
        exact hag' s fun hmem ↦ hs (by
          simp only [List.flatMap_cons, List.mem_append] at hmem ⊢
          rcases hmem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2))
    · have heq_ord : tc.order = t₀.order := by omega
      have hnd_pair : (tc.slots ++ t₀.slots).Nodup := by
        rw [← List.append_assoc] at hnd_c
        exact (List.nodup_append.mp hnd_c).1
      obtain ⟨hlk_time, tlk, hlk_slot, hlk_ord, hlk_bin, hlk_rep, hlk_mh,
          hlk_sl, hlk_v, hlk_e, hlk_ag, hlk_ve⟩ :=
        link_spec hc.1 ht₀.1 heq_ord hc.2.1 ht₀.2.1 hc.2.2 ht₀.2.2 hnd_pair
      have hts_rep₁ : ∀ t ∈ ts, t.IsBinomial ∧
          t.Represents (link nodes tc.slot t₀.slot).ret.2 none ∧ t.IsMinHeap 0 := by
        intro t ht
        obtain ⟨hb, hr, hm⟩ := hts t (List.mem_cons_of_mem _ ht)
        refine ⟨hb, hr.of_agree fun s hs ↦ hlk_ag s fun hmem ↦ ?_, hm⟩
        rw [← List.append_assoc] at hnd_c
        exact (List.nodup_append.mp hnd_c).2.2 s hmem s (List.mem_flatMap.mpr ⟨t, ht, hs⟩) rfl
      have hnd_lk : ((tlk :: ts).flatMap LazyTree.slots).Nodup := by
        rw [List.flatMap_cons]
        have hperm : (tlk.slots ++ ts.flatMap LazyTree.slots).Perm
            ((tc.slots ++ t₀.slots) ++ ts.flatMap LazyTree.slots) :=
          List.Perm.append_right _ hlk_sl
        rw [List.append_assoc] at hperm
        exact hperm.nodup_iff.mpr hnd_c
      rw [← hlk_slot]
      obtain ⟨htime, ts', hroots', hinc', hvalid', hsl', hv', he', hmin', hag', hve'⟩ :=
        ih hinc_ts ⟨hlk_bin, hlk_rep, hlk_mh⟩ hts_rep₁ hnd_lk
      refine ⟨by simp only [List.length_cons, hlk_time]; omega, ts', hroots', hinc', hvalid',
        ?_, ?_, ?_, ?_, ?_, fun s ↦ (hve' s).trans (hlk_ve s)⟩
      · exact hsl'.trans (by
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.Perm.append_right _ hlk_sl)
      · exact hv'.trans (by
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.Perm.append_right _ hlk_v)
      · exact he'.trans (by
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.Perm.append_right _ hlk_e)
      · intro m hmc hmts t' ht'
        exact hmin' m (by omega) (fun t ht ↦ hmts t (List.mem_cons_of_mem _ ht)) t' ht'
      · intro s hs
        have hs_lk : s ∉ (tlk :: ts).flatMap LazyTree.slots := by
          intro hmem
          rw [List.flatMap_cons, List.mem_append] at hmem
          simp only [List.flatMap_cons, List.mem_append, not_or] at hs
          rcases hmem with h1 | h2
          · rcases List.mem_append.mp (hlk_sl.subset h1) with ha | hb
            · exact hs.1 ha
            · exact hs.2.1 hb
          · exact hs.2.2 h2
        rw [hag' s hs_lk]
        exact hlk_ag s fun hmem ↦ by
          simp only [List.flatMap_cons, List.mem_append, not_or] at hs
          rcases List.mem_append.mp hmem with ha | hb
          · exact hs.1 ha
          · exact hs.2.1 hb

/-! ### `mergeRootsCarry` and `mergeRoots` (`O(log n)` ripple-carry merge) -/

/-- Ripple-carry merge of two strictly-increasing-order root lists with an optional carry root
whose order is `≤` all orders in both lists (`O(|rs₁| + |rs₂|)` worst-case time). -/
def mergeRootsCarry : Option ℕ → List ℕ → List ℕ → (ℕ → Node n K) →
    TimeM ℕ (List ℕ × (ℕ → Node n K))
  | none, [], rs₂, nodes => ⟨(rs₂, nodes), 1⟩
  | none, rs₁, [], nodes => ⟨(rs₁, nodes), 1⟩
  | some c, [], rs₂, nodes => insertRoot c rs₂ nodes
  | some c, rs₁, [], nodes => insertRoot c rs₁ nodes
  | none, r₁ :: t₁, r₂ :: t₂, nodes =>
      if (nodes r₁).order < (nodes r₂).order then
        let res := mergeRootsCarry none t₁ (r₂ :: t₂) nodes
        ⟨(r₁ :: res.ret.1, res.ret.2), 1 + res.time⟩
      else if (nodes r₂).order < (nodes r₁).order then
        let res := mergeRootsCarry none (r₁ :: t₁) t₂ nodes
        ⟨(r₂ :: res.ret.1, res.ret.2), 1 + res.time⟩
      else
        let lk := link nodes r₁ r₂
        let res := mergeRootsCarry (some lk.ret.1) t₁ t₂ lk.ret.2
        ⟨res.ret, 1 + lk.time + res.time⟩
  | some c, r₁ :: t₁, r₂ :: t₂, nodes =>
      let oc := (nodes c).order
      let o₁ := (nodes r₁).order
      let o₂ := (nodes r₂).order
      if oc < o₁ ∧ oc < o₂ then
        let res := mergeRootsCarry none (r₁ :: t₁) (r₂ :: t₂) nodes
        ⟨(c :: res.ret.1, res.ret.2), 1 + res.time⟩
      else if o₁ = oc ∧ o₂ = oc then
        let lk := link nodes r₁ r₂
        let res := mergeRootsCarry (some lk.ret.1) t₁ t₂ lk.ret.2
        ⟨(c :: res.ret.1, res.ret.2), 1 + lk.time + res.time⟩
      else if o₁ ≤ o₂ then
        let lk := link nodes c r₁
        let res := mergeRootsCarry (some lk.ret.1) t₁ (r₂ :: t₂) lk.ret.2
        ⟨res.ret, 1 + lk.time + res.time⟩
      else
        let lk := link nodes c r₂
        let res := mergeRootsCarry (some lk.ret.1) (r₁ :: t₁) t₂ lk.ret.2
        ⟨res.ret, 1 + lk.time + res.time⟩
termination_by carry rs₁ rs₂ _ => 2 * (rs₁.length + rs₂.length) + if carry.isSome then 1 else 0

/-- Merge two strictly-increasing-order root lists `rs₁` and `rs₂` using ripple-carry `link`. -/
def mergeRoots (rs₁ rs₂ : List ℕ) (nodes : ℕ → Node n K) :
    TimeM ℕ (List ℕ × (ℕ → Node n K)) :=
  mergeRootsCarry none rs₁ rs₂ nodes

/-- Shared postcondition for `mergeRootsCarry`. -/
private def MergeCarryPost (carry : Option (LazyTree n K)) (ts₁ ts₂ : List (LazyTree n K))
    (nodes : ℕ → Node n K) (res : TimeM ℕ (List ℕ × (ℕ → Node n K))) : Prop :=
  res.time ≤ 2 * (ts₁.length + ts₂.length) + (if carry.isSome then 2 else 1) ∧
    ∃ ts' : List (LazyTree n K),
      res.ret.1 = ts'.map LazyTree.slot ∧
      OrdersStrictInc ts' ∧
      (∀ t ∈ ts', t.IsBinomial ∧ t.Represents res.ret.2 none ∧ t.IsMinHeap 0) ∧
      (ts'.flatMap LazyTree.slots).Perm
        ((carry.toList ++ ts₁ ++ ts₂).flatMap LazyTree.slots) ∧
      (ts'.flatMap LazyTree.vertices).Perm
        ((carry.toList ++ ts₁ ++ ts₂).flatMap LazyTree.vertices) ∧
      (ts'.flatMap (LazyTree.entries 0)).Perm
        ((carry.toList ++ ts₁ ++ ts₂).flatMap (LazyTree.entries 0)) ∧
      (∀ m, (∀ t ∈ carry.toList ++ ts₁ ++ ts₂, m ≤ t.order) →
        ∀ t' ∈ ts', m ≤ t'.order) ∧
      (∀ s ∉ (carry.toList ++ ts₁ ++ ts₂).flatMap LazyTree.slots,
        res.ret.2 s = nodes s) ∧
      (∀ s, (res.ret.2 s).vertex = (nodes s).vertex)

/-- Factor out the common `link tA tB` + recursive carry step used in four branches of
`mergeRootsCarry_spec`. -/
private theorem merge_link_carry_step
    {nodes : ℕ → Node n K} {tA tB : LazyTree n K} {r₁ r₂ orig : List (LazyTree n K)}
    (hperm : orig.Perm ([tA, tB] ++ (r₁ ++ r₂)))
    (hvalid : ∀ t ∈ orig, t.IsBinomial ∧ t.Represents nodes none ∧ t.IsMinHeap 0)
    (hnd : (orig.flatMap LazyTree.slots).Nodup)
    (heq : tA.order = tB.order)
    (hstep : ∀ t ∈ r₁ ++ r₂, tA.order + 1 ≤ t.order)
    (hrec : ∀ (tlk : LazyTree n K),
      tlk.slot = (link nodes tA.slot tB.slot).ret.1 →
      tlk.order = tA.order + 1 →
      (∀ t ∈ (some tlk).toList ++ r₁ ++ r₂,
        t.IsBinomial ∧ t.Represents (link nodes tA.slot tB.slot).ret.2 none ∧ t.IsMinHeap 0) →
      (∀ c ∈ (some tlk).toList, ∀ t ∈ r₁ ++ r₂, c.order ≤ t.order) →
      (((some tlk).toList ++ r₁ ++ r₂).flatMap LazyTree.slots).Nodup →
      MergeCarryPost (some tlk) r₁ r₂ (link nodes tA.slot tB.slot).ret.2
        (mergeRootsCarry (some tlk.slot) (r₁.map LazyTree.slot) (r₂.map LazyTree.slot)
          (link nodes tA.slot tB.slot).ret.2)) :
    let lk := link nodes tA.slot tB.slot
    let res := mergeRootsCarry (some lk.ret.1) (r₁.map LazyTree.slot) (r₂.map LazyTree.slot)
      lk.ret.2
    lk.time = 1 ∧ res.time ≤ 2 * (r₁.length + r₂.length) + 2 ∧
      ∃ ts' : List (LazyTree n K),
        res.ret.1 = ts'.map LazyTree.slot ∧
        OrdersStrictInc ts' ∧
        (∀ t ∈ ts', t.IsBinomial ∧ t.Represents res.ret.2 none ∧ t.IsMinHeap 0) ∧
        (ts'.flatMap LazyTree.slots).Perm (orig.flatMap LazyTree.slots) ∧
        (ts'.flatMap LazyTree.vertices).Perm (orig.flatMap LazyTree.vertices) ∧
        (ts'.flatMap (LazyTree.entries 0)).Perm (orig.flatMap (LazyTree.entries 0)) ∧
        (∀ m, m ≤ tA.order + 1 → (∀ t ∈ r₁ ++ r₂, m ≤ t.order) → ∀ t' ∈ ts', m ≤ t'.order) ∧
        (∀ s ∉ orig.flatMap LazyTree.slots, res.ret.2 s = nodes s) ∧
        (∀ s, (res.ret.2 s).vertex = (nodes s).vertex) := by
  have htA := hvalid tA (hperm.symm.subset (by simp))
  have htB := hvalid tB (hperm.symm.subset (by simp))
  have hnd_p : ((tA.slots ++ tB.slots) ++ (r₁ ++ r₂).flatMap LazyTree.slots).Nodup := by
    have h1 := (perm_flatMap LazyTree.slots hperm).nodup_iff.mp hnd
    simpa [List.flatMap_append, List.flatMap_cons] using h1
  obtain ⟨hlk_time, tlk, hlk_slot, hlk_ord, hlk_bin, hlk_rep, hlk_mh,
      hlk_sl, hlk_v, hlk_e, hlk_ag, hlk_ve⟩ :=
    link_spec htA.1 htB.1 heq htA.2.1 htB.2.1 htA.2.2 htB.2.2 (List.nodup_append.mp hnd_p).1
  have hnd_rec : (((some tlk).toList ++ r₁ ++ r₂).flatMap LazyTree.slots).Nodup := by
    have h1 : (tlk.slots ++ (r₁ ++ r₂).flatMap LazyTree.slots).Perm
        ((tA.slots ++ tB.slots) ++ (r₁ ++ r₂).flatMap LazyTree.slots) :=
      List.Perm.append_right _ hlk_sl
    simpa [List.flatMap_append] using h1.nodup_iff.mpr hnd_p
  have hval_rec : ∀ t ∈ (some tlk).toList ++ r₁ ++ r₂,
      t.IsBinomial ∧ t.Represents (link nodes tA.slot tB.slot).ret.2 none ∧ t.IsMinHeap 0 := by
    intro t ht
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append] at ht
    rcases ht with heq_t | ht_r
    · rw [heq_t]; exact ⟨hlk_bin, hlk_rep, hlk_mh⟩
    · have ht_orig : t ∈ r₁ ++ r₂ := List.mem_append.mpr ht_r
      obtain ⟨hb, hr, hm⟩ := hvalid t (hperm.symm.subset (List.mem_append_right _ ht_orig))
      refine ⟨hb, hr.of_agree fun s hs ↦ hlk_ag s fun hmem ↦ ?_, hm⟩
      exact (List.nodup_append.mp hnd_p).2.2 s hmem s (List.mem_flatMap.mpr ⟨t, ht_orig, hs⟩) rfl
  have hcarry_rec : ∀ c ∈ (some tlk).toList, ∀ t ∈ r₁ ++ r₂, c.order ≤ t.order := by
    intro c hc t ht
    rw [Option.mem_toList] at hc
    cases hc
    rw [hlk_ord]
    exact hstep t ht
  obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
    hrec tlk hlk_slot hlk_ord hval_rec hcarry_rec hnd_rec
  dsimp only
  rw [← hlk_slot]
  refine ⟨hlk_time, by simpa using htime, ts', hroots', hinc', hval', ?_, ?_, ?_, ?_, ?_,
    fun s ↦ (hve' s).trans (hlk_ve s)⟩
  · refine hsl'.trans ?_
    have h1 : (((some tlk).toList ++ r₁ ++ r₂).flatMap LazyTree.slots).Perm
        ((tA.slots ++ tB.slots) ++ (r₁ ++ r₂).flatMap LazyTree.slots) := by
      simpa [List.flatMap_append] using List.Perm.append_right _ hlk_sl
    exact h1.trans (by
      simpa [List.flatMap_append, List.flatMap_cons] using perm_flatMap LazyTree.slots hperm.symm)
  · refine hv'.trans ?_
    have h1 : (((some tlk).toList ++ r₁ ++ r₂).flatMap LazyTree.vertices).Perm
        ((tA.vertices ++ tB.vertices) ++ (r₁ ++ r₂).flatMap LazyTree.vertices) := by
      simpa [List.flatMap_append] using List.Perm.append_right _ hlk_v
    exact h1.trans (by
      simpa [List.flatMap_append, List.flatMap_cons] using
        perm_flatMap LazyTree.vertices hperm.symm)
  · refine he'.trans ?_
    have h1 : (((some tlk).toList ++ r₁ ++ r₂).flatMap (LazyTree.entries 0)).Perm
        ((tA.entries 0 ++ tB.entries 0) ++ (r₁ ++ r₂).flatMap (LazyTree.entries 0)) := by
      simpa [List.flatMap_append] using List.Perm.append_right _ hlk_e
    exact h1.trans (by
      simpa [List.flatMap_append, List.flatMap_cons] using
        perm_flatMap (LazyTree.entries 0) hperm.symm)
  · intro m hmA hmr t' ht'
    refine hmin' m (fun t ht ↦ ?_) t' ht'
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append] at ht
    rcases ht with heq_t | h1 | h2
    · rw [heq_t, hlk_ord]; exact hmA
    · exact hmr t (List.mem_append_left _ h1)
    · exact hmr t (List.mem_append_right _ h2)
  · intro s hs
    have hs_p : s ∉ (tA.slots ++ tB.slots) ++ (r₁ ++ r₂).flatMap LazyTree.slots := fun hmem ↦
      hs ((perm_flatMap LazyTree.slots hperm.symm).subset
        (by simpa [List.flatMap_append, List.flatMap_cons] using hmem))
    have hs_rec : s ∉ ((some tlk).toList ++ r₁ ++ r₂).flatMap LazyTree.slots := by
      intro hmem
      simp only [Option.toList_some, List.cons_append, List.nil_append,
        List.flatMap_cons, List.flatMap_append, List.mem_append] at hmem
      simp only [List.mem_append, List.flatMap_append, not_or] at hs_p
      rcases hmem with h1 | h2 | h3
      · rcases List.mem_append.mp (hlk_sl.subset h1) with ha | hb
        · exact hs_p.1.1 ha
        · exact hs_p.1.2 hb
      · exact hs_p.2.1 h2
      · exact hs_p.2.2 h3
    rw [hag' s hs_rec]
    exact hlk_ag s fun hmem ↦ hs_p (List.mem_append_left _ hmem)

private theorem mergeRootsCarry_spec :
    ∀ (k : ℕ) (carry : Option (LazyTree n K)) (ts₁ ts₂ : List (LazyTree n K))
      (nodes : ℕ → Node n K),
      2 * (ts₁.length + ts₂.length) + (if carry.isSome then 1 else 0) = k →
      OrdersStrictInc ts₁ → OrdersStrictInc ts₂ →
      (∀ t ∈ carry.toList ++ ts₁ ++ ts₂,
        t.IsBinomial ∧ t.Represents nodes none ∧ t.IsMinHeap 0) →
      (∀ c ∈ carry.toList, ∀ t ∈ ts₁ ++ ts₂, c.order ≤ t.order) →
      ((carry.toList ++ ts₁ ++ ts₂).flatMap LazyTree.slots).Nodup →
      MergeCarryPost carry ts₁ ts₂ nodes
        (mergeRootsCarry (carry.map LazyTree.slot) (ts₁.map LazyTree.slot)
          (ts₂.map LazyTree.slot) nodes) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro carry ts₁ ts₂ nodes hk hinc₁ hinc₂ hvalid hcarry_le hnd
    cases carry with
    | none =>
      cases ts₁ with
      | nil =>
        simp only [MergeCarryPost, Option.map_none, List.map_nil, mergeRootsCarry,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, ts₂, rfl, hinc₂,
          fun t ht ↦ hvalid t (by simp [ht]), by simp, by simp, by simp,
          fun m hm t' ht' ↦ hm t' (by simp [ht']), fun _ _ ↦ trivial, fun _ ↦ trivial⟩
      | cons t₁ r₁ =>
        cases ts₂ with
        | nil =>
          simp only [MergeCarryPost, Option.map_none, List.map_cons, List.map_nil, mergeRootsCarry,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, t₁ :: r₁, by simp, hinc₁,
            fun t ht ↦ hvalid t (by simp [ht]), by simp, by simp, by simp,
            fun m hm t' ht' ↦ hm t' (by simp [ht']), fun _ _ ↦ trivial, fun _ ↦ trivial⟩
        | cons t₂ r₂ =>
          have ht₁ := hvalid t₁ (by simp)
          have ht₂ := hvalid t₂ (by simp)
          have ho₁ : (nodes t₁.slot).order = t₁.order := by rw [ht₁.2.1.root_eq]
          have ho₂ : (nodes t₂.slot).order = t₂.order := by rw [ht₂.2.1.root_eq]
          obtain ⟨ht₁_lt, hinc_r₁⟩ := ordersStrictInc_cons_iff.mp hinc₁
          obtain ⟨ht₂_lt, hinc_r₂⟩ := ordersStrictInc_cons_iff.mp hinc₂
          simp only [MergeCarryPost, Option.map_none, List.map_cons, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
          unfold mergeRootsCarry
          dsimp only
          simp only [ho₁, ho₂]
          split_ifs with hlt hgt
          · have hnd_rec : ((none.toList ++ r₁ ++ (t₂ :: r₂)).flatMap LazyTree.slots).Nodup := by
              simp only [Option.toList_none, List.nil_append, List.cons_append,
                List.flatMap_cons] at hnd ⊢
              exact (List.nodup_append.mp hnd).2.1
            obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              ih (2 * (r₁.length + (t₂ :: r₂).length))
                (by simp only [List.length_cons, Option.isSome_none, Bool.false_eq_true,
                    ↓reduceIte] at hk ⊢; omega)
                none r₁ (t₂ :: r₂) nodes rfl hinc_r₁ hinc₂
                (fun t ht ↦ hvalid t (by
                  simp only [Option.toList_none, List.nil_append, List.mem_append,
                    List.mem_cons] at ht ⊢
                  tauto))
                (by simp) hnd_rec
            simp only [Option.map_none, List.map_cons, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at htime hroots' hval' hag' hve'
            have ht₁_rep' : t₁.Represents
                (mergeRootsCarry none (r₁.map LazyTree.slot) (t₂.slot :: r₂.map LazyTree.slot)
                  nodes).ret.2 none :=
              ht₁.2.1.of_agree fun s hs ↦ hag' s fun hmem ↦ by
                simp only [Option.toList_none, List.nil_append, List.cons_append,
                  List.flatMap_cons] at hnd
                simp only [Option.toList_none, List.nil_append] at hmem
                exact (List.nodup_append.mp hnd).2.2 s hs s hmem rfl
            refine ⟨by simp only [List.length_cons] at htime ⊢; omega,
              t₁ :: ts', by simp [hroots'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hve'⟩
            · rw [ordersStrictInc_cons_iff]
              refine ⟨fun t' ht' ↦ ?_, hinc'⟩
              have hle := hmin' (t₁.order + 1) (fun t ht ↦ by
                simp only [Option.toList_none, List.nil_append, List.mem_append,
                  List.mem_cons] at ht
                rcases ht with h | heq | h
                · exact Nat.succ_le_of_lt (ht₁_lt t h)
                · rw [heq]; omega
                · exact Nat.succ_le_of_lt (lt_trans hlt (ht₂_lt t h))) t' ht'
              omega
            · intro t ht
              rcases List.mem_cons.mp ht with heq | ht'
              · rw [heq]; exact ⟨ht₁.1, ht₁_rep', ht₁.2.2⟩
              · exact hval' t ht'
            · simpa using List.Perm.append_left t₁.slots hsl'
            · simpa using List.Perm.append_left t₁.vertices hv'
            · simpa using List.Perm.append_left (t₁.entries 0) he'
            · intro m hm t' ht'
              rcases List.mem_cons.mp ht' with heq | ht''
              · rw [heq]; exact hm t₁ (by simp)
              · exact hmin' m (fun t ht ↦ hm t (by
                  simp only [Option.toList_none, List.nil_append, List.mem_append,
                    List.mem_cons] at ht ⊢
                  tauto)) t' ht''
            · intro s hs
              exact hag' s fun hmem ↦ hs (by
                simp only [Option.toList_none, List.nil_append, List.cons_append,
                  List.flatMap_cons, List.mem_append] at hmem ⊢
                exact Or.inr hmem)
          · have hperm_sw : ((t₁ :: r₁) ++ (t₂ :: r₂)).Perm (t₂ :: ((t₁ :: r₁) ++ r₂)) :=
              List.perm_middle
            have hnd_sw : (t₂.slots ++ ((t₁ :: r₁) ++ r₂).flatMap LazyTree.slots).Nodup := by
              have h1 := (perm_flatMap LazyTree.slots hperm_sw).nodup_iff.mp (by simpa using hnd)
              simpa [List.flatMap_cons] using h1
            have hnd_rec : ((none.toList ++ (t₁ :: r₁) ++ r₂).flatMap LazyTree.slots).Nodup := by
              simpa using (List.nodup_append.mp hnd_sw).2.1
            obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              ih (2 * ((t₁ :: r₁).length + r₂.length))
                (by simp only [List.length_cons, Option.isSome_none, Bool.false_eq_true,
                    ↓reduceIte] at hk ⊢; omega)
                none (t₁ :: r₁) r₂ nodes rfl hinc₁ hinc_r₂
                (fun t ht ↦ hvalid t (by
                  simp only [Option.toList_none, List.nil_append, List.mem_append,
                    List.mem_cons] at ht ⊢
                  tauto))
                (by simp) hnd_rec
            simp only [Option.map_none, List.map_cons, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at htime hroots' hval' hag' hve'
            have ht₂_rep' : t₂.Represents
                (mergeRootsCarry none (t₁.slot :: r₁.map LazyTree.slot) (r₂.map LazyTree.slot)
                  nodes).ret.2 none :=
              ht₂.2.1.of_agree fun s hs ↦ hag' s fun hmem ↦ by
                simp only [Option.toList_none, List.nil_append] at hmem
                exact (List.nodup_append.mp hnd_sw).2.2 s hs s hmem rfl
            refine ⟨by simp only [List.length_cons] at htime ⊢; omega,
              t₂ :: ts', by simp [hroots'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hve'⟩
            · rw [ordersStrictInc_cons_iff]
              refine ⟨fun t' ht' ↦ ?_, hinc'⟩
              have hle := hmin' (t₂.order + 1) (fun t ht ↦ by
                simp only [Option.toList_none, List.nil_append, List.mem_append,
                  List.mem_cons] at ht
                rcases ht with (heq | h) | h
                · rw [heq]; omega
                · exact Nat.succ_le_of_lt (lt_trans hgt (ht₁_lt t h))
                · exact Nat.succ_le_of_lt (ht₂_lt t h)) t' ht'
              omega
            · intro t ht
              rcases List.mem_cons.mp ht with heq | ht'
              · rw [heq]; exact ⟨ht₂.1, ht₂_rep', ht₂.2.2⟩
              · exact hval' t ht'
            · refine (List.Perm.append_left t₂.slots hsl').trans ?_
              simpa [List.flatMap_cons] using perm_flatMap LazyTree.slots hperm_sw.symm
            · refine (List.Perm.append_left t₂.vertices hv').trans ?_
              simpa [List.flatMap_cons] using perm_flatMap LazyTree.vertices hperm_sw.symm
            · refine (List.Perm.append_left (t₂.entries 0) he').trans ?_
              simpa [List.flatMap_cons] using perm_flatMap (LazyTree.entries 0) hperm_sw.symm
            · intro m hm t' ht'
              rcases List.mem_cons.mp ht' with heq | ht''
              · rw [heq]; exact hm t₂ (by simp)
              · exact hmin' m (fun t ht ↦ hm t (by
                  simp only [Option.toList_none, List.nil_append, List.mem_append,
                    List.mem_cons] at ht ⊢
                  tauto)) t' ht''
            · intro s hs
              exact hag' s fun hmem ↦ hs (by
                simp only [Option.toList_none, List.nil_append] at hmem ⊢
                exact (perm_flatMap LazyTree.slots hperm_sw.symm).subset (by
                  simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hmem))
          · have heq : t₁.order = t₂.order := by omega
            have hperm : (none.toList ++ (t₁ :: r₁) ++ (t₂ :: r₂)).Perm
                ([t₁, t₂] ++ (r₁ ++ r₂)) := by
              simp only [Option.toList_none, List.nil_append, List.cons_append]
              exact List.Perm.cons t₁ List.perm_middle
            obtain ⟨hlk_t, htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              merge_link_carry_step hperm hvalid hnd heq
                (fun t ht ↦ by
                  rcases List.mem_append.mp ht with h1 | h2
                  · exact Nat.succ_le_of_lt (ht₁_lt t h1)
                  · have := ht₂_lt t h2; omega)
                (fun tlk hslot _ hv_r hc_r hnd_r ↦
                  ih (2 * (r₁.length + r₂.length) + 1)
                    (by simp only [List.length_cons, Option.isSome_none, Bool.false_eq_true,
                        ↓reduceIte] at hk ⊢; omega)
                    (some tlk) r₁ r₂ (link nodes t₁.slot t₂.slot).ret.2 rfl
                    hinc_r₁ hinc_r₂ hv_r hc_r hnd_r)
            refine ⟨by simp only [List.length_cons, hlk_t] at htime ⊢; omega,
              ts', hroots', hinc', hval', hsl', hv', he',
              fun m hm t' ht' ↦ hmin' m (by have := hm t₁ (by simp); omega)
                (fun t ht ↦ hm t (by
                  simp only [Option.toList_none, List.nil_append, List.mem_append,
                    List.mem_cons] at ht ⊢
                  tauto)) t' ht',
              hag', hve'⟩
    | some tc =>
      cases ts₁ with
      | nil =>
        have hnd' : ((tc :: ts₂).flatMap LazyTree.slots).Nodup := by simpa using hnd
        obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
          insertRoot_spec hinc₂ (hvalid tc (by simp))
            (fun t ht ↦ hvalid t (by simp [ht])) hnd'
        simp only [MergeCarryPost, Option.map_some, List.map_nil, mergeRootsCarry,
          List.length_nil, zero_add, Option.isSome_some, ↓reduceIte]
        refine ⟨by omega, ts', hroots', hinc', hval', by simpa using hsl', by simpa using hv',
          by simpa using he',
          fun m hm t' ht' ↦ hmin' m (hm tc (by simp)) (fun t ht ↦ hm t (by simp [ht])) t' ht',
          fun s hs ↦ hag' s (by simpa using hs), hve'⟩
      | cons t₁ r₁ =>
        cases ts₂ with
        | nil =>
          have hnd' : ((tc :: t₁ :: r₁).flatMap LazyTree.slots).Nodup := by simpa using hnd
          obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
            insertRoot_spec hinc₁ (hvalid tc (by simp))
              (fun t ht ↦ hvalid t (by simp [ht])) hnd'
          simp only [List.map_cons] at htime hroots' hval' hag' hve'
          simp only [MergeCarryPost, Option.map_some, List.map_cons, List.map_nil, mergeRootsCarry,
            List.length_nil, add_zero, Option.isSome_some, ↓reduceIte]
          refine ⟨by omega, ts', hroots', hinc', hval', by simpa using hsl', by simpa using hv',
            by simpa using he',
            fun m hm t' ht' ↦ hmin' m (hm tc (by simp)) (fun t ht ↦ hm t (by simp [ht])) t' ht',
            fun s hs ↦ hag' s (by simpa using hs), hve'⟩
        | cons t₂ r₂ =>
          have htc := hvalid tc (by simp)
          have ht₁ := hvalid t₁ (by simp)
          have ht₂ := hvalid t₂ (by simp)
          have hoc : (nodes tc.slot).order = tc.order := by rw [htc.2.1.root_eq]
          have ho₁ : (nodes t₁.slot).order = t₁.order := by rw [ht₁.2.1.root_eq]
          have ho₂ : (nodes t₂.slot).order = t₂.order := by rw [ht₂.2.1.root_eq]
          have hle₁ : tc.order ≤ t₁.order := hcarry_le tc (by simp) t₁ (by simp)
          have hle₂ : tc.order ≤ t₂.order := hcarry_le tc (by simp) t₂ (by simp)
          obtain ⟨ht₁_lt, hinc_r₁⟩ := ordersStrictInc_cons_iff.mp hinc₁
          obtain ⟨ht₂_lt, hinc_r₂⟩ := ordersStrictInc_cons_iff.mp hinc₂
          simp only [MergeCarryPost, Option.map_some, List.map_cons, Option.isSome_some,
            ↓reduceIte]
          unfold mergeRootsCarry
          dsimp only
          simp only [hoc, ho₁, ho₂]
          split_ifs with hboth heqboth hle12
          · have hnd_rec :
                ((none.toList ++ (t₁ :: r₁) ++ (t₂ :: r₂)).flatMap LazyTree.slots).Nodup := by
              simp only [Option.toList_some, List.cons_append, List.nil_append,
                List.flatMap_cons] at hnd
              simpa using (List.nodup_append.mp hnd).2.1
            obtain ⟨htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              ih (2 * ((t₁ :: r₁).length + (t₂ :: r₂).length))
                (by simp only [List.length_cons, Option.isSome_some, ↓reduceIte] at hk ⊢; omega)
                none (t₁ :: r₁) (t₂ :: r₂) nodes rfl hinc₁ hinc₂
                (fun t ht ↦ hvalid t (by
                  simp only [Option.toList_none, Option.toList_some, List.nil_append,
                    List.cons_append, List.mem_cons, List.mem_append] at ht ⊢
                  tauto))
                (by simp) hnd_rec
            simp only [Option.map_none, List.map_cons, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at htime hroots' hval' hag' hve'
            have htc_rep' : tc.Represents
                (mergeRootsCarry none (t₁.slot :: r₁.map LazyTree.slot)
                  (t₂.slot :: r₂.map LazyTree.slot) nodes).ret.2 none :=
              htc.2.1.of_agree fun s hs ↦ hag' s fun hmem ↦ by
                simp only [Option.toList_some, List.cons_append, List.nil_append,
                  List.flatMap_cons] at hnd
                simp only [Option.toList_none, List.nil_append] at hmem
                exact (List.nodup_append.mp hnd).2.2 s hs s hmem rfl
            refine ⟨by dsimp only; omega, tc :: ts', by simp [hroots'], ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, hve'⟩
            · rw [ordersStrictInc_cons_iff]
              refine ⟨fun t' ht' ↦ ?_, hinc'⟩
              have hle := hmin' (tc.order + 1) (fun t ht ↦ by
                simp only [Option.toList_none, List.nil_append, List.mem_append,
                  List.mem_cons] at ht
                rcases ht with (heq | h) | (heq | h)
                · rw [heq]; omega
                · exact Nat.succ_le_of_lt (lt_trans hboth.1 (ht₁_lt t h))
                · rw [heq]; omega
                · exact Nat.succ_le_of_lt (lt_trans hboth.2 (ht₂_lt t h))) t' ht'
              omega
            · intro t ht
              rcases List.mem_cons.mp ht with heq | ht'
              · rw [heq]; exact ⟨htc.1, htc_rep', htc.2.2⟩
              · exact hval' t ht'
            · simpa using List.Perm.append_left tc.slots hsl'
            · simpa using List.Perm.append_left tc.vertices hv'
            · simpa using List.Perm.append_left (tc.entries 0) he'
            · intro m hm t' ht'
              rcases List.mem_cons.mp ht' with heq | ht''
              · rw [heq]; exact hm tc (by simp)
              · exact hmin' m (fun t ht ↦ hm t (by
                  simp only [Option.toList_none, Option.toList_some, List.nil_append,
                    List.cons_append, List.mem_cons, List.mem_append] at ht ⊢
                  tauto)) t' ht''
            · intro s hs
              exact hag' s fun hmem ↦ hs (by
                simp only [Option.toList_some, Option.toList_none, List.nil_append,
                  List.cons_append, List.flatMap_cons, List.mem_append] at hmem ⊢
                exact Or.inr hmem)
          · have heq12 : t₁.order = t₂.order := by omega
            have hnd_split :
                (tc.slots ++ ((t₁ :: r₁) ++ (t₂ :: r₂)).flatMap LazyTree.slots).Nodup := by
              simpa [List.flatMap_cons] using hnd
            have hperm_sub : ((t₁ :: r₁) ++ (t₂ :: r₂)).Perm ([t₁, t₂] ++ (r₁ ++ r₂)) :=
              List.Perm.cons t₁ List.perm_middle
            obtain ⟨hlk_t, htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              merge_link_carry_step hperm_sub
                (fun t ht ↦ hvalid t (by
                  simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ht ⊢
                  tauto))
                (List.nodup_append.mp hnd_split).2.1 heq12
                (fun t ht ↦ by
                  rcases List.mem_append.mp ht with h1 | h2
                  · exact Nat.succ_le_of_lt (ht₁_lt t h1)
                  · have := ht₂_lt t h2; omega)
                (fun tlk hslot _ hv_r hc_r hnd_r ↦
                  ih (2 * (r₁.length + r₂.length) + 1)
                    (by simp only [List.length_cons, Option.isSome_some, ↓reduceIte] at hk ⊢; omega)
                    (some tlk) r₁ r₂ (link nodes t₁.slot t₂.slot).ret.2 rfl
                    hinc_r₁ hinc_r₂ hv_r hc_r hnd_r)
            have htc_rep' : tc.Represents
                (mergeRootsCarry (some (link nodes t₁.slot t₂.slot).ret.1)
                  (r₁.map LazyTree.slot) (r₂.map LazyTree.slot)
                  (link nodes t₁.slot t₂.slot).ret.2).ret.2 none :=
              htc.2.1.of_agree fun s hs ↦ hag' s fun hmem ↦
                (List.nodup_append.mp hnd_split).2.2 s hs s hmem rfl
            refine ⟨by simp only [List.length_cons, hlk_t] at htime ⊢; omega,
              tc :: ts', by simp [hroots'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hve'⟩
            · rw [ordersStrictInc_cons_iff]
              refine ⟨fun t' ht' ↦ ?_, hinc'⟩
              have hle := hmin' (tc.order + 1) (by omega) (fun t ht ↦ by
                rcases List.mem_append.mp ht with h | h
                · have := ht₁_lt t h; omega
                · have := ht₂_lt t h; omega) t' ht'
              omega
            · intro t ht
              rcases List.mem_cons.mp ht with heq | ht'
              · rw [heq]; exact ⟨htc.1, htc_rep', htc.2.2⟩
              · exact hval' t ht'
            · simpa using List.Perm.append_left tc.slots hsl'
            · simpa using List.Perm.append_left tc.vertices hv'
            · simpa using List.Perm.append_left (tc.entries 0) he'
            · intro m hm t' ht'
              rcases List.mem_cons.mp ht' with heq | ht''
              · rw [heq]; exact hm tc (by simp)
              · exact hmin' m (by have := hm t₁ (by simp); omega) (fun t ht ↦ hm t (by
                  simp only [Option.toList_some, List.mem_append, List.mem_cons] at ht ⊢
                  tauto)) t' ht''
            · intro s hs
              exact hag' s fun hmem ↦ hs (by
                simp only [Option.toList_some, List.cons_append, List.nil_append,
                  List.flatMap_cons, List.mem_append] at hmem ⊢
                exact Or.inr hmem)
          · have heq_c1 : tc.order = t₁.order := by omega
            have hperm : ((some tc).toList ++ (t₁ :: r₁) ++ (t₂ :: r₂)).Perm
                ([tc, t₁] ++ (r₁ ++ (t₂ :: r₂))) := by
              simp
            obtain ⟨hlk_t, htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              merge_link_carry_step hperm hvalid hnd heq_c1
                (fun t ht ↦ by
                  rcases List.mem_append.mp ht with h1 | h2
                  · have := ht₁_lt t h1; omega
                  · rcases List.mem_cons.mp h2 with heq | h2'
                    · rw [heq]; omega
                    · have := ht₂_lt t h2'; omega)
                (fun tlk hslot _ hv_r hc_r hnd_r ↦
                  ih (2 * (r₁.length + (t₂ :: r₂).length) + 1)
                    (by simp only [List.length_cons, Option.isSome_some, ↓reduceIte] at hk ⊢; omega)
                    (some tlk) r₁ (t₂ :: r₂) (link nodes tc.slot t₁.slot).ret.2 rfl
                    hinc_r₁ hinc₂ hv_r hc_r hnd_r)
            simp only [List.map_cons] at hroots' hval' hag' hve' htime
            refine ⟨by simp only [List.length_cons, hlk_t] at htime ⊢; omega,
              ts', hroots', hinc', hval', hsl', hv', he',
              fun m hm t' ht' ↦ hmin' m (by have := hm tc (by simp); omega)
                (fun t ht ↦ hm t (by
                  simp only [Option.toList_some, List.mem_append, List.mem_cons] at ht ⊢
                  tauto)) t' ht',
              hag', hve'⟩
          · have heq_c2 : tc.order = t₂.order := by omega
            have hperm : ((some tc).toList ++ (t₁ :: r₁) ++ (t₂ :: r₂)).Perm
                ([tc, t₂] ++ ((t₁ :: r₁) ++ r₂)) := by
              simp only [Option.toList_some, List.cons_append, List.nil_append]
              exact List.Perm.cons tc (by
                simpa [List.cons_append] using
                  (List.perm_middle (l₁ := t₁ :: r₁) (a := t₂) (l₂ := r₂)))
            obtain ⟨hlk_t, htime, ts', hroots', hinc', hval', hsl', hv', he', hmin', hag', hve'⟩ :=
              merge_link_carry_step hperm hvalid hnd heq_c2
                (fun t ht ↦ by
                  rcases List.mem_append.mp ht with h1 | h2
                  · rcases List.mem_cons.mp h1 with heq | h1'
                    · rw [heq]; omega
                    · have := ht₁_lt t h1'; omega
                  · have := ht₂_lt t h2; omega)
                (fun tlk hslot _ hv_r hc_r hnd_r ↦
                  ih (2 * ((t₁ :: r₁).length + r₂.length) + 1)
                    (by simp only [List.length_cons, Option.isSome_some, ↓reduceIte] at hk ⊢; omega)
                    (some tlk) (t₁ :: r₁) r₂ (link nodes tc.slot t₂.slot).ret.2 rfl
                    hinc₁ hinc_r₂ hv_r hc_r hnd_r)
            simp only [List.map_cons] at hroots' hval' hag' hve' htime
            refine ⟨by simp only [List.length_cons, hlk_t] at htime ⊢; omega,
              ts', hroots', hinc', hval', hsl', hv', he',
              fun m hm t' ht' ↦ hmin' m (by have := hm tc (by simp); omega)
                (fun t ht ↦ hm t (by
                  simp only [Option.toList_some, List.mem_append, List.mem_cons] at ht ⊢
                  tauto)) t' ht',
              hag', hve'⟩

/-- Public specification of `mergeRoots`: exact binomial merge of two valid disjoint root lists
in `≤ 2 * (ts₁.length + ts₂.length) + 1` steps. -/
theorem mergeRoots_spec {nodes : ℕ → Node n K}
    {ts₁ ts₂ : List (LazyTree n K)}
    (hinc₁ : OrdersStrictInc ts₁) (hinc₂ : OrdersStrictInc ts₂)
    (hvalid : ∀ t ∈ ts₁ ++ ts₂, t.IsBinomial ∧ t.Represents nodes none ∧ t.IsMinHeap 0)
    (hnd : ((ts₁ ++ ts₂).flatMap LazyTree.slots).Nodup) :
    let res := mergeRoots (ts₁.map LazyTree.slot) (ts₂.map LazyTree.slot) nodes
    res.time ≤ 2 * (ts₁.length + ts₂.length) + 1 ∧
      ∃ ts' : List (LazyTree n K),
        res.ret.1 = ts'.map LazyTree.slot ∧
        OrdersStrictInc ts' ∧
        (∀ t ∈ ts', t.IsBinomial ∧ t.Represents res.ret.2 none ∧ t.IsMinHeap 0) ∧
        (ts'.flatMap LazyTree.slots).Perm ((ts₁ ++ ts₂).flatMap LazyTree.slots) ∧
        (ts'.flatMap LazyTree.vertices).Perm ((ts₁ ++ ts₂).flatMap LazyTree.vertices) ∧
        (ts'.flatMap (LazyTree.entries 0)).Perm ((ts₁ ++ ts₂).flatMap (LazyTree.entries 0)) ∧
        (∀ s ∉ (ts₁ ++ ts₂).flatMap LazyTree.slots, res.ret.2 s = nodes s) ∧
        (∀ s, (res.ret.2 s).vertex = (nodes s).vertex) := by
  obtain ⟨ht, ts', hr, hi, hv, hsl, hv', he, _, hag, hve⟩ :=
    mergeRootsCarry_spec (2 * (ts₁.length + ts₂.length)) none ts₁ ts₂ nodes rfl
      hinc₁ hinc₂ (by simpa using hvalid) (by simp) (by simpa using hnd)
  exact ⟨by simpa [mergeRoots] using ht, ts', hr, hi, hv, by simpa using hsl, by simpa using hv',
    by simpa using he, fun s hs ↦ hag s (by simpa using hs), hve⟩

/-! ### `recomputeMinRoot` (`O(log n)`) -/

/-- Scan a root list to compute the cached minimum root slot (`O(log n)`). -/
def recomputeMinRoot (nodes : ℕ → Node n K) : List ℕ → TimeM ℕ (Option ℕ)
  | [] => ⟨none, 1⟩
  | [r] => ⟨some r, 1⟩
  | r :: r' :: rs =>
      let bestRes := recomputeMinRoot nodes (r' :: rs)
      match bestRes.ret with
      | none => ⟨some r, 1 + bestRes.time⟩
      | some best =>
          let nr := nodes r
          let nb := nodes best
          if nr.rawKey + nr.tag ≤ nb.rawKey + nb.tag then
            ⟨some r, 1 + bestRes.time⟩
          else
            ⟨some best, 1 + bestRes.time⟩

/-- Exact specification of `recomputeMinRoot` (`≤ ts.length + 1` steps). -/
theorem recomputeMinRoot_spec {nodes : ℕ → Node n K} {ts : List (LazyTree n K)}
    (hrep : ∀ t ∈ ts, t.Represents nodes none) :
    let res := recomputeMinRoot nodes (ts.map LazyTree.slot)
    res.time ≤ ts.length + 1 ∧
      match res.ret with
      | none => ts = []
      | some mr =>
          ∃ t ∈ ts, t.slot = mr ∧ ∀ t' ∈ ts, t.rootEffKey 0 ≤ t'.rootEffKey 0 := by
  induction ts with
  | nil =>
    exact ⟨le_rfl, rfl⟩
  | cons t₀ ts ih =>
    cases ts with
    | nil =>
      refine ⟨by simp [recomputeMinRoot], t₀, List.mem_cons_self, rfl, ?_⟩
      intro t' ht'
      rw [List.mem_singleton.mp ht']
    | cons t₁ rs =>
      obtain ⟨htime, hspec⟩ := ih (fun t ht ↦ hrep t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons] at htime hspec ⊢
      unfold recomputeMinRoot
      cases hret : (recomputeMinRoot nodes (t₁.slot :: rs.map LazyTree.slot)).ret with
      | none =>
        rw [hret] at hspec
        cases hspec
      | some best =>
        rw [hret] at hspec
        obtain ⟨tb, htb_mem, htb_slot, htb_min⟩ := hspec
        have hn₀ := (hrep t₀ List.mem_cons_self).root_eq
        have hnb := (hrep tb (List.mem_cons_of_mem _ htb_mem)).root_eq
        rw [htb_slot] at hnb
        dsimp only
        rw [hret]
        dsimp only
        split_ifs with hle
        · refine ⟨by simp only [List.length_cons] at htime ⊢; omega, t₀,
            List.mem_cons_self, rfl, fun t' ht' ↦ ?_⟩
          rcases List.mem_cons.mp ht' with heq | ht''
          · rw [heq]
          · have hle' : t₀.rootEffKey 0 ≤ tb.rootEffKey 0 := by
              rw [LazyTree.rootEffKey_zero, LazyTree.rootEffKey_zero]
              simpa [hn₀, hnb] using hle
            exact le_trans hle' (htb_min t' ht'')
        · refine ⟨by simp only [List.length_cons] at htime ⊢; omega, tb,
            List.mem_cons_of_mem _ htb_mem, htb_slot, fun t' ht' ↦ ?_⟩
          rcases List.mem_cons.mp ht' with heq | ht''
          · rw [heq, LazyTree.rootEffKey_zero, LazyTree.rootEffKey_zero]
            exact le_of_not_ge (by simpa [hn₀, hnb] using hle)
          · exact htb_min t' ht''

end Papers.arxiv_2503_11526.BinomialHeap
