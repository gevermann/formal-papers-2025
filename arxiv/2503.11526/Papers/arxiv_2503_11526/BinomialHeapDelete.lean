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

public import Papers.arxiv_2503_11526.BinomialHeapBubble
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Binomial Heap Forest with Lazy Tags: `deleteVertex` and `MaxHeapForest`

This module completes Table 1 (`table:operation`, `main.tex:342-359`) and Appendix A
(`app:lazy_tag`, `main.tex:682-705`) on top of `BinomialHeapBubble`:

* `detachChildren`: pushes the deleted root's lazy tag onto its direct children and reverses them
  into strictly increasing binomial order (`O(log n)`).
* `removeRoot`: removes the deleted tree's root slot from the heap's root list (`O(log n)`).
* `deleteVertex`: full Table 1 `delete(H, u)` in `≤ 8 * (Nat.log 2 n + 1) + 7` steps.
* `MaxHeapForest`: negation wrapper implementing Table 1 max-heap operations (`findMax`,
  `keyValue`, `addAll`, `meld`, `insert`, `deleteVertex`) for the weight heap `W`.

## Main definitions

* `Papers.arxiv_2503_11526.BinomialHeap.detachChildren`
* `Papers.arxiv_2503_11526.BinomialHeap.removeRoot`
* `Papers.arxiv_2503_11526.BinomialHeap.deleteVertex`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest`

## Main results

* `Papers.arxiv_2503_11526.BinomialHeap.deleteVertex_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.findMax_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.keyValue_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.addAll_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.meld_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.insert_spec`
* `Papers.arxiv_2503_11526.BinomialHeap.MaxHeapForest.deleteVertex_spec`
-/

public section

namespace Papers.arxiv_2503_11526.BinomialHeap

open Cslib.Algorithms.Lean

universe u

variable {n : ℕ} {K : Type u} [AddCommGroup K] [LinearOrder K]

/-! ### `detachChildren`, `removeRoot`, and `deleteVertex` -/

/-- Push the deleted root's lazy tag `rTag` onto each direct child, detach their parent pointers,
and reverse the child list into strictly increasing binomial order (`cs.length + 1` steps). -/
def detachChildren (rTag : K) : List ℕ → List ℕ → (ℕ → Node n K) →
    TimeM ℕ (List ℕ × (ℕ → Node n K))
  | [], acc, nodes => ⟨(acc, nodes), 1⟩
  | c :: cs, acc, nodes =>
      let nc := nodes c
      let nodes' := updateNode nodes c { nc with parent := none, tag := nc.tag + rTag }
      let res := detachChildren rTag cs (c :: acc) nodes'
      ⟨res.ret, 1 + res.time⟩

/-- Remove the first occurrence of root slot `r` from a root list (`≤ rs.length + 1` steps). -/
def removeRoot (r : ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | [] => ⟨[], 1⟩
  | x :: xs =>
      if x = r then ⟨xs, 1⟩
      else
        let res := removeRoot r xs
        ⟨x :: res.ret, 1 + res.time⟩

/-- **Table 1 `delete(H, u)`** (`O(log n)`): locates `u`, bubbles it up to its binomial-tree root
via Appendix A `swapWithParent`, detaches and tag-pushes its children, merges them back with the
remaining roots, and refreshes `minRoot`. -/
def deleteVertex (f : HeapForest n K) (h : Fin n) (u : Fin n) : TimeM ℕ (HeapForest n K) :=
  match f.loc u with
  | none => ⟨f, 1⟩
  | some s =>
      let bub := bubbleUp (Nat.log 2 n) s f.nodes f.loc
      let r₀ := bub.ret.1
      let nodes₁ := bub.ret.2.1
      let loc₁ := bub.ret.2.2
      let nr := nodes₁ r₀
      let rem := removeRoot r₀ (f.heaps h).roots
      let det := detachChildren nr.tag nr.children [] nodes₁
      let mrg := mergeRoots rem.ret det.ret.1 det.ret.2
      let minRes := recomputeMinRoot mrg.ret.2 mrg.ret.1
      let loc₂ := updateLoc loc₁ u none
      let heaps' := updateHeap f.heaps h ⟨mrg.ret.1, minRes.ret⟩
      ⟨{ f with nodes := mrg.ret.2, loc := loc₂, heaps := heaps' },
        1 + bub.time + rem.time + det.time + mrg.time + minRes.time⟩

private theorem perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem disjoint_of_nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (h : (l.flatMap f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    List.Disjoint (f a) (f b) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact fun s hsa hsb ↦ h.2.2 s hsa s (List.mem_flatMap.mpr ⟨b, hb', hsb⟩) rfl
    · exact fun s hsa hsb ↦ h.2.2 s hsb s (List.mem_flatMap.mpr ⟨a, ha', hsa⟩) rfl
    · exact ih h.2.1 ha' hb'

private theorem detachChildren_spec (rTag : K) (rSlot : ℕ)
    (cs acc : List (LazyTree n K)) (nodes : ℕ → Node n K)
    (hrep_cs : ∀ c ∈ cs, c.IsBinomial ∧ c.Represents nodes (some rSlot) ∧ c.IsMinHeap (rTag + 0))
    (hrep_acc : ∀ a ∈ acc, a.IsBinomial ∧ a.Represents nodes none ∧ a.IsMinHeap 0)
    (hnd : ((cs ++ acc).flatMap LazyTree.slots).Nodup) :
    let res := detachChildren rTag (cs.map LazyTree.slot) (acc.map LazyTree.slot) nodes
    let out := (cs.map (LazyTree.shiftTag rTag)).reverse ++ acc
    res.time = cs.length + 1 ∧
      res.ret.1 = out.map LazyTree.slot ∧
      (∀ t ∈ out, t.IsBinomial ∧ t.Represents res.ret.2 none ∧ t.IsMinHeap 0) ∧
      (out.flatMap LazyTree.slots).Perm ((cs ++ acc).flatMap LazyTree.slots) ∧
      (out.flatMap LazyTree.vertices).Perm ((cs ++ acc).flatMap LazyTree.vertices) ∧
      (out.flatMap (LazyTree.entries 0)).Perm
        (cs.flatMap (LazyTree.entries (rTag + 0)) ++ acc.flatMap (LazyTree.entries 0)) ∧
      (∀ s ∉ cs.flatMap LazyTree.slots, res.ret.2 s = nodes s) ∧
      (∀ s, (res.ret.2 s).vertex = (nodes s).vertex) := by
  induction cs generalizing acc nodes with
  | nil =>
    refine ⟨rfl, rfl, hrep_acc, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _,
      fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | cons c cs ih =>
    obtain ⟨hc_bin, hc_rep, hc_mh⟩ := hrep_cs c List.mem_cons_self
    have hnd_split : (c.slots ++ (cs ++ acc).flatMap LazyTree.slots).Nodup := by
      simpa [List.flatMap_cons] using hnd
    have hnd_c := (List.nodup_append.mp hnd_split).1
    let nc := nodes c.slot
    let nodes₁ := updateNode nodes c.slot { nc with parent := none, tag := nc.tag + rTag }
    have hc'_valid : (c.shiftTag rTag).IsBinomial ∧ (c.shiftTag rTag).Represents nodes₁ none ∧
        (c.shiftTag rTag).IsMinHeap 0 := by
      refine ⟨hc_bin.shiftTag rTag, ?_, ?_⟩
      · cases c with
        | mk sc vc rkc tgc oc csc =>
          rw [LazyTree.shiftTag_mk, LazyTree.represents_mk_iff]
          obtain ⟨hnc, hccr⟩ := LazyTree.represents_mk_iff.mp hc_rep
          rw [LazyTree.slots_mk, List.nodup_cons] at hnd_c
          refine ⟨?_, fun d hd ↦ (hccr d hd).of_agree fun s hs ↦ ?_⟩
          · dsimp only [nodes₁, nc]
            simp only [LazyTree.slot_mk]
            rw [updateNode_self, hnc]
          · dsimp only [nodes₁, nc]
            simp only [LazyTree.slot_mk]
            refine updateNode_ne _ (fun h ↦ ?_) _
            exact hnd_c.1 (List.mem_flatten.mpr ⟨d.slots, List.mem_map_of_mem hd, h ▸ hs⟩)
      · cases c with
        | mk sc vc rkc tgc oc csc =>
          rw [LazyTree.shiftTag_mk, LazyTree.isMinHeap_mk_iff]
          rw [LazyTree.isMinHeap_mk_iff] at hc_mh
          have hacc : tgc + rTag + 0 = tgc + (rTag + 0) := by abel
          simpa only [hacc] using hc_mh
    have hrep_cs₁ : ∀ c' ∈ cs,
        c'.IsBinomial ∧ c'.Represents nodes₁ (some rSlot) ∧ c'.IsMinHeap (rTag + 0) := by
      intro c' hc'
      obtain ⟨hb, hr, hm⟩ := hrep_cs c' (List.mem_cons_of_mem _ hc')
      refine ⟨hb, hr.of_agree fun s hs ↦ updateNode_ne _ (fun h ↦ ?_) _, hm⟩
      exact (List.nodup_append.mp hnd_split).2.2 c.slot c.slot_mem_slots s
        (List.mem_flatMap.mpr ⟨c', List.mem_append_left _ hc', hs⟩) h.symm
    have hrep_acc₁ : ∀ a ∈ c.shiftTag rTag :: acc,
        a.IsBinomial ∧ a.Represents nodes₁ none ∧ a.IsMinHeap 0 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hc'_valid
      · obtain ⟨hb, hr, hm⟩ := hrep_acc a ha'
        refine ⟨hb, hr.of_agree fun s hs ↦ updateNode_ne _ (fun h ↦ ?_) _, hm⟩
        exact (List.nodup_append.mp hnd_split).2.2 c.slot c.slot_mem_slots s
          (List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha', hs⟩) h.symm
    have hnd₁ : ((cs ++ (c.shiftTag rTag :: acc)).flatMap LazyTree.slots).Nodup := by
      have hp : (cs ++ (c.shiftTag rTag :: acc)).Perm (c.shiftTag rTag :: (cs ++ acc)) :=
        List.perm_middle
      have hp2 := perm_flatMap LazyTree.slots hp
      rw [List.flatMap_cons, LazyTree.slots_shiftTag] at hp2
      exact hp2.nodup_iff.mpr hnd_split
    obtain ⟨htime, hroots, hval, hsl, hv, he, hag, hve⟩ :=
      ih (c.shiftTag rTag :: acc) nodes₁ hrep_cs₁ hrep_acc₁ hnd₁
    have hout_eq : (((c :: cs).map (LazyTree.shiftTag rTag)).reverse ++ acc) =
        (cs.map (LazyTree.shiftTag rTag)).reverse ++ (c.shiftTag rTag :: acc) := by
      simp [List.append_assoc]
    have hcs_ent : (c.shiftTag rTag).entries 0 = c.entries (rTag + 0) := by
      rw [show rTag + 0 = 0 + rTag by abel, LazyTree.entries_add_acc, LazyTree.entries_shiftTag]
    have hslot_c : (c.shiftTag rTag).slot = c.slot := LazyTree.slot_shiftTag rTag c
    have hstep : detachChildren rTag ((c :: cs).map LazyTree.slot) (acc.map LazyTree.slot) nodes =
        let res := detachChildren rTag (cs.map LazyTree.slot)
          ((c.shiftTag rTag :: acc).map LazyTree.slot) nodes₁
        ⟨res.ret, 1 + res.time⟩ := by
      simp [detachChildren, hslot_c, nodes₁, nc]
    dsimp only
    rw [hout_eq, hstep]
    dsimp only
    refine ⟨by rw [htime, List.length_cons]; omega, hroots, hval, ?_, ?_, ?_, ?_, ?_⟩
    · refine hsl.trans ?_
      have hp : (cs ++ (c.shiftTag rTag :: acc)).Perm (c.shiftTag rTag :: (cs ++ acc)) :=
        List.perm_middle
      have hp2 := perm_flatMap LazyTree.slots hp
      simpa [List.flatMap_cons, LazyTree.slots_shiftTag] using hp2
    · refine hv.trans ?_
      have hp : (cs ++ (c.shiftTag rTag :: acc)).Perm (c.shiftTag rTag :: (cs ++ acc)) :=
        List.perm_middle
      have hp2 := perm_flatMap LazyTree.vertices hp
      simpa [List.flatMap_cons, LazyTree.vertices_shiftTag] using hp2
    · refine he.trans ?_
      simp only [List.flatMap_cons, hcs_ent]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · intro s hs
      simp only [List.flatMap_cons, List.mem_append, not_or] at hs
      rw [hag s hs.2]
      have hne : s ≠ c.slot := fun h ↦ hs.1 (h ▸ c.slot_mem_slots)
      exact updateNode_ne _ hne _
    · intro s
      rw [hve s]
      dsimp only [nodes₁, nc]
      by_cases hs : s = c.slot
      · subst hs; simp
      · rw [updateNode_ne _ hs]

omit [LinearOrder K] in
private theorem ordersStrictInc_reverse_children {t : LazyTree n K} (hbin : t.IsBinomial) (Δ : K) :
    OrdersStrictInc ((t.children.map (LazyTree.shiftTag Δ)).reverse) := by
  cases t with
  | mk s v rk tg o cs =>
    obtain ⟨hords, _⟩ := LazyTree.isBinomial_mk_iff.mp hbin
    rw [ordersStrictInc_iff]
    have hmap : (((cs.map (LazyTree.shiftTag Δ)).reverse).map LazyTree.order) =
        (cs.map LazyTree.order).reverse := by
      rw [List.map_reverse, List.map_map]
      congr 1
      exact List.map_congr_left fun c _ ↦ LazyTree.order_shiftTag Δ c
    simp only [LazyTree.children_mk]
    rw [hmap, hords]
    exact LazyTree.expectedChildOrders_reverse_pairwise o

omit [AddCommGroup K] [LinearOrder K] in
private theorem removeRoot_spec {ts : List (LazyTree n K)} {t₀ : LazyTree n K}
    (hinc : OrdersStrictInc ts) (hnd : (ts.map LazyTree.slot).Nodup) (hmem : t₀ ∈ ts) :
    let res := removeRoot t₀.slot (ts.map LazyTree.slot)
    res.time ≤ ts.length + 1 ∧
      ∃ rest : List (LazyTree n K),
        res.ret = rest.map LazyTree.slot ∧
        OrdersStrictInc rest ∧
        ts.Perm (t₀ :: rest) := by
  induction ts with
  | nil => cases hmem
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ht_lt, hinc_ts⟩ := ordersStrictInc_cons_iff.mp hinc
    dsimp only
    simp only [List.map_cons, removeRoot]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [↓reduceIte]
      exact ⟨by simp, ts, rfl, hinc_ts, List.Perm.refl _⟩
    · have hne : t.slot ≠ t₀.slot := fun heq ↦ hnd.1 (heq ▸ List.mem_map_of_mem hmem')
      simp only [hne, ↓reduceIte]
      obtain ⟨htime, rest, hret, hinc_r, hperm⟩ := ih hinc_ts hnd.2 hmem'
      refine ⟨by simp only [List.length_cons]; omega, t :: rest, by simp [hret], ?_,
        (List.Perm.cons t hperm).trans (List.Perm.swap t₀ t rest)⟩
      rw [ordersStrictInc_cons_iff]
      refine ⟨fun t' ht' ↦ ht_lt t' (hperm.symm.subset (List.mem_cons_of_mem _ ht')), hinc_r⟩

private theorem finRange_flatMap_perm_replace {α : Type*} {n : ℕ}
    (g : Fin n → List α) (h : Fin n) {l' : List α} :
    let g' : Fin n → List α := fun h' ↦ if h' = h then l' else g h'
    ((List.finRange n).flatMap g').Perm (l' ++ ((List.finRange n).erase h).flatMap g) ∧
    ((List.finRange n).flatMap g).Perm (g h ++ ((List.finRange n).erase h).flatMap g) := by
  intro g'
  have hmem : h ∈ List.finRange n := List.mem_finRange h
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hperm_idx : (List.finRange n).Perm (h :: (List.finRange n).erase h) :=
    List.perm_cons_erase hmem
  have hnot_in : ∀ h' ∈ (List.finRange n).erase h, h' ≠ h := by
    intro h' hh' heq
    have hnd' := hperm_idx.nodup_iff.mp hnd
    rw [List.nodup_cons] at hnd'
    exact hnd'.1 (heq ▸ hh')
  have hagree : ((List.finRange n).erase h).flatMap g' =
      ((List.finRange n).erase h).flatMap g :=
    List.flatMap_congr fun h' hh' ↦ by simp [g', hnot_in h' hh']
  exact ⟨by simpa [g', hagree] using perm_flatMap g' hperm_idx,
    by simpa using perm_flatMap g hperm_idx⟩

/-- Exact correctness and `O(log n)` worst-case time bound (`≤ 8 * (Nat.log 2 n + 1) + 7`) for
Appendix A `deleteVertex`. -/
theorem deleteVertex_spec {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) {h u : Fin n} {k₀ : K} (hmu : m h u = some k₀) :
    IsValidForest (deleteVertex f h u).ret
        (fun h' u' ↦ if h' = h ∧ u' = u then none else m h' u') ∧
      (deleteVertex f h u).time ≤ 8 * (Nat.log 2 n + 1) + 7 := by
  obtain ⟨trees, hvf, hm⟩ := isValidForest_iff.mp hv
  have hvh := hvf.validHeap h
  obtain ⟨t₀, ht₀_mem, hu_ent⟩ := hvf.heapMap_eq_some_iff.mp ((hm h u).trans hmu)
  obtain ⟨ht₀_bin, ht₀_rep, ht₀_mh⟩ := hvh.trees_valid t₀ ht₀_mem
  have hu_v : u ∈ t₀.vertices := by
    rw [← LazyTree.map_fst_entries 0 t₀]
    exact List.mem_map.mpr ⟨(u, k₀), hu_ent, rfl⟩
  obtain ⟨s, hs_in, hvu⟩ := ht₀_rep.exists_slot_of_mem_vertices hu_v
  have hloc_u : f.loc u = some s := (hvf.loc_iff u s).mpr ⟨h, t₀, ht₀_mem, hs_in, hvu⟩
  obtain ⟨d, hd⟩ := LazyTree.mem_slots_iff_exists_slotDepth.mp hs_in
  have hd_le : d ≤ Nat.log 2 n :=
    le_trans (LazyTree.slotDepth_le_order ht₀_bin hd) (hvf.order_le_log ht₀_mem)
  have hflat_s : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.slots).Nodup :=
    by simpa [List.flatMap_assoc] using hvf.nodup_slots
  have hflat_v : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.vertices).Nodup :=
    by simpa [List.flatMap_assoc] using hvf.nodup_vertices
  have hnd_h_s : ((trees h).flatMap LazyTree.slots).Nodup :=
    (List.nodup_flatMap.mp hflat_s).1 h (List.mem_finRange h)
  have hnd_h_v : ((trees h).flatMap LazyTree.vertices).Nodup :=
    (List.nodup_flatMap.mp hflat_v).1 h (List.mem_finRange h)
  have hnd_t₀_s : t₀.slots.Nodup := (List.nodup_flatMap.mp hnd_h_s).1 t₀ ht₀_mem
  have hnd_t₀_v : t₀.vertices.Nodup := (List.nodup_flatMap.mp hnd_h_v).1 t₀ ht₀_mem
  have hloc_t₀ : ∀ w s', w ∈ t₀.vertices →
      (f.loc w = some s' ↔ s' ∈ t₀.slots ∧ (f.nodes s').vertex = w) := by
    intro w s' hw
    rw [hvf.loc_iff w s']
    constructor
    · rintro ⟨h', t', ht', hs'_in, hvw⟩
      by_cases hh' : h' = h
      · subst hh'
        by_cases ht'eq : t' = t₀
        · subst ht'eq; exact ⟨hs'_in, hvw⟩
        · exfalso
          have hw' := ((hvf.validHeap h').trees_valid t' ht').2.1.vertex_mem_of_mem_slots hs'_in
          rw [hvw] at hw'
          exact disjoint_of_nodup_flatMap hnd_h_v ht' ht₀_mem ht'eq hw' hw
      · exfalso
        have hw' := ((hvf.validHeap h').trees_valid t' ht').2.1.vertex_mem_of_mem_slots hs'_in
        rw [hvw] at hw'
        exact disjoint_of_nodup_flatMap hflat_v (List.mem_finRange h') (List.mem_finRange h) hh'
          (List.mem_flatMap.mpr ⟨t', ht', hw'⟩) (List.mem_flatMap.mpr ⟨t₀, ht₀_mem, hw⟩)
    · rintro ⟨hs'_in, hvw⟩
      exact ⟨h, t₀, ht₀_mem, hs'_in, hvw⟩
  obtain ⟨hbub_time, hbub_root, t₁, ht₁_slot, ht₁_v, ht₁_tag, ht₁_ord, ht₁_sl, ht₁_bin, ht₁_rep,
      ht₁_he, ht₁_vp, ht₁_ent, hbub_ag, hbub_loc_o, hbub_loc_in⟩ :=
    bubbleUp_spec ht₀_bin ht₀_rep hnd_t₀_s hnd_t₀_v (heapExcept_of_isMinHeap ht₀_mh)
      hloc_t₀ hd (Nat.log 2 n) hd_le
  set bub := bubbleUp (Nat.log 2 n) s f.nodes f.loc
  rw [hvu] at ht₁_v ht₁_ent
  have hroots_nd : ((trees h).map LazyTree.slot).Nodup := by
    have hsub : ((trees h).map LazyTree.slot).Sublist ((trees h).flatMap LazyTree.slots) := by
      clear hnd_h_s hnd_h_v hnd_t₀_s hnd_t₀_v hloc_t₀ hvh hvf hm hflat_s hflat_v ht₀_mem
      induction trees h with
      | nil => simp
      | cons t ts ih =>
        cases t
        simp only [List.map_cons, List.flatMap_cons, LazyTree.slot_mk, LazyTree.slots_mk,
          List.cons_append]
        exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))
    exact hnd_h_s.sublist hsub
  obtain ⟨hrem_time, rest, hrem_ret, hrem_inc, hrem_perm⟩ :=
    removeRoot_spec hvh.strictInc hroots_nd ht₀_mem
  set rem := removeRoot t₀.slot ((trees h).map LazyTree.slot)
  have hrem_eq : removeRoot bub.ret.1 (f.heaps h).roots = rem := by
    rw [hbub_root, hvh.roots_eq]
  cases ht₁_eq : t₁ with
  | mk r₁ v₁ rk₁ tg₁ o₁ cs₁ =>
    rw [ht₁_eq] at ht₁_slot ht₁_v ht₁_tag ht₁_ord ht₁_sl ht₁_bin ht₁_rep ht₁_he ht₁_vp ht₁_ent
    simp only [LazyTree.slot_mk, LazyTree.vertex_mk, LazyTree.tag_mk, LazyTree.order_mk]
      at ht₁_slot ht₁_v ht₁_tag ht₁_ord
    rcases ht₁_slot with rfl
    rcases ht₁_v.symm with rfl
    obtain ⟨hn_r₁, hcs₁_rep⟩ := LazyTree.represents_mk_iff.mp ht₁_rep
    obtain ⟨hcs₁_ords, hcs₁_bin⟩ := LazyTree.isBinomial_mk_iff.mp ht₁_bin
    rw [heapExcept_mk_iff] at ht₁_he
    simp only [↓reduceIte] at ht₁_he
    have hnd_cs₁ : ((cs₁ ++ []).flatMap LazyTree.slots).Nodup := by
      have h1 : (t₀.slot :: (cs₁.map LazyTree.slots).flatten).Nodup := by
        rw [← LazyTree.slots_mk t₀.slot u rk₁ tg₁ o₁ cs₁, ht₁_sl]
        exact hnd_t₀_s
      simpa [List.flatMap] using (List.nodup_cons.mp h1).2
    obtain ⟨hdet_time, hdet_roots, hdet_val, hdet_sl, hdet_v, hdet_e, hdet_ag, hdet_ve⟩ :=
      detachChildren_spec tg₁ t₀.slot cs₁ [] bub.ret.2.1
        (fun c hc ↦ ⟨hcs₁_bin c hc, hcs₁_rep c hc, ht₁_he c hc⟩) (fun _ hc ↦ nomatch hc) hnd_cs₁
    simp only [List.map_nil] at hdet_time hdet_roots hdet_val hdet_ag hdet_ve
    set det := detachChildren tg₁ (cs₁.map LazyTree.slot) [] bub.ret.2.1
    set detTrees := (cs₁.map (LazyTree.shiftTag tg₁)).reverse
    have hdet_eq : detachChildren (bub.ret.2.1 bub.ret.1).tag
        (bub.ret.2.1 bub.ret.1).children [] bub.ret.2.1 = det := by
      rw [hbub_root, hn_r₁]
    have hdet_inc : OrdersStrictInc detTrees :=
      ordersStrictInc_reverse_children ht₁_bin tg₁
    have hnd_split_h : (t₀.slots ++ rest.flatMap LazyTree.slots).Nodup := by
      have hp := perm_flatMap LazyTree.slots hrem_perm
      simpa [List.flatMap_cons] using hp.nodup_iff.mp hnd_h_s
    have hnd_rest_det : ((rest ++ detTrees).flatMap LazyTree.slots).Nodup := by
      rw [List.flatMap_append, List.nodup_append]
      have hdet_nd : (detTrees.flatMap LazyTree.slots).Nodup := by
        have h1 : (detTrees.flatMap LazyTree.slots).Perm (cs₁.flatMap LazyTree.slots) := by
          simpa [detTrees] using hdet_sl
        exact h1.nodup_iff.mpr (by simpa using hnd_cs₁)
      refine ⟨(List.nodup_append.mp hnd_split_h).2.1, hdet_nd, fun s₁ hs₁ s₂ hs₂ hss ↦ ?_⟩
      subst hss
      have hs₁_cs₁ : s₁ ∈ cs₁.flatMap LazyTree.slots := by
        have h1 : (detTrees.flatMap LazyTree.slots).Perm (cs₁.flatMap LazyTree.slots) := by
          simpa [detTrees] using hdet_sl
        exact h1.subset hs₂
      have hs₁_t₀ : s₁ ∈ t₀.slots := by
        rw [← ht₁_sl, LazyTree.slots_mk, List.mem_cons]
        exact Or.inr (by simpa [List.flatMap] using hs₁_cs₁)
      exact (List.nodup_append.mp hnd_split_h).2.2 s₁ hs₁_t₀ s₁ hs₁ rfl
    have hvalid_rest_det : ∀ t ∈ rest ++ detTrees,
        t.IsBinomial ∧ t.Represents det.ret.2 none ∧ t.IsMinHeap 0 := by
      intro t ht
      rcases List.mem_append.mp ht with ht_r | ht_d
      · have ht_orig : t ∈ trees h := hrem_perm.symm.subset (List.mem_cons_of_mem _ ht_r)
        obtain ⟨hb, hr, hmh⟩ := hvh.trees_valid t ht_orig
        refine ⟨hb, hr.of_agree fun s' hs' ↦ ?_, hmh⟩
        have hs'_not_t₀ : s' ∉ t₀.slots := fun hm ↦
          (List.nodup_append.mp hnd_split_h).2.2 s' hm s' (List.mem_flatMap.mpr ⟨t, ht_r, hs'⟩) rfl
        have hs'_not_cs₁ : s' ∉ cs₁.flatMap LazyTree.slots := fun hm ↦ hs'_not_t₀ (by
          rw [← ht₁_sl, LazyTree.slots_mk, List.mem_cons]
          exact Or.inr (by simpa [List.flatMap] using hm))
        rw [hdet_ag s' hs'_not_cs₁, hbub_ag s' hs'_not_t₀]
      · exact hdet_val t (by simpa [detTrees] using ht_d)
    obtain ⟨hmrg_time, ts', hmrg_roots, hmrg_inc, hmrg_val, hmrg_sl, hmrg_v, hmrg_e,
        hmrg_ag, hmrg_ve⟩ :=
      mergeRoots_spec hrem_inc hdet_inc hvalid_rest_det hnd_rest_det
    set mrg := mergeRoots (rest.map LazyTree.slot) (detTrees.map LazyTree.slot) det.ret.2
    have hmrg_eq : mergeRoots rem.ret det.ret.1 det.ret.2 = mrg := by
      have hdet_r : det.ret.1 = detTrees.map LazyTree.slot := by simpa [detTrees] using hdet_roots
      rw [hrem_ret, hdet_r]
    obtain ⟨hmin_time, hmin_spec⟩ := recomputeMinRoot_spec (nodes := mrg.ret.2) (ts := ts')
      (fun t ht ↦ (hmrg_val t ht).2.1)
    let trees' : Fin n → List (LazyTree n K) := fun h' ↦ if h' = h then ts' else trees h'
    have hperm_h_slots : (t₀.slot :: ts'.flatMap LazyTree.slots).Perm
        ((trees h).flatMap LazyTree.slots) := by
      have hp1 : (ts'.flatMap LazyTree.slots).Perm
          (rest.flatMap LazyTree.slots ++ cs₁.flatMap LazyTree.slots) := by
        refine hmrg_sl.trans ?_
        rw [List.flatMap_append]
        exact List.Perm.append_left _ (by simpa [detTrees] using hdet_sl)
      have hp2 : (t₀.slot :: (rest.flatMap LazyTree.slots ++ cs₁.flatMap LazyTree.slots)).Perm
          (t₀.slots ++ rest.flatMap LazyTree.slots) := by
        rw [← ht₁_sl, LazyTree.slots_mk]
        refine List.Perm.cons t₀.slot ?_
        simpa [List.flatMap] using List.perm_append_comm
      exact ((List.Perm.cons t₀.slot hp1).trans hp2).trans
        (by simpa [List.flatMap_cons] using perm_flatMap LazyTree.slots hrem_perm.symm)
    have hperm_h_verts : (u :: ts'.flatMap LazyTree.vertices).Perm
        ((trees h).flatMap LazyTree.vertices) := by
      have hp1 : (ts'.flatMap LazyTree.vertices).Perm
          (rest.flatMap LazyTree.vertices ++ cs₁.flatMap LazyTree.vertices) := by
        refine hmrg_v.trans ?_
        rw [List.flatMap_append]
        exact List.Perm.append_left _ (by simpa [detTrees] using hdet_v)
      have hp2 : (u :: (rest.flatMap LazyTree.vertices ++ cs₁.flatMap LazyTree.vertices)).Perm
          ((LazyTree.mk t₀.slot u rk₁ tg₁ o₁ cs₁).vertices ++ rest.flatMap LazyTree.vertices) := by
        rw [LazyTree.vertices_mk]
        refine List.Perm.cons u ?_
        simpa [List.flatMap] using List.perm_append_comm
      have hp3 : ((LazyTree.mk t₀.slot u rk₁ tg₁ o₁ cs₁).vertices ++
          rest.flatMap LazyTree.vertices).Perm (t₀.vertices ++ rest.flatMap LazyTree.vertices) :=
        List.Perm.append_right _ ht₁_vp
      exact (((List.Perm.cons u hp1).trans hp2).trans hp3).trans
        (by simpa [List.flatMap_cons] using perm_flatMap LazyTree.vertices hrem_perm.symm)
    have hperm_all_slots :
        (t₀.slot :: ((List.finRange n).flatMap trees').flatMap LazyTree.slots).Perm
          (((List.finRange n).flatMap trees).flatMap LazyTree.slots) := by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      obtain ⟨hp_new, hp_old⟩ :=
        finRange_flatMap_perm_replace (fun h' ↦ (trees h').flatMap LazyTree.slots) h
          (l' := ts'.flatMap LazyTree.slots)
      have hfun : (fun h' ↦ (trees' h').flatMap LazyTree.slots) =
          (fun h' ↦ if h' = h then ts'.flatMap LazyTree.slots
            else (trees h').flatMap LazyTree.slots) := by
        funext h'; dsimp only [trees']; split_ifs <;> simp
      rw [hfun]
      exact ((List.Perm.cons t₀.slot hp_new).trans (List.Perm.append_right _ hperm_h_slots)).trans
        hp_old.symm
    have hperm_all_verts :
        (u :: ((List.finRange n).flatMap trees').flatMap LazyTree.vertices).Perm
          (((List.finRange n).flatMap trees).flatMap LazyTree.vertices) := by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      obtain ⟨hp_new, hp_old⟩ :=
        finRange_flatMap_perm_replace (fun h' ↦ (trees h').flatMap LazyTree.vertices) h
          (l' := ts'.flatMap LazyTree.vertices)
      have hfun : (fun h' ↦ (trees' h').flatMap LazyTree.vertices) =
          (fun h' ↦ if h' = h then ts'.flatMap LazyTree.vertices
            else (trees h').flatMap LazyTree.vertices) := by
        funext h'; dsimp only [trees']; split_ifs <;> simp
      rw [hfun]
      exact ((List.Perm.cons u hp_new).trans (List.Perm.append_right _ hperm_h_verts)).trans
        hp_old.symm
    have hdel_eq : deleteVertex f h u =
        let minRes := recomputeMinRoot mrg.ret.2 mrg.ret.1
        let loc₂ := updateLoc bub.ret.2.2 u none
        let heaps' := updateHeap f.heaps h ⟨mrg.ret.1, minRes.ret⟩
        ⟨{ f with nodes := mrg.ret.2, loc := loc₂, heaps := heaps' },
          1 + bub.time + rem.time + det.time + mrg.time + minRes.time⟩ := by
      unfold deleteVertex
      rw [hloc_u]
      dsimp only
      rw [show removeRoot bub.ret.1 (f.heaps h).roots = rem from hrem_eq,
        show detachChildren (bub.ret.2.1 bub.ret.1).tag (bub.ret.2.1 bub.ret.1).children
          [] bub.ret.2.1 = det from hdet_eq,
        show mergeRoots rem.ret det.ret.1 det.ret.2 = mrg from hmrg_eq]
    have hvf' : ValidForest (deleteVertex f h u).ret trees' := by
      rw [hdel_eq]
      dsimp only
      refine ⟨fun h' ↦ ?_,
        (List.nodup_cons.mp (hperm_all_slots.nodup_iff.mpr hvf.nodup_slots)).2,
        (List.nodup_cons.mp (hperm_all_verts.nodup_iff.mpr hvf.nodup_vertices)).2,
        fun s' hs' ↦ hvf.slot_lt_nextSlot s' (hperm_all_slots.subset (List.mem_cons_of_mem _ hs')),
        ?_⟩
      · dsimp only [trees']
        by_cases hh' : h' = h
        · subst hh'
          simp only [↓reduceIte, updateHeap_self]
          refine ⟨hmrg_roots, hmrg_inc, hmrg_val, ?_⟩
          rw [hmrg_roots]
          exact hmin_spec
        · simp only [hh', ↓reduceIte, updateHeap_ne _ hh']
          have hvh' := hvf.validHeap h'
          refine ⟨hvh'.roots_eq, hvh'.strictInc, fun t ht ↦ ?_, hvh'.minRoot_spec⟩
          obtain ⟨hb, hr, hmh⟩ := hvh'.trees_valid t ht
          refine ⟨hb, hr.of_agree fun s' hs' ↦ ?_, hmh⟩
          have hs'_not_h : s' ∉ (trees h).flatMap LazyTree.slots := fun hm ↦
            disjoint_of_nodup_flatMap hflat_s (List.mem_finRange h') (List.mem_finRange h) hh'
              (List.mem_flatMap.mpr ⟨t, ht, hs'⟩) hm
          have hs'_not_t₀ : s' ∉ t₀.slots := fun hm ↦
            hs'_not_h (List.mem_flatMap.mpr ⟨t₀, ht₀_mem, hm⟩)
          have hs'_not_cs₁ : s' ∉ cs₁.flatMap LazyTree.slots := fun hm ↦ hs'_not_t₀ (by
            rw [← ht₁_sl, LazyTree.slots_mk, List.mem_cons]
            exact Or.inr (by simpa [List.flatMap] using hm))
          have hs'_not_rd : s' ∉ (rest ++ detTrees).flatMap LazyTree.slots := fun hm ↦ by
            rw [List.flatMap_append, List.mem_append] at hm
            rcases hm with hr_m | hd_m
            · obtain ⟨tr, htr, hs_tr⟩ := List.mem_flatMap.mp hr_m
              exact hs'_not_h (List.mem_flatMap.mpr
                ⟨tr, hrem_perm.symm.subset (List.mem_cons_of_mem _ htr), hs_tr⟩)
            · have h1 : (detTrees.flatMap LazyTree.slots).Perm (cs₁.flatMap LazyTree.slots) := by
                simpa [detTrees] using hdet_sl
              exact hs'_not_cs₁ (h1.subset hd_m)
          rw [hmrg_ag s' hs'_not_rd, hdet_ag s' hs'_not_cs₁, hbub_ag s' hs'_not_t₀]
      · intro w s'
        dsimp only
        have hve_mrg : (mrg.ret.2 s').vertex = (bub.ret.2.1 s').vertex :=
          (hmrg_ve s').trans (hdet_ve s')
        rw [hve_mrg]
        by_cases hwu : w = u
        · subst hwu
          rw [updateLoc_self]
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro h' t ht hs'_t hvs'
          have hu_in_t : w ∈ t.vertices := by
            have hrep_t : t.Represents mrg.ret.2 none := by
              by_cases hh' : h' = h
              · subst hh'; exact (hmrg_val t (by simpa [trees'] using ht)).2.1
              · have ht_orig : t ∈ trees h' := by simpa [trees', hh'] using ht
                have hvh' := hvf.validHeap h'
                refine (hvh'.trees_valid t ht_orig).2.1.of_agree fun sx hsx ↦ ?_
                have hsx_not_h : sx ∉ (trees h).flatMap LazyTree.slots := fun hm ↦
                  disjoint_of_nodup_flatMap hflat_s (List.mem_finRange h') (List.mem_finRange h) hh'
                    (List.mem_flatMap.mpr ⟨t, ht_orig, hsx⟩) hm
                have hsx_not_t₀ : sx ∉ t₀.slots := fun hm ↦
                  hsx_not_h (List.mem_flatMap.mpr ⟨t₀, ht₀_mem, hm⟩)
                have hsx_not_cs₁ : sx ∉ cs₁.flatMap LazyTree.slots := fun hm ↦ hsx_not_t₀ (by
                  rw [← ht₁_sl, LazyTree.slots_mk, List.mem_cons]
                  exact Or.inr (by simpa [List.flatMap] using hm))
                have hsx_not_rd : sx ∉ (rest ++ detTrees).flatMap LazyTree.slots := fun hm ↦ by
                  rw [List.flatMap_append, List.mem_append] at hm
                  rcases hm with hr_m | hd_m
                  · obtain ⟨tr, htr, hs_tr⟩ := List.mem_flatMap.mp hr_m
                    exact hsx_not_h (List.mem_flatMap.mpr
                      ⟨tr, hrem_perm.symm.subset (List.mem_cons_of_mem _ htr), hs_tr⟩)
                  · have h1 : (detTrees.flatMap LazyTree.slots).Perm (cs₁.flatMap LazyTree.slots) :=
                      by simpa [detTrees] using hdet_sl
                    exact hsx_not_cs₁ (h1.subset hd_m)
                rw [hmrg_ag sx hsx_not_rd, hdet_ag sx hsx_not_cs₁, hbub_ag sx hsx_not_t₀]
            have hv_m := hrep_t.vertex_mem_of_mem_slots hs'_t
            rw [hve_mrg, hvs'] at hv_m
            exact hv_m
          have hnd_u := List.nodup_cons.mp (hperm_all_verts.nodup_iff.mpr hvf.nodup_vertices)
          exact hnd_u.1 (List.mem_flatMap.mpr
            ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hu_in_t⟩)
        · rw [updateLoc_ne _ hwu]
          have hslot_mem_iff : ∀ sx, sx ≠ t₀.slot →
              ((∃ h' : Fin n, ∃ t ∈ trees' h', sx ∈ t.slots) ↔
               (∃ h' : Fin n, ∃ t ∈ trees h', sx ∈ t.slots)) := by
            intro sx hsx
            have h1 : ∀ (tsf : Fin n → List (LazyTree n K)),
                (∃ h' : Fin n, ∃ t ∈ tsf h', sx ∈ t.slots) ↔
                  sx ∈ ((List.finRange n).flatMap tsf).flatMap LazyTree.slots := by
              intro tsf
              simp only [List.mem_flatMap, List.mem_finRange, true_and]
              exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨b, ⟨a, c⟩, d⟩, fun ⟨b, ⟨a, c⟩, d⟩ ↦ ⟨a, b, c, d⟩⟩
            rw [h1 trees', h1 trees]
            have := hperm_all_slots.mem_iff (a := sx)
            simp only [List.mem_cons, hsx, false_or] at this
            exact this
          have hsr₁_ne : ∀ sx, (bub.ret.2.1 sx).vertex = w → sx ≠ t₀.slot := by
            rintro sx hvw rfl
            rw [hn_r₁] at hvw
            exact hwu hvw.symm
          by_cases hw_t₀ : w ∈ t₀.vertices
          · rw [hbub_loc_in w s' hw_t₀]
            constructor
            · rintro ⟨hs'_t₀, hvw⟩
              obtain ⟨h', t, ht, hs'_t⟩ :=
                (hslot_mem_iff s' (hsr₁_ne s' hvw)).mpr ⟨h, t₀, ht₀_mem, hs'_t₀⟩
              exact ⟨h', t, ht, hs'_t, hvw⟩
            · rintro ⟨h', t, ht, hs'_t, hvw⟩
              obtain ⟨h₀, t', ht', hs'_t'⟩ :=
                (hslot_mem_iff s' (hsr₁_ne s' hvw)).mp ⟨h', t, ht, hs'_t⟩
              by_cases hs'_t₀ : s' ∈ t₀.slots
              · exact ⟨hs'_t₀, hvw⟩
              · exfalso
                rw [hbub_ag s' hs'_t₀] at hvw
                have hw' :=
                  ((hvf.validHeap h₀).trees_valid t' ht').2.1.vertex_mem_of_mem_slots hs'_t'
                rw [hvw] at hw'
                by_cases hh₀ : h₀ = h
                · subst hh₀
                  have ht'_ne : t' ≠ t₀ := fun heq ↦ hs'_t₀ (heq ▸ hs'_t')
                  exact disjoint_of_nodup_flatMap hnd_h_v ht' ht₀_mem ht'_ne hw' hw_t₀
                · exact disjoint_of_nodup_flatMap hflat_v (List.mem_finRange h₀)
                    (List.mem_finRange h) hh₀
                    (List.mem_flatMap.mpr ⟨t', ht', hw'⟩)
                    (List.mem_flatMap.mpr ⟨t₀, ht₀_mem, hw_t₀⟩)
          · rw [hbub_loc_o w hw_t₀, hvf.loc_iff w s']
            constructor
            · rintro ⟨h₀, t', ht', hs'_t', hvw⟩
              have hs'_not_t₀ : s' ∉ t₀.slots := fun hm ↦
                hw_t₀ (hvw ▸ ht₀_rep.vertex_mem_of_mem_slots hm)
              have hvw' : (bub.ret.2.1 s').vertex = w := by rw [hbub_ag s' hs'_not_t₀]; exact hvw
              obtain ⟨h', t, ht, hs'_t⟩ :=
                (hslot_mem_iff s' (hsr₁_ne s' hvw')).mpr ⟨h₀, t', ht', hs'_t'⟩
              exact ⟨h', t, ht, hs'_t, hvw'⟩
            · rintro ⟨h', t, ht, hs'_t, hvw⟩
              have hs'_not_t₀ : s' ∉ t₀.slots := fun hm ↦ by
                have hvw_in := ht₁_rep.vertex_mem_of_mem_slots (ht₁_sl.symm ▸ hm)
                rw [hvw] at hvw_in
                exact hw_t₀ (ht₁_vp.subset hvw_in)
              have hvw' : (f.nodes s').vertex = w := by rwa [hbub_ag s' hs'_not_t₀] at hvw
              obtain ⟨h₀, t', ht', hs'_t'⟩ :=
                (hslot_mem_iff s' (hsr₁_ne s' hvw)).mp ⟨h', t, ht, hs'_t⟩
              exact ⟨h₀, t', ht', hs'_t', hvw'⟩
    have hts'_len : ts'.length ≤ Nat.log 2 n + 1 :=
      length_le_log_add_one_of_ordersStrictInc hmrg_inc fun t ht ↦
        hvf'.order_le_log (h := h) (by simp [trees', ht])
    have hlen_h : (trees h).length ≤ Nat.log 2 n + 1 := by
      have := hvf.roots_length_le h; rw [hvh.roots_eq, List.length_map] at this; exact this
    have hlen_rest : rest.length ≤ Nat.log 2 n + 1 := by
      have hp := hrem_perm.length_eq
      simp only [List.length_cons] at hp
      omega
    have hlen_cs₁ : cs₁.length ≤ Nat.log 2 n := by
      have h1 : cs₁.length = o₁ := by
        have := congrArg List.length hcs₁_ords
        rw [List.length_map, LazyTree.length_expectedChildOrders] at this
        exact this
      have h2 := hvf.order_le_log ht₀_mem
      omega
    have hlen_det : detTrees.length ≤ Nat.log 2 n := by
      simp [detTrees, hlen_cs₁]
    refine ⟨isValidForest_iff.mpr ⟨trees', hvf', fun h' u' ↦ ?_⟩, ?_⟩
    · by_cases hh' : h' = h
      · subst hh'
        by_cases hu' : u' = u
        · subst hu'
          simp only [and_self, ↓reduceIte]
          rw [hvf'.heapMap_eq_none_iff]
          intro t ht hu_t
          have hnd_u := List.nodup_cons.mp (hperm_all_verts.nodup_iff.mpr hvf.nodup_vertices)
          exact hnd_u.1 (List.mem_flatMap.mpr
            ⟨t, List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ht⟩, hu_t⟩)
        · simp only [hu', and_false, ↓reduceIte]
          cases hval : m h' u' with
          | none =>
            rw [hvf'.heapMap_eq_none_iff]
            intro t ht hu_t
            have hu'_in : u' ∈ (trees h').flatMap LazyTree.vertices :=
              hperm_h_verts.subset (List.mem_cons_of_mem _
                (List.mem_flatMap.mpr ⟨t, by simpa [trees'] using ht, hu_t⟩))
            obtain ⟨t_orig, ht_orig, hu_orig⟩ := List.mem_flatMap.mp hu'_in
            exact (hvf.heapMap_eq_none_iff.mp ((hm h' u').trans hval)) t_orig ht_orig hu_orig
          | some k' =>
            obtain ⟨t_orig, ht_orig, huk⟩ := hvf.heapMap_eq_some_iff.mp ((hm h' u').trans hval)
            rw [hvf'.heapMap_eq_some_iff]
            have hmem_e : (u', k') ∈ (rest ++ detTrees).flatMap (LazyTree.entries 0) := by
              rw [List.flatMap_append, List.mem_append]
              rcases List.mem_cons.mp (hrem_perm.subset ht_orig) with rfl | ht_rest
              · refine Or.inr ?_
                have hmem_t₁ := (ht₁_ent u' k' hu').mpr huk
                rw [LazyTree.entries_mk, List.mem_cons] at hmem_t₁
                rcases hmem_t₁ with hpair | hmem_cs
                · exact (hu' (Prod.mk.inj hpair).1).elim
                · have hmem_cs' : (u', k') ∈ cs₁.flatMap (LazyTree.entries (tg₁ + 0)) := by
                    simpa [List.flatMap] using hmem_cs
                  have hd_perm : (detTrees.flatMap (LazyTree.entries 0)).Perm
                      (cs₁.flatMap (LazyTree.entries (tg₁ + 0))) := by
                    simpa [detTrees] using hdet_e
                  exact hd_perm.symm.subset hmem_cs'
              · exact Or.inl (List.mem_flatMap.mpr ⟨t_orig, ht_rest, huk⟩)
            obtain ⟨t, ht, huk'⟩ := List.mem_flatMap.mp (hmrg_e.symm.subset hmem_e)
            exact ⟨t, by simp [trees', ht], huk'⟩
      · simp only [hh', false_and, ↓reduceIte]
        rw [← hm h' u']
        exact heapMap_congr (by simp [trees', hh']) u'
    · rw [hdel_eq]
      dsimp only
      rw [hmrg_roots]
      omega

/-! ### `MaxHeapForest`: thin negation wrapper for max-heap operations (used for `W`) -/

/-- Max-heap forest with lazy tags obtained by negating keys in a `HeapForest n K`. Used to
maintain the weight heaps `W^{(v)}` in Algorithm 1 and Algorithm 2 (`Over-weight`). -/
structure MaxHeapForest (n : ℕ) (K : Type u) where
  /-- Underlying min-heap forest storing negated keys `-k`. -/
  inner : HeapForest n K

/-- Empty max-heap forest. -/
def MaxHeapForest.empty (hn : 0 < n) : MaxHeapForest n K :=
  ⟨HeapForest.empty hn⟩

/-- Membership check in `O(1)` time. -/
def MaxHeapForest.mem (f : MaxHeapForest n K) (u : Fin n) : Bool :=
  f.inner.mem u

/-- Validity predicate for `MaxHeapForest n K`: `f.inner` validly represents negated keys. -/
def MaxHeapForest.IsValid (f : MaxHeapForest n K) (m : Fin n → Fin n → Option K) : Prop :=
  IsValidForest f.inner (fun h u ↦ (m h u).map (- ·))

theorem MaxHeapForest.isValid_empty (hn : 0 < n) :
    (MaxHeapForest.empty (K := K) hn).IsValid (fun _ _ ↦ none) :=
  isValidForest_empty hn

theorem MaxHeapForest.isValid_mem_iff {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) (u : Fin n) :
    f.mem u = true ↔ ∃ h k, m h u = some k := by
  rw [MaxHeapForest.mem, isValidForest_mem_iff hv]
  constructor
  · rintro ⟨h, k, hk⟩
    cases hmu : m h u with
    | none => simp [hmu] at hk
    | some k' => exact ⟨h, k', hmu⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨h, -k, by simp [hk]⟩

/-- **Table 1 `find-max(W)`** (`O(1)`): returns an element with maximum key in heap `h`. -/
def MaxHeapForest.findMax (f : MaxHeapForest n K) (h : Fin n) : TimeM ℕ (Option (Fin n)) :=
  findMin f.inner h

/-- **Table 1 `key-value(W, u)`** (`O(log n)`): returns the current key of `u`. -/
def MaxHeapForest.keyValue (f : MaxHeapForest n K) (u : Fin n) : TimeM ℕ K :=
  let r := BinomialHeap.keyValue f.inner u
  ⟨-r.ret, r.time⟩

/-- **Table 1 `add-all(W, Δ)`** (`O(log n)`): adds `Δ` to every key in heap `h`. -/
def MaxHeapForest.addAll (f : MaxHeapForest n K) (h : Fin n) (Δ : K) :
    TimeM ℕ (MaxHeapForest n K) :=
  let r := BinomialHeap.addAll f.inner h (-Δ)
  ⟨⟨r.ret⟩, r.time⟩

/-- **Table 1 `meld(W₁, W₂)`** (`O(log n)`): melds heap `h₂` into `h₁` and empties `h₂`. -/
def MaxHeapForest.meld (f : MaxHeapForest n K) (h₁ h₂ : Fin n) : TimeM ℕ (MaxHeapForest n K) :=
  let r := BinomialHeap.meld f.inner h₁ h₂
  ⟨⟨r.ret⟩, r.time⟩

/-- **Table 1 `insert(W, u, k)`** (`O(log n)`): inserts `(u, k)` into heap `h`. -/
def MaxHeapForest.insert (f : MaxHeapForest n K) (h : Fin n) (u : Fin n) (k : K) :
    TimeM ℕ (MaxHeapForest n K) :=
  let r := BinomialHeap.insert f.inner h u (-k)
  ⟨⟨r.ret⟩, r.time⟩

/-- **Table 1 `delete(W, u)`** (`O(log n)`): deletes `u` from heap `h`. -/
def MaxHeapForest.deleteVertex (f : MaxHeapForest n K) (h : Fin n) (u : Fin n) :
    TimeM ℕ (MaxHeapForest n K) :=
  let r := BinomialHeap.deleteVertex f.inner h u
  ⟨⟨r.ret⟩, r.time⟩

theorem MaxHeapForest.findMax_spec [IsOrderedAddMonoid K]
    {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) (h : Fin n) :
    (f.findMax h).time = 1 ∧
      ((f.findMax h).ret = none ↔ ∀ u, m h u = none) ∧
      (∀ u, (f.findMax h).ret = some u →
        ∃ k, m h u = some k ∧ ∀ v k', m h v = some k' → k' ≤ k) := by
  obtain ⟨ht, hnone, hsome⟩ := findMin_spec hv h
  refine ⟨ht, ?_, ?_⟩
  · rw [MaxHeapForest.findMax, hnone]
    exact ⟨fun H u ↦ Option.map_eq_none_iff.mp (H u), fun H u ↦ by simp [H u]⟩
  · intro u hu
    obtain ⟨nk, hnk, hmin⟩ := hsome u hu
    cases hmu : m h u with
    | none => simp [hmu] at hnk
    | some k =>
      have hnk_eq : -k = nk := Option.some.inj (by simpa [hmu] using hnk)
      subst hnk_eq
      refine ⟨k, rfl, fun v k' hv' ↦ ?_⟩
      exact neg_le_neg_iff.mp (hmin v (-k') (by simp [hv']))

theorem MaxHeapForest.keyValue_spec {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) {h u : Fin n} {k : K} (hmu : m h u = some k) :
    (f.keyValue u).ret = k ∧ (f.keyValue u).time ≤ Nat.log 2 n + 2 := by
  obtain ⟨hret, htime⟩ := BinomialHeap.keyValue_spec hv (show (m h u).map (- ·) = some (-k) by
    simp [hmu])
  exact ⟨by simp [MaxHeapForest.keyValue, hret], htime⟩

theorem MaxHeapForest.addAll_spec [IsOrderedAddMonoid K]
    {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) (h : Fin n) (Δ : K) :
    (f.addAll h Δ).ret.IsValid
        (fun h' u ↦ if h' = h then (m h u).map (· + Δ) else m h' u) ∧
      (f.addAll h Δ).time ≤ Nat.log 2 n + 2 := by
  obtain ⟨hv', ht⟩ := BinomialHeap.addAll_spec hv h (-Δ)
  refine ⟨?_, ht⟩
  have hfun : (fun h' u ↦ ((if h' = h then (m h u).map (· + Δ) else m h' u).map (- ·))) =
      (fun h' u ↦ if h' = h then ((m h u).map (- ·)).map (· + -Δ) else (m h' u).map (- ·)) := by
    funext h' u
    split_ifs
    · cases m h u with
      | none => rfl
      | some k =>
        simp only [Option.map_some, Option.some.injEq]
        abel
    · rfl
  rw [MaxHeapForest.IsValid, hfun]
  exact hv'

theorem MaxHeapForest.meld_spec
    {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) {h₁ h₂ : Fin n} (hne : h₁ ≠ h₂) :
    (f.meld h₁ h₂).ret.IsValid
        (fun h' u ↦ if h' = h₁ then (m h₁ u).or (m h₂ u) else if h' = h₂ then none else m h' u) ∧
      (f.meld h₁ h₂).time ≤ 5 * (Nat.log 2 n + 1) + 3 := by
  obtain ⟨hv', ht⟩ := BinomialHeap.meld_spec hv hne
  refine ⟨?_, ht⟩
  have hfun : (fun h' u ↦ ((if h' = h₁ then (m h₁ u).or (m h₂ u)
        else if h' = h₂ then none else m h' u).map (- ·))) =
      (fun h' u ↦ if h' = h₁ then ((m h₁ u).map (- ·)).or ((m h₂ u).map (- ·))
        else if h' = h₂ then none else (m h' u).map (- ·)) := by
    funext h' u
    split_ifs
    · cases m h₁ u <;> cases m h₂ u <;> rfl
    · rfl
    · rfl
  rw [MaxHeapForest.IsValid, hfun]
  exact hv'

theorem MaxHeapForest.insert_spec
    {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) (h : Fin n) (u : Fin n) (k : K) (hfresh : ∀ h', m h' u = none) :
    (f.insert h u k).ret.IsValid
        (fun h' u' ↦ if h' = h ∧ u' = u then some k else m h' u') ∧
      (f.insert h u k).time ≤ 3 * (Nat.log 2 n + 1) + 3 := by
  obtain ⟨hv', ht⟩ := BinomialHeap.insert_spec hv h u (-k) (fun h' ↦ by simp [hfresh h'])
  refine ⟨?_, ht⟩
  have hfun : (fun h' u' ↦ ((if h' = h ∧ u' = u then some k else m h' u').map (- ·))) =
      (fun h' u' ↦ if h' = h ∧ u' = u then some (-k) else (m h' u').map (- ·)) := by
    funext h' u'; split_ifs <;> rfl
  rw [MaxHeapForest.IsValid, hfun]
  exact hv'

theorem MaxHeapForest.deleteVertex_spec
    {f : MaxHeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : f.IsValid m) {h u : Fin n} {k₀ : K} (hmu : m h u = some k₀) :
    (f.deleteVertex h u).ret.IsValid
        (fun h' u' ↦ if h' = h ∧ u' = u then none else m h' u') ∧
      (f.deleteVertex h u).time ≤ 8 * (Nat.log 2 n + 1) + 7 := by
  obtain ⟨hv', ht⟩ := BinomialHeap.deleteVertex_spec hv (show (m h u).map (- ·) = some (-k₀) by
    simp [hmu])
  refine ⟨?_, ht⟩
  have hfun : (fun h' u' ↦ ((if h' = h ∧ u' = u then none else m h' u').map (- ·))) =
      (fun h' u' ↦ if h' = h ∧ u' = u then none else (m h' u').map (- ·)) := by
    funext h' u'; split_ifs <;> rfl
  rw [MaxHeapForest.IsValid, hfun]
  exact hv'

end Papers.arxiv_2503_11526.BinomialHeap
