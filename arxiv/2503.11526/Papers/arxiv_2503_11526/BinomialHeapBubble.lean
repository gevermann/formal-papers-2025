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

public import Papers.arxiv_2503_11526.BinomialHeapOps
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Binomial Heap Forest with Lazy Tags: Appendix A Bubble-Up (`swapWithParent` & `bubbleUp`)

This module implements and verifies the Appendix A (`app:lazy_tag`, `main.tex:696-705`, Fig. 3)
bubble-up phase of `delete(H, u)`:

* `swapWithParent`: `O(1)` swaps `(vertex, rawKey)` of child slot `s` and parent `p`, setting the
  swapped-down raw key at `s` to `rawKey(p) - tag(s)` so every other element preserves its exact
  effective key.
* `bubbleUp`: climbs to the binomial-tree root in `≤ Nat.log 2 n + 1` swaps, maintaining the
  inductive `HeapExcept` invariant so that upon reaching the root all of its children are valid
  min-heaps.

## Main definitions

* `Papers.arxiv_2503_11526.BinomialHeap.swapWithParent`
* `Papers.arxiv_2503_11526.BinomialHeap.bubbleUp`
* `Papers.arxiv_2503_11526.BinomialHeap.HeapExcept`

## Main results

* `Papers.arxiv_2503_11526.BinomialHeap.heapExcept_of_isMinHeap`
* `Papers.arxiv_2503_11526.BinomialHeap.bubbleUp_spec`
-/

public section

namespace Papers.arxiv_2503_11526.BinomialHeap

open Cslib.Algorithms.Lean

universe u

variable {n : ℕ} {K : Type u} [AddCommGroup K] [LinearOrder K]

/-- **Appendix A Figure 3 (`main.tex:696-702`)**: swaps the element at child slot `s` with its
parent `p`, setting the swapped-down raw key at `s` to `(nodes p).rawKey - (nodes s).tag` so the
parent's element retains its exact effective key under `s`'s lazy tag. -/
def swapWithParent (nodes : ℕ → Node n K) (loc : Fin n → Option ℕ) (s p : ℕ) :
    (ℕ → Node n K) × (Fin n → Option ℕ) :=
  let ns := nodes s
  let np := nodes p
  let ns' : Node n K := { ns with vertex := np.vertex, rawKey := np.rawKey - ns.tag }
  let np' : Node n K := { np with vertex := ns.vertex, rawKey := ns.rawKey }
  let nodes' := updateNode (updateNode nodes s ns') p np'
  let loc' := updateLoc (updateLoc loc np.vertex (some s)) ns.vertex (some p)
  (nodes', loc')

/-- Repeatedly swap slot `s` with its parent until reaching the root of its binomial tree, returning
the root slot and updated `(nodes, loc)` tables (`≤ fuel + 1` steps). -/
def bubbleUp : ℕ → ℕ → (ℕ → Node n K) → (Fin n → Option ℕ) →
    TimeM ℕ (ℕ × (ℕ → Node n K) × (Fin n → Option ℕ))
  | 0, s, nodes, loc => ⟨(s, nodes, loc), 1⟩
  | fuel + 1, s, nodes, loc =>
      match (nodes s).parent with
      | none => ⟨(s, nodes, loc), 1⟩
      | some p =>
          let (nodes', loc') := swapWithParent nodes loc s p
          let res := bubbleUp fuel p nodes' loc'
          ⟨res.ret, 1 + res.time⟩

/-- Tree-level invariant for Appendix A `bubbleUp`: min-heap order holds everywhere except
possibly between `target` and its children; ancestors above `target` stay `≤` all non-`target`
descendants. -/
def HeapExcept (target : ℕ) (acc : K) : LazyTree n K → Prop
  | .mk s _ rk tg _ cs =>
      let acc' := tg + acc
      if s = target then
        ∀ c ∈ cs, c.IsMinHeap acc'
      else
        ∀ c ∈ cs,
          (if c.slot = target then
            ∀ gc ∈ c.children, rk + acc' ≤ gc.rootEffKey (c.tag + acc')
          else
            rk + acc' ≤ c.rootEffKey acc') ∧
          HeapExcept target acc' c

theorem heapExcept_mk_iff {target : ℕ} {acc : K} {s : ℕ} {v : Fin n} {rk tg : K}
    {o : ℕ} {cs : List (LazyTree n K)} :
    HeapExcept target acc (LazyTree.mk s v rk tg o cs) ↔
      if s = target then
        ∀ c ∈ cs, c.IsMinHeap (tg + acc)
      else
        ∀ c ∈ cs,
          (if c.slot = target then
            ∀ gc ∈ c.children, rk + (tg + acc) ≤ gc.rootEffKey (c.tag + (tg + acc))
          else
            rk + (tg + acc) ≤ c.rootEffKey (tg + acc)) ∧
          HeapExcept target (tg + acc) c := by
  rw [HeapExcept]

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

private theorem list_map_eq_self {α : Type*} {l : List α} {f : α → α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

omit [AddCommGroup K] [LinearOrder K] in
private theorem parent_of_mem_slots_ne_root {nodes : ℕ → Node n K} {pOpt : Option ℕ}
    {t : LazyTree n K} (hrep : t.Represents nodes pOpt) {s : ℕ}
    (hs : s ∈ t.slots) (hne : s ≠ t.slot) :
    ∃ p ∈ t.slots, (nodes s).parent = some p := by
  match t with
  | .mk s0 v0 rk0 tg0 o0 cs =>
    obtain ⟨_, hcr⟩ := LazyTree.represents_mk_iff.mp hrep
    rw [LazyTree.slots_mk, List.mem_cons] at hs
    rcases hs with heq | hfl
    · exact (hne heq).elim
    · obtain ⟨l, hl, hsc⟩ := List.mem_flatten.mp hfl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      by_cases hcs : s = c.slot
      · refine ⟨s0, by simp, ?_⟩
        have hcr_r := (hcr c hc).root_eq
        rw [← hcs] at hcr_r
        rw [hcr_r]
      · obtain ⟨p, hp, hpar⟩ := parent_of_mem_slots_ne_root (hcr c hc) hsc hcs
        refine ⟨p, ?_, hpar⟩
        simp only [LazyTree.slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
        exact Or.inr ⟨c.slots, ⟨c, hc, rfl⟩, hp⟩

private theorem isMinHeap_of_heapExcept_of_not_mem {target : ℕ} {acc : K} {t : LazyTree n K}
    (hh : HeapExcept target acc t) (hnot : target ∉ t.slots) :
    t.IsMinHeap acc := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.slots_mk, List.mem_cons, not_or] at hnot
    have hsne : s ≠ target := Ne.symm hnot.1
    rw [heapExcept_mk_iff] at hh
    simp only [hsne, ↓reduceIte] at hh
    rw [LazyTree.isMinHeap_mk_iff]
    intro c hc
    have hc_not : target ∉ c.slots := fun hm ↦
      hnot.2 (List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hm⟩)
    have hcs_ne : c.slot ≠ target := fun heq ↦ hc_not (heq ▸ c.slot_mem_slots)
    obtain ⟨hle, hrec⟩ := hh c hc
    simp only [hcs_ne, ↓reduceIte] at hle
    exact ⟨hle, isMinHeap_of_heapExcept_of_not_mem hrec hc_not⟩

/-- Any valid min-heap satisfies `HeapExcept target acc` for every slot `target`. -/
theorem heapExcept_of_isMinHeap {target : ℕ} {acc : K} {t : LazyTree n K}
    (hmh : t.IsMinHeap acc) :
    HeapExcept target acc t := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.isMinHeap_mk_iff] at hmh
    rw [heapExcept_mk_iff]
    split_ifs with hs
    · exact fun c hc ↦ (hmh c hc).2
    · intro c hc
      obtain ⟨hle, hch⟩ := hmh c hc
      refine ⟨?_, heapExcept_of_isMinHeap hch⟩
      split_ifs with hcs
      · intro gc hgc
        cases c with
        | mk sc vc rkc tgc oc csc =>
          rw [LazyTree.isMinHeap_mk_iff] at hch
          simp only [LazyTree.children_mk, LazyTree.tag_mk] at hgc ⊢
          rw [LazyTree.rootEffKey_mk] at hle
          exact le_trans hle (hch gc hgc).1
      · exact hle

/-- Pure tree-level counterpart of one `swapWithParent` step on slot `target` in a `LazyTree`. -/
private def swapInTree (target : ℕ) : LazyTree n K → LazyTree n K
  | .mk s v rk tg o cs =>
      match cs.find? (fun c ↦ c.slot == target) with
      | some (.mk sc vc rkc tgc oc csc) =>
          let cs' := cs.map fun c ↦
            if c.slot = target then
              LazyTree.mk sc v (rk - tgc) tgc oc csc
            else c
          LazyTree.mk s vc rkc tg o cs'
      | none =>
          LazyTree.mk s v rk tg o (cs.map (swapInTree target))

private theorem findSome?_attach_eq {α β : Type*} (l : List α) (f : α → Option β) :
    (l.attach.findSome? fun ⟨x, _⟩ ↦ f x) = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.findSome?_cons]
    cases f x with
    | some b => rfl
    | none => simp [List.findSome?_map]

private theorem findSome?_congr_mem {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    cases g x with
    | some b => rfl
    | none => exact ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

omit [LinearOrder K] in
private theorem swapInTree_of_not_mem {target : ℕ} {t : LazyTree n K} (hnot : target ∉ t.slots) :
    swapInTree target t = t := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.slots_mk, List.mem_cons, not_or] at hnot
    have hnone : cs.find? (fun c ↦ c.slot == target) = none := by
      rw [List.find?_eq_none]
      intro c hc
      simp only [beq_iff_eq]
      intro heq
      exact hnot.2 (List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, heq ▸ c.slot_mem_slots⟩)
    rw [swapInTree, hnone]
    dsimp only
    congr 1
    exact list_map_eq_self fun c hc ↦ swapInTree_of_not_mem fun hm ↦
      hnot.2 (List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hm⟩)

omit [LinearOrder K] in
private theorem swapInTree_slot (target : ℕ) (t : LazyTree n K) :
    (swapInTree target t).slot = t.slot := by
  cases t with
  | mk s v rk tg o cs =>
    rw [swapInTree]
    cases cs.find? (fun c ↦ c.slot == target) with
    | none => simp
    | some tc => cases tc; simp

omit [LinearOrder K] in
private theorem swapInTree_order (target : ℕ) (t : LazyTree n K) :
    (swapInTree target t).order = t.order := by
  cases t with
  | mk s v rk tg o cs =>
    rw [swapInTree]
    cases cs.find? (fun c ↦ c.slot == target) with
    | none => simp
    | some tc => cases tc; simp

omit [LinearOrder K] in
private theorem swapInTree_tag (target : ℕ) (t : LazyTree n K) :
    (swapInTree target t).tag = t.tag := by
  cases t with
  | mk s v rk tg o cs =>
    rw [swapInTree]
    cases cs.find? (fun c ↦ c.slot == target) with
    | none => simp
    | some tc => cases tc; simp

omit [LinearOrder K] in
private theorem swapInTree_slots (target : ℕ) (t : LazyTree n K) (hnd : t.slots.Nodup) :
    (swapInTree target t).slots = t.slots := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.slots_mk, List.nodup_cons] at hnd
    have hnd_cs : ∀ c ∈ cs, c.slots.Nodup := fun c hc ↦
      (List.nodup_flatten.mp hnd.2).1 c.slots (List.mem_map_of_mem hc)
    rw [swapInTree]
    cases hfind : cs.find? (fun c ↦ c.slot == target) with
    | none =>
      simp only [LazyTree.slots_mk, List.map_map]
      congr 2
      exact List.map_congr_left fun c hc ↦ swapInTree_slots target c (hnd_cs c hc)
    | some tc =>
      cases tc with
      | mk sc vc rkc tgc oc csc =>
        have htc_mem := List.mem_of_find?_eq_some hfind
        have htc_slot : sc = target := by simpa using List.find?_some hfind
        simp only [LazyTree.slots_mk, List.map_map]
        congr 2
        refine List.map_congr_left fun c hc ↦ ?_
        dsimp only [Function.comp_apply]
        split_ifs with hcs
        · have heq : c = LazyTree.mk sc vc rkc tgc oc csc := by
            by_contra hne
            have hflat : (cs.flatMap LazyTree.slots).Nodup := by
              simpa [List.flatMap] using hnd.2
            exact disjoint_of_nodup_flatMap hflat hc htc_mem hne
              (hcs ▸ c.slot_mem_slots) (htc_slot ▸ by simp)
          subst heq
          simp
        · rfl

omit [LinearOrder K] in
private theorem swapInTree_slotDepth (target : ℕ) (t : LazyTree n K) (q : ℕ)
    (hnd : t.slots.Nodup) :
    (swapInTree target t).slotDepth q = t.slotDepth q := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.slots_mk, List.nodup_cons] at hnd
    have hnd_cs : ∀ c ∈ cs, c.slots.Nodup := fun c hc ↦
      (List.nodup_flatten.mp hnd.2).1 c.slots (List.mem_map_of_mem hc)
    rw [swapInTree]
    cases hfind : cs.find? (fun c ↦ c.slot == target) with
    | none =>
      rw [LazyTree.slotDepth_mk, LazyTree.slotDepth_mk]
      by_cases hsq : s = q
      · simp [hsq]
      · simp only [hsq, ↓reduceIte, findSome?_attach_eq, List.findSome?_map]
        congr 1
        refine findSome?_congr_mem fun c hc ↦ ?_
        exact swapInTree_slotDepth target c q (hnd_cs c hc)
    | some tc =>
      cases tc with
      | mk sc vc rkc tgc oc csc =>
        have htc_mem := List.mem_of_find?_eq_some hfind
        have htc_slot : sc = target := by simpa using List.find?_some hfind
        rw [LazyTree.slotDepth_mk, LazyTree.slotDepth_mk]
        by_cases hsq : s = q
        · simp [hsq]
        · simp only [hsq, ↓reduceIte, findSome?_attach_eq, List.findSome?_map]
          congr 1
          have hflat : (cs.flatMap LazyTree.slots).Nodup := by
            simpa [List.flatMap] using hnd.2
          refine findSome?_congr_mem fun c hc ↦ ?_
          dsimp only [Function.comp_apply]
          split_ifs with hcs
          · have heq : c = LazyTree.mk sc vc rkc tgc oc csc := by
              by_contra hne
              exact disjoint_of_nodup_flatMap hflat hc htc_mem hne
                (hcs ▸ c.slot_mem_slots) (htc_slot ▸ by simp)
            subst heq
            rw [LazyTree.slotDepth_mk, LazyTree.slotDepth_mk]
          · rfl

omit [LinearOrder K] in
private theorem swapInTree_isBinomial {target : ℕ} {t : LazyTree n K}
    (hbin : t.IsBinomial) (hnd : t.slots.Nodup) :
    (swapInTree target t).IsBinomial := by
  match t with
  | .mk s v rk tg o cs =>
    rw [LazyTree.slots_mk, List.nodup_cons] at hnd
    have hnd_cs : ∀ c ∈ cs, c.slots.Nodup := fun c hc ↦
      (List.nodup_flatten.mp hnd.2).1 c.slots (List.mem_map_of_mem hc)
    obtain ⟨hords, hrec⟩ := LazyTree.isBinomial_mk_iff.mp hbin
    rw [swapInTree]
    cases hfind : cs.find? (fun c ↦ c.slot == target) with
    | none =>
      rw [LazyTree.isBinomial_mk_iff]
      refine ⟨?_, fun c' hc' ↦ ?_⟩
      · rw [List.map_map, ← hords]
        exact List.map_congr_left fun c _ ↦ swapInTree_order target c
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact swapInTree_isBinomial (hrec c hc) (hnd_cs c hc)
    | some tc =>
      cases tc with
      | mk sc vc rkc tgc oc csc =>
        have htc_mem := List.mem_of_find?_eq_some hfind
        have htc_slot : sc = target := by simpa using List.find?_some hfind
        rw [LazyTree.isBinomial_mk_iff]
        refine ⟨?_, fun c' hc' ↦ ?_⟩
        · rw [List.map_map, ← hords]
          refine List.map_congr_left fun c hc ↦ ?_
          dsimp only [Function.comp_apply]
          split_ifs with hcs
          · have heq : c = LazyTree.mk sc vc rkc tgc oc csc := by
              by_contra hne
              have hflat : (cs.flatMap LazyTree.slots).Nodup := by
                simpa [List.flatMap] using hnd.2
              exact disjoint_of_nodup_flatMap hflat hc htc_mem hne
                (hcs ▸ c.slot_mem_slots) (htc_slot ▸ by simp)
            subst heq
            simp
          · rfl
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split_ifs with hcs
          · have htc_bin := hrec _ htc_mem
            rw [LazyTree.isBinomial_mk_iff] at htc_bin ⊢
            exact htc_bin
          · exact hrec c hc

private theorem swapInTree_step {nodes : ℕ → Node n K} {loc : Fin n → Option ℕ}
    {t : LazyTree n K} {pOpt : Option ℕ} {acc : K} {s p : ℕ} {d : ℕ}
    (hrep : t.Represents nodes pOpt)
    (hnd : t.slots.Nodup)
    (hnd_v : t.vertices.Nodup)
    (hhe : HeapExcept s acc t)
    (hd : t.slotDepth s = some (d + 1))
    (hpar : (nodes s).parent = some p) :
    let t' := swapInTree s t
    let sw := swapWithParent nodes loc s p
    t'.Represents sw.1 pOpt ∧
      HeapExcept p acc t' ∧
      t'.slotDepth p = some d ∧
      t'.vertices.Perm t.vertices ∧
      (∀ w k, w ≠ (nodes s).vertex → ((w, k) ∈ t'.entries acc ↔ (w, k) ∈ t.entries acc)) ∧
      p ∈ t.slots ∧
      (p = t.slot → t'.vertex = (nodes s).vertex) ∧
      (p ≠ t.slot → t'.vertex = t.vertex ∧ t'.rootEffKey acc = t.rootEffKey acc) ∧
      (∀ s' ∉ t.slots, sw.1 s' = nodes s') ∧
      (∀ x, x ≠ (nodes s).vertex → x ≠ (nodes p).vertex → sw.2 x = loc x) ∧
      sw.2 (nodes s).vertex = some p ∧
      sw.2 (nodes p).vertex = some s ∧
      (sw.1 p).vertex = (nodes s).vertex ∧
      (sw.1 s).vertex = (nodes p).vertex ∧
      (∀ s', s' ≠ s → s' ≠ p → (sw.1 s').vertex = (nodes s').vertex) := by
  match t with
  | .mk s0 v0 rk0 tg0 o0 cs =>
    obtain ⟨hn0, hcr⟩ := LazyTree.represents_mk_iff.mp hrep
    rw [LazyTree.slots_mk, List.nodup_cons] at hnd
    rw [LazyTree.vertices_mk, List.nodup_cons] at hnd_v
    have hnd_cs : ∀ c ∈ cs, c.slots.Nodup := fun c hc ↦
      (List.nodup_flatten.mp hnd.2).1 c.slots (List.mem_map_of_mem hc)
    have hnd_cv : ∀ c ∈ cs, c.vertices.Nodup := fun c hc ↦
      (List.nodup_flatten.mp hnd_v.2).1 c.vertices (List.mem_map_of_mem hc)
    have hflat_s : (cs.flatMap LazyTree.slots).Nodup := by simpa [List.flatMap] using hnd.2
    rw [LazyTree.slotDepth_mk] at hd
    have hs0_ne : s0 ≠ s := by
      intro heq
      simp only [heq, ↓reduceIte, Option.some.injEq] at hd
      omega
    simp only [hs0_ne, ↓reduceIte, Option.map_eq_some_iff] at hd
    obtain ⟨d', hd', hd_eq⟩ := hd
    have hd'_eq : d' = d := by omega
    rw [hd'_eq] at hd'
    obtain ⟨_, ⟨c₀, hc₀_mem⟩, _, _, hc₀_d, _⟩ := List.findSome?_eq_some_iff.mp hd'
    have hs_in_c₀ : s ∈ c₀.slots := LazyTree.mem_slots_iff_exists_slotDepth.mpr ⟨d, hc₀_d⟩
    have hc₀_rep := hcr c₀ hc₀_mem
    cases d with
    | zero =>
      cases c₀ with
      | mk sc vc rkc tgc oc csc =>
        rw [LazyTree.slotDepth_mk] at hc₀_d
        have hsc_eq : sc = s := by
          by_contra hne
          simp only [hne, ↓reduceIte, Option.map_eq_some_iff] at hc₀_d
          obtain ⟨_, _, hcontra⟩ := hc₀_d
          omega
        subst hsc_eq
        obtain ⟨hnc, hccr⟩ := LazyTree.represents_mk_iff.mp hc₀_rep
        have hp_eq : p = s0 := by
          rw [hnc] at hpar
          exact Option.some.inj hpar.symm
        subst hp_eq
        have hfind : cs.find? (fun c ↦ c.slot == sc) = some (LazyTree.mk sc vc rkc tgc oc csc) := by
          have hne_none : cs.find? (fun c ↦ c.slot == sc) ≠ none := fun hnone ↦ by
            have := List.find?_eq_none.mp hnone _ hc₀_mem
            simp at this
          obtain ⟨c₁, hc₁_f⟩ := Option.ne_none_iff_exists'.mp hne_none
          have hc₁_mem := List.mem_of_find?_eq_some hc₁_f
          have hc₁_sl : c₁.slot = sc := by simpa using List.find?_some hc₁_f
          have hc₁_eq : c₁ = LazyTree.mk sc vc rkc tgc oc csc := by
            by_contra hne
            exact disjoint_of_nodup_flatMap hflat_s hc₁_mem hc₀_mem hne
              (hc₁_sl ▸ c₁.slot_mem_slots) (by simp)
          rw [← hc₁_eq]
          exact hc₁_f
        have hns_v : (nodes sc).vertex = vc := by rw [hnc]
        have hnp_v : (nodes p).vertex = v0 := by rw [hn0]
        have hv_ne : vc ≠ v0 := fun heq ↦
          hnd_v.1 (List.mem_flatten.mpr ⟨(LazyTree.mk sc vc rkc tgc oc csc).vertices,
            List.mem_map_of_mem hc₀_mem, heq ▸ by simp⟩)
        have hcs_other : ∀ c ∈ cs, c.slot ≠ sc → sc ∉ c.slots ∧ p ∉ c.slots := by
          intro c hc hne
          have hne_c : c ≠ LazyTree.mk sc vc rkc tgc oc csc := fun h ↦ hne (by rw [h]; simp)
          refine ⟨fun hm ↦ disjoint_of_nodup_flatMap hflat_s hc hc₀_mem hne_c hm (by simp),
            fun hm ↦ hnd.1 (List.mem_flatten.mpr ⟨c.slots, List.mem_map_of_mem hc, hm⟩)⟩
        have hgc_not : ∀ gc ∈ csc, ∀ s' ∈ gc.slots, s' ≠ sc ∧ s' ≠ p := by
          intro gc hgc s' hs'
          have hnd_c₀ := hnd_cs _ hc₀_mem
          rw [LazyTree.slots_mk, List.nodup_cons] at hnd_c₀
          have hs'_in : s' ∈ (csc.map LazyTree.slots).flatten :=
            List.mem_flatten.mpr ⟨gc.slots, List.mem_map_of_mem hgc, hs'⟩
          refine ⟨fun h ↦ hnd_c₀.1 (h ▸ hs'_in), fun h ↦ ?_⟩
          exact hnd.1 (List.mem_flatten.mpr ⟨(LazyTree.mk sc vc rkc tgc oc csc).slots,
            List.mem_map_of_mem hc₀_mem, h ▸ by simp [hs'_in]⟩)
        obtain ⟨l₁, l₂, hcs_eq⟩ := List.append_of_mem hc₀_mem
        have hnot_l12 : ∀ c ∈ l₁ ++ l₂, c.slot ≠ sc := by
          intro c hc hcs_eq'
          have hnd_split :
              ((LazyTree.mk sc vc rkc tgc oc csc).slots ++
                (l₁ ++ l₂).flatMap LazyTree.slots).Nodup := by
            have hp : cs.Perm (LazyTree.mk sc vc rkc tgc oc csc :: (l₁ ++ l₂)) :=
              hcs_eq ▸ List.perm_middle
            simpa [List.flatMap_cons] using (perm_flatMap LazyTree.slots hp).nodup_iff.mp hflat_s
          exact (List.nodup_append.mp hnd_split).2.2 sc (by simp) sc
            (List.mem_flatMap.mpr ⟨c, hc, hcs_eq' ▸ c.slot_mem_slots⟩) rfl
        set c₀' : LazyTree n K := LazyTree.mk sc v0 (rk0 - tgc) tgc oc csc
        have hmap_cs : (cs.map fun c ↦ if c.slot = sc then c₀' else c) = l₁ ++ c₀' :: l₂ := by
          rw [hcs_eq, List.map_append, List.map_cons]
          have h1 : (l₁.map fun c ↦ if c.slot = sc then c₀' else c) = l₁ :=
            list_map_eq_self fun c hc ↦ by simp [hnot_l12 c (List.mem_append_left _ hc)]
          have h2 : (l₂.map fun c ↦ if c.slot = sc then c₀' else c) = l₂ :=
            list_map_eq_self fun c hc ↦ by simp [hnot_l12 c (List.mem_append_right _ hc)]
          simp [h1, h2]
        have hmap_slot : ((cs.map fun c ↦ if c.slot = sc then c₀' else c).map LazyTree.slot) =
            cs.map LazyTree.slot := by
          rw [List.map_map]
          refine List.map_congr_left fun c _ ↦ ?_
          dsimp only [Function.comp_apply]
          split_ifs with hcs
          · simp [c₀', hcs]
          · rfl
        rw [heapExcept_mk_iff] at hhe
        simp only [hs0_ne, ↓reduceIte] at hhe
        obtain ⟨hhe_c₀_le, hhe_c₀⟩ := hhe _ hc₀_mem
        simp only [LazyTree.slot_mk, ↓reduceIte, LazyTree.children_mk, LazyTree.tag_mk] at hhe_c₀_le
        rw [heapExcept_mk_iff] at hhe_c₀
        simp only [↓reduceIte] at hhe_c₀
        dsimp only
        simp only [swapInTree, hfind, swapWithParent]
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp,
          fun _ ↦ by simp [hns_v], fun hne ↦ (hne rfl).elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [LazyTree.represents_mk_iff]
          refine ⟨?_, fun c' hc' ↦ ?_⟩
          · rw [updateNode_self, hn0, hnc, hmap_slot]
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            split_ifs with hcs
            · rw [LazyTree.represents_mk_iff]
              refine ⟨?_, fun gc hgc ↦ (hccr gc hgc).of_agree fun s' hs' ↦ ?_⟩
              · rw [updateNode_ne _ (Ne.symm hs0_ne), updateNode_self, hn0, hnc]
              · obtain ⟨h1, h2⟩ := hgc_not gc hgc s' hs'
                rw [updateNode_ne _ h2, updateNode_ne _ h1]
            · refine (hcr c hc).of_agree fun s' hs' ↦ ?_
              obtain ⟨hns, hnp⟩ := hcs_other c hc hcs
              have h1 : s' ≠ p := fun h ↦ hnp (h ▸ hs')
              have h2 : s' ≠ sc := fun h ↦ hns (h ▸ hs')
              rw [updateNode_ne _ h1, updateNode_ne _ h2]
        · rw [heapExcept_mk_iff]
          simp only [↓reduceIte]
          intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split_ifs with hcs
          · rw [LazyTree.isMinHeap_mk_iff]
            intro gc hgc
            have hkey : rk0 - tgc + (tgc + (tg0 + acc)) = rk0 + (tg0 + acc) := by abel
            rw [hkey]
            exact ⟨hhe_c₀_le gc hgc, hhe_c₀ gc hgc⟩
          · obtain ⟨hns, _⟩ := hcs_other c hc hcs
            exact isMinHeap_of_heapExcept_of_not_mem (hhe c hc).2 hns
        · rw [LazyTree.slotDepth_mk]; simp
        · rw [LazyTree.vertices_mk, LazyTree.vertices_mk, hmap_cs, hcs_eq]
          simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, c₀',
            LazyTree.vertices_mk]
          have hp1 : (v0 :: ((l₁.map LazyTree.vertices).flatten ++
              (vc :: (csc.map LazyTree.vertices).flatten ++
                (l₂.map LazyTree.vertices).flatten))).Perm
              (v0 :: vc :: ((l₁.map LazyTree.vertices).flatten ++
                ((csc.map LazyTree.vertices).flatten ++ (l₂.map LazyTree.vertices).flatten))) := by
            refine List.Perm.cons v0 ?_
            rw [List.cons_append]
            exact List.perm_middle
          have hp2 : (vc :: ((l₁.map LazyTree.vertices).flatten ++
              (v0 :: (csc.map LazyTree.vertices).flatten ++
                (l₂.map LazyTree.vertices).flatten))).Perm
              (vc :: v0 :: ((l₁.map LazyTree.vertices).flatten ++
                ((csc.map LazyTree.vertices).flatten ++ (l₂.map LazyTree.vertices).flatten))) := by
            refine List.Perm.cons vc ?_
            rw [List.cons_append]
            exact List.perm_middle
          exact (hp2.trans (List.Perm.swap v0 vc _)).trans hp1.symm
        · intro w k hw
          rw [hns_v] at hw
          have hkey : rk0 - tgc + (tgc + (tg0 + acc)) = rk0 + (tg0 + acc) := by abel
          rw [LazyTree.entries_mk, LazyTree.entries_mk, hmap_cs, hcs_eq]
          simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, c₀',
            LazyTree.entries_mk, hkey, List.mem_cons, List.mem_append, Prod.mk.injEq, or_assoc]
          constructor
          · rintro (⟨hweq, _⟩ | h1 | ⟨hweq, hkeq⟩ | h2 | h3)
            · exact (hw hweq).elim
            · exact Or.inr (Or.inl h1)
            · exact Or.inl ⟨hweq, hkeq⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
          · rintro (⟨hweq, hkeq⟩ | h1 | ⟨hweq, _⟩ | h2 | h3)
            · exact Or.inr (Or.inr (Or.inl ⟨hweq, hkeq⟩))
            · exact Or.inr (Or.inl h1)
            · exact (hw hweq).elim
            · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
        · intro s' hs'
          have h1 : s' ≠ p := fun h ↦ hs' (h ▸ by simp)
          have h2 : s' ≠ sc := fun h ↦ hs' (by
            simp only [LazyTree.slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
            exact Or.inr ⟨(LazyTree.mk sc vc rkc tgc oc csc).slots, ⟨_, hc₀_mem, rfl⟩,
              h ▸ by simp⟩)
          rw [updateNode_ne _ h1, updateNode_ne _ h2]
        · intro x hx1 hx2
          rw [updateLoc_ne _ hx1, updateLoc_ne _ hx2]
        · rw [updateLoc_self]
        · rw [updateLoc_ne _ (Ne.symm (hns_v ▸ hnp_v ▸ hv_ne)), updateLoc_self]
        · simp
        · rw [updateNode_ne _ (Ne.symm hs0_ne)]; simp
        · intro s' h1 h2
          rw [updateNode_ne _ h2, updateNode_ne _ h1]
    | succ d₁ =>
      have hc₀_slot_ne : c₀.slot ≠ s := by
        cases c₀ with
        | mk sc vc rkc tgc oc csc =>
          rw [LazyTree.slotDepth_mk] at hc₀_d
          intro heq
          simp only [LazyTree.slot_mk] at heq
          simp only [heq, ↓reduceIte, Option.some.injEq] at hc₀_d
          omega
      have hfind_none : cs.find? (fun c ↦ c.slot == s) = none := by
        rw [List.find?_eq_none]
        intro c hc
        simp only [beq_iff_eq]
        intro hcs
        by_cases heq : c = c₀
        · exact hc₀_slot_ne (heq ▸ hcs)
        · exact disjoint_of_nodup_flatMap hflat_s hc hc₀_mem heq (hcs ▸ c.slot_mem_slots) hs_in_c₀
      rw [heapExcept_mk_iff] at hhe
      simp only [hs0_ne, ↓reduceIte] at hhe
      obtain ⟨ih_rep, ih_he, ih_dep, ih_vp, ih_ent, ih_p_in, ih_p_root, ih_p_nroot,
          ih_ag, ih_loc_o, ih_loc_s, ih_loc_p, ih_nv_p, ih_nv_s, ih_nv_o⟩ :=
        swapInTree_step (nodes := nodes) (loc := loc) (pOpt := some s0) (acc := tg0 + acc)
          (s := s) (p := p) (d := d₁)
          hc₀_rep (hnd_cs c₀ hc₀_mem) (hnd_cv c₀ hc₀_mem) (hhe c₀ hc₀_mem).2 hc₀_d hpar
      have hp_ne_s0 : p ≠ s0 := fun heq ↦
        hnd.1 (List.mem_flatten.mpr ⟨c₀.slots, List.mem_map_of_mem hc₀_mem, heq ▸ ih_p_in⟩)
      have hother_disj : ∀ c ∈ cs, c ≠ c₀ → s ∉ c.slots ∧ p ∉ c.slots := fun c hc hne ↦
        ⟨fun hm ↦ disjoint_of_nodup_flatMap hflat_s hc hc₀_mem hne hm hs_in_c₀,
          fun hm ↦ disjoint_of_nodup_flatMap hflat_s hc hc₀_mem hne hm ih_p_in⟩
      obtain ⟨l₁, l₂, hcs_eq⟩ := List.append_of_mem hc₀_mem
      have hnot_l12 : ∀ c ∈ l₁ ++ l₂, c ≠ c₀ := by
        intro c hc heq
        subst heq
        have hnd_split : (c.slots ++ (l₁ ++ l₂).flatMap LazyTree.slots).Nodup := by
          have hp : cs.Perm (c :: (l₁ ++ l₂)) := hcs_eq ▸ List.perm_middle
          simpa [List.flatMap_cons] using (perm_flatMap LazyTree.slots hp).nodup_iff.mp hflat_s
        exact (List.nodup_append.mp hnd_split).2.2 c.slot c.slot_mem_slots c.slot
          (List.mem_flatMap.mpr ⟨c, hc, c.slot_mem_slots⟩) rfl
      have hmap_cs : cs.map (swapInTree s) = l₁ ++ swapInTree s c₀ :: l₂ := by
        rw [hcs_eq, List.map_append, List.map_cons]
        have h1 : l₁.map (swapInTree s) = l₁ := list_map_eq_self fun c hc ↦
          swapInTree_of_not_mem (hother_disj c (by rw [hcs_eq]; simp [hc])
            (hnot_l12 c (List.mem_append_left _ hc))).1
        have h2 : l₂.map (swapInTree s) = l₂ := list_map_eq_self fun c hc ↦
          swapInTree_of_not_mem (hother_disj c (by rw [hcs_eq]; simp [hc])
            (hnot_l12 c (List.mem_append_right _ hc))).1
        rw [h1, h2]
      have hmap_slot : (cs.map (swapInTree s)).map LazyTree.slot = cs.map LazyTree.slot := by
        rw [List.map_map]
        exact List.map_congr_left fun c _ ↦ swapInTree_slot s c
      dsimp only
      simp only [swapInTree, hfind_none]
      refine ⟨?_, ?_, ?_, ?_, ?_,
        by simp only [LazyTree.slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
           exact Or.inr ⟨c₀.slots, ⟨c₀, hc₀_mem, rfl⟩, ih_p_in⟩,
        fun heq ↦ (hp_ne_s0 heq).elim, fun _ ↦ ⟨rfl, rfl⟩,
        fun s' hs' ↦ ih_ag s' fun hm ↦ hs' (by
          simp only [LazyTree.slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
          exact Or.inr ⟨c₀.slots, ⟨c₀, hc₀_mem, rfl⟩, hm⟩),
        ih_loc_o, ih_loc_s, ih_loc_p, ih_nv_p, ih_nv_s, ih_nv_o⟩
      · rw [LazyTree.represents_mk_iff]
        refine ⟨?_, fun c' hc' ↦ ?_⟩
        · dsimp only [swapWithParent]
          rw [updateNode_ne _ (Ne.symm hp_ne_s0), updateNode_ne _ hs0_ne, hn0, hmap_slot]
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c = c₀
          · subst heq; exact ih_rep
          · obtain ⟨hns, hnp⟩ := hother_disj c hc heq
            rw [swapInTree_of_not_mem hns]
            refine (hcr c hc).of_agree fun s' hs' ↦ ?_
            dsimp only [swapWithParent]
            have h1 : s' ≠ p := fun h ↦ hnp (h ▸ hs')
            have h2 : s' ≠ s := fun h ↦ hns (h ▸ hs')
            rw [updateNode_ne _ h1, updateNode_ne _ h2]
      · rw [heapExcept_mk_iff]
        simp only [Ne.symm hp_ne_s0, ↓reduceIte]
        intro c' hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases heq : c = c₀
        · subst heq
          refine ⟨?_, ih_he⟩
          rw [swapInTree_slot s c]
          split_ifs with hcp
          · intro gc' hgc'
            have hle_c : rk0 + (tg0 + acc) ≤ c.rootEffKey (tg0 + acc) := by
              have h1 := (hhe c hc).1
              simp only [hc₀_slot_ne, ↓reduceIte] at h1
              exact h1
            have hgc'_mem : (gc'.vertex, gc'.rootEffKey ((swapInTree s c).tag + (tg0 + acc))) ∈
                (swapInTree s c).entries (tg0 + acc) := by
              cases hsc : swapInTree s c with
              | mk s' v' rk' tg' o' cs' =>
                rw [hsc] at hgc'
                simp only [LazyTree.entries_mk, LazyTree.tag_mk, LazyTree.children_mk,
                  List.mem_cons, List.mem_flatten, List.mem_map] at hgc' ⊢
                exact Or.inr ⟨gc'.entries (tg' + (tg0 + acc)), ⟨gc', hgc', rfl⟩,
                  gc'.root_mem_entries _⟩
            have hgc'_ne_u : gc'.vertex ≠ (nodes s).vertex := by
              have hroot_v : (swapInTree s c).vertex = (nodes s).vertex := ih_p_root hcp.symm
              have hnd_v' : (swapInTree s c).vertices.Nodup :=
                ih_vp.nodup_iff.mpr (hnd_cv c hc)
              cases hsc : swapInTree s c with
              | mk s' v' rk' tg' o' cs' =>
                rw [hsc] at hgc' hroot_v hnd_v'
                simp only [LazyTree.vertex_mk, LazyTree.children_mk, LazyTree.vertices_mk,
                  List.nodup_cons] at hgc' hroot_v hnd_v'
                intro hveq
                exact hnd_v'.1 (List.mem_flatten.mpr ⟨gc'.vertices, List.mem_map_of_mem hgc',
                  by rw [hroot_v, ← hveq]; exact gc'.vertex_mem_vertices⟩)
            have hin_orig := (ih_ent gc'.vertex _ hgc'_ne_u).mp hgc'_mem
            have hc_root_le : c.rootEffKey (tg0 + acc) ≤
                gc'.rootEffKey ((swapInTree s c).tag + (tg0 + acc)) := by
              cases c with
              | mk sc vc rkc tgc oc csc =>
                have hhe_c := (hhe _ hc).2
                simp only [LazyTree.slot_mk] at hc₀_slot_ne hcp
                rw [heapExcept_mk_iff] at hhe_c
                simp only [hc₀_slot_ne, ↓reduceIte] at hhe_c
                simp only [LazyTree.entries_mk, List.mem_cons, Prod.mk.injEq, List.mem_flatten,
                  List.mem_map] at hin_orig
                rcases hin_orig with ⟨_, heq_k⟩ | ⟨_, ⟨d_c, hd_c, rfl⟩, hin_dc⟩
                · rw [heq_k]; exact le_rfl
                · obtain ⟨hle_dc, hhe_dc⟩ := hhe_c d_c hd_c
                  by_cases hdc_s : d_c.slot = s
                  · simp only [hdc_s, ↓reduceIte] at hle_dc
                    cases d_c with
                    | mk sd vd rkd tgd od csd =>
                      simp only [LazyTree.slot_mk] at hdc_s
                      subst hdc_s
                      rw [heapExcept_mk_iff] at hhe_dc
                      simp only [↓reduceIte] at hhe_dc
                      simp only [LazyTree.entries_mk, List.mem_cons, Prod.mk.injEq,
                        List.mem_flatten, List.mem_map] at hin_dc
                      rcases hin_dc with ⟨hveq, _⟩ | ⟨_, ⟨gd, hgd, rfl⟩, hin_gd⟩
                      · exfalso
                        have hvd : (nodes sd).vertex = vd := by
                          have hrep_dc := ((LazyTree.represents_mk_iff.mp hc₀_rep).2 _ hd_c).root_eq
                          simp only [LazyTree.slot_mk, LazyTree.vertex_mk] at hrep_dc
                          rw [hrep_dc]
                        exact hgc'_ne_u (hveq.trans hvd.symm)
                      · exact le_trans (hle_dc gd hgd)
                          ((hhe_dc gd hgd).root_le_of_mem_entries hin_gd)
                  · simp only [hdc_s, ↓reduceIte] at hle_dc
                    have hs_not_dc : s ∉ d_c.slots := by
                      intro hm
                      have hrep_dc := (LazyTree.represents_mk_iff.mp hc₀_rep).2 d_c hd_c
                      obtain ⟨sp, hsp_in, hpar_sp⟩ :=
                        parent_of_mem_slots_ne_root hrep_dc hm (Ne.symm hdc_s)
                      rw [hpar] at hpar_sp
                      have hsp_eq : sp = p := Option.some.inj hpar_sp.symm
                      rw [hsp_eq, ← hcp] at hsp_in
                      have hnd_c := hnd_cs _ hc
                      rw [LazyTree.slots_mk, List.nodup_cons] at hnd_c
                      exact hnd_c.1 (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hd_c, hsp_in⟩)
                    exact le_trans hle_dc
                      ((isMinHeap_of_heapExcept_of_not_mem hhe_dc hs_not_dc).root_le_of_mem_entries
                        hin_dc)
            exact le_trans hle_c hc_root_le
          · have h1 := (hhe c hc).1
            simp only [hc₀_slot_ne, ↓reduceIte] at h1
            rw [(ih_p_nroot (Ne.symm hcp)).2]
            exact h1
        · obtain ⟨hns, hnp⟩ := hother_disj c hc heq
          rw [swapInTree_of_not_mem hns]
          have hcs_ne : c.slot ≠ s := fun h ↦ hns (h ▸ c.slot_mem_slots)
          have hcp_ne : c.slot ≠ p := fun h ↦ hnp (h ▸ c.slot_mem_slots)
          obtain ⟨hle, hhe_c⟩ := hhe c hc
          simp only [hcs_ne, ↓reduceIte] at hle
          simp only [hcp_ne, ↓reduceIte]
          exact ⟨hle, heapExcept_of_isMinHeap (isMinHeap_of_heapExcept_of_not_mem hhe_c hns)⟩
      · rw [LazyTree.slotDepth_mk]
        simp only [Ne.symm hp_ne_s0, ↓reduceIte, findSome?_attach_eq]
        have hne_none : ((cs.map (swapInTree s)).findSome? (LazyTree.slotDepth p)) ≠ none := by
          intro hnone
          have h0 := List.findSome?_eq_none_iff.mp hnone _ (List.mem_map_of_mem hc₀_mem)
          simp [ih_dep] at h0
        obtain ⟨d_got, hd_got⟩ := Option.ne_none_iff_exists'.mp hne_none
        obtain ⟨l₁', c_got, l₂', heq_l, hcg_d, _⟩ := List.findSome?_eq_some_iff.mp hd_got
        have hc_got : c_got ∈ cs.map (swapInTree s) := heq_l ▸ by simp
        obtain ⟨c_orig, hc_orig, rfl⟩ := List.mem_map.mp hc_got
        have heq_c : c_orig = c₀ := by
          by_contra hne
          obtain ⟨hns, hnp⟩ := hother_disj c_orig hc_orig hne
          rw [swapInTree_of_not_mem hns] at hcg_d
          exact hnp (LazyTree.mem_slots_iff_exists_slotDepth.mpr ⟨d_got, hcg_d⟩)
        subst heq_c
        rw [ih_dep] at hcg_d
        have : d_got = d₁ := Option.some.inj hcg_d.symm
        subst this
        simp [hd_got]
      · rw [LazyTree.vertices_mk, LazyTree.vertices_mk, hmap_cs, hcs_eq]
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
        exact List.Perm.cons v0 (List.Perm.append_left _ (List.Perm.append_right _ ih_vp))
      · intro w k hw
        rw [LazyTree.entries_mk, LazyTree.entries_mk, hmap_cs, hcs_eq]
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          List.mem_cons, List.mem_append]
        constructor
        · rintro (h0 | h1 | h2 | h3)
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl ((ih_ent w k hw).mp h2)))
          · exact Or.inr (Or.inr (Or.inr h3))
        · rintro (h0 | h1 | h2 | h3)
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl ((ih_ent w k hw).mpr h2)))
          · exact Or.inr (Or.inr (Or.inr h3))

/-- Exact specification of Appendix A `bubbleUp`: climbs from depth `d` to the root in `≤ d + 1`
steps, moving `(nodes s).vertex` to the root while preserving all other effective keys, `loc`
pointers, binomial structure, and `HeapExcept t.slot 0` (making all children of the root valid
min-heaps). -/
theorem bubbleUp_spec {nodes : ℕ → Node n K} {loc : Fin n → Option ℕ}
    {t : LazyTree n K} {s : ℕ} {d : ℕ}
    (hbin : t.IsBinomial) (hrep : t.Represents nodes none) (hnd : t.slots.Nodup)
    (hnd_v : t.vertices.Nodup) (hhe : HeapExcept s 0 t)
    (hloc : ∀ w s', w ∈ t.vertices → (loc w = some s' ↔ s' ∈ t.slots ∧ (nodes s').vertex = w))
    (hd : t.slotDepth s = some d) (fuel : ℕ) (hfuel : d ≤ fuel) :
    let res := bubbleUp fuel s nodes loc
    res.time ≤ d + 1 ∧
      res.ret.1 = t.slot ∧
      ∃ t' : LazyTree n K,
        t'.slot = t.slot ∧
        t'.vertex = (nodes s).vertex ∧
        t'.tag = t.tag ∧
        t'.order = t.order ∧
        t'.slots = t.slots ∧
        t'.IsBinomial ∧
        t'.Represents res.ret.2.1 none ∧
        HeapExcept t.slot 0 t' ∧
        t'.vertices.Perm t.vertices ∧
        (∀ w k, w ≠ (nodes s).vertex → ((w, k) ∈ t'.entries 0 ↔ (w, k) ∈ t.entries 0)) ∧
        (∀ s' ∉ t.slots, res.ret.2.1 s' = nodes s') ∧
        (∀ w, w ∉ t.vertices → res.ret.2.2 w = loc w) ∧
        (∀ w s', w ∈ t.vertices →
          (res.ret.2.2 w = some s' ↔ s' ∈ t.slots ∧ (res.ret.2.1 s').vertex = w)) := by
  induction d generalizing t s nodes loc fuel with
  | zero =>
    have hs_eq : s = t.slot := by
      cases t with
      | mk s0 v0 rk0 tg0 o0 cs =>
        rw [LazyTree.slotDepth_mk] at hd
        by_contra hne
        simp only [LazyTree.slot_mk] at hne
        simp only [Ne.symm hne, ↓reduceIte, Option.map_eq_some_iff] at hd
        obtain ⟨_, _, hcontra⟩ := hd
        omega
    subst hs_eq
    have hpar_none : (nodes t.slot).parent = none := by rw [hrep.root_eq]
    have hv_eq : (nodes t.slot).vertex = t.vertex := by rw [hrep.root_eq]
    have hbub : bubbleUp fuel t.slot nodes loc = ⟨(t.slot, nodes, loc), 1⟩ := by
      cases fuel with
      | zero => rfl
      | succ f' => simp [bubbleUp, hpar_none]
    dsimp only
    rw [hbub]
    exact ⟨le_rfl, rfl, t, rfl, hv_eq.symm, rfl, rfl, rfl, hbin, hrep, hhe,
      List.Perm.refl _, fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hloc⟩
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hs_in : s ∈ t.slots := LazyTree.mem_slots_iff_exists_slotDepth.mpr ⟨d + 1, hd⟩
      have hs_ne : s ≠ t.slot := by
        cases t with
        | mk s0 v0 rk0 tg0 o0 cs =>
          rw [LazyTree.slotDepth_mk] at hd
          intro heq
          simp only [LazyTree.slot_mk] at heq
          simp only [heq.symm, ↓reduceIte, Option.some.injEq] at hd
          omega
      obtain ⟨p, hp_in, hpar⟩ := parent_of_mem_slots_ne_root hrep hs_in hs_ne
      obtain ⟨hrep₁, hhe₁, hdep₁, hvp₁, hent₁, _, _, _, hag₁, hloc_o₁, hloc_s₁, hloc_p₁,
          hnv_p₁, hnv_s₁, hnv_o₁⟩ :=
        swapInTree_step (nodes := nodes) (loc := loc) (pOpt := none) (acc := 0)
          hrep hnd hnd_v hhe hd hpar
      set t₁ := swapInTree s t
      set nodes₁ := (swapWithParent nodes loc s p).1
      set loc₁ := (swapWithParent nodes loc s p).2
      have ht₁_sl : t₁.slots = t.slots := swapInTree_slots s t hnd
      have ht₁_slot : t₁.slot = t.slot := swapInTree_slot s t
      have ht₁_tag : t₁.tag = t.tag := swapInTree_tag s t
      have ht₁_ord : t₁.order = t.order := swapInTree_order s t
      have ht₁_bin : t₁.IsBinomial := swapInTree_isBinomial hbin hnd
      have hsp_ne : s ≠ p := by
        intro heq
        have hsd := swapInTree_slotDepth s t s hnd
        rw [← heq] at hdep₁
        rw [hdep₁, hd] at hsd
        have : d = d + 1 := Option.some.inj hsd
        omega
      have hv_sp_ne : (nodes s).vertex ≠ (nodes p).vertex := by
        intro hveq
        have h1 : loc (nodes s).vertex = some s :=
          (hloc _ s (hrep.vertex_mem_of_mem_slots hs_in)).mpr ⟨hs_in, rfl⟩
        have h2 : loc (nodes p).vertex = some p :=
          (hloc _ p (hrep.vertex_mem_of_mem_slots hp_in)).mpr ⟨hp_in, rfl⟩
        rw [hveq, h2] at h1
        exact hsp_ne (Option.some.inj h1.symm)
      have hloc₁ : ∀ w s', w ∈ t₁.vertices →
          (loc₁ w = some s' ↔ s' ∈ t₁.slots ∧ (nodes₁ s').vertex = w) := by
        intro w s' hw
        have hw_orig : w ∈ t.vertices := hvp₁.subset hw
        rw [ht₁_sl]
        by_cases hws : w = (nodes s).vertex
        · subst hws
          rw [hloc_s₁]
          constructor
          · rintro ⟨rfl⟩; exact ⟨hp_in, hnv_p₁⟩
          · rintro ⟨hs'_in, hvs'⟩
            by_cases hs'p : s' = p
            · rw [hs'p]
            · exfalso
              by_cases hs's : s' = s
              · subst hs's; exact hv_sp_ne (hvs'.symm.trans hnv_s₁)
              · rw [hnv_o₁ s' hs's hs'p] at hvs'
                have hloc_s := (hloc _ s (hrep.vertex_mem_of_mem_slots hs_in)).mpr ⟨hs_in, rfl⟩
                have hloc_s' := (hloc _ s' hw_orig).mpr ⟨hs'_in, hvs'⟩
                rw [hloc_s] at hloc_s'
                exact hs's (Option.some.inj hloc_s'.symm)
        · by_cases hwp : w = (nodes p).vertex
          · subst hwp
            rw [hloc_p₁]
            constructor
            · rintro ⟨rfl⟩; exact ⟨hs_in, hnv_s₁⟩
            · rintro ⟨hs'_in, hvs'⟩
              by_cases hs's : s' = s
              · rw [hs's]
              · exfalso
                by_cases hs'p : s' = p
                · subst hs'p; exact hv_sp_ne (hnv_p₁.symm.trans hvs')
                · rw [hnv_o₁ s' hs's hs'p] at hvs'
                  have hloc_p := (hloc _ p (hrep.vertex_mem_of_mem_slots hp_in)).mpr ⟨hp_in, rfl⟩
                  have hloc_s' := (hloc _ s' hw_orig).mpr ⟨hs'_in, hvs'⟩
                  rw [hloc_p] at hloc_s'
                  exact hs'p (Option.some.inj hloc_s'.symm)
          · rw [hloc_o₁ w hws hwp, hloc w s' hw_orig]
            constructor
            · rintro ⟨hs'_in, hvs'⟩
              have hs's : s' ≠ s := fun h ↦ hws (hvs'.symm.trans (h ▸ rfl))
              have hs'p : s' ≠ p := fun h ↦ hwp (hvs'.symm.trans (h ▸ rfl))
              exact ⟨hs'_in, (hnv_o₁ s' hs's hs'p).trans hvs'⟩
            · rintro ⟨hs'_in, hvs'⟩
              have hs's : s' ≠ s := fun h ↦ hwp (hvs'.symm.trans (h ▸ hnv_s₁))
              have hs'p : s' ≠ p := fun h ↦ hws (hvs'.symm.trans (h ▸ hnv_p₁))
              exact ⟨hs'_in, (hnv_o₁ s' hs's hs'p).symm.trans hvs'⟩
      obtain ⟨htime, hroot, t', ht'_slot, ht'_v, ht'_tag, ht'_ord, ht'_sl, ht'_bin, ht'_rep,
          ht'_he, ht'_vp, ht'_ent, ht'_ag, ht'_loc_o, ht'_loc_in⟩ :=
        ih ht₁_bin hrep₁ (ht₁_sl ▸ hnd) (hvp₁.nodup_iff.mpr hnd_v) hhe₁ hloc₁ hdep₁ fuel'
          (by omega)
      have hbub_step : bubbleUp (fuel' + 1) s nodes loc =
          let res := bubbleUp fuel' p nodes₁ loc₁
          ⟨res.ret, 1 + res.time⟩ := by
        simp [bubbleUp, hpar, nodes₁, loc₁]
      dsimp only
      rw [hbub_step]
      dsimp only
      refine ⟨by omega, hroot.trans ht₁_slot, t', ht'_slot.trans ht₁_slot,
        ht'_v.trans hnv_p₁, ht'_tag.trans ht₁_tag, ht'_ord.trans ht₁_ord, ht'_sl.trans ht₁_sl,
        ht'_bin, ht'_rep, ht₁_slot ▸ ht'_he, ht'_vp.trans hvp₁, ?_, ?_, ?_, ?_⟩
      · intro w k hw
        have hw' : w ≠ (nodes₁ p).vertex := hnv_p₁.symm ▸ hw
        exact (ht'_ent w k hw').trans (hent₁ w k hw)
      · intro s' hs'
        rw [ht'_ag s' (ht₁_sl ▸ hs'), hag₁ s' hs']
      · intro w hw
        have hw₁ : w ∉ t₁.vertices := fun hm ↦ hw (hvp₁.subset hm)
        have hws : w ≠ (nodes s).vertex := fun h ↦ hw (h ▸ hrep.vertex_mem_of_mem_slots hs_in)
        have hwp : w ≠ (nodes p).vertex := fun h ↦ hw (h ▸ hrep.vertex_mem_of_mem_slots hp_in)
        rw [ht'_loc_o w hw₁, hloc_o₁ w hws hwp]
      · intro w s' hw
        have hw₁ : w ∈ t₁.vertices := hvp₁.symm.subset hw
        simpa [ht₁_sl] using ht'_loc_in w s' hw₁

end Papers.arxiv_2503_11526.BinomialHeap
