module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Multi-Way Co-Ranking:
   Index-Space Partitioning of Sorted Sequences Without Merge", arXiv:2510.22882,
   https://arxiv.org/abs/2510.22882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Order.Defs.LinearOrder

/-!
# Indexed (Addressable) Binary Heap

Computable indexed binary min-heap over a fixed identifier set `Fin m` with arbitrary
`LinearOrder` keys, formalizing Section 4 and Algorithm 1 (`main.tex:162-179`) of
Amit Joshi, *Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge*,
`arXiv:2510.22882`.

A max-heap over keys `κ` is obtained identically via `OrderDual κ` (`κᵒᵈ`).

## Main definitions

- `IndexedMinHeap`: fixed-capacity indexed binary min-heap storing `size`, `heap`, `pos`, `key`.
- `IndexedMinHeap.WellFormed`: bijection, key-presence, and binary min-heap ordering invariants.
- `IndexedMinHeap.empty`, `IndexedMinHeap.peek`, `IndexedMinHeap.insertWithCost`,
  `IndexedMinHeap.updateKeyWithCost`, `IndexedMinHeap.buildWithCost`: core interface operations
  with explicit sift-swap cost accounting.

## Main results

- `IndexedMinHeap.empty_wellFormed`, `IndexedMinHeap.insertWithCost_spec`,
  `IndexedMinHeap.updateKeyWithCost_spec`, `IndexedMinHeap.buildWithCost_spec`: full invariant
  preservation and exact `≤ Nat.log 2 m` (`O(log m)`) per-operation sift bounds.
- `IndexedMinHeap.WellFormed.peek_isMin`, `IndexedMinHeap.WellFormed.peek_full_eq_inf'`,
  `IndexedMinHeap.WellFormed.peek_full_dual_eq_sup'`: `O(1)` root lookup returns the exact
  minimum/maximum.
- `IndexedMinHeap.spaceWords`: linear `3 * m + 1` (`O(m)`) memory footprint.
-/

public section

namespace Papers.arxiv_2510_22882

/-- Indexed (addressable) binary min-heap over the fixed identifier set `Fin m`
(Section 4, Algorithm 1, `main.tex:162-179`). -/
@[ext] public structure IndexedMinHeap (m : ℕ) (κ : Type*) where
  /-- Number of identifiers currently stored in the heap (`≤ m`). -/
  size : ℕ
  /-- Heap array mapping active slots `0, ..., size - 1` to identifiers. -/
  heap : Fin m → Fin m
  /-- Reverse position index mapping each present identifier to its heap slot. -/
  pos : Fin m → Option (Fin m)
  /-- Priority key table mapping each present identifier to its current key. -/
  key : Fin m → Option κ

namespace IndexedMinHeap

variable {m : ℕ} {κ : Type*}

/-- Parent slot `(i - 1) / 2` in a 0-indexed binary heap. -/
@[expose] public def parent (i : Fin m) : Fin m :=
  ⟨(i.val - 1) / 2, by omega⟩

@[simp] public theorem parent_val (i : Fin m) : (parent i).val = (i.val - 1) / 2 := rfl

/-- Linear memory footprint (in words) of the three `m`-element tables (`heap`, `pos`, `key`)
plus the `size` scalar (`O(m)` space, `main.tex:165-170, 325`). -/
@[expose] public def spaceWords (m : ℕ) : ℕ :=
  3 * m + 1

/-- Explicit linear formula for `IndexedMinHeap.spaceWords`. -/
public theorem spaceWords_eq (m : ℕ) : spaceWords m = 3 * m + 1 :=
  rfl

/-- Empty indexed binary heap over `Fin m`. -/
@[expose] public def empty (m : ℕ) (κ : Type*) : IndexedMinHeap m κ where
  size := 0
  heap := id
  pos := fun _ ↦ none
  key := fun _ ↦ none

/-- Structural bijection and key-presence invariant (all heap invariants except heap order). -/
public structure LayoutWF (h : IndexedMinHeap m κ) : Prop where
  /-- Heap size never exceeds capacity `m`. -/
  size_le : h.size ≤ m
  /-- Every active slot `i < size` maps back to `i` via `pos (heap i)`. -/
  pos_heap : ∀ i : Fin m, i.val < h.size → h.pos (h.heap i) = some i
  /-- Every present identifier `id` with `pos id = some i` sits at `heap i` with `i < size`. -/
  heap_pos : ∀ id i : Fin m, h.pos id = some i → i.val < h.size ∧ h.heap i = id
  /-- An identifier has a key if and only if it is present in the heap. -/
  key_isSome_iff : ∀ id : Fin m, (h.key id).isSome ↔ (h.pos id).isSome

/-- Full binary min-heap invariant (`LayoutWF` plus parent-child ordering). -/
public structure WellFormed [LinearOrder κ] (h : IndexedMinHeap m κ) : Prop
    extends LayoutWF h where
  /-- Every non-root active node has key `≥` its parent's key. -/
  heap_order : ∀ i : Fin m, 0 < i.val → i.val < h.size →
    ∀ kp kc : κ,
      h.key (h.heap (parent i)) = some kp →
      h.key (h.heap i) = some kc → kp ≤ kc

/-- `O(1)` root query returning `(key, id)` of the minimum element (`main.tex:177`). -/
@[expose] public def peek (h : IndexedMinHeap m κ) : Option (κ × Fin m) :=
  if hsz : 0 < h.size ∧ 0 < m then
    let rootId := h.heap ⟨0, hsz.2⟩
    match h.key rootId with
    | some k => some (k, rootId)
    | none => none
  else
    none

/-- Swap two heap slots `i` and `j`, updating both `heap` and `pos` while preserving `key`. -/
@[expose] public def swapSlots (h : IndexedMinHeap m κ) (i j : Fin m) : IndexedMinHeap m κ :=
  let u := h.heap i
  let v := h.heap j
  { size := h.size
    heap := Function.update (Function.update h.heap i v) j u
    pos := Function.update (Function.update h.pos u (some j)) v (some i)
    key := h.key }

private theorem LayoutWF.heap_injective {h : IndexedMinHeap m κ} (hwf : h.LayoutWF)
    {i j : Fin m} (hi : i.val < h.size) (hj : j.val < h.size)
    (heq : h.heap i = h.heap j) : i = j := by
  have h1 := hwf.pos_heap i hi
  have h2 := hwf.pos_heap j hj
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

private theorem LayoutWF.key_of_lt {h : IndexedMinHeap m κ} (hwf : h.LayoutWF)
    {i : Fin m} (hi : i.val < h.size) : ∃ k : κ, h.key (h.heap i) = some k := by
  have hsome : (h.pos (h.heap i)).isSome = true := by
    rw [hwf.pos_heap i hi]
    rfl
  exact Option.isSome_iff_exists.mp ((hwf.key_isSome_iff (h.heap i)).mpr hsome)

private theorem swapSlots_size (h : IndexedMinHeap m κ) (i j : Fin m) :
    (h.swapSlots i j).size = h.size := rfl

private theorem swapSlots_key (h : IndexedMinHeap m κ) (i j : Fin m) :
    (h.swapSlots i j).key = h.key := rfl

private theorem swapSlots_heap_apply (h : IndexedMinHeap m κ) (i j k : Fin m) :
    (h.swapSlots i j).heap k =
      if k = j then h.heap i else if k = i then h.heap j else h.heap k := by
  simp [swapSlots, Function.update_apply]

private theorem swapSlots_heap_left (h : IndexedMinHeap m κ) (i j : Fin m) :
    (h.swapSlots i j).heap i = h.heap j := by
  rw [swapSlots_heap_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem swapSlots_heap_right (h : IndexedMinHeap m κ) (i j : Fin m) :
    (h.swapSlots i j).heap j = h.heap i := by
  rw [swapSlots_heap_apply]
  simp

private theorem swapSlots_heap_other (h : IndexedMinHeap m κ) {i j k : Fin m}
    (hki : k ≠ i) (hkj : k ≠ j) : (h.swapSlots i j).heap k = h.heap k := by
  rw [swapSlots_heap_apply]
  simp [hki, hkj]

private theorem LayoutWF.swapSlots {h : IndexedMinHeap m κ} (hwf : h.LayoutWF)
    {i j : Fin m} (hi : i.val < h.size) (hj : j.val < h.size) :
    (h.swapSlots i j).LayoutWF := by
  by_cases hij : i = j
  · subst hij
    refine ⟨hwf.size_le, ?_, ?_, ?_⟩
    · intro k hk
      simp only [IndexedMinHeap.swapSlots, Function.update_apply]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : h.heap k ≠ h.heap i := fun heq ↦ hki (hwf.heap_injective hk hi heq)
        simp [hki, hne, hwf.pos_heap k hk]
    · intro id k hk
      simp only [IndexedMinHeap.swapSlots, Function.update_apply] at hk ⊢
      by_cases hid : id = h.heap i
      · subst hid
        simp only [↓reduceIte, Option.some.injEq] at hk
        subst hk
        simp [hi]
      · simp only [hid, ↓reduceIte] at hk
        have ⟨hk_lt, hhk⟩ := hwf.heap_pos id k hk
        have hki : k ≠ i := fun hEq ↦ hid (hEq ▸ hhk.symm)
        simp [hk_lt, hki, hhk]
    · intro id
      simp only [IndexedMinHeap.swapSlots, Function.update_apply]
      by_cases hid : id = h.heap i
      · subst hid
        simp only [↓reduceIte, Option.isSome_some, iff_true]
        rw [hwf.key_isSome_iff, hwf.pos_heap i hi]
        rfl
      · simp [hid, hwf.key_isSome_iff]
  · have huv : h.heap i ≠ h.heap j := fun heq ↦ hij (hwf.heap_injective hi hj heq)
    refine ⟨hwf.size_le, ?_, ?_, ?_⟩
    · intro k hk
      simp only [IndexedMinHeap.swapSlots, Function.update_apply]
      by_cases hkj : k = j
      · subst hkj
        simp [huv]
      · by_cases hki : k = i
        · subst hki
          simp [hkj]
        · have hku : h.heap k ≠ h.heap i := fun heq ↦ hki (hwf.heap_injective hk hi heq)
          have hkv : h.heap k ≠ h.heap j := fun heq ↦ hkj (hwf.heap_injective hk hj heq)
          simp [hkj, hki, hku, hkv, hwf.pos_heap k hk]
    · intro id k hk
      simp only [IndexedMinHeap.swapSlots, Function.update_apply] at hk ⊢
      by_cases hidv : id = h.heap j
      · subst hidv
        simp only [↓reduceIte, Option.some.injEq] at hk
        subst hk
        simp [hi, hij]
      · by_cases hidu : id = h.heap i
        · subst hidu
          simp only [hidv, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          simp [hj]
        · simp only [hidv, hidu, ↓reduceIte] at hk
          have ⟨hk_lt, hhk⟩ := hwf.heap_pos id k hk
          have hki : k ≠ i := fun hEq ↦ hidu (hEq ▸ hhk.symm)
          have hkj : k ≠ j := fun hEq ↦ hidv (hEq ▸ hhk.symm)
          simp [hk_lt, hki, hkj, hhk]
    · intro id
      simp only [IndexedMinHeap.swapSlots, Function.update_apply]
      by_cases hidv : id = h.heap j
      · subst hidv
        simp only [↓reduceIte, Option.isSome_some, iff_true]
        rw [hwf.key_isSome_iff, hwf.pos_heap j hj]
        rfl
      · by_cases hidu : id = h.heap i
        · subst hidu
          simp only [hidv, ↓reduceIte, Option.isSome_some, iff_true]
          rw [hwf.key_isSome_iff, hwf.pos_heap i hi]
          rfl
        · simp [hidv, hidu, hwf.key_isSome_iff]

section Operations

variable [LinearOrder κ]

private theorem log2_parent_add_one {n : ℕ} (hn : 0 < n) :
    Nat.log 2 ((n - 1) / 2 + 1) + 1 ≤ Nat.log 2 (n + 1) := by
  have hmul : 2 * ((n - 1) / 2 + 1) ≤ n + 1 := by omega
  have hpos : (n - 1) / 2 + 1 ≠ 0 := by omega
  calc
    Nat.log 2 ((n - 1) / 2 + 1) + 1
      = Nat.log 2 (2 * ((n - 1) / 2 + 1)) := by
          rw [mul_comm, Nat.log_mul_base (by decide) hpos]
    _ ≤ Nat.log 2 (n + 1) := Nat.log_mono_right hmul

private theorem log2_child_add_one {i c : ℕ} (hc : 2 * i + 1 ≤ c) :
    Nat.log 2 (i + 1) + 1 ≤ Nat.log 2 (c + 1) := by
  have hmul : 2 * (i + 1) ≤ c + 1 := by omega
  have hpos : i + 1 ≠ 0 := by omega
  calc
    Nat.log 2 (i + 1) + 1
      = Nat.log 2 (2 * (i + 1)) := by
          rw [mul_comm, Nat.log_mul_base (by decide) hpos]
    _ ≤ Nat.log 2 (c + 1) := Nat.log_mono_right hmul

/-- Pick the smaller-keyed active child of slot `idx` given that its left child is in bounds. -/
@[expose] public def bestChild (h : IndexedMinHeap m κ) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) : Fin m :=
  let left : Fin m := ⟨2 * idx.val + 1, hl.2⟩
  if hr : 2 * idx.val + 2 < h.size ∧ 2 * idx.val + 2 < m then
    let right : Fin m := ⟨2 * idx.val + 2, hr.2⟩
    match h.key (h.heap left), h.key (h.heap right) with
    | some kl, some kr => if kr < kl then right else left
    | _, _ => left
  else
    left

private theorem bestChild_val_eq (h : IndexedMinHeap m κ) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    (bestChild h idx hl).val = 2 * idx.val + 1 ∨ (bestChild h idx hl).val = 2 * idx.val + 2 := by
  unfold bestChild
  dsimp only
  split_ifs with hr
  · cases hkl : h.key (h.heap ⟨2 * idx.val + 1, hl.2⟩) with
    | none => exact Or.inl rfl
    | some kl =>
      cases hkr : h.key (h.heap ⟨2 * idx.val + 2, hr.2⟩) with
      | none => exact Or.inl rfl
      | some kr =>
        dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
  · exact Or.inl rfl

private theorem bestChild_lt_size (h : IndexedMinHeap m κ) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    (bestChild h idx hl).val < h.size := by
  unfold bestChild
  dsimp only
  split_ifs with hr
  · cases hkl : h.key (h.heap ⟨2 * idx.val + 1, hl.2⟩) with
    | none => exact hl.1
    | some kl =>
      cases hkr : h.key (h.heap ⟨2 * idx.val + 2, hr.2⟩) with
      | none => exact hl.1
      | some kr =>
        dsimp only
        split_ifs
        · exact hr.1
        · exact hl.1
  · exact hl.1

private theorem bestChild_ge (h : IndexedMinHeap m κ) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    2 * idx.val + 1 ≤ (bestChild h idx hl).val := by
  rcases bestChild_val_eq h idx hl with heq | heq <;> omega

private theorem bestChild_parent (h : IndexedMinHeap m κ) (idx : Fin m)
    (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m) :
    parent (bestChild h idx hl) = idx := by
  apply Fin.ext
  rcases bestChild_val_eq h idx hl with heq | heq
  · simp [parent, heq]
  · simp only [parent_val, heq]
    omega

/-- Sift node at slot `idx` upward until heap order is restored, returning `(heap', swaps)`. -/
@[expose] public def siftUpWithCost (h : IndexedMinHeap m κ) (idx : Fin m) :
    IndexedMinHeap m κ × ℕ :=
  if _hpos : 0 < idx.val then
    let p := parent idx
    match h.key (h.heap p), h.key (h.heap idx) with
    | some kp, some kc =>
      if kc < kp then
        let res := siftUpWithCost (h.swapSlots idx p) p
        (res.1, res.2 + 1)
      else
        (h, 0)
    | _, _ => (h, 0)
  else
    (h, 0)
termination_by idx.val
decreasing_by simp [parent]; omega

/-- Sift node at slot `idx` downward until heap order is restored, returning `(heap', swaps)`. -/
@[expose] public def siftDownWithCost (h : IndexedMinHeap m κ) (idx : Fin m) :
    IndexedMinHeap m κ × ℕ :=
  if hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m then
    let best := bestChild h idx hl
    match h.key (h.heap idx), h.key (h.heap best) with
    | some ki, some kb =>
      if kb < ki then
        let res := siftDownWithCost (h.swapSlots idx best) best
        (res.1, res.2 + 1)
      else
        (h, 0)
    | _, _ => (h, 0)
  else
    (h, 0)
termination_by m - idx.val
decreasing_by
  have hge := bestChild_ge h idx hl
  omega

/-- Insert `(id, k)` into the indexed heap (`main.tex:175`), returning `(heap', swaps)`. -/
@[expose] public def insertWithCost (h : IndexedMinHeap m κ) (id : Fin m) (k : κ) :
    IndexedMinHeap m κ × ℕ :=
  if hsz : h.size < m then
    match h.pos id with
    | none =>
      let slot : Fin m := ⟨h.size, hsz⟩
      let h' : IndexedMinHeap m κ :=
        { size := h.size + 1
          heap := Function.update h.heap slot id
          pos := Function.update h.pos id (some slot)
          key := Function.update h.key id (some k) }
      siftUpWithCost h' slot
    | some _ => (h, 0)
  else
    (h, 0)

/-- Insert `(id, k)` into the indexed heap (`main.tex:175`). -/
@[expose] public def insert (h : IndexedMinHeap m κ) (id : Fin m) (k : κ) :
    IndexedMinHeap m κ :=
  (h.insertWithCost id k).1

/-- Update the key of an already-present identifier `id` to `newK` (`main.tex:176`),
sifting up or down as needed and returning `(heap', swaps)`. -/
@[expose] public def updateKeyWithCost (h : IndexedMinHeap m κ) (id : Fin m) (newK : κ) :
    IndexedMinHeap m κ × ℕ :=
  match h.pos id, h.key id with
  | some idx, some oldK =>
    let h' : IndexedMinHeap m κ :=
      { size := h.size
        heap := h.heap
        pos := h.pos
        key := Function.update h.key id (some newK) }
    if newK ≤ oldK then
      siftUpWithCost h' idx
    else
      siftDownWithCost h' idx
  | _, _ => (h, 0)

/-- Update the key of identifier `id` to `newK` (`main.tex:176`). -/
@[expose] public def updateKey (h : IndexedMinHeap m κ) (id : Fin m) (newK : κ) :
    IndexedMinHeap m κ :=
  (h.updateKeyWithCost id newK).1

/-- Build a full indexed heap over `Fin m` by inserting `(t, f t)` for `t = 0, ..., m - 1`
(`main.tex:210`), returning `(heap, totalSwaps)`. -/
@[expose] public def buildPrefixWithCost (f : Fin m → κ) :
    (k : ℕ) → k ≤ m → IndexedMinHeap m κ × ℕ
  | 0, _ => (empty m κ, 0)
  | k + 1, hk =>
    let prev := buildPrefixWithCost f k (by omega)
    let id : Fin m := ⟨k, hk⟩
    let step := prev.1.insertWithCost id (f id)
    (step.1, prev.2 + step.2)

/-- Build a full indexed heap over `Fin m` from key table `f`, returning `(heap, totalSwaps)`. -/
@[expose] public def buildWithCost (f : Fin m → κ) : IndexedMinHeap m κ × ℕ :=
  buildPrefixWithCost f m le_rfl

/-- Build a full indexed heap over `Fin m` from key table `f`. -/
@[expose] public def build (f : Fin m → κ) : IndexedMinHeap m κ :=
  (buildWithCost f).1

/-! ### Relaxed Heap-Order Invariants for `siftUp` and `siftDown` -/

/-- Heap order holds everywhere except possibly at the edge `(parent bad, bad)`, while
grandparent-to-child order across `bad` still holds. -/
private def UpOrderExcept (h : IndexedMinHeap m κ) (bad : Fin m) : Prop :=
  (∀ i : Fin m, 0 < i.val → i.val < h.size → i ≠ bad →
    ∀ kp kc : κ,
      h.key (h.heap (parent i)) = some kp →
      h.key (h.heap i) = some kc → kp ≤ kc) ∧
  (∀ i : Fin m, 0 < i.val → 0 < bad.val → i.val < h.size → parent i = bad →
    ∀ kgp kc : κ,
      h.key (h.heap (parent bad)) = some kgp →
      h.key (h.heap i) = some kc → kgp ≤ kc)

/-- Heap order holds everywhere except possibly at edges `(bad, child)`, while
grandparent-to-child order from `parent bad` to children of `bad` still holds. -/
private def DownOrderExcept (h : IndexedMinHeap m κ) (bad : Fin m) : Prop :=
  (∀ i : Fin m, 0 < i.val → i.val < h.size → parent i ≠ bad →
    ∀ kp kc : κ,
      h.key (h.heap (parent i)) = some kp →
      h.key (h.heap i) = some kc → kp ≤ kc) ∧
  (∀ i : Fin m, 0 < i.val → 0 < bad.val → i.val < h.size → parent i = bad →
    ∀ kgp kc : κ,
      h.key (h.heap (parent bad)) = some kgp →
      h.key (h.heap i) = some kc → kgp ≤ kc)

private theorem upOrderExcept_swap {h : IndexedMinHeap m κ}
    {idx : Fin m} (hidx : idx.val < h.size) (hpos : 0 < idx.val)
    (hup : UpOrderExcept h idx)
    {kp kc : κ}
    (hkp : h.key (h.heap (parent idx)) = some kp)
    (hkc : h.key (h.heap idx) = some kc)
    (hlt : kc < kp) :
    UpOrderExcept (h.swapSlots idx (parent idx)) (parent idx) := by
  let p := parent idx
  have hp_lt : p.val < h.size := by dsimp [p, parent]; omega
  have hidx_ne_p : idx ≠ p := by
    intro hEq; have := congrArg Fin.val hEq; dsimp [p, parent] at this; omega
  constructor
  · intro i hi0 hi_sz hi_ne_p k1 k2 hk1 hk2
    rw [swapSlots_size] at hi_sz
    rw [swapSlots_key] at hk1 hk2
    by_cases hi_eq : i = idx
    · subst hi_eq
      rw [swapSlots_heap_right] at hk1
      rw [swapSlots_heap_left] at hk2
      have h1 : k1 = kc := Option.some.inj (hk1.symm.trans hkc)
      have h2 : k2 = kp := Option.some.inj (hk2.symm.trans hkp)
      rw [h1, h2]
      exact le_of_lt hlt
    · rw [swapSlots_heap_other h hi_eq hi_ne_p] at hk2
      by_cases hpi_idx : parent i = idx
      · rw [hpi_idx, swapSlots_heap_left] at hk1
        have h1 : k1 = kp := Option.some.inj (hk1.symm.trans hkp)
        rw [h1]
        exact hup.2 i hi0 hpos hi_sz hpi_idx kp k2 hkp hk2
      · by_cases hpi_p : parent i = p
        · rw [hpi_p, swapSlots_heap_right] at hk1
          have h1 : k1 = kc := Option.some.inj (hk1.symm.trans hkc)
          rw [h1]
          have hle : kp ≤ k2 := hup.1 i hi0 hi_sz hi_eq kp k2 (hpi_p.symm ▸ hkp) hk2
          exact le_of_lt (lt_of_lt_of_le hlt hle)
        · rw [swapSlots_heap_other h hpi_idx hpi_p] at hk1
          exact hup.1 i hi0 hi_sz hi_eq k1 k2 hk1 hk2
  · intro i hi0 hp0 hi_sz hpar kgp k2 hkgp hk2
    rw [swapSlots_size] at hi_sz
    rw [swapSlots_key] at hkgp hk2
    have hgp_ne_idx : parent p ≠ idx := by
      intro hEq; have := congrArg Fin.val hEq; simp only [p, parent_val] at this; omega
    have hgp_ne_p : parent p ≠ p := by
      intro hEq; have := congrArg Fin.val hEq; simp only [parent_val] at this; omega
    rw [swapSlots_heap_other h hgp_ne_idx hgp_ne_p] at hkgp
    have hgp_le_kp : kgp ≤ kp := hup.1 p hp0 hp_lt hidx_ne_p.symm kgp kp hkgp hkp
    by_cases hi_eq : i = idx
    · subst hi_eq
      rw [swapSlots_heap_left] at hk2
      have h2 : k2 = kp := Option.some.inj (hk2.symm.trans hkp)
      rw [h2]
      exact hgp_le_kp
    · have hi_ne_p : i ≠ p := by
        intro hEq; subst hEq; have := congrArg Fin.val hpar; simp only [parent_val] at this; omega
      rw [swapSlots_heap_other h hi_eq hi_ne_p] at hk2
      have hkp_le : kp ≤ k2 := hup.1 i hi0 hi_sz hi_eq kp k2 (hpar.symm ▸ hkp) hk2
      exact le_trans hgp_le_kp hkp_le

private theorem siftUpWithCost_spec_aux :
    ∀ (n : ℕ) (idx : Fin m) (h : IndexedMinHeap m κ),
      idx.val = n → h.LayoutWF → idx.val < h.size → UpOrderExcept h idx →
      let res := h.siftUpWithCost idx
      res.1.WellFormed ∧ res.1.size = h.size ∧ res.1.key = h.key ∧
        res.2 ≤ Nat.log 2 (idx.val + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro idx h hn hwf hidx hup
    unfold siftUpWithCost
    by_cases hpos : 0 < idx.val
    · rw [dite_eq_left hpos]
      dsimp only
      let p := parent idx
      have hp_lt : p.val < h.size := by dsimp [p, parent]; omega
      have hp_lt_n : p.val < n := by dsimp [p, parent]; omega
      obtain ⟨kp, hkp⟩ := hwf.key_of_lt hp_lt
      obtain ⟨kc, hkc⟩ := hwf.key_of_lt hidx
      change (match h.key (h.heap p), h.key (h.heap idx) with
        | some kp, some kc =>
          if kc < kp then
            let res := (h.swapSlots idx p).siftUpWithCost p
            (res.1, res.2 + 1)
          else (h, 0)
        | _, _ => (h, 0)).1.WellFormed ∧ _
      rw [hkp, hkc]
      dsimp only
      split_ifs with hlt
      · have hwf' : (h.swapSlots idx p).LayoutWF := hwf.swapSlots hidx hp_lt
        have hup' := upOrderExcept_swap hidx hpos hup hkp hkc hlt
        have hrec := ih p.val hp_lt_n p (h.swapSlots idx p) rfl hwf' hp_lt hup'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        exact le_trans (Nat.add_le_add_right hrec.2.2.2 1) (log2_parent_add_one hpos)
      · refine ⟨⟨hwf, ?_⟩, rfl, rfl, Nat.zero_le _⟩
        intro i hi0 hi_sz k1 k2 hk1 hk2
        by_cases hi_eq : i = idx
        · subst hi_eq
          have h1 : k1 = kp := Option.some.inj (hk1.symm.trans hkp)
          have h2 : k2 = kc := Option.some.inj (hk2.symm.trans hkc)
          rw [h1, h2]
          exact not_lt.mp hlt
        · exact hup.1 i hi0 hi_sz hi_eq k1 k2 hk1 hk2
    · rw [dite_eq_right hpos]
      refine ⟨⟨hwf, ?_⟩, rfl, rfl, Nat.zero_le _⟩
      intro i hi0 hi_sz k1 k2 hk1 hk2
      have hne : i ≠ idx := by intro hEq; subst hEq; exact hpos hi0
      exact hup.1 i hi0 hi_sz hne k1 k2 hk1 hk2

private theorem siftUpWithCost_spec (idx : Fin m) (h : IndexedMinHeap m κ)
    (hwf : h.LayoutWF) (hidx : idx.val < h.size) (hup : UpOrderExcept h idx) :
    let res := h.siftUpWithCost idx
    res.1.WellFormed ∧ res.1.size = h.size ∧ res.1.key = h.key ∧
      res.2 ≤ Nat.log 2 (idx.val + 1) :=
  siftUpWithCost_spec_aux idx.val idx h rfl hwf hidx hup

private theorem downOrderExcept_swap {h : IndexedMinHeap m κ}
    {idx best : Fin m} (hbest0 : 0 < best.val) (hbest : best.val < h.size)
    (hpar_best : parent best = idx)
    (hdown : DownOrderExcept h idx)
    {ki kb : κ}
    (hki : h.key (h.heap idx) = some ki)
    (hkb : h.key (h.heap best) = some kb)
    (hlt : kb < ki)
    (hmin_child : ∀ c : Fin m, 0 < c.val → c.val < h.size → parent c = idx →
      ∀ kc : κ, h.key (h.heap c) = some kc → kb ≤ kc) :
    DownOrderExcept (h.swapSlots idx best) best := by
  have hne_ib : idx ≠ best := by
    intro hEq; subst hEq
    have := congrArg Fin.val hpar_best
    simp [parent] at this
    omega
  constructor
  · intro i hi0 hi_sz hpar_ne k1 k2 hk1 hk2
    rw [swapSlots_size] at hi_sz
    rw [swapSlots_key] at hk1 hk2
    by_cases hi_eq_idx : i = idx
    · subst hi_eq_idx
      have hpi_ne_idx : parent i ≠ i := by
        intro hEq; have := congrArg Fin.val hEq; simp [parent] at this; omega
      have hpi_ne_best : parent i ≠ best := by
        intro hEq
        have h1 := congrArg Fin.val hEq
        have h2 := congrArg Fin.val hpar_best
        simp [parent] at h1 h2
        omega
      rw [swapSlots_heap_other h hpi_ne_idx hpi_ne_best] at hk1
      rw [swapSlots_heap_left] at hk2
      have h2 : k2 = kb := Option.some.inj (hk2.symm.trans hkb)
      rw [h2]
      exact hdown.2 best hbest0 hi0 hbest hpar_best k1 kb hk1 hkb
    · by_cases hi_eq_best : i = best
      · subst hi_eq_best
        rw [hpar_best, swapSlots_heap_left] at hk1
        rw [swapSlots_heap_right] at hk2
        have h1 : k1 = kb := Option.some.inj (hk1.symm.trans hkb)
        have h2 : k2 = ki := Option.some.inj (hk2.symm.trans hki)
        rw [h1, h2]
        exact le_of_lt hlt
      · rw [swapSlots_heap_other h hi_eq_idx hi_eq_best] at hk2
        by_cases hpi_idx : parent i = idx
        · rw [hpi_idx, swapSlots_heap_left] at hk1
          have h1 : k1 = kb := Option.some.inj (hk1.symm.trans hkb)
          rw [h1]
          exact hmin_child i hi0 hi_sz hpi_idx k2 hk2
        · rw [swapSlots_heap_other h hpi_idx hpar_ne] at hk1
          exact hdown.1 i hi0 hi_sz hpi_idx k1 k2 hk1 hk2
  · intro i hi0 _ hi_sz hpar kgp k2 hkgp hk2
    rw [swapSlots_size] at hi_sz
    rw [swapSlots_key] at hkgp hk2
    rw [hpar_best, swapSlots_heap_left] at hkgp
    have h1 : kgp = kb := Option.some.inj (hkgp.symm.trans hkb)
    rw [h1]
    have hi_ne_best : i ≠ best := by
      intro hEq; subst hEq
      have := congrArg Fin.val hpar
      simp [parent] at this
      omega
    have hi_ne_idx : i ≠ idx := by
      intro hEq; subst hEq
      have h1 := congrArg Fin.val hpar
      have h2 := congrArg Fin.val hpar_best
      simp [parent] at h1 h2
      omega
    rw [swapSlots_heap_other h hi_ne_idx hi_ne_best] at hk2
    exact hdown.1 i hi0 hi_sz (hpar.symm ▸ hne_ib.symm) kb k2 (hpar.symm ▸ hkb) hk2

private theorem bestChild_isMin_pos {h : IndexedMinHeap m κ} (hwf : h.LayoutWF)
    {idx : Fin m} (hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m)
    {kb : κ} (hkb : h.key (h.heap (bestChild h idx hl)) = some kb) :
    ∀ c : Fin m, 0 < c.val → c.val < h.size → parent c = idx →
      ∀ kc : κ, h.key (h.heap c) = some kc → kb ≤ kc := by
  intro c hc0 hc_sz hc_par kc hkc
  have hc_val : c.val = 2 * idx.val + 1 ∨ c.val = 2 * idx.val + 2 := by
    have h1 := congrArg Fin.val hc_par
    simp only [parent_val] at h1
    omega
  let left : Fin m := ⟨2 * idx.val + 1, hl.2⟩
  obtain ⟨kl, hkl⟩ := hwf.key_of_lt (i := left) hl.1
  by_cases hr : 2 * idx.val + 2 < h.size ∧ 2 * idx.val + 2 < m
  · let right : Fin m := ⟨2 * idx.val + 2, hr.2⟩
    obtain ⟨kr, hkr⟩ := hwf.key_of_lt (i := right) hr.1
    have hbest_eq : bestChild h idx hl = if kr < kl then right else left := by
      unfold bestChild
      rw [dite_eq_left hr]
      change (match h.key (h.heap left), h.key (h.heap right) with
        | some kl, some kr => if kr < kl then right else left
        | _, _ => left) = _
      rw [hkl, hkr]
    rcases hc_val with hcl | hcr
    · have hc_eq : c = left := Fin.ext hcl
      subst hc_eq
      have hkc_eq : kc = kl := Option.some.inj (hkc.symm.trans hkl)
      rw [hkc_eq]
      rw [hbest_eq] at hkb
      split_ifs at hkb with hrl
      · have hkb_eq : kb = kr := Option.some.inj (hkb.symm.trans hkr)
        exact le_of_lt (hkb_eq ▸ hrl)
      · have hkb_eq : kb = kl := Option.some.inj (hkb.symm.trans hkl)
        exact le_of_eq hkb_eq
    · have hc_eq : c = right := Fin.ext hcr
      subst hc_eq
      have hkc_eq : kc = kr := Option.some.inj (hkc.symm.trans hkr)
      rw [hkc_eq]
      rw [hbest_eq] at hkb
      split_ifs at hkb with hrl
      · have hkb_eq : kb = kr := Option.some.inj (hkb.symm.trans hkr)
        exact le_of_eq hkb_eq
      · have hkb_eq : kb = kl := Option.some.inj (hkb.symm.trans hkl)
        exact hkb_eq ▸ not_lt.mp hrl
  · have hbest_eq : bestChild h idx hl = left := by
      unfold bestChild
      rw [dite_eq_right hr]
    rcases hc_val with hcl | hcr
    · have hc_eq : c = left := Fin.ext hcl
      subst hc_eq
      rw [hbest_eq] at hkb
      have h1 : kb = kl := Option.some.inj (hkb.symm.trans hkl)
      have h2 : kc = kl := Option.some.inj (hkc.symm.trans hkl)
      rw [h1, h2]
    · exact (hr ⟨by omega, by omega⟩).elim

private theorem siftDownWithCost_spec_aux :
    ∀ (n : ℕ) (idx : Fin m) (h : IndexedMinHeap m κ),
      m - idx.val = n → h.LayoutWF → idx.val < h.size → DownOrderExcept h idx →
      let res := h.siftDownWithCost idx
      res.1.WellFormed ∧ res.1.size = h.size ∧ res.1.key = h.key ∧
        res.2 + Nat.log 2 (idx.val + 1) ≤ Nat.log 2 h.size := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro idx h hn hwf hidx hdown
    have hlog_self : Nat.log 2 (idx.val + 1) ≤ Nat.log 2 h.size :=
      Nat.log_mono_right (by omega)
    unfold siftDownWithCost
    by_cases hl : 2 * idx.val + 1 < h.size ∧ 2 * idx.val + 1 < m
    · rw [dite_eq_left hl]
      dsimp only
      let best := bestChild h idx hl
      have hbest_lt : best.val < h.size := bestChild_lt_size h idx hl
      have hbest_ge : 2 * idx.val + 1 ≤ best.val := bestChild_ge h idx hl
      have hbest0 : 0 < best.val := by omega
      have hbest_par : parent best = idx := bestChild_parent h idx hl
      obtain ⟨ki, hki⟩ := hwf.key_of_lt hidx
      obtain ⟨kb, hkb⟩ := hwf.key_of_lt hbest_lt
      have hmin_child := bestChild_isMin_pos hwf hl hkb
      change (match h.key (h.heap idx), h.key (h.heap best) with
        | some ki, some kb =>
          if kb < ki then
            let res := (h.swapSlots idx best).siftDownWithCost best
            (res.1, res.2 + 1)
          else (h, 0)
        | _, _ => (h, 0)).1.WellFormed ∧ _
      rw [hki, hkb]
      dsimp only
      split_ifs with hlt
      · have hwf' : (h.swapSlots idx best).LayoutWF := hwf.swapSlots hidx hbest_lt
        have hdown' := downOrderExcept_swap hbest0 hbest_lt hbest_par hdown hki hkb hlt hmin_child
        have hlt_n : m - best.val < n := by omega
        have hrec := ih (m - best.val) hlt_n best (h.swapSlots idx best) rfl hwf' hbest_lt hdown'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        have hstep := log2_child_add_one hbest_ge
        have hih := hrec.2.2.2
        rw [swapSlots_size] at hih
        dsimp only [best] at hstep hih
        omega
      · refine ⟨⟨hwf, ?_⟩, rfl, rfl, by omega⟩
        intro i hi0 hi_sz k1 k2 hk1 hk2
        by_cases hpar : parent i = idx
        · rw [hpar] at hk1
          have h1 : k1 = ki := Option.some.inj (hk1.symm.trans hki)
          rw [h1]
          exact le_trans (not_lt.mp hlt) (hmin_child i hi0 hi_sz hpar k2 hk2)
        · exact hdown.1 i hi0 hi_sz hpar k1 k2 hk1 hk2
    · rw [dite_eq_right hl]
      refine ⟨⟨hwf, ?_⟩, rfl, rfl, by omega⟩
      intro i hi0 hi_sz k1 k2 hk1 hk2
      have hi_sz' : i.val < h.size := hi_sz
      have hpar_ne : parent i ≠ idx := by
        intro hEq
        have h1 := congrArg Fin.val hEq
        simp only [parent_val] at h1
        exact hl ⟨by omega, by omega⟩
      exact hdown.1 i hi0 hi_sz' hpar_ne k1 k2 hk1 hk2

private theorem siftDownWithCost_spec (idx : Fin m) (h : IndexedMinHeap m κ)
    (hwf : h.LayoutWF) (hidx : idx.val < h.size) (hdown : DownOrderExcept h idx) :
    let res := h.siftDownWithCost idx
    res.1.WellFormed ∧ res.1.size = h.size ∧ res.1.key = h.key ∧
      res.2 + Nat.log 2 (idx.val + 1) ≤ Nat.log 2 h.size :=
  siftDownWithCost_spec_aux (m - idx.val) idx h rfl hwf hidx hdown

/-- The empty indexed heap is well-formed. -/
public theorem empty_wellFormed (m : ℕ) :
    (empty m κ).WellFormed := by
  refine ⟨⟨Nat.zero_le m, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi; simp [empty] at hi
  · intro id i h; simp [empty] at h
  · intro id; simp [empty]
  · intro i _ hi; simp [empty] at hi

/-- Inserting a fresh identifier preserves `WellFormed`, increases `size` by 1, updates `key`
at `id`, and incurs at most `Nat.log 2 m` sift swaps (`O(log m)`, `main.tex:175`). -/
public theorem insertWithCost_spec {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    {id : Fin m} (hsz : h.size < m) (hfresh : h.pos id = none) (k : κ) :
    let res := h.insertWithCost id k
    res.1.WellFormed ∧ res.1.size = h.size + 1 ∧
      res.1.key = Function.update h.key id (some k) ∧ res.2 ≤ Nat.log 2 m := by
  unfold insertWithCost
  rw [dite_eq_left hsz, hfresh]
  dsimp only
  let slot : Fin m := ⟨h.size, hsz⟩
  let h' : IndexedMinHeap m κ :=
    { size := h.size + 1
      heap := Function.update h.heap slot id
      pos := Function.update h.pos id (some slot)
      key := Function.update h.key id (some k) }
  have hwf' : h'.LayoutWF := by
    refine ⟨by dsimp [h']; omega, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only [h'] at hi ⊢
      by_cases his : i = slot
      · subst his; simp
      · have hi_lt : i.val < h.size := by
          have : i.val ≠ h.size := fun hEq ↦ his (Fin.ext hEq)
          omega
        have hne_id : h.heap i ≠ id := by
          intro hEq
          have := hwf.pos_heap i hi_lt
          rw [hEq, hfresh] at this
          exact absurd this (by simp)
        simp [his, hne_id, hwf.pos_heap i hi_lt]
    · intro x i hx
      dsimp only [h'] at hx ⊢
      by_cases hxid : x = id
      · subst hxid
        simp only [Function.update_self, Option.some.injEq] at hx
        subst hx
        simp [slot]
      · simp only [Function.update_of_ne hxid] at hx
        have ⟨hi_lt, hhi⟩ := hwf.heap_pos x i hx
        have hi_ne : i ≠ slot := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp [slot] at this
          omega
        simp [hi_ne, hhi]
        omega
    · intro x
      dsimp only [h']
      by_cases hxid : x = id
      · subst hxid; simp
      · simp [hxid, hwf.key_isSome_iff]
  have hup' : UpOrderExcept h' slot := by
    constructor
    · intro i hi0 hi_sz hi_ne kp kc hkp hkc
      dsimp only [h'] at hi_sz hkp hkc
      have hi_lt : i.val < h.size := by
        have : i.val ≠ h.size := fun hEq ↦ hi_ne (Fin.ext hEq)
        omega
      have hp_lt : (parent i).val < h.size := by simp [parent]; omega
      have hp_ne : parent i ≠ slot := by
        intro hEq; have := congrArg Fin.val hEq; dsimp [slot, parent] at this; omega
      have hheap_i_ne : h.heap i ≠ id := by
        intro hEq; have := hwf.pos_heap i hi_lt; rw [hEq, hfresh] at this
        exact absurd this (by simp)
      have hheap_p_ne : h.heap (parent i) ≠ id := by
        intro hEq; have := hwf.pos_heap (parent i) hp_lt; rw [hEq, hfresh] at this
        exact absurd this (by simp)
      rw [Function.update_of_ne hp_ne, Function.update_of_ne hheap_p_ne] at hkp
      rw [Function.update_of_ne hi_ne, Function.update_of_ne hheap_i_ne] at hkc
      exact hwf.heap_order i hi0 hi_lt kp kc hkp hkc
    · intro i hi0 _ hi_sz hpar
      dsimp only [h'] at hi_sz
      have h1 := congrArg Fin.val hpar
      dsimp [slot, parent] at h1
      omega
  have hs := siftUpWithCost_spec slot h' hwf' (by dsimp [h', slot]; omega) hup'
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  exact le_trans hs.2.2.2 (Nat.log_mono_right (by dsimp [slot]; omega))

/-- Updating the key of a present identifier preserves `WellFormed`, `size`, updates `key` at
`id`, and incurs at most `Nat.log 2 m` sift swaps (`O(log m)`, `main.tex:176`). -/
public theorem updateKeyWithCost_spec {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    {id : Fin m} {oldK : κ} (hmem : h.key id = some oldK) (newK : κ) :
    let res := h.updateKeyWithCost id newK
    res.1.WellFormed ∧ res.1.size = h.size ∧
      res.1.key = Function.update h.key id (some newK) ∧ res.2 ≤ Nat.log 2 m := by
  have hpos_some : (h.pos id).isSome = true := by
    rw [← hwf.key_isSome_iff, hmem]
    rfl
  obtain ⟨idx, hidx_pos⟩ := Option.isSome_iff_exists.mp hpos_some
  have ⟨hidx_lt, hheap_idx⟩ := hwf.heap_pos id idx hidx_pos
  unfold updateKeyWithCost
  rw [hidx_pos, hmem]
  dsimp only
  let h' : IndexedMinHeap m κ :=
    { size := h.size
      heap := h.heap
      pos := h.pos
      key := Function.update h.key id (some newK) }
  have hwf' : h'.LayoutWF := by
    refine ⟨hwf.size_le, hwf.pos_heap, hwf.heap_pos, ?_⟩
    intro x
    dsimp only [h']
    by_cases hx : x = id
    · subst hx; simp [hidx_pos]
    · simp [hx, hwf.key_isSome_iff]
  have hkey_ne : ∀ j : Fin m, j.val < h.size → j ≠ idx → h'.key (h.heap j) = h.key (h.heap j) := by
    intro j hj hjne
    dsimp only [h']
    have hne : h.heap j ≠ id := fun hEq ↦
      hjne (hwf.heap_injective hj hidx_lt (hEq.trans hheap_idx.symm))
    exact Function.update_of_ne hne _ _
  have hkey_idx : h'.key (h.heap idx) = some newK := by
    dsimp only [h']
    rw [hheap_idx, Function.update_self]
  have hgp_order : ∀ i : Fin m, 0 < i.val → 0 < idx.val → i.val < h.size → parent i = idx →
      ∀ kgp kc : κ,
        h'.key (h'.heap (parent idx)) = some kgp →
        h'.key (h'.heap i) = some kc → kgp ≤ kc := by
    intro i hi0 hidx0 hi_sz hpar kgp kc hkgp hkc
    have hgp_lt : (parent idx).val < h.size := by simp [parent]; omega
    have hgp_ne : parent idx ≠ idx := by
      intro hEq; have := congrArg Fin.val hEq; simp [parent] at this; omega
    have hi_ne : i ≠ idx := by
      intro hEq; subst hEq; have := congrArg Fin.val hpar; simp [parent] at this; omega
    change h'.key (h.heap (parent idx)) = some kgp at hkgp
    change h'.key (h.heap i) = some kc at hkc
    rw [hkey_ne _ hgp_lt hgp_ne] at hkgp
    rw [hkey_ne _ hi_sz hi_ne] at hkc
    have h1 : kgp ≤ oldK := hwf.heap_order idx hidx0 hidx_lt kgp oldK hkgp (hheap_idx.symm ▸ hmem)
    have h2 : oldK ≤ kc :=
      hwf.heap_order i hi0 hi_sz oldK kc (hpar.symm ▸ hheap_idx.symm ▸ hmem) hkc
    exact le_trans h1 h2
  split_ifs with hle
  · have hup' : UpOrderExcept h' idx := by
      refine ⟨?_, hgp_order⟩
      intro i hi0 hi_sz hi_ne kp kc hkp hkc
      have hi_sz' : i.val < h.size := hi_sz
      have hp_lt : (parent i).val < h.size := by simp [parent]; omega
      change h'.key (h.heap (parent i)) = some kp at hkp
      change h'.key (h.heap i) = some kc at hkc
      rw [hkey_ne _ hi_sz' hi_ne] at hkc
      by_cases hpar : parent i = idx
      · rw [hpar, hkey_idx] at hkp
        have h1 : kp = newK := Option.some.inj hkp.symm
        rw [h1]
        have h2 : oldK ≤ kc :=
          hwf.heap_order i hi0 hi_sz' oldK kc (hpar.symm ▸ hheap_idx.symm ▸ hmem) hkc
        exact le_trans hle h2
      · rw [hkey_ne _ hp_lt hpar] at hkp
        exact hwf.heap_order i hi0 hi_sz' kp kc hkp hkc
    have hs := siftUpWithCost_spec idx h' hwf' hidx_lt hup'
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    exact le_trans hs.2.2.2 (Nat.log_mono_right (by omega))
  · have hdown' : DownOrderExcept h' idx := by
      refine ⟨?_, hgp_order⟩
      intro i hi0 hi_sz hpar_ne kp kc hkp hkc
      have hi_sz' : i.val < h.size := hi_sz
      have hp_lt : (parent i).val < h.size := by simp [parent]; omega
      change h'.key (h.heap (parent i)) = some kp at hkp
      change h'.key (h.heap i) = some kc at hkc
      rw [hkey_ne _ hp_lt hpar_ne] at hkp
      by_cases hi_eq : i = idx
      · subst hi_eq
        rw [hkey_idx] at hkc
        have h2 : kc = newK := Option.some.inj hkc.symm
        rw [h2]
        have h1 : kp ≤ oldK :=
          hwf.heap_order i hi0 hi_sz' kp oldK hkp (hheap_idx.symm ▸ hmem)
        exact le_trans h1 (le_of_lt (not_le.mp hle))
      · rw [hkey_ne _ hi_sz' hi_eq] at hkc
        exact hwf.heap_order i hi0 hi_sz' kp kc hkp hkc
    have hs := siftDownWithCost_spec idx h' hwf' hidx_lt hdown'
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    have hlog : Nat.log 2 h'.size ≤ Nat.log 2 m := Nat.log_mono_right hwf.size_le
    have hstep : (h'.siftDownWithCost idx).2 + Nat.log 2 (idx.val + 1) ≤ Nat.log 2 h'.size :=
      hs.2.2.2
    exact le_trans (Nat.le_add_right _ _) (le_trans hstep hlog)

/-- Specification of `updateKey` (cost-erased wrapper of `updateKeyWithCost`): preserves
`WellFormed` and `size`, and updates `key` at `id` to `some newK`. -/
public theorem updateKey_spec {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    {id : Fin m} {oldK : κ} (hmem : h.key id = some oldK) (newK : κ) :
    let h' := h.updateKey id newK
    h'.WellFormed ∧ h'.size = h.size ∧ h'.key = Function.update h.key id (some newK) := by
  have hu := updateKeyWithCost_spec hwf hmem newK
  exact ⟨hu.1, hu.2.1, hu.2.2.1⟩

/-- In a well-formed min-heap, the root key is `≤` the key of every active slot `i < size`. -/
private theorem WellFormed.root_le_slot_aux {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    (hm : 0 < m) {kr : κ} (hkr : h.key (h.heap ⟨0, hm⟩) = some kr) :
    ∀ (n : ℕ) (i : Fin m), i.val = n → i.val < h.size →
      ∀ ki : κ, h.key (h.heap i) = some ki → kr ≤ ki := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hi ki hki
    by_cases h0 : n = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by simp [hn, h0])
      subst hi0
      exact le_of_eq (Option.some.inj (hkr.symm.trans hki))
    · have hpos : 0 < i.val := by omega
      let p := parent i
      have hp_lt_n : p.val < n := by dsimp [p, parent]; omega
      have hp_sz : p.val < h.size := by dsimp [p, parent]; omega
      obtain ⟨kp, hkp⟩ := hwf.toLayoutWF.key_of_lt hp_sz
      have h1 : kr ≤ kp := ih p.val hp_lt_n p rfl hp_sz kp hkp
      have h2 : kp ≤ ki := hwf.heap_order i hpos hi kp ki hkp hki
      exact le_trans h1 h2

/-- Correctness of `O(1)` `peek`: in any non-empty well-formed indexed min-heap, `peek` returns
`some (k, id)` with `h.key id = some k` and `k ≤ k'` for every stored key `k'`
(`main.tex:167-168, 177`). -/
public theorem WellFormed.peek_isMin {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    (hpos : 0 < h.size) :
    ∃ k : κ, ∃ id : Fin m,
      h.peek = some (k, id) ∧ h.key id = some k ∧
      ∀ id' : Fin m, ∀ k' : κ, h.key id' = some k' → k ≤ k' := by
  have hm : 0 < m := lt_of_lt_of_le hpos hwf.size_le
  obtain ⟨kr, hkr⟩ := hwf.toLayoutWF.key_of_lt (i := ⟨0, hm⟩) hpos
  refine ⟨kr, h.heap ⟨0, hm⟩, ?_, hkr, ?_⟩
  · unfold peek
    rw [dite_eq_left ⟨hpos, hm⟩]
    simp [hkr]
  · intro id' k' hk'
    have hpos_some : (h.pos id').isSome = true := by
      rw [← hwf.key_isSome_iff, hk']
      rfl
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hpos_some
    have ⟨hi_sz, hhi⟩ := hwf.heap_pos id' i hi
    exact hwf.root_le_slot_aux hm hkr i.val i rfl hi_sz k' (hhi.symm ▸ hk')

private theorem buildPrefixWithCost_spec (f : Fin m → κ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let res := buildPrefixWithCost f k hk
      res.1.WellFormed ∧ res.1.size = k ∧
        (∀ t : Fin m, res.1.key t = if t.val < k then some (f t) else none) ∧
        res.2 ≤ k * Nat.log 2 m
  | 0, _ => by
    refine ⟨empty_wellFormed (κ := κ) m, rfl, fun t ↦ by simp [buildPrefixWithCost, empty], by
      simp [buildPrefixWithCost]⟩
  | k + 1, hk => by
    have ih := buildPrefixWithCost_spec f k (by omega)
    let id : Fin m := ⟨k, hk⟩
    have hfresh : (buildPrefixWithCost f k (by omega)).1.pos id = none := by
      have hkey_none : (buildPrefixWithCost f k (by omega)).1.key id = none := by
        simpa [id] using ih.2.2.1 id
      by_contra hne
      obtain ⟨slot, hslot⟩ := Option.ne_none_iff_exists'.mp hne
      have hsome : ((buildPrefixWithCost f k (by omega)).1.key id).isSome = true := by
        rw [ih.1.key_isSome_iff, hslot]; rfl
      rw [hkey_none] at hsome
      exact Bool.noConfusion hsome
    have hins := insertWithCost_spec ih.1 (by omega) hfresh (f id)
    dsimp only [buildPrefixWithCost]
    refine ⟨hins.1, by rw [hins.2.1, ih.2.1], ?_, ?_⟩
    · intro t
      rw [hins.2.2.1]
      by_cases htk : t = id
      · subst htk; simp [id]
      · have hne : t.val ≠ k := fun hEq ↦ htk (Fin.ext hEq)
        rw [Function.update_of_ne htk, ih.2.2.1 t]
        split_ifs <;> first | rfl | omega
    · have h1 : (buildPrefixWithCost f k (by omega)).2 ≤ k * Nat.log 2 m := ih.2.2.2
      have h2 : ((buildPrefixWithCost f k (by omega)).1.insertWithCost ⟨k, hk⟩ (f ⟨k, hk⟩)).2 ≤
          Nat.log 2 m := hins.2.2.2
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add h1 h2

/-- Building a full indexed heap over `Fin m` yields a well-formed heap of size `m` synced
to `f`, using at most `m * Nat.log 2 m` sift swaps (`O(m log m)` build, `main.tex:210`). -/
public theorem buildWithCost_spec (f : Fin m → κ) :
    let res := buildWithCost f
    res.1.WellFormed ∧ res.1.size = m ∧ (∀ t : Fin m, res.1.key t = some (f t)) ∧
      res.2 ≤ m * Nat.log 2 m := by
  have h := buildPrefixWithCost_spec f m le_rfl
  refine ⟨h.1, h.2.1, fun t ↦ ?_, h.2.2.2⟩
  simpa [buildWithCost, t.isLt] using h.2.2.1 t

/-- For a full well-formed min-heap synced to `f` (`0 < m`), `peek` returns `(f q, q)` where
`f q` equals `Finset.univ.inf' _ f`. -/
public theorem WellFormed.peek_full_eq_inf' {h : IndexedMinHeap m κ} (hwf : h.WellFormed)
    (hm : 0 < m) {f : Fin m → κ} (hsync : ∀ t : Fin m, h.key t = some (f t))
    (hsize : h.size = m) :
    ∃ q : Fin m,
      h.peek = some (f q, q) ∧
      f q = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) f := by
  obtain ⟨k, q, hpeek, hkq, hmin⟩ := hwf.peek_isMin (by omega)
  have hk_eq : k = f q := Option.some.inj (hkq.symm.trans (hsync q))
  subst hk_eq
  refine ⟨q, hpeek, le_antisymm ?_ (Finset.inf'_le f (Finset.mem_univ q))⟩
  rw [Finset.le_inf'_iff]
  intro t _
  exact hmin t (f t) (hsync t)

/-- For a full well-formed max-heap (implemented as an `IndexedMinHeap` over `OrderDual κ`) synced
to `OrderDual.toDual ∘ f` (`0 < m`), `peek` returns `(OrderDual.toDual (f p), p)` where `f p`
equals `Finset.univ.sup' _ f`. -/
public theorem WellFormed.peek_full_dual_eq_sup' {h : IndexedMinHeap m κᵒᵈ} (hwf : h.WellFormed)
    (hm : 0 < m) {f : Fin m → κ}
    (hsync : ∀ t : Fin m, h.key t = some (OrderDual.toDual (f t)))
    (hsize : h.size = m) :
    ∃ p : Fin m,
      h.peek = some (OrderDual.toDual (f p), p) ∧
      f p = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) f := by
  obtain ⟨k, p, hpeek, hkp, hmin⟩ := hwf.peek_isMin (by omega)
  have hk_eq : k = OrderDual.toDual (f p) := Option.some.inj (hkp.symm.trans (hsync p))
  subst hk_eq
  refine ⟨p, hpeek, le_antisymm (Finset.le_sup' f (Finset.mem_univ p)) ?_⟩
  rw [Finset.sup'_le_iff]
  intro t _
  exact OrderDual.toDual_le_toDual.mp (hmin t (OrderDual.toDual (f t)) (hsync t))

end Operations

end IndexedMinHeap

end Papers.arxiv_2510_22882
