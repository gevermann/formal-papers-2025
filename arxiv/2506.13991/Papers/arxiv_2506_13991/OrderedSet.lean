module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Krapivensky, "glass: ordered set
   data structure for client-side order books", arXiv:2506.13991,
   https://arxiv.org/abs/2506.13991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Data.Finset.Card

/-!
# Ordered Set Abstract Data Type and Client-Side Order Book

Formalization of Sections 2 and 3 of Viktor Krapivensky, *"glass: ordered set data structure for
client-side order books"* (`arXiv:2506.13991`, `main.tex:99-158`).

## Main definitions

* `Papers.arxiv_2506_13991.OrderedMap`: finite key-value ordered set ADT with unique keys,
  supporting `empty`, `find`, `insert` (no-overwrite semantics), `erase`, `minKey`, `maxKey`,
  `nextKey`, and `prevKey` via `Cslib.DataStructure.OrderedSet`.
* `Papers.arxiv_2506_13991.OrderBook`: specialization to client-side order books mapping prices
  to strictly positive integer amounts, together with Procedure `adjust(π, Δ)` (`main.tex:139-158`).

## Main results

* `Papers.arxiv_2506_13991.OrderedMap.find_insert_of_not_mem`,
  `Papers.arxiv_2506_13991.OrderedMap.find_insert_of_mem`,
  `Papers.arxiv_2506_13991.OrderedMap.find_erase_self`,
  `Papers.arxiv_2506_13991.OrderedMap.minKey_spec`,
  `Papers.arxiv_2506_13991.OrderedMap.maxKey_spec`,
  `Papers.arxiv_2506_13991.OrderedMap.nextKey_eq_some_iff`,
  `Papers.arxiv_2506_13991.OrderedMap.prevKey_eq_some_iff`: exact ADT contract laws.
* `Papers.arxiv_2506_13991.OrderBook.adjustRaw_pos`,
  `Papers.arxiv_2506_13991.OrderBook.adjust_amount_self`,
  `Papers.arxiv_2506_13991.OrderBook.adjust_find_ne`,
  `Papers.arxiv_2506_13991.OrderBook.adjust_deletes_of_zero`: correctness of Procedure
  `adjust(π, Δ)` in terms of `find`, `erase`, and `insert`.
-/

public section

namespace Papers.arxiv_2506_13991

open Cslib.DataStructure.OrderedSet

/-- An ordered set of key-value pairs `⟨k, v⟩` with unique keys (`main.tex:101-113`),
represented by its finite domain of active keys and lookup function. -/
@[ext]
structure OrderedMap (α : Type*) (β : Type*) where
  /-- The finite set of keys currently stored in the ordered map. -/
  dom : Finset α
  /-- Lookup function returning `some v` for stored keys and `none` (`#`) otherwise. -/
  lookup : α → Option β
  /-- Membership in `dom` is equivalent to `lookup` returning `some _`. -/
  mem_dom_iff_isSome : ∀ k, k ∈ dom ↔ (lookup k).isSome

namespace OrderedMap

section Basic

variable {α β : Type*}

/-- Look up the value associated with key `k`, returning `none` (`#`) if absent. -/
@[expose]
def find (m : OrderedMap α β) (k : α) : Option β := m.lookup k

/-- The empty ordered map (`ξ = ∅`). -/
def empty : OrderedMap α β where
  dom := ∅
  lookup := fun _ ↦ none
  mem_dom_iff_isSome := fun _ ↦ by simp

/-- The number of key-value pairs currently stored in `m`. -/
@[expose]
def size (m : OrderedMap α β) : ℕ := m.dom.card

/-- The domain of the empty ordered map is `∅`. -/
@[simp]
theorem dom_empty : (empty : OrderedMap α β).dom = ∅ := by rfl

/-- Looking up any key in the empty ordered map returns `none`. -/
@[simp]
theorem find_empty (k : α) : (empty : OrderedMap α β).find k = none := by rfl

/-- The empty ordered map has size `0`. -/
@[simp]
theorem size_empty : (empty : OrderedMap α β).size = 0 := by
  simp [size, empty]

/-- Key `k` belongs to `m.dom` iff `m.find k` returns `some v` for some `v`. -/
theorem mem_dom_iff {m : OrderedMap α β} {k : α} : k ∈ m.dom ↔ ∃ v, m.find k = some v := by
  rw [m.mem_dom_iff_isSome, find, Option.isSome_iff_exists]

/-- Key `k` is in `m.dom` iff `m.find k` is `some`. -/
theorem mem_dom_iff_find_isSome (m : OrderedMap α β) (k : α) :
    k ∈ m.dom ↔ (m.find k).isSome :=
  m.mem_dom_iff_isSome k

/-- The size of `m` is zero iff its domain is empty. -/
theorem size_eq_zero_iff (m : OrderedMap α β) : m.size = 0 ↔ m.dom = ∅ :=
  Finset.card_eq_zero (s := m.dom)

/-- Key `k` is absent from `m.dom` iff `m.find k = none`. -/
theorem not_mem_dom_iff {m : OrderedMap α β} {k : α} : k ∉ m.dom ↔ m.find k = none := by
  rw [m.mem_dom_iff_isSome, find, Option.not_isSome_iff_eq_none]

/-- A successful lookup implies membership in `m.dom`. -/
theorem find_eq_some_imp_mem_dom {m : OrderedMap α β} {k : α} {v : β}
    (h : m.find k = some v) : k ∈ m.dom :=
  mem_dom_iff.mpr ⟨v, h⟩

/-- Insert `⟨k, v⟩` into `m` if no entry with key `k` is already present (`main.tex:103`). -/
def insert [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) : OrderedMap α β :=
  if _ : k ∈ m.dom then m
  else
    { dom := Insert.insert k m.dom
      lookup := Function.update m.lookup k (some v)
      mem_dom_iff_isSome := fun k' ↦ by
        by_cases hk' : k' = k
        · subst hk'
          simp
        · simp [hk', m.mem_dom_iff_isSome] }

/-- Erase any entry with key `k` from `m` (`main.tex:104`). -/
def erase [DecidableEq α] (m : OrderedMap α β) (k : α) : OrderedMap α β where
  dom := m.dom.erase k
  lookup := Function.update m.lookup k none
  mem_dom_iff_isSome := fun k' ↦ by
    by_cases hk' : k' = k
    · subst hk'
      simp
    · simp [hk', m.mem_dom_iff_isSome]

/-- Insert or overwrite `⟨k, v⟩` in `m` (updating an existing key if present). -/
def set [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) : OrderedMap α β where
  dom := Insert.insert k m.dom
  lookup := Function.update m.lookup k (some v)
  mem_dom_iff_isSome := fun k' ↦ by
    by_cases hk' : k' = k
    · subst hk'
      simp
    · simp [hk', m.mem_dom_iff_isSome]

/-- Inserting an already-present key leaves `m` unchanged. -/
theorem insert_of_mem [DecidableEq α] {m : OrderedMap α β} {k : α} (hk : k ∈ m.dom) (v : β) :
    m.insert k v = m := by
  simp [insert, hk]

/-- The domain after `insert k v` is `Insert.insert k m.dom`. -/
theorem dom_insert [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) :
    (m.insert k v).dom = Insert.insert k m.dom := by
  by_cases hk : k ∈ m.dom
  · simp [insert, hk, Finset.insert_eq_of_mem hk]
  · simp [insert, hk]

/-- Looking up a freshly inserted key returns the newly inserted value. -/
theorem find_insert_of_not_mem [DecidableEq α] {m : OrderedMap α β} {k : α}
    (hk : k ∉ m.dom) (v : β) : (m.insert k v).find k = some v := by
  simp [insert, hk, find]

/-- Looking up an already-present key after `insert` returns its original value. -/
theorem find_insert_of_mem [DecidableEq α] {m : OrderedMap α β} {k : α}
    (hk : k ∈ m.dom) (v : β) : (m.insert k v).find k = m.find k := by
  simp [insert, hk, find]

/-- Inserting at key `k` leaves lookup at any `k' ≠ k` unchanged. -/
theorem find_insert_ne [DecidableEq α] (m : OrderedMap α β) {k k' : α}
    (hne : k' ≠ k) (v : β) : (m.insert k v).find k' = m.find k' := by
  by_cases hk : k ∈ m.dom
  · simp [insert, hk]
  · simp [insert, hk, find, hne]

/-- Inserting a fresh key increases `size` by `1`. -/
theorem size_insert_of_not_mem [DecidableEq α] {m : OrderedMap α β} {k : α}
    (hk : k ∉ m.dom) (v : β) : (m.insert k v).size = m.size + 1 := by
  simp [size, dom_insert, Finset.card_insert_of_notMem hk]

/-- Inserting an existing key preserves `size`. -/
theorem size_insert_of_mem [DecidableEq α] {m : OrderedMap α β} {k : α}
    (hk : k ∈ m.dom) (v : β) : (m.insert k v).size = m.size := by
  simp [size, insert_of_mem hk]

/-- Erasing `k` removes `k` from `m.dom`. -/
@[simp]
theorem dom_erase [DecidableEq α] (m : OrderedMap α β) (k : α) :
    (m.erase k).dom = m.dom.erase k := by rfl

/-- Looking up `k` after `erase k` returns `none`. -/
@[simp]
theorem find_erase_self [DecidableEq α] (m : OrderedMap α β) (k : α) :
    (m.erase k).find k = none := by
  rw [find, erase]
  exact Function.update_self k none m.lookup

/-- Erasing `k` leaves lookup at any `k' ≠ k` unchanged. -/
theorem find_erase_ne [DecidableEq α] (m : OrderedMap α β) {k k' : α} (hne : k' ≠ k) :
    (m.erase k).find k' = m.find k' := by
  rw [find, find, erase]
  exact Function.update_of_ne hne none m.lookup

/-- Erasing a present key decreases `size` by `1`. -/
theorem size_erase_of_mem [DecidableEq α] {m : OrderedMap α β} {k : α} (hk : k ∈ m.dom) :
    (m.erase k).size = m.size - 1 := by
  simp [size, Finset.card_erase_of_mem hk]

/-- Erasing a key cannot increase the map's size. -/
theorem size_erase_le [DecidableEq α] (m : OrderedMap α β) (k : α) :
    (m.erase k).size ≤ m.size := by
  simp only [size, dom_erase]
  exact Finset.card_erase_le

/-- Erasing an absent key preserves `size`. -/
theorem size_erase_of_not_mem [DecidableEq α] {m : OrderedMap α β} {k : α} (hk : k ∉ m.dom) :
    (m.erase k).size = m.size := by
  simp [size, Finset.erase_eq_of_notMem hk]

/-- The domain after `set k v` is `Insert.insert k m.dom`. -/
@[simp]
theorem dom_set [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) :
    (m.set k v).dom = Insert.insert k m.dom := by rfl

/-- Looking up `k` after `set k v` returns `some v`. -/
@[simp]
theorem find_set_self [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) :
    (m.set k v).find k = some v := by
  rw [find, set]
  exact Function.update_self k (some v) m.lookup

/-- `set k v` leaves lookup at any `k' ≠ k` unchanged. -/
theorem find_set_ne [DecidableEq α] (m : OrderedMap α β) {k k' : α} (hne : k' ≠ k) (v : β) :
    (m.set k v).find k' = m.find k' := by
  rw [find, find, set]
  exact Function.update_of_ne hne (some v) m.lookup

/-- Erasing `k` then inserting `⟨k, v⟩` equals overwriting `k` with `v`. -/
theorem insert_erase_eq_set [DecidableEq α] (m : OrderedMap α β) (k : α) (v : β) :
    (m.erase k).insert k v = m.set k v := by
  apply OrderedMap.ext
  · simp [dom_insert]
  · funext k'
    by_cases hk' : k' = k
    · subst hk'
      have hnot : k' ∉ (m.erase k').dom := by simp
      have h1 := find_insert_of_not_mem hnot v
      have h2 := find_set_self m k' v
      simpa [find] using h1.trans h2.symm
    · have h1 := find_insert_ne (m.erase k) hk' v
      have h2 := find_erase_ne m hk'
      have h3 := find_set_ne m hk' v
      simpa [find] using (h1.trans h2).trans h3.symm

end Basic

section Ordered

variable {α β : Type*} [LinearOrder α]

/-- Minimum key in `m`, or `none` (`#`) if `m` is empty (`main.tex:106-109`), defined via
`Cslib.DataStructure.OrderedSet.least`. -/
def minKey (m : OrderedMap α β) : Option α := least m.dom

/-- Maximum key in `m`, or `none` (`#`) if `m` is empty (`main.tex:106-109`), defined via
`Cslib.DataStructure.OrderedSet.greatest`. -/
def maxKey (m : OrderedMap α β) : Option α := greatest m.dom

/-- Strict successor of `k` in `m`, or `none` (`#`) if none exists (`main.tex:110`). -/
def nextKey (m : OrderedMap α β) (k : α) : Option α := least (m.dom.filter (k < ·))

/-- Strict predecessor of `k` in `m`, or `none` (`#`) if none exists (`main.tex:111`),
defined via `Cslib.DataStructure.OrderedSet.predecessor`. -/
def prevKey (m : OrderedMap α β) (k : α) : Option α := predecessor m.dom k

/-- `minKey m` satisfies `Cslib.DataStructure.OrderedSet.LeastResult`. -/
theorem minKey_spec (m : OrderedMap α β) : LeastResult m.dom m.minKey :=
  least_spec m.dom

/-- `maxKey m` satisfies `Cslib.DataStructure.OrderedSet.GreatestResult`. -/
theorem maxKey_spec (m : OrderedMap α β) : GreatestResult m.dom m.maxKey :=
  greatest_spec m.dom

/-- `minKey` returns `none` iff the map is empty. -/
theorem minKey_eq_none_iff (m : OrderedMap α β) : m.minKey = none ↔ m.dom = ∅ := by
  constructor
  · intro h
    have hspec := minKey_spec m
    rw [h] at hspec
    exact hspec
  · intro h
    exact (LeastResult.eq_least (s := m.dom) (a := none) h).symm

/-- `minKey` returns `some a` iff `a` is the least key in `m.dom`. -/
theorem minKey_eq_some_iff (m : OrderedMap α β) (a : α) :
    m.minKey = some a ↔ a ∈ m.dom ∧ ∀ b ∈ m.dom, a ≤ b := by
  constructor
  · intro h
    have hspec := minKey_spec m
    rw [h] at hspec
    exact hspec
  · intro h
    exact (LeastResult.eq_least (s := m.dom) (a := some a) h).symm

/-- `maxKey` returns `none` iff the map is empty. -/
theorem maxKey_eq_none_iff (m : OrderedMap α β) : m.maxKey = none ↔ m.dom = ∅ := by
  simpa [maxKey, GreatestResult] using (greatest_eq_iff (s := m.dom) (a := none))

/-- `maxKey` returns `some a` iff `a` is the greatest key in `m.dom`. -/
theorem maxKey_eq_some_iff (m : OrderedMap α β) (a : α) :
    m.maxKey = some a ↔ a ∈ m.dom ∧ ∀ b ∈ m.dom, b ≤ a := by
  simpa [maxKey, GreatestResult] using (greatest_eq_iff (s := m.dom) (a := some a))

/-- `nextKey m k` is `none` iff no key in `m` is strictly greater than `k`. -/
theorem nextKey_eq_none_iff (m : OrderedMap α β) (k : α) :
    m.nextKey k = none ↔ ∀ b ∈ m.dom, b ≤ k := by
  constructor
  · intro h
    have hspec := least_spec (m.dom.filter (k < ·))
    rw [show least (m.dom.filter (k < ·)) = none from h] at hspec
    have hempty : m.dom.filter (k < ·) = ∅ := hspec
    intro b hb
    by_contra hlt
    have hmem : b ∈ m.dom.filter (k < ·) := Finset.mem_filter.mpr ⟨hb, not_le.mp hlt⟩
    simp [hempty] at hmem
  · intro h
    have hempty : m.dom.filter (k < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb
      exact not_lt.mpr (h b hb)
    exact (LeastResult.eq_least (s := m.dom.filter (k < ·)) (a := none) hempty).symm

/-- `nextKey m k` is `some a` iff `a` is the least key in `m` strictly greater than `k`. -/
theorem nextKey_eq_some_iff (m : OrderedMap α β) (k a : α) :
    m.nextKey k = some a ↔ a ∈ m.dom ∧ k < a ∧ ∀ b ∈ m.dom, k < b → a ≤ b := by
  constructor
  · intro h
    have hspec := least_spec (m.dom.filter (k < ·))
    rw [show least (m.dom.filter (k < ·)) = some a from h] at hspec
    rcases hspec with ⟨ha, hle⟩
    rcases Finset.mem_filter.mp ha with ⟨hamem, hka⟩
    exact ⟨hamem, hka, fun b hb hkb ↦ hle b (Finset.mem_filter.mpr ⟨hb, hkb⟩)⟩
  · rintro ⟨hamem, hka, hle⟩
    have hspec : LeastResult (m.dom.filter (k < ·)) (some a) := by
      refine ⟨Finset.mem_filter.mpr ⟨hamem, hka⟩, fun b hb ↦ ?_⟩
      rcases Finset.mem_filter.mp hb with ⟨hbmem, hkb⟩
      exact hle b hbmem hkb
    exact (LeastResult.eq_least hspec).symm

/-- `prevKey m k` is `none` iff no key in `m` is strictly smaller than `k`. -/
theorem prevKey_eq_none_iff (m : OrderedMap α β) (k : α) :
    m.prevKey k = none ↔ ∀ b ∈ m.dom, k ≤ b :=
  predecessor_eq_none_iff (s := m.dom)

/-- `prevKey m k` is `some a` iff `a` is the greatest key in `m` strictly smaller than `k`. -/
theorem prevKey_eq_some_iff (m : OrderedMap α β) (k a : α) :
    m.prevKey k = some a ↔ a ∈ m.dom ∧ a < k ∧ ∀ b ∈ m.dom, b < k → b ≤ a :=
  predecessor_eq_some_iff (s := m.dom)

end Ordered

end OrderedMap

/-- A client-side order book (`main.tex:127-135`) is an ordered map from prices `α` to strictly
positive integer amounts. -/
@[ext]
structure OrderBook (α : Type*) where
  /-- Underlying ordered map of price levels. -/
  levels : OrderedMap α ℤ
  /-- Every active price level has a strictly positive amount. -/
  amount_pos : ∀ π a, levels.find π = some a → 0 < a

namespace OrderBook

variable {α : Type*}

/-- The empty order book. -/
def empty : OrderBook α where
  levels := OrderedMap.empty
  amount_pos := fun _ _ h ↦ by simp at h

/-- Current amount at price `π`, returning `0` if no level exists at `π`. -/
def amountAt (ob : OrderBook α) (π : α) : ℤ :=
  (ob.levels.find π).getD 0

/-- The empty order book has zero amount at every price. -/
@[simp]
theorem amountAt_empty (π : α) : (empty : OrderBook α).amountAt π = 0 := by
  simp [amountAt, empty]

/-- Every price level in an order book has nonnegative amount. -/
theorem amountAt_nonneg (ob : OrderBook α) (π : α) : 0 ≤ ob.amountAt π := by
  unfold amountAt
  cases h : ob.levels.find π with
  | none => simp
  | some a => exact le_of_lt (ob.amount_pos π a h)

/-- A price has amount `0` iff it is absent from `ob.levels.dom`. -/
theorem amountAt_eq_zero_iff (ob : OrderBook α) (π : α) :
    ob.amountAt π = 0 ↔ π ∉ ob.levels.dom := by
  unfold amountAt
  cases h : ob.levels.find π with
  | none =>
    simp [OrderedMap.not_mem_dom_iff.mpr h]
  | some a =>
    have hpos : 0 < a := ob.amount_pos π a h
    have hmem : π ∈ ob.levels.dom := OrderedMap.find_eq_some_imp_mem_dom h
    simp [ne_of_gt hpos, hmem]

/-- Procedure `adjust(π, Δ)` (`main.tex:139-158`) expressed directly in terms of ordered-set
`find`, `erase`, and `insert`. -/
def adjustRaw [DecidableEq α] (m : OrderedMap α ℤ) (π : α) (Δ : ℤ) : OrderedMap α ℤ :=
  match m.find π with
  | none => if Δ ≠ 0 then m.insert π Δ else m
  | some v =>
    let m₁ := m.erase π
    let a' := v + Δ
    if a' ≠ 0 then m₁.insert π a' else m₁

/-- Every active level produced by `adjustRaw` remains strictly positive whenever `a + Δ ≥ 0`. -/
theorem adjustRaw_pos [DecidableEq α] (ob : OrderBook α) (π : α) (Δ : ℤ)
    (hnonneg : 0 ≤ ob.amountAt π + Δ) :
    ∀ π' a', (adjustRaw ob.levels π Δ).find π' = some a' → 0 < a' := by
  intro π' a' hfind
  unfold adjustRaw at hfind
  cases hcur : ob.levels.find π with
  | none =>
    have hcur0 : ob.amountAt π = 0 := by simp [amountAt, hcur]
    have hnot : π ∉ ob.levels.dom := OrderedMap.not_mem_dom_iff.mpr hcur
    simp only [hcur] at hfind
    split_ifs at hfind with hne
    · by_cases hπ : π' = π
      · subst hπ
        rw [OrderedMap.find_insert_of_not_mem hnot] at hfind
        injection hfind with ha'
        omega
      · rw [OrderedMap.find_insert_ne _ hπ] at hfind
        exact ob.amount_pos π' a' hfind
    · exact ob.amount_pos π' a' hfind
  | some v =>
    have hcurv : ob.amountAt π = v := by simp [amountAt, hcur]
    have hnot : π ∉ (ob.levels.erase π).dom := by simp
    simp only [hcur] at hfind
    split_ifs at hfind with hne
    · by_cases hπ : π' = π
      · subst hπ
        rw [OrderedMap.find_insert_of_not_mem hnot] at hfind
        injection hfind with ha'
        omega
      · rw [OrderedMap.find_insert_ne _ hπ, OrderedMap.find_erase_ne _ hπ] at hfind
        exact ob.amount_pos π' a' hfind
    · by_cases hπ : π' = π
      · subst hπ
        simp at hfind
      · rw [OrderedMap.find_erase_ne _ hπ] at hfind
        exact ob.amount_pos π' a' hfind

/-- Execute Procedure `adjust(π, Δ)` on an `OrderBook` when the resulting amount is nonnegative. -/
def adjust [DecidableEq α] (ob : OrderBook α) (π : α) (Δ : ℤ)
    (hnonneg : 0 ≤ ob.amountAt π + Δ) : OrderBook α where
  levels := adjustRaw ob.levels π Δ
  amount_pos := adjustRaw_pos ob π Δ hnonneg

/-- `adjust` adds `Δ` to the previous amount at price `π`. -/
theorem adjust_amount_self [DecidableEq α] (ob : OrderBook α) (π : α) (Δ : ℤ)
    (hnonneg : 0 ≤ ob.amountAt π + Δ) :
    (ob.adjust π Δ hnonneg).amountAt π = ob.amountAt π + Δ := by
  change ((adjustRaw ob.levels π Δ).find π).getD 0 = (ob.levels.find π).getD 0 + Δ
  unfold adjustRaw
  cases hcur : ob.levels.find π with
  | none =>
    have hnot : π ∉ ob.levels.dom := OrderedMap.not_mem_dom_iff.mpr hcur
    by_cases hne : Δ ≠ 0
    · simp [hne, OrderedMap.find_insert_of_not_mem hnot]
    · push Not at hne
      simp [hne, hcur]
  | some v =>
    have hnot : π ∉ (ob.levels.erase π).dom := by simp
    by_cases hne : v + Δ ≠ 0
    · simp [hne, OrderedMap.find_insert_of_not_mem hnot]
    · push Not at hne
      simp [hne]

/-- `adjust` leaves every price `π' ≠ π` completely unchanged. -/
theorem adjust_find_ne [DecidableEq α] (ob : OrderBook α) {π π' : α} (hne : π' ≠ π) (Δ : ℤ)
    (hnonneg : 0 ≤ ob.amountAt π + Δ) :
    (ob.adjust π Δ hnonneg).levels.find π' = ob.levels.find π' := by
  change (adjustRaw ob.levels π Δ).find π' = ob.levels.find π'
  unfold adjustRaw
  cases hcur : ob.levels.find π with
  | none =>
    split_ifs
    · exact OrderedMap.find_insert_ne _ hne _
    · rfl
  | some v =>
    dsimp only
    split_ifs
    · rw [OrderedMap.find_insert_ne _ hne, OrderedMap.find_erase_ne _ hne]
    · exact OrderedMap.find_erase_ne _ hne

/-- If the adjusted amount at `π` equals zero, `adjust` removes price level `π`. -/
theorem adjust_deletes_of_zero [DecidableEq α] (ob : OrderBook α) (π : α) (Δ : ℤ)
    (hzero : ob.amountAt π + Δ = 0) :
    π ∉ (ob.adjust π Δ (le_of_eq hzero.symm)).levels.dom := by
  rw [← amountAt_eq_zero_iff, adjust_amount_self ob π Δ _, hzero]

/-- If the adjusted amount at `π` is strictly positive, `adjust` stores that exact amount at `π`. -/
theorem adjust_stores_of_pos [DecidableEq α] (ob : OrderBook α) (π : α) (Δ : ℤ)
    (hpos : 0 < ob.amountAt π + Δ) :
    (ob.adjust π Δ (le_of_lt hpos)).levels.find π = some (ob.amountAt π + Δ) := by
  have hmem : π ∈ (ob.adjust π Δ (le_of_lt hpos)).levels.dom := by
    by_contra hnot
    have h0 := (amountAt_eq_zero_iff _ _).mpr hnot
    rw [adjust_amount_self] at h0
    omega
  rcases OrderedMap.mem_dom_iff.mp hmem with ⟨a, ha⟩
  have heq : (ob.adjust π Δ (le_of_lt hpos)).amountAt π = a := by simp [amountAt, ha]
  rw [adjust_amount_self] at heq
  simpa [heq] using ha

/-- Non-degenerate witness demonstrating `OrderBook.adjust` on a multi-level book:
adding, updating, and deleting price levels while tracking `minKey`. -/
theorem orderBook_adjust_witness :
    ∃ ob : OrderBook ℕ,
      ob.levels.minKey = some 105 ∧ ob.levels.find 100 = none ∧ ob.levels.find 105 = some 30 := by
  let ob0 : OrderBook ℕ := OrderBook.empty
  have h0 : 0 ≤ ob0.amountAt 100 + 50 := by simp [ob0]
  let ob1 := ob0.adjust 100 50 h0
  have h100_1 : ob1.levels.find 100 = some 50 := by
    simpa [ob1, ob0] using OrderBook.adjust_stores_of_pos ob0 100 50 (by simp [ob0])
  have h105_1 : ob1.levels.find 105 = none := by
    have hf := OrderBook.adjust_find_ne ob0 (by decide : (105 : ℕ) ≠ 100) 50 h0
    simpa [ob1, ob0, OrderBook.empty] using hf
  have h1 : 0 ≤ ob1.amountAt 105 + 30 := by simp [OrderBook.amountAt, h105_1]
  let ob2 := ob1.adjust 105 30 h1
  have h105_2 : ob2.levels.find 105 = some 30 := by
    have hpos : 0 < ob1.amountAt 105 + 30 := by simp [OrderBook.amountAt, h105_1]
    simpa [ob2, OrderBook.amountAt, h105_1] using OrderBook.adjust_stores_of_pos ob1 105 30 hpos
  have h100_2 : ob2.levels.find 100 = some 50 := by
    have hf := OrderBook.adjust_find_ne ob1 (by decide : (100 : ℕ) ≠ 105) 30 h1
    simpa [ob2, h100_1] using hf
  have h2 : 0 ≤ ob2.amountAt 100 + (-50) := by simp [OrderBook.amountAt, h100_2]
  let ob3 := ob2.adjust 100 (-50) h2
  have h100_3 : ob3.levels.find 100 = none := by
    have hz : ob2.amountAt 100 + (-50) = 0 := by simp [OrderBook.amountAt, h100_2]
    exact OrderedMap.not_mem_dom_iff.mp (OrderBook.adjust_deletes_of_zero ob2 100 (-50) hz)
  have h105_3 : ob3.levels.find 105 = some 30 := by
    have hf := OrderBook.adjust_find_ne ob2 (by decide : (105 : ℕ) ≠ 100) (-50) h2
    simpa [ob3, h105_2] using hf
  refine ⟨ob3, ?_, h100_3, h105_3⟩
  rw [OrderedMap.minKey_eq_some_iff]
  refine ⟨OrderedMap.find_eq_some_imp_mem_dom h105_3, fun b hb ↦ ?_⟩
  by_cases hb100 : b = 100
  · subst hb100
    exact False.elim ((OrderedMap.not_mem_dom_iff.mpr h100_3) hb)
  · by_cases hb105 : b = 105
    · exact le_of_eq hb105.symm
    · have hfind3 : ob3.levels.find b = ob2.levels.find b :=
        OrderBook.adjust_find_ne ob2 hb100 (-50) h2
      have hfind2 : ob2.levels.find b = ob1.levels.find b :=
        OrderBook.adjust_find_ne ob1 hb105 30 h1
      have hfind1 : ob1.levels.find b = ob0.levels.find b :=
        OrderBook.adjust_find_ne ob0 hb100 50 h0
      have hnone : ob3.levels.find b = none := by
        rw [hfind3, hfind2, hfind1]
        rfl
      exact False.elim ((OrderedMap.not_mem_dom_iff.mpr hnone) hb)

end OrderBook

end Papers.arxiv_2506_13991
