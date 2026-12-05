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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2506_13991.OrderedSet

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Slot Allocator, Cached Extrema Iterators, Trash Encoding, and Compressed Iterators

This module formalizes Sections 4.2, 5.4, 5.5, and 5.6 of Krapivensky (`arXiv:2506.13991`):

* **Section 4.2** (`SlotAllocator`, `main.tex:266-338`): index-pointer slot allocator with an
  embedded singly-linked free list, array growth (`growArray`), `allocateNode`, `deallocateNode`,
  and multiple-node batch allocation (`allocateMany`) proved equivalent to sequential single-node
  allocations.
* **Section 5.4** (`CachedEnd`, `CacheMode`, `CachedExtremaSet`, `main.tex:1117-1139`): eager and
  lazy cached first/last iterators proved equivalent to `Cslib.DataStructure.OrderedSet.least` and
  `greatest` across insertions, erasures, and queries, together with sentinel-value headroom for
  `cap ≤ 2 ^ W - 2`.
* **Section 5.5** (`trashEncode`, `trashDecodeRaw`, `trashDecodeBounded`, `main.tex:1140-1177`):
  trash encoding of `next_free_node` (`0 ↦ j + 1`, `1 ↦ none`, `v ≥ 2 ↦ v - 2`), overflow-freedom
  for `cap ≤ 2 ^ W - 2`, zero-initialized free-list decoding, and bisimulation with
  `SlotAllocator`.
* **Section 5.6** (`UncompressedIter`, `CompressedIter`, `compressIter`, `decompressIter`,
  `main.tex:1178-1192`): compressed iterators storing an index-pointer and an 8-bit low chunk for
  `C ≤ 8`, with exact round-trip recovery via bitwise OR with the pre-leaf's stored `htKey`.
-/

namespace Papers.arxiv_2506_13991

public section

/-! ### Section 4.2: Slot allocator and multiple-node allocation -/

/-- State of the `glass` slot allocator (`main.tex:275-338`): a node array of capacity `cap`
partitioned into currently allocated indices `used` and an embedded singly-linked free list
starting at `firstFree` with links stored in `nextFree`. -/
@[ext] structure SlotAllocator where
  /-- Current capacity of the node array `𝒩`. -/
  cap : ℕ
  /-- Set of currently allocated node indices. -/
  used : Finset ℕ
  /-- The `"first-free-node"` index-pointer `𝔣` (`none` encodes the invalid sentinel `#`). -/
  firstFree : Option ℕ
  /-- The `"next-free-node"` link stored inside each free slot `𝒩[p]`. -/
  nextFree : ℕ → Option ℕ

namespace SlotAllocator

/-- Predicate asserting that following `nextFree` starting from `head` produces the exact finite
list `chain` terminating in `none`. -/
@[expose] def IsFreeChain (nextFree : ℕ → Option ℕ) : Option ℕ → List ℕ → Prop
  | none, [] => True
  | some p, q :: rest => p = q ∧ IsFreeChain nextFree (nextFree p) rest
  | _, _ => False

/-- Invariant of a well-formed `SlotAllocator` (`main.tex:275-287`): there exists an acyclic
duplicate-free free-list `chain` following `nextFree` from `firstFree` to `none` that is disjoint
from `used` and together with `used` partitions `{0, ..., cap - 1}`. -/
structure Valid (st : SlotAllocator) : Prop where
  /-- Exists a finite free-list traversal `chain` partitioning `Finset.range st.cap` with `used`. -/
  exists_chain :
    ∃ chain : List ℕ,
      IsFreeChain st.nextFree st.firstFree chain ∧
      chain.Nodup ∧
      (∀ p ∈ chain, p ∉ st.used) ∧
      (∀ p, p < st.cap ↔ p ∈ st.used ∨ p ∈ chain)

private theorem isFreeChain_congr {f g : ℕ → Option ℕ} :
    ∀ {head : Option ℕ} {chain : List ℕ},
      IsFreeChain f head chain → (∀ p ∈ chain, f p = g p) → IsFreeChain g head chain
  | none, [], _, _ => trivial
  | some p, q :: rest, ⟨hpq, hrest⟩, hfg => by
    subst hpq
    refine ⟨rfl, ?_⟩
    rw [← hfg p List.mem_cons_self]
    exact isFreeChain_congr hrest (fun x hx ↦ hfg x (List.mem_cons_of_mem _ hx))
  | none, _ :: _, h, _ => False.elim h
  | some _, [], h, _ => False.elim h

private theorem isFreeChain_unique {f : ℕ → Option ℕ} :
    ∀ {head : Option ℕ} {c₁ c₂ : List ℕ},
      IsFreeChain f head c₁ → IsFreeChain f head c₂ → c₁ = c₂
  | none, [], [], _, _ => rfl
  | some _, _ :: _, _ :: _, ⟨h1, r1⟩, ⟨h2, r2⟩ => by
    subst h1
    subst h2
    exact congrArg _ (isFreeChain_unique r1 r2)
  | none, [], _ :: _, _, h => False.elim h
  | none, _ :: _, _, h, _ => False.elim h
  | some _, [], _, h, _ => False.elim h
  | some _, _ :: _, [], _, h => False.elim h

/-- Initial empty slot allocator with pre-allocated capacity `cap` linking
`0 → 1 → ... → cap - 1 → none` (`main.tex:277, 334`). -/
def init (cap : ℕ) : SlotAllocator where
  cap := cap
  used := ∅
  firstFree := if cap = 0 then none else some 0
  nextFree := fun p ↦ if p + 1 < cap then some (p + 1) else none

private theorem isFreeChain_range_aux (start : ℕ) :
    ∀ (len : ℕ),
      IsFreeChain (fun p ↦ if p + 1 < start + len then some (p + 1) else none)
        (if len = 0 then none else some start)
        ((List.range len).map (start + ·))
  | 0 => by simp [IsFreeChain]
  | len + 1 => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine ⟨rfl, ?_⟩
    by_cases hlen : len = 0
    · subst hlen
      simp [IsFreeChain]
    · have hlt : start + 1 < start + (len + 1) := by omega
      simp only [hlt, ↓reduceIte]
      have hih := isFreeChain_range_aux (start + 1) len
      simp only [hlen, ↓reduceIte] at hih
      have hfn : (fun p ↦ if p + 1 < start + 1 + len then some (p + 1) else none) =
          (fun p ↦ if p + 1 < start + (len + 1) then some (p + 1) else none) := by
        funext p
        simp only [Nat.add_assoc, Nat.add_comm 1 len]
      rw [hfn] at hih
      have hmap : (List.range len).map (fun x ↦ start + (x + 1)) =
          (List.range len).map (start + 1 + ·) := by
        refine List.map_congr_left fun x _ ↦ ?_
        omega
      simpa [Function.comp_def, hmap] using hih

/-- `SlotAllocator.init cap` satisfies `Valid`. -/
theorem init_valid (cap : ℕ) : (init cap).Valid := by
  refine ⟨⟨List.range cap, ?_, List.nodup_range, fun _ _ ↦ by simp [init], fun p ↦ by
    simp [init]⟩⟩
  have h := isFreeChain_range_aux 0 cap
  simpa [init] using h

/-- Growing the node array by `d ≥ 1` fresh slots when the free list is empty
(`main.tex:280, 302-304`): links the newly appended slots `cap → cap + 1 → ... → cap + d - 1`. -/
def growArray (st : SlotAllocator) (d : ℕ) : SlotAllocator where
  cap := st.cap + d
  used := st.used
  firstFree := if d = 0 then st.firstFree else some st.cap
  nextFree := fun p ↦
    if st.cap ≤ p ∧ p + 1 < st.cap + d then some (p + 1)
    else if p + 1 = st.cap + d then st.firstFree
    else st.nextFree p

/-- When `st.firstFree = none` and `d ≥ 1`, `growArray st d` preserves `Valid` and places the
`d` newly created slots `st.cap, ..., st.cap + d - 1` onto the free list. -/
theorem growArray_valid {st : SlotAllocator} (hv : st.Valid) (hnone : st.firstFree = none)
    {d : ℕ} (hd : 0 < d) :
    (st.growArray d).Valid ∧ (st.growArray d).firstFree = some st.cap := by
  rcases hv.exists_chain with ⟨chain, hch, _, _, hpart⟩
  have hchain_nil : chain = [] := by
    rw [hnone] at hch
    cases chain with
    | nil => rfl
    | cons _ _ => exact False.elim hch
  subst hchain_nil
  have hdne : d ≠ 0 := Nat.ne_of_gt hd
  refine ⟨⟨⟨(List.range d).map (st.cap + ·), ?_, ?_, ?_, ?_⟩⟩, by simp [growArray, hdne]⟩
  · simp only [growArray, hdne, ↓reduceIte]
    have haux := isFreeChain_range_aux st.cap d
    simp only [hdne, ↓reduceIte] at haux
    refine isFreeChain_congr haux fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [Nat.le_add_right, true_and, hnone]
    by_cases hlt : st.cap + j + 1 < st.cap + d
    · simp [hlt]
    · have heq : st.cap + j + 1 = st.cap + d := by omega
      simp [heq]
  · exact List.nodup_range.map (fun _ _ h ↦ by omega)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    intro hused
    have hlt := (hpart (st.cap + j)).mpr (Or.inl hused)
    omega
  · intro p
    simp only [growArray, List.mem_map, List.mem_range]
    constructor
    · intro hlt
      by_cases hpc : p < st.cap
      · left
        rcases (hpart p).mp hpc with hu | hc
        · exact hu
        · cases hc
      · right
        exact ⟨p - st.cap, by omega, by omega⟩
    · rintro (hu | ⟨j, hj, rfl⟩)
      · have hlt := (hpart p).mpr (Or.inl hu)
        omega
      · omega

/-- Procedure `allocate-node()` (`main.tex:291-309`): if `firstFree = none`, grows the array by
`growStep` (defaulting to `max 1 growStep` so growth always supplies at least one slot), then pops
and returns `firstFree`. -/
def allocateNode (st : SlotAllocator) (growStep : ℕ := 1) : SlotAllocator × ℕ :=
  let st₁ := if st.firstFree.isNone then st.growArray (max 1 growStep) else st
  match st₁.firstFree with
  | some p =>
    ({ st₁ with used := insert p st₁.used, firstFree := st₁.nextFree p }, p)
  | none => (st₁, st₁.cap)

/-- Procedure `deallocate-node(p)` (`main.tex:311-325`): stores current `firstFree` in
`𝒩[p].next_free_node`, sets `firstFree := some p`, and removes `p` from `used`. -/
def deallocateNode (st : SlotAllocator) (p : ℕ) : SlotAllocator where
  cap := st.cap
  used := st.used.erase p
  firstFree := some p
  nextFree := fun q ↦ if q = p then st.firstFree else st.nextFree q

/-- Correctness of `allocateNode` (`main.tex:280-283, 291-309`): preserves `Valid`, returns an
index `p < st'.cap` that was not previously allocated (`p ∉ st.used`), and adds `p` to `used`. -/
theorem allocateNode_valid {st : SlotAllocator} (hv : st.Valid) (growStep : ℕ := 1) :
    let res := st.allocateNode growStep
    res.1.Valid ∧ res.2 ∉ st.used ∧ res.2 < res.1.cap ∧ res.1.used = insert res.2 st.used := by
  unfold allocateNode
  cases hf : st.firstFree with
  | some p =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hf]
    rcases hv.exists_chain with ⟨chain, hch, hnd, hdisj, hpart⟩
    rw [hf] at hch
    cases chain with
    | nil => exact False.elim hch
    | cons q rest =>
      rcases hch with ⟨hpq, hrest⟩
      subst hpq
      simp only [List.nodup_cons] at hnd
      have hp_not_used : p ∉ st.used := hdisj p List.mem_cons_self
      have hp_lt : p < st.cap := (hpart p).mpr (Or.inr List.mem_cons_self)
      refine ⟨⟨⟨rest, hrest, hnd.2, ?_, ?_⟩⟩, hp_not_used, hp_lt, trivial⟩
      · intro x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hxp ↦ hnd.1 (hxp ▸ hx), hdisj x (List.mem_cons_of_mem _ hx)⟩
      · intro x
        rw [hpart x, Finset.mem_insert, List.mem_cons]
        tauto
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    have hgrow := growArray_valid hv hf (d := max 1 growStep) (by omega)
    rw [hgrow.2]
    rcases hgrow.1.exists_chain with ⟨chain, hch, hnd, hdisj, hpart⟩
    rw [hgrow.2] at hch
    cases chain with
    | nil => exact False.elim hch
    | cons q rest =>
      rcases hch with ⟨hpq, hrest⟩
      subst hpq
      simp only [List.nodup_cons] at hnd
      have hp_not_used : st.cap ∉ (st.growArray (max 1 growStep)).used :=
        hdisj st.cap List.mem_cons_self
      have hp_lt : st.cap < (st.growArray (max 1 growStep)).cap :=
        (hpart st.cap).mpr (Or.inr List.mem_cons_self)
      refine ⟨⟨⟨rest, hrest, hnd.2, ?_, ?_⟩⟩, hp_not_used, hp_lt, rfl⟩
      · intro x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hxp ↦ hnd.1 (hxp ▸ hx), hdisj x (List.mem_cons_of_mem _ hx)⟩
      · intro x
        rw [hpart x, Finset.mem_insert, List.mem_cons]
        tauto

/-- Correctness of `deallocateNode` (`main.tex:285-287, 311-325`): for any currently allocated
index `p ∈ st.used`, `deallocateNode st p` preserves `Valid`, frees `p`, and prepends `p` to the
free list. -/
theorem deallocateNode_valid {st : SlotAllocator} (hv : st.Valid) {p : ℕ} (hp : p ∈ st.used) :
    (st.deallocateNode p).Valid ∧ (st.deallocateNode p).firstFree = some p := by
  rcases hv.exists_chain with ⟨chain, hch, hnd, hdisj, hpart⟩
  have hp_not_chain : p ∉ chain := fun hmem ↦ hdisj p hmem hp
  refine ⟨⟨⟨p :: chain, ?_, List.nodup_cons.mpr ⟨hp_not_chain, hnd⟩, ?_, ?_⟩⟩, rfl⟩
  · refine ⟨rfl, ?_⟩
    simp only [deallocateNode, ↓reduceIte]
    refine isFreeChain_congr hch fun q hq ↦ ?_
    have hqp : q ≠ p := fun heq ↦ hp_not_chain (heq ▸ hq)
    simp [hqp]
  · intro q hq
    simp only [deallocateNode, Finset.mem_erase, not_and]
    rcases List.mem_cons.mp hq with rfl | htail
    · intro hne
      exact False.elim (hne rfl)
    · intro _
      exact hdisj q htail
  · intro q
    simp only [deallocateNode, Finset.mem_erase, List.mem_cons]
    rw [hpart q]
    by_cases hqp : q = p
    · subst hqp
      simp [hp]
    · simp [hqp]

/-- Sequential `m`-node allocation via `m` calls to `allocateNode`. -/
def allocateSeq (st : SlotAllocator) (growStep : ℕ) : ℕ → SlotAllocator × List ℕ
  | 0 => (st, [])
  | m + 1 =>
    let (st₁, p) := st.allocateNode growStep
    let (st₂, ps) := st₁.allocateSeq growStep m
    (st₂, p :: ps)

/-- Fast-path loop of multiple-node allocation (`main.tex:336-337`): walks `m` links starting from
`head` without repeatedly writing `firstFree`, returning `some (newHead, nodes)` iff at least `m`
free nodes exist. -/
def walkFree (nextFree : ℕ → Option ℕ) : Option ℕ → ℕ → Option (Option ℕ × List ℕ)
  | head, 0 => some (head, [])
  | none, _ + 1 => none
  | some p, m + 1 =>
    match walkFree nextFree (nextFree p) m with
    | none => none
    | some (head', ps) => some (head', p :: ps)

/-- Multiple-node allocation procedure (`main.tex:336-337`): uses the single-pass `walkFree` fast
path when at least `m` free slots are available, and falls back to `allocateSeq` otherwise. -/
def allocateMany (st : SlotAllocator) (growStep m : ℕ) : SlotAllocator × List ℕ :=
  match walkFree st.nextFree st.firstFree m with
  | some (newHead, ps) =>
    ({ st with used := st.used ∪ ps.toFinset, firstFree := newHead }, ps)
  | none => st.allocateSeq growStep m

private theorem walkFree_eq_some_imp_allocateSeq (growStep : ℕ) :
    ∀ (m : ℕ) (st : SlotAllocator) (newHead : Option ℕ) (ps : List ℕ),
      walkFree st.nextFree st.firstFree m = some (newHead, ps) →
      st.allocateSeq growStep m =
        ({ st with used := st.used ∪ ps.toFinset, firstFree := newHead }, ps)
  | 0, st, newHead, ps, h => by
    simp only [walkFree, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [allocateSeq]
  | m + 1, st, newHead, ps, h => by
    cases hf : st.firstFree with
    | none =>
      rw [hf] at h
      simp [walkFree] at h
    | some p =>
      rw [hf] at h
      simp only [walkFree] at h
      cases hw : walkFree st.nextFree (st.nextFree p) m with
      | none =>
        rw [hw] at h
        cases h
      | some res =>
        rcases res with ⟨h', rest⟩
        rw [hw] at h
        injection h with hEq
        injection hEq with hh' hps
        subst h'
        subst ps
        have hstep : st.allocateNode growStep =
            ({ st with used := insert p st.used, firstFree := st.nextFree p }, p) := by
          simp [allocateNode, hf]
        simp only [allocateSeq, hstep]
        have hih := walkFree_eq_some_imp_allocateSeq growStep m
          { st with used := insert p st.used, firstFree := st.nextFree p } newHead rest hw
        rw [hih]
        refine Prod.ext ?_ rfl
        ext x
        · rfl
        · simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        · rfl
        · rfl

/-- Equivalence of batch allocation (`main.tex:336-337`): for every `m` and every allocator state,
`allocateMany st growStep m` produces the exact same allocator state and allocated index list as
`m` sequential `allocateNode` calls. -/
theorem allocateMany_eq_allocateSeq (st : SlotAllocator) (growStep m : ℕ) :
    st.allocateMany growStep m = st.allocateSeq growStep m := by
  unfold allocateMany
  cases hw : walkFree st.nextFree st.firstFree m with
  | none => rfl
  | some res =>
    rcases res with ⟨newHead, ps⟩
    exact (walkFree_eq_some_imp_allocateSeq growStep m st newHead ps hw).symm

end SlotAllocator

/-! ### Section 5.4: Cached iterators to the first and last elements -/

/-- State of a cached extremal iterator (`main.tex:1122`): either `valid k` (pointing to extremal
key `k`), `end_` (container is empty), or `bad` (stale in lazy mode). -/
inductive CachedEnd (α : Type*) where
  | valid (k : α) : CachedEnd α
  | end_ : CachedEnd α
  | bad : CachedEnd α
  deriving DecidableEq, Repr

/-- Caching policy for first/last iterators (`main.tex:1120`): `eager` or `lazy`. -/
inductive CacheMode where
  | eager : CacheMode
  | lazy : CacheMode
  deriving DecidableEq, Repr

/-- Ordered map augmented with cached first and last iterators operating in either `eager` or
`lazy` mode (`main.tex:1117-1139`). -/
structure CachedExtremaSet (α β : Type*) [LinearOrder α] where
  /-- Underlying ordered map. -/
  map : OrderedMap α β
  /-- Selected caching mode (`eager` or `lazy`). -/
  mode : CacheMode
  /-- Cached iterator to the first (minimum) element. -/
  firstCache : CachedEnd α
  /-- Cached iterator to the last (maximum) element. -/
  lastCache : CachedEnd α

namespace CachedExtremaSet

variable {α β : Type*} [LinearOrder α]

private theorem minKey_eq_least (m : OrderedMap α β) :
    m.minKey = Cslib.DataStructure.OrderedSet.least m.dom :=
  Cslib.DataStructure.OrderedSet.LeastResult.eq_least (OrderedMap.minKey_spec m)

private theorem maxKey_eq_greatest (m : OrderedMap α β) :
    m.maxKey = Cslib.DataStructure.OrderedSet.greatest m.dom :=
  ((Cslib.DataStructure.OrderedSet.greatest_eq_iff (s := m.dom) (a := m.maxKey)).mpr
    (OrderedMap.maxKey_spec m)).symm

/-- Cache validity invariant (`main.tex:1122-1135`):
- `valid k` agrees with `Cslib.DataStructure.OrderedSet.least`/`greatest`;
- `end_` holds iff the map is empty;
- `bad` can only arise in `lazy` mode when the map is non-empty. -/
structure Valid (s : CachedExtremaSet α β) : Prop where
  /-- Validity of `firstCache`. -/
  first_ok :
    match s.firstCache with
    | .valid k => Cslib.DataStructure.OrderedSet.least s.map.dom = some k
    | .end_ => s.map.dom = ∅
    | .bad => s.mode = .lazy ∧ s.map.dom.Nonempty
  /-- Validity of `lastCache`. -/
  last_ok :
    match s.lastCache with
    | .valid k => Cslib.DataStructure.OrderedSet.greatest s.map.dom = some k
    | .end_ => s.map.dom = ∅
    | .bad => s.mode = .lazy ∧ s.map.dom.Nonempty

/-- Empty `CachedExtremaSet` in mode `mode`, with both caches set to `end_`. -/
def empty (mode : CacheMode) : CachedExtremaSet α β where
  map := OrderedMap.empty
  mode := mode
  firstCache := .end_
  lastCache := .end_

/-- `empty` satisfies `Valid`. -/
theorem empty_valid (mode : CacheMode) : (empty (α := α) (β := β) mode).Valid := by
  exact ⟨OrderedMap.dom_empty, OrderedMap.dom_empty⟩

/-- Insertion updating cached first/last iterators (`main.tex:1124`). -/
def insert (s : CachedExtremaSet α β) (k : α) (v : β) : CachedExtremaSet α β where
  map := s.map.insert k v
  mode := s.mode
  firstCache :=
    match s.firstCache with
    | .end_ => .valid k
    | .valid f => if k < f then .valid k else .valid f
    | .bad => .bad
  lastCache :=
    match s.lastCache with
    | .end_ => .valid k
    | .valid l => if l < k then .valid k else .valid l
    | .bad => .bad

/-- Erasure updating cached first/last iterators in `eager` vs `lazy` mode
(`main.tex:1126-1135`). -/
noncomputable def erase (s : CachedExtremaSet α β) (k : α) : CachedExtremaSet α β :=
  let m' := s.map.erase k
  if m'.dom = ∅ then
    { map := m', mode := s.mode, firstCache := .end_, lastCache := .end_ }
  else
    let fc :=
      match s.firstCache with
      | .valid f =>
        if f = k then
          match s.mode with
          | .eager =>
            match m'.minKey with
            | some f' => .valid f'
            | none => .end_
          | .lazy => .bad
        else .valid f
      | .end_ => .end_
      | .bad => .bad
    let lc :=
      match s.lastCache with
      | .valid l =>
        if l = k then
          match s.mode with
          | .eager =>
            match m'.maxKey with
            | some l' => .valid l'
            | none => .end_
          | .lazy => .bad
        else .valid l
      | .end_ => .end_
      | .bad => .bad
    { map := m', mode := s.mode, firstCache := fc, lastCache := lc }

/-- Querying the first element (`main.tex:1131, 1133-1134`): returns in `O(1)` unless `bad`, in
which case it recomputes `minKey`, refreshes `firstCache`, and returns the result. -/
noncomputable def firstQuery (s : CachedExtremaSet α β) : CachedExtremaSet α β × Option α :=
  match s.firstCache with
  | .valid k => (s, some k)
  | .end_ => (s, none)
  | .bad =>
    match s.map.minKey with
    | some k => ({ s with firstCache := .valid k }, some k)
    | none => ({ s with firstCache := .end_ }, none)

/-- Querying the last element (`main.tex:1131, 1133-1134`): symmetric to `firstQuery`. -/
noncomputable def lastQuery (s : CachedExtremaSet α β) : CachedExtremaSet α β × Option α :=
  match s.lastCache with
  | .valid k => (s, some k)
  | .end_ => (s, none)
  | .bad =>
    match s.map.maxKey with
    | some k => ({ s with lastCache := .valid k }, some k)
    | none => ({ s with lastCache := .end_ }, none)

/-- `insert` preserves `Valid` in both `eager` and `lazy` modes (`main.tex:1124`). -/
theorem insert_valid {s : CachedExtremaSet α β} (hv : s.Valid) (k : α) (v : β) :
    (s.insert k v).Valid := by
  constructor
  · have hf := hv.first_ok
    unfold insert
    dsimp only
    cases hfc : s.firstCache with
    | end_ =>
      rw [hfc] at hf
      change Cslib.DataStructure.OrderedSet.least (s.map.insert k v).dom = some k
      rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff, OrderedMap.dom_insert, hf]
      refine ⟨by simp, fun b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
      subst hb
      exact le_rfl
    | valid f =>
      rw [hfc] at hf
      dsimp only at hf ⊢
      rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff] at hf
      split_ifs with hkf
      · change Cslib.DataStructure.OrderedSet.least (s.map.insert k v).dom = some k
        rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff, OrderedMap.dom_insert]
        refine ⟨Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbm
        · exact le_rfl
        · exact le_trans (le_of_lt hkf) (hf.2 b hbm)
      · change Cslib.DataStructure.OrderedSet.least (s.map.insert k v).dom = some f
        rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff, OrderedMap.dom_insert]
        refine ⟨Finset.mem_insert_of_mem hf.1, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbm
        · exact le_of_not_gt hkf
        · exact hf.2 b hbm
    | bad =>
      rw [hfc] at hf
      exact ⟨hf.1, ⟨k, by rw [OrderedMap.dom_insert]; exact Finset.mem_insert_self _ _⟩⟩
  · have hl := hv.last_ok
    unfold insert
    dsimp only
    cases hlc : s.lastCache with
    | end_ =>
      rw [hlc] at hl
      change Cslib.DataStructure.OrderedSet.greatest (s.map.insert k v).dom = some k
      rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff, OrderedMap.dom_insert, hl]
      refine ⟨by simp, fun b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
      subst hb
      exact le_rfl
    | valid l =>
      rw [hlc] at hl
      dsimp only at hl ⊢
      rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff] at hl
      split_ifs with hlk
      · change Cslib.DataStructure.OrderedSet.greatest (s.map.insert k v).dom = some k
        rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff, OrderedMap.dom_insert]
        refine ⟨Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbm
        · exact le_rfl
        · exact le_trans (hl.2 b hbm) (le_of_lt hlk)
      · change Cslib.DataStructure.OrderedSet.greatest (s.map.insert k v).dom = some l
        rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff, OrderedMap.dom_insert]
        refine ⟨Finset.mem_insert_of_mem hl.1, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbm
        · exact le_of_not_gt hlk
        · exact hl.2 b hbm
    | bad =>
      rw [hlc] at hl
      exact ⟨hl.1, ⟨k, by rw [OrderedMap.dom_insert]; exact Finset.mem_insert_self _ _⟩⟩

/-- `erase` preserves `Valid` in both `eager` and `lazy` modes (`main.tex:1126-1135`). -/
theorem erase_valid {s : CachedExtremaSet α β} (hv : s.Valid) (k : α) :
    (s.erase k).Valid := by
  unfold erase
  by_cases hempty : (s.map.erase k).dom = ∅
  · simp only [hempty, ↓reduceIte]
    exact ⟨hempty, hempty⟩
  · simp only [hempty, ↓reduceIte]
    have hne : (s.map.erase k).dom.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    constructor
    · have hf := hv.first_ok
      dsimp only
      cases hfc : s.firstCache with
      | end_ =>
        rw [hfc] at hf
        rw [OrderedMap.dom_erase, hf] at hempty
        simp at hempty
      | bad =>
        rw [hfc] at hf
        exact ⟨hf.1, hne⟩
      | valid f =>
        rw [hfc] at hf
        dsimp only at hf
        rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff] at hf
        by_cases hfk : f = k
        · simp only [hfk, ↓reduceIte]
          cases hm : s.mode with
          | lazy => exact ⟨rfl, hne⟩
          | eager =>
            cases hmin : (s.map.erase k).minKey with
            | none =>
              exact (OrderedMap.minKey_eq_none_iff _).mp hmin
            | some f' =>
              rw [← minKey_eq_least]
              exact hmin
        · simp only [hfk, ↓reduceIte]
          rw [← minKey_eq_least, OrderedMap.minKey_eq_some_iff, OrderedMap.dom_erase]
          exact ⟨Finset.mem_erase.mpr ⟨hfk, hf.1⟩,
            fun b hb ↦ hf.2 b (Finset.mem_erase.mp hb).2⟩
    · have hl := hv.last_ok
      dsimp only
      cases hlc : s.lastCache with
      | end_ =>
        rw [hlc] at hl
        rw [OrderedMap.dom_erase, hl] at hempty
        simp at hempty
      | bad =>
        rw [hlc] at hl
        exact ⟨hl.1, hne⟩
      | valid l =>
        rw [hlc] at hl
        dsimp only at hl
        rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff] at hl
        by_cases hlk : l = k
        · simp only [hlk, ↓reduceIte]
          cases hm : s.mode with
          | lazy => exact ⟨rfl, hne⟩
          | eager =>
            cases hmax : (s.map.erase k).maxKey with
            | none =>
              exact (OrderedMap.maxKey_eq_none_iff _).mp hmax
            | some l' =>
              rw [← maxKey_eq_greatest]
              exact hmax
        · simp only [hlk, ↓reduceIte]
          rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_some_iff, OrderedMap.dom_erase]
          exact ⟨Finset.mem_erase.mpr ⟨hlk, hl.1⟩,
            fun b hb ↦ hl.2 b (Finset.mem_erase.mp hb).2⟩

/-- In `eager` mode, neither `firstCache` nor `lastCache` is ever `.bad` (`main.tex:1122`). -/
theorem eager_never_bad {s : CachedExtremaSet α β} (hv : s.Valid) (he : s.mode = .eager) :
    s.firstCache ≠ .bad ∧ s.lastCache ≠ .bad := by
  have hf := hv.first_ok
  have hl := hv.last_ok
  constructor
  · intro h
    rw [h] at hf
    rw [he] at hf
    cases hf.1
  · intro h
    rw [h] at hl
    rw [he] at hl
    cases hl.1

/-- Full correctness of `firstQuery` (`main.tex:1131, 1133-1134`): returns
`Cslib.DataStructure.OrderedSet.least s.map.dom`, preserves `Valid` and the underlying map, and
leaves `firstCache ≠ .bad`. -/
theorem firstQuery_spec {s : CachedExtremaSet α β} (hv : s.Valid) :
    let res := s.firstQuery
    res.1.Valid ∧ res.1.map = s.map ∧ res.1.firstCache ≠ .bad ∧
      res.2 = Cslib.DataStructure.OrderedSet.least s.map.dom := by
  have hf := hv.first_ok
  unfold firstQuery
  cases hfc : s.firstCache with
  | valid k =>
    rw [hfc] at hf
    exact ⟨hv, rfl, by simp [hfc], hf.symm⟩
  | end_ =>
    rw [hfc] at hf
    refine ⟨hv, rfl, by simp [hfc], ?_⟩
    symm
    rw [← minKey_eq_least, OrderedMap.minKey_eq_none_iff]
    exact hf
  | bad =>
    cases hmin : s.map.minKey with
    | some k =>
      have hleast : Cslib.DataStructure.OrderedSet.least s.map.dom = some k := by
        rw [← minKey_eq_least]
        exact hmin
      exact ⟨⟨hleast, hv.last_ok⟩, rfl, by simp, hleast.symm⟩
    | none =>
      have hempty : s.map.dom = ∅ := (OrderedMap.minKey_eq_none_iff _).mp hmin
      have hleast : Cslib.DataStructure.OrderedSet.least s.map.dom = none := by
        rw [← minKey_eq_least]
        exact hmin
      exact ⟨⟨hempty, hv.last_ok⟩, rfl, by simp, hleast.symm⟩

/-- Full correctness of `lastQuery` (`main.tex:1131, 1133-1134`): returns
`Cslib.DataStructure.OrderedSet.greatest s.map.dom`, preserves `Valid` and the underlying map, and
leaves `lastCache ≠ .bad`. -/
theorem lastQuery_spec {s : CachedExtremaSet α β} (hv : s.Valid) :
    let res := s.lastQuery
    res.1.Valid ∧ res.1.map = s.map ∧ res.1.lastCache ≠ .bad ∧
      res.2 = Cslib.DataStructure.OrderedSet.greatest s.map.dom := by
  have hl := hv.last_ok
  unfold lastQuery
  cases hlc : s.lastCache with
  | valid k =>
    rw [hlc] at hl
    exact ⟨hv, rfl, by simp [hlc], hl.symm⟩
  | end_ =>
    rw [hlc] at hl
    refine ⟨hv, rfl, by simp [hlc], ?_⟩
    symm
    rw [← maxKey_eq_greatest, OrderedMap.maxKey_eq_none_iff]
    exact hl
  | bad =>
    cases hmax : s.map.maxKey with
    | some k =>
      have hgreat : Cslib.DataStructure.OrderedSet.greatest s.map.dom = some k := by
        rw [← maxKey_eq_greatest]
        exact hmax
      exact ⟨⟨hv.first_ok, hgreat⟩, rfl, by simp, hgreat.symm⟩
    | none =>
      have hempty : s.map.dom = ∅ := (OrderedMap.maxKey_eq_none_iff _).mp hmax
      have hgreat : Cslib.DataStructure.OrderedSet.greatest s.map.dom = none := by
        rw [← maxKey_eq_greatest]
        exact hmax
      exact ⟨⟨hv.first_ok, hempty⟩, rfl, by simp, hgreat.symm⟩

end CachedExtremaSet

/-- Sentinel-value headroom (`main.tex:271, 1137-1138`): when index-pointers have width `W ≥ 1`
bits and maximum capacity satisfies `cap ≤ 2 ^ W - 2`, there exist two distinct `W`-bit sentinel
values (`endSentinel` and `badSentinel`) outside all valid node indices `{0, ..., cap - 1}`. -/
theorem sentinel_headroom {W cap : ℕ} (hW : 1 ≤ W) (hcap : cap ≤ 2 ^ W - 2) :
    ∃ endVal badVal : BitVec W,
      endVal ≠ badVal ∧
      (∀ i < cap, BitVec.ofNat W i ≠ endVal ∧ BitVec.ofNat W i ≠ badVal) := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
  refine ⟨BitVec.ofNat W (2 ^ W - 1), BitVec.ofNat W (2 ^ W - 2), ?_, ?_⟩
  · intro heq
    have hval := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · intro i hi
    constructor
    · intro heq
      have hval := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · intro heq
      have hval := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega

/-! ### Section 5.5: Trash encoding -/

/-- Trash encoding of an explicit `next_free_node` pointer into a `W`-bit unsigned integer
(`main.tex:1161-1162`): `none ↦ 1`, `some i ↦ i + 2`. Value `0` is reserved for the implicit
`"next node in the nodes array"` link (`j + 1`). -/
@[expose] def trashEncode (W : ℕ) : Option ℕ → BitVec W
  | none => BitVec.ofNat W 1
  | some i => BitVec.ofNat W (i + 2)

/-- Literal paper decoding of a trash-encoded `next_free_node` field `v` at unused node index `j`
(`main.tex:1171-1176`): `0 ↦ some (j + 1)`, `1 ↦ none`, `v ≥ 2 ↦ some (v - 2)`. -/
@[expose] def trashDecodeRaw {W : ℕ} (j : ℕ) (v : BitVec W) : Option ℕ :=
  if v = 0 then some (j + 1)
  else if v = 1 then none
  else some (v.toNat - 2)

/-- Capacity-bounded trash decoding: identical to `trashDecodeRaw`, except that at the last array
slot `j = cap - 1` a zero word `v = 0` terminates the free list (`none`), allowing an all-zero
array to represent `[0, 1, ..., cap - 1]` with zero initial writes (`main.tex:1167-1169`). -/
@[expose] def trashDecodeBounded {W : ℕ} (cap j : ℕ) (v : BitVec W) : Option ℕ :=
  if v = 0 then (if j + 1 < cap then some (j + 1) else none)
  else if v = 1 then none
  else some (v.toNat - 2)

/-- No-overflow theorem for trash encoding (`main.tex:1163-1164`): when `cap ≤ 2 ^ W - 2` and
`i < cap`, `i + 2 < 2 ^ W`, so `(trashEncode W (some i)).toNat = i + 2` and the encoded value
never collides with the reserved codes `0` or `1`. -/
theorem trashEncode_no_overflow {W cap i : ℕ} (hcap : cap ≤ 2 ^ W - 2) (hi : i < cap) :
    i + 2 < 2 ^ W ∧
    (trashEncode W (some i)).toNat = i + 2 ∧
    trashEncode W (some i) ≠ 0 ∧
    trashEncode W (some i) ≠ 1 := by
  have hlt : i + 2 < 2 ^ W := by omega
  have htoNat : (trashEncode W (some i)).toNat = i + 2 := by
    simp only [trashEncode, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨hlt, htoNat, ?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    have h0val : (0 : BitVec W).toNat = 0 := rfl
    rw [htoNat, h0val] at this
    omega
  · intro h1
    have := congrArg BitVec.toNat h1
    have h1val : (1 : BitVec W).toNat = 1 % 2 ^ W := rfl
    rw [htoNat, h1val, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- Exact round-trip decoding of `trashEncode W none` for `W ≥ 1` (`main.tex:1161, 1174`). -/
theorem trashDecodeRaw_encode_none {W : ℕ} (hW : 1 ≤ W) (j : ℕ) :
    trashDecodeRaw j (trashEncode W none) = none := by
  have hWne : W ≠ 0 := by omega
  simp [trashDecodeRaw, trashEncode, hWne]

/-- Exact round-trip decoding of `trashEncode W (some i)` for any valid index `i < cap ≤ 2^W - 2`
(`main.tex:1162-1164, 1175`). -/
theorem trashDecodeRaw_encode_some {W cap i : ℕ} (hcap : cap ≤ 2 ^ W - 2) (hi : i < cap) (j : ℕ) :
    trashDecodeRaw j (trashEncode W (some i)) = some i := by
  have hno := trashEncode_no_overflow hcap hi
  simp only [trashDecodeRaw, hno.2.2.1, hno.2.2.2, ↓reduceIte]
  rw [hno.2.1]
  simp

/-- Decoding a zero word `0` at index `j` yields `some (j + 1)` (`main.tex:1160, 1173`). -/
theorem trashDecodeRaw_zero {W : ℕ} (j : ℕ) :
    trashDecodeRaw j (0 : BitVec W) = some (j + 1) := by
  simp [trashDecodeRaw]

/-- Zero-initialized array theorem (`main.tex:1167-1176`):
1. under `trashDecodeRaw`, an array with `0` at indices `0 .. cap - 2` and `1` at `cap - 1`
   decodes to the exact free chain `List.range cap`;
2. under `trashDecodeBounded cap`, the identically zero array `fun _ ↦ 0` decodes to the exact
   free chain `List.range cap` with zero writes. -/
theorem trashDecode_zero_init_chain {W : ℕ} (hW : 1 ≤ W) (cap : ℕ) :
    SlotAllocator.IsFreeChain
      (fun j ↦ trashDecodeRaw j (if j + 1 < cap then (0 : BitVec W) else (1 : BitVec W)))
      (if cap = 0 then none else some 0) (List.range cap) ∧
    SlotAllocator.IsFreeChain
      (fun j ↦ trashDecodeBounded cap j (0 : BitVec W))
      (if cap = 0 then none else some 0) (List.range cap) := by
  have hraw :
      (fun j ↦ trashDecodeRaw j (if j + 1 < cap then (0 : BitVec W) else (1 : BitVec W))) =
      (SlotAllocator.init cap).nextFree := by
    funext j
    simp only [SlotAllocator.init]
    split_ifs with hlt
    · exact trashDecodeRaw_zero j
    · exact trashDecodeRaw_encode_none hW j
  have hbdd :
      (fun j ↦ trashDecodeBounded cap j (0 : BitVec W)) =
      (SlotAllocator.init cap).nextFree := by
    funext j
    simp [trashDecodeBounded, SlotAllocator.init]
  have hchain := SlotAllocator.isFreeChain_range_aux 0 cap
  have hmap : (List.range cap).map (0 + ·) = List.range cap := by
    simp
  rw [hmap] at hchain
  simp only [Nat.zero_add] at hchain
  rw [hraw, hbdd]
  exact ⟨hchain, hchain⟩

/-- Bisimulation of trash-encoded free-list updates with `SlotAllocator.deallocateNode`:
writing `trashEncode W st.firstFree` into slot `p` of a trash-encoded array `raw` produces a new
raw array whose decoded `nextFree` equals `(st.deallocateNode p).nextFree`. -/
theorem trash_deallocate_bisim {W : ℕ} (hW : 1 ≤ W) (st : SlotAllocator)
    (hcap : st.cap ≤ 2 ^ W - 2) (raw : ℕ → BitVec W)
    (hfirst : ∀ q, st.firstFree = some q → q < st.cap)
    (hdec : ∀ j, trashDecodeBounded st.cap j (raw j) = st.nextFree j)
    (p : ℕ) :
    let raw' : ℕ → BitVec W := fun q ↦ if q = p then trashEncode W st.firstFree else raw q
    ∀ j, trashDecodeBounded st.cap j (raw' j) = (st.deallocateNode p).nextFree j := by
  intro raw' j
  by_cases hjp : j = p
  · subst hjp
    simp only [raw', SlotAllocator.deallocateNode, ↓reduceIte]
    cases hf : st.firstFree with
    | none =>
      have hWne : W ≠ 0 := by omega
      simp [trashDecodeBounded, trashEncode, hWne]
    | some q =>
      have hq := hfirst q hf
      have hno := trashEncode_no_overflow hcap hq
      simp only [trashDecodeBounded, hno.2.2.1, hno.2.2.2, ↓reduceIte]
      rw [hno.2.1]
      simp
  · simp only [raw', SlotAllocator.deallocateNode, hjp, ↓reduceIte]
    exact hdec j

/-! ### Section 5.6: Compressed iterators -/

/-- Uncompressed iterator holding a `W`-bit pre-leaf index-pointer and full key
(`main.tex:1182, 1187`). -/
@[ext] structure UncompressedIter (W : ℕ) where
  /-- Index-pointer to the pre-leaf node containing the key. -/
  preLeafIdx : BitVec W
  /-- Full integer key. -/
  fullKey : ℕ
  deriving DecidableEq, Repr

/-- Compressed iterator `⟨i, 𝔎⟩` (`main.tex:1184-1188`): holds a `W`-bit pre-leaf index-pointer
`i` and an 8-bit value `𝔎` storing the `C ≤ 8` least significant bits of the key. -/
@[ext] structure CompressedIter (W : ℕ) where
  /-- Index-pointer to the pre-leaf node containing the key. -/
  preLeafIdx : BitVec W
  /-- 8-bit value storing the `C` least significant bits of the key. -/
  lowChunk : BitVec 8
  deriving DecidableEq, Repr

/-- Key prefix stored in a pre-leaf's `"hash table key"` field (`main.tex:1031, 1050, 1180-1182`):
the key with its `C` least significant bits zeroed. -/
@[expose] def preLeafKeyPrefix (C k : ℕ) : ℕ :=
  (k / 2 ^ C) * 2 ^ C

/-- Compressing an uncompressed iterator by retaining only the `C` least significant bits of the
key in an 8-bit field (`main.tex:1181, 1185-1186`). -/
@[expose] def compressIter {W : ℕ} (C : ℕ) (it : UncompressedIter W) : CompressedIter W where
  preLeafIdx := it.preLeafIdx
  lowChunk := BitVec.ofNat 8 (it.fullKey % 2 ^ C)

/-- Decompressing a compressed iterator by looking up the pre-leaf's `htKey` and combining it
with the stored low chunk via bitwise OR (`main.tex:1182`). -/
@[expose] def decompressIter {W : ℕ} (htKey : BitVec W → ℕ) (cit : CompressedIter W) :
    UncompressedIter W where
  preLeafIdx := cit.preLeafIdx
  fullKey := htKey cit.preLeafIdx ||| cit.lowChunk.toNat

/-- Fundamental bitwise-OR decomposition (`main.tex:1182`): clearing the bottom `C` bits of `k` and
bitwise-ORing with `k % 2 ^ C` recovers `k` identically. -/
theorem prefix_or_lowChunk_eq (C k : ℕ) :
    preLeafKeyPrefix C k ||| (k % 2 ^ C) = k := by
  unfold preLeafKeyPrefix
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases hi : i < C
  · have hge : ¬ C ≤ i := by omega
    simp [hi, hge]
  · have hge : C ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and, hi, decide_false, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge]

/-- Exact left-inverse theorem for compressed iterators (`main.tex:1180-1190`): assuming `C ≤ 8`
and that the pre-leaf stores `htKey it.preLeafIdx = preLeafKeyPrefix C it.fullKey`, compressing
and then decompressing via bitwise OR recovers `it` identically. -/
theorem decompress_compress_eq {W C : ℕ} (hC : C ≤ 8) (htKey : BitVec W → ℕ)
    (it : UncompressedIter W) (hht : htKey it.preLeafIdx = preLeafKeyPrefix C it.fullKey) :
    decompressIter htKey (compressIter C it) = it := by
  ext
  · rfl
  · simp only [decompressIter, compressIter, hht, BitVec.toNat_ofNat]
    have hlt : it.fullKey % 2 ^ C < 2 ^ 8 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hC)
    rw [Nat.mod_eq_of_lt hlt, prefix_or_lowChunk_eq]

/-- Exact right-inverse theorem for compressed iterators (`main.tex:1180-1190`): assuming `C ≤ 8`,
`cit.lowChunk.toNat < 2 ^ C`, and `2 ^ C ∣ htKey cit.preLeafIdx`, decompressing and re-compressing
recovers `cit` identically. -/
theorem compress_decompress_eq {W C : ℕ} (htKey : BitVec W → ℕ)
    (cit : CompressedIter W) (hlow : cit.lowChunk.toNat < 2 ^ C)
    (hdvd : 2 ^ C ∣ htKey cit.preLeafIdx) :
    compressIter C (decompressIter htKey cit) = cit := by
  apply CompressedIter.ext
  · rfl
  · simp only [compressIter, decompressIter]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rcases hdvd with ⟨q, hq⟩
    have hor : (htKey cit.preLeafIdx ||| cit.lowChunk.toNat) % 2 ^ C = cit.lowChunk.toNat := by
      have heq : htKey cit.preLeafIdx ||| cit.lowChunk.toNat =
          q * 2 ^ C + cit.lowChunk.toNat := by
        have h1 : q * 2 ^ C + cit.lowChunk.toNat =
            preLeafKeyPrefix C (q * 2 ^ C + cit.lowChunk.toNat) |||
              ((q * 2 ^ C + cit.lowChunk.toNat) % 2 ^ C) :=
          (prefix_or_lowChunk_eq C _).symm
        have hpos : 0 < 2 ^ C := by positivity
        have hdiv : (q * 2 ^ C + cit.lowChunk.toNat) / 2 ^ C = q := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow, Nat.add_zero]
        have hmod : (q * 2 ^ C + cit.lowChunk.toNat) % 2 ^ C = cit.lowChunk.toNat := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
        rw [preLeafKeyPrefix, hdiv, hmod] at h1
        rw [hq, Nat.mul_comm (2 ^ C) q]
        exact h1.symm
      rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
    rw [hor, Nat.mod_eq_of_lt cit.lowChunk.isLt]

/-- Non-degenerate witness verifying slot allocation/deallocation/batch allocation, eager & lazy
cached extrema iterators, 16-bit trash encoding at maximum capacity `2^16 - 2 = 65534`, and
`K = 50, C = 5` compressed iterator round-trip (`main.tex:266-338, 1117-1192`). -/
theorem allocator_encoding_witness :
    (SlotAllocator.init 4).allocateMany 2 3 = (SlotAllocator.init 4).allocateSeq 2 3 ∧
    (let s0 : CachedExtremaSet ℕ ℤ := CachedExtremaSet.empty .lazy
     let s1 := ((s0.insert 10 1).insert 30 3).insert 20 2
     let s2 := s1.erase 10
     s2.firstCache = .bad ∧ (s2.firstQuery).2 = some 20 ∧ (s2.lastQuery).2 = some 30) ∧
    trashDecodeRaw (W := 16) 0 (trashEncode 16 (some 65533)) = some 65533 ∧
    (let it : UncompressedIter 16 := ⟨BitVec.ofNat 16 42, 123456789012345⟩
     let htKey : BitVec 16 → ℕ := fun _ ↦ preLeafKeyPrefix 5 123456789012345
     decompressIter htKey (compressIter 5 it) = it) := by
  refine ⟨SlotAllocator.allocateMany_eq_allocateSeq _ 2 3, ?_, ?_, ?_⟩
  · dsimp only
    have hv0 : (CachedExtremaSet.empty (α := ℕ) (β := ℤ) .lazy).Valid :=
      CachedExtremaSet.empty_valid .lazy
    have hv1 := CachedExtremaSet.insert_valid
      (CachedExtremaSet.insert_valid (CachedExtremaSet.insert_valid hv0 10 1) 30 3) 20 2
    have hv2 := CachedExtremaSet.erase_valid hv1 10
    set s1 := (((CachedExtremaSet.empty (α := ℕ) (β := ℤ) .lazy).insert 10 1).insert 30 3).insert
      20 2
    set s2 := s1.erase 10
    have hdom1 : s1.map.dom = {20, 30, 10} := by
      simp [s1, CachedExtremaSet.insert, CachedExtremaSet.empty, OrderedMap.dom_insert]
    have hne : (s1.map.erase 10).dom ≠ ∅ := by
      rw [OrderedMap.dom_erase, hdom1]
      decide
    have hdom2 : s2.map.dom = {20, 30} := by
      change (s1.erase 10).map.dom = {20, 30}
      unfold CachedExtremaSet.erase
      dsimp only
      split_ifs with h
      · exact False.elim (hne h)
      · rw [OrderedMap.dom_erase, hdom1]
        decide
    have hfc1 : s1.firstCache = .valid 10 := by
      simp [s1, CachedExtremaSet.insert, CachedExtremaSet.empty]
    have hmode1 : s1.mode = .lazy := rfl
    have hbad : s2.firstCache = .bad := by
      change (s1.erase 10).firstCache = .bad
      unfold CachedExtremaSet.erase
      dsimp only
      split_ifs with h
      · exact False.elim (hne h)
      · simp [hfc1, hmode1]
    have hfq : (s2.firstQuery).2 = some 20 := by
      rw [(CachedExtremaSet.firstQuery_spec hv2).2.2.2, ← CachedExtremaSet.minKey_eq_least,
        OrderedMap.minKey_eq_some_iff, hdom2]
      refine ⟨by simp, fun b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      omega
    have hlq : (s2.lastQuery).2 = some 30 := by
      rw [(CachedExtremaSet.lastQuery_spec hv2).2.2.2, ← CachedExtremaSet.maxKey_eq_greatest,
        OrderedMap.maxKey_eq_some_iff, hdom2]
      refine ⟨by simp, fun b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      omega
    exact ⟨hbad, hfq, hlq⟩
  · exact trashDecodeRaw_encode_some (W := 16) (cap := 65534) (by decide) (by decide) 0
  · exact decompress_compress_eq (by decide) _ _ rfl

end

end Papers.arxiv_2506_13991
