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

public import Papers.arxiv_2504_17327.FibonacciHeap
public import Papers.arxiv_2504_17327.SuffixBitstring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Bucket Heap Definitions, Invariant 1, and Lemma `\ref{lemm:get_bucket}`

Core definitions and structural invariants for the bucketed Fibonacci heap of Section 3
(`main.tex:302-348`):

* `BucketEntry`: a Fibonacci heap storing `(elem, pushTime)` pairs together with its half-open
  timestamp interval `[lo, hi)`.
* `IsContiguousPartition`: left-to-right contiguous partition of `[lo, hi)`.
* `BucketHeap`, `CarryInv`, and `BucketInv` (Invariant 1,
  `main.tex:305-316`).
* Sharp interval bound `2 ^ j ≤ H.time - a < 2 ^ (j + 2)` (`BucketInv.timestampDiff_bounds`).
* Constant-time bucket lookup `BucketHeap.findBucket` and Lemma `\ref{lemm:get_bucket}`
  (`findBucket_spec`, `main.tex:334-347`).

## Main definitions

* `Papers.arxiv_2504_17327.BucketEntry`
* `Papers.arxiv_2504_17327.IsContiguousPartition`
* `Papers.arxiv_2504_17327.BucketHeap`
* `Papers.arxiv_2504_17327.BucketHeap.BucketInv`
* `Papers.arxiv_2504_17327.BucketHeap.findBucket`

## Main results

* `Papers.arxiv_2504_17327.BucketHeap.BucketInv.timestampDiff_bounds`
* `Papers.arxiv_2504_17327.BucketHeap.BucketInv.bucketIdx_bounds`
* `Papers.arxiv_2504_17327.BucketHeap.findBucket_spec`: Lemma `\ref{lemm:get_bucket}`.
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

/-! ## Bucket entries and bucket minima -/

/-- A single Fibonacci heap inside a bucket together with its half-open timestamp interval
`[lo, hi)` (`main.tex:309-315`). Each stored element carries its insertion timestamp `a_i`. -/
structure BucketEntry (α : Type u) (K : Type v) : Type (max u v) where
  /-- Underlying Fibonacci heap storing `(element, pushTime)` pairs with keys in `K`. -/
  heap : FibHeap (α × ℕ) K
  /-- Left endpoint of the half-open interval `I_F = [lo, hi)`. -/
  lo : ℕ
  /-- Right endpoint of the half-open interval `I_F = [lo, hi)`. -/
  hi : ℕ

namespace BucketEntry

variable {α : Type u} {K : Type v}

/-- Minimum key stored in a `BucketEntry` as an element of `WithTop K` (`⊤` if empty). -/
def minKey (e : BucketEntry α K) : WithTop K :=
  match e.heap.minRoot with
  | none => ⊤
  | some p => (p.2 : WithTop K)

/-- Validity of a `BucketEntry` at bucket level `j`: valid Fibonacci heap, interval length `2^j`,
and every stored element has timestamp in `[lo, hi)` (`Invariant 1(a)-(b)`). -/
structure ValidAt [LinearOrder K] (j : ℕ) (e : BucketEntry α K) : Prop where
  /-- Underlying Fibonacci heap is valid. -/
  heap_valid : e.heap.Valid
  /-- Interval length equals `2 ^ j` (`Invariant 1(b)`). -/
  interval_len : e.hi = e.lo + 2 ^ j
  /-- Every stored element has insertion timestamp in `[lo, hi)` (`Invariant 1(a)`). -/
  timestamps_in : ∀ p ∈ e.heap.entries, e.lo ≤ p.1.2 ∧ p.1.2 < e.hi
  /-- All stored insertion timestamps are pairwise distinct. -/
  timestamps_nodup : (e.heap.entries.map (fun p ↦ p.1.2)).Nodup

/-- Every `BucketEntry` at level `j` holds at most `2 ^ j` elements (since distinct timestamps lie
in `[lo, lo + 2 ^ j)`). -/
theorem ValidAt.size_le_pow [LinearOrder K] {j : ℕ} {e : BucketEntry α K} (hv : e.ValidAt j) :
    e.heap.size ≤ 2 ^ j := by
  have hlen : (e.heap.entries.map (fun p ↦ p.1.2)).length = e.heap.size := by
    rw [List.length_map, hv.heap_valid.length_entries]
  have hsub : (e.heap.entries.map (fun p ↦ p.1.2)).toFinset ⊆ Finset.Ico e.lo e.hi := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact Finset.mem_Ico.mpr (hv.timestamps_in p hp)
  have hcard : e.heap.size ≤ (Finset.Ico e.lo e.hi).card := by
    calc e.heap.size
        = (e.heap.entries.map (fun p ↦ p.1.2)).length := hlen.symm
      _ = (e.heap.entries.map (fun p ↦ p.1.2)).toFinset.card :=
          (List.toFinset_card_of_nodup hv.timestamps_nodup).symm
      _ ≤ (Finset.Ico e.lo e.hi).card := Finset.card_le_card hsub
  rw [Nat.card_Ico, hv.interval_len, Nat.add_sub_cancel_left] at hcard
  exact hcard

theorem minKey_eq_none_iff {e : BucketEntry α K} :
    e.minKey = ⊤ ↔ e.heap.minRoot = none := by
  unfold minKey
  cases e.heap.minRoot <;> simp

theorem minKey_eq_some {e : BucketEntry α K} {p : (α × ℕ) × K}
    (h : e.heap.minRoot = some p) : e.minKey = (p.2 : WithTop K) := by
  simp [minKey, h]

theorem minKey_le_of_mem [LinearOrder K] {e : BucketEntry α K} (hv : e.heap.Valid)
    {p : (α × ℕ) × K} (hp : p ∈ e.heap.entries) : e.minKey ≤ (p.2 : WithTop K) := by
  unfold minKey
  cases hm : e.heap.minRoot with
  | none =>
    have h0 := hv.minRoot_eq_none_iff.mp hm
    have hnil := List.eq_nil_of_length_eq_zero (hv.length_entries.trans h0)
    rw [hnil] at hp; cases hp
  | some q =>
    exact WithTop.coe_le_coe.mpr (hv.minRoot_le_of_mem hm hp)

end BucketEntry

/-- Minimum key across all heaps in a bucket (`⊤` if empty). -/
def bucketMin {α : Type u} {K : Type v} [LinearOrder K] : List (BucketEntry α K) → WithTop K
  | [] => ⊤
  | e :: rest => min e.minKey (bucketMin rest)

@[simp]
theorem bucketMin_nil {α : Type u} {K : Type v} [LinearOrder K] :
    (bucketMin ([] : List (BucketEntry α K))) = ⊤ := by rfl

@[simp]
theorem bucketMin_cons {α : Type u} {K : Type v} [LinearOrder K]
    (e : BucketEntry α K) (rest : List (BucketEntry α K)) :
    bucketMin (e :: rest) = min e.minKey (bucketMin rest) := by rfl

theorem bucketMin_append {α : Type u} {K : Type v} [LinearOrder K]
    (l₁ l₂ : List (BucketEntry α K)) :
    bucketMin (l₁ ++ l₂) = min (bucketMin l₁) (bucketMin l₂) := by
  induction l₁ with
  | nil => simp [bucketMin]
  | cons e rest ih => simp [bucketMin, ih, min_assoc]

theorem bucketMin_le_minKey {α : Type u} {K : Type v} [LinearOrder K]
    {b : List (BucketEntry α K)} {e : BucketEntry α K} (he : e ∈ b) :
    bucketMin b ≤ e.minKey := by
  induction b with
  | nil => cases he
  | cons x rest ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih he)

theorem bucketMin_set_le {α : Type u} {K : Type v} [LinearOrder K]
    (b : List (BucketEntry α K)) (k : ℕ) (hk : k < b.length)
    (u' : BucketEntry α K) (hu : u'.minKey ≤ b[k].minKey) :
    bucketMin (b.set k u') ≤ bucketMin b := by
  induction b generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero => exact min_le_min hu le_rfl
    | succ k' => exact min_le_min le_rfl (ih k' (by simp at hk; omega) hu)

/-! ## Contiguous interval partitions -/

/-- Predicate asserting that a list of `BucketEntry`s has contiguous intervals partitioning
`[lo, hi)` from left to right (`Invariant 1(c)-(d)`). -/
def IsContiguousPartition {α : Type u} {K : Type v} :
    ℕ → ℕ → List (BucketEntry α K) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, e :: rest => e.lo = lo ∧ e.lo < e.hi ∧ IsContiguousPartition e.hi hi rest

section ContiguousPartition

variable {α : Type u} {K : Type v}

theorem isContiguousPartition_nil (lo hi : ℕ) :
    IsContiguousPartition (α := α) (K := K) lo hi [] ↔ lo = hi := by
  conv_lhs => unfold IsContiguousPartition

theorem isContiguousPartition_cons (lo hi : ℕ) (e : BucketEntry α K)
    (rest : List (BucketEntry α K)) :
    IsContiguousPartition lo hi (e :: rest) ↔
      e.lo = lo ∧ e.lo < e.hi ∧ IsContiguousPartition e.hi hi rest := by
  conv_lhs => unfold IsContiguousPartition

theorem IsContiguousPartition.le_bounds {lo hi : ℕ} {l : List (BucketEntry α K)}
    (hp : IsContiguousPartition lo hi l) : lo ≤ hi := by
  induction l generalizing lo with
  | nil => exact le_of_eq ((isContiguousPartition_nil lo hi).mp hp)
  | cons e rest ih =>
    obtain ⟨rfl, hlt, hrest⟩ := (isContiguousPartition_cons lo hi e rest).mp hp
    exact le_trans (le_of_lt hlt) (ih hrest)

theorem IsContiguousPartition.sum_lengths {lo hi : ℕ} {l : List (BucketEntry α K)}
    (hp : IsContiguousPartition lo hi l) :
    lo + (l.map fun e ↦ e.hi - e.lo).sum = hi := by
  induction l generalizing lo with
  | nil =>
    have := (isContiguousPartition_nil lo hi).mp hp
    simp [this]
  | cons e rest ih =>
    obtain ⟨rfl, hlt, hrest⟩ := (isContiguousPartition_cons lo hi e rest).mp hp
    have ih' := ih hrest
    simp only [List.map_cons, List.sum_cons]
    omega

theorem IsContiguousPartition.append_iff {lo hi : ℕ} {l₁ l₂ : List (BucketEntry α K)} :
    IsContiguousPartition lo hi (l₁ ++ l₂) ↔
      ∃ mid, IsContiguousPartition lo mid l₁ ∧ IsContiguousPartition mid hi l₂ := by
  induction l₁ generalizing lo with
  | nil =>
    simp only [List.nil_append, isContiguousPartition_nil]
    exact ⟨fun h ↦ ⟨lo, rfl, h⟩, fun ⟨mid, h1, h2⟩ ↦ h1 ▸ h2⟩
  | cons e rest ih =>
    simp only [List.cons_append, isContiguousPartition_cons]
    constructor
    · rintro ⟨rfl, hlt, hrest⟩
      obtain ⟨mid, h1, h2⟩ := ih.mp hrest
      exact ⟨mid, ⟨rfl, hlt, h1⟩, h2⟩
    · rintro ⟨mid, ⟨rfl, hlt, h1⟩, h2⟩
      exact ⟨rfl, hlt, ih.mpr ⟨mid, h1, h2⟩⟩

theorem IsContiguousPartition.mem_bounds {lo hi : ℕ} {l : List (BucketEntry α K)}
    (hp : IsContiguousPartition lo hi l) {e : BucketEntry α K} (he : e ∈ l) :
    lo ≤ e.lo ∧ e.lo < e.hi ∧ e.hi ≤ hi := by
  induction l generalizing lo with
  | nil => cases he
  | cons x rest ih =>
    obtain ⟨rfl, hlt, hrest⟩ := (isContiguousPartition_cons lo hi x rest).mp hp
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨le_rfl, hlt, hrest.le_bounds⟩
    · obtain ⟨h1, h2, h3⟩ := ih hrest he
      exact ⟨le_trans (le_of_lt hlt) h1, h2, h3⟩

/-- Replacing a single element at the same interval preserves `IsContiguousPartition`. -/
theorem IsContiguousPartition.replace_same_interval {lo hi : ℕ}
    {l₁ l₂ : List (BucketEntry α K)} {e e' : BucketEntry α K}
    (hp : IsContiguousPartition lo hi (l₁ ++ e :: l₂))
    (hlo : e'.lo = e.lo) (hhi : e'.hi = e.hi) :
    IsContiguousPartition lo hi (l₁ ++ e' :: l₂) := by
  obtain ⟨mid, h1, h2⟩ := IsContiguousPartition.append_iff.mp hp
  obtain ⟨helo, helt, hrest⟩ := (isContiguousPartition_cons mid hi e l₂).mp h2
  exact IsContiguousPartition.append_iff.mpr
    ⟨mid, h1, (isContiguousPartition_cons mid hi e' l₂).mpr
      ⟨hlo.trans helo, by omega, hhi.symm ▸ hrest⟩⟩

/-- Merging two adjacent entries `[e₁, e₂]` into one entry `e'` with `[e₁.lo, e₂.hi)` preserves
`IsContiguousPartition`. -/
theorem IsContiguousPartition.merge_pair {lo hi : ℕ}
    {l₁ l₂ : List (BucketEntry α K)} {e₁ e₂ e' : BucketEntry α K}
    (hp : IsContiguousPartition lo hi (l₁ ++ e₁ :: e₂ :: l₂))
    (hlo : e'.lo = e₁.lo) (hhi : e'.hi = e₂.hi) :
    IsContiguousPartition lo hi (l₁ ++ e' :: l₂) := by
  obtain ⟨mid, h1, h2⟩ := IsContiguousPartition.append_iff.mp hp
  obtain ⟨he1lo, he1lt, h2'⟩ := (isContiguousPartition_cons mid hi e₁ (e₂ :: l₂)).mp h2
  obtain ⟨he2lo, he2lt, hrest⟩ := (isContiguousPartition_cons e₁.hi hi e₂ l₂).mp h2'
  exact IsContiguousPartition.append_iff.mpr
    ⟨mid, h1, (isContiguousPartition_cons mid hi e' l₂).mpr
      ⟨hlo.trans he1lo, by omega, hhi.symm ▸ hrest⟩⟩

/-- Distinct indices in a contiguous partition have disjoint `[lo, hi)` intervals. -/
theorem IsContiguousPartition.disjoint_of_ne {lo hi : ℕ} {l : List (BucketEntry α K)}
    (hp : IsContiguousPartition lo hi l) {i j : ℕ} (hi' : i < l.length) (hj' : j < l.length)
    (hne : i ≠ j) {a : ℕ} (ha₁ : l[i].lo ≤ a ∧ a < l[i].hi)
    (ha₂ : l[j].lo ≤ a ∧ a < l[j].hi) : False := by
  induction l generalizing lo i j with
  | nil => simp at hi'
  | cons x rest ih =>
    obtain ⟨rfl, hlt, hrest⟩ := (isContiguousPartition_cons lo hi x rest).mp hp
    cases i with
    | zero =>
      cases j with
      | zero => exact hne rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha₁ ha₂
        have hb := hrest.mem_bounds (List.getElem_mem (by simp at hj'; omega))
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha₁ ha₂
        have hb := hrest.mem_bounds (List.getElem_mem (by simp at hi'; omega))
        omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at ha₁ ha₂
        exact ih hrest (by simp at hi'; omega) (by simp at hj'; omega) (by omega) ha₁ ha₂

end ContiguousPartition

/-! ## `BucketHeap` data structure and Invariant 1 -/

/-- Timestamp-optimal bucketed Fibonacci heap (`main.tex:302-391`).
Bucket `B[j]` is `buckets[j]`; its heaps are ordered oldest-to-newest (left-to-right on `[0, t)`),
while buckets `0, 1, ...` run right-to-left on `[0, t)`, so `buckets.reverse.flatten` partitions
`[0, time)` contiguously from left to right. -/
structure BucketHeap (α : Type u) (K : Type v) : Type (max u v) where
  /-- Array of buckets `B[0], B[1], ...`, each containing 1 or 2 `BucketEntry`s. -/
  buckets : List (List (BucketEntry α K))
  /-- Monotonic push timestamp counter `t`. -/
  time : ℕ
  /-- Suffix-minimum bitstring `S_M` (`S[j] = true ↔ ∀ k > j, M[j] ≤ M[k]`). -/
  suffixBits : List Bool

namespace BucketHeap

variable {α : Type u} {K : Type v}

/-- Flat list of all `BucketEntry`s in left-to-right timestamp order across `[0, time)`. -/
def allHeaps (H : BucketHeap α K) : List (BucketEntry α K) :=
  H.buckets.reverse.flatten

/-- Total number of Fibonacci heaps across all buckets. -/
def numHeaps (H : BucketHeap α K) : ℕ :=
  (H.buckets.map List.length).sum

/-- Total Fibonacci-heap potential across all buckets. -/
def fibPotential (H : BucketHeap α K) : ℕ :=
  (H.buckets.map fun b ↦ (b.map fun e ↦ e.heap.potential).sum).sum

/-- Total potential `Φ(H) = 20 * numHeaps + 3 * trueBits(S_M) + fibPotential` used for amortized
analysis of `Push`, `DecreaseKey`, and `Pop`. -/
def potential (H : BucketHeap α K) : ℕ :=
  20 * H.numHeaps + 3 * trueBits H.suffixBits + H.fibPotential

/-- Total number of stored elements across all buckets. -/
def size (H : BucketHeap α K) : ℕ :=
  (H.buckets.map fun b ↦ (b.map fun e ↦ e.heap.size).sum).sum

/-- All `((elem, pushTime), key)` entries currently stored in `H`. -/
def entries (H : BucketHeap α K) : List ((α × ℕ) × K) :=
  (H.allHeaps.map fun e ↦ e.heap.entries).flatten

/-- Array `M` of per-bucket minimum keys (`main.tex:331`). -/
def bucketMins [LinearOrder K] (H : BucketHeap α K) : List (WithTop K) :=
  H.buckets.map bucketMin

/-- Flattened entries of a single bucket. -/
def bucketEntries (b : List (BucketEntry α K)) : List ((α × ℕ) × K) :=
  (b.map fun e ↦ e.heap.entries).flatten

theorem allHeaps_eq (H : BucketHeap α K) : H.allHeaps = H.buckets.reverse.flatten := by rfl

theorem numHeaps_eq (H : BucketHeap α K) : H.numHeaps = (H.buckets.map List.length).sum := by rfl

theorem fibPotential_eq (H : BucketHeap α K) :
    H.fibPotential = (H.buckets.map fun b ↦ (b.map fun e ↦ e.heap.potential).sum).sum := by rfl

theorem potential_eq (H : BucketHeap α K) :
    H.potential = 20 * H.numHeaps + 3 * trueBits H.suffixBits + H.fibPotential := by rfl

theorem size_eq (H : BucketHeap α K) :
    H.size = (H.buckets.map fun b ↦ (b.map fun e ↦ e.heap.size).sum).sum := by rfl

theorem entries_eq (H : BucketHeap α K) :
    H.entries = (H.allHeaps.map fun e ↦ e.heap.entries).flatten := by rfl

theorem bucketMins_eq [LinearOrder K] (H : BucketHeap α K) :
    H.bucketMins = H.buckets.map bucketMin := by rfl

theorem bucketEntries_eq (b : List (BucketEntry α K)) :
    bucketEntries b = (b.map fun e ↦ e.heap.entries).flatten := by rfl

theorem entries_perm_flatten_buckets (H : BucketHeap α K) :
    H.entries.Perm (H.buckets.map bucketEntries).flatten := by
  unfold entries allHeaps bucketEntries
  rw [List.map_flatten, List.flatten_flatten, List.map_reverse, ← List.map_reverse, List.map_map]
  have hrev : ∀ (ls : List (List ((α × ℕ) × K))), ls.reverse.flatten.Perm ls.flatten := by
    intro ls
    induction ls with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
      rw [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.flatten_cons]
      exact (List.Perm.append_right x ih).trans List.perm_append_comm
  simpa [Function.comp_def] using
    hrev (H.buckets.map fun b ↦ (b.map fun e ↦ e.heap.entries).flatten)

/-- Relaxed invariant allowing bucket `carryIdx` to temporarily hold 3 heaps during a `Push` carry
cascade (`main.tex:359-369`). -/
structure CarryInv [LinearOrder K] (carryIdx : Option ℕ) (H : BucketHeap α K) : Prop where
  /-- Bucket sizes: 1 or 2 heaps everywhere, or up to 3 at `carryIdx`. -/
  bucket_card : ∀ j (hj : j < H.buckets.length),
    1 ≤ H.buckets[j].length ∧
    H.buckets[j].length ≤ (if carryIdx = some j then 3 else 2)
  /-- Every heap in bucket `j` is valid at level `j` (`Invariant 1(a)-(b)`). -/
  heaps_valid : ∀ j (hj : j < H.buckets.length),
    ∀ e ∈ H.buckets[j], e.ValidAt j
  /-- Intervals of `buckets.reverse.flatten` partition `[0, time)` (`Invariant 1(c)-(d)`). -/
  partition : IsContiguousPartition 0 H.time H.allHeaps
  /-- Every element `x : α` appears at most once across the entire heap. -/
  elem_nodup : (H.entries.map fun p ↦ p.1.1).Nodup
  /-- Suffix-minimum bitstring invariant (`main.tex:332`). -/
  suffix_inv : SuffixMinInv H.bucketMins H.suffixBits

/-- Full Invariant 1 (`\label{inv:buckets}`, `main.tex:305-316`) + `SuffixMinInv`. -/
abbrev BucketInv [LinearOrder K] (H : BucketHeap α K) : Prop :=
  CarryInv none H

/-- Empty `BucketHeap` at time `0` (`potential = 0`, `size = 0`). -/
def empty : BucketHeap α K :=
  ⟨[], 0, []⟩

theorem empty_inv [LinearOrder K] : (empty : BucketHeap α K).BucketInv := by
  refine ⟨fun j hj ↦ by simp [empty] at hj, fun j hj ↦ by simp [empty] at hj,
    (isContiguousPartition_nil 0 0).mpr rfl, by simp [empty, entries, allHeaps],
    ⟨rfl, fun j hj ↦ by simp [empty, bucketMins] at hj⟩⟩

@[simp]
theorem potential_empty : (empty : BucketHeap α K).potential = 0 := by
  simp [potential, numHeaps, fibPotential, empty]

@[simp]
theorem size_empty : (empty : BucketHeap α K).size = 0 := by
  simp [size, empty]

@[simp]
theorem time_empty : (empty : BucketHeap α K).time = 0 := by rfl

@[simp]
theorem entries_empty : (empty : BucketHeap α K).entries = [] := by
  simp [entries, allHeaps, empty]

/-! ## List decomposition helpers for `buckets` -/

theorem map_sum_set_eq {β : Type*} (f : β → ℕ) (l : List β) (i : ℕ) (x : β)
    (hi : i < l.length) :
    ((l.set i x).map f).sum + f l[i] = (l.map f).sum + f x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simp at hi; omega)
      omega

theorem list_set_eq_take_cons_drop {β : Type*} (l : List β) (i : ℕ) (x : β) (hi : i < l.length) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  by_cases hki : k < i
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
      List.getElem_take]
  · by_cases hkeq : k = i
    · subst hkeq
      rw [List.getElem_set_self, List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
      have hlen_t : (l.take i).length = i := by simp; omega
      have hsub : k - (l.take i).length = (k - i - 1) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega

theorem allHeaps_set_eq (bs : List (List (BucketEntry α K))) (j : ℕ)
    (b' : List (BucketEntry α K)) (hj : j < bs.length) :
    (bs.set j b').reverse.flatten =
      (bs.drop (j + 1)).reverse.flatten ++ b' ++ (bs.take j).reverse.flatten := by
  have h1 : bs.set j b' = bs.take j ++ [b'] ++ bs.drop (j + 1) := by
    rw [list_set_eq_take_cons_drop bs j b' hj]
    simp
  rw [h1, List.reverse_append, List.reverse_append, List.reverse_singleton, List.flatten_append,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem allHeaps_split_at (bs : List (List (BucketEntry α K))) (j : ℕ)
    (hj : j < bs.length) :
    bs.reverse.flatten =
      (bs.drop (j + 1)).reverse.flatten ++ bs[j] ++ (bs.take j).reverse.flatten := by
  have h1 := allHeaps_set_eq bs j bs[j] hj
  simpa [List.set_getElem_self] using h1

theorem allHeaps_split_two (bs : List (List (BucketEntry α K))) (j : ℕ)
    (hj1 : j + 1 < bs.length) :
    bs.reverse.flatten =
      (bs.drop (j + 2)).reverse.flatten ++ bs[j + 1] ++ bs[j] ++ (bs.take j).reverse.flatten := by
  have h1 := allHeaps_split_at bs j (by omega)
  have hdrop : bs.drop (j + 1) = bs[j + 1] :: bs.drop (j + 2) := List.drop_eq_getElem_cons hj1
  rw [hdrop, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h1
  simpa [List.append_assoc] using h1

theorem allHeaps_set_two (bs : List (List (BucketEntry α K))) (j : ℕ)
    (b₀ b₁ : List (BucketEntry α K)) (hj1 : j + 1 < bs.length) :
    ((bs.set j b₀).set (j + 1) b₁).reverse.flatten =
      (bs.drop (j + 2)).reverse.flatten ++ b₁ ++ b₀ ++ (bs.take j).reverse.flatten := by
  have h1 := allHeaps_split_two ((bs.set j b₀).set (j + 1) b₁) j (by simp [hj1])
  have hdrop : ((bs.set j b₀).set (j + 1) b₁).drop (j + 2) = bs.drop (j + 2) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have htake : ((bs.set j b₀).set (j + 1) b₁).take j = bs.take j := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1 hi2
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hg1 : ((bs.set j b₀).set (j + 1) b₁)[j + 1]'(by simp [hj1]) = b₁ := by
    simp
  have hg0 : ((bs.set j b₀).set (j + 1) b₁)[j]'(by simp; omega) = b₀ := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  rw [hdrop, htake, hg1, hg0] at h1
  exact h1

/-! ## Sharp timestamp bounds and Lemma `\ref{lemm:get_bucket}` (`main.tex:331-347`) -/

private theorem bucket_interval_sum_eq [LinearOrder K] {j : ℕ} {b : List (BucketEntry α K)}
    (hv : ∀ e ∈ b, e.ValidAt j) :
    (b.map fun e ↦ e.hi - e.lo).sum = b.length * 2 ^ j := by
  induction b with
  | nil => simp
  | cons e rest ih =>
    have he := hv e List.mem_cons_self
    have hrest : ∀ u ∈ rest, u.ValidAt j := fun u hu ↦ hv u (List.mem_cons_of_mem e hu)
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih hrest, he.interval_len,
      Nat.add_sub_cancel_left]
    ring

private theorem take_buckets_interval_sum [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) {j : ℕ} (hj : j ≤ H.buckets.length) :
    2 ^ j - 1 ≤ (((H.buckets.take j).reverse.flatten).map fun e ↦ e.hi - e.lo).sum ∧
    (((H.buckets.take j).reverse.flatten).map fun e ↦ e.hi - e.lo).sum ≤ 2 * (2 ^ j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < H.buckets.length := by omega
    have htake : H.buckets.take (j + 1) = H.buckets.take j ++ [H.buckets[j]] :=
      List.take_succ_eq_append_getElem hj'
    rw [htake, List.reverse_append, List.reverse_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
    have hbj := bucket_interval_sum_eq (hinv.heaps_valid j hj')
    have hcard := hinv.bucket_card j hj'
    simp only [reduceCtorEq, ↓reduceIte] at hcard
    have hih := ih (by omega)
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hmul1 : 1 * 2 ^ j ≤ H.buckets[j].length * 2 ^ j := Nat.mul_le_mul_right _ hcard.1
    have hmul2 : H.buckets[j].length * 2 ^ j ≤ 2 * 2 ^ j := Nat.mul_le_mul_right _ hcard.2
    rw [hbj, Nat.pow_succ]
    omega

/-- Sharp interval bound from Invariant 1 (`main.tex:331-340`): for every heap `e` in bucket `j`
and every timestamp `a ∈ [e.lo, e.hi)`, we have `2 ^ j ≤ H.time - a < 2 ^ (j + 2)`. -/
theorem BucketInv.timestampDiff_bounds [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) {j : ℕ} (hj : j < H.buckets.length)
    {e : BucketEntry α K} (he : e ∈ H.buckets[j]) {a : ℕ} (ha : e.lo ≤ a ∧ a < e.hi) :
    2 ^ j ≤ H.time - a ∧ H.time - a < 2 ^ (j + 2) := by
  have hall : H.allHeaps =
      (H.buckets.drop (j + 1)).reverse.flatten ++
      (H.buckets[j] ++ (H.buckets.take j).reverse.flatten) := by
    rw [allHeaps, allHeaps_split_at H.buckets j hj, List.append_assoc]
  have hp := hinv.partition
  rw [hall] at hp
  obtain ⟨start_j, _, hp_right⟩ := IsContiguousPartition.append_iff.mp hp
  obtain ⟨end_j, hp_bj, hp_suffix⟩ := IsContiguousPartition.append_iff.mp hp_right
  have hsum_bj := hp_bj.sum_lengths
  have hbj_len := bucket_interval_sum_eq (hinv.heaps_valid j hj)
  have hsum_suf := hp_suffix.sum_lengths
  have hsuf_bds := take_buckets_interval_sum hinv (by omega : j ≤ H.buckets.length)
  have hcard := hinv.bucket_card j hj
  simp only [reduceCtorEq, ↓reduceIte] at hcard
  have he_bds := hp_bj.mem_bounds he
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have hmul2 : H.buckets[j].length * 2 ^ j ≤ 2 * 2 ^ j := Nat.mul_le_mul_right _ hcard.2
  have hpow2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  omega

/-- Consequently, for `ℓ = Nat.log 2 (H.time - a)`, any bucket `j` containing timestamp `a`
satisfies `ℓ - 1 ≤ j ∧ j ≤ ℓ` (in particular `j ∈ {ℓ - 1, ℓ, ℓ + 1}`, `main.tex:339-340`). -/
theorem BucketInv.bucketIdx_bounds [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) {j : ℕ} (hj : j < H.buckets.length)
    {e : BucketEntry α K} (he : e ∈ H.buckets[j]) {a : ℕ} (ha : e.lo ≤ a ∧ a < e.hi) :
    Nat.log 2 (H.time - a) - 1 ≤ j ∧ j ≤ Nat.log 2 (H.time - a) := by
  obtain ⟨hlo, hhi⟩ := hinv.timestampDiff_bounds hj he ha
  have hpos : 0 < H.time - a := lt_of_lt_of_le (Nat.one_le_pow j 2 (by omega)) hlo
  have hlog_le : 2 ^ Nat.log 2 (H.time - a) ≤ H.time - a :=
    Nat.pow_log_le_self 2 (by omega)
  have hlt_log : H.time - a < 2 ^ (Nat.log 2 (H.time - a) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (H.time - a)
  have hj_le : j ≤ Nat.log 2 (H.time - a) := by
    have hlt : 2 ^ j < 2 ^ (Nat.log 2 (H.time - a) + 1) := lt_of_le_of_lt hlo hlt_log
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  have hle_j : Nat.log 2 (H.time - a) ≤ j + 1 := by
    have hlt : 2 ^ Nat.log 2 (H.time - a) < 2 ^ (j + 2) := lt_of_le_of_lt hlog_le hhi
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  omega

/-- Constant-time search within a single bucket (`≤ 2` heaps) for the heap whose interval contains
timestamp `a`. Returns `(slotIndex?, numIntervalChecks)`. -/
private def findSlotInBucket (b : List (BucketEntry α K)) (a : ℕ) : Option ℕ × ℕ :=
  match b with
  | [] => (none, 0)
  | [e₀] =>
    if e₀.lo ≤ a ∧ a < e₀.hi then (some 0, 1) else (none, 1)
  | e₀ :: e₁ :: _ =>
    if e₀.lo ≤ a ∧ a < e₀.hi then (some 0, 1)
    else if e₁.lo ≤ a ∧ a < e₁.hi then (some 1, 2)
    else (none, 2)

private theorem findSlotInBucket_spec {b : List (BucketEntry α K)} (hlen : b.length ≤ 2) (a : ℕ) :
    let res := findSlotInBucket b a
    res.2 ≤ 2 ∧
    (∀ s, res.1 = some s → ∃ (hs : s < b.length), b[s].lo ≤ a ∧ a < b[s].hi) ∧
    (res.1 = none → ∀ e ∈ b, ¬(e.lo ≤ a ∧ a < e.hi)) := by
  cases b with
  | nil => simp [findSlotInBucket]
  | cons e₀ rest =>
    cases rest with
    | nil =>
      simp only [findSlotInBucket]
      by_cases h : e₀.lo ≤ a ∧ a < e₀.hi
      · simp only [h, and_self, ↓reduceIte]
        exact ⟨by omega, fun s hs ↦ by
          injection hs with hs0; subst hs0; exact ⟨by simp, h⟩,
          fun hn ↦ by cases hn⟩
      · simp only [h, ↓reduceIte]
        exact ⟨by omega, (fun _ hs ↦ by cases hs), fun _ e he ↦ by
          simp only [List.mem_singleton] at he; subst he; exact h⟩
    | cons e₁ rest' =>
      cases rest' with
      | nil =>
        simp only [findSlotInBucket]
        by_cases h0 : e₀.lo ≤ a ∧ a < e₀.hi
        · simp only [h0, and_self, ↓reduceIte]
          exact ⟨by omega, fun s hs ↦ by
            injection hs with hs0; subst hs0; exact ⟨by simp, h0⟩,
            fun hn ↦ by cases hn⟩
        · simp only [h0, ↓reduceIte]
          by_cases h1 : e₁.lo ≤ a ∧ a < e₁.hi
          · simp only [h1, and_self, ↓reduceIte]
            exact ⟨by omega, fun s hs ↦ by
              injection hs with hs0; subst hs0; exact ⟨by simp, h1⟩,
              fun hn ↦ by cases hn⟩
          · simp only [h1, ↓reduceIte]
            exact ⟨by omega, (fun _ hs ↦ by cases hs), fun _ e he ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> assumption⟩
      | cons _ _ => simp at hlen

/-- Lemma `\ref{lemm:get_bucket}` (`main.tex:334-347`): given timestamp `a` and current time
`H.time`, compute the bucket index `j` and slot index `s` of the unique Fibonacci heap containing
`a` in `O(1)` time (`≤ 6` interval checks across buckets `ℓ - 1, ℓ, ℓ + 1`, `0` key comparisons). -/
def findBucket (H : BucketHeap α K) (a : ℕ) : Option (ℕ × ℕ) × ℕ :=
  let ℓ := Nat.log 2 (H.time - a)
  let checkIdx (j : ℕ) : Option (ℕ × ℕ) × ℕ :=
    match H.buckets[j]? with
    | none => (none, 0)
    | some b =>
      let r := findSlotInBucket b a
      (r.1.map fun s ↦ (j, s), r.2)
  let r₁ := checkIdx (ℓ - 1)
  match r₁.1 with
  | some p => (some p, r₁.2)
  | none =>
    let r₂ := checkIdx ℓ
    match r₂.1 with
    | some p => (some p, r₁.2 + r₂.2)
    | none =>
      let r₃ := checkIdx (ℓ + 1)
      (r₃.1, r₁.2 + r₂.2 + r₃.2)

/-- Uniqueness of `(j, s)` for any timestamp `a` in a valid `BucketHeap`. -/
theorem BucketInv.unique_bucket_of_timestamp [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) {j₁ j₂ s₁ s₂ a : ℕ}
    (hj₁ : j₁ < H.buckets.length) (hj₂ : j₂ < H.buckets.length)
    (hs₁ : s₁ < H.buckets[j₁].length) (hs₂ : s₂ < H.buckets[j₂].length)
    (ha₁ : H.buckets[j₁][s₁].lo ≤ a ∧ a < H.buckets[j₁][s₁].hi)
    (ha₂ : H.buckets[j₂][s₂].lo ≤ a ∧ a < H.buckets[j₂][s₂].hi) :
    j₁ = j₂ ∧ s₁ = s₂ := by
  by_contra hne
  have hidx : ∀ (j s : ℕ) (hj : j < H.buckets.length) (hs : s < H.buckets[j].length),
      ∃ idx, ∃ (hidx : idx < H.allHeaps.length),
        H.allHeaps[idx] = H.buckets[j][s] ∧
        idx = ((H.buckets.drop (j + 1)).reverse.flatten).length + s := by
    intro j s hj hs
    have hall := allHeaps_split_at H.buckets j hj
    refine ⟨((H.buckets.drop (j + 1)).reverse.flatten).length + s,
      by rw [allHeaps, hall]; simp; omega, ?_, rfl⟩
    simp only [allHeaps, hall, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hs]
  obtain ⟨idx₁, hidx₁, heq₁, hpos₁⟩ := hidx j₁ s₁ hj₁ hs₁
  obtain ⟨idx₂, hidx₂, heq₂, hpos₂⟩ := hidx j₂ s₂ hj₂ hs₂
  have hidx_ne : idx₁ ≠ idx₂ := by
    by_cases hjne : j₁ = j₂
    · subst hjne
      have hsne : s₁ ≠ s₂ := fun hs0 ↦ hne ⟨rfl, hs0⟩
      omega
    · suffices hlt : ∀ p q, p < q → (hp : p < H.buckets.length) → (hq : q < H.buckets.length) →
          ∀ sp sq, sp < H.buckets[p].length → sq < H.buckets[q].length →
          ((H.buckets.drop (q + 1)).reverse.flatten).length + sq <
          ((H.buckets.drop (p + 1)).reverse.flatten).length + sp by
        rcases lt_or_gt_of_ne hjne with h | h
        · have := hlt j₁ j₂ h hj₁ hj₂ s₁ s₂ hs₁ hs₂; omega
        · have := hlt j₂ j₁ h hj₂ hj₁ s₂ s₁ hs₂ hs₁; omega
      intro p q hpq hp hq sp sq hsp hsq
      have hdrop : H.buckets.drop (p + 1) =
          (H.buckets.drop (p + 1)).take (q - (p + 1)) ++
          H.buckets[q] :: H.buckets.drop (q + 1) := by
        have h1 := List.take_append_drop (q - (p + 1)) (H.buckets.drop (p + 1))
        rw [List.drop_drop] at h1
        have hsum : p + 1 + (q - (p + 1)) = q := by omega
        rw [hsum, List.drop_eq_getElem_cons hq] at h1
        exact h1.symm
      rw [hdrop, List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        List.length_append]
      omega
  exact hinv.partition.disjoint_of_ne hidx₁ hidx₂ hidx_ne (heq₁.symm ▸ ha₁) (heq₂.symm ▸ ha₂)

/-- Correctness and `O(1)` (`≤ 6` checks) cost of Lemma `\ref{lemm:get_bucket}`
(`main.tex:334-347`). -/
theorem findBucket_spec [LinearOrder K] {H : BucketHeap α K} (hinv : H.BucketInv)
    {j s : ℕ} (hj : j < H.buckets.length) (hs : s < H.buckets[j].length)
    {a : ℕ} (ha : H.buckets[j][s].lo ≤ a ∧ a < H.buckets[j][s].hi) :
    (findBucket H a).1 = some (j, s) ∧ (findBucket H a).2 ≤ 6 := by
  have hj_bds := hinv.bucketIdx_bounds hj (List.getElem_mem hs) ha
  set ℓ := Nat.log 2 (H.time - a)
  have hcheck : ∀ k,
      let r := match H.buckets[k]? with
        | none => (none, 0)
        | some b => let r := findSlotInBucket b a; (r.1.map fun s ↦ (k, s), r.2)
      r.2 ≤ 2 ∧
      (∀ p, r.1 = some p → p = (j, s)) ∧
      (k = j → r.1 = some (j, s)) := by
    intro k
    dsimp only
    cases hget : H.buckets[k]? with
    | none =>
      refine ⟨by dsimp only; omega, (fun _ hp ↦ by cases hp), fun hkj ↦ ?_⟩
      subst hkj
      rw [List.getElem?_eq_getElem hj] at hget
      cases hget
    | some b =>
      have hk : k < H.buckets.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      have hbeq : b = H.buckets[k] :=
        Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hk))
      subst hbeq
      have hcard := hinv.bucket_card k hk
      simp only [reduceCtorEq, ↓reduceIte] at hcard
      obtain ⟨hcost, hsome, hnone⟩ := findSlotInBucket_spec hcard.2 a
      refine ⟨hcost, ?_, ?_⟩
      · intro p hp
        simp only [Option.map_eq_some_iff] at hp
        obtain ⟨s', hs', rfl⟩ := hp
        obtain ⟨hs'lt, has'⟩ := hsome s' hs'
        obtain ⟨heq1, heq2⟩ := hinv.unique_bucket_of_timestamp hk hj hs'lt hs has' ha
        exact Prod.ext heq1 heq2
      · intro hkj
        subst hkj
        cases hfs : (findSlotInBucket H.buckets[k] a).1 with
        | none =>
          exact (hnone hfs H.buckets[k][s] (List.getElem_mem hs) ha).elim
        | some s' =>
          obtain ⟨hs'lt, has'⟩ := hsome s' hfs
          obtain ⟨_, heq2⟩ := hinv.unique_bucket_of_timestamp hk hk hs'lt hs has' ha
          subst heq2
          simp [hfs]
  obtain ⟨hc1, hs1, hk1⟩ := hcheck (ℓ - 1)
  obtain ⟨hc2, hs2, hk2⟩ := hcheck ℓ
  obtain ⟨hc3, _, _⟩ := hcheck (ℓ + 1)
  rcases h1 : (match H.buckets[ℓ - 1]? with
      | none => (none, 0)
      | some b => ((findSlotInBucket b a).1.map fun s ↦ (ℓ - 1, s), (findSlotInBucket b a).2)) with
    ⟨o1, c1⟩
  rcases h2 : (match H.buckets[ℓ]? with
      | none => (none, 0)
      | some b => ((findSlotInBucket b a).1.map fun s ↦ (ℓ, s), (findSlotInBucket b a).2)) with
    ⟨o2, c2⟩
  simp only [h1] at hc1 hs1 hk1
  simp only [h2] at hc2 hs2 hk2
  unfold findBucket
  dsimp only
  have hℓ : Nat.log 2 (H.time - a) = ℓ := rfl
  simp only [hℓ, h1, h2]
  cases o1 with
  | some p =>
    exact ⟨congrArg some (hs1 p rfl), by dsimp only; omega⟩
  | none =>
    cases o2 with
    | some p =>
      exact ⟨congrArg some (hs2 p rfl), by dsimp only; omega⟩
    | none =>
      have hj_cases : j = ℓ - 1 ∨ j = ℓ := by omega
      rcases hj_cases with h | h
      · have := hk1 h.symm; cases this
      · have := hk2 h.symm; cases this

/-- Shared single-entry replacement helper for `decreaseKey` and `pop`: replacing `H.buckets[j][s]`
with a valid entry `e'` sharing the same interval `[lo, hi)` preserves bucket cardinalities,
heap validity, contiguous partition, and `numHeaps`, and factors `allHeaps` around `e` vs `e'`. -/
theorem replace_entry_structure [LinearOrder K] {H : BucketHeap α K} (hinv : H.BucketInv)
    {j s : ℕ} (hj : j < H.buckets.length) (hs : s < H.buckets[j].length)
    {e' : BucketEntry α K} (hve' : e'.ValidAt j)
    (hlo : e'.lo = H.buckets[j][s].lo) (hhi : e'.hi = H.buckets[j][s].hi) :
    let buckets' := H.buckets.set j (H.buckets[j].set s e')
    (∀ i (hi : i < buckets'.length),
      1 ≤ buckets'[i].length ∧ buckets'[i].length ≤ (if (none : Option ℕ) = some i then 3 else 2)) ∧
    (∀ i (hi : i < buckets'.length), ∀ u ∈ buckets'[i], u.ValidAt i) ∧
    IsContiguousPartition 0 H.time buckets'.reverse.flatten ∧
    (buckets'.map List.length).sum = H.numHeaps ∧
    (∃ L R, H.allHeaps = L ++ H.buckets[j][s] :: R ∧ buckets'.reverse.flatten = L ++ e' :: R) := by
  set e := H.buckets[j][s]
  set bj' := H.buckets[j].set s e'
  set buckets' := H.buckets.set j bj'
  have hall_H := allHeaps_split_at H.buckets j hj
  have hall_H' := allHeaps_set_eq H.buckets j bj' hj
  have hbj_split : H.buckets[j] =
      H.buckets[j].take s ++ e :: H.buckets[j].drop (s + 1) := by
    have h1 := List.take_append_drop s H.buckets[j]
    rw [List.drop_eq_getElem_cons hs] at h1
    exact h1.symm
  have hbj'_split : bj' = H.buckets[j].take s ++ e' :: H.buckets[j].drop (s + 1) :=
    list_set_eq_take_cons_drop H.buckets[j] s e' hs
  let L := (H.buckets.drop (j + 1)).reverse.flatten ++ H.buckets[j].take s
  let R := H.buckets[j].drop (s + 1) ++ (H.buckets.take j).reverse.flatten
  have hH_all : H.allHeaps = L ++ e :: R := by
    unfold allHeaps; rw [hall_H, hbj_split]; simp [L, R, List.append_assoc]
  have hH'_all : buckets'.reverse.flatten = L ++ e' :: R := by
    rw [hall_H', hbj'_split]; simp [L, R, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ⟨L, R, hH_all, hH'_all⟩⟩
  · intro i hi
    have hi' : i < H.buckets.length := by simpa [buckets'] using hi
    have hc := hinv.bucket_card i hi'
    by_cases hij : i = j
    · subst hij; simpa [buckets', bj'] using hc
    · simpa [buckets', List.getElem_set_ne (Ne.symm hij)] using hc
  · intro i hi u hu
    have hi' : i < H.buckets.length := by simpa [buckets'] using hi
    by_cases hij : i = j
    · subst hij
      simp only [buckets', List.getElem_set_self] at hu
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu
      by_cases hms : m = s
      · subst hms; simpa [bj'] using hve'
      · have hms' : m < H.buckets[i].length := by simpa [bj'] using hm
        have hget : bj'[m] = H.buckets[i][m] := by simp [bj', List.getElem_set_ne (Ne.symm hms)]
        rw [hget]
        exact hinv.heaps_valid i hi' _ (List.getElem_mem hms')
    · rw [show buckets'[i] = H.buckets[i] by
        simp [buckets', List.getElem_set_ne (Ne.symm hij)]] at hu
      exact hinv.heaps_valid i hi' u hu
  · have hp0 := hinv.partition
    rw [hH_all] at hp0
    rw [hH'_all]
    exact hp0.replace_same_interval hlo hhi
  · unfold numHeaps
    have h1 := map_sum_set_eq List.length H.buckets j bj' hj
    simp only [bj', List.length_set] at h1
    dsimp only [buckets', bj']
    omega

end BucketHeap

end Papers.arxiv_2504_17327
