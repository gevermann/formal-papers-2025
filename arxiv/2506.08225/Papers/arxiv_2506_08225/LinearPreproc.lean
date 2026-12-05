module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import Papers.arxiv_2506_08225.Defs

/-!
# Linear-Time and Linear-Space Preprocessing Primitives

This module defines the `ResourceCost` cost monoid (tracking both step count `time` and allocated
`words`) plugged into `Cslib.Algorithms.Lean.TimeM`, together with verified linear-time,
linear-space implementations of:

* Stable bucket grouping (`bucketGroupM`) and stable counting sort (`countingSortM`),
* Suffix-array inversion (`rankArrayM`, matching `Cslib.Algorithms.Lean.SuffixArray.rankArray`),
* Reversed BWT construction (`bwtRevM`, matching `bwtRev`),
* Amortized linear-time Kasai LCP construction (`kasaiM`, matching `kasaiArray` and `lcpArray`),
* Monotone-stack `PSV` and `NSV` arrays (`psvArrayM`, `nsvArrayM`, matching `psv` and `nsv`).

## Cost Model

Every `TimeM ResourceCost α` computation accumulates:
* `time : ℕ` — step count charging `1` per loop iteration, array access/update, stack pop/push,
  character comparison, list node traversal, and allocation step.
* `words : ℕ` — cumulative allocated memory words (upper-bounding peak live memory), charging `k`
  for allocating an array of size `k` and `1` per list cons node.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

/-! ## Resource Cost Monoid -/

/-- Combined time (step count) and space (allocated words) cost tracked in `TimeM ResourceCost`. -/
@[ext]
structure ResourceCost where
  /-- Total elementary computation steps. -/
  time : ℕ
  /-- Total allocated memory words (upper-bounding peak working space). -/
  words : ℕ
  deriving DecidableEq, Repr

namespace ResourceCost

instance : Zero ResourceCost where
  zero := ⟨0, 0⟩

instance : Add ResourceCost where
  add a b := ⟨a.time + b.time, a.words + b.words⟩

instance : AddCommMonoid ResourceCost where
  add_assoc a b c := by ext <;> exact Nat.add_assoc _ _ _
  zero_add a := by ext <;> exact Nat.zero_add _
  add_zero a := by ext <;> exact Nat.add_zero _
  add_comm a b := by ext <;> exact Nat.add_comm _ _
  nsmul := nsmulRec

@[simp] theorem zero_time : (0 : ResourceCost).time = 0 := rfl
@[simp] theorem zero_words : (0 : ResourceCost).words = 0 := rfl
@[simp] theorem add_time (a b : ResourceCost) : (a + b).time = a.time + b.time := rfl
@[simp] theorem add_words (a b : ResourceCost) : (a + b).words = a.words + b.words := rfl

end ResourceCost

/-- Charge `t` time steps and `w` allocated words. -/
@[expose] def tickCost (t w : ℕ) : TimeM ResourceCost PUnit :=
  TimeM.tick ⟨t, w⟩

/-- Charge `t` time steps and `0` additional words. -/
@[expose] def tickTime (t : ℕ) : TimeM ResourceCost PUnit :=
  TimeM.tick ⟨t, 0⟩

@[simp] theorem ret_tickCost (t w : ℕ) : (tickCost t w).ret = () := rfl
@[simp] theorem time_tickCost (t w : ℕ) : (tickCost t w).time = ⟨t, w⟩ := rfl
@[simp] theorem ret_tickTime (t : ℕ) : (tickTime t).ret = () := rfl
@[simp] theorem time_tickTime (t : ℕ) : (tickTime t).time = ⟨t, 0⟩ := rfl

/-! ## Stable Bucket Grouping and Counting Sort -/

/-- Stable bucket grouping of `xs` into `K` buckets indexed by `key : α → ℕ`, preserving the
original relative order inside every bucket. Runs in `xs.length + K + 1` time and words. -/
def bucketGroupM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    TimeM ResourceCost (Array (List α)) :=
  match xs with
  | [] => do
    tickCost (K + 1) (K + 1)
    pure (Array.replicate K [])
  | x :: xs' => do
    let arr ← bucketGroupM xs' key K
    tickCost 1 1
    let k := key x
    pure (if hk : k < arr.size then arr.set k (x :: arr[k]) else arr)

theorem size_bucketGroupM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (bucketGroupM xs key K).ret.size = K := by
  induction xs with
  | nil => simp [bucketGroupM]
  | cons x xs ih =>
    simp only [bucketGroupM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with hk
    · rw [Array.size_set, ih]
    · exact ih

theorem getElem_bucketGroupM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) {k : ℕ}
    (hk : k < K) :
    (bucketGroupM xs key K).ret[k]'(by rw [size_bucketGroupM]; exact hk) =
      xs.filter (fun x ↦ key x == k) := by
  induction xs with
  | nil => simp [bucketGroupM]
  | cons x xs ih =>
    simp only [bucketGroupM, TimeM.ret_bind, TimeM.ret_pure, List.filter_cons]
    have hsz : (bucketGroupM xs key K).ret.size = K := size_bucketGroupM xs key K
    split_ifs with hlt
    · by_cases heq : key x = k
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Array.getElem_set_self, ih]
      · have hne : (key x == k) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [Array.getElem_set_ne (by omega) (by omega) heq, ih]
    · have hne : key x ≠ k := by omega
      have hbf : (key x == k) = false := beq_false_of_ne hne
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih]

theorem time_bucketGroupM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (bucketGroupM xs key K).time.time = xs.length + K + 1 := by
  induction xs with
  | nil => simp [bucketGroupM]
  | cons x xs ih =>
    simp only [bucketGroupM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time,
      time_tickCost, ResourceCost.zero_time, List.length_cons]
    omega

theorem words_bucketGroupM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (bucketGroupM xs key K).time.words = xs.length + K + 1 := by
  induction xs with
  | nil => simp [bucketGroupM]
  | cons x xs ih =>
    simp only [bucketGroupM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words,
      time_tickCost, ResourceCost.zero_words, List.length_cons]
    omega

/-- Flatten buckets `buckets[i], buckets[i + 1], …, buckets[buckets.size - 1]` in order. -/
def flattenBucketsM {α : Type*} (buckets : Array (List α)) (i : ℕ) :
    TimeM ResourceCost (List α) :=
  if hi : i < buckets.size then do
    let rest ← flattenBucketsM buckets (i + 1)
    let b := buckets[i]
    tickCost (b.length + 1) b.length
    pure (b ++ rest)
  else
    pure []
termination_by buckets.size - i

theorem ret_flattenBucketsM {α : Type*} (buckets : Array (List α)) (i : ℕ) :
    (flattenBucketsM buckets i).ret =
      (List.range' i (buckets.size - i)).flatMap (fun k ↦ buckets.getD k []) := by
  fun_induction flattenBucketsM buckets i with
  | case1 i hi ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, ih]
    have hsub : buckets.size - i = (buckets.size - (i + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.flatMap_cons]
    have hgd : buckets.getD i [] = buckets[i] := by simp [Array.getD, hi]
    rw [hgd]
  | case2 i hi =>
    have h0 : buckets.size - i = 0 := by omega
    simp [h0]

theorem time_flattenBucketsM {α : Type*} (buckets : Array (List α)) (i : ℕ) :
    (flattenBucketsM buckets i).time.time =
      (buckets.size - i) + (flattenBucketsM buckets i).ret.length := by
  fun_induction flattenBucketsM buckets i with
  | case1 i hi ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      ResourceCost.add_time, time_tickCost, ResourceCost.zero_time, List.length_append]
    omega
  | case2 i hi =>
    simp only [TimeM.time_pure, TimeM.ret_pure, ResourceCost.zero_time, List.length_nil]
    omega

theorem words_flattenBucketsM {α : Type*} (buckets : Array (List α)) (i : ℕ) :
    (flattenBucketsM buckets i).time.words = (flattenBucketsM buckets i).ret.length := by
  fun_induction flattenBucketsM buckets i with
  | case1 i hi ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      ResourceCost.add_words, time_tickCost, ResourceCost.zero_words, List.length_append]
    omega
  | case2 i hi =>
    simp [TimeM.time_pure, TimeM.ret_pure]

/-- Stable counting sort of `xs : List α` by integer keys `key : α → ℕ` in `[0, K)`.
Runs in `O(|xs| + K)` time and `O(|xs| + K)` words. -/
def countingSortM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    TimeM ResourceCost (List α) := do
  let buckets ← bucketGroupM xs key K
  flattenBucketsM buckets 0

private theorem range'_zero_eq_range (n : ℕ) : List.range' 0 n = List.range n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp

theorem ret_countingSortM {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).ret =
      (List.range K).flatMap (fun k ↦ xs.filter (fun x ↦ key x == k)) := by
  simp only [countingSortM, TimeM.ret_bind, ret_flattenBucketsM, size_bucketGroupM, Nat.sub_zero,
    range'_zero_eq_range]
  refine List.flatMap_congr fun k hk ↦ ?_
  rw [List.mem_range] at hk
  have hsz := size_bucketGroupM xs key K
  have hgd : (bucketGroupM xs key K).ret.getD k [] =
      (bucketGroupM xs key K).ret[k]'(by rw [hsz]; exact hk) := by
    simp [Array.getD, hsz, hk]
  rw [hgd, getElem_bucketGroupM xs key K hk]

private theorem flatMap_filter_perm {α : Type*} (xs : List α) (key : α → ℕ) :
    ∀ K, (∀ x ∈ xs, key x < K) →
      ((List.range K).flatMap (fun k ↦ xs.filter (fun x ↦ key x == k))).Perm xs := by
  intro K hK
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hkx : key x < K := hK x List.mem_cons_self
    have ih' := ih (fun y hy ↦ hK y (List.mem_cons_of_mem x hy))
    have hsplit : List.range K =
        List.range (key x) ++ key x :: List.range' (key x + 1) (K - (key x + 1)) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_range, List.getElem_append]
      split_ifs with hlt
      · rw [List.getElem_range]
      · simp only [List.length_range] at hlt
        cases hi : i - key x with
        | zero =>
          simp only [List.length_range, hi, List.getElem_cons_zero]; omega
        | succ d =>
          simp only [List.length_range, hi, List.getElem_cons_succ, List.getElem_range']; omega
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have hL : (List.range (key x)).flatMap (fun k ↦ (x :: xs).filter (fun y ↦ key y == k)) =
        (List.range (key x)).flatMap (fun k ↦ xs.filter (fun y ↦ key y == k)) := by
      refine List.flatMap_congr fun k hk ↦ ?_
      rw [List.mem_range] at hk
      simp [beq_false_of_ne (by omega : key x ≠ k)]
    have hM : (x :: xs).filter (fun y ↦ key y == key x) =
        x :: xs.filter (fun y ↦ key y == key x) := by
      simp
    have hR : (List.range' (key x + 1) (K - (key x + 1))).flatMap
          (fun k ↦ (x :: xs).filter (fun y ↦ key y == k)) =
        (List.range' (key x + 1) (K - (key x + 1))).flatMap
          (fun k ↦ xs.filter (fun y ↦ key y == k)) := by
      refine List.flatMap_congr fun k hk ↦ ?_
      rw [List.mem_range'_1] at hk
      simp [beq_false_of_ne (by omega : key x ≠ k)]
    rw [hL, hM, hR]
    have hperm1 :
        ((List.range (key x)).flatMap (fun k ↦ xs.filter (fun y ↦ key y == k)) ++
          (x :: xs.filter (fun y ↦ key y == key x) ++
            (List.range' (key x + 1) (K - (key x + 1))).flatMap
              (fun k ↦ xs.filter (fun y ↦ key y == k)))).Perm
        (x :: ((List.range (key x)).flatMap (fun k ↦ xs.filter (fun y ↦ key y == k)) ++
          (xs.filter (fun y ↦ key y == key x) ++
            (List.range' (key x + 1) (K - (key x + 1))).flatMap
              (fun k ↦ xs.filter (fun y ↦ key y == k))))) := by
      rw [List.cons_append]
      exact List.perm_middle
    refine hperm1.trans (List.Perm.cons x ?_)
    rw [hsplit, List.flatMap_append, List.flatMap_cons] at ih'
    exact ih'

theorem countingSortM_perm {α : Type*} {xs : List α} {key : α → ℕ} {K : ℕ}
    (hK : ∀ x ∈ xs, key x < K) :
    (countingSortM xs key K).ret.Perm xs := by
  rw [ret_countingSortM]
  exact flatMap_filter_perm xs key K hK

theorem countingSortM_length {α : Type*} {xs : List α} {key : α → ℕ} {K : ℕ}
    (hK : ∀ x ∈ xs, key x < K) :
    (countingSortM xs key K).ret.length = xs.length :=
  (countingSortM_perm hK).length_eq

theorem countingSortM_length_le {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).ret.length ≤ xs.length := by
  rw [ret_countingSortM]
  have hsub : ((List.range K).flatMap (fun k ↦ xs.filter (fun x ↦ key x == k))).Perm
      (xs.filter (fun x ↦ decide (key x < K))) := by
    have h1 := flatMap_filter_perm (xs.filter (fun x ↦ decide (key x < K))) key K
      (fun x hx ↦ by simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
    have hcongr : (List.range K).flatMap
          (fun k ↦ (xs.filter (fun x ↦ decide (key x < K))).filter (fun x ↦ key x == k)) =
        (List.range K).flatMap (fun k ↦ xs.filter (fun x ↦ key x == k)) := by
      refine List.flatMap_congr fun k hk ↦ ?_
      rw [List.mem_range] at hk
      rw [List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      by_cases h : key x = k
      · simp [h, hk]
      · simp [beq_false_of_ne h]
    rwa [hcongr] at h1
  rw [hsub.length_eq]
  exact List.length_filter_le _ _

theorem countingSortM_pairwise_le {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  rw [ret_countingSortM, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_
      ((List.pairwise_iff_getElem (R := fun _ _ ↦ True)).mpr fun _ _ _ _ _ ↦ trivial)
    intro a b ha hb _
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    omega
  · refine List.Pairwise.imp ?_ (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_range]; exact hij : (List.range K).Pairwise (· < ·))
    intro k₁ k₂ hlt a ha b hb
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    omega

/-- **Stability of `countingSortM`**: if `xs` is pairwise ordered by `R`, then `countingSortM`
produces a list pairwise ordered lexicographically by `(key, R)`. -/
theorem countingSortM_stable_pairwise {α : Type*} {xs : List α} {R : α → α → Prop}
    (hxs : xs.Pairwise R) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).ret.Pairwise (fun a b ↦ key a < key b ∨ (key a = key b ∧ R a b)) := by
  rw [ret_countingSortM, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (hxs.filter (fun x ↦ key x == k))
    intro a b ha hb hab
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact Or.inr ⟨ha.2.trans hb.2.symm, hab⟩
  · refine List.Pairwise.imp ?_ (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_range]; exact hij : (List.range K).Pairwise (· < ·))
    intro k₁ k₂ hlt a ha b hb
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact Or.inl (by omega)

theorem time_countingSortM_le {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).time.time ≤ 2 * xs.length + 2 * K + 1 := by
  have h1 := time_bucketGroupM xs key K
  have h2 := time_flattenBucketsM (bucketGroupM xs key K).ret 0
  have h3 := countingSortM_length_le xs key K
  have hsz := size_bucketGroupM xs key K
  simp only [countingSortM, TimeM.time_bind, TimeM.ret_bind, ResourceCost.add_time] at h3 ⊢
  rw [h1, h2, hsz, Nat.sub_zero]
  omega

theorem words_countingSortM_le {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    (countingSortM xs key K).time.words ≤ 2 * xs.length + K + 1 := by
  have h1 := words_bucketGroupM xs key K
  have h2 := words_flattenBucketsM (bucketGroupM xs key K).ret 0
  have h3 := countingSortM_length_le xs key K
  simp only [countingSortM, TimeM.time_bind, TimeM.ret_bind, ResourceCost.add_words] at h3 ⊢
  rw [h1, h2]
  omega

/-! ## Inverse Permutation (`rankArrayM`) and Reversed BWT (`bwtRevM`) -/

private def rankArrayGoM : List ℕ → ℕ → Array ℕ → TimeM ResourceCost (Array ℕ)
  | [], _, rk => pure rk
  | i :: l, r, rk => do
    tickTime 1
    rankArrayGoM l (r + 1) (rk.set! i r)

private theorem ret_rankArrayGoM_append (n : ℕ) (l₁ l₂ : List ℕ) :
    (rankArrayGoM l₂ l₁.length (rankArray n l₁)).ret = rankArray n (l₁ ++ l₂) := by
  induction l₂ generalizing l₁ with
  | nil => simp [rankArrayGoM]
  | cons i l₂ ih =>
    simp only [rankArrayGoM, TimeM.ret_bind]
    have h1 := ih (l₁ ++ [i])
    rw [List.length_append, List.length_singleton, rankArray_append_singleton,
      List.append_assoc, List.singleton_append] at h1
    exact h1

private theorem time_rankArrayGoM (l : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (rankArrayGoM l r rk).time.time = l.length := by
  induction l generalizing r rk with
  | nil => simp [rankArrayGoM]
  | cons i l ih =>
    simp only [rankArrayGoM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
      List.length_cons, ih]
    omega

private theorem words_rankArrayGoM (l : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (rankArrayGoM l r rk).time.words = 0 := by
  induction l generalizing r rk with
  | nil => simp [rankArrayGoM]
  | cons i l ih =>
    simp only [rankArrayGoM, TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]

/-- Timed inverse suffix-array construction matching `Cslib.Algorithms.Lean.SuffixArray.rankArray`.
Runs in `n + sa.length + 1` time and `n + 1` words. -/
def rankArrayM (n : ℕ) (sa : List ℕ) : TimeM ResourceCost (Array ℕ) := do
  tickCost (n + 1) (n + 1)
  rankArrayGoM sa 0 (Array.replicate n 0)

theorem ret_rankArrayM (n : ℕ) (sa : List ℕ) :
    (rankArrayM n sa).ret = rankArray n sa := by
  simp only [rankArrayM, TimeM.ret_bind]
  have h := ret_rankArrayGoM_append n [] sa
  simpa only [List.length_nil, rankArray_nil, List.nil_append] using h

theorem time_rankArrayM (n : ℕ) (sa : List ℕ) :
    (rankArrayM n sa).time.time = n + sa.length + 1 := by
  simp only [rankArrayM, TimeM.time_bind, ResourceCost.add_time, time_tickCost, time_rankArrayGoM]
  omega

theorem words_rankArrayM (n : ℕ) (sa : List ℕ) :
    (rankArrayM n sa).time.words = n + 1 := by
  simp only [rankArrayM, TimeM.time_bind, ResourceCost.add_words, time_tickCost, words_rankArrayGoM,
    Nat.add_zero]

private def bwtRevGoM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ) (i : ℕ)
    (acc : Array α) : TimeM ResourceCost (Array α) :=
  if hi : i < sa.size then do
    tickCost 1 1
    let p := sa[i]
    let pos := if p = 0 then 0 else T.size - p
    bwtRevGoM T sa (i + 1) (acc.push (T.getD pos default))
  else
    pure acc
termination_by sa.size - i

private theorem size_bwtRevGoM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ)
    (i : ℕ) (acc : Array α) :
    (bwtRevGoM T sa i acc).ret.size = acc.size + (sa.size - i) := by
  induction hd : sa.size - i generalizing i acc with
  | zero =>
    have hi : ¬ i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_right hi]
    simp only [TimeM.ret_pure, Nat.add_zero]
  | succ d ih =>
    have hi : i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_left hi]
    simp only [TimeM.ret_bind]
    rw [ih (i + 1) _ (by omega), Array.size_push]
    omega

private theorem getElem_bwtRevGoM_lt {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ)
    (i : ℕ) (acc : Array α) {k : ℕ} (hk : k < acc.size) :
    (bwtRevGoM T sa i acc).ret[k]'(by rw [size_bwtRevGoM]; omega) = acc[k] := by
  suffices h : ∀ d i (acc : Array α), sa.size - i = d → (hk' : k < acc.size) →
      (bwtRevGoM T sa i acc).ret[k]'(by rw [size_bwtRevGoM]; omega) = acc[k] from
    h (sa.size - i) i acc rfl hk
  intro d
  induction d with
  | zero =>
    intro i acc hd hk'
    have hi : ¬ i < sa.size := by omega
    have hret : (bwtRevGoM T sa i acc).ret = acc := by rw [bwtRevGoM, dite_eq_right hi]; rfl
    simp only [hret]
  | succ d ih =>
    intro i acc hd hk'
    have hi : i < sa.size := by omega
    set pos := if sa[i] = 0 then 0 else T.size - sa[i]
    have hret : (bwtRevGoM T sa i acc).ret =
        (bwtRevGoM T sa (i + 1) (acc.push (T.getD pos default))).ret := by
      rw [bwtRevGoM, dite_eq_left hi]; rfl
    simp only [hret]
    rw [ih (i + 1) _ (by omega) (by rw [Array.size_push]; omega), Array.getElem_push_lt hk']

private theorem getElem_bwtRevGoM_ge {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ)
    (i : ℕ) (acc : Array α) {j : ℕ} (hj : j < sa.size - i) :
    (bwtRevGoM T sa i acc).ret[acc.size + j]'(by rw [size_bwtRevGoM]; omega) =
      T.getD (if sa[i + j]'(by omega) = 0 then 0 else T.size - sa[i + j]'(by omega)) default := by
  suffices h : ∀ d i (acc : Array α) j, sa.size - i = d → (hj' : j < sa.size - i) →
      (bwtRevGoM T sa i acc).ret[acc.size + j]'(by rw [size_bwtRevGoM]; omega) =
        T.getD (if sa[i + j]'(by omega) = 0 then 0 else T.size - sa[i + j]'(by omega)) default from
    h (sa.size - i) i acc j rfl hj
  intro d
  induction d with
  | zero => intro _ _ _ hd hj'; omega
  | succ d ih =>
    intro i acc j hd hj'
    have hi : i < sa.size := by omega
    set pos := if sa[i] = 0 then 0 else T.size - sa[i]
    have hret : (bwtRevGoM T sa i acc).ret =
        (bwtRevGoM T sa (i + 1) (acc.push (T.getD pos default))).ret := by
      rw [bwtRevGoM, dite_eq_left hi]; rfl
    simp only [hret]
    cases j with
    | zero =>
      have hlt : acc.size < (acc.push (T.getD pos default)).size := by rw [Array.size_push]; omega
      have hget := getElem_bwtRevGoM_lt T sa (i + 1) (acc.push (T.getD pos default)) hlt
      simpa only [Nat.add_zero, Array.getElem_push_eq] using hget
    | succ j' =>
      have hidx : acc.size + (j' + 1) = (acc.push (T.getD pos default)).size + j' := by
        rw [Array.size_push]; omega
      have h1 := ih (i + 1) (acc.push (T.getD pos default)) j' (by omega) (by omega)
      simp only [show i + 1 + j' = i + (j' + 1) by omega] at h1
      simpa only [hidx] using h1

private theorem time_bwtRevGoM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ)
    (i : ℕ) (acc : Array α) :
    (bwtRevGoM T sa i acc).time.time = sa.size - i := by
  induction hd : sa.size - i generalizing i acc with
  | zero =>
    have hi : ¬ i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_right hi]
    simp only [TimeM.time_pure, ResourceCost.zero_time]
  | succ d ih =>
    have hi : i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickCost]
    rw [ih (i + 1) _ (by omega)]
    omega

private theorem words_bwtRevGoM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ)
    (i : ℕ) (acc : Array α) :
    (bwtRevGoM T sa i acc).time.words = sa.size - i := by
  induction hd : sa.size - i generalizing i acc with
  | zero =>
    have hi : ¬ i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_right hi]
    simp only [TimeM.time_pure, ResourceCost.zero_words]
  | succ d ih =>
    have hi : i < sa.size := by omega
    rw [bwtRevGoM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickCost]
    rw [ih (i + 1) _ (by omega)]
    omega

/-- Timed construction of the reversed BWT array `bwtRev` from `T` and `saRev T`.
Runs in `sa.size + 1` time and `sa.size + 1` words. -/
def bwtRevM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ) :
    TimeM ResourceCost (Array α) := do
  tickCost 1 1
  bwtRevGoM T sa 0 #[]

theorem ret_bwtRevM {α : Type*} [LinearOrder α] [Inhabited α] (T : List α) :
    (bwtRevM T.toArray (saRev T).toArray).ret.toList = bwtRev T := by
  have hsz : (bwtRevM T.toArray (saRev T).toArray).ret.size = T.length := by
    simp only [bwtRevM, TimeM.ret_bind, size_bwtRevGoM, List.length_nil,
      List.size_toArray, length_saRev]
    omega
  refine List.ext_getElem (by rw [Array.length_toList, hsz, length_bwtRev]) fun i hi1 hi2 ↦ ?_
  rw [Array.getElem_toList]
  have hiT : i < T.length := by rw [length_bwtRev] at hi2; exact hi2
  have hget := getElem_bwtRevGoM_ge T.toArray (saRev T).toArray 0 #[] (j := i)
    (by simp [length_saRev, hiT])
  simp only [List.length_nil, Nat.zero_add, List.getElem_toArray, List.size_toArray] at hget
  have hret : (bwtRevM T.toArray (saRev T).toArray).ret =
      (bwtRevGoM T.toArray (saRev T).toArray 0 #[]).ret := rfl
  simp only [hret]
  rw [hget]
  have htp := val_textPos T ⟨i, hiT⟩
  have hlt : (if (saRev T)[i]'(by rw [length_saRev]; exact hiT) = 0 then 0
      else T.length - (saRev T)[i]'(by rw [length_saRev]; exact hiT)) < T.length := by
    rw [← htp]; exact (textPos T ⟨i, hiT⟩).isLt
  have hgd : T.toArray.getD (if (saRev T)[i]'(by rw [length_saRev]; exact hiT) = 0 then 0
      else T.length - (saRev T)[i]'(by rw [length_saRev]; exact hiT)) default =
      T[(textPos T ⟨i, hiT⟩).val] := by
    simp only [Array.getD, List.size_toArray, hlt, ↓reduceDIte]
    congr 1; exact htp.symm
  rw [hgd, getElem_textPos_eq_bwtRev T ⟨i, hiT⟩]

theorem time_bwtRevM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ) :
    (bwtRevM T sa).time.time = sa.size + 1 := by
  simp only [bwtRevM, TimeM.time_bind, ResourceCost.add_time, time_tickCost, time_bwtRevGoM,
    Nat.sub_zero]
  omega

theorem words_bwtRevM {α : Type*} [Inhabited α] (T : Array α) (sa : Array ℕ) :
    (bwtRevM T sa).time.words = sa.size + 1 := by
  simp only [bwtRevM, TimeM.time_bind, ResourceCost.add_words, time_tickCost, words_bwtRevGoM,
    Nat.sub_zero]
  omega

/-! ## Amortized Linear-Time Kasai LCP Construction -/

private def extendM {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ) :
    TimeM ResourceCost ℕ :=
  if hlt : j + h < w.size ∧ i + h < w.size then
    if w[j + h]'hlt.1 = w[i + h]'hlt.2 then do
      tickTime 1
      extendM w j i (h + 1)
    else do
      tickTime 1
      pure h
  else do
    tickTime 1
    pure h
termination_by w.size - (i + h)

private theorem ret_extendM {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ) :
    (extendM w j i h).ret = h + List.lcpLen (w.toList.drop (j + h)) (w.toList.drop (i + h)) := by
  fun_induction extendM w j i h with
  | case1 h hlt heq ih =>
    simp only [TimeM.ret_bind] at ih ⊢
    rw [ih, List.drop_eq_getElem_cons (i := j + h) (l := w.toList) (by simpa using hlt.1),
      List.drop_eq_getElem_cons (i := i + h) (l := w.toList) (by simpa using hlt.2),
      Array.getElem_toList, Array.getElem_toList, heq, List.lcpLen_cons_cons_self,
      show j + (h + 1) = j + h + 1 by omega, show i + (h + 1) = i + h + 1 by omega]
    omega
  | case2 h hlt hne =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [List.drop_eq_getElem_cons (i := j + h) (l := w.toList) (by simpa using hlt.1),
      List.drop_eq_getElem_cons (i := i + h) (l := w.toList) (by simpa using hlt.2),
      Array.getElem_toList, Array.getElem_toList, List.lcpLen_cons_cons]
    simp only [hne, ↓reduceIte, Nat.add_zero]
  | case3 h hlt =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have h1 := List.lcpLen_le_length_left (w.toList.drop (j + h)) (w.toList.drop (i + h))
    have h2 := List.lcpLen_le_length_right (w.toList.drop (j + h)) (w.toList.drop (i + h))
    simp only [List.length_drop, Array.length_toList] at h1 h2
    omega

private theorem le_ret_extendM {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ) :
    h ≤ (extendM w j i h).ret := by
  rw [ret_extendM]; omega

private theorem ret_extendM_le_size {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ)
    (hh : h ≤ w.size) : (extendM w j i h).ret ≤ w.size := by
  rw [ret_extendM]
  have h2 := List.lcpLen_le_length_right (w.toList.drop (j + h)) (w.toList.drop (i + h))
  simp only [List.length_drop, Array.length_toList] at h2
  omega

private theorem time_extendM {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ) :
    (extendM w j i h).time.time + h = (extendM w j i h).ret + 1 := by
  fun_induction extendM w j i h with
  | case1 h hlt heq ih =>
    simp only [TimeM.time_bind, TimeM.ret_bind, ResourceCost.add_time, time_tickTime] at ih ⊢
    omega
  | case2 h hlt hne =>
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      ResourceCost.add_time, time_tickTime, ResourceCost.zero_time]
    omega
  | case3 h hlt =>
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      ResourceCost.add_time, time_tickTime, ResourceCost.zero_time]
    omega

private theorem words_extendM {α : Type*} [DecidableEq α] (w : Array α) (j i h : ℕ) :
    (extendM w j i h).time.words = 0 := by
  fun_induction extendM w j i h with
  | case1 h hlt heq ih =>
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]
  | case2 _ _ _ => simp
  | case3 _ _ => simp

private def kasaiLoopM {α : Type*} [DecidableEq α] (w : Array α) (sa rk : Array ℕ)
    (i h : ℕ) (lcp : Array ℕ) : TimeM ResourceCost (Array ℕ) :=
  if i < w.size then
    if rk[i]! = 0 then do
      tickTime 1
      kasaiLoopM w sa rk (i + 1) h lcp
    else do
      tickTime 1
      let h' ← extendM w sa[rk[i]! - 1]! i h
      kasaiLoopM w sa rk (i + 1) (h' - 1) (lcp.set! rk[i]! h')
  else
    pure lcp
termination_by w.size - i

private theorem ret_kasaiLoopM {α : Type*} [DecidableEq α] (w : Array α) (sa rk : Array ℕ)
    (i h : ℕ) (lcp : Array ℕ) :
    (kasaiLoopM w sa rk i h lcp).ret = kasaiLoop w sa rk i h lcp := by
  fun_induction kasaiLoopM w sa rk i h lcp with
  | case1 i h lcp hi hr0 ih =>
    rw [kasaiLoop_of_rk_zero w sa rk hi hr0]
    simpa only [TimeM.ret_bind] using ih
  | case2 i h lcp hi hr0 ih =>
    rw [kasaiLoop_of_rk_ne_zero w sa rk hi hr0]
    simp only [TimeM.ret_bind]
    simpa only [ret_extendM] using ih (extendM w sa[rk[i]! - 1]! i h).ret
  | case3 i h lcp hi =>
    rw [kasaiLoop_of_le w sa rk (Nat.not_lt.mp hi)]
    rfl

private theorem time_kasaiLoopM_le {α : Type*} [DecidableEq α] (w : Array α) (sa rk : Array ℕ)
    (i h : ℕ) (lcp : Array ℕ) (hh : h ≤ w.size) :
    (kasaiLoopM w sa rk i h lcp).time.time + h ≤ 3 * (w.size - i) + w.size := by
  fun_induction kasaiLoopM w sa rk i h lcp with
  | case1 i h lcp hi hr0 ih =>
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    have hih := ih hh
    omega
  | case2 i h lcp hi hr0 ih =>
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    have hext_time := time_extendM w sa[rk[i]! - 1]! i h
    have hext_le := ret_extendM_le_size w sa[rk[i]! - 1]! i h hh
    have hih := ih (extendM w sa[rk[i]! - 1]! i h).ret (by omega)
    omega
  | case3 i h lcp hi =>
    simp only [TimeM.time_pure, ResourceCost.zero_time]
    omega

private theorem words_kasaiLoopM {α : Type*} [DecidableEq α] (w : Array α) (sa rk : Array ℕ)
    (i h : ℕ) (lcp : Array ℕ) :
    (kasaiLoopM w sa rk i h lcp).time.words = 0 := by
  fun_induction kasaiLoopM w sa rk i h lcp with
  | case1 i h lcp hi hr0 ih =>
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]
  | case2 i h lcp hi hr0 ih =>
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime, words_extendM, Nat.zero_add]
    exact ih (extendM w sa[rk[i]! - 1]! i h).ret
  | case3 _ _ _ _ => simp

/-- Amortized linear-time Kasai LCP construction matching `kasaiArray` and `lcpArray`.
Runs in `≤ 6 * w.size + sa.size + 2` time and `2 * w.size + 2` words. -/
def kasaiM {α : Type*} [DecidableEq α] (w : Array α) (sa : Array ℕ) :
    TimeM ResourceCost (Array ℕ) := do
  let rk ← rankArrayM w.size sa.toList
  tickCost (w.size + 1) (w.size + 1)
  kasaiLoopM w sa rk 0 0 (Array.replicate w.size 0)

theorem ret_kasaiM {α : Type*} [DecidableEq α] (w : Array α) (sa : Array ℕ) :
    (kasaiM w sa).ret = kasaiArray w sa := by
  simp only [kasaiM, TimeM.ret_bind, ret_rankArrayM, ret_kasaiLoopM, kasaiArray]

theorem ret_kasaiM_toList {α : Type*} [LinearOrder α] {w : Array α} {sa : Array ℕ}
    (hsa : IsSuffixArray w.toList sa.toList) :
    (kasaiM w sa).ret.toList = lcpArray w.toList sa.toList := by
  rw [ret_kasaiM]
  exact kasaiArray_toList hsa

theorem time_kasaiM_le {α : Type*} [DecidableEq α] (w : Array α) (sa : Array ℕ) :
    (kasaiM w sa).time.time ≤ 6 * w.size + sa.size + 2 := by
  simp only [kasaiM, TimeM.time_bind, ResourceCost.add_time, time_rankArrayM, time_tickCost,
    Array.length_toList]
  have hloop := time_kasaiLoopM_le w sa (rankArrayM w.size sa.toList).ret 0 0
    (Array.replicate w.size 0) (Nat.zero_le _)
  omega

theorem words_kasaiM {α : Type*} [DecidableEq α] (w : Array α) (sa : Array ℕ) :
    (kasaiM w sa).time.words = 2 * w.size + 2 := by
  simp only [kasaiM, TimeM.time_bind, ResourceCost.add_words, words_rankArrayM, time_tickCost,
    words_kasaiLoopM]
  omega

/-! ## Monotone-Stack `PSV` and `NSV` Arrays -/

private def popGeM (l : Array ℕ) (v : ℕ) : List ℕ → TimeM ResourceCost (List ℕ)
  | [] => pure []
  | top :: rest => do
    tickTime 1
    if l.getD top 0 ≥ v then
      popGeM l v rest
    else
      pure (top :: rest)

private theorem popGeM_spec (l : Array ℕ) (v : ℕ) (st : List ℕ) :
    (∃ popped, st = popped ++ (popGeM l v st).ret ∧
      ∀ p ∈ popped, v ≤ l.getD p 0) ∧
    (∀ top rest, (popGeM l v st).ret = top :: rest → l.getD top 0 < v) ∧
    (popGeM l v st).time.time + (popGeM l v st).ret.length ≤ st.length + 1 ∧
    (popGeM l v st).time.words = 0 := by
  induction st with
  | nil =>
    refine ⟨⟨[], rfl, fun _ h ↦ nomatch h⟩, fun _ _ h ↦ ?_, by simp [popGeM], by simp [popGeM]⟩
    simp [popGeM] at h
  | cons top rest ih =>
    simp only [popGeM]
    split_ifs with hge
    · obtain ⟨⟨popped, heq, hpop⟩, htop, htime, hwords⟩ := ih
      refine ⟨⟨top :: popped, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simpa only [TimeM.ret_bind, List.cons_append] using congrArg (top :: ·) heq
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hge
        · exact hpop p hp'
      · simpa only [TimeM.ret_bind] using htop
      · simp only [TimeM.time_bind, TimeM.ret_bind, ResourceCost.add_time, time_tickTime,
          List.length_cons]
        omega
      · simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime, hwords]
    · refine ⟨⟨[], rfl, fun _ h ↦ nomatch h⟩, ?_, ?_, ?_⟩
      · intro t r heq
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.cons.injEq] at heq
        rw [← heq.1]
        omega
      · simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
          ResourceCost.add_time, time_tickTime, ResourceCost.zero_time, List.length_cons]
        omega
      · simp

private def psvLoopM (l : Array ℕ) (i : ℕ) (st : List ℕ) (res : Array ℤ) :
    TimeM ResourceCost (Array ℤ) :=
  if hi : i < l.size then do
    let st' ← popGeM l l[i] st
    let ans : ℤ := match st' with
      | [] => -1
      | top :: _ => (top : ℤ)
    tickCost 1 1
    psvLoopM l (i + 1) (i :: st') (res.set! i ans)
  else
    pure res
termination_by l.size - i

private theorem size_psvLoopM (l : Array ℕ) (i : ℕ) (st : List ℕ) (res : Array ℤ) :
    (psvLoopM l i st res).ret.size = res.size := by
  fun_induction psvLoopM l i st res with
  | case1 i st res hi ih =>
    simp only [TimeM.ret_bind]
    rw [ih (popGeM l l[i] st).ret, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  | case2 _ _ _ _ => rfl

private theorem time_psvLoopM_le (l : Array ℕ) (i : ℕ) (st : List ℕ) (res : Array ℤ) :
    (psvLoopM l i st res).time.time ≤ 3 * (l.size - i) + st.length := by
  fun_induction psvLoopM l i st res with
  | case1 i st res hi ih =>
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickCost]
    have hpop := (popGeM_spec l l[i] st).2.2.1
    have hih := ih (popGeM l l[i] st).ret
    simp only [List.length_cons] at hih
    omega
  | case2 _ _ _ _ =>
    simp only [TimeM.time_pure, ResourceCost.zero_time]
    omega

private theorem words_psvLoopM (l : Array ℕ) (i : ℕ) (st : List ℕ) (res : Array ℤ) :
    (psvLoopM l i st res).time.words = l.size - i := by
  fun_induction psvLoopM l i st res with
  | case1 i st res hi ih =>
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickCost,
      (popGeM_spec l l[i] st).2.2.2]
    have hih := ih (popGeM l l[i] st).ret
    omega
  | case2 _ _ _ hi =>
    simp only [TimeM.time_pure, ResourceCost.zero_words]
    omega

private theorem psv_eq_neg_one_of_forall_ge (l : List ℕ) (i : ℕ)
    (h : ∀ k < i, l.getD i 0 ≤ l.getD k 0) : psv l i = -1 := by
  have hge := neg_one_le_psv l i
  by_contra hne
  have hnn : 0 ≤ psv l i := by omega
  lift psv l i to ℕ using hnn with p hp
  have ⟨hpi, hplt⟩ := psv_spec_of_nonneg l hp.symm
  have := h p hpi
  omega

private theorem psv_eq_of_largest (l : List ℕ) {i top : ℕ}
    (htop_lt : top < i) (htop_val : l.getD top 0 < l.getD i 0)
    (hbetween : ∀ k, top < k → k < i → l.getD i 0 ≤ l.getD k 0) :
    psv l i = (top : ℤ) := by
  have hle : (top : ℤ) ≤ psv l i := le_psv_of_lt l htop_lt htop_val
  have hnn : 0 ≤ psv l i := by omega
  lift psv l i to ℕ using hnn with p hp
  have ⟨hpi, hplt⟩ := psv_spec_of_nonneg l hp.symm
  rcases lt_or_eq_of_le (show top ≤ p by omega) with hgt | heq
  · have := hbetween p hgt hpi; omega
  · exact congrArg (Int.ofNat) heq.symm

private theorem getElem_psvLoopM_spec (l : Array ℕ) (i : ℕ) (st : List ℕ) (res : Array ℤ)
    (hi_le : i ≤ l.size) (hres : res.size = l.size)
    (hdone : ∀ k (hk : k < i), res[k]'(by omega) = psv l.toList k)
    (hst_lt : ∀ s ∈ st, s < i)
    (hst_pw : st.Pairwise (fun a b ↦ b < a ∧ l.getD b 0 < l.getD a 0))
    (hst_cov : ∀ k < i, k ∉ st → ∃ j, k < j ∧ j < i ∧ l.getD j 0 ≤ l.getD k 0) :
    ∀ k (hk : k < l.size),
      (psvLoopM l i st res).ret[k]'(by rw [size_psvLoopM, hres]; exact hk) = psv l.toList k := by
  have hgetD : ∀ m, l.getD m 0 = l.toList.getD m 0 := fun m ↦ by
    by_cases hm : m < l.size <;> simp [Array.getD, List.getD, hm]
  fun_induction psvLoopM l i st res with
  | case1 i st res hi ih =>
    set st' := (popGeM l l[i] st).ret
    set ans : ℤ := match st' with | [] => -1 | top :: _ => (top : ℤ)
    have hret : (psvLoopM l i st res).ret =
        (psvLoopM l (i + 1) (i :: st') (res.set! i ans)).ret := by
      rw [psvLoopM, dite_eq_left hi]; rfl
    simp only [hret]
    obtain ⟨⟨popped, hst_eq, hpop_ge⟩, htop_lt, -, -⟩ := popGeM_spec l l[i] st
    have hli : l.toList.getD i 0 = l[i] := by
      have hi' : i < l.toList.length := by simpa using hi
      simp [List.getD, List.getElem?_eq_getElem hi']
    have hst'_sub : ∀ s ∈ st', s ∈ st := fun s hs ↦ by
      rw [hst_eq]; exact List.mem_append_right popped hs
    have hst'_pw : st'.Pairwise (fun a b ↦ b < a ∧ l.getD b 0 < l.getD a 0) := by
      rw [hst_eq] at hst_pw
      exact (List.pairwise_append.mp hst_pw).2.1
    have hno_between : ∀ k < i,
        (∀ s ∈ st', s < k) → l.toList.getD i 0 ≤ l.toList.getD k 0 := by
      intro k hk hgt_st'
      by_contra hlt
      push Not at hlt
      suffices hcontra : ∀ d m, i - m = d → m < i → (∀ s ∈ st', s < m) →
          l.toList.getD m 0 < l.toList.getD i 0 → False from
        hcontra (i - k) k rfl hk hgt_st' hlt
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ihd =>
        intro m hdm hm hgt hm_val
        by_cases hmem : m ∈ st
        · rw [hst_eq, List.mem_append] at hmem
          rcases hmem with hmp | hms'
          · have hge := hpop_ge m hmp
            rw [hgetD, ← hli] at hge
            omega
          · have := hgt m hms'; omega
        · obtain ⟨j, hmj, hji, hjle⟩ := hst_cov m hm hmem
          rw [hgetD, hgetD] at hjle
          exact ihd (i - j) (by omega) j rfl hji (fun s hs ↦ lt_trans (hgt s hs) hmj)
            (lt_of_le_of_lt hjle hm_val)
    have hans_eq : ans = psv l.toList i := by
      dsimp only [ans]
      cases hst'eq : st' with
      | nil =>
        symm
        exact psv_eq_neg_one_of_forall_ge l.toList i fun k hk ↦
          hno_between k hk (by simp [hst'eq])
      | cons top rest =>
        symm
        have htop_in : top ∈ st' := by rw [hst'eq]; exact List.mem_cons_self
        have htop_lt_i : top < i := hst_lt top (hst'_sub top htop_in)
        have htop_v : l.toList.getD top 0 < l.toList.getD i 0 := by
          rw [← hgetD, hli]
          exact htop_lt top rest hst'eq
        refine psv_eq_of_largest l.toList htop_lt_i htop_v fun k htk hki ↦
          hno_between k hki fun s hs ↦ ?_
        rw [hst'eq, List.mem_cons] at hs
        rcases hs with rfl | hsr
        · exact htk
        · rw [hst'eq, List.pairwise_cons] at hst'_pw
          exact lt_trans (hst'_pw.1 s hsr).1 htk
    refine ih st' (by omega) (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hres])
      ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Array.set!_eq_setIfInBounds]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [Array.getElem_setIfInBounds_ne (by omega) (by omega)]
        exact hdone k hlt
      · rw [Array.getElem_setIfInBounds_self]
        exact hans_eq
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · omega
      · exact Nat.lt_succ_of_lt (hst_lt s (hst'_sub s hs'))
    · rw [List.pairwise_cons]
      refine ⟨fun s hs ↦ ?_, hst'_pw⟩
      have hslt : s < i := hst_lt s (hst'_sub s hs)
      have hsval : l.getD s 0 < l.getD i 0 := by
        rw [hgetD i, hli]
        cases hst'eq : st' with
        | nil => rw [hst'eq] at hs; cases hs
        | cons top rest =>
          rw [hst'eq, List.mem_cons] at hs
          have htv := htop_lt top rest hst'eq
          rcases hs with rfl | hsr
          · exact htv
          · rw [hst'eq, List.pairwise_cons] at hst'_pw
            exact lt_trans (hst'_pw.1 s hsr).2 htv
      exact ⟨hslt, hsval⟩
    · intro k hk hknot
      rw [List.mem_cons, not_or] at hknot
      have hki : k < i := by omega
      by_cases hmem : k ∈ st
      · rw [hst_eq, List.mem_append] at hmem
        rcases hmem with hkp | hks'
        · refine ⟨i, hki, Nat.lt_succ_self i, ?_⟩
          have hge := hpop_ge k hkp
          rw [hgetD i, hli]; exact hge
        · exact absurd hks' hknot.2
      · obtain ⟨j, hkj, hji, hjle⟩ := hst_cov k hki hmem
        exact ⟨j, hkj, Nat.lt_succ_of_lt hji, hjle⟩
  | case2 i st res hi =>
    intro k hk
    have hret : (psvLoopM l i st res).ret = res := by rw [psvLoopM, dite_eq_right hi]; rfl
    simp only [hret]
    exact hdone k (by omega)

/-- Linear-time monotone-stack computation of the `PSV` array matching `psv l.toList`.
Runs in `≤ 4 * l.size + 1` time and `2 * l.size + 1` words. -/
def psvArrayM (l : Array ℕ) : TimeM ResourceCost (Array ℤ) := do
  tickCost (l.size + 1) (l.size + 1)
  psvLoopM l 0 [] (Array.replicate l.size (-1))

theorem size_psvArrayM (l : Array ℕ) : (psvArrayM l).ret.size = l.size := by
  simp [psvArrayM, size_psvLoopM]

theorem getElem_psvArrayM (l : Array ℕ) {i : ℕ} (hi : i < l.size) :
    (psvArrayM l).ret[i]'(by rw [size_psvArrayM]; exact hi) = psv l.toList i := by
  simp only [psvArrayM, TimeM.ret_bind]
  exact getElem_psvLoopM_spec l 0 [] (Array.replicate l.size (-1)) (Nat.zero_le _)
    Array.size_replicate (fun k hk ↦ by omega) (fun _ h ↦ nomatch h) List.Pairwise.nil
    (fun k hk _ ↦ by omega) i hi

theorem time_psvArrayM_le (l : Array ℕ) : (psvArrayM l).time.time ≤ 4 * l.size + 1 := by
  simp only [psvArrayM, TimeM.time_bind, ResourceCost.add_time, time_tickCost]
  have h := time_psvLoopM_le l 0 [] (Array.replicate l.size (-1))
  simp only [Nat.sub_zero, List.length_nil] at h
  omega

theorem words_psvArrayM (l : Array ℕ) : (psvArrayM l).time.words = 2 * l.size + 1 := by
  simp only [psvArrayM, TimeM.time_bind, ResourceCost.add_words, time_tickCost, words_psvLoopM,
    Nat.sub_zero]
  omega

/-- Mirror identity: `nsv l i = (l.length - 1 : ℤ) - psv l.reverse (l.length - 1 - i)`. -/
theorem nsv_eq_sub_psv_reverse (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    nsv l i = (l.length - 1 : ℤ) - psv l.reverse (l.length - 1 - i) := by
  have hgetR : ∀ k (hk : k < l.length), l.reverse.getD k 0 = l.getD (l.length - 1 - k) 0 := by
    intro k hk
    have h1 : k < l.reverse.length := by rw [List.length_reverse]; exact hk
    have h2 : l.length - 1 - k < l.length := by omega
    rw [List.getD, List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, Option.getD_some, List.getElem_reverse]
  have hri : l.length - 1 - i < l.length := by omega
  have hrev_i : l.reverse.getD (l.length - 1 - i) 0 = l.getD i 0 := by
    rw [hgetR (l.length - 1 - i) hri]
    have : l.length - 1 - (l.length - 1 - i) = i := by omega
    rw [this]
  rcases lt_or_ge (psv l.reverse (l.length - 1 - i)) 0 with hneg | hnn
  · have hpsv : psv l.reverse (l.length - 1 - i) = -1 := by
      have := neg_one_le_psv l.reverse (l.length - 1 - i); omega
    rw [hpsv]
    have hle := nsv_le_length l i
    by_contra hne
    have hlt : nsv l i < (l.length : ℤ) := by omega
    have hnn' : 0 ≤ nsv l i := by have := self_lt_nsv l hi; omega
    lift nsv l i to ℕ using hnn' with m hm
    have ⟨him, hmlt⟩ := nsv_spec_of_lt l (by omega) hm.symm
    have hrm_lt : l.length - 1 - m < l.length - 1 - i := by omega
    have hrm_val : l.reverse.getD (l.length - 1 - m) 0 < l.reverse.getD (l.length - 1 - i) 0 := by
      rw [hrev_i, hgetR (l.length - 1 - m) (by omega)]
      have : l.length - 1 - (l.length - 1 - m) = m := by omega
      rwa [this]
    have := le_psv_of_lt l.reverse hrm_lt hrm_val
    omega
  · lift psv l.reverse (l.length - 1 - i) to ℕ using hnn with p hp
    have ⟨hpi, hplt⟩ := psv_spec_of_nonneg l.reverse hp.symm
    have hval_p : l.getD (l.length - 1 - p) 0 < l.getD i 0 := by
      rw [← hrev_i, ← hgetR p (by omega)]; exact hplt
    have hnsv_le : nsv l i ≤ ((l.length - 1 - p : ℕ) : ℤ) :=
      nsv_le_of_lt l (by omega) hval_p
    have hnn' : 0 ≤ nsv l i := by have := self_lt_nsv l hi; omega
    lift nsv l i to ℕ using hnn' with m hm
    have ⟨him, hmlt⟩ := nsv_spec_of_lt l (by omega) hm.symm
    have hrm_lt : l.length - 1 - m < l.length - 1 - i := by omega
    have hrm_val : l.reverse.getD (l.length - 1 - m) 0 < l.reverse.getD (l.length - 1 - i) 0 := by
      rw [hrev_i, hgetR (l.length - 1 - m) (by omega)]
      have : l.length - 1 - (l.length - 1 - m) = m := by omega
      rwa [this]
    have hle_p := le_psv_of_lt l.reverse hrm_lt hrm_val
    omega

/-- Linear-time monotone-stack computation of the `NSV` array matching `nsv l.toList`,
implemented via `psvArrayM` on `l.reverse`. Runs in `≤ 6 * l.size + 3` time and
`4 * l.size + 3` words. -/
def nsvArrayM (l : Array ℕ) : TimeM ResourceCost (Array ℤ) := do
  tickCost (l.size + 1) (l.size + 1)
  let rev := l.reverse
  let psvRev ← psvArrayM rev
  tickCost (l.size + 1) (l.size + 1)
  let n : ℤ := (l.size : ℤ) - 1
  pure (Array.ofFn fun i : Fin l.size ↦
    n - psvRev.getD (l.size - 1 - i.val) (-1))

theorem size_nsvArrayM (l : Array ℕ) : (nsvArrayM l).ret.size = l.size := by
  simp [nsvArrayM]

theorem getElem_nsvArrayM (l : Array ℕ) {i : ℕ} (hi : i < l.size) :
    (nsvArrayM l).ret[i]'(by rw [size_nsvArrayM]; exact hi) = nsv l.toList i := by
  simp only [nsvArrayM, TimeM.ret_bind, TimeM.ret_pure, Array.getElem_ofFn]
  have hri : l.size - 1 - i < l.reverse.size := by rw [Array.size_reverse]; omega
  have hri' : l.size - 1 - i < l.size := by omega
  have hsz : (psvArrayM l.reverse).ret.size = l.reverse.size := size_psvArrayM l.reverse
  have hgd : (psvArrayM l.reverse).ret.getD (l.size - 1 - i) (-1) =
      (psvArrayM l.reverse).ret[l.size - 1 - i]'(by rw [hsz]; exact hri) := by
    simp [Array.getD, hsz, hri']
  rw [hgd, getElem_psvArrayM l.reverse hri, Array.toList_reverse,
    nsv_eq_sub_psv_reverse l.toList (by simpa using hi)]
  simp only [Array.length_toList]

theorem time_nsvArrayM_le (l : Array ℕ) : (nsvArrayM l).time.time ≤ 6 * l.size + 3 := by
  simp only [nsvArrayM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time, time_tickCost,
    ResourceCost.zero_time]
  have h := time_psvArrayM_le l.reverse
  rw [Array.size_reverse] at h
  omega

theorem words_nsvArrayM (l : Array ℕ) : (nsvArrayM l).time.words = 4 * l.size + 3 := by
  simp only [nsvArrayM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words, time_tickCost,
    words_psvArrayM, ResourceCost.zero_words, Array.size_reverse]
  omega

end Papers.arxiv_2506_08225
