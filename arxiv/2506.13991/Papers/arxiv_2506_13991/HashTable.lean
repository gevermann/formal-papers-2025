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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Depth Cache Table and "Don't Know" Probability Analysis

This module formalizes Sections 5.2 and 5.3 of Krapivensky (`arXiv:2506.13991`,
`main.tex:1028-1116`):

* **Section 5.2** (`CacheLookupResult`, `CacheTable`, `bucketCount`, `moveFrontThenReverse`,
  `CacheTable.resize`): a separate-chaining cache table mapping key prefixes to pre-leaf handles
  with front-insertion, bounded-depth `J`-element lookup (`exists_` / `absent` / `dunno`),
  largest-power-of-two bucket sizing (`bucketCount (2 ^ 16 - 2) = 2 ^ 15`), and
  relative-order-preserving growth via move-to-front followed by chain reversal.
* **Section 5.3** (`bucketSizeProb`, `hitProb`, `pPlus`, `pMinus`, `pPlusKey`): exact binomial
  bucket-size probabilities grounded in simple uniform hashing (`Fin n → Fin b`) and bridged to
  Mathlib's `ProbabilityTheory.binomial`, exact hit probabilities grounded in uniformly random
  chain permutations (`Equiv.Perm (Fin k)`), the paper's `p_+` and `p_-` formulas, the fixed-key
  size-biased probability `p_+^{key}`, and rigorous rational brackets for
  `n = 9210, b = 2^15, J ∈ {5, 6}` confirming `p_+ ≈ 3.76 × 10⁻⁷`, refuting the reported
  `p_- ≈ 2.14 × 10⁻⁸` (showing `p_-(J = 5) ∈ (5.37 × 10⁻⁷, 5.38 × 10⁻⁷)` while `2.14 × 10⁻⁸`
  is `p_-(J = 6)`), and separating `p_+` from `p_+^{key} ∈ (1.99 × 10⁻⁶, 2.00 × 10⁻⁶)`.
-/

namespace Papers.arxiv_2506_13991

public section

/-! ### Section 5.2: Bounded-depth separate-chaining cache table -/

/-- Three-valued lookup outcome of the `glass` bounded-depth cache table (`main.tex:1036-1039`):
- `exists_ v`: key found within the first `J` elements of its chain, returning pre-leaf handle `v`;
- `absent`: chain length is at most `J` and key does not appear ("doesn't exist");
- `dunno`: key not found in the first `J` elements and chain length exceeds `J` ("don't know"). -/
inductive CacheLookupResult (β : Type*) where
  | exists_ (v : β) : CacheLookupResult β
  | absent : CacheLookupResult β
  | dunno : CacheLookupResult β
  deriving DecidableEq, Repr

/-- Separate-chaining cache table with `b` buckets, front insertion, unique keys per chain, and
exact bucket placement (`main.tex:1030-1052`). -/
structure CacheTable (α β : Type*) (b : ℕ) where
  /-- Hash function assigning each key prefix to one of `b` buckets. -/
  hash : α → Fin b
  /-- Chain stored in each bucket, ordered from most recently inserted to oldest. -/
  buckets : Fin b → List (α × β)
  /-- Every entry in bucket `i` hashes to `i`. -/
  bucket_correct : ∀ (i : Fin b) (p : α × β), p ∈ buckets i → hash p.1 = i
  /-- Keys within each bucket chain are duplicate-free. -/
  keys_nodup : ∀ i : Fin b, ((buckets i).map Prod.fst).Nodup

namespace CacheTable

section BasicOps

variable {α β : Type*} [DecidableEq α]

/-- Exact lookup in a single bucket chain (unbounded scan). -/
@[expose] def chainLookup (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k' = k then some v else chainLookup k rest

private theorem chainLookup_eq_some_iff {k : α} {v : β} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup →
      (chainLookup k xs = some v ↔ (k, v) ∈ xs)
  | [], _ => by simp [chainLookup]
  | (k', v') :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_rest⟩
    simp only [chainLookup]
    split_ifs with hkk
    · subst k'
      constructor
      · intro h
        injection h with hv
        subst hv
        simp
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · injection heq with _ hv
          rw [hv]
        · exact False.elim (hnotmem (List.mem_map.mpr ⟨(k, v), htail, rfl⟩))
    · rw [chainLookup_eq_some_iff hnd_rest]
      constructor
      · intro h
        exact List.mem_cons_of_mem _ h
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · injection heq with hk _
          exact False.elim (hkk hk.symm)
        · exact htail

private theorem chainLookup_eq_none_iff {k : α} :
    ∀ {xs : List (α × β)}, chainLookup k xs = none ↔ ∀ v, (k, v) ∉ xs
  | [] => by simp [chainLookup]
  | (k', v') :: rest => by
    simp only [chainLookup]
    split_ifs with hkk
    · subst k'
      simp only [false_iff, not_forall, Classical.not_not]
      exact ⟨v', List.mem_cons_self⟩
    · rw [chainLookup_eq_none_iff]
      constructor
      · intro h v hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · injection heq with hk _
          exact hkk hk.symm
        · exact h v htail
      · intro h v htail
        exact h v (List.mem_cons_of_mem _ htail)

private theorem chainLookup_take_eq_some_imp {k : α} {v : β} {J : ℕ} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) (h : chainLookup k (xs.take J) = some v) :
    chainLookup k xs = some v := by
  have hnd_take : ((xs.take J).map Prod.fst).Nodup :=
    hnd.sublist ((List.take_sublist J xs).map Prod.fst)
  rw [chainLookup_eq_some_iff hnd]
  exact (List.take_sublist J xs).subset ((chainLookup_eq_some_iff hnd_take).mp h)

/-- Empty cache table with `b` buckets and hash function `hash`. -/
def empty {b : ℕ} (hash : α → Fin b) : CacheTable α β b where
  hash := hash
  buckets := fun _ ↦ []
  bucket_correct := fun _ _ h ↦ by cases h
  keys_nodup := fun _ ↦ List.nodup_nil

/-- Exact (unbounded) lookup of key `k` in `ht`. -/
def exactLookup {b : ℕ} (ht : CacheTable α β b) (k : α) : Option β :=
  chainLookup k (ht.buckets (ht.hash k))

/-- Front-insertion of `(k, v)` into `ht` (`main.tex:1035`), removing any prior entry for `k` so
bucket chains remain duplicate-free. -/
def insertFront {b : ℕ} (ht : CacheTable α β b) (k : α) (v : β) : CacheTable α β b where
  hash := ht.hash
  buckets := fun i ↦
    if i = ht.hash k then (k, v) :: (ht.buckets i).filter (fun p ↦ p.1 ≠ k) else ht.buckets i
  bucket_correct := fun i p hp ↦ by
    split_ifs at hp with hi
    · rcases List.mem_cons.mp hp with heq | htail
      · subst heq
        exact hi.symm
      · exact ht.bucket_correct i p (List.mem_filter.mp htail).1
    · exact ht.bucket_correct i p hp
  keys_nodup := fun i ↦ by
    split_ifs with hi
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, hqk⟩
        have hne : q.1 ≠ k := of_decide_eq_true (List.mem_filter.mp hq).2
        exact hne hqk
      · exact (ht.keys_nodup i).sublist ((List.filter_sublist).map Prod.fst)
    · exact ht.keys_nodup i

/-- Removal of key `k` from `ht`, preserving the relative order of all remaining elements in its
chain (`main.tex:1034`). -/
def erase {b : ℕ} (ht : CacheTable α β b) (k : α) : CacheTable α β b where
  hash := ht.hash
  buckets := fun i ↦
    if i = ht.hash k then (ht.buckets i).filter (fun p ↦ p.1 ≠ k) else ht.buckets i
  bucket_correct := fun i p hp ↦ by
    split_ifs at hp with hi
    · exact ht.bucket_correct i p (List.mem_filter.mp hp).1
    · exact ht.bucket_correct i p hp
  keys_nodup := fun i ↦ by
    split_ifs with hi
    · exact (ht.keys_nodup i).sublist ((List.filter_sublist).map Prod.fst)
    · exact ht.keys_nodup i

/-- Bounded-depth lookup inspecting at most the first `J` elements of `ht.buckets (ht.hash k)`
(`main.tex:1036-1040`). -/
def boundedLookup {b : ℕ} (ht : CacheTable α β b) (J : ℕ) (k : α) : CacheLookupResult β :=
  let chain := ht.buckets (ht.hash k)
  match chainLookup k (chain.take J) with
  | some v => .exists_ v
  | none => if chain.length ≤ J then .absent else .dunno

/-- When `k` is not currently present, `insertFront` literally prepends `(k, v)` to the beginning
of bucket `ht.hash k` (`main.tex:1035`). -/
theorem insertFront_fresh {b : ℕ} (ht : CacheTable α β b) {k : α} (v : β)
    (habs : ht.exactLookup k = none) :
    (ht.insertFront k v).buckets (ht.hash k) = (k, v) :: ht.buckets (ht.hash k) := by
  change (if ht.hash k = ht.hash k then (k, v) :: (ht.buckets (ht.hash k)).filter (fun p ↦ p.1 ≠ k)
    else ht.buckets (ht.hash k)) = (k, v) :: ht.buckets (ht.hash k)
  simp only [↓reduceIte]
  congr 1
  rw [List.filter_eq_self]
  intro p hp
  simp only [ne_eq, decide_eq_true_eq]
  intro hpk
  have hnone := chainLookup_eq_none_iff.mp habs p.2
  have hp_eq : (k, p.2) = p := Prod.ext hpk.symm rfl
  rw [hp_eq] at hnone
  exact hnone hp

/-- Exact lookup specification of `insertFront`. -/
theorem exactLookup_insertFront {b : ℕ} (ht : CacheTable α β b) (k k' : α) (v : β) :
    (ht.insertFront k v).exactLookup k' = if k' = k then some v else ht.exactLookup k' := by
  unfold exactLookup insertFront
  dsimp only
  by_cases hkk : k' = k
  · subst k'
    simp [chainLookup]
  · simp only [hkk, ↓reduceIte]
    by_cases hhash : ht.hash k' = ht.hash k
    · simp only [hhash, ↓reduceIte, chainLookup, Ne.symm hkk]
      have hnd_filt :
          (((ht.buckets (ht.hash k)).filter (fun p ↦ p.1 ≠ k)).map Prod.fst).Nodup :=
        (ht.keys_nodup (ht.hash k)).sublist (List.filter_sublist.map Prod.fst)
      rw [← hhash] at hnd_filt ⊢
      cases h : chainLookup k' (ht.buckets (ht.hash k')) with
      | none =>
        rw [chainLookup_eq_none_iff] at h ⊢
        intro w hw
        exact h w (List.mem_filter.mp hw).1
      | some w =>
        rw [chainLookup_eq_some_iff hnd_filt]
        rw [chainLookup_eq_some_iff (ht.keys_nodup (ht.hash k'))] at h
        exact List.mem_filter.mpr ⟨h, decide_eq_true hkk⟩
    · simp [hhash]

/-- Exact lookup specification of `erase`. -/
theorem exactLookup_erase {b : ℕ} (ht : CacheTable α β b) (k k' : α) :
    (ht.erase k).exactLookup k' = if k' = k then none else ht.exactLookup k' := by
  unfold exactLookup erase
  dsimp only
  by_cases hkk : k' = k
  · subst k'
    simp only [↓reduceIte]
    rw [chainLookup_eq_none_iff]
    intro w hw
    have hne : k ≠ k := of_decide_eq_true (List.mem_filter.mp hw).2
    exact hne rfl
  · simp only [hkk, ↓reduceIte]
    by_cases hhash : ht.hash k' = ht.hash k
    · simp only [hhash, ↓reduceIte]
      have hnd_filt :
          (((ht.buckets (ht.hash k)).filter (fun p ↦ p.1 ≠ k)).map Prod.fst).Nodup :=
        (ht.keys_nodup (ht.hash k)).sublist (List.filter_sublist.map Prod.fst)
      rw [← hhash] at hnd_filt ⊢
      cases h : chainLookup k' (ht.buckets (ht.hash k')) with
      | none =>
        rw [chainLookup_eq_none_iff] at h ⊢
        intro w hw
        exact h w (List.mem_filter.mp hw).1
      | some w =>
        rw [chainLookup_eq_some_iff hnd_filt]
        rw [chainLookup_eq_some_iff (ht.keys_nodup (ht.hash k'))] at h
        exact List.mem_filter.mpr ⟨h, decide_eq_true hkk⟩
    · simp [hhash]

/-- Soundness of `.exists_`: whenever `boundedLookup` returns `.exists_ v`, `k` maps to `v` in
the cache table (`main.tex:1037`). -/
theorem boundedLookup_eq_exists_imp {b : ℕ} (ht : CacheTable α β b) {J : ℕ} {k : α} {v : β}
    (h : ht.boundedLookup J k = .exists_ v) : ht.exactLookup k = some v := by
  unfold boundedLookup at h
  dsimp only at h
  cases htake : chainLookup k ((ht.buckets (ht.hash k)).take J) with
  | none =>
    rw [htake] at h
    split_ifs at h
  | some w =>
    rw [htake] at h
    injection h with hw
    subst hw
    exact chainLookup_take_eq_some_imp (ht.keys_nodup (ht.hash k)) htake

/-- Soundness of `.absent` (zero false negatives): whenever `boundedLookup` returns `.absent`,
`k` is absent from the entire cache table (`main.tex:1038`). -/
theorem boundedLookup_eq_absent_imp {b : ℕ} (ht : CacheTable α β b) {J : ℕ} {k : α}
    (h : ht.boundedLookup J k = .absent) : ht.exactLookup k = none := by
  unfold boundedLookup at h
  dsimp only at h
  cases htake : chainLookup k ((ht.buckets (ht.hash k)).take J) with
  | some w =>
    rw [htake] at h
    cases h
  | none =>
    rw [htake] at h
    split_ifs at h with hlen
    unfold exactLookup
    rw [List.take_of_length_le hlen] at htake
    exact htake

/-- Characterization of `.dunno`: `boundedLookup` returns `.dunno` only when the bucket chain has
strictly more than `J` elements (`main.tex:1039`). -/
theorem boundedLookup_eq_dunno_imp {b : ℕ} (ht : CacheTable α β b) {J : ℕ} {k : α}
    (h : ht.boundedLookup J k = .dunno) : J < (ht.buckets (ht.hash k)).length := by
  unfold boundedLookup at h
  dsimp only at h
  cases htake : chainLookup k ((ht.buckets (ht.hash k)).take J) with
  | some w =>
    rw [htake] at h
    cases h
  | none =>
    rw [htake] at h
    split_ifs at h with hlen
    omega

/-- Exactness when the bucket chain length is at most `J`: `boundedLookup` never returns `.dunno`
and agrees identically with `exactLookup`. -/
theorem boundedLookup_of_length_le {b : ℕ} (ht : CacheTable α β b) {J : ℕ} {k : α}
    (hlen : (ht.buckets (ht.hash k)).length ≤ J) :
    ht.boundedLookup J k =
      match ht.exactLookup k with
      | some v => .exists_ v
      | none => .absent := by
  unfold boundedLookup exactLookup
  dsimp only
  rw [List.take_of_length_le hlen]
  cases chainLookup k (ht.buckets (ht.hash k)) with
  | some v => rfl
  | none => simp [hlen]

/-- For `J ≥ 1`, inserting `(k, v)` at the front makes `boundedLookup` immediately return
`.exists_ v` on the very first inspected chain node (`main.tex:1035, 1046`). -/
theorem boundedLookup_insertFront_self {b : ℕ} (ht : CacheTable α β b) {J : ℕ} (hJ : 1 ≤ J)
    (k : α) (v : β) :
    (ht.insertFront k v).boundedLookup J k = .exists_ v := by
  unfold boundedLookup insertFront
  dsimp only
  simp only [↓reduceIte]
  obtain ⟨J', rfl⟩ := Nat.exists_eq_add_of_le' hJ
  simp [List.take_succ_cons, chainLookup]

end BasicOps

/-! #### Bucket array sizing (`main.tex:1051-1052, 1086`) -/

/-- Number of buckets in the hash table for trie capacity `cap`: the largest power of two not
exceeding `cap` (with `0` for `cap = 0`; `main.tex:1052`). -/
@[expose] def bucketCount (cap : ℕ) : ℕ :=
  if cap = 0 then 0 else 2 ^ Nat.log 2 cap

/-- For any positive capacity `cap`, `bucketCount cap` is a power of two, does not exceed `cap`,
and is the largest such power of two (`main.tex:1052`). -/
theorem bucketCount_is_largest_pow2 {cap : ℕ} (hcap : 0 < cap) :
    (∃ e : ℕ, bucketCount cap = 2 ^ e) ∧
    bucketCount cap ≤ cap ∧
    ∀ e : ℕ, 2 ^ e ≤ cap → 2 ^ e ≤ bucketCount cap := by
  have hne : cap ≠ 0 := Nat.ne_of_gt hcap
  simp only [bucketCount, hne, ↓reduceIte]
  refine ⟨⟨Nat.log 2 cap, rfl⟩, Nat.pow_log_le_self 2 hne, fun e he ↦ ?_⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2) he)

/-- Verification of `main.tex:1086`: for maximal 16-bit trie capacity `2^16 - 2 = 65534`, the
hash table has `b = 2^15 = 32768` buckets. -/
theorem bucketCount_max16bit : bucketCount (2 ^ 16 - 2) = 2 ^ 15 := by
  have hlog : Nat.log 2 65534 = 15 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)]
    omega
  rw [show (2 ^ 16 - 2 : ℕ) = 65534 by decide]
  simp [bucketCount, hlog]

/-! #### Relative-order-preserving resize (`main.tex:1041-1046`) -/

/-- Move-to-front-then-reverse bucket transfer (`main.tex:1044-1045`): scans an old chain from front
to back, prepending each element satisfying `P` onto an accumulator, then reverses the result. -/
def moveFrontThenReverse {γ : Type*} (P : γ → Bool) (xs : List γ) : List γ :=
  (xs.foldl (fun acc x ↦ if P x then x :: acc else acc) []).reverse

private theorem foldl_push_reverse_aux {γ : Type*} (P : γ → Bool) :
    ∀ (xs acc : List γ),
      (xs.foldl (fun a x ↦ if P x then x :: a else a) acc).reverse =
        acc.reverse ++ xs.filter P
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    cases hP : P x with
    | false =>
      simpa using foldl_push_reverse_aux P xs acc
    | true =>
      simpa [List.append_assoc] using foldl_push_reverse_aux P xs (x :: acc)

/-- Core resize identity (`main.tex:1041-1045`): moving selected elements from an old chain onto
the front of a new chain and reversing the new chain equals `List.filter`, hence preserves the
exact relative order of all transferred elements. -/
theorem moveFrontThenReverse_eq_filter {γ : Type*} (P : γ → Bool) (xs : List γ) :
    moveFrontThenReverse P xs = xs.filter P := by
  simpa [moveFrontThenReverse] using foldl_push_reverse_aux P xs []

/-- Growing the cache table from `b` to `b'` buckets along a refining hash `hash'` (where each
new bucket `j` draws from parent bucket `parent j`, as in power-of-two growth) via the paper's
move-to-front followed by reversal (`main.tex:1041-1045`). -/
def resize {α β : Type*} {b b' : ℕ} (ht : CacheTable α β b) (hash' : α → Fin b')
    (parent : Fin b' → Fin b) : CacheTable α β b' where
  hash := hash'
  buckets := fun j ↦ moveFrontThenReverse (fun p ↦ decide (hash' p.1 = j)) (ht.buckets (parent j))
  bucket_correct := fun j p hp ↦ by
    rw [moveFrontThenReverse_eq_filter, List.mem_filter] at hp
    exact of_decide_eq_true hp.2
  keys_nodup := fun j ↦ by
    rw [moveFrontThenReverse_eq_filter]
    exact (ht.keys_nodup (parent j)).sublist (List.filter_sublist.map Prod.fst)

/-- Each new chain produced by `resize` is a `List.Sublist` of its parent old chain, proving that
relative order of elements previously in the same chain is strictly preserved
(`main.tex:1041-1045`). -/
theorem resize_preserves_relative_order {α β : Type*} {b b' : ℕ} (ht : CacheTable α β b)
    (hash' : α → Fin b') (parent : Fin b' → Fin b) (j : Fin b') :
    ((ht.resize hash' parent).buckets j).Sublist (ht.buckets (parent j)) := by
  change (moveFrontThenReverse _ (ht.buckets (parent j))).Sublist _
  rw [moveFrontThenReverse_eq_filter]
  exact List.filter_sublist

/-- Whenever `parent (hash' k) = ht.hash k` for all `k` (hash refinement), `resize` preserves
exact key-value lookup for every key `k`. -/
theorem resize_exactLookup {α β : Type*} [DecidableEq α] {b b' : ℕ} (ht : CacheTable α β b)
    (hash' : α → Fin b') (parent : Fin b' → Fin b)
    (hrefine : ∀ k : α, parent (hash' k) = ht.hash k) (k : α) :
    (ht.resize hash' parent).exactLookup k = ht.exactLookup k := by
  have hnd' := (ht.resize hash' parent).keys_nodup (hash' k)
  have hnd := ht.keys_nodup (ht.hash k)
  cases h : ht.exactLookup k with
  | none =>
    rw [exactLookup, chainLookup_eq_none_iff] at h
    change chainLookup k ((ht.resize hash' parent).buckets (hash' k)) = none
    rw [chainLookup_eq_none_iff]
    intro v hv
    change (k, v) ∈ moveFrontThenReverse _ (ht.buckets (parent (hash' k))) at hv
    rw [moveFrontThenReverse_eq_filter, hrefine k, List.mem_filter] at hv
    exact h v hv.1
  | some v =>
    rw [exactLookup, chainLookup_eq_some_iff hnd] at h
    change chainLookup k ((ht.resize hash' parent).buckets (hash' k)) = some v
    rw [chainLookup_eq_some_iff hnd']
    change (k, v) ∈ moveFrontThenReverse _ (ht.buckets (parent (hash' k)))
    rw [moveFrontThenReverse_eq_filter, hrefine k, List.mem_filter]
    exact ⟨h, decide_eq_true rfl⟩

/-- Power-of-two bucket doubling satisfies the hash refinement hypothesis: reducing modulo
`2 ^ (m + r)` and then modulo `2 ^ m` equals reducing directly modulo `2 ^ m`. -/
private theorem mod_pow2_refines (m r x : ℕ) : (x % 2 ^ (m + r)) % 2 ^ m = x % 2 ^ m := by
  exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_add_right m r))

/-- Non-degenerate witness on a 2-bucket cache table (`J = 2`) with colliding keys `0, 2, 4` and
key `1`: verifies `.exists_`, `.absent`, `.dunno`, and power-of-two doubling to 4 buckets
preserving exact relative order `[(4, 40), (0, 10)]` inside bucket `0`. -/
theorem cacheTable_resize_and_lookup_witness :
    ∃ ht : CacheTable ℕ ℕ 2,
      ht.boundedLookup 2 4 = .exists_ 40 ∧
      ht.boundedLookup 2 3 = .absent ∧
      ht.boundedLookup 2 0 = .dunno ∧
      ∃ ht' : CacheTable ℕ ℕ 4,
        ht'.buckets ⟨0, by decide⟩ = [(4, 40), (0, 10)] ∧
        ht'.boundedLookup 2 0 = .exists_ 10 := by
  let h2 : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by decide)⟩
  let h4 : ℕ → Fin 4 := fun k ↦ ⟨k % 4, Nat.mod_lt k (by decide)⟩
  let parent : Fin 4 → Fin 2 := fun j ↦ ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
  let ht0 : CacheTable ℕ ℕ 2 := CacheTable.empty h2
  let ht1 := ht0.insertFront 0 10
  let ht2 := ht1.insertFront 2 20
  let ht3 := ht2.insertFront 4 40
  let ht := ht3.insertFront 1 11
  let ht' := ht.resize h4 parent
  refine ⟨ht, ?_, ?_, ?_, ht', ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

end CacheTable

/-! ### Section 5.3: Probability of the hash table's "don't know" answer -/

/-- Probability `p(k)` that a fixed bucket in a hash table with `n` keys and `b` buckets has size
`k` under simple uniform hashing (`main.tex:1061`). -/
noncomputable def bucketSizeProb (n b k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 / (b : ℝ)) ^ k * (((b : ℝ) - 1) / (b : ℝ)) ^ (n - k)

/-- `bucketSizeProb n b k` is always non-negative for `b ≥ 1`. -/
theorem bucketSizeProb_nonneg (n : ℕ) {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    0 ≤ bucketSizeProb n b k := by
  unfold bucketSizeProb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsub : 0 ≤ (b : ℝ) - 1 := by linarith
  positivity

/-- Exact bridge from `bucketSizeProb` to Mathlib's `ProbabilityTheory.binomial`
(`main.tex:1061`). -/
theorem bucketSizeProb_eq_binomial (n : ℕ) {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    let p : unitInterval :=
      ⟨(b : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hb)⟩
    (ProbabilityTheory.binomial n p).real {k} = bucketSizeProb n b k := by
  intro p
  rw [ProbabilityTheory.binomial_real_singleton]
  unfold bucketSizeProb
  have hbne : (b : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) = 1 / (b : ℝ) := by simp [p]
  have hp2 : 1 - (p : ℝ) = ((b : ℝ) - 1) / (b : ℝ) := by
    rw [hp1]
    field_simp
  rw [hp2, hp1]

/-- Normalization of the binomial bucket-size distribution: `∑_{k=0}^n p(k) = 1`. -/
theorem sum_bucketSizeProb_eq_one (n : ℕ) {b : ℕ} (hb : 0 < b) :
    ∑ k ∈ Finset.range (n + 1), bucketSizeProb n b k = 1 := by
  have hbne : (b : ℝ) ≠ 0 := by positivity
  have hbin := add_pow (1 / (b : ℝ)) (((b : ℝ) - 1) / (b : ℝ)) n
  have hsum : 1 / (b : ℝ) + ((b : ℝ) - 1) / (b : ℝ) = 1 := by
    field_simp
    ring
  rw [hsum, one_pow] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold bucketSizeProb
  ring

/-- Grounded simple uniform hashing theorem (`main.tex:1058-1062`): over all `b^n` hash functions
`h : Fin n → Fin b`, the fraction of functions placing exactly `k` keys into a fixed bucket `j`
equals `bucketSizeProb n b k`. -/
theorem card_hash_bucket_size_eq {n b k : ℕ} (hb : 0 < b) (j : Fin b) (hk : k ≤ n) :
    (((Finset.univ.filter (fun h : Fin n → Fin b ↦
        (Finset.univ.filter (fun i ↦ h i = j)).card = k)).card : ℝ) / (b : ℝ) ^ n) =
      bucketSizeProb n b k := by
  have hcard :
      (Finset.univ.filter (fun h : Fin n → Fin b ↦
        (Finset.univ.filter (fun i ↦ h i = j)).card = k)).card =
      n.choose k * (b - 1) ^ (n - k) := by
    have hpart :
        Finset.univ.filter (fun h : Fin n → Fin b ↦
          (Finset.univ.filter (fun i ↦ h i = j)).card = k) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion (fun S ↦
          Finset.univ.filter (fun h : Fin n → Fin b ↦
            Finset.univ.filter (fun i ↦ h i = j) = S)) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · intro hc
        exact ⟨Finset.univ.filter (fun i ↦ h i = j), ⟨Finset.subset_univ _, hc⟩, rfl⟩
      · rintro ⟨S, ⟨_, hSc⟩, rfl⟩
        exact hSc
    rw [hpart, Finset.card_biUnion]
    · have hfiber : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (fun h : Fin n → Fin b ↦
            Finset.univ.filter (fun i ↦ h i = j) = S)).card = (b - 1) ^ (n - k) := by
        intro S hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        let T := ({i : Fin n // i ∉ S} → {x : Fin b // x ≠ j})
        let e : {h : Fin n → Fin b // Finset.univ.filter (fun i ↦ h i = j) = S} ≃ T :=
          { toFun := fun ⟨h, hh⟩ ⟨i, hi⟩ ↦ ⟨h i, fun hij ↦ by
              have : i ∈ S := by
                rw [← hh]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
              exact hi this⟩
            invFun := fun f ↦
              ⟨fun i ↦ if hi : i ∈ S then j else (f ⟨i, hi⟩).val, by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hi : i ∈ S
                · simp [hi]
                · simp only [hi, ↓reduceDIte, iff_false]
                  exact (f ⟨i, hi⟩).property⟩
            left_inv := fun ⟨h, hh⟩ ↦ by
              apply Subtype.ext
              funext i
              dsimp only
              split_ifs with hi
              · rw [← hh] at hi
                exact (Finset.mem_filter.mp hi).2.symm
              · rfl
            right_inv := fun f ↦ by
              funext ⟨i, hi⟩
              simp [hi] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
        have hcod : Fintype.card {x : Fin b // x ≠ j} = b - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hdom : Fintype.card {i : Fin n // i ∉ S} = n - k := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
        rw [hcod, hdom]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hcard]
  unfold bucketSizeProb
  have hbne : (b : ℝ) ≠ 0 := by positivity
  have hsub_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb]
    norm_num
  push_cast [hsub_cast]
  have hpow : (b : ℝ) ^ n = (b : ℝ) ^ k * (b : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow, div_pow, div_pow, one_pow]
  field_simp

/-- Conditional hit probability `q(k)` that a uniformly positioned key in a chain of length `k`
lies among the first `J` inspected entries (`main.tex:1066-1069`). -/
noncomputable def hitProb (J k : ℕ) : ℝ :=
  if k ≤ J then 1 else (J : ℝ) / (k : ℝ)

/-- Grounded permutation theorem for `q(k)` (`main.tex:1064-1070`): over all `k!` permutations of
a chain of length `k ≥ 1`, the fraction placing a fixed element `i` among the first `J` positions
equals `hitProb J k`. -/
theorem card_perm_first_J_eq {k : ℕ} (hk : 0 < k) (J : ℕ) (i : Fin k) :
    (((Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ (σ i).val < J)).card : ℝ) /
      (Nat.factorial k : ℝ)) = hitProb J k := by
  have hfiber : ∀ r : Fin k,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r)).card =
      Nat.factorial (k - 1) := by
    intro r
    have heq_fib : ∀ r₁ r₂ : Fin k,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r₁)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r₂)).card := by
      intro r₁ r₂
      refine Finset.card_bij (fun σ _ ↦ Equiv.swap r₁ r₂ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · intro σ₁ _ σ₂ _ heq
        exact mul_left_cancel heq
      · intro τ hτ
        refine ⟨Equiv.swap r₁ r₂ * τ, ?_, by simp [← mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
    have hsum :
        ∑ r' : Fin k, (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r')).card =
        Nat.factorial k := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.univ.biUnion (fun r' : Fin k ↦
            Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r'))) = Finset.univ := by
          ext σ
          simp
        rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hab (h1.2.symm.trans h2.2)
    have hconst :
        ∑ r' : Fin k, (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r')).card =
        k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r)).card := by
      rw [Finset.sum_congr rfl (fun r' _ ↦ heq_fib r' r), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hfact : Nat.factorial k = k * Nat.factorial (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      simp [Nat.factorial_succ]
    exact Nat.mul_left_cancel hk (hconst.symm.trans (hsum.trans hfact))
  have hpart :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ (σ i).val < J) =
      (Finset.univ.filter (fun r : Fin k ↦ r.val < J)).biUnion
        (fun r ↦ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ σ i = r)) := by
    ext σ
    simp
  have hcard :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ (σ i).val < J)).card =
      min J k * Nat.factorial (k - 1) := by
    rw [hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun r _ ↦ hfiber r), Finset.sum_const, smul_eq_mul]
      congr 1
      have hmin : (Finset.univ.filter (fun r : Fin k ↦ r.val < J)).card = min J k := by
        have hbij :
            (Finset.univ.filter (fun r : Fin k ↦ r.val < J)).card =
            (Finset.range (min J k)).card := by
          refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            rw [Finset.mem_range]
            exact lt_min hr.2 r.isLt
          · intro r₁ _ r₂ _ h
            exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, lt_of_lt_of_le hm (min_le_right J k)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hm (min_le_left J k)⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact hmin
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hab (h1.2.symm.trans h2.2)
  rw [hcard]
  have hfact : Nat.factorial k = k * Nat.factorial (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [Nat.factorial_succ]
  have hfact_pos : (Nat.factorial (k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k - 1)
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [hfact]
  unfold hitProb
  split_ifs with hle
  · rw [min_eq_right hle]
    push_cast
    field_simp
  · rw [min_eq_left (le_of_not_ge hle)]
    push_cast
    field_simp

/-- Paper's formula `p_+` for the probability of a `"don't know"` answer conditioned on the bucket
being non-empty (`main.tex:1074`):
`p_+ = 1 - (∑_{k=1}^n p(k) q(k)) / (1 - p(0))`. -/
noncomputable def pPlus (n b J : ℕ) : ℝ :=
  1 - (∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k * hitProb J k) / (1 - bucketSizeProb n b 0)

/-- Paper's formula `p_-` for the probability of a `"don't know"` answer for an absent key
(`main.tex:1081`): `p_- = ∑_{k=J+1}^n p(k)`. -/
noncomputable def pMinus (n b J : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (J + 1) n, bucketSizeProb n b k

/-- Exact fixed-key `"don't know"` probability `p_+^{key}` under simple uniform hashing: a fixed
present key shares its bucket with `m ~ Binomial(n - 1, 1/b)` other keys, so its total chain length
is `m + 1` and its miss probability is `1 - q(m + 1)`. -/
noncomputable def pPlusKey (n b J : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc J (n - 1), bucketSizeProb (n - 1) b m * ((m + 1 - J : ℝ) / (m + 1 : ℝ))

/-- Simplified tail form of `p_+`: `p_+ = (∑_{k=J+1}^n p(k) (k - J) / k) / (1 - p(0))`. -/
theorem pPlus_eq_tail {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (J : ℕ) :
    pPlus n b J =
      (∑ k ∈ Finset.Icc (J + 1) n, bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ))) /
        (1 - bucketSizeProb n b 0) := by
  have hsum1 : ∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k = 1 - bucketSizeProb n b 0 := by
    have htot := sum_bucketSizeProb_eq_one n hb
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at htot
    linarith
  have hp0_lt : bucketSizeProb n b 0 < 1 := by
    unfold bucketSizeProb
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hfrac_lt : ((b : ℝ) - 1) / (b : ℝ) < 1 := by
      rw [div_lt_one hbpos]
      linarith
    have hfrac_nn : 0 ≤ ((b : ℝ) - 1) / (b : ℝ) := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      positivity
    simpa using pow_lt_one₀ hfrac_nn hfrac_lt (Nat.ne_of_gt hn)
  have hden : 1 - bucketSizeProb n b 0 ≠ 0 := by linarith
  unfold pPlus
  rw [show (1 : ℝ) - (∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k * hitProb J k) /
      (1 - bucketSizeProb n b 0) =
      ((1 - bucketSizeProb n b 0) -
        ∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k * hitProb J k) /
      (1 - bucketSizeProb n b 0) by field_simp]
  congr 1
  rw [← hsum1, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      bucketSizeProb n b k - bucketSizeProb n b k * hitProb J k =
      if J + 1 ≤ k then bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ)) else 0 := by
    intro k hk
    have hkpos : (k : ℝ) ≠ 0 := by
      have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    unfold hitProb
    split_ifs with h1 h2 h2
    · omega
    · ring
    · field_simp
    · omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Size-biased identity for the fixed-key `"don't know"` probability:
`p_+^{key}(n, b, J) = (b / n) * ∑_{k=J+1}^n p(k) * (k - J)`. -/
theorem pPlusKey_eq_sizeBiased {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (J : ℕ) :
    pPlusKey n b J =
      ((b : ℝ) / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (J + 1) n, bucketSizeProb n b k * ((k : ℝ) - (J : ℝ)) := by
  unfold pPlusKey
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    unfold bucketSizeProb
    have hch : (m + 1) * n.choose (m + 1) = n * (n - 1).choose m := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) m
      rw [Nat.sub_add_cancel hn] at h1
      linarith
    have hchR : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) =
        (n : ℝ) * ((n - 1).choose m : ℝ) := by
      exact_mod_cast hch
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hsub : n - 1 - m = n - (m + 1) := by omega
    rw [hsub]
    have hbne : (b : ℝ) ≠ 0 := by positivity
    have hnne : (n : ℝ) ≠ 0 := by positivity
    have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ (1 / (b : ℝ)) m]
    have hchoose : ((n - 1).choose m : ℝ) =
        (((m : ℝ) + 1) * (n.choose (m + 1) : ℝ)) / (n : ℝ) := by
      rw [← hm1, hchR]
      field_simp
    rw [hchoose]
    push_cast
    field_simp

/-- Basic properties of `p_-`: non-negativity, upper bound `≤ 1`, and monotonicity in `J`. -/
theorem pMinus_bounds_and_antitone (n : ℕ) {b : ℕ} (hb : 1 ≤ b) (J : ℕ) :
    0 ≤ pMinus n b J ∧ pMinus n b J ≤ 1 ∧ pMinus n b (J + 1) ≤ pMinus n b J := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun k _ ↦ bucketSizeProb_nonneg n hb k
  · calc pMinus n b J
        ≤ ∑ k ∈ Finset.range (n + 1), bucketSizeProb n b k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun k _ _ ↦ bucketSizeProb_nonneg n hb k)
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
      _ = 1 := sum_bucketSizeProb_eq_one n (by omega)
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun k _ _ ↦ bucketSizeProb_nonneg n hb k)
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega

/-- Basic properties of `p_+`: non-negativity, upper bound `≤ 1`, and monotonicity in `J`. -/
theorem pPlus_bounds_and_antitone {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (J : ℕ) :
    0 ≤ pPlus n b J ∧ pPlus n b J ≤ 1 ∧ pPlus n b (J + 1) ≤ pPlus n b J := by
  have hb1 : 1 ≤ b := by omega
  have hp0_lt : bucketSizeProb n b 0 < 1 := by
    unfold bucketSizeProb
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hfrac_lt : ((b : ℝ) - 1) / (b : ℝ) < 1 := by
      rw [div_lt_one hbpos]
      linarith
    have hfrac_nn : 0 ≤ ((b : ℝ) - 1) / (b : ℝ) := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      positivity
    simpa using pow_lt_one₀ hfrac_nn hfrac_lt (Nat.ne_of_gt hn)
  have hden_pos : 0 < 1 - bucketSizeProb n b 0 := by linarith
  have hsum1 : ∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k = 1 - bucketSizeProb n b 0 := by
    have htot := sum_bucketSizeProb_eq_one n hb
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at htot
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [pPlus_eq_tail hn hb J]
    refine div_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (le_of_lt hden_pos)
    have hle : (J : ℝ) ≤ (k : ℝ) := by
      have : J + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : J ≤ k)
    have hkpos : (0 : ℝ) ≤ (k : ℝ) := by positivity
    exact mul_nonneg (bucketSizeProb_nonneg n hb1 k) (div_nonneg (by linarith) hkpos)
  · rw [pPlus_eq_tail hn hb J, div_le_one hden_pos, ← hsum1]
    calc ∑ k ∈ Finset.Icc (J + 1) n, bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc (J + 1) n, bucketSizeProb n b k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkpos : (0 : ℝ) < (k : ℝ) := by
            have : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            positivity
          have hfrac : ((k : ℝ) - (J : ℝ)) / (k : ℝ) ≤ 1 := by
            rw [div_le_one hkpos]
            linarith [Nat.cast_nonneg (α := ℝ) J]
          calc bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ))
              ≤ bucketSizeProb n b k * 1 :=
                mul_le_mul_of_nonneg_left hfrac (bucketSizeProb_nonneg n hb1 k)
            _ = bucketSizeProb n b k := mul_one _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, bucketSizeProb n b k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun k _ _ ↦ bucketSizeProb_nonneg n hb1 k)
          intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
  · rw [pPlus_eq_tail hn hb (J + 1), pPlus_eq_tail hn hb J]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    calc ∑ k ∈ Finset.Icc (J + 2) n,
            bucketSizeProb n b k * (((k : ℝ) - ((J + 1 : ℕ) : ℝ)) / (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc (J + 2) n,
            bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (bucketSizeProb_nonneg n hb1 k)
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
          push_cast
          linarith
      _ ≤ ∑ k ∈ Finset.Icc (J + 1) n,
            bucketSizeProb n b k * (((k : ℝ) - (J : ℝ)) / (k : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ ↦ ?_)
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · have hle : (J : ℝ) ≤ (k : ℝ) := by
              have : J + 1 ≤ k := (Finset.mem_Icc.mp hk).1
              exact_mod_cast (by omega : J ≤ k)
            exact mul_nonneg (bucketSizeProb_nonneg n hb1 k)
              (div_nonneg (by linarith) (Nat.cast_nonneg k))

/-! #### Rigorous numerical evaluation for `n = 9210, b = 2^15` (`main.tex:1084-1115`) -/

private theorem sq_bracket {x a c a2 c2 : ℝ} (ha : 0 ≤ a) (hlo : a < x) (hhi : x < c)
    (h1 : a2 ≤ a * a) (h2 : c * c ≤ c2) : a2 < x ^ 2 ∧ x ^ 2 < c2 := by
  have hxpos : 0 < x := lt_of_le_of_lt ha hlo
  have hsq1 : a * a < x * x := mul_lt_mul'' hlo hlo ha ha
  have hsq2 : x * x < c * c := mul_lt_mul'' hhi hhi (le_of_lt hxpos) (le_of_lt hxpos)
  rw [sq]
  exact ⟨lt_of_le_of_lt h1 hsq1, lt_of_lt_of_le hsq2 h2⟩

private theorem mul_bracket {x y ax cx ay cy alo chi : ℝ}
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hx1 : ax < x) (hx2 : x < cx) (hy1 : ay < y) (hy2 : y < cy)
    (h1 : alo ≤ ax * ay) (h2 : cx * cy ≤ chi) : alo < x * y ∧ x * y < chi := by
  have hxpos : 0 < x := lt_of_le_of_lt hax hx1
  have hypos : 0 < y := lt_of_le_of_lt hay hy1
  exact ⟨lt_of_le_of_lt h1 (mul_lt_mul'' hx1 hy1 hax hay),
    lt_of_lt_of_le (mul_lt_mul'' hx2 hy2 (le_of_lt hxpos) (le_of_lt hypos)) h2⟩

/-- Rigorous bracket on `p(0) = (32767 / 32768)^9210` via binary exponentiation. -/
theorem p0_9210_bounds :
    (754965905 : ℝ) / 10 ^ 9 < bucketSizeProb 9210 (2 ^ 15) 0 ∧
    bucketSizeProb 9210 (2 ^ 15) 0 < (754979861 : ℝ) / 10 ^ 9 := by
  set x : ℝ := (32767 : ℝ) / 32768
  have hval : bucketSizeProb 9210 (2 ^ 15) 0 = x ^ 9210 := by
    unfold bucketSizeProb
    norm_num [x]
  rw [hval]
  have hp0 : (999969482 : ℝ) / 10 ^ 9 < x ∧ x < (999969483 : ℝ) / 10 ^ 9 := by
    constructor <;> dsimp only [x] <;> norm_num
  have hp1 : (999938964 : ℝ) / 10 ^ 9 < x ^ 2 ∧ x ^ 2 < (999938967 : ℝ) / 10 ^ 9 :=
    sq_bracket (by norm_num) hp0.1 hp0.2 (by norm_num) (by norm_num)
  have hp2 : (999877931 : ℝ) / 10 ^ 9 < x ^ 4 ∧ x ^ 4 < (999877938 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp1.1 hp1.2 (by norm_num) (by norm_num)
  have hp3 : (999755876 : ℝ) / 10 ^ 9 < x ^ 8 ∧ x ^ 8 < (999755891 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 8 = (x ^ 4) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp2.1 hp2.2 (by norm_num) (by norm_num)
  have hp4 : (999511811 : ℝ) / 10 ^ 9 < x ^ 16 ∧ x ^ 16 < (999511842 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 16 = (x ^ 8) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp3.1 hp3.2 (by norm_num) (by norm_num)
  have hp5 : (999023860 : ℝ) / 10 ^ 9 < x ^ 32 ∧ x ^ 32 < (999023923 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 32 = (x ^ 16) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp4.1 hp4.2 (by norm_num) (by norm_num)
  have hp6 : (998048672 : ℝ) / 10 ^ 9 < x ^ 64 ∧ x ^ 64 < (998048799 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 64 = (x ^ 32) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp5.1 hp5.2 (by norm_num) (by norm_num)
  have hp7 : (996101151 : ℝ) / 10 ^ 9 < x ^ 128 ∧ x ^ 128 < (996101406 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 128 = (x ^ 64) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp6.1 hp6.2 (by norm_num) (by norm_num)
  have hp8 : (992217503 : ℝ) / 10 ^ 9 < x ^ 256 ∧ x ^ 256 < (992218012 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 256 = (x ^ 128) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp7.1 hp7.2 (by norm_num) (by norm_num)
  have hp9 : (984495573 : ℝ) / 10 ^ 9 < x ^ 512 ∧ x ^ 512 < (984496584 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 512 = (x ^ 256) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp8.1 hp8.2 (by norm_num) (by norm_num)
  have hp10 : (969231533 : ℝ) / 10 ^ 9 < x ^ 1024 ∧ x ^ 1024 < (969233524 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 1024 = (x ^ 512) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp9.1 hp9.2 (by norm_num) (by norm_num)
  have hp11 : (939409764 : ℝ) / 10 ^ 9 < x ^ 2048 ∧ x ^ 2048 < (939413625 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 2048 = (x ^ 1024) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp10.1 hp10.2 (by norm_num) (by norm_num)
  have hp12 : (882490704 : ℝ) / 10 ^ 9 < x ^ 4096 ∧ x ^ 4096 < (882497959 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 4096 = (x ^ 2048) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp11.1 hp11.2 (by norm_num) (by norm_num)
  have hp13 : (778789842 : ℝ) / 10 ^ 9 < x ^ 8192 ∧ x ^ 8192 < (778802648 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 8192 = (x ^ 4096) ^ 2 by rw [← pow_mul]]
    exact sq_bracket (by norm_num) hp12.1 hp12.2 (by norm_num) (by norm_num)
  -- Assemble 9210 = 2 + 8 + 16 + 32 + 64 + 128 + 256 + 512 + 8192
  have ha1 : (999694854 : ℝ) / 10 ^ 9 < x ^ 10 ∧ x ^ 10 < (999694873 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 10 = x ^ 2 * x ^ 8 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) hp1.1 hp1.2 hp3.1 hp3.2
      (by norm_num) (by norm_num)
  have ha2 : (999206813 : ℝ) / 10 ^ 9 < x ^ 26 ∧ x ^ 26 < (999206864 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 26 = x ^ 10 * x ^ 16 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha1.1 ha1.2 hp4.1 hp4.2
      (by norm_num) (by norm_num)
  have ha3 : (998231447 : ℝ) / 10 ^ 9 < x ^ 58 ∧ x ^ 58 < (998231562 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 58 = x ^ 26 * x ^ 32 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha2.1 ha2.2 hp5.1 hp5.2
      (by norm_num) (by norm_num)
  have ha4 : (996283570 : ℝ) / 10 ^ 9 < x ^ 122 ∧ x ^ 122 < (996283812 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 122 = x ^ 58 * x ^ 64 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha3.1 ha3.2 hp6.1 hp6.2
      (by norm_num) (by norm_num)
  have ha5 : (992399210 : ℝ) / 10 ^ 9 < x ^ 250 ∧ x ^ 250 < (992399706 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 250 = x ^ 122 * x ^ 128 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha4.1 ha4.2 hp7.1 hp7.2
      (by norm_num) (by norm_num)
  have ha6 : (984675866 : ℝ) / 10 ^ 9 < x ^ 506 ∧ x ^ 506 < (984676864 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 506 = x ^ 250 * x ^ 256 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha5.1 ha5.2 hp8.1 hp8.2
      (by norm_num) (by norm_num)
  have ha7 : (969409030 : ℝ) / 10 ^ 9 < x ^ 1018 ∧ x ^ 1018 < (969411009 : ℝ) / 10 ^ 9 := by
    rw [show x ^ 1018 = x ^ 506 * x ^ 512 by rw [← pow_add]]
    exact mul_bracket (by norm_num) (by norm_num) ha6.1 ha6.2 hp9.1 hp9.2
      (by norm_num) (by norm_num)
  rw [show x ^ 9210 = x ^ 1018 * x ^ 8192 by rw [← pow_add]]
  exact mul_bracket (by norm_num) (by norm_num) ha7.1 ha7.2 hp13.1 hp13.2
    (by norm_num) (by norm_num)

private theorem bucketSizeProb_eq_ratio_mul_p0 {n b k : ℕ} (hb : 1 < b) (hk : k ≤ n) :
    bucketSizeProb n b k =
      ((n.choose k : ℝ) / ((b : ℝ) - 1) ^ k) * bucketSizeProb n b 0 := by
  unfold bucketSizeProb
  have hbne : (b : ℝ) ≠ 0 := by positivity
  have hbm1 : (b : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    linarith
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  have hpow : (((b : ℝ) - 1) / (b : ℝ)) ^ n =
      (((b : ℝ) - 1) / (b : ℝ)) ^ k * (((b : ℝ) - 1) / (b : ℝ)) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  simp only [div_pow, one_pow]
  field_simp

private theorem bucketSizeProb_succ_eq {n b k : ℕ} (hb : 1 < b) (hk : k < n) :
    bucketSizeProb n b (k + 1) =
      (((n - k : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((b : ℝ) - 1))) * bucketSizeProb n b k := by
  rw [bucketSizeProb_eq_ratio_mul_p0 hb (Nat.succ_le_of_lt hk),
    bucketSizeProb_eq_ratio_mul_p0 hb (le_of_lt hk)]
  have hbm1 : (b : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    linarith
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hch : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
    have := Nat.choose_succ_right_eq n k
    linarith
  have hchR : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
  rw [pow_succ ((b : ℝ) - 1) k]
  have hsub : (n.choose (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [← hchR]
    field_simp
  rw [hsub]
  field_simp

private theorem geometric_tail_le {f : ℕ → ℝ} {r : ℝ} {a m : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : 0 ≤ f a)
    (hstep : ∀ k, a ≤ k → k < a + m → f (k + 1) ≤ r * f k) :
    ∑ k ∈ Finset.Icc a (a + m), f k ≤ f a / (1 - r) := by
  have hpow : ∀ j, j ≤ m → f (a + j) ≤ r ^ j * f a := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have h1 := hstep (a + j) (Nat.le_add_right a j) (by omega)
      have h2 := ih (by omega)
      rw [show a + (j + 1) = (a + j) + 1 by omega, pow_succ']
      calc f ((a + j) + 1) ≤ r * f (a + j) := h1
        _ ≤ r * (r ^ j * f a) := mul_le_mul_of_nonneg_left h2 hr0
        _ = r * r ^ j * f a := by ring
  have hsum_eq : ∑ k ∈ Finset.Icc a (a + m), f k = ∑ j ∈ Finset.range (m + 1), f (a + j) := by
    refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Nat.add_sub_of_le hk.1]
  rw [hsum_eq]
  calc ∑ j ∈ Finset.range (m + 1), f (a + j)
      ≤ ∑ j ∈ Finset.range (m + 1), r ^ j * f a :=
        Finset.sum_le_sum fun j hj ↦ hpow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (m + 1), r ^ j) * f a := (Finset.sum_mul _ _ _).symm
    _ = ((1 - r ^ (m + 1)) / (1 - r)) * f a := by
        rw [geom_sum_eq (ne_of_lt hr1)]
        congr 1
        have hne1 : r - 1 ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ (1 / (1 - r)) * f a := by
        refine mul_le_mul_of_nonneg_right ?_ ha
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
        linarith
    _ = f a / (1 - r) := by ring

private theorem tail9_9210_le :
    ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k ≤
      (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 := by
  have h := geometric_tail_le (f := bucketSizeProb 9210 (2 ^ 15)) (r := (1 / 35 : ℝ))
    (a := 9) (m := 9201) (by norm_num) (by norm_num)
    (bucketSizeProb_nonneg 9210 (by decide) 9) ?_
  · calc ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k
        = ∑ k ∈ Finset.Icc 9 (9 + 9201), bucketSizeProb 9210 (2 ^ 15) k := rfl
      _ ≤ bucketSizeProb 9210 (2 ^ 15) 9 / (1 - 1 / 35) := h
      _ = (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 := by ring
  · intro k hk9 hkn
    rw [bucketSizeProb_succ_eq (by decide) (by omega)]
    refine mul_le_mul_of_nonneg_right ?_ (bucketSizeProb_nonneg 9210 (by decide) k)
    have hnum : ((9210 - k : ℕ) : ℝ) ≤ 9210 := by
      exact_mod_cast Nat.sub_le 9210 k
    have hk1 : (10 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 10 ≤ k + 1)
    have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (((2 ^ 15 : ℕ) : ℝ) - 1) := by
      have : (0 : ℝ) < (((2 ^ 15 : ℕ) : ℝ) - 1) := by norm_num
      positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith [show (((2 ^ 15 : ℕ) : ℝ) - 1) = 32767 by norm_num]

private theorem choose_9210_6 : Nat.choose 9210 6 = 846287300623833455310 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem choose_9210_7 : Nat.choose 9210 7 = 1112746902134537588953320 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem choose_9210_8 : Nat.choose 9210 8 = 1280076217543018678892175495 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem choose_9210_9 : Nat.choose 9210 9 = 1308806817092317542573977656110 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private noncomputable abbrev c6_9210 : ℝ := (846287300623833455310 : ℝ) / (32767 : ℝ) ^ 6
private noncomputable abbrev c7_9210 : ℝ := (1112746902134537588953320 : ℝ) / (32767 : ℝ) ^ 7
private noncomputable abbrev c8_9210 : ℝ := (1280076217543018678892175495 : ℝ) / (32767 : ℝ) ^ 8
private noncomputable abbrev c9_9210 : ℝ :=
  (1308806817092317542573977656110 : ℝ) / (32767 : ℝ) ^ 9

private theorem p6_9210_eq :
    bucketSizeProb 9210 (2 ^ 15) 6 = c6_9210 * bucketSizeProb 9210 (2 ^ 15) 0 := by
  rw [bucketSizeProb_eq_ratio_mul_p0 (by decide) (by decide), choose_9210_6]
  congr 1; norm_num [c6_9210]

private theorem p7_9210_eq :
    bucketSizeProb 9210 (2 ^ 15) 7 = c7_9210 * bucketSizeProb 9210 (2 ^ 15) 0 := by
  rw [bucketSizeProb_eq_ratio_mul_p0 (by decide) (by decide), choose_9210_7]
  congr 1; norm_num [c7_9210]

private theorem p8_9210_eq :
    bucketSizeProb 9210 (2 ^ 15) 8 = c8_9210 * bucketSizeProb 9210 (2 ^ 15) 0 := by
  rw [bucketSizeProb_eq_ratio_mul_p0 (by decide) (by decide), choose_9210_8]
  congr 1; norm_num [c8_9210]

private theorem p9_9210_eq :
    bucketSizeProb 9210 (2 ^ 15) 9 = c9_9210 * bucketSizeProb 9210 (2 ^ 15) 0 := by
  rw [bucketSizeProb_eq_ratio_mul_p0 (by decide) (by decide), choose_9210_9]
  congr 1; norm_num [c9_9210]

private theorem sum_Icc_split (f : ℕ → ℝ) (a : ℕ) (h : a ≤ 9210) :
    ∑ k ∈ Finset.Icc a 9210, f k =
      f a + ∑ k ∈ Finset.Icc (a + 1) 9210, f k := by
  have h1 : Finset.Icc a 9210 = insert a (Finset.Icc (a + 1) 9210) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h1, Finset.sum_insert]
  simp

/-- Verification of `main.tex:1115` for `p_+`: for `n = 9210`, `b = 2^15`, `J = 5`,
`3.76 × 10⁻⁷ < p_+ < 3.77 × 10⁻⁷`. -/
theorem pPlus_9210_J5_bounds :
    (376 : ℝ) / 10 ^ 9 < pPlus 9210 (2 ^ 15) 5 ∧
    pPlus 9210 (2 ^ 15) 5 < (377 : ℝ) / 10 ^ 9 := by
  rw [pPlus_eq_tail (by decide) (by decide) 5]
  set p0 := bucketSizeProb 9210 (2 ^ 15) 0
  have hp0_lo : (754965905 : ℝ) / 10 ^ 9 < p0 := p0_9210_bounds.1
  have hp0_hi : p0 < (754979861 : ℝ) / 10 ^ 9 := p0_9210_bounds.2
  have hden_pos : 0 < 1 - p0 := by linarith
  let g : ℕ → ℝ := fun k ↦ bucketSizeProb 9210 (2 ^ 15) k * (((k : ℝ) - 5) / (k : ℝ))
  have hg_nn : ∀ k ∈ Finset.Icc 6 9210, 0 ≤ g k := fun k hk ↦ by
    have hk6 : (5 : ℝ) ≤ (k : ℝ) := by
      have : 6 ≤ k := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : 5 ≤ k)
    exact mul_nonneg (bucketSizeProb_nonneg 9210 (by decide) k)
      (div_nonneg (by linarith) (Nat.cast_nonneg k))
  have hsplit :
      ∑ k ∈ Finset.Icc 6 9210, g k =
        g 6 + g 7 + g 8 + ∑ k ∈ Finset.Icc 9 9210, g k := by
    rw [sum_Icc_split g 6 (by decide), sum_Icc_split g 7 (by decide),
      sum_Icc_split g 8 (by decide)]
    ring
  have htail_ge : g 9 ≤ ∑ k ∈ Finset.Icc 9 9210, g k := by
    rw [sum_Icc_split g 9 (by decide)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Icc 10 9210, g k :=
      Finset.sum_nonneg fun k hk ↦ hg_nn k (Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
    linarith
  have htail_le :
      ∑ k ∈ Finset.Icc 9 9210, g k ≤ (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 := by
    calc ∑ k ∈ Finset.Icc 9 9210, g k
        ≤ ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkpos : (0 : ℝ) < (k : ℝ) := by
            have : 9 ≤ k := (Finset.mem_Icc.mp hk).1
            positivity
          have hfrac : ((k : ℝ) - 5) / (k : ℝ) ≤ 1 := by
            rw [div_le_one hkpos]
            linarith
          calc g k ≤ bucketSizeProb 9210 (2 ^ 15) k * 1 :=
                mul_le_mul_of_nonneg_left hfrac (bucketSizeProb_nonneg 9210 (by decide) k)
            _ = bucketSizeProb 9210 (2 ^ 15) k := mul_one _
      _ ≤ (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 := tail9_9210_le
  have hg6 : g 6 = c6_9210 * (1 / 6) * p0 := by dsimp only [g]; rw [p6_9210_eq]; ring
  have hg7 : g 7 = c7_9210 * (2 / 7) * p0 := by dsimp only [g]; rw [p7_9210_eq]; ring
  have hg8 : g 8 = c8_9210 * (3 / 8) * p0 := by dsimp only [g]; rw [p8_9210_eq]; ring
  have hg9 : g 9 = c9_9210 * (4 / 9) * p0 := by dsimp only [g]; rw [p9_9210_eq]; ring
  have hp9 : bucketSizeProb 9210 (2 ^ 15) 9 = c9_9210 * p0 := p9_9210_eq
  constructor
  · rw [lt_div_iff₀ hden_pos]
    change (376 : ℝ) / 10 ^ 9 * (1 - p0) < ∑ k ∈ Finset.Icc 6 9210, g k
    rw [hsplit]
    have hcoeff : (376 : ℝ) / 10 ^ 9 * (1 - (754965905 : ℝ) / 10 ^ 9) <
        (c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + c9_9210 * (4 / 9)) *
          ((754965905 : ℝ) / 10 ^ 9) := by norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos :
        0 < c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + c9_9210 * (4 / 9) := by
      positivity
    have hsum_eq : g 6 + g 7 + g 8 + g 9 =
        (c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + c9_9210 * (4 / 9)) * p0 := by
      rw [hg6, hg7, hg8, hg9]; ring
    have hstep := mul_lt_mul_of_pos_left hp0_lo hc_pos
    linarith only [hcoeff, hstep, hsum_eq, htail_ge, hp0_lo]
  · rw [div_lt_iff₀ hden_pos]
    change ∑ k ∈ Finset.Icc 6 9210, g k < (377 : ℝ) / 10 ^ 9 * (1 - p0)
    rw [hsplit]
    have hcoeff :
        (c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + (35 / 34 : ℝ) * c9_9210) *
          ((754979861 : ℝ) / 10 ^ 9) <
        (377 : ℝ) / 10 ^ 9 * (1 - (754979861 : ℝ) / 10 ^ 9) := by
      norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos :
        0 < c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + (35 / 34 : ℝ) * c9_9210 :=
      by positivity
    have hsum_eq : g 6 + g 7 + g 8 + (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 =
        (c6_9210 * (1 / 6) + c7_9210 * (2 / 7) + c8_9210 * (3 / 8) + (35 / 34 : ℝ) * c9_9210) *
          p0 := by
      rw [hg6, hg7, hg8, hp9]; ring
    have hstep := mul_lt_mul_of_pos_left hp0_hi hc_pos
    linarith only [hcoeff, hstep, hsum_eq, htail_le, hp0_hi]

/-- Disproof of the paper's reported numerical value `p_- ≈ 2.14 × 10⁻⁸` for `n = 9210`,
`b = 2^15`, `J = 5` (`main.tex:1115`): the exact value of `p_- = ∑_{k=6}^{9210} p(k)` satisfies
`5.37 × 10⁻⁷ < p_- < 5.38 × 10⁻⁷` (more than 25× larger than `2.14 × 10⁻⁸`). -/
theorem pMinus_9210_J5_bounds :
    (537 : ℝ) / 10 ^ 9 < pMinus 9210 (2 ^ 15) 5 ∧
    pMinus 9210 (2 ^ 15) 5 < (538 : ℝ) / 10 ^ 9 := by
  unfold pMinus
  set p0 := bucketSizeProb 9210 (2 ^ 15) 0
  have hp0_lo : (754965905 : ℝ) / 10 ^ 9 < p0 := p0_9210_bounds.1
  have hp0_hi : p0 < (754979861 : ℝ) / 10 ^ 9 := p0_9210_bounds.2
  have hsplit :
      ∑ k ∈ Finset.Icc 6 9210, bucketSizeProb 9210 (2 ^ 15) k =
        bucketSizeProb 9210 (2 ^ 15) 6 + bucketSizeProb 9210 (2 ^ 15) 7 +
        bucketSizeProb 9210 (2 ^ 15) 8 +
        ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k := by
    rw [sum_Icc_split _ 6 (by decide), sum_Icc_split _ 7 (by decide),
      sum_Icc_split _ 8 (by decide)]
    ring
  have htail_ge :
      bucketSizeProb 9210 (2 ^ 15) 9 ≤ ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k := by
    rw [sum_Icc_split _ 9 (by decide)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Icc 10 9210, bucketSizeProb 9210 (2 ^ 15) k :=
      Finset.sum_nonneg fun k _ ↦ bucketSizeProb_nonneg 9210 (by decide) k
    linarith
  rw [hsplit]
  constructor
  · have hcoeff : (537 : ℝ) / 10 ^ 9 <
        (c6_9210 + c7_9210 + c8_9210 + c9_9210) * ((754965905 : ℝ) / 10 ^ 9) := by
      norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos : 0 < c6_9210 + c7_9210 + c8_9210 + c9_9210 := by positivity
    have hsum_eq :
        bucketSizeProb 9210 (2 ^ 15) 6 + bucketSizeProb 9210 (2 ^ 15) 7 +
        bucketSizeProb 9210 (2 ^ 15) 8 + bucketSizeProb 9210 (2 ^ 15) 9 =
        (c6_9210 + c7_9210 + c8_9210 + c9_9210) * p0 := by
      rw [p6_9210_eq, p7_9210_eq, p8_9210_eq, p9_9210_eq]; ring
    exact lt_of_lt_of_le (lt_trans hcoeff (mul_lt_mul_of_pos_left hp0_lo hc_pos))
      (hsum_eq ▸ add_le_add (le_refl _) htail_ge)
  · have hcoeff :
        (c6_9210 + c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210) * ((754979861 : ℝ) / 10 ^ 9) <
        (538 : ℝ) / 10 ^ 9 := by
      norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos : 0 < c6_9210 + c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210 := by positivity
    have hsum_eq :
        bucketSizeProb 9210 (2 ^ 15) 6 + bucketSizeProb 9210 (2 ^ 15) 7 +
        bucketSizeProb 9210 (2 ^ 15) 8 + (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 =
        (c6_9210 + c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210) * p0 := by
      rw [p6_9210_eq, p7_9210_eq, p8_9210_eq, p9_9210_eq]; ring
    have hstep := mul_lt_mul_of_pos_left hp0_hi hc_pos
    linarith only [hcoeff, hstep, hsum_eq, tail9_9210_le]

/-- Explanation of the paper's `2.14 × 10⁻⁸` figure (`main.tex:1115`): evaluating `p_-` at `J = 6`
(i.e. `∑_{k=7}^{9210} p(k)`, an off-by-one shift from `J + 1 = 6` to `J + 2 = 7`) yields
`2.14 × 10⁻⁸ < p_-(9210, 2^15, 6) < 2.15 × 10⁻⁸`. -/
theorem pMinus_9210_J6_bounds :
    (214 : ℝ) / 10 ^ 10 < pMinus 9210 (2 ^ 15) 6 ∧
    pMinus 9210 (2 ^ 15) 6 < (215 : ℝ) / 10 ^ 10 := by
  unfold pMinus
  set p0 := bucketSizeProb 9210 (2 ^ 15) 0
  have hp0_lo : (754965905 : ℝ) / 10 ^ 9 < p0 := p0_9210_bounds.1
  have hp0_hi : p0 < (754979861 : ℝ) / 10 ^ 9 := p0_9210_bounds.2
  have hsplit :
      ∑ k ∈ Finset.Icc 7 9210, bucketSizeProb 9210 (2 ^ 15) k =
        bucketSizeProb 9210 (2 ^ 15) 7 + bucketSizeProb 9210 (2 ^ 15) 8 +
        ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k := by
    rw [sum_Icc_split _ 7 (by decide), sum_Icc_split _ 8 (by decide)]
    ring
  have htail_ge :
      bucketSizeProb 9210 (2 ^ 15) 9 ≤ ∑ k ∈ Finset.Icc 9 9210, bucketSizeProb 9210 (2 ^ 15) k := by
    rw [sum_Icc_split _ 9 (by decide)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Icc 10 9210, bucketSizeProb 9210 (2 ^ 15) k :=
      Finset.sum_nonneg fun k _ ↦ bucketSizeProb_nonneg 9210 (by decide) k
    linarith
  rw [hsplit]
  constructor
  · have hcoeff : (214 : ℝ) / 10 ^ 10 <
        (c7_9210 + c8_9210 + c9_9210) * ((754965905 : ℝ) / 10 ^ 9) := by
      norm_num [c7_9210, c8_9210, c9_9210]
    have hc_pos : 0 < c7_9210 + c8_9210 + c9_9210 := by positivity
    have hsum_eq :
        bucketSizeProb 9210 (2 ^ 15) 7 + bucketSizeProb 9210 (2 ^ 15) 8 +
        bucketSizeProb 9210 (2 ^ 15) 9 = (c7_9210 + c8_9210 + c9_9210) * p0 := by
      rw [p7_9210_eq, p8_9210_eq, p9_9210_eq]; ring
    exact lt_of_lt_of_le (lt_trans hcoeff (mul_lt_mul_of_pos_left hp0_lo hc_pos))
      (hsum_eq ▸ add_le_add (le_refl _) htail_ge)
  · have hcoeff :
        (c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210) * ((754979861 : ℝ) / 10 ^ 9) <
        (215 : ℝ) / 10 ^ 10 := by
      norm_num [c7_9210, c8_9210, c9_9210]
    have hc_pos : 0 < c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210 := by positivity
    have hsum_eq :
        bucketSizeProb 9210 (2 ^ 15) 7 + bucketSizeProb 9210 (2 ^ 15) 8 +
        (35 / 34 : ℝ) * bucketSizeProb 9210 (2 ^ 15) 9 =
        (c7_9210 + c8_9210 + (35 / 34 : ℝ) * c9_9210) * p0 := by
      rw [p7_9210_eq, p8_9210_eq, p9_9210_eq]; ring
    have hstep := mul_lt_mul_of_pos_left hp0_hi hc_pos
    linarith only [hcoeff, hstep, hsum_eq, tail9_9210_le]

/-- Rigorous bracket on the exact fixed-key `"don't know"` probability `p_+^{key}(9210, 2^15, 5)`:
`1.99 × 10⁻⁶ < p_+^{key} < 2.00 × 10⁻⁶`, which is strictly larger than the non-empty-bucket
conditional value `p_+ < 3.77 × 10⁻⁷` due to size-biasing. -/
theorem pPlusKey_9210_J5_bounds :
    (199 : ℝ) / 10 ^ 8 < pPlusKey 9210 (2 ^ 15) 5 ∧
    pPlusKey 9210 (2 ^ 15) 5 < (200 : ℝ) / 10 ^ 8 ∧
    pPlus 9210 (2 ^ 15) 5 < pPlusKey 9210 (2 ^ 15) 5 := by
  have hsb := pPlusKey_eq_sizeBiased (n := 9210) (b := 2 ^ 15) (by decide) (by decide) 5
  set p0 := bucketSizeProb 9210 (2 ^ 15) 0
  have hp0_lo : (754965905 : ℝ) / 10 ^ 9 < p0 := p0_9210_bounds.1
  have hp0_hi : p0 < (754979861 : ℝ) / 10 ^ 9 := p0_9210_bounds.2
  let h : ℕ → ℝ := fun k ↦ bucketSizeProb 9210 (2 ^ 15) k * ((k : ℝ) - 5)
  have hh_nn : ∀ k ∈ Finset.Icc 6 9210, 0 ≤ h k := fun k hk ↦ by
    have hk6 : (5 : ℝ) ≤ (k : ℝ) := by
      have : 6 ≤ k := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : 5 ≤ k)
    exact mul_nonneg (bucketSizeProb_nonneg 9210 (by decide) k) (by linarith)
  have hsplit :
      ∑ k ∈ Finset.Icc 6 9210, h k =
        h 6 + h 7 + h 8 + ∑ k ∈ Finset.Icc 9 9210, h k := by
    rw [sum_Icc_split h 6 (by decide), sum_Icc_split h 7 (by decide),
      sum_Icc_split h 8 (by decide)]
    ring
  have htail_ge : h 9 ≤ ∑ k ∈ Finset.Icc 9 9210, h k := by
    rw [sum_Icc_split h 9 (by decide)]
    have hrest : 0 ≤ ∑ k ∈ Finset.Icc 10 9210, h k :=
      Finset.sum_nonneg fun k hk ↦ hh_nn k (Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
    linarith
  have htail_le : ∑ k ∈ Finset.Icc 9 9210, h k ≤ (28 / 27 : ℝ) * h 9 := by
    have hgeom := geometric_tail_le (f := h) (r := (1 / 28 : ℝ)) (a := 9) (m := 9201)
      (by norm_num) (by norm_num) (hh_nn 9 (by decide)) ?_
    · calc ∑ k ∈ Finset.Icc 9 9210, h k
          = ∑ k ∈ Finset.Icc 9 (9 + 9201), h k := rfl
        _ ≤ h 9 / (1 - 1 / 28) := hgeom
        _ = (28 / 27 : ℝ) * h 9 := by ring
    · intro k hk9 hkn
      dsimp only [h]
      rw [bucketSizeProb_succ_eq (by decide) (by omega)]
      have hnum : ((9210 - k : ℕ) : ℝ) ≤ 9210 := by exact_mod_cast Nat.sub_le 9210 k
      have hk1 : (10 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ k + 1)
      have hk5_pos : (0 : ℝ) < (k : ℝ) - 5 := by
        have : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
        linarith
      have hratio1 : ((9210 - k : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (((2 ^ 15 : ℕ) : ℝ) - 1)) ≤
          1 / 35 := by
        have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (((2 ^ 15 : ℕ) : ℝ) - 1) := by
          have : (0 : ℝ) < (((2 ^ 15 : ℕ) : ℝ) - 1) := by norm_num
          positivity
        rw [div_le_iff₀ hden_pos]
        nlinarith [show (((2 ^ 15 : ℕ) : ℝ) - 1) = 32767 by norm_num]
      have hratio2 : ((k + 1 : ℕ) : ℝ) - 5 ≤ (5 / 4 : ℝ) * ((k : ℝ) - 5) := by
        have hk9R : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
        push_cast
        linarith
      have hpk_nn : 0 ≤ bucketSizeProb 9210 (2 ^ 15) k := bucketSizeProb_nonneg 9210 (by decide) k
      have hstep1 :
          ((9210 - k : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (((2 ^ 15 : ℕ) : ℝ) - 1)) *
            bucketSizeProb 9210 (2 ^ 15) k * (((k + 1 : ℕ) : ℝ) - 5) ≤
          (1 / 35 : ℝ) * bucketSizeProb 9210 (2 ^ 15) k * (((k + 1 : ℕ) : ℝ) - 5) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio1 hpk_nn) (by push_cast; linarith)
      have hstep2 :
          (1 / 35 : ℝ) * bucketSizeProb 9210 (2 ^ 15) k * (((k + 1 : ℕ) : ℝ) - 5) ≤
          (1 / 35 : ℝ) * bucketSizeProb 9210 (2 ^ 15) k * ((5 / 4 : ℝ) * ((k : ℝ) - 5)) :=
        mul_le_mul_of_nonneg_left hratio2 (by positivity)
      linarith
  have hh6 : h 6 = c6_9210 * 1 * p0 := by dsimp only [h]; rw [p6_9210_eq]; ring
  have hh7 : h 7 = c7_9210 * 2 * p0 := by dsimp only [h]; rw [p7_9210_eq]; ring
  have hh8 : h 8 = c8_9210 * 3 * p0 := by dsimp only [h]; rw [p8_9210_eq]; ring
  have hh9 : h 9 = c9_9210 * 4 * p0 := by dsimp only [h]; rw [p9_9210_eq]; ring
  have hbn : (((2 ^ 15 : ℕ) : ℝ) / ((9210 : ℕ) : ℝ)) = (32768 : ℝ) / 9210 := by norm_num
  have hlo : (199 : ℝ) / 10 ^ 8 < pPlusKey 9210 (2 ^ 15) 5 := by
    rw [hsb, hbn]
    change (199 : ℝ) / 10 ^ 8 < ((32768 : ℝ) / 9210) * ∑ k ∈ Finset.Icc 6 9210, h k
    rw [hsplit]
    have hcoeff : (199 : ℝ) / 10 ^ 8 <
        ((32768 : ℝ) / 9210) * (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + c9_9210 * 4) *
          ((754965905 : ℝ) / 10 ^ 9) := by norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos :
        0 < ((32768 : ℝ) / 9210) * (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + c9_9210 * 4) := by
      positivity
    have hsum_eq :
        ((32768 : ℝ) / 9210) * (h 6 + h 7 + h 8 + h 9) =
        ((32768 : ℝ) / 9210) * (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + c9_9210 * 4) * p0 := by
      rw [hh6, hh7, hh8, hh9]; ring
    exact lt_of_lt_of_le (lt_trans hcoeff (mul_lt_mul_of_pos_left hp0_lo hc_pos))
      (hsum_eq ▸ mul_le_mul_of_nonneg_left (add_le_add (le_refl _) htail_ge) (by norm_num))
  have hhi : pPlusKey 9210 (2 ^ 15) 5 < (200 : ℝ) / 10 ^ 8 := by
    rw [hsb, hbn]
    change ((32768 : ℝ) / 9210) * ∑ k ∈ Finset.Icc 6 9210, h k < (200 : ℝ) / 10 ^ 8
    rw [hsplit]
    have hcoeff :
        ((32768 : ℝ) / 9210) *
            (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + (28 / 27 : ℝ) * (c9_9210 * 4)) *
          ((754979861 : ℝ) / 10 ^ 9) < (200 : ℝ) / 10 ^ 8 := by
      norm_num [c6_9210, c7_9210, c8_9210, c9_9210]
    have hc_pos :
        0 < ((32768 : ℝ) / 9210) *
            (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + (28 / 27 : ℝ) * (c9_9210 * 4)) := by
      positivity
    have hsum_eq :
        ((32768 : ℝ) / 9210) * (h 6 + h 7 + h 8 + (28 / 27 : ℝ) * h 9) =
        ((32768 : ℝ) / 9210) *
            (c6_9210 * 1 + c7_9210 * 2 + c8_9210 * 3 + (28 / 27 : ℝ) * (c9_9210 * 4)) * p0 := by
      rw [hh6, hh7, hh8, hh9]; ring
    have hstep := mul_lt_mul_of_pos_left hp0_hi hc_pos
    linarith only [hcoeff, hstep, hsum_eq, htail_le]
  exact ⟨hlo, hhi, lt_trans pPlus_9210_J5_bounds.2 (by linarith)⟩

end

end Papers.arxiv_2506_13991
