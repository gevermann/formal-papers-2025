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

public import Papers.arxiv_2506_13991.OrderedSet
public import Papers.arxiv_2506_13991.TrieCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncompressed `2^C`-ary `glass` Trie with Bitmask Operations

Formalization of Section 4.1 (`main.tex:206-265`) of Viktor Krapivensky, *"glass: ordered set data
structure for client-side order books"* (`arXiv:2506.13991`), connecting bitmask-driven trie
operations (`firstSetBit`, `lastSetBit`, `nextSetBit`, `prevSetBit`) to the abstract ordered-set
contract (`Cslib.DataStructure.OrderedSet`) and the Section 4.4 capacity bound.

## Main definitions

* `Papers.arxiv_2506_13991.TrieBranch`, `Papers.arxiv_2506_13991.TrieNode`: genuine
  uncompressed `2^C`-ary trie nodes where every internal node maintains a non-zero `2^C`-bit
  child-presence mask (`BitVec (2 ^ C)`) synchronized with its child array.
* `Papers.arxiv_2506_13991.GlassTrie`: uncompressed trie over `K`-bit keys (`< 2 ^ K`) with
  `L = ⌈K / C⌉` internal node levels and bitmask-driven `find`, `minKey`, `maxKey`, `nextKey`,
  and `prevKey`.

## Main results

* `Papers.arxiv_2506_13991.GlassTrie.minKey_eq`,
  `Papers.arxiv_2506_13991.GlassTrie.maxKey_eq`,
  `Papers.arxiv_2506_13991.GlassTrie.nextKey_eq`,
  `Papers.arxiv_2506_13991.GlassTrie.prevKey_eq`: exact equivalence of bitmask-driven trie
  operations with `OrderedMap` (`Cslib.DataStructure.OrderedSet.{least, greatest, predecessor}`).
* `Papers.arxiv_2506_13991.GlassTrie.internalNodeCount_le_capacityBound`: end-to-end capacity
  upper bound `g.internalNodeCount ≤ capacityBound K C g.dom.card`.
* `Papers.arxiv_2506_13991.GlassTrie.glassTrie_witness`: non-degenerate witness on a multi-key
  `K = 4, C = 1` trie matching Figure 2 (`main.tex:214-258`).
-/

public section

namespace Papers.arxiv_2506_13991

open Cslib.DataStructure.OrderedSet

/-- An internal node of an uncompressed `2^C`-ary trie (`main.tex:261`), storing a non-zero
`2^C`-bit child-presence mask (`BitVec (2 ^ C)`) synchronized with its child array. -/
structure TrieBranch (C : ℕ) (Child : Type*) where
  /-- `2^C`-bit mask indicating which children are present. -/
  mask : BitVec (2 ^ C)
  /-- Array of `2^C` optional child subtrees. -/
  children : Fin (2 ^ C) → Option Child
  /-- Synchronization invariant: bit `c` of `mask` is `true` iff `children c` is `some`. -/
  mask_spec : ∀ c : Fin (2 ^ C), mask.getLsbD c.val = (children c).isSome
  /-- Every internal node has at least one present child. -/
  mask_ne_zero : mask ≠ 0

/-- Uncompressed `2^C`-ary trie node at remaining height `h` (`main.tex:206-265`):
a post-leaf holding a value `β` at `h = 0`, and an internal `TrieBranch` at `h + 1`. -/
@[expose]
def TrieNode (C : ℕ) (β : Type*) : ℕ → Type _
  | 0 => β
  | h + 1 => TrieBranch C (TrieNode C β h)

namespace TrieNode

variable {C : ℕ} {β : Type*}

/-- Look up a key `k < 2 ^ (C * h)` in a `TrieNode C β h`. -/
def find : ∀ {h : ℕ}, TrieNode C β h → ℕ → Option β
  | 0, v, k => if k = 0 then some v else none
  | h + 1, b, k =>
    let idx := k / 2 ^ (C * h)
    if hidx : idx < 2 ^ C then
      match b.children ⟨idx, hidx⟩ with
      | none => none
      | some child => find child (k % 2 ^ (C * h))
    else none

/-- Every key stored in `t : TrieNode C β h` lies in `[0, 2 ^ (C * h))`. -/
theorem find_eq_some_lt : ∀ {h : ℕ} (t : TrieNode C β h) {k : ℕ} {v : β},
    find t k = some v → k < 2 ^ (C * h)
  | 0, _, k, _, hfind => by
    simp only [find] at hfind
    split_ifs at hfind with hk
    subst hk
    simp
  | h + 1, b, k, _, hfind => by
    simp only [find] at hfind
    split_ifs at hfind with hidx
    cases hc : b.children ⟨k / 2 ^ (C * h), hidx⟩ with
    | none => simp [hc] at hfind
    | some child =>
      simp only [hc] at hfind
      have hlt := find_eq_some_lt child hfind
      have hdm := Nat.div_add_mod k (2 ^ (C * h))
      have hpow : 2 ^ (C * (h + 1)) = 2 ^ C * 2 ^ (C * h) := by
        rw [← Nat.pow_add]
        congr 1
        ring
      have hmul : 2 ^ (C * h) * (k / 2 ^ (C * h) + 1) ≤ 2 ^ (C * h) * 2 ^ C :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hidx)
      have hmul' : 2 ^ (C * h) * (k / 2 ^ (C * h)) + 2 ^ (C * h) ≤ 2 ^ C * 2 ^ (C * h) := by
        calc
          2 ^ (C * h) * (k / 2 ^ (C * h)) + 2 ^ (C * h)
              = 2 ^ (C * h) * (k / 2 ^ (C * h) + 1) := by ring
          _ ≤ 2 ^ (C * h) * 2 ^ C := hmul
          _ = 2 ^ C * 2 ^ (C * h) := Nat.mul_comm _ _
      omega

/-- Minimum key in a non-empty `TrieNode C β h`, computed by repeatedly taking the least set bit
of each internal node's bitmask (`main.tex:341-346`). -/
def minKey : ∀ {h : ℕ}, TrieNode C β h → ℕ
  | 0, _ => 0
  | h + 1, b =>
    have hne : (maskBits b.mask).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, maskBits_eq_empty_iff] at hempty
      exact b.mask_ne_zero hempty
    let c := (maskBits b.mask).min' hne
    have hc_bit : b.mask.getLsbD c.val = true := mem_maskBits_iff.mp (Finset.min'_mem _ hne)
    have hc_some : (b.children c).isSome = true := (b.mask_spec c).symm.trans hc_bit
    c.val * 2 ^ (C * h) + minKey ((b.children c).get hc_some)

/-- Maximum key in a non-empty `TrieNode C β h`, computed by repeatedly taking the highest set bit
of each internal node's bitmask (`main.tex:341-346`). -/
def maxKey : ∀ {h : ℕ}, TrieNode C β h → ℕ
  | 0, _ => 0
  | h + 1, b =>
    have hne : (maskBits b.mask).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, maskBits_eq_empty_iff] at hempty
      exact b.mask_ne_zero hempty
    let c := (maskBits b.mask).max' hne
    have hc_bit : b.mask.getLsbD c.val = true := mem_maskBits_iff.mp (Finset.max'_mem _ hne)
    have hc_some : (b.children c).isSome = true := (b.mask_spec c).symm.trans hc_bit
    c.val * 2 ^ (C * h) + maxKey ((b.children c).get hc_some)

/-- `minKey` is present in `t` and `≤` every key present in `t`. -/
theorem minKey_spec : ∀ {h : ℕ} (t : TrieNode C β h),
    (find t (minKey t)).isSome ∧ ∀ k, (find t k).isSome → minKey t ≤ k
  | 0, _ => by
    refine ⟨by simp [minKey, find]; rfl, fun k _ ↦ Nat.zero_le k⟩
  | h + 1, b => by
    have hne : (maskBits b.mask).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, maskBits_eq_empty_iff] at hempty
      exact b.mask_ne_zero hempty
    set c := (maskBits b.mask).min' hne
    have hc_bit : b.mask.getLsbD c.val = true := mem_maskBits_iff.mp (Finset.min'_mem _ hne)
    have hc_some : (b.children c).isSome = true := (b.mask_spec c).symm.trans hc_bit
    set child := (b.children c).get hc_some
    have ih := minKey_spec child
    have hchild_lt : minKey child < 2 ^ (C * h) := by
      rcases Option.isSome_iff_exists.mp ih.1 with ⟨v, hv⟩
      exact find_eq_some_lt child hv
    have hmin_eq : minKey (h := h + 1) b = c.val * 2 ^ (C * h) + minKey child := rfl
    have hdiv : (c.val * 2 ^ (C * h) + minKey child) / 2 ^ (C * h) = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hchild_lt, Nat.add_zero]
    have hmod : (c.val * 2 ^ (C * h) + minKey child) % 2 ^ (C * h) = minKey child := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hchild_lt]
    constructor
    · rw [hmin_eq]
      simp only [find, hdiv, c.isLt, ↓reduceDIte, hmod]
      have hget : b.children c = some child := (Option.some_get hc_some).symm
      simpa [hget] using ih.1
    · intro k hk
      rw [hmin_eq]
      simp only [find] at hk
      split_ifs at hk with hidx
      · cases hck : b.children ⟨k / 2 ^ (C * h), hidx⟩ with
        | none => simp [hck] at hk
        | some ch =>
          simp only [hck] at hk
          have hmem : (⟨k / 2 ^ (C * h), hidx⟩ : Fin (2 ^ C)) ∈ maskBits b.mask := by
            rw [mem_maskBits_iff, b.mask_spec, hck]
            rfl
          have hcle : c ≤ ⟨k / 2 ^ (C * h), hidx⟩ := Finset.min'_le _ _ hmem
          have hcle_val : c.val ≤ k / 2 ^ (C * h) := hcle
          have hdm := Nat.div_add_mod k (2 ^ (C * h))
          by_cases heq : c.val = k / 2 ^ (C * h)
          · have hc_eq : c = ⟨k / 2 ^ (C * h), hidx⟩ := Fin.ext heq
            have hch_eq : child = ch := by
              have h1 : b.children c = some child := (Option.some_get hc_some).symm
              rw [hc_eq, hck] at h1
              exact Option.some.inj h1.symm
            have hle_rem : minKey child ≤ k % 2 ^ (C * h) := by
              rw [← hch_eq] at hk
              exact ih.2 (k % 2 ^ (C * h)) hk
            rw [heq]
            have : k / 2 ^ (C * h) * 2 ^ (C * h) = 2 ^ (C * h) * (k / 2 ^ (C * h)) :=
              Nat.mul_comm _ _
            omega
          · have hlt_val : c.val + 1 ≤ k / 2 ^ (C * h) := by omega
            have hmul : (c.val + 1) * 2 ^ (C * h) ≤ (k / 2 ^ (C * h)) * 2 ^ (C * h) :=
              Nat.mul_le_mul_right _ hlt_val
            have hmul' : c.val * 2 ^ (C * h) + 2 ^ (C * h) ≤ 2 ^ (C * h) * (k / 2 ^ (C * h)) := by
              calc
                c.val * 2 ^ (C * h) + 2 ^ (C * h) = (c.val + 1) * 2 ^ (C * h) := by ring
                _ ≤ (k / 2 ^ (C * h)) * 2 ^ (C * h) := hmul
                _ = 2 ^ (C * h) * (k / 2 ^ (C * h)) := Nat.mul_comm _ _
            omega
      · simp at hk

/-- `maxKey` is present in `t` and `≥` every key present in `t`. -/
theorem maxKey_spec : ∀ {h : ℕ} (t : TrieNode C β h),
    (find t (maxKey t)).isSome ∧ ∀ k, (find t k).isSome → k ≤ maxKey t
  | 0, _ => by
    refine ⟨by simp [maxKey, find]; rfl, fun k hk ↦ ?_⟩
    simp only [find] at hk
    split_ifs at hk with h0
    · simp [maxKey, h0]
    · simp at hk
  | h + 1, b => by
    have hne : (maskBits b.mask).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, maskBits_eq_empty_iff] at hempty
      exact b.mask_ne_zero hempty
    set c := (maskBits b.mask).max' hne
    have hc_bit : b.mask.getLsbD c.val = true := mem_maskBits_iff.mp (Finset.max'_mem _ hne)
    have hc_some : (b.children c).isSome = true := (b.mask_spec c).symm.trans hc_bit
    set child := (b.children c).get hc_some
    have ih := maxKey_spec child
    have hchild_lt : maxKey child < 2 ^ (C * h) := by
      rcases Option.isSome_iff_exists.mp ih.1 with ⟨v, hv⟩
      exact find_eq_some_lt child hv
    have hmax_eq : maxKey (h := h + 1) b = c.val * 2 ^ (C * h) + maxKey child := rfl
    have hdiv : (c.val * 2 ^ (C * h) + maxKey child) / 2 ^ (C * h) = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hchild_lt, Nat.add_zero]
    have hmod : (c.val * 2 ^ (C * h) + maxKey child) % 2 ^ (C * h) = maxKey child := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hchild_lt]
    constructor
    · rw [hmax_eq]
      simp only [find, hdiv, c.isLt, ↓reduceDIte, hmod]
      have hget : b.children c = some child := (Option.some_get hc_some).symm
      simpa [hget] using ih.1
    · intro k hk
      rw [hmax_eq]
      simp only [find] at hk
      split_ifs at hk with hidx
      · cases hck : b.children ⟨k / 2 ^ (C * h), hidx⟩ with
        | none => simp [hck] at hk
        | some ch =>
          simp only [hck] at hk
          have hmem : (⟨k / 2 ^ (C * h), hidx⟩ : Fin (2 ^ C)) ∈ maskBits b.mask := by
            rw [mem_maskBits_iff, b.mask_spec, hck]
            rfl
          have hcle : ⟨k / 2 ^ (C * h), hidx⟩ ≤ c := Finset.le_max' _ _ hmem
          have hcle_val : k / 2 ^ (C * h) ≤ c.val := hcle
          have hdm := Nat.div_add_mod k (2 ^ (C * h))
          have hrem_lt : k % 2 ^ (C * h) < 2 ^ (C * h) := Nat.mod_lt k (by positivity)
          by_cases heq : k / 2 ^ (C * h) = c.val
          · have hc_eq : c = ⟨k / 2 ^ (C * h), hidx⟩ := Fin.ext heq.symm
            have hch_eq : child = ch := by
              have h1 : b.children c = some child := (Option.some_get hc_some).symm
              rw [hc_eq, hck] at h1
              exact Option.some.inj h1.symm
            have hle_rem : k % 2 ^ (C * h) ≤ maxKey child := by
              rw [← hch_eq] at hk
              exact ih.2 (k % 2 ^ (C * h)) hk
            rw [← heq]
            have : k / 2 ^ (C * h) * 2 ^ (C * h) = 2 ^ (C * h) * (k / 2 ^ (C * h)) :=
              Nat.mul_comm _ _
            omega
          · have hlt_val : k / 2 ^ (C * h) + 1 ≤ c.val := by omega
            have hmul : (k / 2 ^ (C * h) + 1) * 2 ^ (C * h) ≤ c.val * 2 ^ (C * h) :=
              Nat.mul_le_mul_right _ hlt_val
            have hmul' : 2 ^ (C * h) * (k / 2 ^ (C * h)) + 2 ^ (C * h) ≤ c.val * 2 ^ (C * h) := by
              calc
                2 ^ (C * h) * (k / 2 ^ (C * h)) + 2 ^ (C * h)
                    = (k / 2 ^ (C * h) + 1) * 2 ^ (C * h) := by ring
                _ ≤ c.val * 2 ^ (C * h) := hmul
            omega
      · simp at hk

/-- Helper for the fallback step of `nextKey`: advances to the next set bit strictly above `c`. -/
private def branchNextFallback {h : ℕ} (b : TrieBranch C (TrieNode C β h)) (c : Fin (2 ^ C)) :
    Option ℕ :=
  match hnext : nextSetBit b.mask c with
  | none => none
  | some c' =>
    have hc'_bit : b.mask.getLsbD c'.val = true := by
      rw [nextSetBit_eq_least_gt] at hnext
      have hspec := least_spec ((maskBits b.mask).filter (c < ·))
      rw [hnext] at hspec
      exact mem_maskBits_iff.mp (Finset.mem_filter.mp hspec.1).1
    have hc'_some : (b.children c').isSome = true := (b.mask_spec c').symm.trans hc'_bit
    some (c'.val * 2 ^ (C * h) + minKey ((b.children c').get hc'_some))

/-- Helper for the fallback step of `prevKey`: retreats to the previous set bit strictly below
`c`. -/
private def branchPrevFallback {h : ℕ} (b : TrieBranch C (TrieNode C β h)) (c : Fin (2 ^ C)) :
    Option ℕ :=
  match hprev : prevSetBit b.mask c with
  | none => none
  | some c' =>
    have hc'_bit : b.mask.getLsbD c'.val = true := by
      rw [prevSetBit_eq_predecessor, predecessor_eq_some_iff] at hprev
      exact mem_maskBits_iff.mp hprev.1
    have hc'_some : (b.children c').isSome = true := (b.mask_spec c').symm.trans hc'_bit
    some (c'.val * 2 ^ (C * h) + maxKey ((b.children c').get hc'_some))

/-- Strict successor `nextKey t k` computed using `nextSetBit` (`(-2) <<< i`) on node bitmasks
(`main.tex:341-358`). -/
def nextKey : ∀ {h : ℕ}, TrieNode C β h → ℕ → Option ℕ
  | 0, _, _ => none
  | h + 1, b, k =>
    let idx := k / 2 ^ (C * h)
    if hidx : idx < 2 ^ C then
      let c : Fin (2 ^ C) := ⟨idx, hidx⟩
      match b.children c with
      | none => branchNextFallback b c
      | some ch =>
        match nextKey ch (k % 2 ^ (C * h)) with
        | some r => some (c.val * 2 ^ (C * h) + r)
        | none => branchNextFallback b c
    else none

/-- Strict predecessor `prevKey t k` computed using `prevSetBit` (`(1 <<< i) - 1`) on node
bitmasks (`main.tex:341-362`). -/
def prevKey : ∀ {h : ℕ}, TrieNode C β h → ℕ → Option ℕ
  | 0, _, k => if 0 < k then some 0 else none
  | h + 1, b, k =>
    let idx := k / 2 ^ (C * h)
    if hidx : idx < 2 ^ C then
      let c : Fin (2 ^ C) := ⟨idx, hidx⟩
      match b.children c with
      | none => branchPrevFallback b c
      | some ch =>
        match prevKey ch (k % 2 ^ (C * h)) with
        | some r => some (c.val * 2 ^ (C * h) + r)
        | none => branchPrevFallback b c
    else
      some (maxKey (h := h + 1) b)

private theorem div_lt_imp_lt_mul_shift {x k m : ℕ} (hm : 0 < m) (h : x / m + 1 ≤ k / m) :
    x < k := by
  have h1 := Nat.div_add_mod x m
  have h2 := Nat.div_add_mod k m
  have hrx : x % m < m := Nat.mod_lt x hm
  have hmul : (x / m + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m h
  have : m * (x / m) + m ≤ m * (k / m) := by
    calc
      m * (x / m) + m = (x / m + 1) * m := by ring
      _ ≤ (k / m) * m := hmul
      _ = m * (k / m) := Nat.mul_comm _ _
  omega

private theorem find_branch_isSome_iff {h : ℕ} (b : TrieBranch C (TrieNode C β h)) (x : ℕ) :
    (find (h := h + 1) b x).isSome ↔
      ∃ hidx : x / 2 ^ (C * h) < 2 ^ C, ∃ ch,
        b.children ⟨x / 2 ^ (C * h), hidx⟩ = some ch ∧ (find ch (x % 2 ^ (C * h))).isSome := by
  simp only [find]
  split_ifs with hidx
  · cases hch : b.children ⟨x / 2 ^ (C * h), hidx⟩ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro _ ch hsome
      rw [hch] at hsome
      cases hsome
    | some ch =>
      constructor
      · intro hs
        exact ⟨hidx, ch, hch, hs⟩
      · rintro ⟨_, ch', hsome, hs⟩
        rw [hch] at hsome
        injection hsome with heq
        subst heq
        exact hs
  · simp [hidx]

private theorem branchNextFallback_spec {h : ℕ} (b : TrieBranch C (TrieNode C β h))
    {k : ℕ} (hidx : k / 2 ^ (C * h) < 2 ^ C)
    (hno_in : ∀ ch, b.children ⟨k / 2 ^ (C * h), hidx⟩ = some ch →
      ∀ r, (find ch r).isSome → r ≤ k % 2 ^ (C * h)) :
    match branchNextFallback b ⟨k / 2 ^ (C * h), hidx⟩ with
    | none => ∀ x, (find (h := h + 1) b x).isSome → x ≤ k
    | some a => (find (h := h + 1) b a).isSome ∧ k < a ∧
        ∀ x, (find (h := h + 1) b x).isSome → k < x → a ≤ x := by
  have hm : 0 < 2 ^ (C * h) := by positivity
  set c : Fin (2 ^ C) := ⟨k / 2 ^ (C * h), hidx⟩
  have hdm : 2 ^ (C * h) * c.val + k % 2 ^ (C * h) = k := Nat.div_add_mod k (2 ^ (C * h))
  rcases Option.eq_none_or_eq_some (nextSetBit b.mask c) with hnext | ⟨c', hnext⟩
  · have hfb : branchNextFallback b c = none := by
      unfold branchNextFallback
      split <;> simp_all
    rw [hfb]
    have hnext' : least ((maskBits b.mask).filter (c < ·)) = none := by
      rw [← nextSetBit_eq_least_gt]
      exact hnext
    have hspec := least_spec ((maskBits b.mask).filter (c < ·))
    rw [hnext'] at hspec
    have hempty : (maskBits b.mask).filter (c < ·) = ∅ := hspec
    intro x hx
    rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
    have hmem : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) ∈ maskBits b.mask := by
      rw [mem_maskBits_iff, b.mask_spec, hxch]
      rfl
    have hnotgt : ¬ c < ⟨x / 2 ^ (C * h), hxidx⟩ := by
      intro hgt
      have hfilt : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) ∈
          (maskBits b.mask).filter (c < ·) := Finset.mem_filter.mpr ⟨hmem, hgt⟩
      simp [hempty] at hfilt
    have hle_q : x / 2 ^ (C * h) ≤ c.val := by
      rw [Fin.lt_def] at hnotgt
      dsimp only at hnotgt
      omega
    have hcval : c.val = k / 2 ^ (C * h) := rfl
    by_cases hcx : x / 2 ^ (C * h) = c.val
    · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
      rw [hceq] at hxch
      have hle_rem := hno_in chx hxch (x % 2 ^ (C * h)) hxrem
      have hxdm := Nat.div_add_mod x (2 ^ (C * h))
      rw [hcx] at hxdm
      omega
    · exact le_of_lt (div_lt_imp_lt_mul_shift hm (by omega))
  · have hnext' : least ((maskBits b.mask).filter (c < ·)) = some c' := by
      rw [← nextSetBit_eq_least_gt]
      exact hnext
    have hspec := least_spec ((maskBits b.mask).filter (c < ·))
    rw [hnext'] at hspec
    rcases hspec with ⟨hc'_filt, hc'_min⟩
    rcases Finset.mem_filter.mp hc'_filt with ⟨hc'_mem, hc_lt_c'⟩
    have hc'_bit : b.mask.getLsbD c'.val = true := mem_maskBits_iff.mp hc'_mem
    have hc'_some : (b.children c').isSome = true := (b.mask_spec c').symm.trans hc'_bit
    set ch' := (b.children c').get hc'_some
    have hfb : branchNextFallback b c = some (c'.val * 2 ^ (C * h) + minKey ch') := by
      unfold branchNextFallback
      split
      · rename_i hnone
        rw [hnext] at hnone
        cases hnone
      · rename_i c'' hsome
        rw [hnext] at hsome
        injection hsome with hEq
        subst hEq
        rfl
    rw [hfb]
    have hmin_spec := minKey_spec ch'
    have hmin_lt : minKey ch' < 2 ^ (C * h) := by
      rcases Option.isSome_iff_exists.mp hmin_spec.1 with ⟨v, hv⟩
      exact find_eq_some_lt ch' hv
    have ha_div : (c'.val * 2 ^ (C * h) + minKey ch') / 2 ^ (C * h) = c'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hmin_lt, Nat.add_zero]
    have ha_mod : (c'.val * 2 ^ (C * h) + minKey ch') % 2 ^ (C * h) = minKey ch' := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmin_lt]
    refine ⟨?_, ?_, ?_⟩
    · rw [find_branch_isSome_iff]
      refine ⟨by rw [ha_div]; exact c'.isLt, ch', ?_, by rw [ha_mod]; exact hmin_spec.1⟩
      have hc'eq : (⟨(c'.val * 2 ^ (C * h) + minKey ch') / 2 ^ (C * h),
          by rw [ha_div]; exact c'.isLt⟩ : Fin (2 ^ C)) = c' := Fin.ext ha_div
      rw [hc'eq]
      exact (Option.some_get hc'_some).symm
    · exact div_lt_imp_lt_mul_shift hm (by rw [ha_div]; exact Nat.succ_le_of_lt hc_lt_c')
    · intro x hx hkx
      rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
      have hcval : c.val = k / 2 ^ (C * h) := rfl
      have hgt_c : c < ⟨x / 2 ^ (C * h), hxidx⟩ := by
        rw [Fin.lt_def]
        by_contra hnot
        by_cases hcx : x / 2 ^ (C * h) = c.val
        · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
          rw [hceq] at hxch
          have hle_rem := hno_in chx hxch (x % 2 ^ (C * h)) hxrem
          have hxdm := Nat.div_add_mod x (2 ^ (C * h))
          rw [hcx] at hxdm
          omega
        · have := div_lt_imp_lt_mul_shift hm
            (show x / 2 ^ (C * h) + 1 ≤ k / 2 ^ (C * h) by dsimp only at hnot; omega)
          omega
      have hmem : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) ∈
          (maskBits b.mask).filter (c < ·) := by
        refine Finset.mem_filter.mpr ⟨?_, hgt_c⟩
        rw [mem_maskBits_iff, b.mask_spec, hxch]
        rfl
      have hc'_le : c' ≤ ⟨x / 2 ^ (C * h), hxidx⟩ := hc'_min _ hmem
      by_cases heq : c'.val = x / 2 ^ (C * h)
      · have hc'eq : c' = ⟨x / 2 ^ (C * h), hxidx⟩ := Fin.ext heq
        have hch_eq : ch' = chx := by
          have h1 : b.children c' = some ch' := (Option.some_get hc'_some).symm
          rw [hc'eq, hxch] at h1
          exact Option.some.inj h1.symm
        have hle_rem : minKey ch' ≤ x % 2 ^ (C * h) := by
          rw [← hch_eq] at hxrem
          exact hmin_spec.2 (x % 2 ^ (C * h)) hxrem
        have hxdm := Nat.div_add_mod x (2 ^ (C * h))
        have : c'.val * 2 ^ (C * h) = 2 ^ (C * h) * (x / 2 ^ (C * h)) := by
          rw [heq, Nat.mul_comm]
        omega
      · exact le_of_lt (div_lt_imp_lt_mul_shift hm
          (by rw [ha_div]; have : c'.val ≤ x / 2 ^ (C * h) := hc'_le; omega))

private theorem branchPrevFallback_spec {h : ℕ} (b : TrieBranch C (TrieNode C β h))
    {k : ℕ} (hidx : k / 2 ^ (C * h) < 2 ^ C)
    (hno_in : ∀ ch, b.children ⟨k / 2 ^ (C * h), hidx⟩ = some ch →
      ∀ r, (find ch r).isSome → k % 2 ^ (C * h) ≤ r) :
    match branchPrevFallback b ⟨k / 2 ^ (C * h), hidx⟩ with
    | none => ∀ x, (find (h := h + 1) b x).isSome → k ≤ x
    | some a => (find (h := h + 1) b a).isSome ∧ a < k ∧
        ∀ x, (find (h := h + 1) b x).isSome → x < k → x ≤ a := by
  have hm : 0 < 2 ^ (C * h) := by positivity
  set c : Fin (2 ^ C) := ⟨k / 2 ^ (C * h), hidx⟩
  have hdm : 2 ^ (C * h) * c.val + k % 2 ^ (C * h) = k := Nat.div_add_mod k (2 ^ (C * h))
  rcases Option.eq_none_or_eq_some (prevSetBit b.mask c) with hprev | ⟨c', hprev⟩
  · have hfb : branchPrevFallback b c = none := by
      unfold branchPrevFallback
      split <;> simp_all
    rw [hfb]
    have hprev' : ∀ x ∈ maskBits b.mask, c ≤ x := by
      rw [← predecessor_eq_none_iff, ← prevSetBit_eq_predecessor]
      exact hprev
    intro x hx
    rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
    have hmem : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) ∈ maskBits b.mask := by
      rw [mem_maskBits_iff, b.mask_spec, hxch]
      rfl
    have hcle : c ≤ ⟨x / 2 ^ (C * h), hxidx⟩ := hprev' _ hmem
    have hcle_val : c.val ≤ x / 2 ^ (C * h) := hcle
    have hcval : c.val = k / 2 ^ (C * h) := rfl
    by_cases hcx : x / 2 ^ (C * h) = c.val
    · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
      rw [hceq] at hxch
      have hle_rem := hno_in chx hxch (x % 2 ^ (C * h)) hxrem
      have hxdm := Nat.div_add_mod x (2 ^ (C * h))
      rw [hcx] at hxdm
      omega
    · exact le_of_lt (div_lt_imp_lt_mul_shift hm (by omega))
  · have hprev' : c' ∈ maskBits b.mask ∧ c' < c ∧
        ∀ x ∈ maskBits b.mask, x < c → x ≤ c' := by
      rw [← predecessor_eq_some_iff, ← prevSetBit_eq_predecessor]
      exact hprev
    rcases hprev' with ⟨hc'_mem, hc'_lt_c, hc'_max⟩
    have hc'_bit : b.mask.getLsbD c'.val = true := mem_maskBits_iff.mp hc'_mem
    have hc'_some : (b.children c').isSome = true := (b.mask_spec c').symm.trans hc'_bit
    set ch' := (b.children c').get hc'_some
    have hfb : branchPrevFallback b c = some (c'.val * 2 ^ (C * h) + maxKey ch') := by
      unfold branchPrevFallback
      split
      · rename_i hnone
        rw [hprev] at hnone
        cases hnone
      · rename_i c'' hsome
        rw [hprev] at hsome
        injection hsome with hEq
        subst hEq
        rfl
    rw [hfb]
    have hmax_spec := maxKey_spec ch'
    have hmax_lt : maxKey ch' < 2 ^ (C * h) := by
      rcases Option.isSome_iff_exists.mp hmax_spec.1 with ⟨v, hv⟩
      exact find_eq_some_lt ch' hv
    have ha_div : (c'.val * 2 ^ (C * h) + maxKey ch') / 2 ^ (C * h) = c'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hmax_lt, Nat.add_zero]
    have ha_mod : (c'.val * 2 ^ (C * h) + maxKey ch') % 2 ^ (C * h) = maxKey ch' := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax_lt]
    refine ⟨?_, ?_, ?_⟩
    · rw [find_branch_isSome_iff]
      refine ⟨by rw [ha_div]; exact c'.isLt, ch', ?_, by rw [ha_mod]; exact hmax_spec.1⟩
      have hc'eq : (⟨(c'.val * 2 ^ (C * h) + maxKey ch') / 2 ^ (C * h),
          by rw [ha_div]; exact c'.isLt⟩ : Fin (2 ^ C)) = c' := Fin.ext ha_div
      rw [hc'eq]
      exact (Option.some_get hc'_some).symm
    · exact div_lt_imp_lt_mul_shift hm (by rw [ha_div]; exact Nat.succ_le_of_lt hc'_lt_c)
    · intro x hx hxk
      rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
      have hcval : c.val = k / 2 ^ (C * h) := rfl
      have hlt_c : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) < c := by
        rw [Fin.lt_def]
        by_contra hnot
        by_cases hcx : x / 2 ^ (C * h) = c.val
        · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
          rw [hceq] at hxch
          have hle_rem := hno_in chx hxch (x % 2 ^ (C * h)) hxrem
          have hxdm := Nat.div_add_mod x (2 ^ (C * h))
          rw [hcx] at hxdm
          omega
        · have := div_lt_imp_lt_mul_shift hm
            (show k / 2 ^ (C * h) + 1 ≤ x / 2 ^ (C * h) by dsimp only at hnot; omega)
          omega
      have hmem : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) ∈ maskBits b.mask := by
        rw [mem_maskBits_iff, b.mask_spec, hxch]
        rfl
      have hle_c' : ⟨x / 2 ^ (C * h), hxidx⟩ ≤ c' := hc'_max _ hmem hlt_c
      by_cases heq : x / 2 ^ (C * h) = c'.val
      · have hc'eq : c' = ⟨x / 2 ^ (C * h), hxidx⟩ := Fin.ext heq.symm
        have hch_eq : ch' = chx := by
          have h1 : b.children c' = some ch' := (Option.some_get hc'_some).symm
          rw [hc'eq, hxch] at h1
          exact Option.some.inj h1.symm
        have hle_rem : x % 2 ^ (C * h) ≤ maxKey ch' := by
          rw [← hch_eq] at hxrem
          exact hmax_spec.2 (x % 2 ^ (C * h)) hxrem
        have hxdm := Nat.div_add_mod x (2 ^ (C * h))
        have : c'.val * 2 ^ (C * h) = 2 ^ (C * h) * (x / 2 ^ (C * h)) := by
          rw [heq, Nat.mul_comm]
        omega
      · exact le_of_lt (div_lt_imp_lt_mul_shift hm
          (by rw [ha_div]; have : x / 2 ^ (C * h) ≤ c'.val := hle_c'; omega))

/-- Correctness of bitmask-driven `TrieNode.nextKey`: returns `some a` iff `a` is the least key
stored in `t` strictly greater than `k`, and `none` iff no stored key exceeds `k`. -/
theorem nextKey_spec : ∀ {h : ℕ} (t : TrieNode C β h) (k : ℕ),
    match nextKey t k with
    | none => ∀ x, (find t x).isSome → x ≤ k
    | some a => (find t a).isSome ∧ k < a ∧ ∀ x, (find t x).isSome → k < x → a ≤ x
  | 0, _, k => by
    simp only [nextKey]
    intro x hx
    simp only [find] at hx
    split_ifs at hx with h0
    · omega
    · simp at hx
  | h + 1, b, k => by
    simp only [nextKey]
    split_ifs with hidx
    · have hm : 0 < 2 ^ (C * h) := by positivity
      set c : Fin (2 ^ C) := ⟨k / 2 ^ (C * h), hidx⟩
      have hdm : 2 ^ (C * h) * c.val + k % 2 ^ (C * h) = k := Nat.div_add_mod k (2 ^ (C * h))
      cases hchild : b.children c with
      | none =>
        exact branchNextFallback_spec b hidx (fun _ hsome ↦ by rw [hchild] at hsome; cases hsome)
      | some ch =>
        dsimp only
        have ih := nextKey_spec ch (k % 2 ^ (C * h))
        cases hch_next : nextKey ch (k % 2 ^ (C * h)) with
        | none =>
          dsimp only
          rw [hch_next] at ih
          exact branchNextFallback_spec b hidx (fun ch' hsome ↦ by
            rw [hchild] at hsome
            injection hsome with hEq
            subst hEq
            exact ih)
        | some r =>
          dsimp only
          rw [hch_next] at ih
          rcases ih with ⟨hr_in, hr_gt, hr_min⟩
          have hr_lt : r < 2 ^ (C * h) := by
            rcases Option.isSome_iff_exists.mp hr_in with ⟨v, hv⟩
            exact find_eq_some_lt ch hv
          have hcval : c.val = k / 2 ^ (C * h) := rfl
          rw [← hcval]
          have ha_div : (c.val * 2 ^ (C * h) + r) / 2 ^ (C * h) = c.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have ha_mod : (c.val * 2 ^ (C * h) + r) % 2 ^ (C * h) = r := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          refine ⟨?_, ?_, ?_⟩
          · apply (find_branch_isSome_iff b (c.val * 2 ^ (C * h) + r)).mpr
            refine ⟨by rw [ha_div]; exact c.isLt, ch, ?_, by rw [ha_mod]; exact hr_in⟩
            have hceq : (⟨(c.val * 2 ^ (C * h) + r) / 2 ^ (C * h),
                by rw [ha_div]; exact c.isLt⟩ : Fin (2 ^ C)) = c := Fin.ext ha_div
            rw [hceq]
            exact hchild
          · have : c.val * 2 ^ (C * h) = 2 ^ (C * h) * c.val := Nat.mul_comm _ _
            omega
          · intro x hx hkx
            rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
            have hxdm := Nat.div_add_mod x (2 ^ (C * h))
            by_cases hcx : x / 2 ^ (C * h) = c.val
            · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
              rw [hceq, hchild] at hxch
              injection hxch with hch_eq
              subst hch_eq
              have hxrem_gt : k % 2 ^ (C * h) < x % 2 ^ (C * h) := by
                have : 2 ^ (C * h) * (x / 2 ^ (C * h)) = 2 ^ (C * h) * c.val := by rw [hcx]
                omega
              have hle := hr_min (x % 2 ^ (C * h)) hxrem hxrem_gt
              have : c.val * 2 ^ (C * h) = 2 ^ (C * h) * (x / 2 ^ (C * h)) := by
                rw [hcx, Nat.mul_comm]
              omega
            · have hgt : c.val < x / 2 ^ (C * h) := by
                by_contra hnot
                have := div_lt_imp_lt_mul_shift hm
                  (show x / 2 ^ (C * h) + 1 ≤ k / 2 ^ (C * h) by omega)
                omega
              exact le_of_lt (div_lt_imp_lt_mul_shift hm (by rw [ha_div]; omega))
    · intro x hx
      rcases Option.isSome_iff_exists.mp hx with ⟨v, hv⟩
      have hxlt := find_eq_some_lt (h := h + 1) b hv
      have hpow : 2 ^ (C * (h + 1)) = 2 ^ C * 2 ^ (C * h) := by
        rw [← Nat.pow_add]
        congr 1
        ring
      have hge : 2 ^ C * 2 ^ (C * h) ≤ k := by
        have hdm := Nat.div_add_mod k (2 ^ (C * h))
        have h1 : 2 ^ C ≤ k / 2 ^ (C * h) := by omega
        have hmul : 2 ^ C * 2 ^ (C * h) ≤ (k / 2 ^ (C * h)) * 2 ^ (C * h) :=
          Nat.mul_le_mul_right _ h1
        have : (k / 2 ^ (C * h)) * 2 ^ (C * h) = 2 ^ (C * h) * (k / 2 ^ (C * h)) :=
          Nat.mul_comm _ _
        omega
      omega

/-- Correctness of bitmask-driven `TrieNode.prevKey`: returns `some a` iff `a` is the greatest key
stored in `t` strictly smaller than `k`, and `none` iff no stored key is smaller than `k`. -/
theorem prevKey_spec : ∀ {h : ℕ} (t : TrieNode C β h) (k : ℕ),
    match prevKey t k with
    | none => ∀ x, (find t x).isSome → k ≤ x
    | some a => (find t a).isSome ∧ a < k ∧ ∀ x, (find t x).isSome → x < k → x ≤ a
  | 0, _, k => by
    simp only [prevKey]
    split_ifs with hk
    · refine ⟨by simp [find]; rfl, hk, fun x hx _ ↦ ?_⟩
      simp only [find] at hx
      split_ifs at hx with hx0
      · omega
      · simp at hx
    · intro x hx
      simp only [find] at hx
      split_ifs at hx with hx0
      · omega
      · simp at hx
  | h + 1, b, k => by
    simp only [prevKey]
    split_ifs with hidx
    · have hm : 0 < 2 ^ (C * h) := by positivity
      set c : Fin (2 ^ C) := ⟨k / 2 ^ (C * h), hidx⟩
      have hdm : 2 ^ (C * h) * c.val + k % 2 ^ (C * h) = k := Nat.div_add_mod k (2 ^ (C * h))
      cases hchild : b.children c with
      | none =>
        exact branchPrevFallback_spec b hidx (fun _ hsome ↦ by rw [hchild] at hsome; cases hsome)
      | some ch =>
        dsimp only
        have ih := prevKey_spec ch (k % 2 ^ (C * h))
        cases hch_prev : prevKey ch (k % 2 ^ (C * h)) with
        | none =>
          dsimp only
          rw [hch_prev] at ih
          exact branchPrevFallback_spec b hidx (fun ch' hsome ↦ by
            rw [hchild] at hsome
            injection hsome with hEq
            subst hEq
            exact ih)
        | some r =>
          dsimp only
          rw [hch_prev] at ih
          rcases ih with ⟨hr_in, hr_lt_rem, hr_max⟩
          have hr_lt : r < 2 ^ (C * h) := by
            rcases Option.isSome_iff_exists.mp hr_in with ⟨v, hv⟩
            exact find_eq_some_lt ch hv
          have hcval : c.val = k / 2 ^ (C * h) := rfl
          rw [← hcval]
          have ha_div : (c.val * 2 ^ (C * h) + r) / 2 ^ (C * h) = c.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have ha_mod : (c.val * 2 ^ (C * h) + r) % 2 ^ (C * h) = r := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          refine ⟨?_, ?_, ?_⟩
          · apply (find_branch_isSome_iff b (c.val * 2 ^ (C * h) + r)).mpr
            refine ⟨by rw [ha_div]; exact c.isLt, ch, ?_, by rw [ha_mod]; exact hr_in⟩
            have hceq : (⟨(c.val * 2 ^ (C * h) + r) / 2 ^ (C * h),
                by rw [ha_div]; exact c.isLt⟩ : Fin (2 ^ C)) = c := Fin.ext ha_div
            rw [hceq]
            exact hchild
          · have : c.val * 2 ^ (C * h) = 2 ^ (C * h) * c.val := Nat.mul_comm _ _
            omega
          · intro x hx hxk
            rcases (find_branch_isSome_iff b x).mp hx with ⟨hxidx, chx, hxch, hxrem⟩
            have hxdm := Nat.div_add_mod x (2 ^ (C * h))
            by_cases hcx : x / 2 ^ (C * h) = c.val
            · have hceq : (⟨x / 2 ^ (C * h), hxidx⟩ : Fin (2 ^ C)) = c := Fin.ext hcx
              rw [hceq, hchild] at hxch
              injection hxch with hch_eq
              subst hch_eq
              have hxrem_lt : x % 2 ^ (C * h) < k % 2 ^ (C * h) := by
                have : 2 ^ (C * h) * (x / 2 ^ (C * h)) = 2 ^ (C * h) * c.val := by rw [hcx]
                omega
              have hle := hr_max (x % 2 ^ (C * h)) hxrem hxrem_lt
              have : c.val * 2 ^ (C * h) = 2 ^ (C * h) * (x / 2 ^ (C * h)) := by
                rw [hcx, Nat.mul_comm]
              omega
            · have hlt : x / 2 ^ (C * h) < c.val := by
                by_contra hnot
                have := div_lt_imp_lt_mul_shift hm
                  (show k / 2 ^ (C * h) + 1 ≤ x / 2 ^ (C * h) by omega)
                omega
              exact le_of_lt (div_lt_imp_lt_mul_shift hm (by rw [ha_div]; omega))
    · have hms := maxKey_spec (h := h + 1) b
      have hmax_lt : maxKey (h := h + 1) b < 2 ^ (C * (h + 1)) := by
        rcases Option.isSome_iff_exists.mp hms.1 with ⟨v, hv⟩
        exact find_eq_some_lt (h := h + 1) b hv
      have hpow : 2 ^ (C * (h + 1)) = 2 ^ C * 2 ^ (C * h) := by
        rw [← Nat.pow_add]
        congr 1
        ring
      have hge : 2 ^ C * 2 ^ (C * h) ≤ k := by
        have hdm := Nat.div_add_mod k (2 ^ (C * h))
        have h1 : 2 ^ C ≤ k / 2 ^ (C * h) := by omega
        have hmul : 2 ^ C * 2 ^ (C * h) ≤ (k / 2 ^ (C * h)) * 2 ^ (C * h) :=
          Nat.mul_le_mul_right _ h1
        have : (k / 2 ^ (C * h)) * 2 ^ (C * h) = 2 ^ (C * h) * (k / 2 ^ (C * h)) :=
          Nat.mul_comm _ _
        omega
      exact ⟨hms.1, by omega, fun x hx _ ↦ hms.2 x hx⟩

/-- Exact count of internal nodes in `t : TrieNode C β h` (not counting post-leaves). -/
def internalNodeCount : ∀ {h : ℕ}, TrieNode C β h → ℕ
  | 0, _ => 0
  | _ + 1, b =>
    1 + ∑ c : Fin (2 ^ C),
      match b.children c with
      | none => 0
      | some ch => internalNodeCount ch

/-- The finite set of all keys stored in `t : TrieNode C β h`. -/
def keySet : ∀ {h : ℕ}, TrieNode C β h → Finset ℕ
  | 0, _ => {0}
  | h + 1, b =>
    Finset.univ.biUnion fun c : Fin (2 ^ C) ↦
      match b.children c with
      | none => ∅
      | some ch => (keySet ch).image (fun r ↦ c.val * 2 ^ (C * h) + r)

/-- Membership in `keySet t` is equivalent to `(find t k).isSome`. -/
theorem mem_keySet_iff : ∀ {h : ℕ} (t : TrieNode C β h) (k : ℕ),
    k ∈ keySet t ↔ (find t k).isSome
  | 0, _, k => by
    simp only [keySet, find, Finset.mem_singleton]
    split_ifs with hk
    · simp [hk]
      rfl
    · simp [hk]
  | h + 1, b, k => by
    simp only [keySet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩
      cases hch : b.children c with
      | none => simp [hch] at hc
      | some ch =>
        simp only [hch, Finset.mem_image] at hc
        rcases hc with ⟨r, hr, rfl⟩
        have hr_some := (mem_keySet_iff ch r).mp hr
        rcases Option.isSome_iff_exists.mp hr_some with ⟨v, hv⟩
        have hr_lt := find_eq_some_lt ch hv
        have hdiv : (c.val * 2 ^ (C * h) + r) / 2 ^ (C * h) = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
        have hmod : (c.val * 2 ^ (C * h) + r) % 2 ^ (C * h) = r := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [find, hdiv, c.isLt, ↓reduceDIte, hmod]
        have : (⟨c.val, c.isLt⟩ : Fin (2 ^ C)) = c := rfl
        rw [this, hch]
        exact hr_some
    · intro hfind
      simp only [find] at hfind
      split_ifs at hfind with hidx
      · cases hch : b.children ⟨k / 2 ^ (C * h), hidx⟩ with
        | none => simp [hch] at hfind
        | some ch =>
          simp only [hch] at hfind
          refine ⟨⟨k / 2 ^ (C * h), hidx⟩, ?_⟩
          simp only [hch, Finset.mem_image]
          refine ⟨k % 2 ^ (C * h), (mem_keySet_iff ch _).mpr hfind, ?_⟩
          have hdm := Nat.div_add_mod k (2 ^ (C * h))
          rw [Nat.mul_comm] at hdm
          exact hdm
      · simp at hfind

/-- Exact internal node count equals the sum of distinct prefix cardinalities across levels
`0, ..., h - 1`. -/
theorem internalNodeCount_eq_sum_prefixes : ∀ {h : ℕ} (t : TrieNode C β h),
    internalNodeCount t =
      ∑ i ∈ Finset.range h, ((keySet t).image (fun k ↦ k / 2 ^ (C * (h - i)))).card
  | 0, _ => by simp [internalNodeCount]
  | h + 1, b => by
    simp only [internalNodeCount, Finset.sum_range_succ']
    have h0 : ((keySet (h := h + 1) b).image (fun k ↦ k / 2 ^ (C * (h + 1 - 0)))).card = 1 := by
      have hne : (keySet (h := h + 1) b).Nonempty := by
        have hms := minKey_spec (h := h + 1) b
        exact ⟨_, (mem_keySet_iff (h := h + 1) b _).mpr hms.1⟩
      have hEq : (keySet (h := h + 1) b).image (fun k ↦ k / 2 ^ (C * (h + 1 - 0))) = {0} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hs := (mem_keySet_iff (h := h + 1) b _).mp hk
          rcases Option.isSome_iff_exists.mp hs with ⟨v, hv⟩
          exact Nat.div_eq_of_lt (find_eq_some_lt (h := h + 1) b hv)
        · rintro rfl
          rcases hne with ⟨k, hk⟩
          have hs := (mem_keySet_iff (h := h + 1) b _).mp hk
          rcases Option.isSome_iff_exists.mp hs with ⟨v, hv⟩
          exact ⟨k, hk, Nat.div_eq_of_lt (find_eq_some_lt (h := h + 1) b hv)⟩
      rw [hEq, Finset.card_singleton]
    rw [h0, Nat.add_comm 1]
    congr 1
    have hstep : ∀ i ∈ Finset.range h,
        ((keySet (h := h + 1) b).image (fun k ↦ k / 2 ^ (C * (h + 1 - (i + 1))))).card =
        ∑ c : Fin (2 ^ C),
          match b.children c with
          | none => 0
          | some ch => ((keySet ch).image (fun r ↦ r / 2 ^ (C * (h - i)))).card := by
      intro i hi
      have hi_lt : i < h := Finset.mem_range.mp hi
      have hsub : h + 1 - (i + 1) = h - i := by omega
      rw [hsub]
      have hbi : (keySet (h := h + 1) b).image (fun k ↦ k / 2 ^ (C * (h - i))) =
          Finset.univ.biUnion fun c : Fin (2 ^ C) ↦
            match b.children c with
            | none => ∅
            | some ch =>
              ((keySet ch).image (fun r ↦ r / 2 ^ (C * (h - i)))).image
                (fun q ↦ c.val * 2 ^ (C * i) + q) := by
        ext x
        simp only [keySet, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, ⟨c, hc⟩, rfl⟩
          refine ⟨c, ?_⟩
          cases hch : b.children c with
          | none => simp [hch] at hc
          | some ch =>
            simp only [hch, Finset.mem_image] at hc ⊢
            rcases hc with ⟨r, hr, rfl⟩
            refine ⟨r / 2 ^ (C * (h - i)), ⟨r, hr, rfl⟩, ?_⟩
            have hpow : 2 ^ (C * h) = 2 ^ (C * i) * 2 ^ (C * (h - i)) := by
              rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hi_lt)]
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (c.val * 2 ^ (C * i)),
              Nat.mul_add_div (by positivity)]
        · rintro ⟨c, hc⟩
          cases hch : b.children c with
          | none => simp [hch] at hc
          | some ch =>
            simp only [hch, Finset.mem_image] at hc
            rcases hc with ⟨q, ⟨r, hr, rfl⟩, rfl⟩
            refine ⟨c.val * 2 ^ (C * h) + r,
              ⟨c, by simp only [hch, Finset.mem_image]; exact ⟨r, hr, rfl⟩⟩, ?_⟩
            have hpow : 2 ^ (C * h) = 2 ^ (C * i) * 2 ^ (C * (h - i)) := by
              rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hi_lt)]
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (c.val * 2 ^ (C * i)),
              Nat.mul_add_div (by positivity)]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        cases hch : b.children c with
        | none => simp
        | some ch =>
          exact Finset.card_image_of_injective _ (fun a b hab ↦ by omega)
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        cases h1 : b.children c₁ with
        | none => simp [h1] at hx₁
        | some ch₁ =>
          cases h2 : b.children c₂ with
          | none => simp [h2] at hx₂
          | some ch₂ =>
            simp only [h1, Finset.mem_image] at hx₁
            simp only [h2, Finset.mem_image] at hx₂
            rcases hx₁ with ⟨q₁, ⟨r₁, hr₁, rfl⟩, rfl⟩
            rcases hx₂ with ⟨q₂, ⟨r₂, hr₂, rfl⟩, heq⟩
            rcases Option.isSome_iff_exists.mp ((mem_keySet_iff ch₁ r₁).mp hr₁) with ⟨v₁, hv₁⟩
            rcases Option.isSome_iff_exists.mp ((mem_keySet_iff ch₂ r₂).mp hr₂) with ⟨v₂, hv₂⟩
            have hr₁_lt := find_eq_some_lt ch₁ hv₁
            have hr₂_lt := find_eq_some_lt ch₂ hv₂
            have hq₁_lt : r₁ / 2 ^ (C * (h - i)) < 2 ^ (C * i) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, ← Nat.mul_add,
                Nat.add_sub_of_le (le_of_lt hi_lt)]
              exact hr₁_lt
            have hq₂_lt : r₂ / 2 ^ (C * (h - i)) < 2 ^ (C * i) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, ← Nat.mul_add,
                Nat.add_sub_of_le (le_of_lt hi_lt)]
              exact hr₂_lt
            have hc_eq : c₁.val = c₂.val := by
              have hd₁ : (c₁.val * 2 ^ (C * i) + r₁ / 2 ^ (C * (h - i))) / 2 ^ (C * i) =
                  c₁.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq₁_lt,
                  Nat.add_zero]
              have hd₂ : (c₂.val * 2 ^ (C * i) + r₂ / 2 ^ (C * (h - i))) / 2 ^ (C * i) =
                  c₂.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq₂_lt,
                  Nat.add_zero]
              rw [← hd₁, ← hd₂, heq]
            exact hne (Fin.ext hc_eq)
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    cases hch : b.children c with
    | none => simp
    | some ch => exact internalNodeCount_eq_sum_prefixes ch

end TrieNode

/-- An uncompressed `glass` trie (`main.tex:206-265`) storing `K`-bit keys (`< 2 ^ K`) with
chunk width `C` and height `L = trieHeight K C`. -/
structure GlassTrie (K C : ℕ) (β : Type*) where
  /-- Optional root node (`none` iff the trie is empty). -/
  root : Option (TrieNode C β (trieHeight K C))
  /-- All keys stored in the trie are valid `K`-bit keys (`< 2 ^ K`). -/
  keys_lt : ∀ t, root = some t → ∀ k, (TrieNode.find t k).isSome → k < 2 ^ K

namespace GlassTrie

variable {K C : ℕ} {β : Type*}

/-- Look up key `k` in a `GlassTrie`. -/
def find (g : GlassTrie K C β) (k : ℕ) : Option β :=
  match g.root with
  | none => none
  | some t => TrieNode.find t k

/-- The finite set of keys stored in `g`. -/
def dom (g : GlassTrie K C β) : Finset ℕ :=
  match g.root with
  | none => ∅
  | some t => TrieNode.keySet t

/-- Conversion of `g` to its abstract `OrderedMap ℕ β`. -/
def toOrderedMap (g : GlassTrie K C β) : OrderedMap ℕ β where
  dom := g.dom
  lookup := g.find
  mem_dom_iff_isSome := fun k ↦ by
    unfold dom find
    cases g.root with
    | none => simp
    | some t => exact TrieNode.mem_keySet_iff t k

/-- Minimum key in `g`, via bitmask traversal of `TrieNode`. -/
def minKey (g : GlassTrie K C β) : Option ℕ :=
  g.root.map TrieNode.minKey

/-- Maximum key in `g`, via bitmask traversal of `TrieNode`. -/
def maxKey (g : GlassTrie K C β) : Option ℕ :=
  g.root.map TrieNode.maxKey

/-- Strict successor of `k` in `g`, via `nextSetBit` (`(-2) <<< i`) bitmask traversal. -/
def nextKey (g : GlassTrie K C β) (k : ℕ) : Option ℕ :=
  match g.root with
  | none => none
  | some t => TrieNode.nextKey t k

/-- Strict predecessor of `k` in `g`, via `prevSetBit` (`(1 <<< i) - 1`) bitmask traversal. -/
def prevKey (g : GlassTrie K C β) (k : ℕ) : Option ℕ :=
  match g.root with
  | none => none
  | some t => TrieNode.prevKey t k

/-- Number of internal nodes in `g`. -/
def internalNodeCount (g : GlassTrie K C β) : ℕ :=
  match g.root with
  | none => 0
  | some t => TrieNode.internalNodeCount t

/-- `GlassTrie.minKey` agrees with `OrderedMap.minKey` (`Cslib.DataStructure.OrderedSet.least`). -/
theorem minKey_eq (g : GlassTrie K C β) : g.minKey = g.toOrderedMap.minKey := by
  unfold minKey
  cases hr : g.root with
  | none =>
    simp only [Option.map_none]
    symm
    rw [OrderedMap.minKey_eq_none_iff]
    simp [toOrderedMap, dom, hr]
  | some t =>
    simp only [Option.map_some]
    symm
    rw [OrderedMap.minKey_eq_some_iff]
    have hspec := TrieNode.minKey_spec t
    refine ⟨?_, fun b hb ↦ ?_⟩
    · simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hspec.1
    · have hb' : (TrieNode.find t b).isSome := by
        simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
      exact hspec.2 b hb'

/-- `GlassTrie.maxKey` agrees with `OrderedMap.maxKey`
(`Cslib.DataStructure.OrderedSet.greatest`). -/
theorem maxKey_eq (g : GlassTrie K C β) : g.maxKey = g.toOrderedMap.maxKey := by
  unfold maxKey
  cases hr : g.root with
  | none =>
    simp only [Option.map_none]
    symm
    rw [OrderedMap.maxKey_eq_none_iff]
    simp [toOrderedMap, dom, hr]
  | some t =>
    simp only [Option.map_some]
    symm
    rw [OrderedMap.maxKey_eq_some_iff]
    have hspec := TrieNode.maxKey_spec t
    refine ⟨?_, fun b hb ↦ ?_⟩
    · simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hspec.1
    · have hb' : (TrieNode.find t b).isSome := by
        simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
      exact hspec.2 b hb'

/-- `GlassTrie.nextKey` agrees with `OrderedMap.nextKey`. -/
theorem nextKey_eq (g : GlassTrie K C β) (k : ℕ) : g.nextKey k = g.toOrderedMap.nextKey k := by
  unfold nextKey
  cases hr : g.root with
  | none =>
    dsimp only
    symm
    rw [OrderedMap.nextKey_eq_none_iff]
    simp [toOrderedMap, dom, hr]
  | some t =>
    dsimp only
    have hspec := TrieNode.nextKey_spec t k
    cases hn : TrieNode.nextKey t k with
    | none =>
      rw [hn] at hspec
      symm
      rw [OrderedMap.nextKey_eq_none_iff]
      intro b hb
      have hb' : (TrieNode.find t b).isSome := by
        simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
      exact hspec b hb'
    | some a =>
      rw [hn] at hspec
      symm
      rw [OrderedMap.nextKey_eq_some_iff]
      refine ⟨?_, hspec.2.1, fun b hb hkb ↦ ?_⟩
      · simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hspec.1
      · have hb' : (TrieNode.find t b).isSome := by
          simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
        exact hspec.2.2 b hb' hkb

/-- `GlassTrie.prevKey` agrees with `OrderedMap.prevKey`
(`Cslib.DataStructure.OrderedSet.predecessor`). -/
theorem prevKey_eq (g : GlassTrie K C β) (k : ℕ) : g.prevKey k = g.toOrderedMap.prevKey k := by
  unfold prevKey
  cases hr : g.root with
  | none =>
    dsimp only
    symm
    rw [OrderedMap.prevKey_eq_none_iff]
    simp [toOrderedMap, dom, hr]
  | some t =>
    dsimp only
    have hspec := TrieNode.prevKey_spec t k
    cases hp : TrieNode.prevKey t k with
    | none =>
      rw [hp] at hspec
      symm
      rw [OrderedMap.prevKey_eq_none_iff]
      intro b hb
      have hb' : (TrieNode.find t b).isSome := by
        simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
      exact hspec b hb'
    | some a =>
      rw [hp] at hspec
      symm
      rw [OrderedMap.prevKey_eq_some_iff]
      refine ⟨?_, hspec.2.1, fun b hb hbk ↦ ?_⟩
      · simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hspec.1
      · have hb' : (TrieNode.find t b).isSome := by
          simpa [toOrderedMap, dom, hr, TrieNode.mem_keySet_iff] using hb
        exact hspec.2.2 b hb' hbk

/-- End-to-end capacity bound for any genuine `GlassTrie K C β` (`main.tex:364-394`):
its exact `internalNodeCount` never exceeds `capacityBound K C g.dom.card`. -/
theorem internalNodeCount_le_capacityBound (hK : 0 < K) (hC : 0 < C) (g : GlassTrie K C β) :
    g.internalNodeCount ≤ capacityBound K C g.dom.card := by
  unfold internalNodeCount dom
  cases hr : g.root with
  | none => exact Nat.zero_le _
  | some t =>
    dsimp only
    rw [TrieNode.internalNodeCount_eq_sum_prefixes t]
    have hkeys : ∀ k ∈ TrieNode.keySet t, k < 2 ^ K := fun k hk ↦
      g.keys_lt t hr k ((TrieNode.mem_keySet_iff t k).mp hk)
    exact totalInternalNodes_le_capacityBound hK hC (TrieNode.keySet t) hkeys

private def mkBinaryBranch {h : ℕ} (c0 c1 : Option (TrieNode 1 ℕ h))
    (hne : c0.isSome ∨ c1.isSome) : TrieNode 1 ℕ (h + 1) :=
  { mask := (if c0.isSome then 1 else 0) + (if c1.isSome then 2 else 0)
    children := fun c ↦ if c.val = 0 then c0 else c1
    mask_spec := fun c ↦ by
      cases c0 <;> cases c1 <;> fin_cases c <;> simp
    mask_ne_zero := by
      cases c0 <;> cases c1
      · simp at hne
      · simp
      · simp
      · simp }

/-- Non-degenerate witness on the paper's Figure 2 trie (`K = 4, C = 1`, keys `0000 = 0`,
`0100 = 4`, `1010 = 10`; `main.tex:214-258`): verifies bitmask-driven `minKey`, `maxKey`,
`nextKey`, `prevKey`, and exact internal node count `9 ≤ capacityBound 4 1 3 = 9`. -/
theorem glassTrie_witness :
    ∃ g : GlassTrie 4 1 ℕ,
      g.minKey = some 0 ∧ g.maxKey = some 10 ∧
      g.nextKey 0 = some 4 ∧ g.prevKey 10 = some 4 ∧
      g.internalNodeCount = 9 ∧ g.internalNodeCount ≤ capacityBound 4 1 g.dom.card := by
  let n000 : TrieNode 1 ℕ 1 := mkBinaryBranch (h := 0) (some (100 : ℕ)) none (Or.inl rfl)
  let n00 : TrieNode 1 ℕ 2 := mkBinaryBranch (some n000) none (Or.inl rfl)
  let n010 : TrieNode 1 ℕ 1 := mkBinaryBranch (h := 0) (some (200 : ℕ)) none (Or.inl rfl)
  let n01 : TrieNode 1 ℕ 2 := mkBinaryBranch (some n010) none (Or.inl rfl)
  let n0 : TrieNode 1 ℕ 3 := mkBinaryBranch (some n00) (some n01) (Or.inl rfl)
  let n101 : TrieNode 1 ℕ 1 := mkBinaryBranch (h := 0) (some (300 : ℕ)) none (Or.inl rfl)
  let n10 : TrieNode 1 ℕ 2 := mkBinaryBranch none (some n101) (Or.inr rfl)
  let n1 : TrieNode 1 ℕ 3 := mkBinaryBranch (some n10) none (Or.inl rfl)
  let rootNode : TrieNode 1 ℕ 4 := mkBinaryBranch (some n0) (some n1) (Or.inl rfl)
  let g : GlassTrie 4 1 ℕ :=
    { root := some rootNode
      keys_lt := fun t ht k hk ↦ by
        injection ht with hEq
        subst hEq
        rcases Option.isSome_iff_exists.mp hk with ⟨v, hv⟩
        exact TrieNode.find_eq_some_lt rootNode hv }
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, g.internalNodeCount_le_capacityBound (by decide) (by decide)⟩
  · have h : g.minKey = some (TrieNode.minKey rootNode) := rfl
    rw [h]
    have h0 : (TrieNode.find rootNode 0).isSome := by decide
    have hmin := TrieNode.minKey_spec rootNode
    have hle : TrieNode.minKey rootNode ≤ 0 := hmin.2 0 h0
    have heq : TrieNode.minKey rootNode = 0 := by omega
    rw [heq]
  · have h : g.maxKey = some (TrieNode.maxKey rootNode) := rfl
    rw [h]
    have h10 : (TrieNode.find rootNode 10).isSome := by decide
    have hmax := TrieNode.maxKey_spec rootNode
    have hge : 10 ≤ TrieNode.maxKey rootNode := hmax.2 10 h10
    have hlt : TrieNode.maxKey rootNode < 16 := by
      rcases Option.isSome_iff_exists.mp hmax.1 with ⟨v, hv⟩
      exact TrieNode.find_eq_some_lt rootNode hv
    have hall : ∀ k < 16, (TrieNode.find rootNode k).isSome → k ≤ 10 := by decide
    have hle : TrieNode.maxKey rootNode ≤ 10 := hall _ hlt hmax.1
    have heq : TrieNode.maxKey rootNode = 10 := by omega
    rw [heq]
  · rw [g.nextKey_eq, OrderedMap.nextKey_eq_some_iff]
    have h4 : 4 ∈ g.toOrderedMap.dom := by
      change 4 ∈ TrieNode.keySet rootNode
      rw [TrieNode.mem_keySet_iff]
      decide
    refine ⟨h4, by decide, fun b hb h0b ↦ ?_⟩
    have hbf : (TrieNode.find rootNode b).isSome := by
      have hb' : b ∈ TrieNode.keySet rootNode := hb
      exact (TrieNode.mem_keySet_iff rootNode b).mp hb'
    have hblt : b < 16 := by
      rcases Option.isSome_iff_exists.mp hbf with ⟨v, hv⟩
      exact TrieNode.find_eq_some_lt rootNode hv
    have hall : ∀ k < 16, (TrieNode.find rootNode k).isSome → 0 < k → 4 ≤ k := by decide
    exact hall b hblt hbf h0b
  · rw [g.prevKey_eq, OrderedMap.prevKey_eq_some_iff]
    have h4 : 4 ∈ g.toOrderedMap.dom := by
      change 4 ∈ TrieNode.keySet rootNode
      rw [TrieNode.mem_keySet_iff]
      decide
    refine ⟨h4, by decide, fun b hb hb10 ↦ ?_⟩
    have hbf : (TrieNode.find rootNode b).isSome := by
      have hb' : b ∈ TrieNode.keySet rootNode := hb
      exact (TrieNode.mem_keySet_iff rootNode b).mp hb'
    have hblt : b < 16 := by
      rcases Option.isSome_iff_exists.mp hbf with ⟨v, hv⟩
      exact TrieNode.find_eq_some_lt rootNode hv
    have hall : ∀ k < 16, (TrieNode.find rootNode k).isSome → k < 10 → k ≤ 4 := by decide
    exact hall b hblt hbf hb10
  · decide

end GlassTrie

end Papers.arxiv_2506_13991
