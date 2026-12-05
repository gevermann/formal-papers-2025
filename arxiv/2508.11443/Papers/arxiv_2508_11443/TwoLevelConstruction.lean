module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Henrich Due, Martin Elsman, Troels
   Henriksen, "Towards Efficient Hash Maps in Functional Array Languages", arXiv:2508.11443,
   https://arxiv.org/abs/2508.11443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table
public import Papers.arxiv_2508_11443.Vocabulary
import Mathlib.Data.Finset.Card

/-!
# Two-Level Hash Set & Hash Map Construction (`arXiv:2508.11443`, Section 2.2)

Formalizes the two-level hash set construction (`main.tex:340-373`), its well-formedness and
collision-freedom properties, the flat-array membership test with index clamping
`arr[min (s - 1) (h a)] = a`, the extension to key-value hash maps, and the exact correspondence
with `Cslib.DataStructure.Dictionary.PerfectHashing`.

## Main definitions

* `Papers.arxiv_2508_11443.HashConstruction`: level-1 and level-2 hash seeds `(const, consts)`.
* `Papers.arxiv_2508_11443.levelOneHash`, `levelOneCounts`, `levelOneShape`,
  `levelOneOffsets`, `tableSize`, `twoLevelHash`: the two-level hash function `h`
  (`main.tex:348-353`).
* `Papers.arxiv_2508_11443.IsWellFormed`, `IsCollisionFree`: properties (1)--(2)
  (`main.tex:355-360`).
* `Papers.arxiv_2508_11443.hashSetArray`, `hashSetMember`: flat-array hash set
  (`main.tex:365-370`).
* `Papers.arxiv_2508_11443.hashMapArrays`, `hashMapLookup`: key-value hash map
  (`main.tex:371-372`).
* `Papers.arxiv_2508_11443.toPerfectHashingFamily`, `toPerfectHashingDescription`: bridge to
  `Cslib.DataStructure.Dictionary.PerfectHashing`.

## Main results

* `Papers.arxiv_2508_11443.isWellFormed_of_nonempty`: property (1) holds unconditionally for
  every non-empty key list.
* `Papers.arxiv_2508_11443.isCollisionFree_iff_secondary_injOn`: property (2) holds iff each
  non-empty bucket's secondary hash is injective on that bucket.
* `Papers.arxiv_2508_11443.hashSetMember_eq_decide_mem`: exact correctness of the clamped flat
  array membership test for every element of the universe.
* `Papers.arxiv_2508_11443.hashMapLookup_eq_some_iff`: exact correctness of key-value lookup.
* `Papers.arxiv_2508_11443.toPerfectHashing_slot_eq`,
  `Papers.arxiv_2508_11443.toPerfectHashing_runLookup_eq_hashSetMember`: exact correspondence
  with `Cslib.DataStructure.Dictionary.PerfectHashing`.
-/

public section

namespace Papers.arxiv_2508_11443

open Cslib.DataStructure.Dictionary

/-! ### Core construction (`main.tex:341-360`) -/

/-- A two-level hash set construction `(const, consts)` (`main.tex:345`), parameterized over a
generic seed type `Seed` (instantiated to `Fin c → ℕ` for `[c]Int` constants). -/
@[ext]
structure HashConstruction (Seed : Type*) where
  /-- Level-1 hash seed `const`. -/
  const : Seed
  /-- Level-2 hash seeds `consts`, one per bucket. -/
  consts : List Seed

/-- Level-1 hash function `g k = (hash const k) mod n` (`main.tex:350`). -/
def levelOneHash {Seed α : Type*} (hash : Seed → α → ℕ) (n : ℕ) (const : Seed) (k : α) : ℕ :=
  hash const k % n

/-- Equation lemma for `levelOneHash`: `levelOneHash hash n const k = hash const k % n`. -/
theorem levelOneHash_eq_mod {Seed α : Type*} (hash : Seed → α → ℕ) (n : ℕ) (const : Seed)
    (k : α) : levelOneHash hash n const k = hash const k % n := by rfl

/-- Range bound for `levelOneHash`: when `0 < n`, `levelOneHash hash n const k < n`. -/
theorem levelOneHash_lt {Seed α : Type*} (hash : Seed → α → ℕ) {n : ℕ} (hn : 0 < n)
    (const : Seed) (k : α) : levelOneHash hash n const k < n :=
  Nat.mod_lt _ hn

/-- Bucket sizes `hist n (map g K) (rep n 1)` (`main.tex:351`). -/
def levelOneCounts {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed) (keys : List α) :
    List ℕ :=
  hist keys.length (keys.map (levelOneHash hash keys.length const)) (List.replicate keys.length 1)

/-- Squared bucket sizes `shape = map (· ^ 2) (hist n (map g K) (rep n 1))` (`main.tex:351`). -/
def levelOneShape {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed) (keys : List α) :
    List ℕ :=
  (levelOneCounts hash const keys).map (· ^ 2)

/-- Bucket block start offsets `offsets = presum shape` (`main.tex:352`). -/
def levelOneOffsets {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed) (keys : List α) :
    List ℕ :=
  presum (levelOneShape hash const keys)

/-- Total flat table size `s = sum shape` (`main.tex:358`). -/
def tableSize {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed) (keys : List α) : ℕ :=
  (levelOneShape hash const keys).sum

/-- Two-level hash function `h k = offsets[g k] + (hash consts[g k] k mod shape[g k])`
(`main.tex:349`). When `g k` is out of bounds (only possible when `keys = []`) or `consts` is
short, falls back to `hc.const`; for any `k ∈ keys` with `hc.consts.length = keys.length`,
both `g k < keys.length` and `shape[g k] ≥ 1` hold. -/
def twoLevelHash {Seed α : Type*} (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) (k : α) : ℕ :=
  let g := levelOneHash hash keys.length hc.const k
  let sh := levelOneShape hash hc.const keys
  let off := levelOneOffsets hash hc.const keys
  off.getD g 0 + hash (hc.consts.getD g hc.const) k % sh.getD g 0

/-- Property (1) of a well-formed hash set construction (`main.tex:358`):
`{h k | k ∈ K} ⊆ {0, ..., s - 1}`. -/
def IsWellFormed {Seed α : Type*} (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) : Prop :=
  ∀ k ∈ keys, twoLevelHash hash keys hc k < tableSize hash hc.const keys

/-- Property (2) of a collision-free hash set construction (`main.tex:359`):
`|{h k | k ∈ K}| = |K|`. -/
def IsCollisionFree {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) : Prop :=
  (keys.toFinset.image (twoLevelHash hash keys hc)).card = keys.toFinset.card

@[simp]
theorem levelOneCounts_length {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (keys : List α) : (levelOneCounts hash const keys).length = keys.length := by
  simp [levelOneCounts]

@[simp]
theorem levelOneShape_length {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (keys : List α) : (levelOneShape hash const keys).length = keys.length := by
  simp [levelOneShape]

@[simp]
theorem levelOneOffsets_length {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (keys : List α) : (levelOneOffsets hash const keys).length = keys.length := by
  simp [levelOneOffsets]

/-- Entry `j` of `levelOneCounts` counts how many positions in `keys` hash to bucket `j`. -/
theorem levelOneCounts_getElem {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (keys : List α) {j : ℕ} (hj : j < keys.length) :
    (levelOneCounts hash const keys)[j]'(by simpa using hj) =
      (keys.map (levelOneHash hash keys.length const)).count j := by
  have h1 := hist_rep_one_getElem keys.length (keys.map (levelOneHash hash keys.length const)) hj
  simp only [List.length_map] at h1
  exact h1

/-- Entry `j` of `levelOneShape` is the square of bucket `j`'s count. -/
theorem levelOneShape_getElem {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (keys : List α) {j : ℕ} (hj : j < keys.length) :
    (levelOneShape hash const keys)[j]'(by simpa using hj) =
      ((keys.map (levelOneHash hash keys.length const)).count j) ^ 2 := by
  simp only [levelOneShape, List.getElem_map, levelOneCounts_getElem hash const keys hj]

/-- For a duplicate-free key list, bucket `j`'s count equals the cardinality of the filtered
`Finset`. -/
theorem levelOneCounts_getElem_eq_card_filter {Seed α : Type*} [DecidableEq α]
    (hash : Seed → α → ℕ) (const : Seed) {keys : List α} (hnd : keys.Nodup)
    {j : ℕ} (hj : j < keys.length) :
    (levelOneCounts hash const keys)[j]'(by simpa using hj) =
      (keys.toFinset.filter fun k ↦ levelOneHash hash keys.length const k = j).card := by
  rw [levelOneCounts_getElem hash const keys hj, List.count_eq_length_filter]
  have hfil : (keys.map (levelOneHash hash keys.length const)).filter (· == j) =
      (keys.filter fun k ↦ levelOneHash hash keys.length const k == j).map
        (levelOneHash hash keys.length const) := by
    rw [List.filter_map]
    rfl
  rw [hfil, List.length_map, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext k
  simp

/-- Any key `k ∈ keys` lands in a bucket with positive count (hence positive squared size). -/
theorem levelOneShape_pos_of_mem {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    {keys : List α} {k : α} (hk : k ∈ keys) :
    0 < (levelOneShape hash const keys)[levelOneHash hash keys.length const k]'(by
      rw [levelOneShape_length]
      exact levelOneHash_lt hash (List.length_pos_of_mem hk) const k) := by
  have hpos : 0 < keys.length := List.length_pos_of_mem hk
  have hg : levelOneHash hash keys.length const k < keys.length := levelOneHash_lt hash hpos const k
  rw [levelOneShape_getElem hash const keys hg]
  have hmem : levelOneHash hash keys.length const k ∈
      keys.map (levelOneHash hash keys.length const) :=
    List.mem_map.mpr ⟨k, hk, rfl⟩
  have hc : 0 < (keys.map (levelOneHash hash keys.length const)).count
      (levelOneHash hash keys.length const k) := List.count_pos_iff.mpr hmem
  exact Nat.pow_pos hc

/-- Unfolding `twoLevelHash` cleanly on any key `k` when `keys ≠ []`. -/
theorem twoLevelHash_eq_of_ne_nil {Seed α : Type*} (hash : Seed → α → ℕ) {keys : List α}
    (hne : keys ≠ []) (hc : HashConstruction Seed) (k : α) :
    let g := levelOneHash hash keys.length hc.const k
    have hg : g < keys.length := levelOneHash_lt hash (List.length_pos_iff.mpr hne) hc.const k
    twoLevelHash hash keys hc k =
      (levelOneOffsets hash hc.const keys)[g]'(by simpa using hg) +
        hash (hc.consts.getD g hc.const) k %
          (levelOneShape hash hc.const keys)[g]'(by simpa using hg) := by
  intro g hg
  have hg_sh : g < (levelOneShape hash hc.const keys).length := by simpa using hg
  have hg_off : g < (levelOneOffsets hash hc.const keys).length := by simpa using hg
  simp only [twoLevelHash, g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_sh,
    List.getElem?_eq_getElem hg_off, Option.getD_some]

/-- For every `k ∈ keys`, `twoLevelHash` lies strictly inside bucket `g k`'s interval
`[offsets[g k], offsets[g k] + shape[g k])`. -/
theorem twoLevelHash_lt_offset_add_shape {Seed α : Type*} (hash : Seed → α → ℕ) {keys : List α}
    (hc : HashConstruction Seed) {k : α} (hk : k ∈ keys) :
    let g := levelOneHash hash keys.length hc.const k
    have hg : g < keys.length := levelOneHash_lt hash (List.length_pos_of_mem hk) hc.const k
    twoLevelHash hash keys hc k <
      (levelOneOffsets hash hc.const keys)[g]'(by simpa using hg) +
        (levelOneShape hash hc.const keys)[g]'(by simpa using hg) := by
  intro g hg
  have hne : keys ≠ [] := List.ne_nil_of_mem hk
  rw [twoLevelHash_eq_of_ne_nil hash hne hc k]
  have hsh : 0 < (levelOneShape hash hc.const keys)[g]'(by simpa using hg) :=
    levelOneShape_pos_of_mem hash hc.const hk
  exact Nat.add_lt_add_left (Nat.mod_lt _ hsh) _

/-- **Property (1) (`main.tex:358`)**: every hash set construction for a non-empty key list is
automatically well-formed (`{h k | k ∈ K} ⊆ {0, ..., s - 1}`). -/
theorem isWellFormed_of_nonempty {Seed α : Type*} (hash : Seed → α → ℕ) {keys : List α}
    (hc : HashConstruction Seed) : IsWellFormed hash keys hc := by
  intro k hk
  have hg : levelOneHash hash keys.length hc.const k < keys.length :=
    Nat.mod_lt _ (List.length_pos_of_mem hk)
  have hlt := twoLevelHash_lt_offset_add_shape hash hc hk
  have hle := presum_getElem_add_le_sum (levelOneShape hash hc.const keys) (by simpa using hg)
  exact lt_of_lt_of_le hlt hle

/-- Eliminate `IsWellFormed` on any key `k ∈ keys`. -/
theorem IsWellFormed.lt {Seed α : Type*} {hash : Seed → α → ℕ} {keys : List α}
    {hc : HashConstruction Seed} (h : IsWellFormed hash keys hc) {k : α} (hk : k ∈ keys) :
    twoLevelHash hash keys hc k < tableSize hash hc.const keys :=
  h k hk

/-- A non-empty key list always has strictly positive total table size `s = sum shape > 0`. -/
theorem tableSize_pos_of_nonempty {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    {keys : List α} (hne : keys ≠ []) : 0 < tableSize hash const keys := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil keys hne
  have h := isWellFormed_of_nonempty hash (⟨const, []⟩ : HashConstruction Seed) k hk
  exact Nat.zero_lt_of_lt h

/-- Property (2) (`main.tex:359`) is equivalent to injectivity of `twoLevelHash` on `keys`. -/
theorem isCollisionFree_iff_injOn {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    (keys : List α) (hc : HashConstruction Seed) :
    IsCollisionFree hash keys hc ↔ Set.InjOn (twoLevelHash hash keys hc) {k | k ∈ keys} := by
  unfold IsCollisionFree
  rw [Finset.card_image_iff]
  constructor
  · intro hinj x hx y hy hxy
    exact hinj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy
  · intro hinj x hx y hy hxy
    exact hinj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- **Per-bucket injectivity characterization**: `IsCollisionFree` holds iff for every bucket
`j < keys.length`, the secondary hash `k ↦ hash consts[j] k % shape[j]` is injective on the keys
in bucket `j`. -/
theorem isCollisionFree_iff_secondary_injOn {Seed α : Type*} [DecidableEq α]
    (hash : Seed → α → ℕ) {keys : List α} (hne : keys ≠ []) (hc : HashConstruction Seed) :
    IsCollisionFree hash keys hc ↔
      ∀ (j : ℕ) (hj : j < keys.length),
        Set.InjOn
          (fun k ↦ hash (hc.consts.getD j hc.const) k %
            (levelOneShape hash hc.const keys)[j]'(by simpa using hj))
          {k | k ∈ keys ∧ levelOneHash hash keys.length hc.const k = j} := by
  rw [isCollisionFree_iff_injOn]
  constructor
  · intro hinj j hj x hx y hy hsec
    refine hinj hx.1 hy.1 ?_
    rw [twoLevelHash_eq_of_ne_nil hash hne hc x, twoLevelHash_eq_of_ne_nil hash hne hc y]
    simp only [hx.2, hy.2]
    exact congrArg _ hsec
  · intro hsec x hx y hy hxy
    have hlt_bucket : ∀ {u v : α}, u ∈ keys →
        levelOneHash hash keys.length hc.const u < levelOneHash hash keys.length hc.const v →
        twoLevelHash hash keys hc u < twoLevelHash hash keys hc v := by
      intro u v hu hlt
      have hgv : levelOneHash hash keys.length hc.const v < keys.length :=
        Nat.mod_lt _ (List.length_pos_of_mem hu)
      have h1 := twoLevelHash_lt_offset_add_shape hash hc hu
      have h2 := presum_getElem_add_le_of_lt (levelOneShape hash hc.const keys) hlt
        (by simpa using hgv)
      have h3 : (levelOneOffsets hash hc.const keys)[levelOneHash hash keys.length hc.const v]'(
            by simpa using hgv) ≤ twoLevelHash hash keys hc v := by
        rw [twoLevelHash_eq_of_ne_nil hash hne hc v]
        exact Nat.le_add_right _ _
      exact lt_of_lt_of_le h1 (le_trans h2 h3)
    rcases lt_trichotomy (levelOneHash hash keys.length hc.const x)
        (levelOneHash hash keys.length hc.const y) with hlt | heq | hgt
    · exact absurd hxy (Nat.ne_of_lt (hlt_bucket hx hlt))
    · have hgx : levelOneHash hash keys.length hc.const x < keys.length :=
        Nat.mod_lt _ (List.length_pos_of_mem hx)
      refine hsec (levelOneHash hash keys.length hc.const x) hgx ⟨hx, rfl⟩ ⟨hy, heq.symm⟩ ?_
      rw [twoLevelHash_eq_of_ne_nil hash hne hc x, twoLevelHash_eq_of_ne_nil hash hne hc y] at hxy
      simp only [← heq] at hxy
      exact Nat.add_left_cancel hxy
    · exact absurd hxy.symm (Nat.ne_of_lt (hlt_bucket hy hgt))

/-! ### Hash set array and membership test (`main.tex:365-370`) -/

/-- Flat array `arr` of size `s = sum shape` storing each `k ∈ keys` at index `h k` and filling
unused cells with `k₀ ∈ keys` (`main.tex:365-366`). -/
def hashSetArray {Seed α : Type*} (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) (k₀ : α) : List α :=
  scatter (List.replicate (tableSize hash hc.const keys) k₀)
    (keys.map (twoLevelHash hash keys hc)) keys

@[simp]
theorem hashSetArray_length {Seed α : Type*} (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) (k₀ : α) :
    (hashSetArray hash keys hc k₀).length = tableSize hash hc.const keys := by
  simp [hashSetArray]

/-- Clamped flat-array membership test `arr[min (s - 1) (h a)] = a` (`main.tex:368-369`). -/
def hashSetMember {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ) (keys : List α)
    (hc : HashConstruction Seed) (k₀ a : α) : Bool :=
  let s := tableSize hash hc.const keys
  let arr := hashSetArray hash keys hc k₀
  let idx := min (s - 1) (twoLevelHash hash keys hc a)
  decide (arr.getD idx k₀ = a)

/-- **Membership test correctness (`main.tex:368-370`)**: for any non-empty duplicate-free key list
`keys`, filler key `k₀ ∈ keys`, and collision-free construction `hc`, testing
`arr[min (s - 1) (h a)] = a` decides `a ∈ keys` for every `a` in the universe. -/
theorem hashSetMember_eq_decide_mem {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    {keys : List α} (hne : keys ≠ []) (hnd : keys.Nodup) {hc : HashConstruction Seed}
    (hcf : IsCollisionFree hash keys hc) {k₀ : α} (hk₀ : k₀ ∈ keys) (a : α) :
    hashSetMember hash keys hc k₀ a = decide (a ∈ keys) := by
  have hs : 0 < tableSize hash hc.const keys := tableSize_pos_of_nonempty hash hc.const hne
  have hwf : IsWellFormed hash keys hc := isWellFormed_of_nonempty hash hc
  have hinj := (isCollisionFree_iff_injOn hash keys hc).mp hcf
  have hid_nodup : (keys.map (twoLevelHash hash keys hc)).Nodup :=
    hnd.map_on fun x hx y hy hxy ↦ hinj hx hy hxy
  unfold hashSetMember
  dsimp only
  set s := tableSize hash hc.const keys
  set arr := hashSetArray hash keys hc k₀
  set idx := min (s - 1) (twoLevelHash hash keys hc a)
  have hidx_lt : idx < arr.length := by
    rw [hashSetArray_length]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
  by_cases ha : a ∈ keys
  · have hha : twoLevelHash hash keys hc a < s := hwf a ha
    have hidx_eq : idx = twoLevelHash hash keys hc a := Nat.min_eq_right (Nat.le_sub_one_of_lt hha)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hget_map : (keys.map (twoLevelHash hash keys hc))[k]'(by simpa using hk) =
        twoLevelHash hash keys hc keys[k] := by simp
    have hsc := scatter_getElem_of_nodup (List.replicate s k₀)
      (keys.map (twoLevelHash hash keys hc)) keys (by simp) hid_nodup (by simpa using hk)
      (by simpa [hget_map] using hha)
    have harr_eq : arr[idx]'hidx_lt = keys[k] := by
      simp only [arr, hashSetArray, hidx_eq]
      simpa [hget_map] using hsc
    simp [harr_eq, ha]
  · have hmem_arr : arr[idx]'hidx_lt ∈ keys := by
      have hm := mem_scatter (List.getElem_mem hidx_lt)
      rcases hm with hrep | hkeys
      · rw [List.mem_replicate] at hrep
        exact hrep.2 ▸ hk₀
      · exact hkeys
    have hne_a : arr[idx]'hidx_lt ≠ a := fun heq ↦ ha (heq ▸ hmem_arr)
    simp [ha, hne_a]

/-! ### Hash map extension (`main.tex:371-372`) -/

/-- Paired key and value arrays for a static two-level hash map (`main.tex:371-372`). -/
def hashMapArrays {Seed α β : Type*} (hash : Seed → α → ℕ) (kvs : List (α × β))
    (hc : HashConstruction Seed) (k₀ : α) (v₀ : β) : List α × List β :=
  let keys := kvs.map Prod.fst
  let vals := kvs.map Prod.snd
  let s := tableSize hash hc.const keys
  let idxs := keys.map (twoLevelHash hash keys hc)
  (scatter (List.replicate s k₀) idxs keys, scatter (List.replicate s v₀) idxs vals)

/-- Static two-level hash map lookup (`main.tex:371-372`): tests `keyArr[idx] = a` at
`idx = min (s - 1) (h a)` and returns `some valArr[idx]` on match or `none` otherwise. -/
def hashMapLookup {Seed α β : Type*} [DecidableEq α] (hash : Seed → α → ℕ) (kvs : List (α × β))
    (hc : HashConstruction Seed) (k₀ : α) (v₀ : β) (a : α) : Option β :=
  let keys := kvs.map Prod.fst
  let s := tableSize hash hc.const keys
  let (kArr, vArr) := hashMapArrays hash kvs hc k₀ v₀
  let idx := min (s - 1) (twoLevelHash hash keys hc a)
  if kArr.getD idx k₀ = a then some (vArr.getD idx v₀) else none

/-- **Hash map lookup correctness (`main.tex:371-372`)**: for any non-empty key-value list with
distinct keys, filler key `k₀ ∈ kvs.map Prod.fst`, and collision-free construction `hc`,
`hashMapLookup a = some v` iff `(a, v) ∈ kvs`. -/
theorem hashMapLookup_eq_some_iff {Seed α β : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    {kvs : List (α × β)} (hne : kvs ≠ []) (hnd : (kvs.map Prod.fst).Nodup)
    {hc : HashConstruction Seed} (hcf : IsCollisionFree hash (kvs.map Prod.fst) hc)
    {k₀ : α} (hk₀ : k₀ ∈ kvs.map Prod.fst) (v₀ : β) (a : α) (v : β) :
    hashMapLookup hash kvs hc k₀ v₀ a = some v ↔ (a, v) ∈ kvs := by
  set keys := kvs.map Prod.fst
  set vals := kvs.map Prod.snd
  have hne_k : keys ≠ [] := by simp [keys, hne]
  have hs : 0 < tableSize hash hc.const keys := tableSize_pos_of_nonempty hash hc.const hne_k
  have hwf : IsWellFormed hash keys hc := isWellFormed_of_nonempty hash hc
  have hinj := (isCollisionFree_iff_injOn hash keys hc).mp hcf
  have hid_nodup : (keys.map (twoLevelHash hash keys hc)).Nodup :=
    hnd.map_on fun x hx y hy hxy ↦ hinj hx hy hxy
  unfold hashMapLookup hashMapArrays
  dsimp only
  set s := tableSize hash hc.const keys
  set idxs := keys.map (twoLevelHash hash keys hc)
  set kArr := scatter (List.replicate s k₀) idxs keys
  set vArr := scatter (List.replicate s v₀) idxs vals
  set idx := min (s - 1) (twoLevelHash hash keys hc a)
  have hidx_k : idx < kArr.length := by
    simp only [kArr, scatter_length, List.length_replicate]
    omega
  have hidx_v : idx < vArr.length := by
    simp only [vArr, scatter_length, List.length_replicate]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_k, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_v, Option.getD_some]
  by_cases ha : a ∈ keys
  · obtain ⟨k, hk_keys, hget_k⟩ := List.mem_iff_getElem.mp ha
    have hk : k < kvs.length := by simpa [keys] using hk_keys
    have ha_eq : kvs[k].1 = a := by simpa [keys] using hget_k
    have hha : twoLevelHash hash keys hc a < s := hwf a ha
    have hidx_eq : idx = twoLevelHash hash keys hc a := Nat.min_eq_right (Nat.le_sub_one_of_lt hha)
    have hidxs_k : idxs[k]'(by simp [idxs, keys, hk]) = twoLevelHash hash keys hc a := by
      simp [idxs, keys, ha_eq]
    have hkArr_eq : kArr[idx]'hidx_k = a := by
      have hsc := scatter_getElem_of_nodup (List.replicate s k₀) idxs keys (by simp [idxs])
        hid_nodup (k := k) (by simp [idxs, keys, hk]) (by simpa [hidxs_k] using hha)
      simp only [kArr, hidx_eq]
      simpa [hidxs_k, keys, ha_eq] using hsc
    have hvArr_eq : vArr[idx]'hidx_v = kvs[k].2 := by
      have hsc := scatter_getElem_of_nodup (List.replicate s v₀) idxs vals
        (by simp [idxs, keys, vals]) hid_nodup (k := k) (by simp [idxs, keys, hk])
        (by simpa [hidxs_k] using hha)
      simp only [vArr, hidx_eq]
      simpa [hidxs_k, vals] using hsc
    rw [ite_eq_left hkArr_eq, Option.some.injEq, hvArr_eq]
    constructor
    · intro hv
      have hpair : (a, v) = kvs[k] := Prod.ext ha_eq.symm hv.symm
      rw [hpair]
      exact List.getElem_mem hk
    · intro hmem
      obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hmem
      have hj_fst : keys[j]'(by simp [keys, hj]) = keys[k]'(by simp [keys, hk]) := by
        simp [keys, hget_j, ha_eq]
      have hjk : j = k := (List.Nodup.getElem_inj_iff hnd).mp hj_fst
      subst hjk
      exact congrArg Prod.snd hget_j
  · have hmem_k : kArr[idx]'hidx_k ∈ keys := by
      rcases mem_scatter (List.getElem_mem hidx_k) with hrep | hks
      · rw [List.mem_replicate] at hrep
        exact hrep.2 ▸ hk₀
      · exact hks
    have hne_a : kArr[idx]'hidx_k ≠ a := fun heq ↦ ha (heq ▸ hmem_k)
    rw [ite_eq_right hne_a]
    simp only [reduceCtorEq, false_iff]
    intro hmem
    exact ha (List.mem_map.mpr ⟨(a, v), hmem, rfl⟩)

/-- Negative lookup corollary: `hashMapLookup a = none` iff `a` is not in the key list. -/
theorem hashMapLookup_eq_none_iff {Seed α β : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    {kvs : List (α × β)} (hne : kvs ≠ []) (hnd : (kvs.map Prod.fst).Nodup)
    {hc : HashConstruction Seed} (hcf : IsCollisionFree hash (kvs.map Prod.fst) hc)
    {k₀ : α} (hk₀ : k₀ ∈ kvs.map Prod.fst) (v₀ : β) (a : α) :
    hashMapLookup hash kvs hc k₀ v₀ a = none ↔ a ∉ kvs.map Prod.fst := by
  constructor
  · intro hnone hmem
    obtain ⟨⟨k, v⟩, hkv, rfl⟩ := List.mem_map.mp hmem
    have hsome := (hashMapLookup_eq_some_iff hash hne hnd hcf hk₀ v₀ k v).mpr hkv
    rw [hnone] at hsome
    cases hsome
  · intro hnot
    cases hres : hashMapLookup hash kvs hc k₀ v₀ a with
    | none => rfl
    | some v =>
      have hkv := (hashMapLookup_eq_some_iff hash hne hnd hcf hk₀ v₀ a v).mp hres
      exact absurd (List.mem_map.mpr ⟨(a, v), hkv, rfl⟩) hnot

/-! ### Bridge to `Cslib.DataStructure.Dictionary.PerfectHashing.Table` -/

/-- Package a seed distribution and `ℕ`-valued hash function into a range-indexed
`Cslib.DataStructure.Dictionary.PerfectHashing.Family` via modulo reduction `hash s x % (r + 1)`. -/
def toPerfectHashingFamily {Seed α : Type} (seedDist : PMF Seed) (hash : Seed → α → ℕ) :
    PerfectHashing.Family α where
  Seed _ := Seed
  seed _ := seedDist
  hash r s x := ⟨hash s x % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- Convert a `HashConstruction` for a non-empty key list into a
`Cslib.DataStructure.Dictionary.PerfectHashing.Description`. -/
def toPerfectHashingDescription {Seed α : Type} (seedDist : PMF Seed) (hash : Seed → α → ℕ)
    (keys : List α) (hc : HashConstruction Seed) :
    PerfectHashing.Description (toPerfectHashingFamily seedDist hash) where
  top := ⟨keys.length - 1, hc.const⟩
  secondary j :=
    ⟨(levelOneShape hash hc.const keys).getD j.val 0 - 1, hc.consts.getD j.val hc.const⟩

/-- Exact correspondence between the paper's `twoLevelHash` and
`Cslib.DataStructure.Dictionary.PerfectHashing.slot`: they differ by the exact header size
`keys.length + 1` (1 top cell + `keys.length` bucket header cells). -/
theorem toPerfectHashing_slot_eq {Seed α : Type} [DecidableEq α] (seedDist : PMF Seed)
    (hash : Seed → α → ℕ) {keys : List α} (hne : keys ≠ []) (hnd : keys.Nodup)
    (hc : HashConstruction Seed) {k : α} (hk : k ∈ keys) :
    PerfectHashing.slot (toPerfectHashingDescription seedDist hash keys hc) keys k =
      keys.length + 1 + twoLevelHash hash keys hc k := by
  set D := toPerfectHashingDescription seedDist hash keys hc
  have hpos : 0 < keys.length := List.length_pos_iff.mpr hne
  have hrange : D.top.range + 1 = keys.length := by
    change keys.length - 1 + 1 = keys.length
    omega
  have htop_val : ∀ x : α, (D.top.apply x : ℕ) = levelOneHash hash keys.length hc.const x := by
    intro x
    change hash hc.const x % (keys.length - 1 + 1) = hash hc.const x % keys.length
    rw [Nat.sub_add_cancel hpos]
  have hbucket_card : ∀ j : Fin (D.top.range + 1),
      (PerfectHashing.bucket D keys j).card =
        (levelOneCounts hash hc.const keys)[j.val]'(by simpa [hrange] using j.isLt) := by
    intro j
    have hj : j.val < keys.length := by simpa [hrange] using j.isLt
    rw [levelOneCounts_getElem_eq_card_filter hash hc.const hnd hj]
    unfold PerfectHashing.bucket
    congr 1
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hxj⟩
      exact ⟨hx, by rw [← htop_val, hxj]⟩
    · rintro ⟨hx, hxj⟩
      exact ⟨hx, Fin.ext (by rw [htop_val, hxj])⟩
  have hwidth : ∀ j : Fin (D.top.range + 1),
      PerfectHashing.width D keys j =
        (levelOneShape hash hc.const keys)[j.val]'(by simpa [hrange] using j.isLt) := by
    intro j
    have hj : j.val < keys.length := by simpa [hrange] using j.isLt
    have hsh_j : (levelOneShape hash hc.const keys)[j.val]'(by simpa using hj) =
        ((levelOneCounts hash hc.const keys)[j.val]'(by simpa using hj)) ^ 2 := by
      simp [levelOneShape]
    unfold PerfectHashing.width
    rw [hbucket_card j]
    by_cases h0 : (levelOneCounts hash hc.const keys)[j.val]'(by simpa using hj) = 0
    · simp [h0, hsh_j]
    · rw [ite_eq_right h0]
      change (levelOneShape hash hc.const keys).getD j.val 0 - 1 + 1 = _
      have hj_sh : j.val < (levelOneShape hash hc.const keys).length := by simpa using hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_sh, Option.getD_some]
      have hpos_sq : 0 < (levelOneShape hash hc.const keys)[j.val]'hj_sh := by
        rw [hsh_j]
        exact Nat.pow_pos (Nat.pos_of_ne_zero h0)
      omega
  have hgx_lt : levelOneHash hash keys.length hc.const k < keys.length :=
    Nat.mod_lt _ hpos
  have hoff : PerfectHashing.offset D keys (D.top.apply k) =
      keys.length + 1 +
        (levelOneOffsets hash hc.const keys)[levelOneHash hash keys.length hc.const k]'(
          by simpa using hgx_lt) := by
    unfold PerfectHashing.offset
    have hhdr : D.top.range + 2 = keys.length + 1 := by omega
    rw [hhdr]
    congr 1
    simp only [levelOneOffsets, presum_getElem, TauCeti.prefixSum_def]
    refine Finset.sum_bij (fun (i : Fin (D.top.range + 1)) _ ↦
        (⟨i.val, by simpa [levelOneShape_length, hrange] using i.isLt⟩ :
          Fin (levelOneShape hash hc.const keys).length)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Iio, Fin.lt_def, htop_val] at hi
      simp [hi]
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb_lt : b.val < D.top.range + 1 := by
        have h1 := b.isLt
        have h2 := levelOneShape_length hash hc.const keys
        omega
      refine ⟨⟨b.val, hb_lt⟩, ?_, Fin.ext rfl⟩
      simp [Finset.mem_Iio, Fin.lt_def, htop_val, hb]
    · intro i _
      exact hwidth i
  unfold PerfectHashing.slot
  rw [hoff, twoLevelHash_eq_of_ne_nil hash hne hc k, Nat.add_assoc]
  congr 2
  have hsh_pos : 0 < (levelOneShape hash hc.const keys)[
      levelOneHash hash keys.length hc.const k]'(by simpa using hgx_lt) :=
    levelOneShape_pos_of_mem hash hc.const hk
  have hval_k : (D.top.apply k : ℕ) = levelOneHash hash keys.length hc.const k := htop_val k
  change hash (hc.consts.getD (D.top.apply k : ℕ) hc.const) k %
    ((levelOneShape hash hc.const keys).getD (D.top.apply k : ℕ) 0 - 1 + 1) = _
  have hlt_sh : (D.top.apply k : ℕ) < (levelOneShape hash hc.const keys).length := by
    simpa [hval_k] using hgx_lt
  have hget_sh : (levelOneShape hash hc.const keys).getD (D.top.apply k : ℕ) 0 =
      (levelOneShape hash hc.const keys)[(D.top.apply k : ℕ)]'hlt_sh := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_sh, Option.getD_some]
  rw [hget_sh]
  simp only [hval_k]
  rw [Nat.sub_add_cancel hsh_pos]

/-- Every collision-free `HashConstruction` satisfies `PerfectHashing.SecondaryInjective`. -/
theorem toPerfectHashing_secondaryInjective_of_isCollisionFree {Seed α : Type} [DecidableEq α]
    (seedDist : PMF Seed) (hash : Seed → α → ℕ) {keys : List α} (hne : keys ≠ [])
    (hc : HashConstruction Seed) (hcf : IsCollisionFree hash keys hc) :
    PerfectHashing.SecondaryInjective
      (toPerfectHashingDescription seedDist hash keys hc) keys := by
  set D := toPerfectHashingDescription seedDist hash keys hc
  have hpos : 0 < keys.length := List.length_pos_iff.mpr hne
  have hrange : D.top.range + 1 = keys.length := by
    change keys.length - 1 + 1 = keys.length
    omega
  have hsec := (isCollisionFree_iff_secondary_injOn hash hne hc).mp hcf
  intro j x hx y hy hxy
  rw [Finset.mem_coe, PerfectHashing.mem_bucket] at hx hy
  have hj : j.val < keys.length := by simpa [hrange] using j.isLt
  have htop_eq : ∀ u : α, D.top.apply u = j → levelOneHash hash keys.length hc.const u = j.val := by
    intro u hu
    have hval := congrArg Fin.val hu
    change hash hc.const u % (keys.length - 1 + 1) = j.val at hval
    rw [Nat.sub_add_cancel hpos] at hval
    exact hval
  have hx_g := htop_eq x hx.2
  have hy_g := htop_eq y hy.2
  have hsh_pos : 0 < (levelOneShape hash hc.const keys)[j.val]'(by simpa using hj) := by
    simpa [hx_g] using levelOneShape_pos_of_mem hash hc.const hx.1
  have hval_xy := congrArg Fin.val hxy
  change hash (hc.consts.getD j.val hc.const) x %
      ((levelOneShape hash hc.const keys).getD j.val 0 - 1 + 1) =
    hash (hc.consts.getD j.val hc.const) y %
      ((levelOneShape hash hc.const keys).getD j.val 0 - 1 + 1) at hval_xy
  have hj_sh : j.val < (levelOneShape hash hc.const keys).length := by simpa using hj
  have hget_sh : (levelOneShape hash hc.const keys).getD j.val 0 =
      (levelOneShape hash hc.const keys)[j.val]'hj_sh := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_sh, Option.getD_some]
  rw [hget_sh, Nat.sub_add_cancel hsh_pos] at hval_xy
  exact hsec j.val hj ⟨hx.1, hx_g⟩ ⟨hy.1, hy_g⟩ hval_xy

/-- `PerfectHashing.runLookup` on the translated FKS memory agrees identically with the paper's
clamped flat-array membership test `hashSetMember`. -/
theorem toPerfectHashing_runLookup_eq_hashSetMember {Seed α : Type} [DecidableEq α]
    (seedDist : PMF Seed) (hash : Seed → α → ℕ) {keys : List α} (hne : keys ≠ [])
    (hnd : keys.Nodup) {hc : HashConstruction Seed} (hcf : IsCollisionFree hash keys hc)
    {k₀ : α} (hk₀ : k₀ ∈ keys) (a : α) :
    PerfectHashing.runLookup (toPerfectHashingFamily seedDist hash)
      (PerfectHashing.memory (toPerfectHashingDescription seedDist hash keys hc) keys) a =
      hashSetMember hash keys hc k₀ a := by
  rw [PerfectHashing.runLookup_memory
    (toPerfectHashing_secondaryInjective_of_isCollisionFree seedDist hash hne hc hcf),
    hashSetMember_eq_decide_mem hash hne hnd hcf hk₀]

/-! ### Non-degenerate concrete joint-hypothesis witness -/

/-- Non-degenerate concrete witness (3 distinct keys with a Level-1 bucket collision resolved at
Level 2) inhabiting `IsWellFormed`, `IsCollisionFree`, `hashSetMember_eq_decide_mem`, and
`hashMapLookup_eq_some_iff`. -/
theorem twoLevelConstruction_nonvacuity_witness :
    let hash : ℕ → ℕ → ℕ := fun c k ↦ c * k
    let kvs : List (ℕ × String) := [(0, "a"), (3, "b"), (1, "c")]
    let keys := kvs.map Prod.fst
    let hc : HashConstruction ℕ := ⟨1, [1, 1, 1]⟩
    IsWellFormed hash keys hc ∧ IsCollisionFree hash keys hc ∧
      hashSetMember hash keys hc 0 3 = true ∧ hashSetMember hash keys hc 0 2 = false ∧
      hashMapLookup hash kvs hc 0 "" 3 = some "b" ∧ hashMapLookup hash kvs hc 0 "" 2 = none := by
  intro hash kvs keys hc
  have hcf : IsCollisionFree hash keys hc := by
    rw [isCollisionFree_iff_secondary_injOn hash (by simp [keys, kvs])]
    intro j hj x hx y hy hsec
    have hsh0 : (levelOneShape hash hc.const keys)[0]'(by simp [keys, kvs]) = 4 := by
      rw [levelOneShape_getElem hash hc.const keys (by simp [keys, kvs])]
      decide
    have hsh1 : (levelOneShape hash hc.const keys)[1]'(by simp [keys, kvs]) = 1 := by
      rw [levelOneShape_getElem hash hc.const keys (by simp [keys, kvs])]
      decide
    have hx' : x = 0 ∨ x = 3 ∨ x = 1 := by simpa [keys, kvs] using hx.1
    have hy' : y = 0 ∨ y = 3 ∨ y = 1 := by simpa [keys, kvs] using hy.1
    have hgx : x % 3 = j := by simpa [levelOneHash, hash, hc, keys, kvs] using hx.2
    have hgy : y % 3 = j := by simpa [levelOneHash, hash, hc, keys, kvs] using hy.2
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · rfl
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [hc, hash, List.getD_cons_zero, hsh0] at hsec
      omega
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [hc, hash, List.getD_cons_zero, hsh0] at hsec
      omega
    · rfl
    · omega
    · omega
    · omega
    · rfl
  refine ⟨isWellFormed_of_nonempty hash hc, hcf, ?_, ?_, ?_, ?_⟩
  · rw [hashSetMember_eq_decide_mem hash (by simp [keys, kvs]) (by decide) hcf
      (by simp [keys, kvs])]
    decide
  · rw [hashSetMember_eq_decide_mem hash (by simp [keys, kvs]) (by decide) hcf
      (by simp [keys, kvs])]
    decide
  · exact (hashMapLookup_eq_some_iff hash (by simp [kvs]) (by decide) hcf
      (by simp [kvs]) "" 3 "b").mpr (by simp [kvs])
  · exact (hashMapLookup_eq_none_iff hash (by simp [kvs]) (by decide) hcf
      (by simp [kvs]) "" 2).mpr (by simp [kvs])

end Papers.arxiv_2508_11443
