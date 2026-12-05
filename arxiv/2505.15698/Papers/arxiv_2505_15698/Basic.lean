module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Foundations for Run-Length Compressed BWT, PLCP, and Long LEMs

Foundational definitions and structural lemmas for `arXiv:2505.15698` ("An Efficient Data Structure
and Algorithm for Long-Match Query in Run-Length Compressed BWT", Section 2, `main.tex:112-170`),
built directly on the upstream `Cslib.Algorithms.Lean.SuffixArray`,
`Cslib.Algorithms.Lean.BurrowsWheeler`, and `List.lcpLen` carriers.

All indices are `0`-based (`0, …, n - 1`), corresponding to `1`-based indices `1, …, n` in the
paper.

## Main definitions

* `Papers.arxiv_2505_15698.IsSentinelTerminated`: a nonempty text whose final symbol is strictly
  smaller than all preceding symbols (and therefore unique).
* `Papers.arxiv_2505_15698.saVal`, `isaVal`, `lcpVal`, `plcpVal`, `phi`, `phiInv`: the suffix
  array, inverse suffix array, LCP, permuted LCP, `φ`, and `φ⁻¹` functions on `0, …, n - 1`.
* `Papers.arxiv_2505_15698.runHeads`, `runTails`, `numRuns`: the run-length decomposition of the
  Burrows–Wheeler transform `bwtLast T`.
* `Papers.arxiv_2505_15698.MatchingStats`: matching statistics of a pattern `P` against `T`.
* `Papers.arxiv_2505_15698.IsMEM`, `IsLEM`, `IsLongLEM`: maximal exact matches, locally maximal
  exact matches, and `L`-long LEMs.

## Main results

* `Papers.arxiv_2505_15698.bwtMatrix_eq_map_rotate_suffixArray`: for sentinel-terminated texts,
  the sorted rotation matrix coincides with the suffix-array-ordered rotations.
* `Papers.arxiv_2505_15698.saVal_lfMap_eq`: `SA[LF[r]] = (SA[r] - 1) mod n`.
* `Papers.arxiv_2505_15698.lfMap_succ_of_same_char`: `LF` increments by `1` across adjacent rows
  in the same BWT run (Nishimoto–Tabei Lemma 3(i)).
* `Papers.arxiv_2505_15698.IsMEM.isLEM`: every MEM is a LEM (Section 4, `main.tex:295`).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*}

/-! ## Sentinel-terminated texts -/

/-- A text `T` is sentinel-terminated (`main.tex:115`) if it is nonempty and its last symbol `$`
is strictly smaller than every earlier symbol of `T` (so `$` occurs only at the final position). -/
structure IsSentinelTerminated [LinearOrder α] (T : List α) : Prop where
  /-- The text is nonempty. -/
  pos_length : 0 < T.length
  /-- The final sentinel character is strictly smaller than every earlier character. -/
  sentinel_lt : ∀ i (hi : i < T.length - 1), T[T.length - 1] < T[i]

section SentinelBWT

variable [LinearOrder α]

/-- The final sentinel character of a nonempty text `T`. -/
def sentinelChar (T : List α) (hT : IsSentinelTerminated T) : α :=
  T[T.length - 1]'(by have := hT.pos_length; omega)

/-- Suffix-array value `SA[r]` (`0`-based), built on `Cslib.Algorithms.Lean.SuffixArray`. -/
def saVal (T : List α) (r : ℕ) : ℕ := (suffixArray T)[r]!

/-- Inverse suffix-array value `ISA[j]` (`0`-based), built on `rankArray`. -/
def isaVal (T : List α) (j : ℕ) : ℕ := (rankArray T.length (suffixArray T))[j]!

/-- `LCP[r]` (`0`-based), built on `Cslib.Algorithms.Lean.SuffixArray.lcpArray`. -/
def lcpVal (T : List α) (r : ℕ) : ℕ := (lcpArray T (suffixArray T))[r]!

/-- Permuted LCP `PLCP[j] = LCP[ISA[j]]` (`0`-based, `main.tex:118`). -/
def plcpVal (T : List α) (j : ℕ) : ℕ := lcpVal T (isaVal T j)

/-- The `φ` permutation (`main.tex:118`): `φ(SA[r]) = SA[r - 1]` for `r > 0`, and
`φ(SA[0]) = SA[n - 1]`. -/
def phi (T : List α) (j : ℕ) : ℕ :=
  let r := isaVal T j
  if r = 0 then saVal T (T.length - 1) else saVal T (r - 1)

/-- The `φ⁻¹` permutation (`main.tex:118`): `φ⁻¹(SA[r]) = SA[r + 1]` for `r + 1 < n`, and
`φ⁻¹(SA[n - 1]) = SA[0]`. -/
def phiInv (T : List α) (j : ℕ) : ℕ :=
  let r := isaVal T j
  if r + 1 = T.length then saVal T 0 else saVal T (r + 1)

theorem length_suffixArray (T : List α) : (suffixArray T).length = T.length :=
  (isSuffixArray_suffixArray T).length_eq

theorem saVal_eq_getElem (T : List α) {r : ℕ} (hr : r < T.length) :
    saVal T r = (suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) :=
  getElem!_pos (suffixArray T) r (by rw [length_suffixArray]; exact hr)

theorem saVal_lt (T : List α) {r : ℕ} (hr : r < T.length) : saVal T r < T.length := by
  rw [saVal_eq_getElem T hr]
  exact (isSuffixArray_suffixArray T).getElem_lt (by rw [length_suffixArray]; exact hr)

theorem saVal_inj (T : List α) {r r' : ℕ} (hr : r < T.length) (hr' : r' < T.length)
    (h : saVal T r = saVal T r') : r = r' := by
  rw [saVal_eq_getElem T hr, saVal_eq_getElem T hr'] at h
  exact ((isSuffixArray_suffixArray T).getElem_eq_getElem_iff
    (by rw [length_suffixArray]; exact hr) (by rw [length_suffixArray]; exact hr')).mp h

theorem isaVal_saVal (T : List α) {r : ℕ} (hr : r < T.length) : isaVal T (saVal T r) = r := by
  have hsa := isSuffixArray_suffixArray T
  rw [isaVal, saVal_eq_getElem T hr]
  exact getElem!_rankArray hsa.nodup (fun _ hi => hsa.mem_iff.mp hi)
    (by rw [length_suffixArray]; exact hr)

theorem isaVal_lt (T : List α) {j : ℕ} (hj : j < T.length) : isaVal T j < T.length := by
  obtain ⟨r, hr, hrj⟩ := (isSuffixArray_suffixArray T).exists_getElem_eq hj
  have hr' : r < T.length := by rwa [length_suffixArray] at hr
  have hsr : saVal T r = j := by rw [saVal_eq_getElem T hr', hrj]
  rw [← hsr, isaVal_saVal T hr']
  exact hr'

theorem saVal_isaVal (T : List α) {j : ℕ} (hj : j < T.length) : saVal T (isaVal T j) = j := by
  obtain ⟨r, hr, hrj⟩ := (isSuffixArray_suffixArray T).exists_getElem_eq hj
  have hr' : r < T.length := by rwa [length_suffixArray] at hr
  have hsr : saVal T r = j := by rw [saVal_eq_getElem T hr', hrj]
  rw [← hsr, isaVal_saVal T hr']

theorem isaVal_inj (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (h : isaVal T i = isaVal T j) : i = j := by
  rw [← saVal_isaVal T hi, ← saVal_isaVal T hj, h]

theorem lcpVal_zero (T : List α) (hT : 0 < T.length) : lcpVal T 0 = 0 := by
  have hlen : 0 < (lcpArray T (suffixArray T)).length := by
    rw [length_lcpArray, length_suffixArray]; exact hT
  rw [lcpVal, getElem!_pos _ 0 hlen, getElem_lcpArray_zero]

theorem lcpVal_of_pos (T : List α) {r : ℕ} (hr0 : 0 < r) (hr : r < T.length) :
    lcpVal T r = List.lcpLen (T.drop (saVal T (r - 1))) (T.drop (saVal T r)) := by
  have hlen : r < (lcpArray T (suffixArray T)).length := by
    rw [length_lcpArray, length_suffixArray]; exact hr
  rw [lcpVal, getElem!_pos _ r hlen, getElem_lcpArray_of_pos T (suffixArray T) hlen hr0,
    saVal_eq_getElem T (by omega), saVal_eq_getElem T hr]

theorem plcpVal_eq_lcpVal_isaVal (T : List α) (j : ℕ) :
    plcpVal T j = lcpVal T (isaVal T j) := by rfl

theorem plcpVal_saVal (T : List α) {r : ℕ} (hr : r < T.length) :
    plcpVal T (saVal T r) = lcpVal T r := by
  rw [plcpVal, isaVal_saVal T hr]

theorem phi_saVal (T : List α) {r : ℕ} (hr : r < T.length) :
    phi T (saVal T r) = if r = 0 then saVal T (T.length - 1) else saVal T (r - 1) := by
  simp only [phi, isaVal_saVal T hr]

theorem phiInv_saVal (T : List α) {r : ℕ} (hr : r < T.length) :
    phiInv T (saVal T r) = if r + 1 = T.length then saVal T 0 else saVal T (r + 1) := by
  simp only [phiInv, isaVal_saVal T hr]

theorem phi_lt (T : List α) {j : ℕ} (hj : j < T.length) : phi T j < T.length := by
  have hr := isaVal_lt T hj
  rw [← saVal_isaVal T hj, phi_saVal T hr]
  split_ifs
  · exact saVal_lt T (by omega)
  · exact saVal_lt T (by omega)

theorem phiInv_lt (T : List α) {j : ℕ} (hj : j < T.length) : phiInv T j < T.length := by
  have hr := isaVal_lt T hj
  rw [← saVal_isaVal T hj, phiInv_saVal T hr]
  split_ifs
  · exact saVal_lt T (by omega)
  · exact saVal_lt T (by omega)

/-- `φ` and `φ⁻¹` are mutual inverses on `[0, n)` (`main.tex:118`). -/
theorem phi_phiInv (T : List α) {j : ℕ} (hj : j < T.length) : phi T (phiInv T j) = j := by
  have hr := isaVal_lt T hj
  rw [← saVal_isaVal T hj, phiInv_saVal T hr]
  split_ifs with h
  · rw [phi_saVal T (by omega)]
    simp only [↓reduceIte]
    congr 1; omega
  · rw [phi_saVal T (by omega)]
    have hne : isaVal T j + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]

/-- `φ⁻¹` and `φ` are mutual inverses on `[0, n)` (`main.tex:118`). -/
theorem phiInv_phi (T : List α) {j : ℕ} (hj : j < T.length) : phiInv T (phi T j) = j := by
  have hr := isaVal_lt T hj
  rw [← saVal_isaVal T hj, phi_saVal T hr]
  split_ifs with h
  · rw [phiInv_saVal T (by omega)]
    have hlast : T.length - 1 + 1 = T.length := by omega
    simp only [hlast, ↓reduceIte, h]
  · rw [phiInv_saVal T (by omega)]
    have hsub : isaVal T j - 1 + 1 = isaVal T j := by omega
    have hne : isaVal T j ≠ T.length := by omega
    simp only [hsub, hne, ↓reduceIte]

theorem phi_inj (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (h : phi T i = phi T j) : i = j := by
  have := congrArg (phiInv T) h
  rwa [phiInv_phi T hi, phiInv_phi T hj] at this

theorem phiInv_inj (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (h : phiInv T i = phiInv T j) : i = j := by
  have := congrArg (phi T) h
  rwa [phi_phiInv T hi, phi_phiInv T hj] at this

/-- Two lists that agree on their first `k` elements and differ at `k` are lexicographically
ordered by their `k`-th elements. -/
private theorem list_lt_iff_of_take_eq {u v : List α} {k : ℕ}
    (hu : k < u.length) (hv : k < v.length) (htake : u.take k = v.take k)
    (hne : u[k] ≠ v[k]) : u < v ↔ u[k] < v[k] := by
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.getElem_cons_zero] at hne ⊢
        constructor
        · intro h
          cases h with
          | rel hlt => exact hlt
          | cons _ => exact (hne rfl).elim
        · exact List.Lex.rel
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htake'⟩
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hu hv
        simp only [List.getElem_cons_succ] at hne ⊢
        have hcons : a :: u < a :: v ↔ u < v := by
          constructor
          · intro h
            cases h with
            | rel hlt => exact (lt_irrefl a hlt).elim
            | cons h' => exact h'
          · exact List.Lex.cons
        rw [hcons, ih hu hv htake' hne]

/-- In a sentinel-terminated text, no suffix is a proper prefix of another suffix. -/
private theorem not_drop_prefix_drop {T : List α} (hT : IsSentinelTerminated T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (hij : i ≠ j) :
    ¬ T.drop i <+: T.drop j := by
  intro hpref
  have hlen := hpref.length_le
  simp only [List.length_drop] at hlen
  have hji : j < i := by omega
  have hk : T.length - 1 - i < (T.drop i).length := by simp only [List.length_drop]; omega
  have hget := List.IsPrefix.getElem hpref hk
  simp only [List.getElem_drop] at hget
  have hi1 : i + (T.length - 1 - i) = T.length - 1 := by omega
  have hj1 : j + (T.length - 1 - i) < T.length - 1 := by omega
  have hlt := hT.sentinel_lt (j + (T.length - 1 - i)) hj1
  simp only [hi1] at hget
  exact (ne_of_lt hlt) hget

/-- In a sentinel-terminated text, any two distinct suffixes differ strictly before either ends. -/
theorem lcpLen_drop_lt_of_ne {T : List α} (hT : IsSentinelTerminated T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (hij : i ≠ j) :
    List.lcpLen (T.drop i) (T.drop j) < T.length - i ∧
      List.lcpLen (T.drop i) (T.drop j) < T.length - j := by
  set k := List.lcpLen (T.drop i) (T.drop j)
  have hki : k ≤ T.length - i := by
    simpa only [List.length_drop] using List.lcpLen_le_length_left (T.drop i) (T.drop j)
  have hkj : k ≤ T.length - j := by
    simpa only [List.length_drop] using List.lcpLen_le_length_right (T.drop i) (T.drop j)
  have htake : (T.drop i).take k = (T.drop j).take k := (List.le_lcpLen_iff.mp le_rfl).2.2
  refine ⟨lt_of_le_of_ne hki fun heq => ?_, lt_of_le_of_ne hkj fun heq => ?_⟩
  · apply not_drop_prefix_drop hT hi hj hij
    rw [List.prefix_iff_eq_take, List.length_drop, ← heq, ← htake,
      List.take_of_length_le (by simp only [List.length_drop]; omega)]
  · apply not_drop_prefix_drop hT hj hi hij.symm
    rw [List.prefix_iff_eq_take, List.length_drop, ← heq, htake,
      List.take_of_length_le (by simp only [List.length_drop]; omega)]

/-- At `k = lcpLen u v`, if `k < u.length` and `k < v.length`, then `u[k] ≠ v[k]`. -/
private theorem getElem_lcpLen_ne {u v : List α}
    (hu : List.lcpLen u v < u.length) (hv : List.lcpLen u v < v.length) :
    u[List.lcpLen u v] ≠ v[List.lcpLen u v] := by
  intro heq
  set k := List.lcpLen u v
  have htake : u.take k = v.take k := (List.le_lcpLen_iff.mp le_rfl).2.2
  have htake1 : u.take (k + 1) = v.take (k + 1) := by
    rw [List.take_add_one, List.take_add_one, htake, List.getElem?_eq_getElem hu,
      List.getElem?_eq_getElem hv, heq]
  have hle : k + 1 ≤ k := List.le_lcpLen_iff.mpr ⟨by omega, by omega, htake1⟩
  omega

/-- For a sentinel-terminated text, suffix order agrees with cyclic-rotation order. -/
theorem drop_lt_drop_iff_rotate_lt_rotate {T : List α} (hT : IsSentinelTerminated T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    T.drop i < T.drop j ↔ T.rotate i < T.rotate j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  set k := List.lcpLen (T.drop i) (T.drop j)
  obtain ⟨hki, hkj⟩ := lcpLen_drop_lt_of_ne hT hi hj hij
  have hki' : k < (T.drop i).length := by simp only [List.length_drop]; exact hki
  have hkj' : k < (T.drop j).length := by simp only [List.length_drop]; exact hkj
  have htake : (T.drop i).take k = (T.drop j).take k := (List.le_lcpLen_iff.mp le_rfl).2.2
  have hne : (T.drop i)[k]'hki' ≠ (T.drop j)[k]'hkj' := getElem_lcpLen_ne hki' hkj'
  have hrot_i : T.rotate i = T.drop i ++ T.take i := List.rotate_eq_drop_append_take (le_of_lt hi)
  have hrot_j : T.rotate j = T.drop j ++ T.take j := List.rotate_eq_drop_append_take (le_of_lt hj)
  have htake_rot : (T.rotate i).take k = (T.rotate j).take k := by
    rw [hrot_i, hrot_j, List.take_append_of_le_length (le_of_lt hki'),
      List.take_append_of_le_length (le_of_lt hkj'), htake]
  have hri : k < (T.rotate i).length := by rw [List.length_rotate]; omega
  have hrj : k < (T.rotate j).length := by rw [List.length_rotate]; omega
  have hget_i : (T.rotate i)[k]'hri = (T.drop i)[k]'hki' := by
    simp only [hrot_i, List.getElem_append_left hki']
  have hget_j : (T.rotate j)[k]'hrj = (T.drop j)[k]'hkj' := by
    simp only [hrot_j, List.getElem_append_left hkj']
  rw [list_lt_iff_of_take_eq hki' hkj' htake hne,
    list_lt_iff_of_take_eq hri hrj htake_rot (by rwa [hget_i, hget_j]), hget_i, hget_j]

/-- Distinct rotations of a sentinel-terminated text are distinct. -/
theorem rotate_injOn {T : List α} (hT : IsSentinelTerminated T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (h : T.rotate i = T.rotate j) : i = j := by
  by_contra hij
  have hne : T.drop i ≠ T.drop j := fun heq => by
    have := congrArg List.length heq
    simp only [List.length_drop] at this; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt ((drop_lt_drop_iff_rotate_lt_rotate hT hi hj).mp hlt)) h
  · exact (ne_of_gt ((drop_lt_drop_iff_rotate_lt_rotate hT hj hi).mp hgt)) h

/-- For a sentinel-terminated text, the sorted BWT matrix equals the suffix-array-ordered list of
rotations of `T`. -/
theorem bwtMatrix_eq_map_rotate_suffixArray {T : List α} (hT : IsSentinelTerminated T) :
    bwtMatrix T = (suffixArray T).map T.rotate := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
  have hsa := isSuffixArray_suffixArray T
  have hcyc : T.cyclicPermutations = (List.range T.length).map T.rotate := by
    refine List.ext_getElem (by simp [List.length_cyclicPermutations_of_ne_nil T hne])
      fun i h1 h2 => ?_
    simp only [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]
  have hperm : (bwtMatrix T).Perm ((suffixArray T).map T.rotate) :=
    (bwtMatrix_perm T).trans (hcyc ▸ hsa.perm.symm.map T.rotate)
  have hpw : ((suffixArray T).map T.rotate).Pairwise (· ≤ ·) := by
    refine List.Pairwise.map _ ?_ (List.Pairwise.and_mem.mp hsa.sorted)
    rintro i j ⟨hi, hj, hij⟩
    exact le_of_lt ((drop_lt_drop_iff_rotate_lt_rotate hT
      (hsa.mem_iff.mp hi) (hsa.mem_iff.mp hj)).mp hij)
  exact List.Perm.eq_of_pairwise' (pairwise_bwtMatrix T) hpw hperm

/-- For a sentinel-terminated text, the smallest suffix is the sentinel at `T.length - 1`. -/
theorem saVal_zero {T : List α} (hT : IsSentinelTerminated T) : saVal T 0 = T.length - 1 := by
  have h0 : 0 < T.length := hT.pos_length
  set j := saVal T 0
  have hj : j < T.length := saVal_lt T h0
  by_contra hne
  have hjlt : j < T.length - 1 := by omega
  have hsent : T[T.length - 1] < T[j] := hT.sentinel_lt j hjlt
  have hgt : T.drop (T.length - 1) < T.drop j := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
    exact List.Lex.rel hsent
  have hr := isaVal_lt T (j := T.length - 1) (by omega)
  have hrpos : 0 < isaVal T (T.length - 1) := by
    by_contra hr0
    have h0' : isaVal T (T.length - 1) = 0 := by omega
    have := saVal_isaVal T (j := T.length - 1) (by omega)
    rw [h0'] at this
    exact hne this
  have hlt := (isSuffixArray_suffixArray T).drop_lt_drop hrpos
    (by rw [length_suffixArray]; exact hr)
  rw [← saVal_eq_getElem T h0, ← saVal_eq_getElem T hr, saVal_isaVal T (by omega)] at hlt
  exact lt_asymm hlt hgt

/-- Entry `r` of `bwtLast T` is `T[SA[r] - 1]` (or the sentinel `T[n - 1]` when `SA[r] = 0`). -/
theorem getElem_bwtLast_eq {T : List α} (hT : IsSentinelTerminated T) {r : ℕ}
    (hr : r < T.length) :
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) =
      if saVal T r = 0 then T[T.length - 1]'(by have := hT.pos_length; omega)
      else T[saVal T r - 1]'(by have := saVal_lt T hr; omega) := by
  have hr_sa : r < (suffixArray T).length := by rw [length_suffixArray]; exact hr
  have hget : (bwtLast T)[r]? = some ((T.rotate (saVal T r)).getLast
      (by simp [List.ne_nil_of_length_pos hT.pos_length])) := by
    rw [getElem?_bwtLast, bwtMatrix_eq_map_rotate_suffixArray hT,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hr_sa),
      List.getElem_map, ← saVal_eq_getElem T hr, Option.bind_some,
      List.getLast?_eq_some_getLast]
  rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr)] at hget
  have hlast := Option.some.inj hget
  rw [hlast, List.getLast_eq_getElem]
  simp only [List.length_rotate, List.getElem_rotate]
  have hs := saVal_lt T hr
  split_ifs with h0
  · congr 1; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · congr 1
    have hmod : (T.length - 1 + saVal T r) % T.length = saVal T r - 1 := by
      have h1 : T.length - 1 + saVal T r = (saVal T r - 1) + T.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hmod

/-- The sentinel occurs in `bwtLast T` at row `r` iff `SA[r] = 0`. -/
theorem bwtLast_eq_sentinel_iff {T : List α} (hT : IsSentinelTerminated T) {r : ℕ}
    (hr : r < T.length) :
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = sentinelChar T hT ↔ saVal T r = 0 := by
  rw [getElem_bwtLast_eq hT hr, sentinelChar]
  split_ifs with h0
  · simp [h0]
  · simp only [h0, iff_false]
    exact ne_of_gt (hT.sentinel_lt (saVal T r - 1) (by have := saVal_lt T hr; omega))

/-- `LF` stays within `[0, n)`. -/
theorem lfMap_bwtLast_lt' {T : List α} (hT : IsSentinelTerminated T) {r : ℕ} (hr : r < T.length) :
    lfMap (bwtLast T) r < T.length := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
  have h1 : r < (bwtMatrix T).length := by rwa [length_bwtMatrix hne]
  have h2 := lfMap_bwtLast_lt T h1
  rwa [length_bwtMatrix hne] at h2

/-- `SA[LF[r]] = SA[r] - 1` when `SA[r] > 0`, and `T.length - 1` when `SA[r] = 0`
(`main.tex:118`). -/
theorem saVal_lfMap_eq {T : List α} (hT : IsSentinelTerminated T) {r : ℕ} (hr : r < T.length) :
    saVal T (lfMap (bwtLast T) r) = if saVal T r = 0 then T.length - 1 else saVal T r - 1 := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
  have hrm : r < (bwtMatrix T).length := by rwa [length_bwtMatrix hne]
  have hrot := rotate_one_getElem_bwtMatrix_lfMap T hrm
  have hlf : lfMap (bwtLast T) r < T.length := lfMap_bwtLast_lt' hT hr
  have hbm1 : (bwtMatrix T)[lfMap (bwtLast T) r]'(lfMap_bwtLast_lt T hrm) =
      T.rotate (saVal T (lfMap (bwtLast T) r)) := by
    have hget : (bwtMatrix T)[lfMap (bwtLast T) r]? =
        some (T.rotate (saVal T (lfMap (bwtLast T) r))) := by
      rw [bwtMatrix_eq_map_rotate_suffixArray hT,
        List.getElem?_eq_getElem (by rw [List.length_map, length_suffixArray]; exact hlf),
        List.getElem_map, ← saVal_eq_getElem T hlf]
    rw [List.getElem?_eq_getElem (lfMap_bwtLast_lt T hrm)] at hget
    exact Option.some.inj hget
  have hbm2 : (bwtMatrix T)[r]'hrm = T.rotate (saVal T r) := by
    have hget : (bwtMatrix T)[r]? = some (T.rotate (saVal T r)) := by
      rw [bwtMatrix_eq_map_rotate_suffixArray hT,
        List.getElem?_eq_getElem (by rw [List.length_map, length_suffixArray]; exact hr),
        List.getElem_map, ← saVal_eq_getElem T hr]
    rw [List.getElem?_eq_getElem hrm] at hget
    exact Option.some.inj hget
  rw [hbm1, hbm2, List.rotate_rotate, ← List.rotate_mod] at hrot
  have hmod := rotate_injOn hT (Nat.mod_lt _ hT.pos_length) (saVal_lt T hr) hrot
  have hsl : saVal T (lfMap (bwtLast T) r) < T.length := saVal_lt T hlf
  have hsr : saVal T r < T.length := saVal_lt T hr
  split_ifs with h0
  · rw [h0] at hmod
    have hlt1 : saVal T (lfMap (bwtLast T) r) + 1 ≤ T.length := by omega
    rcases lt_or_eq_of_le hlt1 with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · omega
  · have hne1 : saVal T (lfMap (bwtLast T) r) + 1 ≠ T.length := by
      intro heq; rw [heq, Nat.mod_self] at hmod; exact h0 hmod.symm
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega

/-- **Nishimoto–Tabei Lemma 3(i)**: if two adjacent rows of `bwtLast T` have the same symbol,
then `LF` maps them to adjacent rows (`LF[r + 1] = LF[r] + 1`). -/
theorem lfMap_succ_of_same_char (L : List α) {r : ℕ} (hr : r + 1 < L.length)
    (heq : L[r] = L[r + 1]) :
    lfMap L (r + 1) = lfMap L r + 1 := by
  have hr' : r < L.length := by omega
  simp only [lfMap, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr', ← heq,
    List.take_add_one, List.count_append, Option.toList_some, List.count_singleton_self]
  omega

/-- Strictly increasing property of `LF` on positions with the same character. -/
theorem lfMap_strictMono_of_same_char (L : List α) {r r' : ℕ} (hrr' : r < r')
    (hr' : r' < L.length) (heq : L[r] = L[r']) :
    lfMap L r < lfMap L r' := by
  have hr : r < L.length := by omega
  simp only [lfMap, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr', ← heq]
  have hsub : (L.take (r + 1)).Sublist (L.take r') :=
    (List.take_prefix_take_left (l := L) (by omega)).sublist
  have hle := hsub.count_le L[r]
  simp only [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.count_append, List.count_singleton_self] at hle
  omega

/-- For `n ≥ 2`, `PLCP[j] = lcpLen (T.drop j) (T.drop (phi T j))` (`main.tex:118`). -/
theorem plcpVal_eq_lcpLen_phi {T : List α} (hT : IsSentinelTerminated T)
    (hn : 2 ≤ T.length) {j : ℕ} (hj : j < T.length) :
    plcpVal T j = List.lcpLen (T.drop j) (T.drop (phi T j)) := by
  set r := isaVal T j
  have hr : r < T.length := isaVal_lt T hj
  have hsr : saVal T r = j := saVal_isaVal T hj
  rw [← hsr, plcpVal_saVal T hr, phi_saVal T hr]
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · simp only [hr0, ↓reduceIte, lcpVal_zero T hT.pos_length, saVal_zero hT]
    have hs1 : saVal T (T.length - 1) < T.length := saVal_lt T (by omega)
    have hne : saVal T (T.length - 1) ≠ T.length - 1 := by
      intro heq
      have h0 : saVal T (T.length - 1) = saVal T 0 := by rw [heq, saVal_zero hT]
      have := saVal_inj T (by omega) (by omega) h0
      omega
    have hlt := hT.sentinel_lt (saVal T (T.length - 1)) (by omega)
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hs1,
      List.lcpLen_cons_cons]
    simp only [ne_of_lt hlt, ↓reduceIte]
  · have hne0 : r ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [lcpVal_of_pos T hr0 hr, List.lcpLen_comm]

/-! ## Run-length decomposition of the BWT (`main.tex:120`) -/

/-- The strictly increasing list of `0`-based starting positions of runs in a list `L`. -/
def runHeads (L : List α) : List ℕ :=
  (List.range L.length).filter fun r => decide (r = 0 ∨ L[r - 1]? ≠ L[r]?)

/-- The strictly increasing list of `0`-based ending positions of runs in a list `L`. -/
def runTails (L : List α) : List ℕ :=
  (List.range L.length).filter fun r => decide (r + 1 = L.length ∨ L[r]? ≠ L[r + 1]?)

/-- The number of runs `r` in the Burrows–Wheeler transform `bwtLast T`. -/
def numRuns (T : List α) : ℕ := (runHeads (bwtLast T)).length

theorem numRuns_eq_length_runHeads (T : List α) :
    numRuns T = (runHeads (bwtLast T)).length := by rfl

theorem mem_runHeads_iff (L : List α) {r : ℕ} :
    r ∈ runHeads L ↔ r < L.length ∧ (r = 0 ∨ L[r - 1]? ≠ L[r]?) := by
  simp [runHeads]

theorem mem_runTails_iff (L : List α) {r : ℕ} :
    r ∈ runTails L ↔ r < L.length ∧ (r + 1 = L.length ∨ L[r]? ≠ L[r + 1]?) := by
  simp [runTails]

theorem pairwise_runHeads (L : List α) : (runHeads L).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem pairwise_runTails (L : List α) : (runTails L).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem nodup_runHeads (L : List α) : (runHeads L).Nodup :=
  (pairwise_runHeads L).imp ne_of_lt

theorem nodup_runTails (L : List α) : (runTails L).Nodup :=
  (pairwise_runTails L).imp ne_of_lt

theorem runHeads_length_le (L : List α) : (runHeads L).length ≤ L.length := by
  rw [runHeads]
  simpa only [List.length_range] using List.length_filter_le _ (List.range L.length)

theorem runHeads_pos_of_nonempty {L : List α} (hL : 0 < L.length) : 0 < (runHeads L).length :=
  List.length_pos_of_mem ((mem_runHeads_iff L).mpr ⟨hL, Or.inl rfl⟩)

theorem runTails_pos_of_nonempty {L : List α} (hL : 0 < L.length) : 0 < (runTails L).length :=
  List.length_pos_of_mem ((mem_runTails_iff L (r := L.length - 1)).mpr
    ⟨by omega, Or.inl (by omega)⟩)

private theorem length_filter_add_not {β : Type*} (l : List β) (p : β → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- The number of run heads equals the number of run tails. -/
theorem length_runTails_eq_length_runHeads (L : List α) :
    (runTails L).length = (runHeads L).length := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · have hnil : L = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil, runHeads, runTails]
  · have hmap : ((runTails L).filter (fun r => decide (r + 1 < L.length))).map (· + 1) =
        (runHeads L).filter (fun r => decide (0 < r)) := by
      apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
      · exact ((pairwise_runTails L).filter _).map (· + 1) (fun _ _ h => Nat.add_lt_add_right h 1)
      · exact (pairwise_runHeads L).filter _
      · refine (List.perm_ext_iff_of_nodup
          (((nodup_runTails L).filter _).map fun _ _ h => by omega)
          ((nodup_runHeads L).filter _)).mpr fun x => ?_
        simp only [List.mem_map, List.mem_filter, mem_runTails_iff, mem_runHeads_iff,
          decide_eq_true_eq]
        constructor
        · rintro ⟨r, ⟨⟨hr, hor⟩, hr1⟩, rfl⟩
          refine ⟨⟨hr1, Or.inr ?_⟩, Nat.succ_pos r⟩
          simp only [Nat.add_sub_cancel]
          exact hor.resolve_left (by omega)
        · rintro ⟨⟨hx, hor⟩, hx0⟩
          refine ⟨x - 1, ⟨⟨by omega, Or.inr ?_⟩, by omega⟩, by omega⟩
          have hne := hor.resolve_left (by omega)
          rwa [Nat.sub_add_cancel hx0]
    have hsplitH : (runHeads L).length =
        ((runHeads L).filter (fun r => decide (0 < r))).length + 1 := by
      have hpart := length_filter_add_not (runHeads L) (fun r => decide (0 < r))
      have hzero : (runHeads L).filter (fun r => !decide (0 < r)) = [0] := by
        apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
        · exact (pairwise_runHeads L).filter _
        · simp
        · refine (List.perm_ext_iff_of_nodup ((nodup_runHeads L).filter _)
            (List.nodup_singleton 0)).mpr fun x => ?_
          simp only [List.mem_filter, mem_runHeads_iff, Bool.not_eq_true', decide_eq_false_iff_not,
            not_lt, Nat.le_zero, List.mem_singleton]
          exact ⟨fun ⟨_, hx0⟩ => hx0, fun hx0 => by subst hx0; exact ⟨⟨hpos, Or.inl rfl⟩, rfl⟩⟩
      rw [hzero, List.length_singleton] at hpart
      omega
    have hsplitT : (runTails L).length =
        ((runTails L).filter (fun r => decide (r + 1 < L.length))).length + 1 := by
      have hpart := length_filter_add_not (runTails L) (fun r => decide (r + 1 < L.length))
      have hlast : (runTails L).filter (fun r => !decide (r + 1 < L.length)) = [L.length - 1] := by
        apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
        · exact (pairwise_runTails L).filter _
        · simp
        · refine (List.perm_ext_iff_of_nodup ((nodup_runTails L).filter _)
            (List.nodup_singleton _)).mpr fun x => ?_
          simp only [List.mem_filter, mem_runTails_iff, Bool.not_eq_true', decide_eq_false_iff_not,
            not_lt, List.mem_singleton]
          exact ⟨fun ⟨⟨hx, _⟩, hge⟩ => by omega,
            fun hx => by subst hx; exact ⟨⟨by omega, Or.inl (by omega)⟩, by omega⟩⟩
      rw [hlast, List.length_singleton] at hpart
      omega
    have hlen := congrArg List.length hmap
    rw [List.length_map] at hlen
    omega

/-- In a sentinel-terminated text, the row `ISA[0]` (carrying `$` in `bwtLast T`) is both a run
head and a run tail (a singleton run). -/
theorem isaVal_zero_mem_runHeads {T : List α} (hT : IsSentinelTerminated T) :
    isaVal T 0 ∈ runHeads (bwtLast T) := by
  have hr : isaVal T 0 < T.length := isaVal_lt T hT.pos_length
  rw [mem_runHeads_iff, length_bwtLast]
  refine ⟨hr, ?_⟩
  rcases Nat.eq_zero_or_pos (isaVal T 0) with h0 | hpos
  · exact Or.inl h0
  · right
    rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr)]
    intro heq
    have hval := Option.some.inj heq
    have hcur : (bwtLast T)[isaVal T 0]'(by rw [length_bwtLast]; exact hr) = sentinelChar T hT :=
      (bwtLast_eq_sentinel_iff hT hr).mpr (saVal_isaVal T hT.pos_length)
    rw [hcur] at hval
    have hprev := (bwtLast_eq_sentinel_iff hT (by omega)).mp hval
    have := saVal_inj T (by omega) hr (hprev.trans (saVal_isaVal T hT.pos_length).symm)
    omega

theorem isaVal_zero_mem_runTails {T : List α} (hT : IsSentinelTerminated T) :
    isaVal T 0 ∈ runTails (bwtLast T) := by
  have hr : isaVal T 0 < T.length := isaVal_lt T hT.pos_length
  rw [mem_runTails_iff, length_bwtLast]
  refine ⟨hr, ?_⟩
  rcases eq_or_ne (isaVal T 0 + 1) T.length with hlast | hlt
  · exact Or.inl hlast
  · right
    have hr1 : isaVal T 0 + 1 < T.length := by omega
    rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr1)]
    intro heq
    have hval := Option.some.inj heq
    have hcur : (bwtLast T)[isaVal T 0]'(by rw [length_bwtLast]; exact hr) = sentinelChar T hT :=
      (bwtLast_eq_sentinel_iff hT hr).mpr (saVal_isaVal T hT.pos_length)
    rw [hcur] at hval
    have hnext := (bwtLast_eq_sentinel_iff hT hr1).mp hval.symm
    have := saVal_inj T hr1 hr (hnext.trans (saVal_isaVal T hT.pos_length).symm)
    omega

theorem numRuns_pos {T : List α} (hT : IsSentinelTerminated T) : 0 < numRuns T :=
  runHeads_pos_of_nonempty (by rw [length_bwtLast]; exact hT.pos_length)

theorem numRuns_le_length (T : List α) : numRuns T ≤ T.length := by
  rw [numRuns]
  simpa only [length_bwtLast] using runHeads_length_le (bwtLast T)

/-- If `r` is not a run head of `bwtLast T` (with `r < T.length`), then `0 < r` and
`(bwtLast T)[r - 1] = (bwtLast T)[r]`. -/
theorem bwtLast_pred_eq_of_not_mem_runHeads {T : List α} {r : ℕ} (hr : r < T.length)
    (hnot : r ∉ runHeads (bwtLast T)) :
    0 < r ∧ (bwtLast T)[r - 1]'(by rw [length_bwtLast]; omega) =
      (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) := by
  rw [mem_runHeads_iff, length_bwtLast] at hnot
  push Not at hnot
  obtain ⟨hr0, heq⟩ := hnot hr
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
    List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr)] at heq
  exact ⟨hrpos, Option.some.inj heq⟩

/-- If `r` is not a run tail of `bwtLast T` (with `r < T.length`), then `r + 1 < T.length` and
`(bwtLast T)[r] = (bwtLast T)[r + 1]`. -/
theorem bwtLast_succ_eq_of_not_mem_runTails {T : List α} {r : ℕ} (hr : r < T.length)
    (hnot : r ∉ runTails (bwtLast T)) :
    ∃ hlt : r + 1 < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) =
      (bwtLast T)[r + 1]'(by rw [length_bwtLast]; exact hlt) := by
  rw [mem_runTails_iff, length_bwtLast] at hnot
  push Not at hnot
  obtain ⟨hr1, heq⟩ := hnot hr
  have hlt : r + 1 < T.length := by omega
  rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr),
    List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hlt)] at heq
  exact ⟨hlt, Option.some.inj heq⟩

/-- If two adjacent rows in `bwtLast T` share the same character, neither row has `SA = 0`. -/
theorem saVal_ne_zero_of_bwtLast_adj_eq {T : List α} (hT : IsSentinelTerminated T)
    {r : ℕ} (hr : r + 1 < T.length)
    (heq : (bwtLast T)[r]'(by rw [length_bwtLast]; omega) =
      (bwtLast T)[r + 1]'(by rw [length_bwtLast]; exact hr)) :
    saVal T r ≠ 0 ∧ saVal T (r + 1) ≠ 0 := by
  constructor
  · intro h0
    have hsent := (bwtLast_eq_sentinel_iff hT (by omega)).mpr h0
    rw [hsent] at heq
    have h1 := (bwtLast_eq_sentinel_iff hT hr).mp heq.symm
    have := saVal_inj T (by omega) hr (h0.trans h1.symm)
    omega
  · intro h1
    have hsent := (bwtLast_eq_sentinel_iff hT hr).mpr h1
    rw [hsent] at heq
    have h0 := (bwtLast_eq_sentinel_iff hT (by omega)).mp heq
    have := saVal_inj T (by omega) hr (h0.trans h1.symm)
    omega

/-- Suffixes in `SA` order are strictly increasing lexicographically. -/
theorem drop_saVal_lt_drop_saVal (T : List α) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ < T.length) :
    T.drop (saVal T r₁) < T.drop (saVal T r₂) := by
  have h := (isSuffixArray_suffixArray T).drop_lt_drop h12 (by rw [length_suffixArray]; exact hr₂)
  rwa [← saVal_eq_getElem T (by omega), ← saVal_eq_getElem T hr₂] at h

/-- If two lists `u ≤ v ≤ w` share a common prefix `Q` at the endpoints `u` and `w`, then `Q` is
also a prefix of `v`. -/
theorem prefix_of_le_of_le {u v w Q : List α} (huv : u ≤ v) (hvw : v ≤ w)
    (hu : Q <+: u) (hw : Q <+: w) : Q <+: v := by
  induction Q generalizing u v w with
  | nil => exact List.nil_prefix
  | cons c Q ih =>
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨w', rfl⟩ := hw
    cases v with
    | nil =>
      exact ((not_lt_of_ge huv) (List.Lex.nil)).elim
    | cons d v' =>
      have hcd : c ≤ d := by
        rcases eq_or_lt_of_le huv with heq | hlt
        · cases heq; exact le_rfl
        · cases hlt with
          | rel h => exact le_of_lt h
          | cons _ => exact le_rfl
      have hdc : d ≤ c := by
        rcases eq_or_lt_of_le hvw with heq | hlt
        · cases heq; exact le_rfl
        · cases hlt with
          | rel h => exact le_of_lt h
          | cons _ => exact le_rfl
      have hcd_eq : d = c := le_antisymm hdc hcd
      subst hcd_eq
      have huv' : Q ++ u' ≤ v' := by
        rcases eq_or_lt_of_le huv with heq | hlt
        · cases heq; exact le_rfl
        · cases hlt with
          | rel h => exact (lt_irrefl d h).elim
          | cons h => exact le_of_lt h
      have hvw' : v' ≤ Q ++ w' := by
        rcases eq_or_lt_of_le hvw with heq | hlt
        · cases heq; exact le_rfl
        · cases hlt with
          | rel h => exact (lt_irrefl d h).elim
          | cons h => exact le_of_lt h
      exact List.cons_prefix_cons.mpr ⟨rfl, ih huv' hvw' (List.prefix_append Q u')
        (List.prefix_append Q w')⟩

/-- Suffix-array convexity: the set of SA rows whose suffix starts with `Q` is an interval. -/
theorem prefix_drop_saVal_of_between (T : List α) {Q : List α} {r₁ r₂ r₃ : ℕ}
    (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (hr₃ : r₃ < T.length)
    (h1 : Q <+: T.drop (saVal T r₁)) (h3 : Q <+: T.drop (saVal T r₃)) :
    Q <+: T.drop (saVal T r₂) := by
  have huv : T.drop (saVal T r₁) ≤ T.drop (saVal T r₂) := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (drop_saVal_lt_drop_saVal T hlt (by omega))
  have hvw : T.drop (saVal T r₂) ≤ T.drop (saVal T r₃) := by
    rcases eq_or_lt_of_le h23 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (drop_saVal_lt_drop_saVal T hlt hr₃)
  exact prefix_of_le_of_le huv hvw h1 h3

/-- Suffix-array LCP range-minimum property: for `r₁ ≤ r₂ < T.length`, `L ≤ lcpLen` between
`SA[r₁]` and `SA[r₂]` iff every intermediate adjacent `LCP[r]` (`r₁ < r ≤ r₂`) is at least `L`. -/
theorem le_lcpLen_drop_saVal_iff (T : List α) {r₁ r₂ L : ℕ}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ < T.length) :
    (L ≤ List.lcpLen (T.drop (saVal T r₁)) (T.drop (saVal T r₂)) ∧
      L ≤ (T.drop (saVal T r₁)).length) ↔
      (L ≤ (T.drop (saVal T r₁)).length ∧ ∀ r, r₁ < r → r ≤ r₂ → L ≤ lcpVal T r) := by
  constructor
  · rintro ⟨hlcp, hlen1⟩
    refine ⟨hlen1, fun r hr1 hr2 => ?_⟩
    obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hlcp
    set Q := (T.drop (saVal T r₁)).take L
    have hQlen : Q.length = L := List.length_take_of_le hlen1
    have hQ1 : Q <+: T.drop (saVal T r₁) := List.take_prefix L _
    have hQ2 : Q <+: T.drop (saVal T r₂) := by rw [htake]; exact List.take_prefix L _
    have hQp : Q <+: T.drop (saVal T (r - 1)) :=
      prefix_drop_saVal_of_between T (by omega) (by omega) hr₂ hQ1 hQ2
    have hQr : Q <+: T.drop (saVal T r) :=
      prefix_drop_saVal_of_between T (by omega) hr2 hr₂ hQ1 hQ2
    rw [lcpVal_of_pos T (by omega) (by omega)]
    rw [List.le_lcpLen_iff]
    refine ⟨hQlen ▸ hQp.length_le, hQlen ▸ hQr.length_le, ?_⟩
    rw [← hQlen, ← List.prefix_iff_eq_take.mp hQp, ← List.prefix_iff_eq_take.mp hQr]
  · rintro ⟨hlen1, hall⟩
    refine ⟨?_, hlen1⟩
    have hstep : ∀ d, r₁ + d ≤ r₂ →
        L ≤ List.lcpLen (T.drop (saVal T r₁)) (T.drop (saVal T (r₁ + d))) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.add_zero, List.lcpLen_self]
        exact hlen1
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hadj : L ≤ lcpVal T (r₁ + d + 1) := hall (r₁ + d + 1) (by omega) (by omega)
        rw [lcpVal_of_pos T (by omega) (by omega), Nat.add_sub_cancel] at hadj
        obtain ⟨h1a, h1b, ht1⟩ := List.le_lcpLen_iff.mp hprev
        obtain ⟨h2a, h2b, ht2⟩ := List.le_lcpLen_iff.mp hadj
        exact List.le_lcpLen_iff.mpr ⟨h1a, h2b, ht1.trans ht2⟩
    have h := hstep (r₂ - r₁) (by omega)
    rwa [Nat.add_sub_cancel' h12] at h

/-- Fundamental BWT backward-search equivalence: for `c ≠ sentinelChar T hT`, `c :: Q` prefixes
the suffix at `LF[r]` iff `bwtLast[r] = c` and `Q` prefixes the suffix at `r`. -/
theorem cons_prefix_drop_saVal_lfMap_iff {T : List α} (hT : IsSentinelTerminated T)
    {c : α} (hc : c ≠ sentinelChar T hT) {Q : List α} {r : ℕ} (hr : r < T.length) :
    c :: Q <+: T.drop (saVal T (lfMap (bwtLast T) r)) ↔
      (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = c ∧ Q <+: T.drop (saVal T r) := by
  have hsa_lf := saVal_lfMap_eq hT hr
  have hbwt := getElem_bwtLast_eq hT hr
  by_cases h0 : saVal T r = 0
  · simp only [h0, ↓reduceIte] at hsa_lf hbwt
    rw [hsa_lf, hbwt]
    have hdrop : T.drop (T.length - 1) = [sentinelChar T hT] := by
      rw [List.drop_eq_getElem_cons (by have := hT.pos_length; omega),
        show T.length - 1 + 1 = T.length by have := hT.pos_length; omega,
        List.drop_length, sentinelChar]
    rw [hdrop]
    constructor
    · rintro ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      exact (hc ht.1).elim
    · rintro ⟨heq, _⟩
      exact (hc (by rw [← heq, sentinelChar])).elim
  · simp only [h0, ↓reduceIte] at hsa_lf hbwt
    have hlt : saVal T r - 1 < T.length := by have := saVal_lt T hr; omega
    have hdrop : T.drop (saVal T r - 1) =
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) :: T.drop (saVal T r) := by
      rw [hbwt, List.drop_eq_getElem_cons hlt, Nat.sub_add_cancel (by omega)]
    rw [hsa_lf, hdrop, List.cons_prefix_cons, eq_comm]

end SentinelBWT

/-! ## Matching Statistics, MEMs, and LEMs (`main.tex:151-170`) -/

section Matches

variable [LinearOrder α]

/-- Maximum `lcpLen` between `P.drop i` and any suffix `T.drop j` (`j < T.length`). -/
def maxSuffixLcp (P T : List α) (i : ℕ) : ℕ :=
  (List.range T.length).foldl (fun acc j => max acc (List.lcpLen (P.drop i) (T.drop j))) 0

private theorem foldl_max_eq (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    (∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) a) ∧
      a ≤ l.foldl (fun acc y => max acc (f y)) a ∧
      (l.foldl (fun acc y => max acc (f y)) a = a ∨
        ∃ x ∈ l, l.foldl (fun acc y => max acc (f y)) a = f x) := by
  induction l generalizing a with
  | nil => exact ⟨by simp, le_rfl, Or.inl rfl⟩
  | cons y l ih =>
    obtain ⟨hmem, hale, hor⟩ := ih (max a (f y))
    refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) hale, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_trans (le_max_right _ _) hale
      · exact hmem x hxl
    · rcases hor with heq | ⟨x, hxl, heq⟩
      · rcases max_choice a (f y) with hmax | hmax
        · exact Or.inl (heq.trans hmax)
        · exact Or.inr ⟨y, List.mem_cons_self, heq.trans hmax⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem y hxl, heq⟩

theorem lcpLen_le_maxSuffixLcp (P T : List α) (i : ℕ) {j : ℕ} (hj : j < T.length) :
    List.lcpLen (P.drop i) (T.drop j) ≤ maxSuffixLcp P T i :=
  (foldl_max_eq (fun j => List.lcpLen (P.drop i) (T.drop j)) (List.range T.length) 0).1
    j (List.mem_range.mpr hj)

theorem exists_lcpLen_eq_maxSuffixLcp (P : List α) {T : List α} (hT : 0 < T.length) (i : ℕ) :
    ∃ j < T.length, List.lcpLen (T.drop j) (P.drop i) = maxSuffixLcp P T i := by
  obtain ⟨hmem, -, hor⟩ := foldl_max_eq (fun j => List.lcpLen (P.drop i) (T.drop j))
    (List.range T.length) 0
  rcases hor with h0 | ⟨j, hj, heq⟩
  · refine ⟨0, hT, ?_⟩
    have hle := hmem 0 (List.mem_range.mpr hT)
    change List.lcpLen (P.drop i) (T.drop 0) ≤ maxSuffixLcp P T i at hle
    change maxSuffixLcp P T i = 0 at h0
    rw [List.lcpLen_comm]; omega
  · exact ⟨j, List.mem_range.mp hj, by rw [List.lcpLen_comm]; exact heq.symm⟩

/-- Matching statistics of a pattern `P` with respect to a text `T` (`main.tex:152-157`). -/
structure MatchingStats (P T : List α) where
  /-- `MS[i].len`: length of the longest substring of `P` starting at `i` occurring in `T`. -/
  len : Fin P.length → ℕ
  /-- `MS[i].suff`: starting position in `T` attaining `len i`. -/
  suff : Fin P.length → ℕ
  /-- `MS[i].row`: suffix-array rank with `SA[row i] = suff i`. -/
  row : Fin P.length → ℕ
  /-- `len i` equals `max_{j < |T|} lcpLen (P.drop i) (T.drop j)`. -/
  len_eq : ∀ i, len i = maxSuffixLcp P T i.1
  /-- `suff i < |T|`. -/
  suff_lt : ∀ i, suff i < T.length
  /-- `lcpLen (T.drop (suff i)) (P.drop i) = len i`. -/
  lcp_eq : ∀ i, List.lcpLen (T.drop (suff i)) (P.drop i.1) = len i
  /-- `row i < |T|`. -/
  row_lt : ∀ i, row i < T.length
  /-- `SA[row i] = suff i`. -/
  sa_row : ∀ i, saVal T (row i) = suff i

/-- Every pattern `P` and nonempty text `T` admit valid matching statistics. -/
noncomputable def MatchingStats.ofText (P : List α) {T : List α} (hT : 0 < T.length) :
    MatchingStats P T where
  len i := maxSuffixLcp P T i.1
  suff i := (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose
  row i := isaVal T (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose
  len_eq _ := rfl
  suff_lt i := (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose_spec.1
  lcp_eq i := (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose_spec.2
  row_lt i := isaVal_lt T (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose_spec.1
  sa_row i := saVal_isaVal T (exists_lcpLen_eq_maxSuffixLcp P hT i.1).choose_spec.1

/-- An exact substring match `P[i .. i + k) = T[i' .. i' + k)` of positive length `k`. -/
def IsExactMatch (P T : List α) (i i' k : ℕ) : Prop :=
  0 < k ∧ i + k ≤ P.length ∧ i' + k ≤ T.length ∧ (P.drop i).take k = (T.drop i').take k

/-- A Maximal Exact Match (MEM) `(i, i', k)` (`main.tex:160`): an exact match that cannot be
extended left or right anywhere in `T`. -/
def IsMEM (P T : List α) (i i' k : ℕ) : Prop :=
  IsExactMatch P T i i' k ∧
    (i = 0 ∨ ∀ j', ¬ IsExactMatch P T (i - 1) j' (k + 1)) ∧
    (i + k = P.length ∨ ∀ j', ¬ IsExactMatch P T i j' (k + 1))

/-- A Locally Maximal Exact Match (LEM) `(i, i', k)` (`main.tex:162`): an exact match that cannot
be simultaneously extended left in `P` and `T`, nor simultaneously extended right in `P` and `T`. -/
def IsLEM (P T : List α) (i i' k : ℕ) : Prop :=
  IsExactMatch P T i i' k ∧
    (i = 0 ∨ i' = 0 ∨ P[i - 1]? ≠ T[i' - 1]?) ∧
    (i + k = P.length ∨ i' + k = T.length ∨ P[i + k]? ≠ T[i' + k]?)

/-- An `L`-long Locally Maximal Exact Match (`main.tex:162`): a LEM of length at least `L`. -/
def IsLongLEM (P T : List α) (L i i' k : ℕ) : Prop :=
  IsLEM P T i i' k ∧ L ≤ k

omit [LinearOrder α] in
theorem isExactMatch_iff (P T : List α) (i i' k : ℕ) :
    IsExactMatch P T i i' k ↔
      0 < k ∧ i + k ≤ P.length ∧ i' + k ≤ T.length ∧ (P.drop i).take k = (T.drop i').take k :=
  Iff.rfl

omit [LinearOrder α] in
theorem isMEM_iff (P T : List α) (i i' k : ℕ) :
    IsMEM P T i i' k ↔
      IsExactMatch P T i i' k ∧
        (i = 0 ∨ ∀ j', ¬ IsExactMatch P T (i - 1) j' (k + 1)) ∧
        (i + k = P.length ∨ ∀ j', ¬ IsExactMatch P T i j' (k + 1)) :=
  Iff.rfl

omit [LinearOrder α] in
theorem isLEM_iff (P T : List α) (i i' k : ℕ) :
    IsLEM P T i i' k ↔
      IsExactMatch P T i i' k ∧
        (i = 0 ∨ i' = 0 ∨ P[i - 1]? ≠ T[i' - 1]?) ∧
        (i + k = P.length ∨ i' + k = T.length ∨ P[i + k]? ≠ T[i' + k]?) :=
  Iff.rfl

omit [LinearOrder α] in
theorem isLongLEM_iff (P T : List α) (L i i' k : ℕ) :
    IsLongLEM P T L i i' k ↔ IsLEM P T i i' k ∧ L ≤ k :=
  Iff.rfl

/-- Right-maximality of an exact match `(i, i', k)` is equivalent to
`lcpLen (P.drop i) (T.drop i') = k`. -/
theorem isExactMatch_and_rightMax_iff_lcpLen (P T : List α) {i i' k : ℕ} (hk : 0 < k) :
    (IsExactMatch P T i i' k ∧
      (i + k = P.length ∨ i' + k = T.length ∨ P[i + k]? ≠ T[i' + k]?)) ↔
      List.lcpLen (P.drop i) (T.drop i') = k := by
  constructor
  · rintro ⟨⟨_, hi, hi', htake⟩, hrmax⟩
    have hge : k ≤ List.lcpLen (P.drop i) (T.drop i') :=
      List.le_lcpLen_iff.mpr ⟨by simp; omega, by simp; omega, htake⟩
    by_contra hne
    have hgt : k + 1 ≤ List.lcpLen (P.drop i) (T.drop i') := by omega
    obtain ⟨h1, h2, htake1⟩ := List.le_lcpLen_iff.mp hgt
    simp only [List.length_drop] at h1 h2
    rcases hrmax with hp | ht | hchar
    · omega
    · omega
    · have hget := congrArg (fun l => l[k]?) htake1
      simp only [List.getElem?_take_of_lt (Nat.lt_succ_self k), List.getElem?_drop] at hget
      exact hchar hget
  · intro hlcp
    have hle := List.le_lcpLen_iff.mp (le_of_eq hlcp.symm)
    simp only [List.length_drop] at hle
    refine ⟨⟨hk, by omega, by omega, hle.2.2⟩, ?_⟩
    by_cases hp : i + k = P.length
    · exact Or.inl hp
    · by_cases ht : i' + k = T.length
      · exact Or.inr (Or.inl ht)
      · right; right
        have h1 : k < (P.drop i).length := by simp; omega
        have h2 : k < (T.drop i').length := by simp; omega
        have hne := getElem_lcpLen_ne (hlcp.symm ▸ h1) (hlcp.symm ▸ h2)
        simp only [hlcp, List.getElem_drop] at hne
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        exact fun h => hne (Option.some.inj h)

omit [LinearOrder α] in
/-- Every MEM is a LEM (`main.tex:295`). -/
theorem IsMEM.isLEM {P T : List α} {i i' k : ℕ} (h : IsMEM P T i i' k) : IsLEM P T i i' k := by
  obtain ⟨hmatch, hleft, hright⟩ := h
  obtain ⟨hk, hi, hi', htake⟩ := hmatch
  refine ⟨⟨hk, hi, hi', htake⟩, ?_, ?_⟩
  · by_cases hi0 : i = 0
    · exact Or.inl hi0
    · rcases hleft with h0 | hno
      · exact Or.inl h0
      · by_cases hi'0 : i' = 0
        · exact Or.inr (Or.inl hi'0)
        · right; right
          intro heq
          apply hno (i' - 1)
          refine ⟨by omega, by omega, by omega, ?_⟩
          have hp : i - 1 < P.length := by omega
          have ht : i' - 1 < T.length := by omega
          rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem ht] at heq
          have hchar := Option.some.inj heq
          rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons ht,
            List.take_succ_cons, List.take_succ_cons, Nat.sub_add_cancel (by omega),
            Nat.sub_add_cancel (by omega), hchar, htake]
  · by_cases hp : i + k = P.length
    · exact Or.inl hp
    · rcases hright with h0 | hno
      · exact Or.inl h0
      · by_cases ht : i' + k = T.length
        · exact Or.inr (Or.inl ht)
        · right; right
          intro heq
          apply hno i'
          refine ⟨by omega, by omega, by omega, ?_⟩
          rw [List.take_add_one, List.take_add_one, htake, List.getElem?_drop, List.getElem?_drop,
            heq]

omit [LinearOrder α] in
/-- Every `L`-long MEM is an `L`-long LEM (`main.tex:295`). -/
theorem IsMEM.isLongLEM {P T : List α} {L i i' k : ℕ} (h : IsMEM P T i i' k) (hL : L ≤ k) :
    IsLongLEM P T L i i' k :=
  ⟨h.isLEM, hL⟩

end Matches

end Papers.arxiv_2505_15698
