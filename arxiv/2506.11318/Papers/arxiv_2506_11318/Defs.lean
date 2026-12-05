module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Dynamic-Pattern String Matching

This module defines the shared mathematical carriers and specifications for the formalization of
Bruno Monteiro and Vinicius dos Santos, *"String Matching with a Dynamic Pattern"*
(`arXiv:2506.11318`), reusing the canonical suffix array, Kasai rank/LCP array, and suffix-array
search infrastructure from `CslibFrontier.Algorithms.Lean.SuffixArray`.

## Main definitions

* `Papers.arxiv_2506_11318.IsSuffixArray`, `suffixArray`, `lcpArray`, `rankArray`, `saSearch`,
  `saOccurrences`: direct aliases to `Cslib.Algorithms.Lean.SuffixArray` (`def:sa`, `main.tex:235`).
* `Papers.arxiv_2506_11318.isa`: the inverse suffix array `ISA(T)` (`rankArray |T| (SA T)`).
* `Papers.arxiv_2506_11318.lcpAdj`: the adjacent LCP array `LCP(T)` of length `|T| - 1`
  (`def:lcp`, `main.tex:242`).
* `Papers.arxiv_2506_11318.OccursAt`, `Occurs`, `occurrenceCount`: substring occurrences of a
  pattern `P` in a text `T`.
* `Papers.arxiv_2506_11318.suffixRange`: the half-open suffix range `SR(P, T) = [l, r)`
  normalized to `(0, 0)` when `P` does not occur in `T` (`def:suffixrange`, `main.tex:299`).
* `Papers.arxiv_2506_11318.IsOccurrencePartition`, `IsWeakOccurrencePartition`,
  `minPartitionSize`: occurrence partitions (`def:partition`, `main.tex:468`), relaxed partitions
  for online text (`main.tex:595`), and the minimum partition size `|P|_T`.
* `Papers.arxiv_2506_11318.PatternOp`, `OnlineOp`, `applyPatternOp`, `applyOnlineOp`:
  operation specifications for Problems 1 and 2 (`prob:dyn_pattern_static_text`,
  `prob:dyn_pattern_online_text`, `main.tex:211,577`).
-/

public section

namespace Papers.arxiv_2506_11318

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Upstream Suffix Array Carriers (`def:sa`, `main.tex:235-238`) -/

/-- Specification of the suffix array of a string (`def:sa`, `main.tex:235-238`),
referencing `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`. -/
public abbrev IsSuffixArray := @Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray

/-- The unique suffix array `SA(S)` of a string `S` (`def:sa`, `main.tex:235-238`),
referencing `Cslib.Algorithms.Lean.SuffixArray.suffixArray`. -/
public abbrev suffixArray := @Cslib.Algorithms.Lean.SuffixArray.suffixArray

/-- Inverse rank array `rankArray n sa` storing `r` at index `sa[r]`,
referencing `Cslib.Algorithms.Lean.SuffixArray.rankArray`. -/
public abbrev rankArray := @Cslib.Algorithms.Lean.SuffixArray.rankArray

/-- Zero-padded LCP array of length `|S|`,
referencing `Cslib.Algorithms.Lean.SuffixArray.lcpArray`. -/
public abbrev lcpArray := @Cslib.Algorithms.Lean.SuffixArray.lcpArray

/-- Two-bisection suffix-array rank interval search,
referencing `Cslib.Algorithms.Lean.SuffixArray.search`. -/
public abbrev saSearch := @Cslib.Algorithms.Lean.SuffixArray.search

/-- Occurrence positions in suffix-array order,
referencing `Cslib.Algorithms.Lean.SuffixArray.occurrences`. -/
public abbrev saOccurrences := @Cslib.Algorithms.Lean.SuffixArray.occurrences

/-- Uniqueness of the suffix array (`main.tex:240`), recalling `IsSuffixArray.unique`. -/
theorem suffixArray_unique {α : Type*} [LinearOrder α] {S : List α} {sa sa' : List ℕ}
    (h : IsSuffixArray S sa) (h' : IsSuffixArray S sa') : sa = sa' :=
  h.unique h'

/-- `suffixArray S` satisfies `IsSuffixArray S`, recalling `isSuffixArray_suffixArray`. -/
theorem isSuffixArray_sa {α : Type*} [LinearOrder α] (S : List α) :
    IsSuffixArray S (suffixArray S) :=
  isSuffixArray_suffixArray S

/-! ## Occurrences, Inverse Suffix Array, and Adjacent LCP Array -/

section CoreDefs

variable {α : Type*}

/-- `P` occurs in `T` at starting index `i < |T|`, meaning `P` is a prefix of `T.drop i`. -/
def OccursAt (P T : List α) (i : ℕ) : Prop :=
  i < T.length ∧ P <+: T.drop i

/-- `P` occurs as a prefix of some nonempty suffix of `T`. For nonempty `P`, this coincides
with `P <:+: T`. -/
def Occurs (P T : List α) : Prop :=
  ∃ i, OccursAt P T i

/-- Unfolding characterization of `OccursAt`. -/
theorem occursAt_iff {P T : List α} {i : ℕ} :
    OccursAt P T i ↔ i < T.length ∧ P <+: T.drop i := Iff.rfl

/-- Unfolding characterization of `Occurs`. -/
theorem occurs_iff {P T : List α} :
    Occurs P T ↔ ∃ i < T.length, P <+: T.drop i := Iff.rfl

/-- For nonempty patterns `P`, `Occurs P T` is equivalent to `List.IsInfix P T`. -/
theorem occurs_iff_isInfix {P T : List α} (hP : P ≠ []) :
    Occurs P T ↔ P <:+: T := by
  constructor
  · rintro ⟨i, hi, s, hs⟩
    refine ⟨T.take i, s, ?_⟩
    rw [List.append_assoc, hs, List.take_append_drop]
  · rintro ⟨s, t, hst⟩
    refine ⟨s.length, ?_, t, ?_⟩
    · have hlen := congrArg List.length hst
      have hpos : 0 < P.length := List.length_pos_of_ne_nil hP
      simp only [List.length_append] at hlen
      omega
    · rw [← hst, List.append_assoc, List.drop_left]

/-- Every prefix of an occurring pattern occurs in `T`. -/
theorem Occurs.of_prefix {P Q T : List α} (hPQ : P <+: Q) (hQ : Occurs Q T) :
    Occurs P T := by
  obtain ⟨i, hi, hQi⟩ := hQ
  exact ⟨i, hi, hPQ.trans hQi⟩

/-- Every suffix of a nonempty occurring pattern occurs in `T`. -/
theorem Occurs.of_suffix {P Q T : List α} (hP : P ≠ []) (hPQ : P <:+ Q) (hQ : Occurs Q T) :
    Occurs P T := by
  have hQne : Q ≠ [] := by
    rintro rfl
    exact hP (List.eq_nil_of_suffix_nil hPQ)
  exact (occurs_iff_isInfix hP).mpr (hPQ.isInfix.trans ((occurs_iff_isInfix hQne).mp hQ))

/-- Every nonempty substring (`IsInfix`) of an occurring pattern occurs in `T`. -/
theorem Occurs.of_infix {P Q T : List α} (hP : P ≠ []) (hPQ : P <:+: Q) (hQ : Occurs Q T) :
    Occurs P T := by
  have hQne : Q ≠ [] := by
    rintro rfl
    obtain ⟨s, t, hst⟩ := hPQ
    have := congrArg List.length hst
    simp only [List.length_append, List.length_nil] at this
    exact hP (List.eq_nil_of_length_eq_zero (by omega))
  exact (occurs_iff_isInfix hP).mpr (hPQ.trans ((occurs_iff_isInfix hQne).mp hQ))

/-- Prepending a character to `T` preserves all existing occurrences. -/
theorem Occurs.cons_text {P T : List α} (c : α) (h : Occurs P T) :
    Occurs P (c :: T) := by
  obtain ⟨i, hi, hpre⟩ := h
  exact ⟨i + 1, by simp only [List.length_cons]; omega,
    by simpa only [List.drop_succ_cons] using hpre⟩

/-- An occurrence in `c :: T` either is a prefix of `c :: T` or occurs in `T`. -/
theorem occurs_cons_text_iff {P T : List α} {c : α} :
    Occurs P (c :: T) ↔ P <+: c :: T ∨ Occurs P T := by
  constructor
  · rintro ⟨i, hi, hpre⟩
    cases i with
    | zero => exact Or.inl (by simpa only [List.drop_zero] using hpre)
    | succ i =>
      exact Or.inr ⟨i, by simp only [List.length_cons] at hi; omega,
        by simpa only [List.drop_succ_cons] using hpre⟩
  · rintro (hpre | h)
    · exact ⟨0, by simp only [List.length_cons]; omega,
        by simpa only [List.drop_zero] using hpre⟩
    · exact h.cons_text c

/-- A singleton character `[c]` occurs in `T` iff `c ∈ T`. -/
theorem occurs_singleton_iff {c : α} {T : List α} :
    Occurs [c] T ↔ c ∈ T := by
  rw [occurs_iff_isInfix (List.cons_ne_nil c [])]
  constructor
  · rintro ⟨s, t, rfl⟩
    simp
  · intro h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem h
    exact ⟨s, t, by simp⟩

/-- Computable decidability of `OccursAt P T i`. -/
instance instDecidableOccursAt [DecidableEq α] (P T : List α) (i : ℕ) :
    Decidable (OccursAt P T i) :=
  inferInstanceAs (Decidable (i < T.length ∧ P <+: T.drop i))

/-- Computable decidability of `Occurs P T`. -/
instance instDecidableOccurs [DecidableEq α] (P T : List α) :
    Decidable (Occurs P T) :=
  decidable_of_iff (∃ i ∈ List.range T.length, P <+: T.drop i) (by
    simp only [List.mem_range, occurs_iff])

/-- Exact number of starting positions `i < |T|` where `P` occurs in `T`. -/
def occurrenceCount [DecidableEq α] (P T : List α) : ℕ :=
  ((List.range T.length).filter fun i => decide (P <+: T.drop i)).length

/-- `occurrenceCount P T > 0` iff `P` occurs in `T`. -/
theorem occurrenceCount_pos_iff [DecidableEq α] {P T : List α} :
    0 < occurrenceCount P T ↔ Occurs P T := by
  simp only [occurrenceCount, List.length_pos_iff_exists_mem, List.mem_filter, List.mem_range,
    decide_eq_true_eq, occurs_iff]

/-- `occurrenceCount P T = 0` iff `P` does not occur in `T`. -/
theorem occurrenceCount_eq_zero_iff [DecidableEq α] {P T : List α} :
    occurrenceCount P T = 0 ↔ ¬ Occurs P T := by
  rw [← occurrenceCount_pos_iff]
  omega

end CoreDefs

section SuffixArrayAPI

variable {α : Type*} [LinearOrder α]

/-- Length of `suffixArray T` equals `|T|`. -/
@[simp]
theorem length_sa (T : List α) : (suffixArray T).length = T.length :=
  (isSuffixArray_sa T).length_eq

/-- Every entry of `suffixArray T` is strictly less than `|T|`. -/
theorem sa_getElem_lt (T : List α) {r : ℕ} (hr : r < T.length) :
    (suffixArray T)[r]'(by rw [length_sa]; exact hr) < T.length :=
  (isSuffixArray_sa T).getElem_lt (by rw [length_sa]; exact hr)

/-- Suffixes indexed by `suffixArray T` are strictly increasing in rank. -/
theorem sa_drop_lt_drop (T : List α) {r r' : ℕ} (hrr' : r < r') (hr' : r' < T.length) :
    T.drop ((suffixArray T)[r]'(by rw [length_sa]; omega)) <
      T.drop ((suffixArray T)[r']'(by rw [length_sa]; exact hr')) :=
  (isSuffixArray_sa T).drop_lt_drop hrr' (by rw [length_sa]; exact hr')

/-- Rank order is suffix order in `suffixArray T`. -/
theorem sa_lt_iff_drop_lt (T : List α) {r r' : ℕ} (hr : r < T.length) (hr' : r' < T.length) :
    r < r' ↔
      T.drop ((suffixArray T)[r]'(by rw [length_sa]; exact hr)) <
        T.drop ((suffixArray T)[r']'(by rw [length_sa]; exact hr')) :=
  (isSuffixArray_sa T).lt_iff_drop_lt (by rw [length_sa]; exact hr) (by rw [length_sa]; exact hr')

/-- The inverse suffix array `ISA(T)` (`main.tex:281`), implemented via `rankArray`. -/
def isa (T : List α) : Array ℕ :=
  rankArray T.length (suffixArray T)

@[simp]
theorem size_isa (T : List α) : (isa T).size = T.length :=
  size_rankArray T.length (suffixArray T)

/-- `ISA(T)[SA(T)[r]] = r` for every valid rank `r < |T|`. -/
theorem isa_sa (T : List α) {r : ℕ} (hr : r < T.length) :
    (isa T)[(suffixArray T)[r]'(by rw [length_sa]; exact hr)]'(by
      rw [size_isa]; exact sa_getElem_lt T hr) = r := by
  have hsa := isSuffixArray_sa T
  have hlt : (suffixArray T)[r]'(by rw [length_sa]; exact hr) < (isa T).size := by
    rw [size_isa]; exact sa_getElem_lt T hr
  rw [← getElem!_pos (isa T) _ hlt]
  exact getElem!_rankArray hsa.nodup (fun i hi => hsa.mem_iff.mp hi) (by rw [length_sa]; exact hr)

/-- Every entry `ISA(T)[i]` for `i < |T|` is a valid rank `< |T|`. -/
theorem isa_lt (T : List α) {i : ℕ} (hi : i < T.length) :
    (isa T)[i]'(by rw [size_isa]; exact hi) < T.length := by
  obtain ⟨r, hr, hri⟩ := (isSuffixArray_sa T).exists_getElem_eq hi
  have hr' : r < T.length := by rwa [length_sa] at hr
  have h := isa_sa T hr'
  simp only [hri] at h
  omega

/-- `SA(T)[ISA(T)[i]] = i` for every valid text position `i < |T|`. -/
theorem sa_isa (T : List α) {i : ℕ} (hi : i < T.length) :
    (suffixArray T)[(isa T)[i]'(by rw [size_isa]; exact hi)]'(by
      rw [length_sa]; exact isa_lt T hi) = i := by
  obtain ⟨r, hr, hri⟩ := (isSuffixArray_sa T).exists_getElem_eq hi
  have hr' : r < T.length := by rwa [length_sa] at hr
  have h := isa_sa T hr'
  simp only [hri] at h
  simp only [h, hri]

/-- `ISA` order is suffix lexicographic order. -/
theorem isa_lt_iff_drop_lt (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    (isa T)[i]'(by rw [size_isa]; exact hi) < (isa T)[j]'(by rw [size_isa]; exact hj) ↔
      T.drop i < T.drop j := by
  have h := sa_lt_iff_drop_lt T (isa_lt T hi) (isa_lt T hj)
  simpa only [sa_isa T hi, sa_isa T hj] using h

/-- `ISA` is injective on `[0, |T|)`. -/
theorem isa_inj (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (heq : (isa T)[i]'(by rw [size_isa]; exact hi) = (isa T)[j]'(by rw [size_isa]; exact hj)) :
    i = j := by
  have h1 := sa_isa T hi
  have h2 := sa_isa T hj
  simp only [heq] at h1
  exact h1.symm.trans h2

/-- The adjacent LCP array `LCP(T)` of length `|T| - 1` (`def:lcp`, `main.tex:242-245`),
defined as the tail of `Cslib.Algorithms.Lean.SuffixArray.lcpArray`. -/
def lcpAdj (T : List α) : List ℕ :=
  (lcpArray T (suffixArray T)).tail

@[simp]
theorem length_lcpAdj (T : List α) : (lcpAdj T).length = T.length - 1 := by
  rw [lcpAdj, List.length_tail, length_lcpArray, length_sa]

/-- Entry `i` of `lcpAdj T` is `lcpLen` of the `i`-th and `(i + 1)`-th smallest suffixes
(`def:lcp`, `main.tex:243`). -/
theorem getElem_lcpAdj (T : List α) {i : ℕ} (hi : i + 1 < T.length) :
    (lcpAdj T)[i]'(by rw [length_lcpAdj]; omega) =
      List.lcpLen
        (T.drop ((suffixArray T)[i]'(by rw [length_sa]; omega)))
        (T.drop ((suffixArray T)[i + 1]'(by rw [length_sa]; exact hi))) := by
  have hpos : i + 1 < (lcpArray T (suffixArray T)).length := by
    rw [length_lcpArray, length_sa]; exact hi
  simp only [lcpAdj, List.getElem_tail]
  rw [getElem_lcpArray_of_pos T (suffixArray T) hpos (Nat.succ_pos i)]
  simp only [Nat.add_sub_cancel]

/-- The suffix range `SR(P, T)` represented as a half-open interval `[l, r)`, normalized to
`(0, 0)` when `P` does not occur in `T` (`def:suffixrange`, `main.tex:299-302`). -/
def suffixRange (T P : List α) : ℕ × ℕ :=
  let r := search T (suffixArray T) P
  if r.1 = r.2 then (0, 0) else r

/-- Main specification of `suffixRange T P`: `l ≤ r ≤ |T|` and rank `k` belongs to `[l, r)`
iff `P` is a prefix of `T.drop SA[k]`. -/
theorem suffixRange_spec (T P : List α) :
    (suffixRange T P).1 ≤ (suffixRange T P).2 ∧ (suffixRange T P).2 ≤ T.length ∧
      ∀ (k : ℕ) (hk : k < T.length),
        P <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔
          (suffixRange T P).1 ≤ k ∧ k < (suffixRange T P).2 := by
  obtain ⟨h1, h2, hspec⟩ := search_spec (isSuffixArray_sa T) P
  rw [length_sa] at h2
  dsimp only [suffixRange]
  split_ifs with heq
  · refine ⟨le_rfl, Nat.zero_le _, fun k hk => ?_⟩
    have hk' := hspec k (by rw [length_sa]; exact hk)
    rw [heq] at hk'
    constructor
    · intro hp; have := hk'.mp hp; omega
    · intro h; omega
  · exact ⟨h1, h2, fun k hk => hspec k (by rw [length_sa]; exact hk)⟩

/-- `P` occurs in `T` iff its suffix range is nonempty (`l < r`). -/
theorem occurs_iff_suffixRange_lt (T P : List α) :
    Occurs P T ↔ (suffixRange T P).1 < (suffixRange T P).2 := by
  obtain ⟨h1, h2, hspec⟩ := suffixRange_spec T P
  constructor
  · rintro ⟨i, hi, hpre⟩
    have hlt := isa_lt T hi
    have hmem := (hspec _ hlt).mp (by rwa [sa_isa T hi])
    omega
  · intro hlt
    have hk : (suffixRange T P).1 < T.length := by omega
    exact ⟨(suffixArray T)[(suffixRange T P).1]'(by rw [length_sa]; exact hk),
      sa_getElem_lt T hk, (hspec _ hk).mpr ⟨le_rfl, hlt⟩⟩

/-- If `P` does not occur in `T`, then `suffixRange T P = (0, 0)` (`def:suffixrange`). -/
theorem suffixRange_eq_zero_of_not_occurs {T P : List α} (h : ¬ Occurs P T) :
    suffixRange T P = (0, 0) := by
  have hge : ¬ (suffixRange T P).1 < (suffixRange T P).2 := by
    rwa [← occurs_iff_suffixRange_lt]
  have h1 := (suffixRange_spec T P).1
  dsimp only [suffixRange] at h1 hge ⊢
  split_ifs with heq
  · rfl
  · simp only [heq, ↓reduceIte] at h1 hge
    omega

/-- Uniqueness of nonempty suffix ranges: any nonempty `[l, r)` characterizing the matching
ranks equals `suffixRange T P`. -/
theorem suffixRange_eq_of_spec {T P : List α} {l r : ℕ} (hlr : l < r) (hr : r ≤ T.length)
    (hspec : ∀ (k : ℕ) (hk : k < T.length),
      P <+: T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ↔ l ≤ k ∧ k < r) :
    suffixRange T P = (l, r) := by
  obtain ⟨h1, h2, hsr⟩ := suffixRange_spec T P
  have hl_mem : (suffixRange T P).1 ≤ l ∧ l < (suffixRange T P).2 :=
    (hsr l (by omega)).mp ((hspec l (by omega)).mpr ⟨le_rfl, hlr⟩)
  have hr1_mem : (suffixRange T P).1 ≤ r - 1 ∧ r - 1 < (suffixRange T P).2 :=
    (hsr (r - 1) (by omega)).mp ((hspec (r - 1) (by omega)).mpr ⟨by omega, by omega⟩)
  have hsr1_mem : l ≤ (suffixRange T P).1 ∧ (suffixRange T P).1 < r :=
    (hspec (suffixRange T P).1 (by omega)).mp
      ((hsr (suffixRange T P).1 (by omega)).mpr ⟨le_rfl, by omega⟩)
  have hsr2_mem : l ≤ (suffixRange T P).2 - 1 ∧ (suffixRange T P).2 - 1 < r :=
    (hspec ((suffixRange T P).2 - 1) (by omega)).mp
      ((hsr ((suffixRange T P).2 - 1) (by omega)).mpr ⟨by omega, by omega⟩)
  ext <;> omega

/-- The suffix range of the empty pattern is `(0, |T|)`. -/
theorem suffixRange_nil (T : List α) : suffixRange T [] = (0, T.length) := by
  rcases Nat.eq_zero_or_pos T.length with h0 | hpos
  · have hno : ¬ Occurs ([] : List α) T := by rintro ⟨i, hi, _⟩; omega
    rw [suffixRange_eq_zero_of_not_occurs hno, h0]
  · exact suffixRange_eq_of_spec hpos le_rfl (fun k hk => by simp [hk])

/-- The length `r - l` of `suffixRange T P` equals `occurrenceCount P T`. -/
theorem suffixRange_len_eq_occurrenceCount (T P : List α) :
    (suffixRange T P).2 - (suffixRange T P).1 = occurrenceCount P T := by
  have hsa := isSuffixArray_sa T
  have hfilt : ((suffixArray T).filter fun i => decide (P <+: T.drop i)).length =
      occurrenceCount P T := by
    rw [occurrenceCount]
    exact (hsa.perm.filter _).length_eq
  rw [← hfilt]
  have hnd1 : (saOccurrences T (suffixArray T) P).Nodup := by
    have hsub : (saOccurrences T (suffixArray T) P).Sublist (suffixArray T) := by
      dsimp only [saOccurrences, occurrences]
      exact (List.drop_sublist _ _).trans (List.take_sublist _ _)
    exact hsub.nodup hsa.nodup
  have hnd2 : ((suffixArray T).filter fun i => decide (P <+: T.drop i)).Nodup :=
    hsa.nodup.filter _
  have hmem : ∀ i, i ∈ saOccurrences T (suffixArray T) P ↔
      i ∈ (suffixArray T).filter fun i => decide (P <+: T.drop i) := by
    intro i
    rw [mem_occurrences hsa P, List.mem_filter, hsa.mem_iff, decide_eq_true_eq]
  have hlen_occ : (saOccurrences T (suffixArray T) P).length =
      ((suffixArray T).filter fun i => decide (P <+: T.drop i)).length :=
    ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem).length_eq
  rw [← hlen_occ]
  obtain ⟨h1, h2, _⟩ := search_spec hsa P
  have hlen_sr : (saOccurrences T (suffixArray T) P).length =
      (search T (suffixArray T) P).2 - (search T (suffixArray T) P).1 := by
    dsimp only [saOccurrences, occurrences]
    rw [List.length_drop, List.length_take, Nat.min_eq_left h2]
  rw [hlen_sr]
  dsimp only [suffixRange]
  split_ifs with heq
  · omega
  · rfl

end SuffixArrayAPI

/-! ## Occurrence Partitions (`def:partition`, `main.tex:468-478`) -/

section Partitions

variable {α : Type*}

/-- A relaxed (weak) occurrence partition of `P` with respect to `T` (`main.tex:595`):
a factorization into nonempty pieces whose concatenation is `P`, where each piece either occurs
in `T` or is a single character not occurring in `T` (without requiring maximality). -/
structure IsWeakOccurrencePartition (T P : List α) (parts : List (List α)) : Prop where
  /-- Every piece in the partition is nonempty. -/
  nonempty : ∀ Q ∈ parts, Q ≠ []
  /-- Concatenating all pieces recovers the pattern `P`. -/
  flatten_eq : parts.flatten = P
  /-- Occurrence property (`def:partition` item 1). -/
  occurs_or_single : ∀ Q ∈ parts, Occurs Q T ∨ (Q.length = 1 ∧ ¬ Occurs Q T)

/-- An occurrence partition of `P` with respect to `T` (`def:partition`, `main.tex:468-478`):
a weak occurrence partition that also satisfies the maximality property (`P_i ++ P_{i+1}` does
not occur in `T` for every adjacent pair). -/
structure IsOccurrencePartition (T P : List α) (parts : List (List α)) : Prop
    extends IsWeakOccurrencePartition T P parts where
  /-- Maximality property (`def:partition` item 2): no adjacent pair concatenates to an
  occurring substring of `T`. -/
  maximal : ∀ i (hi : i + 1 < parts.length),
    ¬ Occurs (parts[i] ++ parts[i + 1]) T

/-- In a weak occurrence partition, the number of pieces is at most `|P|`. -/
theorem IsWeakOccurrencePartition.length_le {T P : List α} {parts : List (List α)}
    (h : IsWeakOccurrencePartition T P parts) : parts.length ≤ P.length := by
  rw [← h.flatten_eq]
  have hne := h.nonempty
  clear h
  induction parts with
  | nil => simp
  | cons Q rest ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have hQ : 1 ≤ Q.length := List.length_pos_of_ne_nil (hne Q List.mem_cons_self)
    have hrest := ih (fun R hR => hne R (List.mem_cons_of_mem _ hR))
    omega

/-- Splitting a list of singletons into a weak occurrence partition always succeeds. -/
theorem singleton_isWeakOccurrencePartition (T P : List α) :
    IsWeakOccurrencePartition T P (P.map fun c => [c]) where
  nonempty Q hQ := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hQ
    exact List.cons_ne_nil c []
  flatten_eq := by
    induction P with
    | nil => rfl
    | cons c cs ih => simp [ih]
  occurs_or_single Q hQ := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hQ
    classical
    by_cases ho : Occurs [c] T
    · exact Or.inl ho
    · exact Or.inr ⟨rfl, ho⟩

/-- Greedy merging of adjacent occurring pairs turns any weak occurrence partition into a
maximal occurrence partition without increasing the number of pieces. -/
private def mergeAdjacent [DecidableEq α] (T : List α) : List (List α) → List (List α)
  | [] => []
  | [Q] => [Q]
  | Q₁ :: Q₂ :: rest =>
    if Occurs (Q₁ ++ Q₂) T then
      mergeAdjacent T ((Q₁ ++ Q₂) :: rest)
    else
      Q₁ :: mergeAdjacent T (Q₂ :: rest)
termination_by parts => parts.length

private theorem mergeAdjacent_head_prefix [DecidableEq α] (T : List α)
    (parts : List (List α)) :
    match parts with
    | [] => True
    | A :: _ =>
      match mergeAdjacent T parts with
      | [] => False
      | B :: _ => A <+: B := by
  fun_induction mergeAdjacent T parts with
  | case1 => trivial
  | case2 X => exact List.prefix_refl X
  | case3 X Y zs _ ih =>
    generalize hma : mergeAdjacent T ((X ++ Y) :: zs) = res at ih ⊢
    cases res with
    | nil => exact ih
    | cons B _ => exact (List.prefix_append X Y).trans ih
  | case4 X Y zs _ _ => exact List.prefix_refl X

private theorem mergeAdjacent_preserves [DecidableEq α] (T : List α) (parts : List (List α))
    (h : IsWeakOccurrencePartition T parts.flatten parts) :
    IsOccurrencePartition T parts.flatten (mergeAdjacent T parts) ∧
      (mergeAdjacent T parts).length ≤ parts.length := by
  fun_induction mergeAdjacent T parts with
  | case1 =>
    exact ⟨⟨h, fun i hi => by simp at hi⟩, le_rfl⟩
  | case2 Q =>
    exact ⟨⟨h, fun i hi => by simp at hi⟩, le_rfl⟩
  | case3 Q₁ Q₂ rest hocc ih =>
    have hne1 := h.nonempty Q₁ List.mem_cons_self
    have hflat : ((Q₁ ++ Q₂) :: rest).flatten = (Q₁ :: Q₂ :: rest).flatten := by
      simp [List.append_assoc]
    have hw : IsWeakOccurrencePartition T ((Q₁ ++ Q₂) :: rest).flatten ((Q₁ ++ Q₂) :: rest) :=
      { nonempty := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact List.append_ne_nil_of_left_ne_nil hne1 Q₂
          · exact h.nonempty R (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR'))
        flatten_eq := rfl
        occurs_or_single := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact Or.inl hocc
          · exact h.occurs_or_single R (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR')) }
    obtain ⟨hop, hlen⟩ := ih hw
    rw [hflat] at hop
    exact ⟨hop, by simp only [List.length_cons] at hlen ⊢; omega⟩
  | case4 Q₁ Q₂ rest hnot ih =>
    have hw : IsWeakOccurrencePartition T (Q₂ :: rest).flatten (Q₂ :: rest) :=
      { nonempty := fun R hR => h.nonempty R (List.mem_cons_of_mem _ hR)
        flatten_eq := rfl
        occurs_or_single := fun R hR => h.occurs_or_single R (List.mem_cons_of_mem _ hR) }
    obtain ⟨hop, hlen⟩ := ih hw
    have haux := mergeAdjacent_head_prefix T (Q₂ :: rest)
    dsimp only at haux
    generalize hres : mergeAdjacent T (Q₂ :: rest) = res at hop hlen haux ⊢
    cases res with
    | nil => exact haux.elim
    | cons hd tl =>
      refine ⟨{
        nonempty := fun R hR => by
          rcases List.mem_cons.mp hR with hEQ | hR'
          · rw [hEQ]; exact h.nonempty Q₁ List.mem_cons_self
          · exact hop.nonempty R hR'
        flatten_eq := by simp only [List.flatten_cons, hop.flatten_eq]
        occurs_or_single := fun R hR => by
          rcases List.mem_cons.mp hR with hEQ | hR'
          · rw [hEQ]; exact h.occurs_or_single Q₁ List.mem_cons_self
          · exact hop.occurs_or_single R hR'
        maximal := fun i hi => by
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            intro hocc_hd
            exact hnot (hocc_hd.of_prefix ((List.prefix_append_right_inj Q₁).mpr haux))
          | succ i =>
            simp only [List.getElem_cons_succ]
            exact hop.maximal i (by simp only [List.length_cons] at hi ⊢; omega)
      }, by simp only [List.length_cons] at hlen ⊢; omega⟩

/-- Every pattern `P` admits at least one occurrence partition with respect to any text `T`. -/
theorem exists_isOccurrencePartition (T P : List α) :
    ∃ parts, IsOccurrencePartition T P parts := by
  classical
  have hw := singleton_isWeakOccurrencePartition T P
  have hw' : IsWeakOccurrencePartition T (P.map fun c => [c]).flatten (P.map fun c => [c]) := by
    rwa [hw.flatten_eq]
  obtain ⟨hop, _⟩ := mergeAdjacent_preserves T (P.map fun c => [c]) hw'
  rw [hw.flatten_eq] at hop
  exact ⟨_, hop⟩

/-- The minimum size `|P|_T` of an occurrence partition of `P` with respect to `T`
(`def:partition`, `main.tex:477`). -/
noncomputable def minPartitionSize (T P : List α) : ℕ :=
  sInf {k : ℕ | ∃ parts, IsOccurrencePartition T P parts ∧ parts.length = k}

/-- Every occurrence partition of `P` has length at least `minPartitionSize T P`. -/
theorem minPartitionSize_le {T P : List α} {parts : List (List α)}
    (h : IsOccurrencePartition T P parts) :
    minPartitionSize T P ≤ parts.length :=
  Nat.sInf_le ⟨parts, h, rfl⟩

/-- There exists an occurrence partition attaining `minPartitionSize T P`. -/
theorem exists_minPartitionSize (T P : List α) :
    ∃ parts, IsOccurrencePartition T P parts ∧ parts.length = minPartitionSize T P := by
  obtain ⟨parts₀, hp₀⟩ := exists_isOccurrencePartition T P
  have hne : ({k : ℕ | ∃ parts, IsOccurrencePartition T P parts ∧ parts.length = k}).Nonempty :=
    ⟨parts₀.length, parts₀, hp₀, rfl⟩
  exact Nat.sInf_mem hne

/-- `minPartitionSize T P ≤ |P|`. -/
theorem minPartitionSize_le_length (T P : List α) :
    minPartitionSize T P ≤ P.length := by
  obtain ⟨parts, hp, hlen⟩ := exists_minPartitionSize T P
  rw [← hlen]
  exact hp.toIsWeakOccurrencePartition.length_le

/-- For the empty pattern, `minPartitionSize T [] = 0`. -/
@[simp]
theorem minPartitionSize_nil (T : List α) : minPartitionSize T [] = 0 := by
  have h0 : IsOccurrencePartition T [] [] :=
    { nonempty := fun _ h => nomatch h
      flatten_eq := rfl
      occurs_or_single := fun _ h => nomatch h
      maximal := fun _ hi => by simp at hi }
  exact Nat.eq_zero_of_le_zero (minPartitionSize_le h0)

end Partitions

/-! ## Dynamic Pattern & Online Text Problem Specifications (`main.tex:211,577`) -/

section ProblemSpecs

variable {α : Type*}

/-- Operations on a dynamic pattern (`prob:dyn_pattern_static_text`, `main.tex:211-224`). -/
inductive PatternOp (α : Type*) where
  /-- Pattern search: replace the current pattern with `P`. -/
  | search (P : List α)
  /-- Insert character `c` at position `i` (`0 ≤ i ≤ |P|`). -/
  | insertChar (i : ℕ) (c : α)
  /-- Delete the character at position `i` (`0 ≤ i < |P|`). -/
  | deleteChar (i : ℕ)
  /-- Delete substring `P[i..j)` (`0 ≤ i ≤ j ≤ |P|`). -/
  | deleteSub (i j : ℕ)
  /-- Transpose substring `P[i..j)` to position `t` in `P[0..i) ++ P[j..|P|)`
  (`0 ≤ i ≤ j ≤ |P|`, `0 ≤ t ≤ |P| - (j - i)`). -/
  | transposeSub (i j t : ℕ)
  /-- Copy substring `P[i..j)` and paste it at position `t` in `P`
  (`0 ≤ i ≤ j ≤ |P|`, `0 ≤ t ≤ |P|`). -/
  | copySub (i j t : ℕ)
  deriving DecidableEq, Repr

/-- Admissibility predicate for `PatternOp` on pattern `P`. -/
def PatternOp.Valid (P : List α) : PatternOp α → Prop
  | .search _ => True
  | .insertChar i _ => i ≤ P.length
  | .deleteChar i => i < P.length
  | .deleteSub i j => i ≤ j ∧ j ≤ P.length
  | .transposeSub i j t => i ≤ j ∧ j ≤ P.length ∧ t ≤ P.length - (j - i)
  | .copySub i j t => i ≤ j ∧ j ≤ P.length ∧ t ≤ P.length

/-- Admissibility equation for `PatternOp.search`. -/
theorem PatternOp.valid_search (P P' : List α) : PatternOp.Valid P (.search P') = True := by rfl

/-- Admissibility equation for `PatternOp.insertChar`. -/
theorem PatternOp.valid_insertChar (P : List α) (i : ℕ) (c : α) :
    PatternOp.Valid P (.insertChar i c) = (i ≤ P.length) := by rfl

/-- Admissibility equation for `PatternOp.deleteChar`. -/
theorem PatternOp.valid_deleteChar (P : List α) (i : ℕ) :
    PatternOp.Valid P (.deleteChar i) = (i < P.length) := by rfl

/-- Admissibility equation for `PatternOp.deleteSub`. -/
theorem PatternOp.valid_deleteSub (P : List α) (i j : ℕ) :
    PatternOp.Valid P (.deleteSub i j) = (i ≤ j ∧ j ≤ P.length) := by rfl

/-- Admissibility equation for `PatternOp.transposeSub`. -/
theorem PatternOp.valid_transposeSub (P : List α) (i j t : ℕ) :
    PatternOp.Valid P (.transposeSub i j t) =
      (i ≤ j ∧ j ≤ P.length ∧ t ≤ P.length - (j - i)) := by rfl

/-- Admissibility equation for `PatternOp.copySub`. -/
theorem PatternOp.valid_copySub (P : List α) (i j t : ℕ) :
    PatternOp.Valid P (.copySub i j t) = (i ≤ j ∧ j ≤ P.length ∧ t ≤ P.length) := by rfl

/-- Semantic effect of `PatternOp` on a pattern `P`. -/
def applyPatternOp (P : List α) : PatternOp α → List α
  | .search P' => P'
  | .insertChar i c => P.take i ++ [c] ++ P.drop i
  | .deleteChar i => P.take i ++ P.drop (i + 1)
  | .deleteSub i j => P.take i ++ P.drop j
  | .transposeSub i j t =>
    let sub := (P.drop i).take (j - i)
    let rest := P.take i ++ P.drop j
    rest.take t ++ sub ++ rest.drop t
  | .copySub i j t =>
    let sub := (P.drop i).take (j - i)
    P.take t ++ sub ++ P.drop t

@[simp]
theorem applyPatternOp_search (P P' : List α) : applyPatternOp P (.search P') = P' := by rfl

@[simp]
theorem applyPatternOp_insertChar (P : List α) (i : ℕ) (c : α) :
    applyPatternOp P (.insertChar i c) = P.take i ++ [c] ++ P.drop i := by rfl

@[simp]
theorem applyPatternOp_deleteChar (P : List α) (i : ℕ) :
    applyPatternOp P (.deleteChar i) = P.take i ++ P.drop (i + 1) := by rfl

@[simp]
theorem applyPatternOp_deleteSub (P : List α) (i j : ℕ) :
    applyPatternOp P (.deleteSub i j) = P.take i ++ P.drop j := by rfl

@[simp]
theorem applyPatternOp_transposeSub (P : List α) (i j t : ℕ) :
    applyPatternOp P (.transposeSub i j t) =
      (P.take i ++ P.drop j).take t ++ (P.drop i).take (j - i) ++
        (P.take i ++ P.drop j).drop t := by rfl

@[simp]
theorem applyPatternOp_copySub (P : List α) (i j t : ℕ) :
    applyPatternOp P (.copySub i j t) =
      P.take t ++ (P.drop i).take (j - i) ++ P.drop t := by rfl

/-- Operations for Dynamic Pattern and Online Text Matching
(`prob:dyn_pattern_online_text`, `main.tex:577-593`). -/
inductive OnlineOp (α : Type*) where
  /-- Apply a pattern operation. -/
  | pattern (op : PatternOp α)
  /-- Prepend a new symbol `c` to the left of the text `T`. -/
  | extendTextLeft (c : α)
  deriving DecidableEq, Repr

/-- Admissibility predicate for `OnlineOp` on state `(T, P)`. -/
def OnlineOp.Valid (s : List α × List α) : OnlineOp α → Prop
  | .pattern op => op.Valid s.2
  | .extendTextLeft _ => True

/-- Admissibility equation for `OnlineOp.pattern`. -/
theorem OnlineOp.valid_pattern (s : List α × List α) (op : PatternOp α) :
    OnlineOp.Valid s (.pattern op) = op.Valid s.2 := by rfl

/-- Admissibility equation for `OnlineOp.extendTextLeft`. -/
theorem OnlineOp.valid_extendTextLeft (s : List α × List α) (c : α) :
    OnlineOp.Valid s (.extendTextLeft c) = True := by rfl

/-- Semantic effect of `OnlineOp` on `(T, P)`. -/
def applyOnlineOp (s : List α × List α) : OnlineOp α → List α × List α
  | .pattern op => (s.1, applyPatternOp s.2 op)
  | .extendTextLeft c => (c :: s.1, s.2)

@[simp]
theorem applyOnlineOp_pattern (s : List α × List α) (op : PatternOp α) :
    applyOnlineOp s (.pattern op) = (s.1, applyPatternOp s.2 op) := by rfl

@[simp]
theorem applyOnlineOp_extendTextLeft (s : List α × List α) (c : α) :
    applyOnlineOp s (.extendTextLeft c) = (c :: s.1, s.2) := by rfl

end ProblemSpecs

end Papers.arxiv_2506_11318
