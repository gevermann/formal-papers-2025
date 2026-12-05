module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22404.KmerRepresentation
public import Mathlib.Data.Char
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate

import Mathlib.Data.List.Sort

/-!
# Burrows-Wheeler Transform, LF-Mapping Inversion, and Run-Length Encoding

This module formalizes Section 2.6 (, Example `\ref{ex:bwt}`), Section 2.7
(combining BWT with compressed text representations), and Section 3 Stage 5 (Eq. (1) / Figure 1
BWT + RLE pipeline):

1. **Cyclic rotation matrix and BWT**: `bwtRotations` (via canonical `List.rotate`),
   `bwtRotations_eq_cyclicPermutations` (identifying `bwtRotations` with `List.cyclicPermutations`),
   `bwtSortedMatrix`, `bwtLastColumn`, and `bwtPrimaryIndex` (using canonical `LinearOrder Char`).
2. **LF-mapping and exact BWT inversion**: `lfStep` and `bwtInverse`, proving
   `bwtInverse (bwtLastColumn s) (bwtPrimaryIndex s) = s` whenever `(bwtRotations s).Nodup` (in
   particular whenever `s` ends with a unique sentinel character).
3. **Run-length encoding (RLE)**: `rleEncode`, `rleDecode`, unconditional round-trip
   `rleDecode_rleEncode`, and `rleDisplayWeight`.
4. **End-to-end MCTR + BWT + RLE lossless reconstruction**: `serializeWords`, `splitOnDelim`,
   `mctrBwtRle_lossless`, plus computational verification of Example 1 (`BANANA$` → `ANNB$AA` →
   `AN2B$A2`) and Section 3 Stage 5 (`ATAC,CATCAT,ATGA,ATGCT$` → `TTACGTC$C,,AT,GTTCAAAAA` →
   `T2ACGTC$C,2AT,GT2CA5`
   of display weight 20 (stated as 19 in Section 3 Stage 5; see README.md)).

## Main declarations

- `Papers.arxiv_2510_22404.bwtRotations`,
  `Papers.arxiv_2510_22404.bwtRotations_eq_cyclicPermutations`,
  `Papers.arxiv_2510_22404.bwtSortedMatrix`, `Papers.arxiv_2510_22404.bwtLastColumn`,
  `Papers.arxiv_2510_22404.bwtPrimaryIndex`
- `Papers.arxiv_2510_22404.lfStep`, `Papers.arxiv_2510_22404.bwtInverse`,
  `Papers.arxiv_2510_22404.bwtInverse_bwtLastColumn`
- `Papers.arxiv_2510_22404.rleEncode`, `Papers.arxiv_2510_22404.rleDecode`,
  `Papers.arxiv_2510_22404.rleDecode_rleEncode`, `Papers.arxiv_2510_22404.natDecimalDigits`,
  `Papers.arxiv_2510_22404.natDecimalDigits_eq_one_of_le_nine`,
  `Papers.arxiv_2510_22404.rleDisplayWeight`
- `Papers.arxiv_2510_22404.serializeWords`, `Papers.arxiv_2510_22404.length_serializeWords`,
  `Papers.arxiv_2510_22404.length_serializeWords_le`,
  `Papers.arxiv_2510_22404.splitOnDelim`, `Papers.arxiv_2510_22404.mctrBwtRle_lossless`,
  `Papers.arxiv_2510_22404.example_bwt_banana`,
  `Papers.arxiv_2510_22404.example_fig1_bwt_rle`,
  `Papers.arxiv_2510_22404.rleEncode_example_fig1`,
  `Papers.arxiv_2510_22404.counterexample_stage5_rle_weight`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 2.6 (, Example `\ref{ex:bwt}`): `bwtRotations`,
    `bwtRotations_eq_cyclicPermutations` (via canonical `List.rotate` and
    `List.cyclicPermutations`), `bwtSortedMatrix`, `bwtLastColumn`, `bwtPrimaryIndex`,
    `bwtInverse_bwtLastColumn`, `rleEncode`, `rleDecode`, `rleDecode_rleEncode`,
    `example_bwt_banana` (using canonical `LinearOrder Char`).
  - Section 2.7 & Section 3 Stage 5: `serializeWords`, `splitOnDelim`,
    `mctrBwtRle_lossless`, `example_fig1_bwt_rle`, `rleEncode_example_fig1`,
    `counterexample_stage5_rle_weight`.
  - Section 3.5 (`c(w) ≤ 9`): `natDecimalDigits_eq_one_of_le_nine`,
    `freqStorage_lt_listStorage_of_le_nine`.
  - Section 3.6 (serialized string length): `length_serializeWords`,
    `length_serializeWords_le`.

## Source notes

- Section 3, Stage 5 (`compression-final.tex:430`) states that the run-length encoded string
  "T2ACGTC$C,2AT,GT2CA5" for the Figure 1 example ("ATAC,CATCAT,ATGA,ATGCT$") has weight 19; its
  true display weight is 20 (see `example_fig1_bwt_rle`, `rleEncode_example_fig1`,
  `counterexample_stage5_rle_weight`, and `Papers/arxiv_2510_22404/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset

section BurrowsWheelerTransform

variable {α : Type*}

private lemma rotate_succ_eq_tail_append_head {s : List α} (hs : s ≠ []) (i : ℕ) :
    ∃ (c : α) (u : List α), s.rotate i = c :: u ∧ s.rotate (i + 1) = u ++ [c] := by
  have hne : s.rotate i ≠ [] := mt List.rotate_eq_nil_iff.mp hs
  obtain ⟨c, u, hrot⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨c, u, hrot, ?_⟩
  rw [← List.rotate_rotate, hrot, List.rotate_cons_succ, List.rotate_zero]

/-- List of all `s.length` cyclic rotations of `s`. -/
def bwtRotations (s : List α) : List (List α) :=
  (List.range s.length).map s.rotate

@[simp] lemma length_bwtRotations (s : List α) :
    (bwtRotations s).length = s.length := by
  simp [bwtRotations]

lemma mem_bwtRotations_iff (s r : List α) :
    r ∈ bwtRotations s ↔ ∃ i < s.length, s.rotate i = r := by
  simp [bwtRotations]

/-- For any nonempty list `s`, `bwtRotations s` coincides with Mathlib's
`List.cyclicPermutations s`. -/
theorem bwtRotations_eq_cyclicPermutations {s : List α} (hs : s ≠ []) :
    bwtRotations s = s.cyclicPermutations := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [length_bwtRotations, List.length_cyclicPermutations_of_ne_nil s hs]
  · rw [List.getElem_cyclicPermutations]
    simp [bwtRotations]

/-- Lexicographically sorted rotation matrix `M(s)` of `s`. -/
def bwtSortedMatrix [LinearOrder α] (s : List α) : List (List α) :=
  (bwtRotations s).mergeSort (fun a b ↦ decide (a ≤ b))

lemma bwtSortedMatrix_perm [LinearOrder α] (s : List α) :
    (bwtSortedMatrix s).Perm (bwtRotations s) :=
  List.mergeSort_perm (bwtRotations s) (fun a b ↦ decide (a ≤ b))

@[simp] lemma length_bwtSortedMatrix [LinearOrder α] (s : List α) :
    (bwtSortedMatrix s).length = s.length := by
  rw [(bwtSortedMatrix_perm s).length_eq, length_bwtRotations]

lemma pairwise_le_bwtSortedMatrix [LinearOrder α] (s : List α) :
    (bwtSortedMatrix s).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : List α ↦ decide (a ≤ b))
    (fun a b c ↦ by simp only [decide_eq_true_eq]; exact le_trans)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total a b)
    (bwtRotations s)
  exact h.imp fun hle ↦ decide_eq_true_eq.mp hle

lemma pairwise_lt_bwtSortedMatrix [LinearOrder α] {s : List α}
    (hnodup : (bwtRotations s).Nodup) :
    (bwtSortedMatrix s).Pairwise (· < ·) := by
  have hnd : (bwtSortedMatrix s).Nodup := (bwtSortedMatrix_perm s).nodup_iff.mpr hnodup
  exact ((pairwise_le_bwtSortedMatrix s).and hnd).imp fun {a b} ⟨hle, hne⟩ ↦
    lt_of_le_of_ne hle hne

/-- The Burrows-Wheeler Transform `BWT(s)`: the last column of `bwtSortedMatrix s`. -/
def bwtLastColumn [LinearOrder α] (s : List α) : List α :=
  (bwtSortedMatrix s).filterMap List.getLast?

/-- Primary index of `s`: the `0`-based row index of `s` in `bwtSortedMatrix s`. -/
def bwtPrimaryIndex [DecidableEq α] [LinearOrder α] (s : List α) : ℕ :=
  (bwtSortedMatrix s).idxOf s

/-- Key lexicographic order identity for equal-length strings ending with the same letter `c`:
`u₁ ++ [c] < u₂ ++ [c] ↔ c :: u₁ < c :: u₂`. -/
lemma append_singleton_lt_iff_cons_lt [LinearOrder α] {u₁ u₂ : List α}
    (hlen : u₁.length = u₂.length) (c : α) :
    u₁ ++ [c] < u₂ ++ [c] ↔ c :: u₁ < c :: u₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    cases u₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons_lt_cons_iff]
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · simp [hlt]
      · simp [ih hlen]
      · simp [not_lt_of_gt hgt, ne_of_gt hgt]

/-- Left-First (LF) mapping step on a BWT string `L`: maps row `j` in the sorted rotation matrix to
the row index of the preceding cyclic shift. -/
def lfStep [LinearOrder α] (L : List α) (j : Fin L.length) : Fin L.length :=
  ⟨#{i : Fin L.length | L[i] < L[j]} + #{i : Fin L.length | i < j ∧ L[i] = L[j]}, by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin L.length ↦ L[i] < L[j])
        (Finset.univ.filter fun i : Fin L.length ↦ i < j ∧ L[i] = L[j]) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact absurd h2.2 (ne_of_lt h1)
    have hsub :
        (Finset.univ.filter fun i : Fin L.length ↦ L[i] < L[j]) ∪
          (Finset.univ.filter fun i : Fin L.length ↦ i < j ∧ L[i] = L[j]) ⊆
          Finset.univ.erase j := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hi with h1 | ⟨h2, _⟩
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin] at hcard
    have hpos : 0 < L.length := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ j))
    omega⟩

/-- Auxiliary LF-walk accumulator reconstructing `s` backwards from row `idx`. -/
def bwtInverseAux [LinearOrder α] (L : List α) :
    ℕ → Fin L.length → List α → List α
  | 0, _, acc => acc
  | n + 1, idx, acc => bwtInverseAux L n (lfStep L idx) (L[idx] :: acc)

/-- Exact inverse Burrows-Wheeler Transform reconstructing the original string from `L = BWT(s)`
and the primary row index `primaryIdx`. -/
def bwtInverse [LinearOrder α] (L : List α) (primaryIdx : ℕ) : List α :=
  if h : primaryIdx < L.length then
    bwtInverseAux L L.length ⟨primaryIdx, h⟩ []
  else
    []

@[simp] lemma bwtInverse_nil [LinearOrder α] (primaryIdx : ℕ) :
    bwtInverse ([] : List α) primaryIdx = [] := by
  simp [bwtInverse]

private lemma length_filterMap_getLast? :
    ∀ (l : List (List α)), (∀ r ∈ l, r ≠ []) →
      (l.filterMap List.getLast?).length = l.length
  | [], _ => rfl
  | r :: rs, hne => by
    have hr : r ≠ [] := hne r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, r' ≠ [] := fun r' hr' ↦ hne r' (List.mem_cons_of_mem _ hr')
    rw [List.filterMap_cons, List.getLast?_eq_some_getLast hr]
    simp [length_filterMap_getLast? rs hrs]

private lemma getElem_filterMap_getLast? :
    ∀ (l : List (List α)) (hall : ∀ r ∈ l, r ≠ []) (i : ℕ)
      (hi1 : i < (l.filterMap List.getLast?).length) (hi2 : i < l.length),
      (l.filterMap List.getLast?)[i] = (l[i]).getLast (hall l[i] (List.getElem_mem hi2))
  | [], _, _, hi1, _ => by simp at hi1
  | r :: rs, hall, 0, _, _ => by
    have hr : r ≠ [] := hall r List.mem_cons_self
    simp only [List.filterMap_cons, List.getLast?_eq_some_getLast hr, List.getElem_cons_zero]
  | r :: rs, hall, i + 1, hi1, hi2 => by
    have hr : r ≠ [] := hall r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, r' ≠ [] := fun r' hr' ↦ hall r' (List.mem_cons_of_mem _ hr')
    simp only [List.filterMap_cons, List.getLast?_eq_some_getLast hr, List.getElem_cons_succ]
    exact getElem_filterMap_getLast? rs hrs i (by
      simp only [List.filterMap_cons, List.getLast?_eq_some_getLast hr, List.length_cons] at hi1
      omega) (by simp only [List.length_cons] at hi2; omega)

private lemma bwtSortedMatrix_ne_nil [LinearOrder α] (s : List α) :
    ∀ r ∈ bwtSortedMatrix s, r ≠ [] := by
  intro r hr
  have hr' : r ∈ bwtRotations s := (bwtSortedMatrix_perm s).mem_iff.mp hr
  obtain ⟨i, hi, rfl⟩ := (mem_bwtRotations_iff s r).mp hr'
  intro hemp
  have hlen := congrArg List.length hemp
  simp only [List.length_rotate, List.length_nil] at hlen
  omega

lemma length_bwtLastColumn [LinearOrder α] (s : List α) :
    (bwtLastColumn s).length = s.length := by
  rw [bwtLastColumn, length_filterMap_getLast? _ (bwtSortedMatrix_ne_nil s),
    length_bwtSortedMatrix]

private lemma bwtLastColumn_getElem [LinearOrder α] (s : List α)
    (i : Fin (bwtLastColumn s).length) :
    ∃ (hi : i.1 < (bwtSortedMatrix s).length) (hne : (bwtSortedMatrix s)[i.1] ≠ []),
      (bwtLastColumn s)[i] = ((bwtSortedMatrix s)[i.1]).getLast hne := by
  have hlen_m : (bwtSortedMatrix s).length = s.length := length_bwtSortedMatrix s
  have hlen_l : (bwtLastColumn s).length = s.length := length_bwtLastColumn s
  have hi : i.1 < (bwtSortedMatrix s).length := by omega
  have hne : (bwtSortedMatrix s)[i.1] ≠ [] :=
    bwtSortedMatrix_ne_nil s _ (List.getElem_mem hi)
  refine ⟨hi, hne, ?_⟩
  exact getElem_filterMap_getLast? (bwtSortedMatrix s) (bwtSortedMatrix_ne_nil s) i.1 i.2 hi

/-- **BWT Inversion Theorem**: for any string `s` whose cyclic rotations are pairwise distinct
(`(bwtRotations s).Nodup`, in particular any string terminated by a unique end-of-sequence
symbol), `bwtInverse (bwtLastColumn s) (bwtPrimaryIndex s) = s`. -/
theorem bwtInverse_bwtLastColumn [LinearOrder α] {s : List α}
    (hnodup : (bwtRotations s).Nodup) :
    bwtInverse (bwtLastColumn s) (bwtPrimaryIndex s) = s := by
  by_cases hs : s = []
  · subst hs; simp [bwtLastColumn, bwtSortedMatrix, bwtRotations]
  · have hpos : 0 < s.length := List.length_pos_of_ne_nil hs
    have hlt_pw : (bwtSortedMatrix s).Pairwise (· < ·) := pairwise_lt_bwtSortedMatrix hnodup
    have hnd_m : (bwtSortedMatrix s).Nodup := (bwtSortedMatrix_perm s).nodup_iff.mpr hnodup
    have hlen_m : (bwtSortedMatrix s).length = s.length := length_bwtSortedMatrix s
    have hlen_l : (bwtLastColumn s).length = s.length := length_bwtLastColumn s
    have hlen_ml : (bwtSortedMatrix s).length = (bwtLastColumn s).length := hlen_m.trans hlen_l.symm
    have hlt_iff : ∀ j₁ j₂ : Fin (bwtLastColumn s).length,
        (bwtSortedMatrix s)[j₁.1]'(by omega) < (bwtSortedMatrix s)[j₂.1]'(by omega) ↔ j₁ < j₂ := by
      intro j₁ j₂
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt
            ((List.pairwise_iff_getElem.mp hlt_pw) j₂.1 j₁.1 (by omega) (by omega) hgt)
      · intro hlt
        exact (List.pairwise_iff_getElem.mp hlt_pw) j₁.1 j₂.1 (by omega) (by omega) hlt
    have hmem_rot : ∀ k : ℕ, s.rotate k ∈ bwtSortedMatrix s := by
      intro k
      rw [(bwtSortedMatrix_perm s).mem_iff, mem_bwtRotations_iff]
      exact ⟨k % s.length, Nat.mod_lt k hpos, List.rotate_mod s k⟩
    let rowIdx (k : ℕ) : Fin (bwtLastColumn s).length :=
      ⟨(bwtSortedMatrix s).idxOf (s.rotate k), by
        have := List.idxOf_lt_length_iff.mpr (hmem_rot k)
        omega⟩
    have hrow_spec : ∀ k : ℕ, (bwtSortedMatrix s)[(rowIdx k).1]'(by
        have := (rowIdx k).2; omega) = s.rotate k := by
      intro k
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_rot k))
    have hrow_inj : ∀ j₁ j₂ : Fin (bwtLastColumn s).length,
        (bwtSortedMatrix s)[j₁.1]'(by omega) = (bwtSortedMatrix s)[j₂.1]'(by omega) → j₁ = j₂ := by
      intro j₁ j₂ heq
      ext1
      exact (List.Nodup.getElem_inj_iff hnd_m).mp heq
    have hrow_len : ∀ j : Fin (bwtLastColumn s).length,
        ((bwtSortedMatrix s)[j.1]'(by have := j.2; omega)).length = s.length := by
      intro j
      obtain ⟨m, _, hm⟩ := (mem_bwtRotations_iff s _).mp
        ((bwtSortedMatrix_perm s).mem_iff.mp
          (List.getElem_mem (n := j.1) (h := by have := j.2; omega)))
      rw [← hm, List.length_rotate]
    have hL_row : ∀ k : ℕ,
        (bwtLastColumn s)[rowIdx k] =
          (s.rotate k).getLast (by
            intro hemp
            have hl := congrArg List.length hemp
            rw [List.length_rotate, List.length_nil] at hl
            omega) := by
      intro k
      obtain ⟨hi, hne, hget⟩ := bwtLastColumn_getElem s (rowIdx k)
      rw [hget]
      have hr : (bwtSortedMatrix s)[(rowIdx k).1]'(by
          have := (rowIdx k).2; omega) = s.rotate k := hrow_spec k
      simp only [hr]
    have hlf : ∀ k : ℕ, lfStep (bwtLastColumn s) (rowIdx (k + 1)) = rowIdx k := by
      intro k
      obtain ⟨c, u, hrot_k, hrot_k1⟩ := rotate_succ_eq_tail_append_head hs k
      have hLk1 : (bwtLastColumn s)[rowIdx (k + 1)] = c := by
        rw [hL_row (k + 1)]
        have : ∀ (h1 : s.rotate (k + 1) ≠ []) (h2 : u ++ [c] ≠ []),
            (s.rotate (k + 1)).getLast h1 = (u ++ [c]).getLast h2 := by
          intro h1 h2; revert h1; rw [hrot_k1]; intro _; rfl
        rw [this _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_singleton]
      have hcard_lt : (rowIdx k).1 =
          #{i : Fin (bwtLastColumn s).length |
            (bwtSortedMatrix s)[i.1]'(by omega) < s.rotate k} := by
        have hbij :
            #{i : Fin (bwtLastColumn s).length |
              (bwtSortedMatrix s)[i.1]'(by omega) < s.rotate k} =
              (Finset.univ : Finset (Fin (rowIdx k).1)).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) ?_ ?_ ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [← hrow_spec k] at hi
            exact (hlt_iff i (rowIdx k)).mp hi
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro m _
            have hm_lt : m.1 < (bwtLastColumn s).length := Nat.lt_trans m.2 (rowIdx k).2
            refine ⟨⟨m.1, hm_lt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hrow_spec k]
            exact (hlt_iff ⟨m.1, hm_lt⟩ (rowIdx k)).mpr m.2
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      let S1 := Finset.univ.filter fun i : Fin (bwtLastColumn s).length ↦
        (bwtLastColumn s)[i] < (bwtLastColumn s)[rowIdx (k + 1)]
      let S2 := Finset.univ.filter fun i : Fin (bwtLastColumn s).length ↦
        i < rowIdx (k + 1) ∧ (bwtLastColumn s)[i] = (bwtLastColumn s)[rowIdx (k + 1)]
      let T := Finset.univ.filter fun i : Fin (bwtLastColumn s).length ↦
        (bwtSortedMatrix s)[i.1]'(by omega) < s.rotate k
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        exact absurd h2.2 (ne_of_lt h1)
      have hmap_ex : ∀ i : Fin (bwtLastColumn s).length,
          ∃ prev : Fin (bwtLastColumn s).length,
            ∃ (d : α) (w : List α),
              (bwtSortedMatrix s)[prev.1]'(by omega) = d :: w ∧
                (bwtSortedMatrix s)[i.1]'(by omega) = w ++ [d] := by
        intro i
        have hr' : (bwtSortedMatrix s)[i.1]'(by omega) ∈ bwtRotations s :=
          (bwtSortedMatrix_perm s).mem_iff.mp (List.getElem_mem (by omega))
        obtain ⟨m, hm, hrot_m⟩ := (mem_bwtRotations_iff s _).mp hr'
        let m_prev := (m + (s.length - 1)) % s.length
        have hm_succ : s.rotate (m_prev + 1) = s.rotate m := by
          have heq : (m_prev + 1) % s.length = m % s.length := by
            dsimp [m_prev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show m + (s.length - 1) + 1 = m + s.length by omega, Nat.add_mod_right]
          rw [← List.rotate_mod s (m_prev + 1), heq, List.rotate_mod]
        obtain ⟨d, w, hrot_prev, hrot_next⟩ := rotate_succ_eq_tail_append_head hs m_prev
        refine ⟨rowIdx m_prev, d, w, ?_, ?_⟩
        · rw [hrow_spec m_prev, hrot_prev]
        · rw [← hrot_m, ← hm_succ, hrot_next]
      choose prevOf dOf wOf hprev_eq hcurr_eq using hmap_ex
      have hL_dOf : ∀ i : Fin (bwtLastColumn s).length, (bwtLastColumn s)[i] = dOf i := by
        intro i
        obtain ⟨hi, hne, hget⟩ := bwtLastColumn_getElem s i
        rw [hget]
        have hc := hcurr_eq i
        have hlast : ((bwtSortedMatrix s)[i.1]'(by omega)).getLast hne =
            (wOf i ++ [dOf i]).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
          congr 1
        exact hlast.trans (List.getLast_append_singleton (l := wOf i) (a := dOf i))
      have hprev_inj : Function.Injective prevOf := by
        intro i₁ i₂ heq
        have h1 := hprev_eq i₁
        have h2 := hprev_eq i₂
        rw [heq, h2] at h1
        obtain ⟨hd, hw⟩ := List.cons.inj h1.symm
        apply hrow_inj
        rw [hcurr_eq i₁, hcurr_eq i₂, hd, hw]
      have hcard_eq : (S1 ∪ S2).card = T.card := by
        refine Finset.card_bij (fun i _ ↦ prevOf i) ?_ (fun i₁ _ i₂ _ h ↦ hprev_inj h) ?_
        · intro i hi
          simp only [S1, S2, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, hL_dOf] at hi ⊢
          rw [hprev_eq i, hrot_k]
          have hd_rk1 : dOf (rowIdx (k + 1)) = c := (hL_dOf (rowIdx (k + 1))).symm.trans hLk1
          rcases hi with hlt_c | ⟨hlt_idx, hd_eq⟩
          · rw [hd_rk1] at hlt_c
            exact List.cons_lt_cons_iff.mpr (Or.inl hlt_c)
          · rw [hd_rk1] at hd_eq
            have hlt_row : (bwtSortedMatrix s)[i.1]'(by omega) <
                (bwtSortedMatrix s)[(rowIdx (k + 1)).1]'(by omega) :=
              (hlt_iff i (rowIdx (k + 1))).mpr hlt_idx
            rw [hcurr_eq i, hrow_spec (k + 1), hrot_k1, hd_eq] at hlt_row
            have hlen_wu : (wOf i).length = u.length := by
              have hl1 : (wOf i ++ [dOf i]).length = s.length := by
                calc (wOf i ++ [dOf i]).length
                    = ((bwtSortedMatrix s)[i.1]'(by omega)).length :=
                      congrArg List.length (hcurr_eq i).symm
                  _ = s.length := hrow_len i
              have hl2 : (s.rotate (k + 1)).length = (u ++ [c]).length :=
                congrArg List.length hrot_k1
              rw [List.length_rotate] at hl2
              simp only [List.length_append, List.length_singleton] at hl1 hl2
              omega
            rw [hd_eq]
            exact (append_singleton_lt_iff_cons_lt hlen_wu c).mp hlt_row
        · intro j hj
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hr' : (bwtSortedMatrix s)[j.1]'(by omega) ∈ bwtRotations s :=
            (bwtSortedMatrix_perm s).mem_iff.mp (List.getElem_mem (by omega))
          obtain ⟨m, hm, hrot_m⟩ := (mem_bwtRotations_iff s _).mp hr'
          let i := rowIdx (m + 1)
          have hprev_i : prevOf i = j := by
            apply hrow_inj
            have hi_curr := hcurr_eq i
            have hi_spec : (bwtSortedMatrix s)[i.1]'(by omega) = s.rotate (m + 1) :=
              hrow_spec (m + 1)
            obtain ⟨d', w', hrot_m', hrot_m1'⟩ := rotate_succ_eq_tail_append_head hs m
            rw [hi_spec, hrot_m1'] at hi_curr
            have hlen_w : (wOf i).length = w'.length := by
              have hl := congrArg List.length hi_curr
              simp only [List.length_append, List.length_singleton] at hl
              omega
            have hsplit_eq : wOf i = w' ∧ dOf i = d' := by
              have h1 := congrArg (List.take w'.length) hi_curr
              have h2 := congrArg List.getLast? hi_curr
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h2
              simp only [List.take_left' hlen_w, List.take_left, List.getLast?_singleton,
                Option.some.injEq] at h1 h2
              exact ⟨h1.symm, h2.symm⟩
            rw [hprev_eq i, hsplit_eq.1, hsplit_eq.2, ← hrot_m', hrot_m]
          refine ⟨i, ?_, hprev_i⟩
          simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, hL_dOf]
          have hd_rk1 : dOf (rowIdx (k + 1)) = c := (hL_dOf (rowIdx (k + 1))).symm.trans hLk1
          have hlt_j : dOf i :: wOf i < c :: u := by
            rw [← hprev_eq i, hprev_i, ← hrot_k]
            exact hj
          rcases List.cons_lt_cons_iff.mp hlt_j with hlt_d | ⟨hd_eq, hlt_w⟩
          · rw [← hd_rk1] at hlt_d
            exact Or.inl hlt_d
          · refine Or.inr ⟨?_, hd_eq.trans hd_rk1.symm⟩
            refine (hlt_iff i (rowIdx (k + 1))).mp ?_
            rw [hcurr_eq i, hrow_spec (k + 1), hrot_k1, hd_eq]
            have hlen_wu : (wOf i).length = u.length := by
              have hl1 : (wOf i ++ [dOf i]).length = s.length := by
                calc (wOf i ++ [dOf i]).length
                    = ((bwtSortedMatrix s)[i.1]'(by omega)).length :=
                      congrArg List.length (hcurr_eq i).symm
                  _ = s.length := hrow_len i
              have hl2 : (s.rotate (k + 1)).length = (u ++ [c]).length :=
                congrArg List.length hrot_k1
              rw [List.length_rotate] at hl2
              simp only [List.length_append, List.length_singleton] at hl1 hl2
              omega
            exact (append_singleton_lt_iff_cons_lt hlen_wu c).mpr
              (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, hlt_w⟩))
      ext1
      change #{i : Fin (bwtLastColumn s).length |
          (bwtLastColumn s)[i] < (bwtLastColumn s)[rowIdx (k + 1)]} +
        #{i : Fin (bwtLastColumn s).length |
          i < rowIdx (k + 1) ∧ (bwtLastColumn s)[i] = (bwtLastColumn s)[rowIdx (k + 1)]} =
        (rowIdx k).1
      rw [← Finset.card_union_of_disjoint hdisj]
      exact hcard_eq.trans hcard_lt.symm
    have haux : ∀ (m : ℕ) (k : ℕ) (acc : List α),
        bwtInverseAux (bwtLastColumn s) m (rowIdx (k + m)) acc =
          ((List.range m).map fun j ↦ (bwtLastColumn s)[rowIdx (k + j + 1)]) ++ acc := by
      intro m
      induction m with
      | zero => intro k acc; simp [bwtInverseAux]
      | succ m ih =>
        intro k acc
        have hstep : k + (m + 1) = (k + m) + 1 := by omega
        rw [bwtInverseAux, hstep, hlf (k + m), ih k ((bwtLastColumn s)[rowIdx (k + m + 1)] :: acc),
          List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
    have hprim_eq : bwtPrimaryIndex s = (rowIdx 0).1 := by
      simp [bwtPrimaryIndex, rowIdx]
    have hprim_lt : bwtPrimaryIndex s < (bwtLastColumn s).length := by
      rw [hprim_eq]; exact (rowIdx 0).2
    have hfin_eq : (⟨bwtPrimaryIndex s, hprim_lt⟩ : Fin (bwtLastColumn s).length) = rowIdx 0 := by
      ext1; exact hprim_eq
    rw [bwtInverse, dite_eq_left hprim_lt, hfin_eq]
    have h0_eq : rowIdx 0 = rowIdx (0 + (bwtLastColumn s).length) := by
      ext1
      dsimp only [rowIdx]
      rw [hlen_l, zero_add, List.rotate_length, List.rotate_zero]
    rw [h0_eq, haux (bwtLastColumn s).length 0 [], List.append_nil]
    apply List.ext_getElem (by simp [hlen_l])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, zero_add]
    have hL_j : (bwtLastColumn s)[rowIdx (j + 1)] = s[j] := by
      rw [hL_row (j + 1)]
      have hj_lt : j < s.length := by omega
      have hrot_j1 : s.rotate (j + 1) = s.drop (j + 1) ++ s.take (j + 1) :=
        List.rotate_eq_drop_append_take (by omega)
      have htake_j1 : s.take (j + 1) = s.take j ++ [s[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      have hcat : s.rotate (j + 1) = (s.drop (j + 1) ++ s.take j) ++ [s[j]] := by
        rw [hrot_j1, htake_j1, List.append_assoc]
      have : ∀ (h1 : s.rotate (j + 1) ≠ [])
          (h2 : (s.drop (j + 1) ++ s.take j) ++ [s[j]] ≠ []),
          (s.rotate (j + 1)).getLast h1 =
            ((s.drop (j + 1) ++ s.take j) ++ [s[j]]).getLast h2 := by
        intro h1 h2; revert h1; rw [hcat]; intro _; rfl
      rw [this _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_singleton]
    exact hL_j

/-- Any string `body ++ [term]` terminated by a fresh sentinel symbol `term ∉ body` has pairwise
distinct cyclic rotations `(bwtRotations (body ++ [term])).Nodup`. -/
theorem nodup_bwtRotations_append_unique (body : List α) (term : α) (hterm : term ∉ body) :
    (bwtRotations (body ++ [term])).Nodup := by
  let S := body ++ [term]
  have hlenS : S.length = body.length + 1 := by simp [S]
  have hS_last : S[body.length]'(by omega) = term := by
    simp [S]
  have hS_lt : ∀ p (hp : p < body.length), S[p]'(by omega) = body[p] := by
    intro p hp
    simp [S, List.getElem_append_left hp]
  have hrot_eq_append : ∀ i (hi : i ≤ body.length), S.rotate i = S.drop i ++ S.take i :=
    fun i hi ↦ List.rotate_eq_drop_append_take (by omega)
  have hrot_term : ∀ i (hi : i ≤ body.length),
      (S.rotate i)[body.length - i]'(by rw [List.length_rotate]; omega) = term := by
    intro i hi
    have hdrop_lt : body.length - i < (S.drop i).length := by
      rw [List.length_drop]; omega
    have happ_lt : body.length - i < (S.drop i ++ S.take i).length := by
      rw [List.length_append, List.length_drop, List.length_take]; omega
    have h1 : (S.rotate i)[body.length - i]'(by rw [List.length_rotate]; omega) =
        (S.drop i ++ S.take i)[body.length - i]'happ_lt := by
      simp only [hrot_eq_append i hi]
    rw [h1, List.getElem_append_left hdrop_lt, List.getElem_drop]
    have hidx : i + (body.length - i) = body.length := by omega
    simp only [hidx, hS_last]
  rw [bwtRotations]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hrot_eq
  rw [List.mem_range] at hi hj
  have hi_le : i ≤ body.length := by simp at hi; omega
  have hj_le : j ≤ body.length := by simp at hj; omega
  by_contra hne
  have hpos_i : body.length - j < (S.rotate i).length := by
    rw [List.length_rotate]; omega
  have hpos_j : body.length - j < (S.rotate j).length := by
    rw [List.length_rotate]; omega
  have hq : (S.rotate i)[body.length - j]? = (S.rotate j)[body.length - j]? :=
    congrArg (·[body.length - j]?) hrot_eq
  rw [List.getElem?_eq_getElem hpos_i, List.getElem?_eq_getElem hpos_j, Option.some.injEq] at hq
  have hget_eq : (S.rotate i)[body.length - j]'hpos_i = term :=
    hq.trans (hrot_term j hj_le)
  have happ_lt : body.length - j < (S.drop i ++ S.take i).length := by
    rw [List.length_append, List.length_drop, List.length_take]; omega
  have hget_app : (S.drop i ++ S.take i)[body.length - j]'happ_lt = term := by
    simpa only [hrot_eq_append i hi_le] using hget_eq
  by_cases hji : i < j
  · have hdrop_lt : body.length - j < (S.drop i).length := by
      rw [List.length_drop]; omega
    rw [List.getElem_append_left hdrop_lt, List.getElem_drop, hS_lt _ (by omega)] at hget_app
    exact hterm (hget_app ▸ List.getElem_mem _)
  · have hij : j < i := by omega
    have hdrop_le : (S.drop i).length ≤ body.length - j := by
      rw [List.length_drop]; omega
    rw [List.getElem_append_right hdrop_le, List.getElem_take,
      hS_lt _ (by rw [List.length_drop] at hdrop_le ⊢; omega)] at hget_app
    exact hterm (hget_app ▸ List.getElem_mem _)

end BurrowsWheelerTransform

section RunLengthEncoding

variable {α : Type*}

/-- Auxiliary run-length accumulator tracking the current symbol `cur` and multiplicity `cnt`. -/
def rleAux [DecidableEq α] : List α → α → ℕ → List (α × ℕ)
  | [], cur, cnt => [(cur, cnt)]
  | x :: xs, cur, cnt =>
    if x = cur then rleAux xs cur (cnt + 1)
    else (cur, cnt) :: rleAux xs x 1

/-- Run-length encoding `RLE(s)` compressing maximal contiguous runs of equal symbols into
`(symbol, runLength)` pairs. -/
def rleEncode [DecidableEq α] : List α → List (α × ℕ)
  | [] => []
  | x :: xs => rleAux xs x 1

/-- Run-length decoding reconstructing the raw symbol list from `(symbol, runLength)` pairs. -/
def rleDecode (runs : List (α × ℕ)) : List α :=
  runs.flatMap fun p ↦ List.replicate p.2 p.1

@[simp] lemma rleEncode_nil [DecidableEq α] : rleEncode ([] : List α) = [] := rfl

@[simp] lemma rleDecode_nil : rleDecode ([] : List (α × ℕ)) = [] := rfl

private lemma rleDecode_rleAux [DecidableEq α] (xs : List α) (cur : α) (cnt : ℕ) :
    rleDecode (rleAux xs cur cnt) = List.replicate cnt cur ++ xs := by
  induction xs generalizing cur cnt with
  | nil => simp [rleDecode, rleAux]
  | cons x xs ih =>
    simp only [rleAux]
    split
    · next hxc =>
      subst hxc
      rw [ih, List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [rleDecode, List.flatMap_cons]
      rw [← rleDecode, ih, List.replicate_one, List.singleton_append]

/-- **RLE lossless round-trip**: `rleDecode (rleEncode s) = s` for every list `s`. -/
@[simp] theorem rleDecode_rleEncode [DecidableEq α] (s : List α) :
    rleDecode (rleEncode s) = s := by
  cases s with
  | nil => rfl
  | cons x xs =>
    simp [rleEncode, rleDecode_rleAux]

/-- Fuel-bounded auxiliary counter for base-`10` digits. -/
def natDecimalDigitsAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else 1 + natDecimalDigitsAux fuel (n / 10)

/-- Number of base-`10` digits of a natural number `n`. -/
def natDecimalDigits (n : ℕ) : ℕ :=
  natDecimalDigitsAux n n

/-- **Section 3.5 (`c(w) ≤ 9`)**: every multiplicity `c ≤ 9` has a one-digit decimal
representation (`natDecimalDigits c = 1`). -/
theorem natDecimalDigits_eq_one_of_le_nine {c : ℕ} (hc : c ≤ 9) :
    natDecimalDigits c = 1 := by
  cases c with
  | zero => rfl
  | succ m =>
    have hm : m + 1 < 10 := by omega
    simp [natDecimalDigits, natDecimalDigitsAux, hm]

/-- **Section 3.5 storage comparison (`c(w) ≤ 9`)**: for `1 ≤ k` and `2 ≤ c ≤ 9`, storing one
separator plus the decimal representation of `c` adds `1 + natDecimalDigits c = 2` overhead
characters, yielding at most `k + c` characters and strictly fewer than `(k + 1) * c`. -/
theorem freqStorage_lt_listStorage_of_le_nine {k c : ℕ}
    (hk : 1 ≤ k) (hc2 : 2 ≤ c) (hc9 : c ≤ 9) :
    1 + natDecimalDigits c = 2 ∧
      k + (1 + natDecimalDigits c) ≤ k + c ∧
      k + (1 + natDecimalDigits c) < (k + 1) * c := by
  have hd : natDecimalDigits c = 1 := natDecimalDigits_eq_one_of_le_nine hc9
  rw [hd]
  exact ⟨rfl, freqStorage_le_add_of_two_le hc2, freqStorage_lt_listStorage hk hc2⟩

/-- Display weight of an RLE stream following the paper's convention (`ANNB$AA` → `AN2B$A2`):
runs of length `1` contribute `1` character, and runs of length `c ≥ 2` contribute
`1 + natDecimalDigits c` characters. -/
def rleDisplayWeight (runs : List (α × ℕ)) : ℕ :=
  (runs.map fun p ↦ if p.2 = 1 then 1 else 1 + natDecimalDigits p.2).sum

end RunLengthEncoding

section FullPipelineAndExamples

/-- Serialize a list of words `W` into a single string separated by `delim` and terminated by
`term` (e.g., `,` and `$`). -/
def serializeWords {α : Type*} (delim term : α) (W : List (List α)) : List α :=
  (W.intersperse [delim]).flatten ++ [term]

/-- Definitional unfolding lemma for `serializeWords`. -/
lemma serializeWords_def {α : Type*} (delim term : α) (W : List (List α)) :
    serializeWords delim term W = (W.intersperse [delim]).flatten ++ [term] := rfl

/-- Exact length of a serialized nonempty list of words: the sum of the word lengths plus the
number of words (`W.length - 1` delimiters and one terminator). -/
theorem length_serializeWords {α : Type*} (delim term : α) {W : List (List α)} (hW : W ≠ []) :
    (serializeWords delim term W).length = (W.map List.length).sum + W.length := by
  match W with
  | [] => exact absurd rfl hW
  | [w] => simp [serializeWords]
  | w₁ :: w₂ :: Ws =>
    have ih := length_serializeWords delim term (List.cons_ne_nil w₂ Ws)
    simp only [serializeWords, List.intersperse_cons_cons, List.flatten_cons,
      List.length_append, List.length_singleton] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Upper bound on the length of a serialized list of words, valid also when `W = []`. -/
theorem length_serializeWords_le {α : Type*} (delim term : α) (W : List (List α)) :
    (serializeWords delim term W).length ≤ (W.map List.length).sum + W.length + 1 := by
  cases W with
  | nil => simp [serializeWords]
  | cons w Ws =>
    rw [length_serializeWords delim term (List.cons_ne_nil w Ws)]
    exact Nat.le_succ _

/-- Auxiliary delimiter splitter accumulating the reversed current segment. -/
def splitOnAux {α : Type*} [DecidableEq α] (delim : α) : List α → List α → List (List α)
  | [], cur => [cur.reverse]
  | x :: xs, cur =>
    if x = delim then cur.reverse :: splitOnAux delim xs []
    else splitOnAux delim xs (x :: cur)

/-- Split a serialized string back into its component words on `delim` and `term`. -/
def splitOnDelim {α : Type*} [DecidableEq α] (delim term : α) (s : List α) : List (List α) :=
  let body := if s.getLast? = some term then s.dropLast else s
  if body = [] then [] else splitOnAux delim body []

private lemma splitOnAux_append_of_not_mem {α : Type*} [DecidableEq α] (delim : α) :
    ∀ (w rest cur : List α), delim ∉ w →
      splitOnAux delim (w ++ rest) cur = splitOnAux delim rest (w.reverse ++ cur)
  | [], rest, cur, _ => by simp
  | x :: xs, rest, cur, hnot => by
    have hx : x ≠ delim := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hxs : delim ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitOnAux, hx, ↓reduceIte, List.reverse_cons, List.append_assoc]
    exact splitOnAux_append_of_not_mem delim xs rest (x :: cur) hxs

private lemma flatten_intersperse_splitOnAux {α : Type*} [DecidableEq α] (delim : α) :
    ∀ {W : List (List α)}, W ≠ [] → (∀ w ∈ W, delim ∉ w) →
      splitOnAux delim ((W.intersperse [delim]).flatten) [] = W
  | [], hne, _ => absurd rfl hne
  | [w], _, hdelim => by
    simp only [List.intersperse_singleton, List.flatten_singleton]
    have hw := splitOnAux_append_of_not_mem delim w [] []
      (hdelim w (List.mem_singleton.mpr rfl))
    simpa [splitOnAux] using hw
  | w₁ :: w₂ :: Ws, _, hdelim => by
    have hw₁ : delim ∉ w₁ := hdelim w₁ List.mem_cons_self
    have hrest : ∀ w ∈ w₂ :: Ws, delim ∉ w := fun w hw ↦ hdelim w (List.mem_cons_of_mem _ hw)
    have ih := flatten_intersperse_splitOnAux delim (List.cons_ne_nil w₂ Ws) hrest
    simp only [List.intersperse_cons_cons, List.flatten_cons, List.singleton_append]
    rw [splitOnAux_append_of_not_mem delim w₁
      (delim :: (List.intersperse [delim] (w₂ :: Ws)).flatten) [] hw₁]
    simp [splitOnAux, ih]

/-- **Delimiter round-trip**: `splitOnDelim` recovers `W` from `serializeWords delim term W`
whenever `W` consists of nonempty words not containing `delim`. -/
theorem splitOnDelim_serializeWords {α : Type*} [DecidableEq α] (delim term : α)
    {W : List (List α)}
    (hne_words : ∀ w ∈ W, w ≠ [])
    (hdelim : ∀ w ∈ W, delim ∉ w) :
    splitOnDelim delim term (serializeWords delim term W) = W := by
  cases W with
  | nil =>
    simp [splitOnDelim, serializeWords]
  | cons w Ws =>
    have hbody_ne : ((w :: Ws).intersperse [delim]).flatten ≠ [] := by
      cases Ws with
      | nil => simpa using hne_words w List.mem_cons_self
      | cons _ _ => simp
    have hlast : (((w :: Ws).intersperse [delim]).flatten ++ [term]).getLast? = some term := by
      rw [List.getLast?_append]
      simp
    have hdrop : (((w :: Ws).intersperse [delim]).flatten ++ [term]).dropLast =
        ((w :: Ws).intersperse [delim]).flatten := by
      rw [List.dropLast_append]
      simp
    simp only [splitOnDelim, serializeWords, hlast, ↓reduceIte, hdrop, hbody_ne]
    exact flatten_intersperse_splitOnAux delim (List.cons_ne_nil w Ws) hdelim

/-- **End-to-end MCTR + BWT + RLE lossless reconstruction**: encoding a list of nonempty words `W`
via `serializeWords` → `bwtLastColumn` → `rleEncode` and decoding via `rleDecode` → `bwtInverse` →
`splitOnDelim` recovers `W` identically (and therefore recovers `M = puffMultiset k (↑W)`). -/
theorem mctrBwtRle_lossless {α : Type*} [DecidableEq α] [LinearOrder α]
    (delim term : α) (W : List (List α))
    (hne_words : ∀ w ∈ W, w ≠ [])
    (hdelim : ∀ w ∈ W, delim ∉ w)
    (hnodup : (bwtRotations (serializeWords delim term W)).Nodup) :
    splitOnDelim delim term
      (bwtInverse
        (rleDecode (rleEncode (bwtLastColumn (serializeWords delim term W))))
        (bwtPrimaryIndex (serializeWords delim term W))) = W := by
  rw [rleDecode_rleEncode]
  have hinv : bwtInverse
      (bwtLastColumn (serializeWords delim term W))
      (bwtPrimaryIndex (serializeWords delim term W)) =
      serializeWords delim term W := by
    convert bwtInverse_bwtLastColumn hnodup
  rw [hinv]
  exact splitOnDelim_serializeWords delim term hne_words hdelim

private lemma bwtSortedMatrix_eq_of_perm_pairwise {α : Type*} [LinearOrder α]
    {s : List α} {M : List (List α)}
    (hperm : M.Perm (bwtRotations s)) (hpw : M.Pairwise (· ≤ ·)) :
    bwtSortedMatrix s = M :=
  ((bwtSortedMatrix_perm s).trans hperm.symm).eq_of_pairwise' (pairwise_le_bwtSortedMatrix s) hpw

private def isChainBool {β : Type*} (r : β → β → Bool) : List β → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => r a b && isChainBool r (b :: xs)

private lemma pairwise_of_isChainBool {β : Type*} {R : β → β → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (r : β → β → Bool) (hr : ∀ a b, r a b = true → R a b) :
    ∀ l : List β, isChainBool r l = true → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: xs, h => by
    simp only [isChainBool, Bool.and_eq_true] at h
    have hab : R a b := hr a b h.1
    have hpw : (b :: xs).Pairwise R := pairwise_of_isChainBool htrans r hr (b :: xs) h.2
    rw [List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, hpw⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hab
    · exact htrans a b z hab ((List.pairwise_cons.mp hpw).1 z hz')

private lemma pairwise_le_of_isChainBool {α : Type*} [LinearOrder α] (M : List (List α))
    (h : isChainBool (fun a b ↦ decide (a ≤ b)) M = true) :
    M.Pairwise (· ≤ ·) :=
  pairwise_of_isChainBool (R := (· ≤ ·)) (fun _ _ _ hab hbc ↦ le_trans hab hbc)
    (fun a b ↦ decide (a ≤ b)) (fun _ _ hab ↦ of_decide_eq_true hab) M h

/-- **Example 1**: For `w = "BANANA$"`, `BWT(w) = "ANNB$AA"`, primary index is
`4`, `RLE(BWT(w)) = [('A', 1), ('N', 2), ('B', 1), ('$', 1), ('A', 2)]` (`AN2B$A2`), and BWT+RLE
inversion recovers `"BANANA$"`. -/
theorem example_bwt_banana :
    let w := "BANANA$".toList
    bwtLastColumn w = "ANNB$AA".toList ∧
      bwtPrimaryIndex w = 4 ∧
      rleEncode (bwtLastColumn w) =
        [('A', 1), ('N', 2), ('B', 1), ('$', 1), ('A', 2)] ∧
      rleDisplayWeight (rleEncode (bwtLastColumn w)) = 7 ∧
      bwtInverse
        (rleDecode (rleEncode (bwtLastColumn w)))
        (bwtPrimaryIndex w) = w := by
  let w := "BANANA$".toList
  let M : List (List Char) :=
    ["$BANANA".toList, "A$BANAN".toList, "ANA$BAN".toList, "ANANA$B".toList,
     "BANANA$".toList, "NA$BANA".toList, "NANA$BA".toList]
  have hperm : M.Perm (bwtRotations w) := by decide
  have hpw : M.Pairwise (· ≤ ·) := pairwise_le_of_isChainBool M (by decide)
  have hM : bwtSortedMatrix w = M :=
    bwtSortedMatrix_eq_of_perm_pairwise hperm hpw
  have hL : bwtLastColumn w = "ANNB$AA".toList := by
    change (bwtSortedMatrix w).filterMap List.getLast? = "ANNB$AA".toList
    rw [hM]; decide
  have hP : bwtPrimaryIndex w = 4 := by
    change (bwtSortedMatrix w).idxOf w = 4
    rw [hM]; decide
  refine ⟨hL, hP, ?_, ?_, ?_⟩
  · rw [hL]; decide
  · rw [hL]; decide
  · rw [rleDecode_rleEncode, hL, hP]; decide

/-- **Section 3 Stage 5 (Eq. (1) / Figure 1 end-to-end BWT + RLE step)**:
For `W = ["ATAC", "CATCAT", "ATGA", "ATGCT"]`, `S = "ATAC,CATCAT,ATGA,ATGCT$"`,
`BWT(S) = "TTACGTC$C,,AT,GTTCAAAAA"`, `RLE(BWT(S))` encodes `T2ACGTC$C,2AT,GT2CA5` of display
weight `20` (written `19` in Section 3 Stage 5 of the paper), and full MCTR + BWT + RLE decoding
recovers `W`. -/
theorem example_fig1_bwt_rle :
    let W := ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
    let S := serializeWords ',' '$' W
    S = "ATAC,CATCAT,ATGA,ATGCT$".toList ∧
      bwtLastColumn S = "TTACGTC$C,,AT,GTTCAAAAA".toList ∧
      rleDisplayWeight (rleEncode (bwtLastColumn S)) = 20 ∧
      splitOnDelim ',' '$'
        (bwtInverse
          (rleDecode (rleEncode (bwtLastColumn S)))
          (bwtPrimaryIndex S)) = W := by
  let W := ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
  let S := serializeWords ',' '$' W
  let M : List (List Char) :=
    ["$ATAC,CATCAT,ATGA,ATGCT".toList,
     ",ATGA,ATGCT$ATAC,CATCAT".toList,
     ",ATGCT$ATAC,CATCAT,ATGA".toList,
     ",CATCAT,ATGA,ATGCT$ATAC".toList,
     "A,ATGCT$ATAC,CATCAT,ATG".toList,
     "AC,CATCAT,ATGA,ATGCT$AT".toList,
     "AT,ATGA,ATGCT$ATAC,CATC".toList,
     "ATAC,CATCAT,ATGA,ATGCT$".toList,
     "ATCAT,ATGA,ATGCT$ATAC,C".toList,
     "ATGA,ATGCT$ATAC,CATCAT,".toList,
     "ATGCT$ATAC,CATCAT,ATGA,".toList,
     "C,CATCAT,ATGA,ATGCT$ATA".toList,
     "CAT,ATGA,ATGCT$ATAC,CAT".toList,
     "CATCAT,ATGA,ATGCT$ATAC,".toList,
     "CT$ATAC,CATCAT,ATGA,ATG".toList,
     "GA,ATGCT$ATAC,CATCAT,AT".toList,
     "GCT$ATAC,CATCAT,ATGA,AT".toList,
     "T$ATAC,CATCAT,ATGA,ATGC".toList,
     "T,ATGA,ATGCT$ATAC,CATCA".toList,
     "TAC,CATCAT,ATGA,ATGCT$A".toList,
     "TCAT,ATGA,ATGCT$ATAC,CA".toList,
     "TGA,ATGCT$ATAC,CATCAT,A".toList,
     "TGCT$ATAC,CATCAT,ATGA,A".toList]
  have hidx : ([22, 11, 16, 4, 15, 2, 9, 0, 6, 12, 17, 3,
      8, 5, 20, 14, 19, 21, 10, 1, 7, 13, 18] : List ℕ).Perm (List.range 23) := by decide
  have hM_rot : ([22, 11, 16, 4, 15, 2, 9, 0, 6, 12, 17, 3,
      8, 5, 20, 14, 19, 21, 10, 1, 7, 13, 18].map S.rotate) = M := by decide
  have hrot_eq : bwtRotations S = (List.range 23).map S.rotate := rfl
  have hperm : M.Perm (bwtRotations S) := by
    rw [← hM_rot, hrot_eq]
    exact hidx.map S.rotate
  have hpw : M.Pairwise (· ≤ ·) := pairwise_le_of_isChainBool M (by decide)
  have hM : bwtSortedMatrix S = M :=
    bwtSortedMatrix_eq_of_perm_pairwise hperm hpw
  have hL : bwtLastColumn S = "TTACGTC$C,,AT,GTTCAAAAA".toList := by
    change (bwtSortedMatrix S).filterMap List.getLast? =
      "TTACGTC$C,,AT,GTTCAAAAA".toList
    rw [hM]; decide
  have hnodupS : (bwtRotations S).Nodup := by
    have hS_eq : S = "ATAC,CATCAT,ATGA,ATGCT".toList ++ ['$'] := rfl
    rw [hS_eq]
    exact nodup_bwtRotations_append_unique "ATAC,CATCAT,ATGA,ATGCT".toList '$' (by decide)
  refine ⟨rfl, hL, ?_, ?_⟩
  · rw [hL]; rfl
  · rw [rleDecode_rleEncode]
    have hinv : bwtInverse (bwtLastColumn S) (bwtPrimaryIndex S) = S :=
      bwtInverse_bwtLastColumn hnodupS
    rw [hinv]
    exact splitOnDelim_serializeWords ',' '$' (by decide) (by decide)

/-- Exact run-length encoding of the Figure 1 Stage 5 BWT output `"TTACGTC$C,,AT,GTTCAAAAA"`,
corresponding to `T2ACGTC$C,2AT,GT2CA5` of display weight `20`. -/
theorem rleEncode_example_fig1 :
    let W := ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
    let S := serializeWords ',' '$' W
    rleEncode (bwtLastColumn S) =
      [('T', 2), ('A', 1), ('C', 1), ('G', 1), ('T', 1), ('C', 1), ('$', 1), ('C', 1),
       (',', 2), ('A', 1), ('T', 1), (',', 1), ('G', 1), ('T', 2), ('C', 1), ('A', 5)] := by
  intro W S
  have hL : bwtLastColumn S = "TTACGTC$C,,AT,GTTCAAAAA".toList :=
    example_fig1_bwt_rle.2.1
  rw [hL]
  rfl

/-- Counterexample to Section 3 Stage 5 display character count (`compression-final.tex:430`):
on `W = ["ATAC", "CATCAT", "ATGA", "ATGCT"]`, the serialized string
`S = "ATAC,CATCAT,ATGA,ATGCT$"` has `BWT(S) = "TTACGTC$C,,AT,GTTCAAAAA"` and
`RLE(BWT(S))` equal to `T2ACGTC$C,2AT,GT2CA5`, whose true display weight is `20 ≠ 19`. -/
theorem counterexample_stage5_rle_weight :
    let W := ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
    let S := serializeWords ',' '$' W
    rleDisplayWeight (rleEncode (bwtLastColumn S)) ≠ 19 ∧
      rleDisplayWeight (rleEncode (bwtLastColumn S)) = 20 := by
  intro W S
  have h20 : rleDisplayWeight (rleEncode (bwtLastColumn S)) = 20 :=
    example_fig1_bwt_rle.2.2.1
  omega

end FullPipelineAndExamples

end Papers.arxiv_2510_22404
