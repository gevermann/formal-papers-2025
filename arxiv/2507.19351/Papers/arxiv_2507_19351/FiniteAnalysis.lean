module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah and Jasem Hamoud,
   "The Density of Zero and One in Fibonacci Word for Subwords and Their Palindromes",
   arXiv:2507.19351 (v1, Main.tex), https://arxiv.org/abs/2507.19351v1.
   Original paper copyright (c) 2025 Duaa Abdullah and Jasem Hamoud, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2507_19351.SubwordDensity

import Mathlib.Tactic.NormNum

/-!
# Finite Computational Analysis of `f_{10}` (Lengths 1 to 30)

Formalizes the finite computational findings in Sections 2.5, 3, 3.1, 3.3, 3.4 (Table 1), and 3.5
of Abdullah and Hamoud (*"The Density of Zero and One in Fibonacci Word for Subwords and Their
Palindromes"*, `arXiv:2507.19351v1`, `Main.tex` lines 129–245) on the length-`89` Fibonacci word
`Papers.arxiv_2507_19351.concatFibWord 10` (`|f_{10}| = 89`):

1. **Exact subword counts (`1 ≤ L ≤ 29`)**: `concatFibWord 10` contains `L + 1` unique subwords
   of each length `1 ≤ L ≤ 29` (summing to `464` unique subwords), `44` palindromic subwords
   (`if Odd L then 2 else 1` at each length `L`), and `420` non-palindromic subwords.
2. **Reversal density invariance on `f_{10}`**: for every length `1 ≤ L ≤ 29` and every subword
   `w ∈ (concatFibWord 10).subwordSet L`, its palindrome/reversal `w.reverse` has identical `0`-
   and `1`-densities (`charDensity c w.reverse = charDensity c w`).
3. **Exact rational and rounded average densities (Sections 3.3 & 3.5)**:
   verifies the exact rational averages over all `464` subwords (`103419127196857 / 270174389284800`
   for `0`s and `166755262087943 / 270174389284800` for `1`s, rounding to `0.3828` and `0.6172`),
   over the `44` palindromic subwords (`6558418890253 / 17079990127200` and
   `10521571236947 / 17079990127200`, rounding to `0.3840` and `0.6160`), and over the `420`
   non-palindromic subwords (`37432599544591 / 97821761637600` and
   `60389162093009 / 97821761637600`, rounding to `0.3827` and `0.6173`).
4. **Table 1 `NPS` counts (`1 ≤ L ≤ 30`) and completeness relative to `concatFibInf`**:
   shows that for every `1 ≤ L ≤ 30`, `(concatFibWord 10).subwordSet L` equals the full infinite
   language `InfiniteWord.oneSidedLanguageOfLength Papers.arxiv_2507_19351.concatFibInf L`
   (hence has cardinality `L + 1` and palindromic count `if Odd L then 2 else 1`, matching
   Table 1 `\label{tab1duaamade}`).

## Main declarations

- `Papers.arxiv_2507_19351.subwordsUpTo`, `Papers.arxiv_2507_19351.palindromicSubwordsUpTo`,
  `Papers.arxiv_2507_19351.nonPalindromicSubwordsUpTo`,
  `Papers.arxiv_2507_19351.averageCharDensityRat`,
  `Papers.arxiv_2507_19351.averageCharDensity`:
  finite subword sets up to length `M`, palindromic/non-palindromic partition, and average density.
- `Papers.arxiv_2507_19351.concatFibWord_ten_length`,
  `Papers.arxiv_2507_19351.f10SubwordComplexity_eq`:
  length `89` of `concatFibWord 10` and `(concatFibWord 10).subwordComplexity L = L + 1` for
  `1 ≤ L ≤ 30`.
- `Papers.arxiv_2507_19351.f10TotalUniqueSubwords_eq`:
  total unique subwords of lengths `1..29` in `f_{10}` is `464`.
- `Papers.arxiv_2507_19351.f10PalindromicCount_eq`,
  `Papers.arxiv_2507_19351.f10TotalPalindromic_eq`,
  `Papers.arxiv_2507_19351.f10TotalNonPalindromic_eq`:
  Table 1 (`1 ≤ L ≤ 30`) `NPS` values (`if Odd L then 2 else 1`) and `44` / `420` totals (`1..29`).
- `Papers.arxiv_2507_19351.f10_all_subwords_density_reverse_eq`:
  exact reversal invariance on all `464` subwords.
- `Papers.arxiv_2507_19351.f10AverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10AverageOneDensity_eq`,
  `Papers.arxiv_2507_19351.f10PalAverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10PalAverageOneDensity_eq`,
  `Papers.arxiv_2507_19351.f10NonPalAverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10NonPalAverageOneDensity_eq`:
  exact rational averages and 4-decimal rounding inequalities matching Sections 3.3 and 3.5.
- `Papers.arxiv_2507_19351.f10_subwordSet_eq_concatFibInf`:
  `(concatFibWord 10).subwordSet L` captures all length-`L` factors of `concatFibInf` for every
  `1 ≤ L ≤ 30`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2507.19351v1`):
- Section 2.5 & Section 3 intro (lines 129–141) —
  `Papers.arxiv_2507_19351.f10TotalUniqueSubwords_eq`,
  `Papers.arxiv_2507_19351.f10_all_subwords_density_reverse_eq`.
- Section 3.3 Summary Statistics (lines 186–189) —
  `Papers.arxiv_2507_19351.f10AverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10AverageOneDensity_eq`,
  `Papers.arxiv_2507_19351.f10_summary_statistics_approx`.
- Section 3.4 Table 1 `\label{tab1duaamade}` (lines 195–221) —
  `Papers.arxiv_2507_19351.f10PalindromicCount_eq`,
  `Papers.arxiv_2507_19351.f10SubwordComplexity_eq`,
  `Papers.arxiv_2507_19351.f10_subwordSet_eq_concatFibInf`.
- Section 3.5 Palindromic vs. Non-Palindromic Averages (lines 236–241) —
  `Papers.arxiv_2507_19351.f10TotalPalindromic_eq`,
  `Papers.arxiv_2507_19351.f10TotalNonPalindromic_eq`,
  `Papers.arxiv_2507_19351.f10PalAverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10PalAverageOneDensity_eq`,
  `Papers.arxiv_2507_19351.f10NonPalAverageZeroDensity_eq`,
  `Papers.arxiv_2507_19351.f10NonPalAverageOneDensity_eq`,
  `Papers.arxiv_2507_19351.f10_pal_nonpal_statistics_approx`.

## Formalization Notes

Line 129 states `|f_{10}| = F_{10} = 55`; under the paper's `F_0 = 1, F_1 = 1` convention,
`|f_{10}| = 89` (`F_9 = 55 = |f_9|`). `f_9` misses factors at lengths `23..30` (`436` total
subwords of lengths `1..29`, `41` palindromes), whereas `f_{10}` (length `89`) reproduces the exact
reported statistics `464`, `0.3828 / 0.6172`, `0.3840 / 0.6160`, `0.3827 / 0.6173`, and Table 1.
See `Papers.arxiv_2507_19351.ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2507_19351

open List

section SubwordCollectionsAndAverages

/-- The finset of all unique contiguous subwords of `w : List Bool` of lengths `1 ≤ L ≤ M`. -/
def subwordsUpTo (w : List Bool) (M : ℕ) : Finset (List Bool) :=
  (Finset.Icc 1 M).biUnion w.subwordSet

/-- Definitional unfolding of `subwordsUpTo`. -/
lemma subwordsUpTo_def (w : List Bool) (M : ℕ) :
    subwordsUpTo w M = (Finset.Icc 1 M).biUnion w.subwordSet := by rfl

/-- The finset of palindromic subwords of `w` of lengths `1 ≤ L ≤ M`. -/
def palindromicSubwordsUpTo (w : List Bool) (M : ℕ) : Finset (List Bool) :=
  (subwordsUpTo w M).filter List.Palindrome

/-- Definitional unfolding of `palindromicSubwordsUpTo`. -/
lemma palindromicSubwordsUpTo_def (w : List Bool) (M : ℕ) :
    palindromicSubwordsUpTo w M = (subwordsUpTo w M).filter List.Palindrome := by rfl

/-- The finset of non-palindromic subwords of `w` of lengths `1 ≤ L ≤ M`. -/
def nonPalindromicSubwordsUpTo (w : List Bool) (M : ℕ) : Finset (List Bool) :=
  (subwordsUpTo w M).filter (fun u ↦ ¬ u.Palindrome)

/-- Definitional unfolding of `nonPalindromicSubwordsUpTo`. -/
lemma nonPalindromicSubwordsUpTo_def (w : List Bool) (M : ℕ) :
    nonPalindromicSubwordsUpTo w M =
      (subwordsUpTo w M).filter (fun u ↦ ¬ u.Palindrome) := by rfl

/-- Rational average of character density `\mathscr{D}(c, u)` over a finite set `S` of words. -/
def averageCharDensityRat (c : Bool) (S : Finset (List Bool)) : ℚ :=
  (∑ u ∈ S, charDensityRat c u) / (S.card : ℚ)

/-- Definitional unfolding of `averageCharDensityRat`. -/
lemma averageCharDensityRat_def (c : Bool) (S : Finset (List Bool)) :
    averageCharDensityRat c S = (∑ u ∈ S, charDensityRat c u) / (S.card : ℚ) := by rfl

/-- Real average of character density `\mathscr{D}(c, u)` over a finite set `S` of words. -/
noncomputable def averageCharDensity (c : Bool) (S : Finset (List Bool)) : ℝ :=
  (∑ u ∈ S, charDensity c u) / (S.card : ℝ)

/-- Definitional unfolding of `averageCharDensity`. -/
lemma averageCharDensity_def (c : Bool) (S : Finset (List Bool)) :
    averageCharDensity c S = (∑ u ∈ S, charDensity c u) / (S.card : ℝ) := by rfl

/-- Compatibility between `averageCharDensity` and `averageCharDensityRat`. -/
@[simp, grind =]
lemma averageCharDensity_eq_ratCast (c : Bool) (S : Finset (List Bool)) :
    averageCharDensity c S = (averageCharDensityRat c S : ℝ) := by
  rw [averageCharDensity_def, averageCharDensityRat_def]
  push_cast
  simp only [charDensity_eq_ratCast]

/-- Membership characterization for `subwordsUpTo`. -/
@[simp, grind =]
lemma mem_subwordsUpTo {w : List Bool} {M : ℕ} {u : List Bool} :
    u ∈ subwordsUpTo w M ↔ ∃ L ∈ Finset.Icc 1 M, u ∈ w.subwordSet L := by
  simp [subwordsUpTo_def]

/-- Distinct-length subword sets of `w` are pairwise disjoint. -/
private lemma pairwiseDisjoint_subwordSet (w : List Bool) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) w.subwordSet := by
  intro L₁ _ L₂ _ hne
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  have h1 := ((List.mem_subwordSet L₁ w u).mp hu₁).2
  have h2 := ((List.mem_subwordSet L₂ w u).mp hu₂).2
  omega

private lemma pairwiseDisjoint_filter_subwordSet (w : List Bool) (P : List Bool → Prop)
    [DecidablePred P] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun L ↦ (w.subwordSet L).filter P) := by
  intro L₁ _ L₂ _ hne
  exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
    (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
      (pairwiseDisjoint_subwordSet w (Set.mem_univ L₁) (Set.mem_univ L₂) hne))

private lemma card_subwordsUpTo (w : List Bool) (M : ℕ) :
    (subwordsUpTo w M).card = ∑ L ∈ Finset.Icc 1 M, w.subwordComplexity L := by
  rw [subwordsUpTo_def, Finset.card_biUnion (fun L₁ _ L₂ _ hne ↦
    pairwiseDisjoint_subwordSet w (Set.mem_univ L₁) (Set.mem_univ L₂) hne)]
  refine Finset.sum_congr rfl fun L _ ↦ (List.subwordComplexity_def L w).symm

private lemma card_palindromicSubwordsUpTo (w : List Bool) (M : ℕ) :
    (palindromicSubwordsUpTo w M).card =
      ∑ L ∈ Finset.Icc 1 M, ((w.subwordSet L).filter List.Palindrome).card := by
  rw [palindromicSubwordsUpTo_def, subwordsUpTo_def, Finset.filter_biUnion]
  exact Finset.card_biUnion (fun L₁ _ L₂ _ hne ↦
    pairwiseDisjoint_filter_subwordSet w List.Palindrome (Set.mem_univ L₁) (Set.mem_univ L₂) hne)

private lemma card_nonPalindromicSubwordsUpTo_add (w : List Bool) (M : ℕ) :
    (palindromicSubwordsUpTo w M).card + (nonPalindromicSubwordsUpTo w M).card =
      (subwordsUpTo w M).card := by
  rw [palindromicSubwordsUpTo_def, nonPalindromicSubwordsUpTo_def]
  exact Finset.card_filter_add_card_filter_not _

private lemma sum_charDensityRat_filter_subwordSet (c : Bool) (w : List Bool) (M : ℕ)
    (P : List Bool → Prop) [DecidablePred P] :
    ∑ u ∈ (subwordsUpTo w M).filter P, charDensityRat c u =
      ∑ L ∈ Finset.Icc 1 M,
        (((∑ u ∈ (w.subwordSet L).filter P, u.count c : ℕ) : ℚ) / (L : ℚ)) := by
  rw [subwordsUpTo_def, Finset.filter_biUnion, Finset.sum_biUnion (fun L₁ _ L₂ _ hne ↦
    pairwiseDisjoint_filter_subwordSet w P (Set.mem_univ L₁) (Set.mem_univ L₂) hne)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have hterm : ∀ u ∈ (w.subwordSet L).filter P,
      charDensityRat c u = ((u.count c : ℚ) / (L : ℚ)) := fun u hu ↦ by
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hlen : u.length = L := ((List.mem_subwordSet L w u).mp hu_mem).2
    rw [charDensityRat_def, hlen]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Nat.cast_sum]

private lemma sum_charDensityRat_subwordsUpTo (c : Bool) (w : List Bool) (M : ℕ) :
    ∑ u ∈ subwordsUpTo w M, charDensityRat c u =
      ∑ L ∈ Finset.Icc 1 M,
        (((∑ u ∈ w.subwordSet L, u.count c : ℕ) : ℚ) / (L : ℚ)) := by
  have h := sum_charDensityRat_filter_subwordSet c w M (fun _ ↦ True)
  simpa using h

private lemma sum_charDensityRat_add_nonPal (c : Bool) (w : List Bool) (M : ℕ) :
    (∑ u ∈ palindromicSubwordsUpTo w M, charDensityRat c u) +
      (∑ u ∈ nonPalindromicSubwordsUpTo w M, charDensityRat c u) =
      ∑ u ∈ subwordsUpTo w M, charDensityRat c u := by
  rw [palindromicSubwordsUpTo_def, nonPalindromicSubwordsUpTo_def]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma sum_charDensityRat_compl (S : Finset (List Bool))
    (hne : ∀ u ∈ S, u ≠ []) :
    (∑ u ∈ S, charDensityRat false u) + (∑ u ∈ S, charDensityRat true u) = (S.card : ℚ) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ u ∈ S, charDensityRat false u + charDensityRat true u = 1 := fun u hu ↦ by
    have hR : (charDensityRat false u + charDensityRat true u : ℝ) = 1 := by
      simpa [charDensity_eq_ratCast] using charDensity_false_add_true (hne u hu)
    exact_mod_cast hR
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

end SubwordCollectionsAndAverages

section FiniteF10Verification

private def f10Word : List Bool :=
  [true, false, true, true, false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, false,
   true, true, false, true, false, true, true, false, true, false, true, true, false,
   true, true, false, true, false, true, true, false, true, true, false]

private lemma concatFibWord_ten_eq_f10Word : concatFibWord 10 = f10Word := by decide

/-- Length of `concatFibWord 10` (`f_{10}`) is `89 = Nat.fib 11`. -/
theorem concatFibWord_ten_length : (concatFibWord 10).length = 89 := by decide

private def f10ExpectedStats (L : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match L with
  | 1 => (2, 1, 2, 1)
  | 2 => (3, 2, 1, 0)
  | 3 => (4, 5, 2, 3)
  | 4 => (5, 8, 1, 2)
  | 5 => (6, 11, 2, 3)
  | 6 => (7, 16, 1, 2)
  | 7 => (8, 21, 2, 5)
  | 8 => (9, 28, 1, 4)
  | 9 => (10, 35, 2, 7)
  | 10 => (11, 42, 1, 4)
  | 11 => (12, 51, 2, 9)
  | 12 => (13, 60, 1, 4)
  | 13 => (14, 69, 2, 9)
  | 14 => (15, 80, 1, 6)
  | 15 => (16, 91, 2, 11)
  | 16 => (17, 104, 1, 6)
  | 17 => (18, 117, 2, 13)
  | 18 => (19, 130, 1, 6)
  | 19 => (20, 145, 2, 15)
  | 20 => (21, 160, 1, 8)
  | 21 => (22, 177, 2, 17)
  | 22 => (23, 194, 1, 8)
  | 23 => (24, 211, 2, 17)
  | 24 => (25, 230, 1, 10)
  | 25 => (26, 249, 2, 19)
  | 26 => (27, 268, 1, 10)
  | 27 => (28, 289, 2, 21)
  | 28 => (29, 310, 1, 10)
  | 29 => (30, 333, 2, 23)
  | 30 => (31, 356, 1, 12)
  | _ => (0, 0, 0, 0)

private def f10ExactIdxs (L : ℕ) : List ℕ :=
  if L = 1 then [0, 1]
  else if L = 2 then [0, 1, 2]
  else if L = 3 then [0, 1, 2, 4]
  else if L = 4 then [0, 1, 2, 3, 4]
  else if L = 5 then [0, 1, 2, 3, 4, 7]
  else if L = 6 then [0, 1, 2, 3, 4, 6, 7]
  else if L = 7 then [0, 1, 2, 3, 4, 5, 6, 7]
  else if 8 ≤ L ∧ L ≤ 12 then List.range 8 ++ List.range' (20 - L) (L - 7)
  else if 13 ≤ L ∧ L ≤ 20 then List.range 13 ++ List.range' (33 - L) (L - 12)
  else if 21 ≤ L ∧ L ≤ 30 then List.range 21 ++ List.range' (54 - L) (L - 20)
  else []

private def f10CandList (L : ℕ) : List (List Bool) :=
  (f10ExactIdxs L).map fun i ↦ (f10Word.drop i).take L

private def allWindows (L : ℕ) (w : List Bool) : List (List Bool) :=
  (List.range (w.length + 1 - L)).map fun i ↦ (w.drop i).take L

private def listPairwiseDistinct : List (List Bool) → Bool
  | [] => true
  | u :: us => !us.contains u && listPairwiseDistinct us

private lemma nodup_of_listPairwiseDistinct : ∀ {l : List (List Bool)},
    listPairwiseDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | u :: us, h => by
    simp only [listPairwiseDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_listPairwiseDistinct h.2⟩
    intro hmem
    have hcon := List.contains_iff_mem.mpr hmem
    rw [h.1] at hcon
    cases hcon

private lemma mem_allWindows_iff (L : ℕ) (w u : List Bool) :
    u ∈ allWindows L w ↔ u ∈ w.subwordSet L := by
  rw [List.mem_subwordSet_iff_exists_take_drop]
  simp [allWindows]

private def f10CertCheck (L : ℕ) : Bool :=
  let cand := f10CandList L
  let pals := cand.filter (fun u ↦ decide (u.reverse = u))
  let idxs := f10ExactIdxs L
  listPairwiseDistinct cand &&
  idxs.all (fun i ↦ decide (i < f10Word.length + 1 - L)) &&
  (allWindows L f10Word).all (fun u ↦ cand.contains u) &&
  decide ((cand.length, (cand.map (fun u ↦ u.count false)).sum,
    pals.length, (pals.map (fun u ↦ u.count false)).sum) = f10ExpectedStats L)

private lemma f10CertCheck_all : (List.range' 1 30).all f10CertCheck = true := by decide

private lemma f10CertCheck_of_mem {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    f10CertCheck L = true :=
  List.all_eq_true.mp f10CertCheck_all L (List.mem_range'.mpr ⟨L - 1, by omega, by omega⟩)

private lemma nodup_f10CandList {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    (f10CandList L).Nodup := by
  have hc := f10CertCheck_of_mem hL1 hL30
  simp only [f10CertCheck, Bool.and_eq_true] at hc
  exact nodup_of_listPairwiseDistinct hc.1.1.1

private lemma toFinset_f10CandList {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    (f10CandList L).toFinset = f10Word.subwordSet L := by
  have hc := f10CertCheck_of_mem hL1 hL30
  simp only [f10CertCheck, Bool.and_eq_true] at hc
  have hbound : ∀ i ∈ f10ExactIdxs L, i < f10Word.length + 1 - L := fun i hi ↦
    of_decide_eq_true (List.all_eq_true.mp hc.1.1.2 i hi)
  have hcov : ∀ u ∈ allWindows L f10Word, (f10CandList L).contains u = true := fun u hu ↦
    List.all_eq_true.mp hc.1.2 u hu
  ext u
  rw [List.mem_toFinset]
  constructor
  · intro hu
    rw [f10CandList, List.mem_map] at hu
    rcases hu with ⟨i, hi, rfl⟩
    exact (List.mem_subwordSet_iff_exists_take_drop).mpr ⟨i, hbound i hi, rfl⟩
  · intro hu
    rw [← mem_allWindows_iff] at hu
    exact List.contains_iff_mem.mp (hcov u hu)

private lemma f10CandList_stats {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    let cand := f10CandList L
    let pals := cand.filter (fun u ↦ decide (u.reverse = u))
    (cand.length, (cand.map (fun u ↦ u.count false)).sum,
      pals.length, (pals.map (fun u ↦ u.count false)).sum) = f10ExpectedStats L := by
  have hc := f10CertCheck_of_mem hL1 hL30
  simp only [f10CertCheck, Bool.and_eq_true] at hc
  exact of_decide_eq_true hc.2

private lemma sum_toFinset_eq_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hl.1]), List.map_cons, List.sum_cons,
      ih hl.2]

private lemma f10Word_subwordComplexity_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    f10Word.subwordComplexity L = (f10ExpectedStats L).1 := by
  rw [List.subwordComplexity_def, ← toFinset_f10CandList hL1 hL30,
    List.toFinset_card_of_nodup (nodup_f10CandList hL1 hL30)]
  exact congrArg Prod.fst (f10CandList_stats hL1 hL30)

private lemma f10Word_card_filter_palindrome_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    ((f10Word.subwordSet L).filter List.Palindrome).card = (f10ExpectedStats L).2.2.1 := by
  have hnodup : ((f10CandList L).filter (fun u ↦ decide (u.reverse = u))).Nodup :=
    (nodup_f10CandList hL1 hL30).filter _
  have hfin : (f10Word.subwordSet L).filter List.Palindrome =
      ((f10CandList L).filter (fun u ↦ decide (u.reverse = u))).toFinset := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      ← toFinset_f10CandList hL1 hL30, List.Palindrome.iff_reverse_eq]
  rw [hfin, List.toFinset_card_of_nodup hnodup]
  exact congrArg (fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1) (f10CandList_stats hL1 hL30)

private lemma f10Word_sum_count_false_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    ∑ u ∈ f10Word.subwordSet L, u.count false = (f10ExpectedStats L).2.1 := by
  rw [← toFinset_f10CandList hL1 hL30,
    sum_toFinset_eq_of_nodup (nodup_f10CandList hL1 hL30) (fun u ↦ u.count false)]
  exact congrArg (fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1) (f10CandList_stats hL1 hL30)

private lemma f10Word_sum_count_false_pal_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    ∑ u ∈ (f10Word.subwordSet L).filter List.Palindrome, u.count false =
      (f10ExpectedStats L).2.2.2 := by
  have hnodup : ((f10CandList L).filter (fun u ↦ decide (u.reverse = u))).Nodup :=
    (nodup_f10CandList hL1 hL30).filter _
  have hfin : (f10Word.subwordSet L).filter List.Palindrome =
      ((f10CandList L).filter (fun u ↦ decide (u.reverse = u))).toFinset := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      ← toFinset_f10CandList hL1 hL30, List.Palindrome.iff_reverse_eq]
  rw [hfin, sum_toFinset_eq_of_nodup hnodup (fun u ↦ u.count false)]
  exact congrArg (fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2) (f10CandList_stats hL1 hL30)

/-- For every length `1 ≤ L ≤ 30`, `f_{10}` (`concatFibWord 10`) has subword complexity
`L + 1`. -/
theorem f10SubwordComplexity_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    (concatFibWord 10).subwordComplexity L = L + 1 := by
  rw [concatFibWord_ten_eq_f10Word, f10Word_subwordComplexity_eq hL1 hL30]
  interval_cases L <;> decide

/-- For every length `1 ≤ L ≤ 30`, `f_{10}` has `2` unique palindromic subwords when `L` is odd
and `1` unique palindromic subword when `L` is even. -/
theorem f10PalindromicCount_eq {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    (((concatFibWord 10).subwordSet L).filter List.Palindrome).card =
      if Odd L then 2 else 1 := by
  rw [concatFibWord_ten_eq_f10Word, f10Word_card_filter_palindrome_eq hL1 hL30]
  interval_cases L <;> decide

/-- Total number of unique subwords of `f_{10}` with lengths `1 ≤ L ≤ 29` is `464`. -/
theorem f10TotalUniqueSubwords_eq :
    (subwordsUpTo (concatFibWord 10) 29).card = 464 := by
  rw [card_subwordsUpTo]
  have hsum : ∑ L ∈ Finset.Icc 1 29, (concatFibWord 10).subwordComplexity L =
      ∑ L ∈ Finset.Icc 1 29, (L + 1) := by
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    exact f10SubwordComplexity_eq hL.1 (by omega)
  rw [hsum]
  decide

/-- Total number of palindromic subwords of `f_{10}` with lengths `1 ≤ L ≤ 29` is `44`. -/
theorem f10TotalPalindromic_eq :
    (palindromicSubwordsUpTo (concatFibWord 10) 29).card = 44 := by
  rw [card_palindromicSubwordsUpTo]
  have hsum : ∑ L ∈ Finset.Icc 1 29,
      (((concatFibWord 10).subwordSet L).filter List.Palindrome).card =
      ∑ L ∈ Finset.Icc 1 29, if Odd L then 2 else 1 := by
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    exact f10PalindromicCount_eq hL.1 (by omega)
  rw [hsum]
  decide

/-- Total number of non-palindromic subwords of `f_{10}` with lengths `1 ≤ L ≤ 29` is `420`. -/
theorem f10TotalNonPalindromic_eq :
    (nonPalindromicSubwordsUpTo (concatFibWord 10) 29).card = 420 := by
  have hadd := card_nonPalindromicSubwordsUpTo_add (concatFibWord 10) 29
  rw [f10TotalPalindromic_eq, f10TotalUniqueSubwords_eq] at hadd
  omega

/-- Reversal density invariance across all `464` unique subwords of `f_{10}` up to length `29`. -/
theorem f10_all_subwords_density_reverse_eq (c : Bool) :
    ∀ u ∈ subwordsUpTo (concatFibWord 10) 29,
      charDensity c u.reverse = charDensity c u :=
  fun u _ ↦ charDensity_reverse c u

private lemma sum_Icc_1_29_eq (g : ℕ → ℚ) :
    ∑ L ∈ Finset.Icc 1 29, g L =
      g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 +
      g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 + g 20 +
      g 21 + g 22 + g 23 + g 24 + g 25 + g 26 + g 27 + g 28 + g 29 := by
  change ∑ L ∈ Finset.Ico 1 30, g L = _
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ, add_assoc]

private lemma sum_f10_density_false_eq :
    ∑ u ∈ subwordsUpTo (concatFibWord 10) 29, charDensityRat false u =
      103419127196857 / 582272390700 := by
  rw [sum_charDensityRat_subwordsUpTo]
  have hsum : ∑ L ∈ Finset.Icc 1 29,
        (((∑ u ∈ (concatFibWord 10).subwordSet L, u.count false : ℕ) : ℚ) / (L : ℚ)) =
      ∑ L ∈ Finset.Icc 1 29, (((f10ExpectedStats L).2.1 : ℚ) / (L : ℚ)) := by
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    rw [concatFibWord_ten_eq_f10Word, f10Word_sum_count_false_eq hL.1 (by omega)]
  rw [hsum, sum_Icc_1_29_eq]
  norm_num [f10ExpectedStats]

private lemma sum_f10_pal_density_false_eq :
    ∑ u ∈ palindromicSubwordsUpTo (concatFibWord 10) 29, charDensityRat false u =
      6558418890253 / 388181593800 := by
  rw [palindromicSubwordsUpTo_def, sum_charDensityRat_filter_subwordSet]
  have hsum : ∑ L ∈ Finset.Icc 1 29,
        (((∑ u ∈ ((concatFibWord 10).subwordSet L).filter List.Palindrome,
          u.count false : ℕ) : ℚ) / (L : ℚ)) =
      ∑ L ∈ Finset.Icc 1 29, (((f10ExpectedStats L).2.2.2 : ℚ) / (L : ℚ)) := by
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    rw [concatFibWord_ten_eq_f10Word, f10Word_sum_count_false_pal_eq hL.1 (by omega)]
  rw [hsum, sum_Icc_1_29_eq]
  norm_num [f10ExpectedStats]

private lemma subwordsUpTo_ne_nil {w : List Bool} {M : ℕ} {u : List Bool}
    (hu : u ∈ subwordsUpTo w M) : u ≠ [] := by
  rw [mem_subwordsUpTo] at hu
  rcases hu with ⟨L, hL, huL⟩
  rw [Finset.mem_Icc] at hL
  have hlen := ((List.mem_subwordSet L w u).mp huL).2
  exact List.ne_nil_of_length_pos (by omega)

/-- Exact rational average `0`-density across all `464` unique subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `103419127196857 / 270174389284800 ≈ 0.3827866`. -/
theorem f10AverageZeroDensity_eq :
    averageCharDensityRat false (subwordsUpTo (concatFibWord 10) 29) =
      103419127196857 / 270174389284800 := by
  rw [averageCharDensityRat_def, f10TotalUniqueSubwords_eq, sum_f10_density_false_eq]
  norm_num

/-- Exact rational average `1`-density across all `464` unique subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `166755262087943 / 270174389284800 ≈ 0.6172134`. -/
theorem f10AverageOneDensity_eq :
    averageCharDensityRat true (subwordsUpTo (concatFibWord 10) 29) =
      166755262087943 / 270174389284800 := by
  have hsum := sum_charDensityRat_compl (subwordsUpTo (concatFibWord 10) 29)
    (fun _ hu ↦ subwordsUpTo_ne_nil hu)
  rw [f10TotalUniqueSubwords_eq, sum_f10_density_false_eq] at hsum
  rw [averageCharDensityRat_def, f10TotalUniqueSubwords_eq]
  linarith

/-- Average densities across all `464` unique subwords of `f_{10}` (`1 ≤ L ≤ 29`) round to
`0.3828` (`0`s) and `0.6172` (`1`s) to four decimal places. -/
theorem f10_summary_statistics_approx :
    |(averageCharDensity false (subwordsUpTo (concatFibWord 10) 29)) - 0.3828| < 0.00005 ∧
    |(averageCharDensity true (subwordsUpTo (concatFibWord 10) 29)) - 0.6172| < 0.00005 := by
  rw [averageCharDensity_eq_ratCast, averageCharDensity_eq_ratCast,
    f10AverageZeroDensity_eq, f10AverageOneDensity_eq]
  norm_num

/-- Exact rational average `0`-density across all `44` palindromic subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `6558418890253 / 17079990127200 ≈ 0.3839826`. -/
theorem f10PalAverageZeroDensity_eq :
    averageCharDensityRat false (palindromicSubwordsUpTo (concatFibWord 10) 29) =
      6558418890253 / 17079990127200 := by
  rw [averageCharDensityRat_def, f10TotalPalindromic_eq, sum_f10_pal_density_false_eq]
  norm_num

/-- Exact rational average `1`-density across all `44` palindromic subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `10521571236947 / 17079990127200 ≈ 0.6160174`. -/
theorem f10PalAverageOneDensity_eq :
    averageCharDensityRat true (palindromicSubwordsUpTo (concatFibWord 10) 29) =
      10521571236947 / 17079990127200 := by
  have hsum := sum_charDensityRat_compl (palindromicSubwordsUpTo (concatFibWord 10) 29)
    (fun _ hu ↦ subwordsUpTo_ne_nil (Finset.mem_filter.mp hu).1)
  rw [f10TotalPalindromic_eq, sum_f10_pal_density_false_eq] at hsum
  rw [averageCharDensityRat_def, f10TotalPalindromic_eq]
  linarith

/-- Exact rational average `0`-density across all `420` non-palindromic subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `37432599544591 / 97821761637600 ≈ 0.3826613`. -/
theorem f10NonPalAverageZeroDensity_eq :
    averageCharDensityRat false (nonPalindromicSubwordsUpTo (concatFibWord 10) 29) =
      37432599544591 / 97821761637600 := by
  have hadd := sum_charDensityRat_add_nonPal false (concatFibWord 10) 29
  rw [sum_f10_density_false_eq, sum_f10_pal_density_false_eq] at hadd
  rw [averageCharDensityRat_def, f10TotalNonPalindromic_eq]
  linarith

/-- Exact rational average `1`-density across all `420` non-palindromic subwords of `f_{10}`
(`1 ≤ L ≤ 29`): `60389162093009 / 97821761637600 ≈ 0.6173387`. -/
theorem f10NonPalAverageOneDensity_eq :
    averageCharDensityRat true (nonPalindromicSubwordsUpTo (concatFibWord 10) 29) =
      60389162093009 / 97821761637600 := by
  have hsum := sum_charDensityRat_compl (nonPalindromicSubwordsUpTo (concatFibWord 10) 29)
    (fun _ hu ↦ subwordsUpTo_ne_nil (Finset.mem_filter.mp hu).1)
  have h0 : ∑ u ∈ nonPalindromicSubwordsUpTo (concatFibWord 10) 29, charDensityRat false u =
      420 * (37432599544591 / 97821761637600 : ℚ) := by
    have h := f10NonPalAverageZeroDensity_eq
    rw [averageCharDensityRat_def, f10TotalNonPalindromic_eq] at h
    linarith
  rw [f10TotalNonPalindromic_eq, h0] at hsum
  rw [averageCharDensityRat_def, f10TotalNonPalindromic_eq]
  linarith

/-- Palindromic and non-palindromic average densities across subwords of `f_{10}` (`1 ≤ L ≤ 29`)
round to `0.3840 / 0.6160` and `0.3827 / 0.6173` respectively to four decimal places. -/
theorem f10_pal_nonpal_statistics_approx :
    |(averageCharDensity false (palindromicSubwordsUpTo (concatFibWord 10) 29)) - 0.3840| <
        0.00005 ∧
    |(averageCharDensity true (palindromicSubwordsUpTo (concatFibWord 10) 29)) - 0.6160| <
        0.00005 ∧
    |(averageCharDensity false (nonPalindromicSubwordsUpTo (concatFibWord 10) 29)) - 0.3827| <
        0.00005 ∧
    |(averageCharDensity true (nonPalindromicSubwordsUpTo (concatFibWord 10) 29)) - 0.6173| <
        0.00005 := by
  rw [averageCharDensity_eq_ratCast, averageCharDensity_eq_ratCast,
    averageCharDensity_eq_ratCast, averageCharDensity_eq_ratCast,
    f10PalAverageZeroDensity_eq, f10PalAverageOneDensity_eq,
    f10NonPalAverageZeroDensity_eq, f10NonPalAverageOneDensity_eq]
  norm_num

/-- Completeness of `f_{10}` (`length 89`) for lengths `1 ≤ L ≤ 30`: the finite subword set
`(concatFibWord 10).subwordSet L` equals the full factor language
`InfiniteWord.oneSidedLanguageOfLength concatFibInf L` of the infinite Fibonacci word. -/
theorem f10_subwordSet_eq_concatFibInf {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    ((concatFibWord 10).subwordSet L : Set (List Bool)) =
      InfiniteWord.oneSidedLanguageOfLength concatFibInf L := by
  have hfib11 : Nat.fib (9 + 2) = 89 := by decide
  have hpref : List.ofFn (fun i : Fin 89 ↦ concatFibInf i) = concatFibWord 10 := by
    have h := ofFn_concatFibInf_eq_concatFibWord 9
    exact hfib11 ▸ h
  have hsub : ((concatFibWord 10).subwordSet L : Set (List Bool)) ⊆
      InfiniteWord.oneSidedLanguageOfLength concatFibInf L := by
    intro u hu
    rw [Finset.mem_coe, List.mem_subwordSet_iff_exists_take_drop] at hu
    rcases hu with ⟨i, hi, rfl⟩
    have hiL : i + L ≤ 89 := by
      have hlen := concatFibWord_ten_length
      omega
    refine ⟨i, ?_⟩
    rw [← hpref]
    refine List.ext_getElem ?_ fun j hj _ ↦ ?_
    · simp only [InfiniteWord.length_infSlice, List.length_take, List.length_drop,
        List.length_ofFn]
      omega
    · simp only [InfiniteWord.getElem_infSlice, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
  have hcard : InfiniteWord.oneSidedComplexity concatFibInf L = L + 1 :=
    oneSidedComplexity_concatFibInf L
  refine Set.eq_of_subset_of_ncard_le hsub ?_
    (InfiniteWord.oneSidedLanguageOfLength_finite concatFibInf L)
  rw [Set.ncard_coe_finset, ← InfiniteWord.oneSidedComplexity_def, hcard,
    ← List.subwordComplexity_def, f10SubwordComplexity_eq hL1 hL30]

end FiniteF10Verification

end Papers.arxiv_2507_19351
