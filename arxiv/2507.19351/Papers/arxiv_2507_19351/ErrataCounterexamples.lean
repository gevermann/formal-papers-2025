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

public import Papers.arxiv_2507_19351.FiniteAnalysis

/-!
# Source Discrepancy Counterexamples and Repaired Statements

Formalizes compiling counterexamples on genuine carriers and sharp repaired statements for the
statement discrepancies in `Main.tex` (`arXiv:2507.19351v1`):

1. **Section 2.1 (`Main.tex`, lines 93–95) — printed `f_7` under `σ : 0 ↦ 01, 1 ↦ 0`**:
   `Main.tex` lists `f_6 = 01001010` (`fibonacciWordIter 4`, length `8`) followed by
   `f_7 = 01001011001001` (length `14`, containing `11`). Under `σ`, `σ(f_6) = fibonacciWordIter 5`
   has length `13` (`0100101001001`) and contains no adjacent `11`
   (`Papers.arxiv_2507_19351.erratum_line95_f7_ne_printed` and
   `Papers.arxiv_2507_19351.erratum_line95_f7_repaired`).
2. **Section 2.5 (`Main.tex`, line 129) — `|f_{10}| = F_{10} = 55` and `29`-completeness of `f_9`**:
   under the paper's `f_0 = 0, f_1 = 1` (`|f_0| = F_0 = 1, |f_1| = F_1 = 1`),
   `concatFibWord 10` has length `89` (and captures all `464` subwords of lengths `1..29` and
   all `L + 1` factors for `1 ≤ L ≤ 30`), whereas `concatFibWord 9` has length `55 = F_9` and
   omits factors starting at `L = 23` (e.g. `subwordComplexity 25 (concatFibWord 9) ≤ 23 < 26`,
   palindromic count `≤ 1 ≠ 2` at `L = 25`, and `(subwordsUpTo (concatFibWord 9) 29).card < 464`).
3. **Section 3.4 (`Main.tex`, lines 223–229) — Droubay–Pirillo palindromic complexity vs.
   palindromic prefix lengths `1, 3, 8, 21`**:
   reconciles Table 1 (`if Odd L then 2 else 1` on `f_{10}`) with Droubay–Pirillo
   (`Papers.arxiv_2507_19351.oneSidedPalindromeComplexity_concatFibInf` in `SubwordDensity`),
   showing there is no deviation between `f_{10}` and the infinite Fibonacci word for
   `1 ≤ L ≤ 30`, and disproving the assertion that lengths `8` and `21` are palindromic prefix
   lengths of either `concatFibInf` or `fibonacciWord`. The actual palindromic prefix lengths in
   `1..34` are `{1, 3, 6, 11, 19, 32}` (`F_k - 2` for `k ≥ 3`).

## Main declarations

- `Papers.arxiv_2507_19351.printedMorphicF7`,
  `Papers.arxiv_2507_19351.erratum_line95_f7_ne_printed`,
  `Papers.arxiv_2507_19351.erratum_line95_f7_repaired`:
  counterexample and repaired computation for the printed `f_7` in `Main.tex` line 95.
- `Papers.arxiv_2507_19351.erratum_line129_f10_length_ne_55`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_incomplete`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_pal_count_25`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_total_subwords_lt`:
  index/length discrepancy between `f_9` (length `55`) and `f_{10}` (length `89`).
- `Papers.arxiv_2507_19351.erratum_lines223_229_no_droubay_pirillo_deviation`,
  `Papers.arxiv_2507_19351.erratum_lines223_229_not_palindrome_prefix_8_21`,
  `Papers.arxiv_2507_19351.erratum_lines223_229_palindromic_prefixes_le_34`:
  reconciliation with Droubay–Pirillo and disproof/repair of the claimed palindromic prefix lengths.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2507.19351v1`):
- Line 95 (`f_7 = 01001011001001`) — `Papers.arxiv_2507_19351.printedMorphicF7`,
  `Papers.arxiv_2507_19351.erratum_line95_f7_ne_printed`,
  `Papers.arxiv_2507_19351.erratum_line95_f7_repaired`.
- Line 129 (`f_{10}` and `F_{10} = 55`) —
  `Papers.arxiv_2507_19351.erratum_line129_f10_length_ne_55`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_incomplete`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_pal_count_25`,
  `Papers.arxiv_2507_19351.erratum_line129_f9_total_subwords_lt`.
- Lines 223–229 (Droubay–Pirillo and palindromic prefixes `1, 3, 8, 21`) —
  `Papers.arxiv_2507_19351.erratum_lines223_229_no_droubay_pirillo_deviation`,
  `Papers.arxiv_2507_19351.erratum_lines223_229_not_palindrome_prefix_8_21`,
  `Papers.arxiv_2507_19351.erratum_lines223_229_palindromic_prefixes_le_34`.

## Formalization Notes

All three compiled-source discrepancies from `arXiv:2507.19351v1` (`Main.tex` lines 95, 129, and
223–229) are verified with counterexamples and repaired statements in this module.
-/

public section

namespace Papers.arxiv_2507_19351

open List InfiniteWord

section Erratum1MorphicF7

/-- The 14-character binary string `01001011001001` tested as a candidate for the seventh morphic
Fibonacci iterate. -/
@[expose]
def printedMorphicF7 : List Bool :=
  [false, true, false, false, true, false, true, true, false, false, true, false, false, true]

/-- Counterexample showing that under `σ : 0 ↦ 01, 1 ↦ 0`, `fibonacciSubst (fibonacciWordIter 4)`
(`σ(01001010)`) neither equals `printedMorphicF7` (`01001011001001`) nor has length `14`, and
`printedMorphicF7` contains adjacent `11` which cannot occur in any `σ`-image. -/
theorem erratum_line95_f7_ne_printed :
    fibonacciSubst (fibonacciWordIter 4) ≠ printedMorphicF7 ∧
    printedMorphicF7.length = 14 ∧
    (fibonacciSubst (fibonacciWordIter 4)).length = 13 ∧
    [true, true] <:+: printedMorphicF7 ∧
    ¬ ([true, true] <:+: fibonacciSubst (fibonacciWordIter 4)) := by
  refine ⟨by decide, rfl, by decide, by decide, ?_⟩
  rintro ⟨s, t, hst⟩
  have h5 : fibonacciSubst (fibonacciWordIter 4) = fibonacciWordIter 5 := rfl
  rw [h5] at hst
  have hlen : s.length + 2 + t.length = (fibonacciWordIter 5).length := by
    have h := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hi : s.length + 1 < (fibonacciWordIter 5).length := by omega
  have h1 : (fibonacciWordIter 5)[s.length]'(Nat.lt_of_succ_lt hi) = true := by
    have he := congrArg (fun l ↦ l[s.length]?) hst
    rw [List.append_assoc, List.getElem?_append_right (le_refl s.length),
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)] at he
    have he1 : ([true, true] ++ t)[0]? = some true := rfl
    rw [Nat.sub_self, he1] at he
    exact Option.some.inj he.symm
  have h2 : (fibonacciWordIter 5)[s.length + 1]'hi = true := by
    have he := congrArg (fun l ↦ l[s.length + 1]?) hst
    rw [List.append_assoc, List.getElem?_append_right (by omega : s.length ≤ s.length + 1),
      List.getElem?_eq_getElem hi] at he
    have he1 : ([true, true] ++ t)[1]? = some true := rfl
    rw [show s.length + 1 - s.length = 1 from by omega, he1] at he
    exact Option.some.inj he.symm
  exact fibonacciWordIter_no_adj_true 5 s.length hi ⟨h1, h2⟩

/-- Exact evaluation of `σ^5(0) = σ(01001010)`: `0100101001001` of length `13`. -/
theorem erratum_line95_f7_repaired :
    fibonacciSubst (fibonacciWordIter 4) =
      [false, true, false, false, true, false, true, false, false, true, false, false, true] ∧
    fibonacciWordIter 4 = [false, true, false, false, true, false, true, false] := by
  decide

end Erratum1MorphicF7

section Erratum2F10Length55

private def f9Word : List Bool :=
  [true, false, true, true, false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, false,
   true, false, true]

private lemma concatFibWord_nine_eq_f9Word : concatFibWord 9 = f9Word := by decide

/-- Length separation under `f_0 = 0, f_1 = 1, f_n = f_{n-1} f_{n-2}` (`|f_0| = 1, |f_1| = 1`):
`concatFibWord 10` has length `89 ≠ 55`, while `concatFibWord 9` has length `55`. -/
theorem erratum_line129_f10_length_ne_55 :
    (concatFibWord 10).length ≠ 55 ∧
    (concatFibWord 10).length = 89 ∧
    (concatFibWord 9).length = 55 := by
  decide

private lemma f9_subwordComplexity_25_le :
    (concatFibWord 9).subwordComplexity 25 ≤ 23 := by
  let idxs : List ℕ := List.range 21 ++ [29, 30]
  have hcheck :
      ((List.range (f9Word.length + 1 - 25)).map (fun i ↦ (f9Word.drop i).take 25)).all
        (fun u ↦ (idxs.map (fun j ↦ (f9Word.drop j).take 25)).contains u) = true := by
    decide
  rw [concatFibWord_nine_eq_f9Word, List.subwordComplexity_def]
  have hsub : f9Word.subwordSet 25 ⊆
      (idxs.map (fun j ↦ (f9Word.drop j).take 25)).toFinset := by
    intro u hu
    rw [List.mem_subwordSet_iff_exists_take_drop] at hu
    rcases hu with ⟨i, hi, rfl⟩
    have hmem : (f9Word.drop i).take 25 ∈
        (List.range (f9Word.length + 1 - 25)).map (fun k ↦ (f9Word.drop k).take 25) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hcheck _ hmem))
  calc
    (f9Word.subwordSet 25).card
        ≤ (idxs.map (fun j ↦ (f9Word.drop j).take 25)).toFinset.card :=
      Finset.card_le_card hsub
    _ ≤ (idxs.map (fun j ↦ (f9Word.drop j).take 25)).length := List.toFinset_card_le _
    _ = 23 := by decide

/-- Counterexample showing the length-`55` word `concatFibWord 9` fails to capture all unique
subwords of the infinite Fibonacci word up to length `29`: at `L = 25`, `concatFibWord 9` has at
most `23` subwords whereas `concatFibInf` (and `concatFibWord 10`) has `26`. -/
theorem erratum_line129_f9_incomplete :
    (concatFibWord 9).subwordComplexity 25 < oneSidedComplexity concatFibInf 25 ∧
    (concatFibWord 9).subwordComplexity 25 ≤ 23 ∧
    (concatFibWord 10).subwordComplexity 25 = 26 := by
  have hinf25 : oneSidedComplexity concatFibInf 25 = 26 :=
    oneSidedComplexity_concatFibInf 25
  have hf9 := f9_subwordComplexity_25_le
  have hf10 : (concatFibWord 10).subwordComplexity 25 = 26 :=
    f10SubwordComplexity_eq (L := 25) (by decide) (by decide)
  exact ⟨by omega, hf9, hf10⟩

/-- Counterexample showing `concatFibWord 9` (length `55`) contains at most `1` palindromic subword
of odd length `L = 25`, whereas `concatFibWord 10` contains `2`. -/
theorem erratum_line129_f9_pal_count_25 :
    (((concatFibWord 9).subwordSet 25).filter List.Palindrome).card ≤ 1 ∧
    (((concatFibWord 10).subwordSet 25).filter List.Palindrome).card = 2 := by
  have hcheck :
      (((List.range (f9Word.length + 1 - 25)).map (fun i ↦ (f9Word.drop i).take 25)).filter
        (fun u ↦ decide (u.reverse = u))).all (fun u ↦ decide (u = (f9Word.drop 14).take 25)) =
          true := by
    decide
  refine ⟨?_, f10PalindromicCount_eq (L := 25) (by decide) (by decide)⟩
  rw [concatFibWord_nine_eq_f9Word]
  have hsub : (f9Word.subwordSet 25).filter List.Palindrome ⊆ {(f9Word.drop 14).take 25} := by
    intro u hu
    rw [Finset.mem_filter, List.mem_subwordSet_iff_exists_take_drop,
      List.Palindrome.iff_reverse_eq] at hu
    rcases hu with ⟨⟨i, hi, rfl⟩, hrev⟩
    have hmem : (f9Word.drop i).take 25 ∈
        ((List.range (f9Word.length + 1 - 25)).map (fun k ↦ (f9Word.drop k).take 25)).filter
          (fun v ↦ decide (v.reverse = v)) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        decide_eq_true hrev⟩
    rw [Finset.mem_singleton]
    exact of_decide_eq_true (List.all_eq_true.mp hcheck _ hmem)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Upper bound separating `f_9` (`|f_9| = 55`) from the `464`-subword dataset (`f_{10}`,
`|f_{10}| = 89`): `(subwordsUpTo (concatFibWord 9) 29).card < 464`. -/
theorem erratum_line129_f9_total_subwords_lt :
    (subwordsUpTo (concatFibWord 9) 29).card < 464 ∧
    (subwordsUpTo (concatFibWord 10) 29).card = 464 := by
  refine ⟨?_, f10TotalUniqueSubwords_eq⟩
  have hcard : (subwordsUpTo (concatFibWord 9) 29).card =
      ∑ L ∈ Finset.Icc 1 29, (concatFibWord 9).subwordComplexity L := by
    rw [subwordsUpTo_def, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun L _ ↦ (List.subwordComplexity_def L _).symm
    · intro L₁ _ L₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      have h1 := ((List.mem_subwordSet L₁ (concatFibWord 9) u).mp hu₁).2
      have h2 := ((List.mem_subwordSet L₂ (concatFibWord 9) u).mp hu₂).2
      omega
  have h29 : ∑ L ∈ Finset.Icc 1 29, (concatFibWord 9).subwordComplexity L =
      (∑ L ∈ Finset.Icc 1 25, (concatFibWord 9).subwordComplexity L) +
        (∑ L ∈ Finset.Icc 26 29, (concatFibWord 9).subwordComplexity L) := by
    have hunion : Finset.Icc 1 29 = Finset.Icc 1 25 ∪ Finset.Icc 26 29 := by decide
    have hdisj : _root_.Disjoint (Finset.Icc 1 25) (Finset.Icc 26 29) := by decide
    rw [hunion, Finset.sum_union hdisj]
  have h25 : ∑ L ∈ Finset.Icc 1 25, (concatFibWord 9).subwordComplexity L =
      (∑ L ∈ Finset.Icc 1 24, (concatFibWord 9).subwordComplexity L) +
        (concatFibWord 9).subwordComplexity 25 := by
    have hunion : Finset.Icc 1 25 = Finset.Icc 1 24 ∪ {25} := by decide
    have hdisj : _root_.Disjoint (Finset.Icc 1 24) {25} := by decide
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hle_L : ∀ L ∈ Finset.Icc 1 29, (concatFibWord 9).subwordComplexity L ≤ L + 1 := by
    intro L hL
    have hinf : (concatFibWord 9).subwordSet L ⊆ (concatFibWord 10).subwordSet L := by
      intro u hu
      rw [List.mem_subwordSet] at hu ⊢
      exact ⟨hu.1.trans ⟨[], concatFibWord 8, rfl⟩, hu.2⟩
    have hle := Finset.card_le_card hinf
    rw [← List.subwordComplexity_def, ← List.subwordComplexity_def] at hle
    rw [Finset.mem_Icc] at hL
    exact hle.trans (f10SubwordComplexity_eq hL.1 (by omega)).le
  have hs1 : ∑ L ∈ Finset.Icc 1 24, (concatFibWord 9).subwordComplexity L ≤
      ∑ L ∈ Finset.Icc 1 24, (L + 1) :=
    Finset.sum_le_sum fun L hL ↦ hle_L L (Finset.Icc_subset_Icc_right (by decide) hL)
  have hs2 : ∑ L ∈ Finset.Icc 26 29, (concatFibWord 9).subwordComplexity L ≤
      ∑ L ∈ Finset.Icc 26 29, (L + 1) :=
    Finset.sum_le_sum fun L hL ↦ hle_L L (Finset.Icc_subset_Icc_left (by decide) hL)
  have hc25 := f9_subwordComplexity_25_le
  have hsum_val1 : ∑ L ∈ Finset.Icc 1 24, (L + 1) = 324 := by decide
  have hsum_val2 : ∑ L ∈ Finset.Icc 26 29, (L + 1) = 114 := by decide
  omega

end Erratum2F10Length55

section Erratum3DroubayPirilloAndPrefixes

/-- Agreement of finite palindromic counts on `f_{10}` (`concatFibWord 10`) with
Droubay–Pirillo's theorem for every `1 ≤ L ≤ 30`: both equal
`oneSidedPalindromeComplexity concatFibInf L = if Odd L then 2 else 1` (and likewise for
`fibonacciWord`). -/
theorem erratum_lines223_229_no_droubay_pirillo_deviation {L : ℕ} (hL1 : 1 ≤ L) (hL30 : L ≤ 30) :
    (((concatFibWord 10).subwordSet L).filter List.Palindrome).card =
      oneSidedPalindromeComplexity concatFibInf L ∧
    oneSidedPalindromeComplexity concatFibInf L = (if Odd L then 2 else 1) ∧
    oneSidedPalindromeComplexity fibonacciWord L = (if Odd L then 2 else 1) :=
  ⟨(f10PalindromicCount_eq hL1 hL30).trans
      (oneSidedPalindromeComplexity_concatFibInf hL1).symm,
    oneSidedPalindromeComplexity_concatFibInf hL1,
    oneSidedPalindromeComplexity_fibonacciWord hL1⟩

/-- Disproof of palindromicity at lengths `8 = F_5` and `21 = F_7`: under both `concatFibInf`
(`f_0 = 0, f_1 = 1, f_n = f_{n-1} f_{n-2}`) and `fibonacciWord` (`0 ↦ 01, 1 ↦ 0`), the prefixes
of lengths `8` and `21` are not palindromes. -/
theorem erratum_lines223_229_not_palindrome_prefix_8_21 :
    ¬ (List.ofFn (fun i : Fin 8 ↦ concatFibInf i)).Palindrome ∧
    ¬ (List.ofFn (fun i : Fin 21 ↦ concatFibInf i)).Palindrome ∧
    ¬ (List.ofFn (fun i : Fin 8 ↦ fibonacciWord i)).Palindrome ∧
    ¬ (List.ofFn (fun i : Fin 21 ↦ fibonacciWord i)).Palindrome := by
  have hc8 : List.ofFn (fun i : Fin 8 ↦ concatFibInf i) = concatFibWord 5 := by
    have h := ofFn_concatFibInf_eq_concatFibWord 4
    have hfib : Nat.fib (4 + 2) = 8 := by decide
    exact hfib ▸ h
  have hc21 : List.ofFn (fun i : Fin 21 ↦ concatFibInf i) = concatFibWord 7 := by
    have h := ofFn_concatFibInf_eq_concatFibWord 6
    have hfib : Nat.fib (6 + 2) = 21 := by decide
    exact hfib ▸ h
  have hf8 : List.ofFn (fun i : Fin 8 ↦ fibonacciWord i) = fibonacciWordIter 4 := by
    have h := ofFn_fibonacciWord_eq_iter 4
    have hfib : Nat.fib (4 + 2) = 8 := by decide
    exact hfib ▸ h
  have hf21 : List.ofFn (fun i : Fin 21 ↦ fibonacciWord i) = fibonacciWordIter 6 := by
    have h := ofFn_fibonacciWord_eq_iter 6
    have hfib : Nat.fib (6 + 2) = 21 := by decide
    exact hfib ▸ h
  rw [hc8, hc21, hf8, hf21]
  decide

/-- Classification of the actual palindromic prefix lengths of `concatFibInf` (and `fibonacciWord`)
for `1 ≤ L ≤ 34`: precisely `{1, 3, 6, 11, 19, 32}`, i.e., `F_k - 2` (`k = 3, ..., 8`) rather than
`1, 3, 8, 21`. -/
theorem erratum_lines223_229_palindromic_prefixes_le_34 :
    (Finset.Icc 1 34).filter (fun L ↦ (List.ofFn (fun i : Fin L ↦ concatFibInf i)).Palindrome) =
      {1, 3, 6, 11, 19, 32} ∧
    (Finset.Icc 1 34).filter (fun L ↦ (List.ofFn (fun i : Fin L ↦ fibonacciWord i)).Palindrome) =
      {1, 3, 6, 11, 19, 32} := by
  have hc34 : ∀ (L : ℕ) (hL : L ≤ 34),
      List.ofFn (fun i : Fin L ↦ concatFibInf i) = (concatFibWord 8).take L := by
    intro L hL
    have hfib : Nat.fib (7 + 2) = 34 := by decide
    have hof : List.ofFn (fun i : Fin 34 ↦ concatFibInf i) = concatFibWord 8 :=
      hfib ▸ ofFn_concatFibInf_eq_concatFibWord 7
    rw [← hof]
    refine List.ext_getElem ?_ fun j hj _ ↦ ?_
    · simp [Nat.min_eq_left hL]
    · simp only [List.length_ofFn] at hj
      simp only [List.getElem_take, List.getElem_ofFn]
  have hf34 : ∀ (L : ℕ) (hL : L ≤ 34),
      List.ofFn (fun i : Fin L ↦ fibonacciWord i) = (fibonacciWordIter 7).take L := by
    intro L hL
    have hfib : Nat.fib (7 + 2) = 34 := by decide
    have hof : List.ofFn (fun i : Fin 34 ↦ fibonacciWord i) = fibonacciWordIter 7 :=
      hfib ▸ ofFn_fibonacciWord_eq_iter 7
    rw [← hof]
    refine List.ext_getElem ?_ fun j hj _ ↦ ?_
    · simp [Nat.min_eq_left hL]
    · simp only [List.length_ofFn] at hj
      simp only [List.getElem_take, List.getElem_ofFn]
  have heq1 :
      (Finset.Icc 1 34).filter (fun L ↦ (List.ofFn (fun i : Fin L ↦ concatFibInf i)).Palindrome) =
        (Finset.Icc 1 34).filter (fun L ↦ ((concatFibWord 8).take L).Palindrome) := by
    refine Finset.filter_congr fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    rw [hc34 L hL.2]
  have heq2 :
      (Finset.Icc 1 34).filter (fun L ↦ (List.ofFn (fun i : Fin L ↦ fibonacciWord i)).Palindrome) =
        (Finset.Icc 1 34).filter (fun L ↦ ((fibonacciWordIter 7).take L).Palindrome) := by
    refine Finset.filter_congr fun L hL ↦ ?_
    rw [Finset.mem_Icc] at hL
    rw [hf34 L hL.2]
  rw [heq1, heq2]
  decide

end Erratum3DroubayPirilloAndPrefixes

end Papers.arxiv_2507_19351
