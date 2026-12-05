module

/- Source paper attribution (adapted work):
Duaa Abdullah, Jasem Hamoud, "Dynamic and Programmatic Analysis of Fibonacci Word Density",
arXiv:2504.04087 (2025-04-09), https://arxiv.org/abs/2504.04087.
Copyright © 2025 Duaa Abdullah and Jasem Hamoud.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Words.FibonacciDensity
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.SpecificLimits.Fibonacci
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Fibonacci Word Recurrence, Factor Avoidance, and Palindrome Density

This module formalizes the Fibonacci word definitions, prefix/factor avoidance, finite-prefix
counts, asymptotic factor and palindrome densities, and Catalan-indexed recurrence results of
Sections 1, 3, 3.1, 3.2, and 4 of Duaa Abdullah and Jasem Hamoud, *Dynamic and Programmatic
Analysis of Fibonacci Word Density* (`arXiv:2504.04087`).

## Main declarations

* `Papers.arxiv_2504_04087.boolToBit`, `Papers.arxiv_2504_04087.paperFibWord1`,
  `Papers.arxiv_2504_04087.paperFibWord1_eq_fibonacciWordIter`,
  `Papers.arxiv_2504_04087.length_paperFibWord1`,
  `Papers.arxiv_2504_04087.count_zero_paperFibWord1`,
  `Papers.arxiv_2504_04087.count_one_paperFibWord1`: equivalence between `Bool` and `Fin 2`,
  the concatenation recurrence `f_1 = [1]`, `f_2 = [0]`, `f_{n+2} = f_{n+1} ++ f_n`, its exact
  bridge to `List.fibonacciWordIter`, and exact `Nat.fib` formulas for length and letter counts.
* `Papers.arxiv_2504_04087.paperFibWord1_seven_ne_source_typo`,
  `Papers.arxiv_2504_04087.introFibWord0`,
  `Papers.arxiv_2504_04087.introFibWord0_two_ne_source_claim`: formalization of the initial-term
  discrepancies in Sections 1 and 3.
* `Papers.arxiv_2504_04087.paperFibInf`,
  `Papers.arxiv_2504_04087.infPrefix_fib_add_two_paperFibInf`,
  `Papers.arxiv_2504_04087.paperFibInf_not_eventually_periodic`,
  `Papers.arxiv_2504_04087.paperFibInf_no_fourth_power`: infinite Fibonacci word over `Fin 2`,
  prefix agreement with `paperFibWord1 (n + 2)`, non-eventual-periodicity, and
  fourth-power-freeness.
* `Papers.arxiv_2504_04087.paperFibWord1_catalan_recurrence`,
  `Papers.arxiv_2504_04087.tendsto_length_paperFibWord1_catalan_ratio`,
  `Papers.arxiv_2504_04087.not_tendsto_length_paperFibWord1_catalan_ratio_one`: Catalan-indexed
  concatenation recurrence on `paperFibWord1` for `n ≥ 3` and length-ratio limit `φ ≠ 1`.
* `Papers.arxiv_2504_04087.not_isFactorOfInf_101010_paperFibInf`,
  `Papers.arxiv_2504_04087.tendsto_paperFibInf_density_zero`,
  `Papers.arxiv_2504_04087.tendsto_paperFibInf_density_one`,
  `Papers.arxiv_2504_04087.density_zero_paperFibWord1_tendsto`: refutation of `"101010"` and equal
  `1/2` densities, exact limiting letter densities `1 / φ = φ - 1` and `1 - 1 / φ`, and finite-word
  zero-letter density limit `φ - 1`.
* `Papers.arxiv_2504_04087.not_palindrome_table_nonpalindromes`,
  `Papers.arxiv_2504_04087.not_isFactorOfInf_nonoccurring_palindromes_paperFibInf`,
  `Papers.arxiv_2504_04087.repaired_thm6_2_prefix_13`,
  `Papers.arxiv_2504_04087.repaired_thm6_2_prefix_21`,
  `Papers.arxiv_2504_04087.repaired_thm6_2_palindrome_densities`,
  `Papers.arxiv_2504_04087.tendsto_paperFibInf_palindrome_density_zero`: literal disproofs of the
  table and proof claims on binary palindromes of lengths `2, 3, 4`, exact finite-prefix counts at
  lengths `13` and `21`, exact asymptotic densities of all length-`2, 3, 4` binary palindromes, and
  asymptotic vanishing as palindrome length tends to infinity.
* `Papers.arxiv_2504_04087.wordOccCount_101_paperFibInf_1000`,
  `Papers.arxiv_2504_04087.pythonFibInf`,
  `Papers.arxiv_2504_04087.wordOccCount_101_pythonFibInf_1000`,
  `tendsto_paperFibInf_density_101`: exact `"101"` counts in the first `1000`
  letters under both `paperFibInf` (`145`, `146`) and the swapped `F(1)=1, F(2)=10` convention
  `pythonFibInf` (`381`, `382`), refuting `89`, together with the asymptotic density `1 / φ ^ 4`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2504.04087`), Sections 1, 3, 3.1, 3.2, and 4:
* Section 1 (lines 80–85) — `introFibWord0`, `introFibWord0_two_ne_source_claim`.
* Section 3 & Proposition 3.1 (lines 255–265) — `boolToBit`, `paperFibWord1`,
  `paperFibWord1_add_two`, `paperFibWord1_eq_fibonacciWordIter`, `length_paperFibWord1`,
  `count_zero_paperFibWord1`, `count_one_paperFibWord1`, `paperFibWord1_seven_ne_source_typo`,
  `paperFibInf`, `infPrefix_fib_add_two_paperFibInf`, `paperFibInf_not_eventually_periodic`,
  `paperFibInf_no_fourth_power`.
* Section 3, Example 3 & Theorem 3.7 (lines 270–276, 378–382) —
  `not_isFactorOfInf_10101_paperFibInf`, `not_isFactorOfInf_101010_paperFibInf`,
  `tendsto_paperFibInf_density_zero`, `tendsto_paperFibInf_density_one`,
  `not_tendsto_paperFibInf_density_zero_half`, `not_tendsto_paperFibInf_density_one_half`,
  `density_zero_paperFibWord1_tendsto`.
* Section 3, Theorem 3.2 & Table 1 (lines 277–310) — `not_palindrome_table_nonpalindromes`,
  `not_isFactorOfInf_nonoccurring_palindromes_paperFibInf`,
  `wordOccCountSeq_nonoccurring_palindromes_eq_zero`,
  `wordOccCountList_nonoccurring_palindromes_eq_zero`, `irrational_inv_goldenRatio_pow`,
  `inv_goldenRatio_cubed_ne_half`, `inv_goldenRatio_sq_not_mem_thirteenth`,
  `inv_goldenRatio_pow_four_not_mem_thirteenth`, `inv_goldenRatio_cubed_not_mem_twentyone`,
  `palindrome_fin2_length_two_three_four`, `repaired_thm6_2_prefix_13`,
  `repaired_thm6_2_prefix_21`, `repaired_thm6_2_palindrome_densities`,
  `tendsto_paperFibInf_palindrome_density_zero`.
* Section 3.1 (Proposition 3.3) & Section 3.2 (lines 316–329, 526–569) —
  `wordOccCount_101_paperFibInf_1000`, `wordOccCount_101_paperFibInf_1000_ne_89`,
  `pythonFibInf`, `pythonFibWord`, `infPrefix_fib_add_two_pythonFibInf`,
  `wordOccCount_101_pythonFibInf_1000`, `wordOccCount_101_pythonFibInf_1000_ne_89`,
  `tendsto_paperFibInf_density_101`, `inv_goldenRatio_pow_four_ne_0089`,
  `not_tendsto_paperFibInf_density_101_0089`.
* Section 4, Proposition 4.1 & Theorem 4.2 (lines 611–617, 670–675) —
  `paperFibWord1_catalan_recurrence`, `tendsto_length_paperFibWord1_catalan_ratio`,
  `not_tendsto_length_paperFibWord1_catalan_ratio_one`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04087

section PaperFibonacciWord

/-- Equivalence between `Bool` and `Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToBit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Definitional unfolding of `boolToBit`. -/
lemma boolToBit_def (b : Bool) : boolToBit b = if b then 1 else 0 :=
  rfl

/-- Definitional unfolding of `boolToBit.symm`. -/
lemma boolToBit_symm_def (x : Fin 2) : boolToBit.symm x = decide (x = 1) :=
  rfl

@[simp, grind =] lemma boolToBit_false : boolToBit false = 0 := rfl
@[simp, grind =] lemma boolToBit_true : boolToBit true = 1 := rfl
@[simp, grind =] lemma boolToBit_symm_zero : boolToBit.symm 0 = false := rfl
@[simp, grind =] lemma boolToBit_symm_one : boolToBit.symm 1 = true := rfl
@[simp, grind =] lemma boolToBit_eq_zero_iff {b : Bool} : boolToBit b = 0 ↔ b = false := by
  cases b <;> simp
@[simp, grind =] lemma boolToBit_eq_one_iff {b : Bool} : boolToBit b = 1 ↔ b = true := by
  cases b <;> simp

/-- Finite Fibonacci words `f_n` over `Fin 2`: `f_0 = []`, `f_1 = [1]`, `f_2 = [0]`, and
`f_{n+3} = f_{n+2} ++ f_{n+1}`. -/
def paperFibWord1 : ℕ → List (Fin 2)
  | 0 => []
  | 1 => [1]
  | 2 => [0]
  | n + 3 => paperFibWord1 (n + 2) ++ paperFibWord1 (n + 1)

/-- Definitional unfolding of `paperFibWord1`. -/
lemma paperFibWord1_def (n : ℕ) :
    paperFibWord1 n = match n with
      | 0 => []
      | 1 => [1]
      | 2 => [0]
      | m + 3 => paperFibWord1 (m + 2) ++ paperFibWord1 (m + 1) := by
  rcases n with _ | _ | _ | m <;> rfl

@[simp, grind =] lemma paperFibWord1_zero : paperFibWord1 0 = [] := rfl
@[simp, grind =] lemma paperFibWord1_one : paperFibWord1 1 = [1] := rfl
@[simp, grind =] lemma paperFibWord1_two : paperFibWord1 2 = [0] := rfl
@[simp, grind =] lemma paperFibWord1_three : paperFibWord1 3 = [0, 1] := rfl
@[simp, grind =] lemma paperFibWord1_four : paperFibWord1 4 = [0, 1, 0] := rfl
@[simp, grind =] lemma paperFibWord1_five : paperFibWord1 5 = [0, 1, 0, 0, 1] := rfl
@[simp, grind =] lemma paperFibWord1_six : paperFibWord1 6 = [0, 1, 0, 0, 1, 0, 1, 0] := rfl

/-- Concatenation recurrence `paperFibWord1 (n + 2) = paperFibWord1 (n + 1) ++ paperFibWord1 n`
for all `1 ≤ n`. -/
theorem paperFibWord1_add_two (n : ℕ) (hn : 1 ≤ n) :
    paperFibWord1 (n + 2) = paperFibWord1 (n + 1) ++ paperFibWord1 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]
  rfl

/-- Bridge theorem identifying `paperFibWord1 (n + 2)` with `(List.fibonacciWordIter n).map
boolToBit`. -/
theorem paperFibWord1_eq_fibonacciWordIter (n : ℕ) :
    paperFibWord1 (n + 2) = (List.fibonacciWordIter n).map boolToBit := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, paperFibWord1_add_two (k + 2) (by omega), ih1, ih0,
      List.fibonacciWordIter_add_two, List.map_append]

/-- For `1 ≤ n`, the length of `paperFibWord1 n` equals `Nat.fib n`. -/
theorem length_paperFibWord1 (n : ℕ) (hn : 1 ≤ n) : (paperFibWord1 n).length = Nat.fib n := by
  rcases n with _ | _ | k
  · omega
  · rfl
  · rw [paperFibWord1_eq_fibonacciWordIter, List.length_map, List.length_fibonacciWordIter]

/-- For `2 ≤ n`, the number of `0` letters in `paperFibWord1 n` equals `Nat.fib (n - 1)`. -/
theorem count_zero_paperFibWord1 (n : ℕ) (hn : 2 ≤ n) :
    (paperFibWord1 n).count 0 = Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k, paperFibWord1_eq_fibonacciWordIter, ← boolToBit_false]
  have hcnt := List.count_map_of_injective (List.fibonacciWordIter k) (⇑boolToBit)
    boolToBit.injective false
  simpa [List.count_false_fibonacciWordIter] using hcnt

/-- For `2 ≤ n`, the number of `1` letters in `paperFibWord1 n` equals `Nat.fib (n - 2)`. -/
theorem count_one_paperFibWord1 (n : ℕ) (hn : 2 ≤ n) :
    (paperFibWord1 n).count 1 = Nat.fib (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k, paperFibWord1_eq_fibonacciWordIter, ← boolToBit_true]
  have hcnt := List.count_map_of_injective (List.fibonacciWordIter k) (⇑boolToBit)
    boolToBit.injective true
  simpa [List.count_true_fibonacciWordIter] using hcnt

/-- Exact value of `paperFibWord1 7` (length `13`), refuting the length-`14` string
`01001011001001` printed in Section 3. -/
theorem paperFibWord1_seven_ne_source_typo :
    paperFibWord1 7 = [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] ∧
      (paperFibWord1 7).length = 13 ∧
      paperFibWord1 7 ≠ ([0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1] : List (Fin 2)) ∧
      ([0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1] : List (Fin 2)).length = 14 :=
  ⟨rfl, rfl, by decide, rfl⟩

/-- Concatenation recurrence with initial values `F(0) = [0]`, `F(1) = [1]`,
`F(n + 2) = F(n + 1) ++ F(n)`. -/
def introFibWord0 : ℕ → List (Fin 2)
  | 0 => [0]
  | 1 => [1]
  | n + 2 => introFibWord0 (n + 1) ++ introFibWord0 n

/-- Definitional unfolding of `introFibWord0`. -/
lemma introFibWord0_def (n : ℕ) :
    introFibWord0 n = match n with
      | 0 => [0]
      | 1 => [1]
      | m + 2 => introFibWord0 (m + 1) ++ introFibWord0 m := by
  rcases n with _ | _ | m <;> rfl

@[simp, grind =] lemma introFibWord0_zero : introFibWord0 0 = [0] := rfl
@[simp, grind =] lemma introFibWord0_one : introFibWord0 1 = [1] := rfl
@[simp, grind =] lemma introFibWord0_add_two (n : ℕ) :
    introFibWord0 (n + 2) = introFibWord0 (n + 1) ++ introFibWord0 n := rfl

/-- Under `F(0) = [0]`, `F(1) = [1]`, `F(n + 2) = F(n + 1) ++ F(n)`, the second term is `[1, 0]`,
refuting `F(2) = 01` in Section 1. -/
theorem introFibWord0_two_ne_source_claim :
    introFibWord0 2 = [1, 0] ∧ introFibWord0 2 ≠ ([0, 1] : List (Fin 2)) :=
  ⟨rfl, by decide⟩

/-- The infinite Fibonacci word over `Fin 2`, obtained by transporting `List.fibonacciWord` along
`boolToBit`. -/
def paperFibInf (k : ℕ) : Fin 2 := boolToBit (List.fibonacciWord k)

/-- Definitional unfolding of `paperFibInf`. -/
lemma paperFibInf_def : paperFibInf = fun k ↦ boolToBit (List.fibonacciWord k) := rfl
@[simp, grind =] lemma paperFibInf_apply (k : ℕ) :
    paperFibInf k = boolToBit (List.fibonacciWord k) := rfl
/-- Function-composition form of `paperFibInf`. -/
lemma paperFibInf_eq_comp : paperFibInf = boolToBit ∘ List.fibonacciWord := rfl

/-- Prefix agreement: the length-`Nat.fib (n + 2)` prefix of `paperFibInf` equals
`paperFibWord1 (n + 2)`. -/
theorem infPrefix_fib_add_two_paperFibInf (n : ℕ) :
    List.infPrefix paperFibInf (Nat.fib (n + 2)) = paperFibWord1 (n + 2) := by
  rw [paperFibInf_eq_comp, List.infPrefix_comp, List.infPrefix_eq_ofFn,
    List.ofFn_fibonacciWord_eq_iter, paperFibWord1_eq_fibonacciWordIter]

/-- Factor membership in `paperFibInf` reduces to factor membership in `List.fibonacciWord`. -/
theorem isFactorOfInf_paperFibInf_iff {u : List (Fin 2)} :
    List.IsFactorOfInf u paperFibInf ↔
      List.IsFactorOfInf (u.map boolToBit.symm) List.fibonacciWord := by
  have hu : (u.map boolToBit.symm).map boolToBit = u := by
    simp [List.map_map, Function.comp_def]
  nth_rw 1 [← hu]
  rw [paperFibInf_eq_comp, List.isFactorOfInf_map_comp_iff boolToBit.injective]

/-- Prefix of `paperFibInf` equals the `boolToBit`-image of the corresponding prefix of
`List.fibonacciWord`. -/
lemma infPrefix_paperFibInf_eq_map (N : ℕ) :
    List.infPrefix paperFibInf N = (List.infPrefix List.fibonacciWord N).map boolToBit := by
  rw [paperFibInf_eq_comp, List.infPrefix_comp]

/-- Contiguous list occurrence counts commute with injective `boolToBit` mapping. -/
lemma wordOccCountList_map_boolToBit_symm (u : List (Fin 2)) (B : List Bool) :
    SymbolicDynamics.FullShift.wordOccCountList u (B.map boolToBit) =
      SymbolicDynamics.FullShift.wordOccCountList (u.map boolToBit.symm) B := by
  rw [← List.listOccCount_eq_wordOccCountList, ← List.listOccCount_eq_wordOccCountList]
  by_cases hu : u = []
  · subst hu
    simp
  · have hu' : u.map boolToBit.symm ≠ [] := by simpa using hu
    have hpre : ∀ (b : Bool) (bs : List Bool),
        u.isPrefixOf (boolToBit b :: bs.map boolToBit) =
          (u.map boolToBit.symm).isPrefixOf (b :: bs) := fun b bs ↦ by
      rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t.map boolToBit.symm, ?_⟩
        have hmap := congrArg (List.map boolToBit.symm) ht
        simpa [List.map_append, List.map_map, Function.comp_def] using hmap
      · rintro ⟨t, ht⟩
        refine ⟨t.map boolToBit, ?_⟩
        have hmap := congrArg (List.map boolToBit) ht
        simpa [List.map_append, List.map_map, Function.comp_def] using hmap
    induction B with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons, List.listOccCount_cons_of_ne_nil hu, List.listOccCount_cons_of_ne_nil hu',
        ih, hpre b bs]

private lemma wordOccCountSeq_comp_boolToBit (w : ℕ → Bool) (u : List (Fin 2)) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u (boolToBit ∘ w) N =
      SymbolicDynamics.FullShift.wordOccCountSeq (u.map boolToBit.symm) w N := by
  by_cases hu : u = []
  · subst hu
    simp
  · have hu' : u.map boolToBit.symm ≠ [] := by simpa using hu
    rw [List.wordOccCountSeq_eq_wordOccCountList_infPrefix u hu,
      List.wordOccCountSeq_eq_wordOccCountList_infPrefix _ hu',
      List.length_map, List.infPrefix_comp, wordOccCountList_map_boolToBit_symm]

/-- Occurrence counts along `paperFibInf` match those along `List.fibonacciWord` under
`boolToBit.symm`. -/
lemma wordOccCountSeq_paperFibInf_eq (u : List (Fin 2)) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u paperFibInf N =
      SymbolicDynamics.FullShift.wordOccCountSeq (u.map boolToBit.symm) List.fibonacciWord N := by
  rw [paperFibInf_eq_comp]
  exact wordOccCountSeq_comp_boolToBit List.fibonacciWord u N

/-- The infinite Fibonacci word `paperFibInf` is not eventually periodic. -/
theorem paperFibInf_not_eventually_periodic (p : ℕ) (hp : 0 < p) (N₀ : ℕ) :
    ¬ ∀ k ≥ N₀, paperFibInf (k + p) = paperFibInf k := by
  intro hper
  apply List.fibonacciWord_not_eventually_periodic p hp N₀
  intro k hk
  exact boolToBit.injective (hper k hk)

/-- The infinite Fibonacci word `paperFibInf` is fourth-power-free. -/
theorem paperFibInf_no_fourth_power {v : List (Fin 2)} (hv : v ≠ []) :
    ¬ List.IsFactorOfInf (v ++ v ++ v ++ v) paperFibInf := by
  rw [isFactorOfInf_paperFibInf_iff]
  simpa only [List.map_append] using
    List.fibonacciWord_no_fourth_power (v := v.map boolToBit.symm) (by simpa using hv)

end PaperFibonacciWord

section CatalanRecurrence

private lemma catalan_mono : Monotone catalan := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hrec := Nat.add_two_mul_catalan_succ m
  have hle : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by
    rw [hrec]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma five_le_catalan_of_three_le {n : ℕ} (hn : 3 ≤ n) : 5 ≤ catalan n :=
  catalan_three.symm.trans_le (catalan_mono hn)

private lemma le_catalan (n : ℕ) : n ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hpos : 0 < catalan (m + 1) := Nat.lt_of_lt_of_le (Nat.succ_pos m) ih
      have hrec := Nat.add_two_mul_catalan_succ (m + 1)
      have hlt : (m + 3) * catalan (m + 1) < (m + 3) * catalan (m + 2) := by
        rw [show m + 3 = (m + 1) + 2 by omega, hrec]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have hcat_lt : catalan (m + 1) < catalan (m + 2) := Nat.lt_of_mul_lt_mul_left hlt
      rw [show m + 1 + 1 = m + 2 by omega]
      omega

private lemma tendsto_catalan_atTop : Filter.Tendsto catalan Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono le_catalan Filter.tendsto_id

/-- Catalan-indexed Fibonacci word concatenation recurrence: for `3 ≤ n`,
`paperFibWord1 (catalan n) = paperFibWord1 (catalan n - 1) ++ paperFibWord1 (catalan n - 2)`. -/
theorem paperFibWord1_catalan_recurrence {n : ℕ} (hn : 3 ≤ n) :
    paperFibWord1 (catalan n) = paperFibWord1 (catalan n - 1) ++ paperFibWord1 (catalan n - 2) := by
  have h5 : 5 ≤ catalan n := five_le_catalan_of_three_le hn
  have hsplit : catalan n = (catalan n - 2) + 2 := by omega
  have hprev : catalan n - 1 = (catalan n - 2) + 1 := by omega
  nth_rw 1 [hsplit]
  rw [paperFibWord1_add_two (catalan n - 2) (by omega), hprev]

/-- The Catalan-indexed word-length ratio
`(paperFibWord1 (catalan n + 1)).length / (paperFibWord1 (catalan n)).length` converges to
`Real.goldenRatio`. -/
theorem tendsto_length_paperFibWord1_catalan_ratio :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((paperFibWord1 (catalan n + 1)).length : ℝ) / (paperFibWord1 (catalan n)).length)
      Filter.atTop (nhds Real.goldenRatio) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (catalan n + 1) : ℝ) / Nat.fib (catalan n))
      Filter.atTop (nhds Real.goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop.comp tendsto_catalan_atTop
  refine hlim.congr fun n ↦ ?_
  have h1 : 1 ≤ catalan n := catalan_zero.symm.trans_le (catalan_mono (Nat.zero_le n))
  rw [length_paperFibWord1 (catalan n + 1) (by omega), length_paperFibWord1 (catalan n) h1]

/-- The Catalan-indexed word-length ratio does not converge to `1` since `1 < Real.goldenRatio`. -/
theorem not_tendsto_length_paperFibWord1_catalan_ratio_one :
    ¬ Filter.Tendsto
        (fun n : ℕ ↦
          ((paperFibWord1 (catalan n + 1)).length : ℝ) / (paperFibWord1 (catalan n)).length)
        Filter.atTop (nhds 1) := by
  intro h
  have heq : Real.goldenRatio = 1 :=
    tendsto_nhds_unique tendsto_length_paperFibWord1_catalan_ratio h
  linarith [Real.one_lt_goldenRatio]

end CatalanRecurrence

section ExampleAndPalindromeDensities

/-- `[1, 0, 1, 0, 1]` (`10101`) is not a factor of `paperFibInf`. -/
theorem not_isFactorOfInf_10101_paperFibInf :
    ¬ List.IsFactorOfInf ([1, 0, 1, 0, 1] : List (Fin 2)) paperFibInf := by
  rw [isFactorOfInf_paperFibInf_iff]
  exact List.not_isFactorOfInf_10101_fibonacciWord

/-- `[1, 0, 1, 0, 1, 0]` (`101010`) is not a factor of `paperFibInf`. -/
theorem not_isFactorOfInf_101010_paperFibInf :
    ¬ List.IsFactorOfInf ([1, 0, 1, 0, 1, 0] : List (Fin 2)) paperFibInf := by
  rw [isFactorOfInf_paperFibInf_iff]
  exact List.not_isFactorOfInf_101010_fibonacciWord

private lemma one_div_goldenRatio_eq_sub_one : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
  rw [one_div, Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- The asymptotic density of `[0]` in `paperFibInf` equals `1 / Real.goldenRatio`. -/
theorem tendsto_paperFibInf_density_zero :
    Filter.Tendsto
      (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
  rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [0] N]
  have hmap : ([0] : List (Fin 2)).map boolToBit.symm = [false] := rfl
  rw [hmap]
  exact List.tendsto_wordOccCountSeq_fibonacciWord_false

/-- Equivalent form of `tendsto_paperFibInf_density_zero` with limit `Real.goldenRatio - 1`. -/
theorem tendsto_paperFibInf_density_zero_sub_one :
    Filter.Tendsto
      (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (Real.goldenRatio - 1)) := by
  simpa only [one_div_goldenRatio_eq_sub_one] using tendsto_paperFibInf_density_zero

/-- The asymptotic density of `[1]` in `paperFibInf` equals `1 - 1 / Real.goldenRatio`. -/
theorem tendsto_paperFibInf_density_one :
    Filter.Tendsto
      (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - 1 / Real.goldenRatio)) := by
  rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [1] N]
  have hmap : ([1] : List (Fin 2)).map boolToBit.symm = [true] := rfl
  rw [hmap]
  exact List.tendsto_wordOccCountSeq_fibonacciWord_true

/-- Along `paperFibWord1 n`, the density of `0` letters `(paperFibWord1 n).count 0 /
(paperFibWord1 n).length` converges to `Real.goldenRatio - 1`. -/
theorem density_zero_paperFibWord1_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ ((paperFibWord1 n).count 0 : ℝ) / ((paperFibWord1 n).length : ℝ))
      Filter.atTop (nhds (Real.goldenRatio - 1)) := by
  have heq : -Real.goldenConj = Real.goldenRatio - 1 := by
    linarith [Real.goldenRatio_add_goldenConj]
  have hfib : Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n - 1) : ℝ) / Nat.fib n)
      Filter.atTop (nhds (Real.goldenRatio - 1)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, ← heq]
    simpa only [Nat.add_sub_cancel] using tendsto_fib_div_fib_succ_atTop
  refine hfib.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [count_zero_paperFibWord1 n hn, length_paperFibWord1 n (by omega)]

/-- For every `1 ≤ k`, `Real.goldenRatio ^ k` is an integer linear combination
`Nat.fib k * φ + Nat.fib (k - 1)`. -/
private lemma goldenRatio_pow_eq_fib {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ k = (Nat.fib k : ℝ) * Real.goldenRatio + (Nat.fib (k - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 1 m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ', ih]
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hfib : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    push_cast [hfib]
    linear_combination (Nat.fib (m + 1) : ℝ) * hsq

/-- For every `1 ≤ k`, `1 / Real.goldenRatio ^ k` is irrational. -/
theorem irrational_inv_goldenRatio_pow {k : ℕ} (hk : 1 ≤ k) :
    Irrational (1 / Real.goldenRatio ^ k) := by
  have hfib_pos : Nat.fib k ≠ 0 := (Nat.fib_pos.mpr hk).ne'
  have hpow : Irrational (Real.goldenRatio ^ k) := by
    rw [goldenRatio_pow_eq_fib hk]
    exact (Real.goldenRatio_irrational.natCast_mul hfib_pos).add_natCast (Nat.fib (k - 1))
  simpa only [one_div] using hpow.inv

private lemma one_div_goldenRatio_ne_half : 1 / Real.goldenRatio ≠ (1 / 2 : ℝ) := by
  simpa using (irrational_inv_goldenRatio_pow (k := 1) (by omega)).ne_rat (1 / 2)

private lemma one_sub_inv_goldenRatio_ne_half : 1 - 1 / Real.goldenRatio ≠ (1 / 2 : ℝ) := by
  have hirr : Irrational ((1 : ℕ) - 1 / Real.goldenRatio ^ 1) :=
    (irrational_inv_goldenRatio_pow (k := 1) (by omega)).natCast_sub 1
  simpa [Nat.cast_one, pow_one] using hirr.ne_rat (1 / 2)

/-- The asymptotic density of `[0]` in `paperFibInf` does not equal `1 / 2`. -/
theorem not_tendsto_paperFibInf_density_zero_half :
    ¬ Filter.Tendsto
        (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [0] paperFibInf N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
  intro h
  exact one_div_goldenRatio_ne_half (tendsto_nhds_unique tendsto_paperFibInf_density_zero h)

/-- The asymptotic density of `[1]` in `paperFibInf` does not equal `1 / 2`. -/
theorem not_tendsto_paperFibInf_density_one_half :
    ¬ Filter.Tendsto
        (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [1] paperFibInf N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
  intro h
  exact one_sub_inv_goldenRatio_ne_half (tendsto_nhds_unique tendsto_paperFibInf_density_one h)

/-- None of the eight non-palindromic words `01`, `10`, `001`, `100`, `0001`, `0101`, `1010`,
`1100` listed in the proof of the palindrome density theorem are palindromes. -/
theorem not_palindrome_table_nonpalindromes :
    ¬ ([0, 1] : List (Fin 2)).Palindrome ∧
      ¬ ([1, 0] : List (Fin 2)).Palindrome ∧
      ¬ ([0, 0, 1] : List (Fin 2)).Palindrome ∧
      ¬ ([1, 0, 0] : List (Fin 2)).Palindrome ∧
      ¬ ([0, 0, 0, 1] : List (Fin 2)).Palindrome ∧
      ¬ ([0, 1, 0, 1] : List (Fin 2)).Palindrome ∧
      ¬ ([1, 0, 1, 0] : List (Fin 2)).Palindrome ∧
      ¬ ([1, 1, 0, 0] : List (Fin 2)).Palindrome := by
  decide

/-- None of the six forbidden palindromes `11`, `000`, `111`, `0000`, `0110`, `1111` are factors of
`paperFibInf`. -/
theorem not_isFactorOfInf_nonoccurring_palindromes_paperFibInf :
    ¬ List.IsFactorOfInf ([1, 1] : List (Fin 2)) paperFibInf ∧
      ¬ List.IsFactorOfInf ([0, 0, 0] : List (Fin 2)) paperFibInf ∧
      ¬ List.IsFactorOfInf ([1, 1, 1] : List (Fin 2)) paperFibInf ∧
      ¬ List.IsFactorOfInf ([0, 0, 0, 0] : List (Fin 2)) paperFibInf ∧
      ¬ List.IsFactorOfInf ([0, 1, 1, 0] : List (Fin 2)) paperFibInf ∧
      ¬ List.IsFactorOfInf ([1, 1, 1, 1] : List (Fin 2)) paperFibInf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_11_fibonacciWord
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_000_fibonacciWord
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_111_fibonacciWord
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_0000_fibonacciWord
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_0110_fibonacciWord
  · rw [isFactorOfInf_paperFibInf_iff]; exact List.not_isFactorOfInf_1111_fibonacciWord

/-- If `u` is not a factor of `paperFibInf`, its sequence occurrence count vanishes everywhere. -/
theorem wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf {u : List (Fin 2)}
    (hu : ¬ List.IsFactorOfInf u paperFibInf) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u paperFibInf N = 0 := by
  rw [wordOccCountSeq_paperFibInf_eq]
  rw [isFactorOfInf_paperFibInf_iff] at hu
  exact List.wordOccCountSeq_fibonacciWord_eq_zero_of_not_isFactorOfInf hu N

/-- If `u` is not a factor of `paperFibInf`, its contiguous list occurrence count in every finite
prefix `List.infPrefix paperFibInf N` vanishes. -/
theorem wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf {u : List (Fin 2)}
    (hu : ¬ List.IsFactorOfInf u paperFibInf) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountList u (List.infPrefix paperFibInf N) = 0 := by
  have hu_ne : u ≠ [] := by
    rintro rfl
    exact hu (List.isFactorOfInf_nil paperFibInf)
  by_cases hlt : N < u.length
  · exact SymbolicDynamics.FullShift.wordOccCountList_eq_zero_of_lt (by simpa using hlt)
  · have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
    have hN : N = (N + 1 - u.length) + u.length - 1 := by omega
    rw [hN, ← List.wordOccCountSeq_eq_wordOccCountList_infPrefix u hu_ne paperFibInf]
    exact wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf hu (N + 1 - u.length)

/-- All six non-occurring binary palindromes have zero sequence occurrence count in every prefix of
`paperFibInf`, refuting positive counts `1` at lengths `13` and `21`. -/
theorem wordOccCountSeq_nonoccurring_palindromes_eq_zero (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq [1, 1] paperFibInf N = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [0, 0, 0] paperFibInf N = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 1, 1] paperFibInf N = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [0, 0, 0, 0] paperFibInf N = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [0, 1, 1, 0] paperFibInf N = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 1, 1, 1] paperFibInf N = 0 := by
  have h := not_isFactorOfInf_nonoccurring_palindromes_paperFibInf
  exact ⟨wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.1 N,
    wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.1 N,
    wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.1 N,
    wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.1 N,
    wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.2.1 N,
    wordOccCountSeq_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.2.2 N⟩

/-- All six non-occurring binary palindromes have zero list occurrence count in every prefix
`List.infPrefix paperFibInf N` (including `N = 13` and `N = 21`). -/
theorem wordOccCountList_nonoccurring_palindromes_eq_zero (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountList [1, 1] (List.infPrefix paperFibInf N) = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountList [0, 0, 0] (List.infPrefix paperFibInf N) = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 1, 1] (List.infPrefix paperFibInf N) = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountList [0, 0, 0, 0]
        (List.infPrefix paperFibInf N) = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountList [0, 1, 1, 0]
        (List.infPrefix paperFibInf N) = 0 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 1, 1, 1]
        (List.infPrefix paperFibInf N) = 0 := by
  have h := not_isFactorOfInf_nonoccurring_palindromes_paperFibInf
  exact ⟨wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.1 N,
    wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.1 N,
    wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.1 N,
    wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.1 N,
    wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.2.1 N,
    wordOccCountList_infPrefix_paperFibInf_eq_zero_of_not_isFactorOfInf h.2.2.2.2.2 N⟩

/-- `1 / Real.goldenRatio ^ 3 ≠ 1 / 2`. -/
theorem inv_goldenRatio_cubed_ne_half : 1 / Real.goldenRatio ^ 3 ≠ (1 / 2 : ℝ) := by
  simpa using (irrational_inv_goldenRatio_pow (k := 3) (by omega)).ne_rat (1 / 2)

/-- `1 / Real.goldenRatio ^ 2 ∉ ({1 / 13, 2 / 13} : Set ℝ)`. -/
theorem inv_goldenRatio_sq_not_mem_thirteenth :
    1 / Real.goldenRatio ^ 2 ∉ ({1 / 13, 2 / 13} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hirr := irrational_inv_goldenRatio_pow (k := 2) (by omega)
  exact ⟨by simpa using hirr.ne_rat (1 / 13), by simpa using hirr.ne_rat (2 / 13)⟩

/-- `1 / Real.goldenRatio ^ 4 ∉ ({1 / 13, 2 / 13} : Set ℝ)`. -/
theorem inv_goldenRatio_pow_four_not_mem_thirteenth :
    1 / Real.goldenRatio ^ 4 ∉ ({1 / 13, 2 / 13} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hirr := irrational_inv_goldenRatio_pow (k := 4) (by omega)
  exact ⟨by simpa using hirr.ne_rat (1 / 13), by simpa using hirr.ne_rat (2 / 13)⟩

/-- `1 / Real.goldenRatio ^ 3 ∉ ({1 / 21, 2 / 21} : Set ℝ)`. -/
theorem inv_goldenRatio_cubed_not_mem_twentyone :
    1 / Real.goldenRatio ^ 3 ∉ ({1 / 21, 2 / 21} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hirr := irrational_inv_goldenRatio_pow (k := 3) (by omega)
  exact ⟨by simpa using hirr.ne_rat (1 / 21), by simpa using hirr.ne_rat (2 / 21)⟩

/-- Exhaustive classification of binary palindromes of lengths `2`, `3`, and `4`. -/
theorem palindrome_fin2_length_two_three_four {u : List (Fin 2)} (hpal : u.Palindrome)
    (hlen : u.length = 2 ∨ u.length = 3 ∨ u.length = 4) :
    u = [0, 0] ∨ u = [1, 1] ∨ u = [0, 0, 0] ∨ u = [0, 1, 0] ∨ u = [1, 0, 1] ∨ u = [1, 1, 1] ∨
      u = [0, 0, 0, 0] ∨ u = [0, 1, 1, 0] ∨ u = [1, 0, 0, 1] ∨ u = [1, 1, 1, 1] := by
  rw [List.Palindrome.iff_reverse_eq] at hpal
  rcases hlen with h2 | h3 | h4
  · rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h2
    fin_cases a <;> fin_cases b <;> revert hpal <;> decide
  · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h3
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hpal <;> decide
  · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h4
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> revert hpal <;> decide

private lemma wordOccCountList_infPrefix_paperFibInf_13_21_aux :
    (SymbolicDynamics.FullShift.wordOccCountList [0, 0] (List.infPrefix paperFibInf 13) = 3 ∧
      SymbolicDynamics.FullShift.wordOccCountList [0, 1, 0] (List.infPrefix paperFibInf 13) = 4 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1] (List.infPrefix paperFibInf 13) = 1 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 0, 0, 1]
        (List.infPrefix paperFibInf 13) = 3) ∧
    (SymbolicDynamics.FullShift.wordOccCountList [0, 0] (List.infPrefix paperFibInf 21) = 4 ∧
      SymbolicDynamics.FullShift.wordOccCountList [0, 1, 0] (List.infPrefix paperFibInf 21) = 8 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1] (List.infPrefix paperFibInf 21) = 3 ∧
      SymbolicDynamics.FullShift.wordOccCountList [1, 0, 0, 1]
        (List.infPrefix paperFibInf 21) = 4) := by
  have h13 := List.wordOccCountList_infPrefix_fibonacciWord_13
  have h21 := List.wordOccCountList_infPrefix_fibonacciWord_21
  rw [infPrefix_paperFibInf_eq_map, infPrefix_paperFibInf_eq_map]
  rw [wordOccCountList_map_boolToBit_symm, wordOccCountList_map_boolToBit_symm,
    wordOccCountList_map_boolToBit_symm, wordOccCountList_map_boolToBit_symm,
    wordOccCountList_map_boolToBit_symm, wordOccCountList_map_boolToBit_symm,
    wordOccCountList_map_boolToBit_symm, wordOccCountList_map_boolToBit_symm]
  exact ⟨h13, h21⟩

private lemma wordOccCountList_infPrefix_other_palindromes_eq_zero (N : ℕ) :
    ∀ u : List (Fin 2), u.Palindrome → (u.length = 2 ∨ u.length = 3 ∨ u.length = 4) →
      u ∉ ({[0, 0], [0, 1, 0], [1, 0, 1], [1, 0, 0, 1]} : Set (List (Fin 2))) →
      SymbolicDynamics.FullShift.wordOccCountList u (List.infPrefix paperFibInf N) = 0 := by
  have h0 := wordOccCountList_nonoccurring_palindromes_eq_zero N
  intro u hpal hlen hnot
  rcases palindrome_fin2_length_two_three_four hpal hlen with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp) hnot
  · exact h0.1
  · exact h0.2.1
  · exact absurd (by simp) hnot
  · exact absurd (by simp) hnot
  · exact h0.2.2.1
  · exact h0.2.2.2.1
  · exact h0.2.2.2.2.1
  · exact absurd (by simp) hnot
  · exact h0.2.2.2.2.2

/-- Repaired finite-prefix palindrome counts and frequencies at length `13` (`00 ↦ 3/13`,
`010 ↦ 4/13`, `101 ↦ 1/13`, `1001 ↦ 3/13`, and `0` for every other binary palindrome of length
`2`, `3`, or `4`). -/
theorem repaired_thm6_2_prefix_13 :
    ((SymbolicDynamics.FullShift.wordOccCountList [0, 0]
        (List.infPrefix paperFibInf 13) : ℝ) / 13 = 3 / 13) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [0, 1, 0]
        (List.infPrefix paperFibInf 13) : ℝ) / 13 = 4 / 13) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix paperFibInf 13) : ℝ) / 13 = 1 / 13) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [1, 0, 0, 1]
        (List.infPrefix paperFibInf 13) : ℝ) / 13 = 3 / 13) ∧
      ∀ u : List (Fin 2), u.Palindrome → (u.length = 2 ∨ u.length = 3 ∨ u.length = 4) →
        u ∉ ({[0, 0], [0, 1, 0], [1, 0, 1], [1, 0, 0, 1]} : Set (List (Fin 2))) →
        SymbolicDynamics.FullShift.wordOccCountList u (List.infPrefix paperFibInf 13) = 0 := by
  have h13 := wordOccCountList_infPrefix_paperFibInf_13_21_aux.1
  exact ⟨by rw [h13.1]; norm_num, by rw [h13.2.1]; norm_num, by rw [h13.2.2.1]; norm_num,
    by rw [h13.2.2.2]; norm_num, wordOccCountList_infPrefix_other_palindromes_eq_zero 13⟩

/-- Repaired finite-prefix palindrome counts and frequencies at length `21` (`00 ↦ 4/21`,
`010 ↦ 8/21`, `101 ↦ 3/21`, `1001 ↦ 4/21`, and `0` for every other binary palindrome of length
`2`, `3`, or `4`). -/
theorem repaired_thm6_2_prefix_21 :
    ((SymbolicDynamics.FullShift.wordOccCountList [0, 0]
        (List.infPrefix paperFibInf 21) : ℝ) / 21 = 4 / 21) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [0, 1, 0]
        (List.infPrefix paperFibInf 21) : ℝ) / 21 = 8 / 21) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix paperFibInf 21) : ℝ) / 21 = 3 / 21) ∧
      ((SymbolicDynamics.FullShift.wordOccCountList [1, 0, 0, 1]
        (List.infPrefix paperFibInf 21) : ℝ) / 21 = 4 / 21) ∧
      ∀ u : List (Fin 2), u.Palindrome → (u.length = 2 ∨ u.length = 3 ∨ u.length = 4) →
        u ∉ ({[0, 0], [0, 1, 0], [1, 0, 1], [1, 0, 0, 1]} : Set (List (Fin 2))) →
        SymbolicDynamics.FullShift.wordOccCountList u (List.infPrefix paperFibInf 21) = 0 := by
  have h21 := wordOccCountList_infPrefix_paperFibInf_13_21_aux.2
  exact ⟨by rw [h21.1]; norm_num, by rw [h21.2.1]; norm_num, by rw [h21.2.2.1]; norm_num,
    by rw [h21.2.2.2]; norm_num, wordOccCountList_infPrefix_other_palindromes_eq_zero 21⟩

/-- Exact asymptotic densities in `paperFibInf` for all ten binary palindromes of lengths `2`,
`3`, and `4`. -/
theorem repaired_thm6_2_palindrome_densities :
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [0, 0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 3)) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [0, 0, 0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [0, 1, 0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 4)) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 1, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [0, 0, 0, 0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [0, 1, 1, 0] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 0, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 3)) ∧
    Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 1, 1, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hforb := not_isFactorOfInf_nonoccurring_palindromes_paperFibInf
  have hzero : ∀ u : List (Fin 2), ¬ List.IsFactorOfInf u paperFibInf →
      Filter.Tendsto (fun N : ℕ ↦
          (SymbolicDynamics.FullShift.wordOccCountSeq u paperFibInf N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := fun u hu ↦ by
    rw [isFactorOfInf_paperFibInf_iff] at hu
    simpa only [wordOccCountSeq_paperFibInf_eq u] using
      List.tendsto_wordOccCountSeq_fibonacciWord_zero_of_not_isFactorOfInf hu
  refine ⟨?_, hzero _ hforb.1, hzero _ hforb.2.1, ?_, ?_, hzero _ hforb.2.2.1,
    hzero _ hforb.2.2.2.1, hzero _ hforb.2.2.2.2.1, ?_, hzero _ hforb.2.2.2.2.2⟩
  · rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [0, 0] N]
    have hmap : ([0, 0] : List (Fin 2)).map boolToBit.symm = [false, false] := rfl
    rw [hmap]
    exact List.tendsto_wordOccCountSeq_fibonacciWord_00
  · rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [0, 1, 0] N]
    have hmap : ([0, 1, 0] : List (Fin 2)).map boolToBit.symm = [false, true, false] := rfl
    rw [hmap]
    exact List.tendsto_wordOccCountSeq_fibonacciWord_010
  · rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [1, 0, 1] N]
    have hmap : ([1, 0, 1] : List (Fin 2)).map boolToBit.symm = [true, false, true] := rfl
    rw [hmap]
    exact List.tendsto_wordOccCountSeq_fibonacciWord_101
  · rw [funext fun N ↦ wordOccCountSeq_paperFibInf_eq [1, 0, 0, 1] N]
    have hmap : ([1, 0, 0, 1] : List (Fin 2)).map boolToBit.symm =
        [true, false, false, true] := rfl
    rw [hmap]
    exact List.tendsto_wordOccCountSeq_fibonacciWord_1001

/-- Uniform upper bound on the empirical frequency of any factor of length at least `3` in
`paperFibInf`. -/
theorem wordOccCountSeq_paperFibInf_le_div {u : List (Fin 2)} (hu : 3 ≤ u.length) (N : ℕ) :
    (SymbolicDynamics.FullShift.wordOccCountSeq u paperFibInf N : ℝ) / (N : ℝ) ≤
      3 / (u.length : ℝ) + 1 / (N : ℝ) := by
  rw [wordOccCountSeq_paperFibInf_eq]
  simpa only [List.length_map] using
    List.wordOccCountSeq_fibonacciWord_le_div (u := u.map boolToBit.symm) (by simpa using hu) N

/-- Any sequence of palindromes `u k` with `(u k).1.length → ∞` whose limiting factor densities
in `paperFibInf` exist and equal `d k` satisfies `d k → 0`. -/
theorem tendsto_paperFibInf_palindrome_density_zero
    (u : ℕ → { p : List (Fin 2) // p.Palindrome }) (d : ℕ → ℝ)
    (hlen : Filter.Tendsto (fun k ↦ (u k).1.length) Filter.atTop Filter.atTop)
    (hd : ∀ k : ℕ, Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq (u k).1 paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (d k))) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  refine List.tendsto_fibonacciWord_factor_density_upper_zero
    (fun k ↦ (u k).1.map boolToBit.symm) d ?_ fun k ↦ ?_
  · simpa only [List.length_map] using hlen
  · simpa only [← wordOccCountSeq_paperFibInf_eq (u k).1] using hd k

end ExampleAndPalindromeDensities

section Subword101At1000

/-- Exact counts of `[1, 0, 1]` in the first `1000` letters of `paperFibInf`: `145` contiguous
list occurrences and `146` sequence start positions. -/
theorem wordOccCount_101_paperFibInf_1000 :
    SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1] (List.infPrefix paperFibInf 1000) = 145 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] paperFibInf 1000 = 146 := by
  have h1000 := List.wordOccCount_101_fibonacciWord_1000
  rw [infPrefix_paperFibInf_eq_map, wordOccCountList_map_boolToBit_symm,
    wordOccCountSeq_paperFibInf_eq [1, 0, 1]]
  exact h1000

/-- Both `"101"` counts (`145` and `146`) in the first `1000` terms of `paperFibInf` differ from
`89`, and their frequencies differ from `0.089`. -/
theorem wordOccCount_101_paperFibInf_1000_ne_89 :
    SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix paperFibInf 1000) ≠ 89 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] paperFibInf 1000 ≠ 89 ∧
      (SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix paperFibInf 1000) : ℝ) / 1000 ≠ 0.089 ∧
      (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1]
        paperFibInf 1000 : ℝ) / 1000 ≠ 0.089 := by
  have h := wordOccCount_101_paperFibInf_1000
  refine ⟨by rw [h.1]; decide, by rw [h.2]; decide, ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2]; norm_num

/-- Infinite Fibonacci word under the swapped `F(1) = 1`, `F(2) = 10` convention. -/
def pythonFibInf (k : ℕ) : Fin 2 := boolToBit (!List.fibonacciWord k)

/-- Definitional unfolding of `pythonFibInf`. -/
lemma pythonFibInf_def : pythonFibInf = fun k ↦ boolToBit (!List.fibonacciWord k) := rfl
@[simp, grind =] lemma pythonFibInf_apply (k : ℕ) :
    pythonFibInf k = boolToBit (!List.fibonacciWord k) := rfl
/-- Function-composition form of `pythonFibInf`. -/
lemma pythonFibInf_eq_comp : pythonFibInf = boolToBit ∘ (Bool.not ∘ List.fibonacciWord) := rfl

/-- Finite Fibonacci words under the swapped initial condition `F(0) = []`, `F(1) = [1]`,
`F(2) = [1, 0]`, `F(n + 3) = F(n + 2) ++ F(n + 1)`. -/
def pythonFibWord : ℕ → List (Fin 2)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 0]
  | n + 3 => pythonFibWord (n + 2) ++ pythonFibWord (n + 1)

/-- Definitional unfolding of `pythonFibWord`. -/
lemma pythonFibWord_def (n : ℕ) :
    pythonFibWord n = match n with
      | 0 => []
      | 1 => [1]
      | 2 => [1, 0]
      | m + 3 => pythonFibWord (m + 2) ++ pythonFibWord (m + 1) := by
  rcases n with _ | _ | _ | m <;> rfl

@[simp, grind =] lemma pythonFibWord_zero : pythonFibWord 0 = [] := rfl
@[simp, grind =] lemma pythonFibWord_one : pythonFibWord 1 = [1] := rfl
@[simp, grind =] lemma pythonFibWord_two : pythonFibWord 2 = [1, 0] := rfl

/-- Concatenation recurrence `pythonFibWord (n + 2) = pythonFibWord (n + 1) ++ pythonFibWord n`
for `1 ≤ n`. -/
theorem pythonFibWord_add_two {n : ℕ} (hn : 1 ≤ n) :
    pythonFibWord (n + 2) = pythonFibWord (n + 1) ++ pythonFibWord n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]
  rfl

/-- Bridge identifying `pythonFibWord (n + 1)` with the bit-swapped image of
`List.fibonacciWordIter n`. -/
theorem pythonFibWord_eq_map_not_fibonacciWordIter (n : ℕ) :
    pythonFibWord (n + 1) = (List.fibonacciWordIter n).map (fun b ↦ boolToBit (!b)) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, pythonFibWord_add_two (by omega), ih1, ih0,
      List.fibonacciWordIter_add_two, List.map_append]

/-- Prefix agreement: the length-`Nat.fib (n + 2)` prefix of `pythonFibInf` equals
`pythonFibWord (n + 1)`. -/
theorem infPrefix_fib_add_two_pythonFibInf (n : ℕ) :
    List.infPrefix pythonFibInf (Nat.fib (n + 2)) = pythonFibWord (n + 1) := by
  rw [pythonFibInf_eq_comp, List.infPrefix_comp, List.infPrefix_comp, List.infPrefix_eq_ofFn,
    List.ofFn_fibonacciWord_eq_iter, List.map_map, pythonFibWord_eq_map_not_fibonacciWordIter]
  rfl

/-- Exact counts of `[1, 0, 1]` in the first `1000` letters of `pythonFibInf`: `381` contiguous
list occurrences and `382` sequence start positions. -/
theorem wordOccCount_101_pythonFibInf_1000 :
    SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1] (List.infPrefix pythonFibInf 1000) =
        381 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] pythonFibInf 1000 = 382 := by
  have h1000 := List.wordOccCount_101_not_fibonacciWord_1000
  have hmap : ([1, 0, 1] : List (Fin 2)).map boolToBit.symm = [true, false, true] := rfl
  refine ⟨?_, ?_⟩
  · rw [pythonFibInf_eq_comp, List.infPrefix_comp, wordOccCountList_map_boolToBit_symm, hmap]
    exact h1000.1
  · rw [pythonFibInf_eq_comp, wordOccCountSeq_comp_boolToBit, hmap]
    exact h1000.2

/-- Both `"101"` counts (`381` and `382`) under the swapped `pythonFibInf` convention also differ
from `89`. -/
theorem wordOccCount_101_pythonFibInf_1000_ne_89 :
    SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix pythonFibInf 1000) ≠ 89 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] pythonFibInf 1000 ≠ 89 ∧
      (SymbolicDynamics.FullShift.wordOccCountList [1, 0, 1]
        (List.infPrefix pythonFibInf 1000) : ℝ) / 1000 ≠ 0.089 ∧
      (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1]
        pythonFibInf 1000 : ℝ) / 1000 ≠ 0.089 := by
  have h := wordOccCount_101_pythonFibInf_1000
  refine ⟨by rw [h.1]; decide, by rw [h.2]; decide, ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2]; norm_num

/-- The exact asymptotic density of `[1, 0, 1]` in `paperFibInf` equals
`1 / Real.goldenRatio ^ 4`. -/
theorem tendsto_paperFibInf_density_101 :
    Filter.Tendsto
      (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] paperFibInf N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 4)) :=
  repaired_thm6_2_palindrome_densities.2.2.2.2.1

/-- `1 / Real.goldenRatio ^ 4 ≠ 0.089`. -/
theorem inv_goldenRatio_pow_four_ne_0089 : 1 / Real.goldenRatio ^ 4 ≠ (0.089 : ℝ) := by
  have hq : ((89 / 1000 : ℚ) : ℝ) = (0.089 : ℝ) := by norm_num
  rw [← hq]
  exact (irrational_inv_goldenRatio_pow (k := 4) (by omega)).ne_rat (89 / 1000)

/-- The asymptotic density of `[1, 0, 1]` in `paperFibInf` does not converge to `0.089`. -/
theorem not_tendsto_paperFibInf_density_101_0089 :
    ¬ Filter.Tendsto
        (fun N : ℕ ↦
          (SymbolicDynamics.FullShift.wordOccCountSeq [1, 0, 1] paperFibInf N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (0.089 : ℝ)) := by
  intro h
  exact inv_goldenRatio_pow_four_ne_0089 (tendsto_nhds_unique tendsto_paperFibInf_density_101 h)

end Subword101At1000

end Papers.arxiv_2504_04087
