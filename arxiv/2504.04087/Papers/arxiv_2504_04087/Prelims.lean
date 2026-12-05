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

public import PaperLib.Combinatorics.Words.Palindrome
public import PaperLib.Combinatorics.Words.SquareFree

/-!
# Combinatorics on Words Preliminaries, Square-Free Bounds, and Palindromic Complexity

This module formalizes the finite-word preliminaries, square-free word results, and palindromic /
scattered palindromic subword inequalities of Sections 1.1, 1.2, and 2 of Duaa Abdullah and
Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density* (`arXiv:2504.04087`).

## Main declarations

* `Papers.arxiv_2504_04087.NonemptyWord`, `Papers.arxiv_2504_04087.instSemigroupNonemptyWord`,
  `Papers.arxiv_2504_04087.nonemptyWord_length_pos`,
  `Papers.arxiv_2504_04087.nonemptyWordEquivFreeMonoidNeOne`,
  `Papers.arxiv_2504_04087.nonemptyWordEquivFreeMonoidNeOne_mul`,
  `Papers.arxiv_2504_04087.freeMonoidLength`: nonempty words `A^+ = A^* - 1` as a concatenation
  semigroup, bijection with non-identity elements of `FreeMonoid α` preserving multiplication, and
  the length monoid homomorphism `FreeMonoid α →* Multiplicative ℕ`.
* `Papers.arxiv_2504_04087.wordLetterCount`, `Papers.arxiv_2504_04087.wordSubsetCount`,
  `Papers.arxiv_2504_04087.wordSubsetCount_le_length`,
  `Papers.arxiv_2504_04087.sum_wordLetterCount_eq_length`,
  `Papers.arxiv_2504_04087.wordSubsetCount_univ`: single-letter occurrence counts `|w|_a`, subset
  occurrence counts `|w|_B` (bounded by `|w|`), and the partition identity `|w| = ∑ a : α, |w|_a`.
* `Papers.arxiv_2504_04087.paper_binarySquareFreeWords_iff`,
  `Papers.arxiv_2504_04087.paper_length_le_three_of_isSquareFree`,
  `Papers.arxiv_2504_04087.isSquareFree_one_zero_not_mem_line109`: classification of nonempty binary
  square-free words, universal length bound `≤ 3` over alphabets of cardinality `≤ 2`, and the
  omission witness `[1, 0]` (`ba`).
* `Papers.arxiv_2504_04087.paper_lothaireMorph_eq`,
  `Papers.arxiv_2504_04087.paper_isSquareFree_ternarySquareFreeInf`,
  `Papers.arxiv_2504_04087.example_abaab_counts`: Lothaire's morphism `FreeMonoid (Fin 3) →*
  FreeMonoid (Fin 2)`, existence of an infinite ternary square-free word, and the letter-count
  example on `abaab`.
* `Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_lower_ge_three`,
  `Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_upper_cases`,
  `Papers.arxiv_2504_04087.paper_ternarySquareFreeCount_bounds_ge_eight`,
  `Papers.arxiv_2504_04087.erratum_ternarySquareFreeCount_lower_counterexamples`,
  `Papers.arxiv_2504_04087.erratum_ternarySquareFreeCount_upper_counterexamples`: Brandenburg's
  exponential bounds `6 * 1.032 ^ n ≤ s(n) ≤ 6 * 1.379 ^ n` on their valid domains (`3 ≤ n` and
  `n ≤ 4 ∨ 8 ≤ n`, jointly `8 ≤ n`), together with literal disproofs at `n = 0, 1, 2` and
  `n = 5, 6, 7`.
* `Papers.arxiv_2504_04087.paper_palindrome_iff_getElem_rev`,
  `Papers.arxiv_2504_04087.erratum_partial_symmetry_not_palindrome`,
  `Papers.arxiv_2504_04087.example_aabb_scatteredPalSubwords`: index-reversal palindrome
  characterization, partial-symmetry counterexample `[0, 1, 1]` to the literal scattered-palindrome
  formula, and scattered palindromic subwords of `aabb`.
* `Papers.arxiv_2504_04087.paper_palSubwordCount_le_length`,
  `Papers.arxiv_2504_04087.paper_palSubwordCount_le_length_le_scattered`,
  `Papers.arxiv_2504_04087.paper_palSubwordCount_le_scattered`,
  `Papers.arxiv_2504_04087.paper_scatteredPalSubwordCount_eq_sum_length`,
  `Papers.arxiv_2504_04087.example_abaa_counts`,
  `Papers.arxiv_2504_04087.erratum_abab_palSubwords_ne_scattered`,
  `Papers.arxiv_2504_04087.paper_scatteredPalSubwordCount_append_sub_le_fib`: Droubay–Justin–Pirillo
  and Mahalingam–Pandoh complexity bounds `P(w) ≤ |w| ≤ SP(w)`, length-stratified decomposition of
  `SP(w)`, counts on `abaa`, strict separation `P(abab) = 4 < 6 = SP(abab)`, and the Fibonacci
  single-letter increment bound.

## Source correspondence

Formalizes `main.tex` (`arXiv:2504.04087`), Sections 1.1, 1.2, and 2:
* Section 1.1 (lines 94–106) — `NonemptyWord`, `NonemptyWord.ext`,
  `instSemigroupNonemptyWord`, `NonemptyWord.val_mul`, `nonemptyWord_length_pos`,
  `nonemptyWordEquivFreeMonoidNeOne`, `nonemptyWordEquivFreeMonoidNeOne_mul`, `freeMonoidLength`,
  `wordLetterCount`, `wordSubsetCount`, `wordSubsetCount_le_length`,
  `sum_wordLetterCount_eq_length`, `wordSubsetCount_univ`.
* Section 1.2 & Proposition 1.1 (lines 108–151) — `paper_binarySquareFreeWords_iff`,
  `paper_length_le_three_of_isSquareFree`, `isSquareFree_one_zero_not_mem_line109`,
  `paper_lothaireMorph_eq`, `paper_isSquareFree_ternarySquareFreeInf`, `example_abaab_counts`,
  `paper_ternarySquareFreeCount_lower_ge_three`, `paper_ternarySquareFreeCount_upper_cases`,
  `paper_ternarySquareFreeCount_bounds_ge_eight`,
  `erratum_ternarySquareFreeCount_lower_counterexamples`,
  `erratum_ternarySquareFreeCount_upper_counterexamples`.
* Section 2, Proposition 2.1–2.2 & Lemma 2.3–2.4 (lines 153–251) —
  `paper_palindrome_iff_getElem_rev`, `erratum_partial_symmetry_not_palindrome`,
  `example_aabb_scatteredPalSubwords`, `paper_palSubwordCount_le_length`,
  `paper_palSubwordCount_le_length_le_scattered`, `paper_palSubwordCount_le_scattered`,
  `paper_scatteredPalSubwordCount_eq_sum_length`, `example_abaa_counts`,
  `erratum_abab_palSubwords_ne_scattered`, `paper_scatteredPalSubwordCount_append_sub_le_fib`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04087

section FreeMonoidAndLetterCounts

/-! ### Section 1.1: Free Monoid, Semigroup, and Letter Counts -/

/-- Nonempty finite words `A^+ = A^* - 1` over an alphabet `α`. -/
def NonemptyWord (α : Type*) : Type _ :=
  {w : List α // w ≠ []}

/-- Extensionality for `NonemptyWord α`: two nonempty words are equal iff their underlying lists
coincide. -/
@[ext]
theorem NonemptyWord.ext {α : Type*} {u v : NonemptyWord α} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Concatenation semigroup structure on `NonemptyWord α`. -/
instance instSemigroupNonemptyWord (α : Type*) : Semigroup (NonemptyWord α) where
  mul u v := ⟨u.1 ++ v.1, List.append_ne_nil_of_left_ne_nil u.2 v.1⟩
  mul_assoc u v w := Subtype.ext (List.append_assoc u.1 v.1 w.1)

/-- The underlying list of a product in `NonemptyWord α` is list concatenation. -/
@[simp, grind =]
lemma NonemptyWord.val_mul {α : Type*} (u v : NonemptyWord α) : (u * v).1 = u.1 ++ v.1 :=
  rfl

/-- Every nonempty word `w : NonemptyWord α` has strictly positive length. -/
theorem nonemptyWord_length_pos {α : Type*} (w : NonemptyWord α) : 0 < w.1.length :=
  List.length_pos_of_ne_nil w.2

/-- Canonical bijection between `NonemptyWord α` (`A^+`) and non-identity elements
`{x : FreeMonoid α // x ≠ 1}` (`A^* - 1`). -/
def nonemptyWordEquivFreeMonoidNeOne (α : Type*) :
    NonemptyWord α ≃ {x : FreeMonoid α // x ≠ 1} where
  toFun w := ⟨FreeMonoid.ofList w.1, fun h ↦ w.2 (congrArg FreeMonoid.toList h)⟩
  invFun x := ⟨x.1.toList, fun h ↦ x.2 (FreeMonoid.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `nonemptyWordEquivFreeMonoidNeOne`. -/
lemma nonemptyWordEquivFreeMonoidNeOne_def (α : Type*) (w : NonemptyWord α) :
    (nonemptyWordEquivFreeMonoidNeOne α w).1 = FreeMonoid.ofList w.1 :=
  rfl

/-- Forward evaluation of `nonemptyWordEquivFreeMonoidNeOne`. -/
@[simp, grind =]
lemma nonemptyWordEquivFreeMonoidNeOne_apply (α : Type*) (w : NonemptyWord α) :
    (nonemptyWordEquivFreeMonoidNeOne α w).1 = FreeMonoid.ofList w.1 :=
  rfl

/-- Inverse evaluation of `nonemptyWordEquivFreeMonoidNeOne`. -/
@[simp, grind =]
lemma nonemptyWordEquivFreeMonoidNeOne_symm_apply (α : Type*)
    (x : {x : FreeMonoid α // x ≠ 1}) :
    ((nonemptyWordEquivFreeMonoidNeOne α).symm x).1 = x.1.toList :=
  rfl

/-- Concatenation in `NonemptyWord α` corresponds to multiplication in `FreeMonoid α`. -/
lemma nonemptyWordEquivFreeMonoidNeOne_mul {α : Type*} (u v : NonemptyWord α) :
    (nonemptyWordEquivFreeMonoidNeOne α (u * v)).1 =
      (nonemptyWordEquivFreeMonoidNeOne α u).1 * (nonemptyWordEquivFreeMonoidNeOne α v).1 :=
  rfl

/-- The word-length monoid homomorphism `w ↦ |w|` from `FreeMonoid α` to `Multiplicative ℕ`. -/
def freeMonoidLength (α : Type*) : FreeMonoid α →* Multiplicative ℕ where
  toFun w := Multiplicative.ofAdd w.toList.length
  map_one' := rfl
  map_mul' u v := by
    change Multiplicative.ofAdd (u.toList ++ v.toList).length =
      Multiplicative.ofAdd u.toList.length * Multiplicative.ofAdd v.toList.length
    rw [List.length_append]
    rfl

/-- Definitional unfolding of `freeMonoidLength`. -/
lemma freeMonoidLength_def (α : Type*) (w : FreeMonoid α) :
    freeMonoidLength α w = Multiplicative.ofAdd w.toList.length :=
  rfl

/-- Evaluation of `freeMonoidLength` on any `w : FreeMonoid α`. -/
@[simp, grind =]
lemma freeMonoidLength_apply (α : Type*) (w : FreeMonoid α) :
    Multiplicative.toAdd (freeMonoidLength α w) = w.toList.length :=
  rfl

/-- The number `|w|_a` of occurrences of letter `a` in a finite word `w : List α`. -/
def wordLetterCount {α : Type*} [DecidableEq α] (a : α) (w : List α) : ℕ :=
  w.count a

/-- Definitional unfolding of `wordLetterCount`. -/
lemma wordLetterCount_def {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    wordLetterCount a w = w.count a :=
  rfl

/-- The empty word contains `0` occurrences of any letter `a`. -/
@[simp, grind =]
lemma wordLetterCount_nil {α : Type*} [DecidableEq α] (a : α) :
    wordLetterCount a ([] : List α) = 0 :=
  rfl

/-- Cons step for `wordLetterCount`. -/
@[simp, grind =]
lemma wordLetterCount_cons {α : Type*} [DecidableEq α] (a b : α) (w : List α) :
    wordLetterCount a (b :: w) = wordLetterCount a w + if b = a then 1 else 0 := by
  simp [wordLetterCount_def, List.count_cons, beq_iff_eq]

/-- Additivity of `wordLetterCount` under word concatenation. -/
@[simp, grind =]
lemma wordLetterCount_append {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    wordLetterCount a (u ++ v) = wordLetterCount a u + wordLetterCount a v := by
  simp [wordLetterCount_def, List.count_append]

/-- The number `|w|_B` of letters of `w : List α` belonging to a finite subset `B : Finset α`. -/
def wordSubsetCount {α : Type*} [DecidableEq α] (B : Finset α) (w : List α) : ℕ :=
  ∑ a ∈ B, wordLetterCount a w

/-- Definitional unfolding of `wordSubsetCount`. -/
lemma wordSubsetCount_def {α : Type*} [DecidableEq α] (B : Finset α) (w : List α) :
    wordSubsetCount B w = ∑ a ∈ B, wordLetterCount a w :=
  rfl

/-- The count of letters belonging to `∅` is `0`. -/
@[simp, grind =]
lemma wordSubsetCount_empty {α : Type*} [DecidableEq α] (w : List α) :
    wordSubsetCount (∅ : Finset α) w = 0 := by
  simp [wordSubsetCount_def]

/-- The subset count on a singleton `{a}` reduces to `wordLetterCount a w`. -/
@[simp, grind =]
lemma wordSubsetCount_singleton {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    wordSubsetCount ({a} : Finset α) w = wordLetterCount a w := by
  simp [wordSubsetCount_def]

/-- The subset count on the empty word `[]` is `0`. -/
@[simp, grind =]
lemma wordSubsetCount_nil {α : Type*} [DecidableEq α] (B : Finset α) :
    wordSubsetCount B ([] : List α) = 0 := by
  simp [wordSubsetCount_def]

/-- Additivity of `wordSubsetCount` under word concatenation. -/
@[simp, grind =]
lemma wordSubsetCount_append {α : Type*} [DecidableEq α] (B : Finset α) (u v : List α) :
    wordSubsetCount B (u ++ v) = wordSubsetCount B u + wordSubsetCount B v := by
  simp [wordSubsetCount_def, Finset.sum_add_distrib]

/-- For every finite subset `B : Finset α` and finite word `w : List α`, `wordSubsetCount B w`
is at most `w.length`. -/
theorem wordSubsetCount_le_length {α : Type*} [DecidableEq α] (B : Finset α) (w : List α) :
    wordSubsetCount B w ≤ w.length := by
  induction w with
  | nil => simp
  | cons b t ih =>
    rw [wordSubsetCount_def]
    simp only [wordLetterCount_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      List.length_cons]
    rw [← wordSubsetCount_def]
    split_ifs <;> omega

/-- For every finite alphabet `α` and finite word `w : List α`, summing `wordLetterCount a w` over
all `a : α` equals `w.length` (`|w| = ∑ a ∈ A, |w|_a`). -/
theorem sum_wordLetterCount_eq_length {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    ∑ a : α, wordLetterCount a w = w.length := by
  induction w with
  | nil => simp
  | cons b t ih =>
    simp only [wordLetterCount_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons]

/-- For every finite alphabet `α` and word `w : List α`, `wordSubsetCount Finset.univ w` equals
`w.length`. -/
theorem wordSubsetCount_univ {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    wordSubsetCount (Finset.univ : Finset α) w = w.length := by
  rw [wordSubsetCount_def]
  exact sum_wordLetterCount_eq_length w

end FreeMonoidAndLetterCounts

section SquareFreeWordsAndBounds

/-! ### Section 1.2: Square-Free Words, Lothaire's Morphism, and Brandenburg Bounds -/

/-- A nonempty binary word `w : List (Fin 2)` is square-free if and only if it belongs to
`List.binarySquareFreeWords` (`[0]`, `[1]`, `[0, 1]`, `[1, 0]`, `[0, 1, 0]`, `[1, 0, 1]`). -/
theorem paper_binarySquareFreeWords_iff {w : List (Fin 2)} (hne : w ≠ []) :
    w.IsSquareFree ↔ w ∈ List.binarySquareFreeWords :=
  List.isSquareFree_fin_two_iff_mem hne

/-- Every square-free word over any finite alphabet `α` with `Fintype.card α ≤ 2` has length at
most `3`. -/
theorem paper_length_le_three_of_isSquareFree {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 2) {w : List α} (h : w.IsSquareFree) : w.length ≤ 3 :=
  List.length_le_three_of_isSquareFree hcard h

/-- Omission witness on line 109 of `main.tex`: `[1, 0]` (`ba`) is square-free over `Fin 2`, yet
is absent from the five-element list `[[0], [1], [0, 1], [0, 1, 0], [1, 0, 1]]`. -/
theorem isSquareFree_one_zero_not_mem_line109 :
    ([1, 0] : List (Fin 2)).IsSquareFree ∧
      ([1, 0] : List (Fin 2)) ∉
        ([[0], [1], [0, 1], [0, 1, 0], [1, 0, 1]] : List (List (Fin 2))) := by
  decide

/-- Lothaire's morphism `List.lothaireMorph : FreeMonoid (Fin 3) →* FreeMonoid (Fin 2)` sends
`0 ↦ [0, 1, 1]`, `1 ↦ [0, 1]`, `2 ↦ [0]` and maps `FreeMonoid.ofList w` to
`FreeMonoid.ofList (List.lothaireMap w)` for every `w : List (Fin 3)`. -/
theorem paper_lothaireMorph_eq :
    List.lothaireMorph (FreeMonoid.of (0 : Fin 3)) = FreeMonoid.ofList [0, 1, 1] ∧
      List.lothaireMorph (FreeMonoid.of (1 : Fin 3)) = FreeMonoid.ofList [0, 1] ∧
      List.lothaireMorph (FreeMonoid.of (2 : Fin 3)) = FreeMonoid.ofList [0] ∧
      ∀ w : List (Fin 3),
        List.lothaireMorph (FreeMonoid.ofList w) = FreeMonoid.ofList (List.lothaireMap w) :=
  ⟨List.lothaireMorph_of 0, List.lothaireMorph_of 1, List.lothaireMorph_of 2,
    fun w ↦ FreeMonoid.ext (List.toList_lothaireMorph_ofList w)⟩

/-- `List.ternarySquareFreeInf : ℕ → Fin 3` is an infinite ternary square-free word. -/
theorem paper_isSquareFree_ternarySquareFreeInf :
    InfiniteWord.IsSquareFree List.ternarySquareFreeInf :=
  List.isSquareFree_ternarySquareFreeInf

/-- Occurrence count example on `w = abaab` (`[0, 1, 0, 0, 1]` over `Fin 2`): `|w|_0 = 3` and
`|w|_1 = 2`. -/
theorem example_abaab_counts :
    wordLetterCount (0 : Fin 2) [0, 1, 0, 0, 1] = 3 ∧
      wordLetterCount (1 : Fin 2) [0, 1, 0, 0, 1] = 2 := by
  decide

/-- Brandenburg lower bound on `List.ternarySquareFreeCount n` for all `3 ≤ n`. -/
theorem paper_ternarySquareFreeCount_lower_ge_three {n : ℕ} (hn : 3 ≤ n) :
    6 * (1.032 : ℝ) ^ n ≤ (List.ternarySquareFreeCount n : ℝ) :=
  List.ternarySquareFreeCount_lower_bound hn

/-- Brandenburg upper bound on `List.ternarySquareFreeCount n` for `n ≤ 4` or `8 ≤ n`. -/
theorem paper_ternarySquareFreeCount_upper_cases {n : ℕ} (hn : n ≤ 4 ∨ 8 ≤ n) :
    (List.ternarySquareFreeCount n : ℝ) ≤ 6 * (1.379 : ℝ) ^ n :=
  List.ternarySquareFreeCount_upper_bound hn

/-- Combined Brandenburg two-sided exponential bounds for all `8 ≤ n`. -/
theorem paper_ternarySquareFreeCount_bounds_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    6 * (1.032 : ℝ) ^ n ≤ (List.ternarySquareFreeCount n : ℝ) ∧
      (List.ternarySquareFreeCount n : ℝ) ≤ 6 * (1.379 : ℝ) ^ n :=
  ⟨List.ternarySquareFreeCount_lower_bound (by omega),
    List.ternarySquareFreeCount_upper_bound (Or.inr hn)⟩

/-- Literal counterexamples to the unguarded Brandenburg lower bound at `n = 0, 1, 2`. -/
theorem erratum_ternarySquareFreeCount_lower_counterexamples :
    (List.ternarySquareFreeCount 0 : ℝ) < 6 * (1.032 : ℝ) ^ 0 ∧
      (List.ternarySquareFreeCount 1 : ℝ) < 6 * (1.032 : ℝ) ^ 1 ∧
      (List.ternarySquareFreeCount 2 : ℝ) < 6 * (1.032 : ℝ) ^ 2 :=
  ⟨List.ternarySquareFreeCount_zero_lt, List.ternarySquareFreeCount_one_lt,
    List.ternarySquareFreeCount_two_lt⟩

/-- Literal counterexamples to the unguarded Brandenburg upper bound at `n = 5, 6, 7`. -/
theorem erratum_ternarySquareFreeCount_upper_counterexamples :
    6 * (1.379 : ℝ) ^ 5 < (List.ternarySquareFreeCount 5 : ℝ) ∧
      6 * (1.379 : ℝ) ^ 6 < (List.ternarySquareFreeCount 6 : ℝ) ∧
      6 * (1.379 : ℝ) ^ 7 < (List.ternarySquareFreeCount 7 : ℝ) :=
  ⟨List.lt_ternarySquareFreeCount_five, List.lt_ternarySquareFreeCount_six,
    List.lt_ternarySquareFreeCount_seven⟩

end SquareFreeWordsAndBounds

section PalindromesAndScatteredSubwords

/-! ### Section 2: Palindromic and Scattered Palindromic Subwords -/

/-- Index-reversal characterization of palindromes: `w : List α` is a palindrome iff
`w[i] = w[w.length - 1 - i]` for every `i < w.length`. -/
theorem paper_palindrome_iff_getElem_rev {α : Type*} (w : List α) :
    w.Palindrome ↔ ∀ (i : ℕ) (hi : i < w.length), w[i] = w[w.length - 1 - i] :=
  List.palindrome_iff_getElem_rev w

/-- Counterexample showing that existential index symmetry (`w[i] = w[3 - 1 - i]` for some
`i < w.length`) does not imply palindromicity on `[0, 1, 1]`. -/
theorem erratum_partial_symmetry_not_palindrome :
    ∃ (i : ℕ) (hi : i < ([0, 1, 1] : List (Fin 2)).length),
      ([0, 1, 1] : List (Fin 2))[i] = ([0, 1, 1] : List (Fin 2))[3 - 1 - i] ∧
        ¬ ([0, 1, 1] : List (Fin 2)).Palindrome := by
  refine ⟨1, by decide, rfl, ?_⟩
  rw [List.palindrome_iff_getElem_rev]
  decide

/-- The nonempty scattered palindromic subwords of `w = aabb` (`[0, 0, 1, 1]` over `Fin 2`) are
exactly `{[0], [1], [0, 0], [1, 1]}`, and `[0, 1, 0]` is absent. -/
theorem example_aabb_scatteredPalSubwords :
    List.scatteredPalSubwords ([0, 0, 1, 1] : List (Fin 2)) = {[0], [1], [0, 0], [1, 1]} ∧
      ([0, 1, 0] : List (Fin 2)) ∉ List.scatteredPalSubwords ([0, 0, 1, 1] : List (Fin 2)) := by
  decide

/-- Droubay–Justin–Pirillo upper bound: `w.palSubwordCount ≤ w.length` (`P(w) ≤ |w|`). -/
theorem paper_palSubwordCount_le_length {α : Type*} [DecidableEq α] (w : List α) :
    w.palSubwordCount ≤ w.length :=
  List.palSubwordCount_le_length w

/-- Combined palindromic complexity chain `P(w) ≤ |w| ≤ SP(w)` for every finite word
`w : List α`. -/
theorem paper_palSubwordCount_le_length_le_scattered {α : Type*} [DecidableEq α] (w : List α) :
    w.palSubwordCount ≤ w.length ∧ w.length ≤ w.scatteredPalSubwordCount :=
  List.palSubwordCount_le_length_le_scatteredPalSubwordCount w

/-- Every finite word `w : List α` satisfies `w.palSubwordCount ≤ w.scatteredPalSubwordCount`
(`P(w) ≤ SP(w)`). -/
theorem paper_palSubwordCount_le_scattered {α : Type*} [DecidableEq α] (w : List α) :
    w.palSubwordCount ≤ w.scatteredPalSubwordCount :=
  List.palSubwordCount_le_scatteredPalSubwordCount w

/-- Length-stratified decomposition of `w.scatteredPalSubwordCount` (`SP(w)`): the sum over
`t ∈ [1, |w|]` of the numbers of length-`t` nonempty scattered palindromic subwords equals
`w.scatteredPalSubwordCount`. -/
theorem paper_scatteredPalSubwordCount_eq_sum_length {α : Type*} [DecidableEq α] (w : List α) :
    w.scatteredPalSubwordCount =
      ∑ t ∈ Finset.Icc 1 w.length, (w.scatteredPalSubwords.filter fun u ↦ u.length = t).card := by
  rw [List.scatteredPalSubwordCount_def]
  have hmap : ∀ u ∈ w.scatteredPalSubwords, u.length ∈ Finset.Icc 1 w.length := by
    intro u hu
    rw [List.mem_scatteredPalSubwords_iff] at hu
    rw [Finset.mem_Icc]
    exact ⟨List.length_pos_of_ne_nil hu.2.1, hu.1.length_le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]

/-- Exact palindromic complexity counts on `w = abaa` (`[0, 1, 0, 0]` over `Fin 2`): `P(w) = 4`
and `SP(w) = 5`. -/
theorem example_abaa_counts :
    List.palSubwordCount ([0, 1, 0, 0] : List (Fin 2)) = 4 ∧
      List.scatteredPalSubwordCount ([0, 1, 0, 0] : List (Fin 2)) = 5 :=
  ⟨List.palSubwordCount_zero_one_zero_zero, List.scatteredPalSubwordCount_zero_one_zero_zero⟩

/-- Discrepancy witness on `w = abab` (`[0, 1, 0, 1]` over `Fin 2`): `[0, 0]` and `[1, 1]` are not
contiguous palindromic factors, so `P(abab) = 4` while `SP(abab) = 6` and the two sets differ. -/
theorem erratum_abab_palSubwords_ne_scattered :
    ([0, 0] : List (Fin 2)) ∉ List.palSubwords ([0, 1, 0, 1] : List (Fin 2)) ∧
      ([1, 1] : List (Fin 2)) ∉ List.palSubwords ([0, 1, 0, 1] : List (Fin 2)) ∧
      List.palSubwordCount ([0, 1, 0, 1] : List (Fin 2)) = 4 ∧
      List.scatteredPalSubwordCount ([0, 1, 0, 1] : List (Fin 2)) = 6 ∧
      List.palSubwords ([0, 1, 0, 1] : List (Fin 2)) ≠
        List.scatteredPalSubwords ([0, 1, 0, 1] : List (Fin 2)) :=
  ⟨by decide, by decide, List.palSubwordCount_zero_one_zero_one,
    List.scatteredPalSubwordCount_zero_one_zero_one, by decide⟩

/-- Appending one letter `a` to a word `w` of length `n - 1` (`1 ≤ n`) creates at most `Nat.fib n`
new scattered palindromic subwords. -/
theorem paper_scatteredPalSubwordCount_append_sub_le_fib {α : Type*} [DecidableEq α]
    (w : List α) (a : α) {n : ℕ} (hw : w.length = n - 1) (hn : 1 ≤ n) :
    (w ++ [a]).scatteredPalSubwordCount - w.scatteredPalSubwordCount ≤ Nat.fib n :=
  List.scatteredPalSubwordCount_append_sub_le_fib_of_length_eq w a hw hn

end PalindromesAndScatteredSubwords

end Papers.arxiv_2504_04087
