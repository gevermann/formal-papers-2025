module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21950.CentralWordConstruction

/-!
# Figures and Running Examples of Balanced Nontransitive Dice and Words

Formalizes all concrete dice figures, Steinhaus–Trybula words, central-word examples, and
adjacent-transposition examples from Joshua E. Rooney, *Winning Probabilities of Balanced and
Nontransitive $n$-tuples of Dice* (`arXiv:2505.21950v1`), under standard Lean axioms:

1. **Classical Efron dice**: the 4-tuple of 6-sided multiset dice
   `efronDice`, verifying balance, nontransitivity, and common winning probability `2 / 3`.
2. **Modified Efron dice**: Steinhaus–Trybula realization `modEfronDice`,
   word `modEfronWord`, exact win counts `24`, balance, nontransitivity, and winning probability
   `2 / 3`.
3. **First balanced nontransitive triple**: `firstBalNontranDice` and
   `firstBalNontranWord` with winning probability `5 / 9`.
4. **Second balanced nontransitive triple**: `secondBalNontranDice` and
   central word `secondBalNontranWord` of type `(2, 3, 0)` with winning probability `3 / 5`.
5. **Five-tuple central word and transposition examples**:
   `fiveTupleCentralWord` of type `(1, 1, 1, 1, 0)` and the three adjacent-transposition words on
   `transpoBaseWord` illustrating Cases 1–3 of `wordCyclicCount`.

## Source correspondence

- `bndice-winnings.tex:75-124`: `efronDice`, `efronDice_sides`,
  `efronDice_winProb`, `efronDice_isBalancedNontransitive`, `efronDice_tupleWinProb`.
- `bndice-winnings.tex:171-220, 330`: `modEfronDice`, `modEfronWord`,
  `modEfronDice_isSteinhausTrybula`, `modEfronDice_eq_wordToDice`, `modEfronWord_counts`,
  `modEfronDice_isBalancedNontransitive`, `modEfronDice_winProb`.
- `bndice-winnings.tex:229, 233-271`: `firstBalNontranDice`,
  `firstBalNontranWord`, `firstBalNontranDice_isSteinhausTrybula`,
  `firstBalNontranDice_eq_wordToDice`, `firstBalNontranDice_isBalancedNontransitive`,
  `firstBalNontranDice_winProb`.
- `bndice-winnings.tex:231, 273-307, 319`: `secondBalNontranDice`,
  `secondBalNontranWord`, `secondBalNontranDice_isSteinhausTrybula`,
  `secondBalNontranDice_eq_wordToDice`, `secondBalNontranWord_isCentral`,
  `secondBalNontranDice_isBalancedNontransitive`, `secondBalNontranDice_winProb`.
- `bndice-winnings.tex:319`: `fiveTupleCentralWord`, `fiveTupleCentralWord_isCentral`.
- `bndice-winnings.tex:448-455`: `transpoBaseWord`, `transpoCase1Word`,
  `transpoCase2Word`, `transpoCase3Word`, and exact `wordCyclicCount` lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21950

open PaperLib.ProbabilityTheory

/-! ### Private Decidable Evaluator for `wordWinCount` -/

section Evaluator

private def listWordWinCount {n : ℕ} (σ : List (Fin n)) (α β : Fin n) : ℕ :=
  match σ with
  | [] => 0
  | x :: xs => listWordWinCount xs α β + if x = α then xs.count β else 0

private lemma wordWinCount_eq_listWordWinCount {n : ℕ} (σ : List (Fin n)) (α β : Fin n) :
    wordWinCount σ α β = listWordWinCount σ α β := by
  induction σ with
  | nil => simp [listWordWinCount]
  | cons x xs ih => simp [listWordWinCount, ih]

private lemma wordCyclicCount_eq_listWordWinCount {n : ℕ} (σ : List (Fin n)) (i : Fin n) :
    wordCyclicCount σ i = listWordWinCount σ i (diceCyclicNext i) := by
  rw [wordCyclicCount_def, wordWinCount_eq_listWordWinCount]

end Evaluator

/-! ### Classical Efron Dice -/

section EfronDice

/-- Classical 4-tuple of 6-sided Efron dice over `ℕ` with repeated face labels
`[0, 0, 4, 4, 4, 4]`, `[1, 1, 1, 5, 5, 5]`, `[2, 2, 2, 2, 6, 6]`, and `[3, 3, 3, 3, 3, 3]`. -/
def efronDice : Fin 4 → MultisetDie ℕ
  | ⟨0, _⟩ => ⟨Multiset.ofList [0, 0, 4, 4, 4, 4], by decide⟩
  | ⟨1, _⟩ => ⟨Multiset.ofList [1, 1, 1, 5, 5, 5], by decide⟩
  | ⟨2, _⟩ => ⟨Multiset.ofList [2, 2, 2, 2, 6, 6], by decide⟩
  | ⟨3, _⟩ => ⟨Multiset.ofList [3, 3, 3, 3, 3, 3], by decide⟩

/-- Unfolding formula for the face multiset of `efronDice i`. -/
theorem efronDice_faces (i : Fin 4) :
    (efronDice i).faces = match i with
      | ⟨0, _⟩ => Multiset.ofList [0, 0, 4, 4, 4, 4]
      | ⟨1, _⟩ => Multiset.ofList [1, 1, 1, 5, 5, 5]
      | ⟨2, _⟩ => Multiset.ofList [2, 2, 2, 2, 6, 6]
      | ⟨3, _⟩ => Multiset.ofList [3, 3, 3, 3, 3, 3] := by
  fin_cases i <;> rfl

/-- Every die in `efronDice` has `6` sides (counting multiplicity). -/
@[simp]
theorem efronDice_sides (i : Fin 4) : (efronDice i).sides = 6 := by
  rw [MultisetDie.sides_def]
  fin_cases i <;> decide

/-- Each die in `efronDice` beats its cyclic successor with winning probability `2 / 3`. -/
theorem efronDice_winProb (i : Fin 4) :
    (efronDice i).winProb (efronDice (diceCyclicNext i)) = 2 / 3 := by
  have hcard :
      (((efronDice i).faces ×ˢ (efronDice (diceCyclicNext i)).faces).filter
        fun p ↦ p.1 < p.2).card = 24 := by
    fin_cases i <;> decide
  have hsides : (efronDice i).sides * (efronDice (diceCyclicNext i)).sides = 36 := by
    rw [efronDice_sides, efronDice_sides]
  rw [MultisetDie.winProb_eq_card_div, hcard, hsides]
  norm_num

/-- `efronDice` yields a balanced nontransitive 4-tuple of probability mass functions. -/
theorem efronDice_isBalancedNontransitive :
    IsBalancedNontransitivePMFTuple fun i ↦ (efronDice i).toPMF := by
  rw [isBalancedNontransitivePMFTuple_iff, isBalancedPMFTuple_iff, isNontransitivePMFTuple_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← MultisetDie.winProb_def, efronDice_winProb i, ← MultisetDie.winProb_def,
      efronDice_winProb j]
  · rw [← MultisetDie.winProb_def, efronDice_winProb i]
    norm_num

/-- The common cyclic winning probability of `efronDice` equals `2 / 3`. -/
@[simp]
theorem efronDice_tupleWinProb : tupleWinProb (fun i ↦ (efronDice i).toPMF) = 2 / 3 := by
  rw [efronDice_isBalancedNontransitive.1.tupleWinProb_eq 0, ← MultisetDie.winProb_def,
    efronDice_winProb 0]

end EfronDice

/-! ### Modified Efron Dice -/

section ModEfronDice

/-- Steinhaus–Trybula normalization of the Efron dice on `{1, ..., 24}`:
`{1, 2, 16, 17, 18, 19}`, `{3, 4, 5, 20, 21, 22}`, `{6, 7, 8, 9, 23, 24}`,
and `{10, 11, 12, 13, 14, 15}`. -/
def modEfronDice : Fin 4 → UniformDie ℕ
  | ⟨0, _⟩ => ⟨{1, 2, 16, 17, 18, 19}, by simp⟩
  | ⟨1, _⟩ => ⟨{3, 4, 5, 20, 21, 22}, by simp⟩
  | ⟨2, _⟩ => ⟨{6, 7, 8, 9, 23, 24}, by simp⟩
  | ⟨3, _⟩ => ⟨{10, 11, 12, 13, 14, 15}, by simp⟩

/-- Unfolding formula for the face set of `modEfronDice i`. -/
theorem modEfronDice_faces (i : Fin 4) :
    (modEfronDice i).faces = match i with
      | ⟨0, _⟩ => {1, 2, 16, 17, 18, 19}
      | ⟨1, _⟩ => {3, 4, 5, 20, 21, 22}
      | ⟨2, _⟩ => {6, 7, 8, 9, 23, 24}
      | ⟨3, _⟩ => {10, 11, 12, 13, 14, 15} := by
  fin_cases i <;> rfl

/-- Steinhaus–Trybula word for the modified Efron dice:
`A_1^2 A_2^3 A_3^4 A_4^6 A_1^4 A_2^3 A_3^2`. -/
def modEfronWord : List (Fin 4) :=
  [0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 2, 2]

/-- Unfolding formula for `modEfronWord`. -/
theorem modEfronWord_def :
    modEfronWord =
      [0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 2, 2] := by
  rfl

/-- Every letter occurs positively in `modEfronWord`. -/
theorem modEfronWord_count_pos (α : Fin 4) : 0 < modEfronWord.count α := by
  fin_cases α <;> decide

/-- `wordToDice modEfronWord _` coincides with `modEfronDice`. -/
theorem modEfronDice_eq_wordToDice
    (h : ∀ α : Fin 4, 0 < modEfronWord.count α := modEfronWord_count_pos) :
    wordToDice modEfronWord h = modEfronDice := by
  funext α
  apply UniformDie.ext
  rw [faces_wordToDice]
  fin_cases α <;> decide

/-- `modEfronDice` satisfies the Steinhaus–Trybula disjoint consecutive faces condition. -/
theorem modEfronDice_isSteinhausTrybula : IsSteinhausTrybulaDice modEfronDice :=
  modEfronDice_eq_wordToDice modEfronWord_count_pos ▸
    wordToDice_isSteinhausTrybulaDice modEfronWord modEfronWord_count_pos

/-- Pairwise dominance counts `N_σ(A_1 < A_2) = 24` and `N_σ(A_2 < A_3) = 24` for
`modEfronWord`. -/
theorem modEfronWord_counts :
    wordWinCount modEfronWord 0 1 = 24 ∧ wordWinCount modEfronWord 1 2 = 24 := by
  rw [wordWinCount_eq_listWordWinCount, wordWinCount_eq_listWordWinCount]
  decide

private lemma modEfronWord_winProb (i : Fin 4) :
    wordWinProb modEfronWord i (diceCyclicNext i) = 2 / 3 := by
  have hcnt : listWordWinCount modEfronWord i (diceCyclicNext i) = 24 := by
    fin_cases i <;> decide
  have hs₁ : modEfronWord.count i = 6 := by fin_cases i <;> decide
  have hs₂ : modEfronWord.count (diceCyclicNext i) = 6 := by fin_cases i <;> decide
  rw [wordWinProb_def, wordWinCount_eq_listWordWinCount, hcnt, hs₁, hs₂]
  norm_num

/-- `modEfronDice` is a balanced nontransitive 4-tuple of uniform dice. -/
theorem modEfronDice_isBalancedNontransitive : IsBalancedNontransitiveDice modEfronDice := by
  rw [← modEfronDice_eq_wordToDice modEfronWord_count_pos,
    isBalancedNontransitiveDice_wordToDice_iff, isBalancedNontransitiveWord_iff,
    isBalancedWord_iff, isNontransitiveWord_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [modEfronWord_winProb i, modEfronWord_winProb j]
  · rw [modEfronWord_winProb i]
    norm_num

/-- The common cyclic winning probability of `modEfronDice` equals `2 / 3`. -/
@[simp]
theorem modEfronDice_winProb : diceWinProb modEfronDice = 2 / 3 := by
  rw [← modEfronDice_eq_wordToDice modEfronWord_count_pos, diceWinProb_wordToDice (by omega)]
  exact modEfronWord_winProb ⟨0, by omega⟩

end ModEfronDice

/-! ### First Balanced Nontransitive Triple -/

section FirstBalNontranEx

/-- First balanced nontransitive triple of 6-sided Steinhaus–Trybula dice on `{1, ..., 18}`:
`{3, 4, 11, 12, 13, 14}`, `{5, 6, 7, 8, 15, 16}`, and `{1, 2, 9, 10, 17, 18}`. -/
def firstBalNontranDice : Fin 3 → UniformDie ℕ
  | ⟨0, _⟩ => ⟨{3, 4, 11, 12, 13, 14}, by simp⟩
  | ⟨1, _⟩ => ⟨{5, 6, 7, 8, 15, 16}, by simp⟩
  | ⟨2, _⟩ => ⟨{1, 2, 9, 10, 17, 18}, by simp⟩

/-- Unfolding formula for the face set of `firstBalNontranDice i`. -/
theorem firstBalNontranDice_faces (i : Fin 3) :
    (firstBalNontranDice i).faces = match i with
      | ⟨0, _⟩ => {3, 4, 11, 12, 13, 14}
      | ⟨1, _⟩ => {5, 6, 7, 8, 15, 16}
      | ⟨2, _⟩ => {1, 2, 9, 10, 17, 18} := by
  fin_cases i <;> rfl

/-- Steinhaus–Trybula word for `firstBalNontranDice`:
`A_3^2 A_1^2 A_2^4 A_3^2 A_1^4 A_2^2 A_3^2`. -/
def firstBalNontranWord : List (Fin 3) :=
  [2, 2, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2]

/-- Unfolding formula for `firstBalNontranWord`. -/
theorem firstBalNontranWord_def :
    firstBalNontranWord = [2, 2, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2] := by
  rfl

/-- Every letter occurs positively in `firstBalNontranWord`. -/
theorem firstBalNontranWord_count_pos (α : Fin 3) : 0 < firstBalNontranWord.count α := by
  fin_cases α <;> decide

/-- `wordToDice firstBalNontranWord _` coincides with `firstBalNontranDice`. -/
theorem firstBalNontranDice_eq_wordToDice
    (h : ∀ α : Fin 3, 0 < firstBalNontranWord.count α := firstBalNontranWord_count_pos) :
    wordToDice firstBalNontranWord h = firstBalNontranDice := by
  funext α
  apply UniformDie.ext
  rw [faces_wordToDice]
  fin_cases α <;> decide

/-- `firstBalNontranDice` satisfies the Steinhaus–Trybula condition. -/
theorem firstBalNontranDice_isSteinhausTrybula : IsSteinhausTrybulaDice firstBalNontranDice :=
  firstBalNontranDice_eq_wordToDice firstBalNontranWord_count_pos ▸
    wordToDice_isSteinhausTrybulaDice firstBalNontranWord firstBalNontranWord_count_pos

private lemma firstBalNontranWord_winProb (i : Fin 3) :
    wordWinProb firstBalNontranWord i (diceCyclicNext i) = 5 / 9 := by
  have hcnt : listWordWinCount firstBalNontranWord i (diceCyclicNext i) = 20 := by
    fin_cases i <;> decide
  have hs₁ : firstBalNontranWord.count i = 6 := by fin_cases i <;> decide
  have hs₂ : firstBalNontranWord.count (diceCyclicNext i) = 6 := by fin_cases i <;> decide
  rw [wordWinProb_def, wordWinCount_eq_listWordWinCount, hcnt, hs₁, hs₂]
  norm_num

/-- `firstBalNontranDice` is a balanced nontransitive 3-tuple of uniform dice. -/
theorem firstBalNontranDice_isBalancedNontransitive :
    IsBalancedNontransitiveDice firstBalNontranDice := by
  rw [← firstBalNontranDice_eq_wordToDice firstBalNontranWord_count_pos,
    isBalancedNontransitiveDice_wordToDice_iff, isBalancedNontransitiveWord_iff,
    isBalancedWord_iff, isNontransitiveWord_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [firstBalNontranWord_winProb i, firstBalNontranWord_winProb j]
  · rw [firstBalNontranWord_winProb i]
    norm_num

/-- The common cyclic winning probability of `firstBalNontranDice` equals `5 / 9`. -/
@[simp]
theorem firstBalNontranDice_winProb : diceWinProb firstBalNontranDice = 5 / 9 := by
  rw [← firstBalNontranDice_eq_wordToDice firstBalNontranWord_count_pos,
    diceWinProb_wordToDice (by omega)]
  exact firstBalNontranWord_winProb ⟨0, by omega⟩

end FirstBalNontranEx

/-! ### Second Balanced Nontransitive Triple -/

section SecondBalNontranEx

/-- Second balanced nontransitive triple of Steinhaus–Trybula dice on `{1, ..., 14}` with side
counts `(5, 5, 4)`: `{1, 3, 10, 11, 12}`, `{2, 4, 5, 13, 14}`, and `{6, 7, 8, 9}`. -/
def secondBalNontranDice : Fin 3 → UniformDie ℕ
  | ⟨0, _⟩ => ⟨{1, 3, 10, 11, 12}, by simp⟩
  | ⟨1, _⟩ => ⟨{2, 4, 5, 13, 14}, by simp⟩
  | ⟨2, _⟩ => ⟨{6, 7, 8, 9}, by simp⟩

/-- Unfolding formula for the face set of `secondBalNontranDice i`. -/
theorem secondBalNontranDice_faces (i : Fin 3) :
    (secondBalNontranDice i).faces = match i with
      | ⟨0, _⟩ => {1, 3, 10, 11, 12}
      | ⟨1, _⟩ => {2, 4, 5, 13, 14}
      | ⟨2, _⟩ => {6, 7, 8, 9} := by
  fin_cases i <;> rfl

/-- Central Steinhaus–Trybula word for `secondBalNontranDice`:
`A_1 A_2 A_1 A_2^2 A_3^4 A_1^3 A_2^2`. -/
def secondBalNontranWord : List (Fin 3) :=
  [0, 1, 0, 1, 1, 2, 2, 2, 2, 0, 0, 0, 1, 1]

/-- Unfolding formula for `secondBalNontranWord`. -/
theorem secondBalNontranWord_def :
    secondBalNontranWord = [0, 1, 0, 1, 1, 2, 2, 2, 2, 0, 0, 0, 1, 1] := by
  rfl

/-- Every letter occurs positively in `secondBalNontranWord`. -/
theorem secondBalNontranWord_count_pos (α : Fin 3) : 0 < secondBalNontranWord.count α := by
  fin_cases α <;> decide

/-- `wordToDice secondBalNontranWord _` coincides with `secondBalNontranDice`. -/
theorem secondBalNontranDice_eq_wordToDice
    (h : ∀ α : Fin 3, 0 < secondBalNontranWord.count α := secondBalNontranWord_count_pos) :
    wordToDice secondBalNontranWord h = secondBalNontranDice := by
  funext α
  apply UniformDie.ext
  rw [faces_wordToDice]
  fin_cases α <;> decide

/-- `secondBalNontranDice` satisfies the Steinhaus–Trybula condition. -/
theorem secondBalNontranDice_isSteinhausTrybula : IsSteinhausTrybulaDice secondBalNontranDice :=
  secondBalNontranDice_eq_wordToDice secondBalNontranWord_count_pos ▸
    wordToDice_isSteinhausTrybulaDice secondBalNontranWord secondBalNontranWord_count_pos

/-- `secondBalNontranWord` is a central word of type `(2, 3, 0)`. -/
theorem secondBalNontranWord_isCentral :
    IsCentralWordOfType (by omega) secondBalNontranWord ![2, 3, 0] := by
  rw [isCentralWordOfType_iff, lastLetter_def]
  refine ⟨[0, 1, 0, 1, 1], [0, 0, 0, 1, 1], 4, by omega, by decide, by decide, by decide, ?_⟩
  intro α hα
  fin_cases α
  · decide
  · decide
  · exact absurd rfl hα

private lemma secondBalNontranWord_winProb (i : Fin 3) :
    wordWinProb secondBalNontranWord i (diceCyclicNext i) = 3 / 5 := by
  have hratio :
      listWordWinCount secondBalNontranWord i (diceCyclicNext i) * 5 =
        3 * (secondBalNontranWord.count i * secondBalNontranWord.count (diceCyclicNext i)) := by
    fin_cases i <;> decide
  have hpos :
      0 < secondBalNontranWord.count i * secondBalNontranWord.count (diceCyclicNext i) := by
    fin_cases i <;> decide
  rw [wordWinProb_def, wordWinCount_eq_listWordWinCount,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne') (by norm_num)]
  exact_mod_cast hratio

/-- `secondBalNontranDice` is a balanced nontransitive 3-tuple of uniform dice. -/
theorem secondBalNontranDice_isBalancedNontransitive :
    IsBalancedNontransitiveDice secondBalNontranDice := by
  rw [← secondBalNontranDice_eq_wordToDice secondBalNontranWord_count_pos,
    isBalancedNontransitiveDice_wordToDice_iff, isBalancedNontransitiveWord_iff,
    isBalancedWord_iff, isNontransitiveWord_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [secondBalNontranWord_winProb i, secondBalNontranWord_winProb j]
  · rw [secondBalNontranWord_winProb i]
    norm_num

/-- The common cyclic winning probability of `secondBalNontranDice` equals `3 / 5`. -/
@[simp]
theorem secondBalNontranDice_winProb : diceWinProb secondBalNontranDice = 3 / 5 := by
  rw [← secondBalNontranDice_eq_wordToDice secondBalNontranWord_count_pos,
    diceWinProb_wordToDice (by omega)]
  exact secondBalNontranWord_winProb ⟨0, by omega⟩

end SecondBalNontranEx

/-! ### Five-Tuple Central Word and Adjacent Transposition Examples -/

section CentralAndTranspositionExamples

/-- Five-tuple central word `A_1 A_2 A_3 A_4 A_5 A_4 A_3 A_2 A_1`. -/
def fiveTupleCentralWord : List (Fin 5) :=
  [0, 1, 2, 3, 4, 3, 2, 1, 0]

/-- Unfolding formula for `fiveTupleCentralWord`. -/
theorem fiveTupleCentralWord_def :
    fiveTupleCentralWord = [0, 1, 2, 3, 4, 3, 2, 1, 0] := by
  rfl

/-- `fiveTupleCentralWord` is a central word of type `(1, 1, 1, 1, 0)`. -/
theorem fiveTupleCentralWord_isCentral :
    IsCentralWordOfType (by omega) fiveTupleCentralWord (fun _ ↦ 1) := by
  rw [isCentralWordOfType_iff, lastLetter_def]
  refine ⟨[0, 1, 2, 3], [3, 2, 1, 0], 1, by omega, by decide, by decide, by decide, ?_⟩
  intro α hα
  fin_cases α
  · decide
  · decide
  · decide
  · decide
  · exact absurd rfl hα

/-- Base 4-letter word `A_3 A_1 A_3 A_4 A_3 A_2 A_3` illustrating adjacent transpositions. -/
def transpoBaseWord : List (Fin 4) :=
  [2, 0, 2, 3, 2, 1, 2]

/-- Unfolding formula for `transpoBaseWord`. -/
theorem transpoBaseWord_def : transpoBaseWord = [2, 0, 2, 3, 2, 1, 2] := by rfl

/-- Case 1 transposed word `A_1 A_3^2 A_4 A_3 A_2 A_3`, transposing `A_3 A_1 ↦ A_1 A_3`. -/
def transpoCase1Word : List (Fin 4) :=
  [0, 2, 2, 3, 2, 1, 2]

/-- Unfolding formula for `transpoCase1Word`. -/
theorem transpoCase1Word_def : transpoCase1Word = [0, 2, 2, 3, 2, 1, 2] := by rfl

/-- Case 2 transposed word `A_3 A_1 A_3 A_4 A_2 A_3^2`, transposing `A_3 A_2 ↦ A_2 A_3`. -/
def transpoCase2Word : List (Fin 4) :=
  [2, 0, 2, 3, 1, 2, 2]

/-- Unfolding formula for `transpoCase2Word`. -/
theorem transpoCase2Word_def : transpoCase2Word = [2, 0, 2, 3, 1, 2, 2] := by rfl

/-- Case 3 transposed word `A_3 A_1 A_3 A_4 A_3^2 A_2`, transposing `A_2 A_3 ↦ A_3 A_2`. -/
def transpoCase3Word : List (Fin 4) :=
  [2, 0, 2, 3, 2, 2, 1]

/-- Unfolding formula for `transpoCase3Word`. -/
theorem transpoCase3Word_def : transpoCase3Word = [2, 0, 2, 3, 2, 2, 1] := by rfl

/-- Exact cyclic win counts `q_ℓ` of `transpoBaseWord`. -/
theorem transpoBaseWord_cyclicCounts :
    wordCyclicCount transpoBaseWord 0 = 1 ∧ wordCyclicCount transpoBaseWord 1 = 1 ∧
      wordCyclicCount transpoBaseWord 2 = 2 ∧ wordCyclicCount transpoBaseWord 3 = 0 := by
  simp only [wordCyclicCount_eq_listWordWinCount]
  decide

/-- Case 1 transposition (`A_3 A_1 ↦ A_1 A_3`, outside view) preserves all `wordCyclicCount`
values. -/
theorem transpoCase1Word_cyclicCount (ℓ : Fin 4) :
    wordCyclicCount transpoCase1Word ℓ = wordCyclicCount transpoBaseWord ℓ := by
  have hview : ¬ InView (2 : Fin 4) 0 := by
    rw [inView_iff]
    decide
  simpa [transpoCase1Word, transpoBaseWord] using
    transposition_observation_case1 (n := 4) (by omega) [] [2, 3, 2, 1, 2] (a := 2) (b := 0)
      (by decide) hview ℓ

/-- Exact cyclic win counts `q_ℓ` of `transpoCase1Word`. -/
theorem transpoCase1Word_cyclicCounts :
    wordCyclicCount transpoCase1Word 0 = 1 ∧ wordCyclicCount transpoCase1Word 1 = 1 ∧
      wordCyclicCount transpoCase1Word 2 = 2 ∧ wordCyclicCount transpoCase1Word 3 = 0 := by
  simp only [wordCyclicCount_eq_listWordWinCount]
  decide

/-- Case 2 transposition (`A_3 A_2 ↦ A_2 A_3`, predecessor in view) increases `q_1` by `1` and
preserves all other `wordCyclicCount` values. -/
theorem transpoCase2Word_cyclicCount :
    wordCyclicCount transpoCase2Word 1 = wordCyclicCount transpoBaseWord 1 + 1 ∧
      ∀ ℓ : Fin 4, ℓ ≠ 1 →
        wordCyclicCount transpoCase2Word ℓ = wordCyclicCount transpoBaseWord ℓ := by
  simpa [transpoCase2Word, transpoBaseWord] using
    transposition_observation_case2 (n := 4) (by omega) [2, 0, 2, 3] [2] (a := 2) (b := 1)
      (by decide)

/-- Exact cyclic win counts `q_ℓ` of `transpoCase2Word`. -/
theorem transpoCase2Word_cyclicCounts :
    wordCyclicCount transpoCase2Word 0 = 1 ∧ wordCyclicCount transpoCase2Word 1 = 2 ∧
      wordCyclicCount transpoCase2Word 2 = 2 ∧ wordCyclicCount transpoCase2Word 3 = 0 := by
  simp only [wordCyclicCount_eq_listWordWinCount]
  decide

/-- Case 3 transposition (`A_2 A_3 ↦ A_3 A_2`, successor in view) decreases `q_1` by `1` and
preserves all other `wordCyclicCount` values. -/
theorem transpoCase3Word_cyclicCount :
    wordCyclicCount transpoCase3Word 1 + 1 = wordCyclicCount transpoBaseWord 1 ∧
      ∀ ℓ : Fin 4, ℓ ≠ 1 →
        wordCyclicCount transpoCase3Word ℓ = wordCyclicCount transpoBaseWord ℓ := by
  simpa [transpoCase3Word, transpoBaseWord] using
    transposition_observation_case3 (n := 4) (by omega) [2, 0, 2, 3, 2] [] (a := 1) (b := 2)
      (by decide)

/-- Exact cyclic win counts `q_ℓ` of `transpoCase3Word`. -/
theorem transpoCase3Word_cyclicCounts :
    wordCyclicCount transpoCase3Word 0 = 1 ∧ wordCyclicCount transpoCase3Word 1 = 0 ∧
      wordCyclicCount transpoCase3Word 2 = 2 ∧ wordCyclicCount transpoCase3Word 3 = 0 := by
  simp only [wordCyclicCount_eq_listWordWinCount]
  decide

end CentralAndTranspositionExamples

end Papers.arxiv_2505_21950
