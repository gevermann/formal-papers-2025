module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M. Hernandez-Suarez, Osval A.
   Montesinos-López, "Statistical comparison of Hidden Markov Models via Fragment Analysis",
   arXiv:2504.21046 (v1), https://arxiv.org/abs/2504.21046v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21046.Defs

/-!
# Empirical Candidate Hidden Markov Models (Section 5 & Appendix A)

Exact rational definitions, row-sum analyses, row-normalized stochastic matrices, and real-valued
instantiations for the two candidate Hidden Markov Models fitted to discretized $\mathrm{O}_3$ air
quality data in Section 5 and Appendix A.1–A.2 of Carlos M. Hernandez-Suarez and Osval A.
Montesinos-López, *Statistical Comparison of Hidden Markov Models via Fragment Analysis*
(`arXiv:2504.21046v1`), verified under standard Lean axioms:

- **Appendix A.1 (Model 1, $3 \times 3$)**: `Papers.arxiv_2504_21046.appendixP1`,
  `Papers.arxiv_2504_21046.appendixS1`, `Papers.arxiv_2504_21046.appendixP1_isStochasticMatrix`,
  `Papers.arxiv_2504_21046.appendixS1_row_sums`, `Papers.arxiv_2504_21046.appendixS1Normalized`,
  `Papers.arxiv_2504_21046.appendixS1Normalized_isStochasticMatrix`.
- **Appendix A.2 (Model 2, $4 \times 3$)**: `Papers.arxiv_2504_21046.appendixP2`,
  `Papers.arxiv_2504_21046.appendixS2`, `Papers.arxiv_2504_21046.appendixP2_row_sums`,
  `Papers.arxiv_2504_21046.appendixS2_row_sums`, `Papers.arxiv_2504_21046.appendixP2Normalized`,
  `Papers.arxiv_2504_21046.appendixS2Normalized`,
  `Papers.arxiv_2504_21046.appendixP2Normalized_isStochasticMatrix`,
  `Papers.arxiv_2504_21046.appendixS2Normalized_isStochasticMatrix`.
- **Real stochastic instantiation**: `Papers.arxiv_2504_21046.appendixP1Real`,
  `Papers.arxiv_2504_21046.appendixS1NormalizedReal`,
  `Papers.arxiv_2504_21046.appendixP2NormalizedReal`,
  `Papers.arxiv_2504_21046.appendixS2NormalizedReal`, concrete initial distributions
  `uniformInit3` / `uniformInit4`, and non-degenerate fragment likelihood evaluations.

## Source correspondence

`HMM_fragments.tex` (`arXiv:2504.21046v1`), Section 5 and
Appendix A.1–A.2 (`\mathbf{P}_1`, `\mathbf{S}_1`, `\mathbf{P}_2`, `\mathbf{S}_2`). Due to
6-decimal rounding in the published tables, row $2$ of $\mathbf{S}_1$ and row $0$ of
$\mathbf{S}_2$ sum to $1000001/1000000$, while row $0$ of $\mathbf{P}_2$ and row $1$ of
$\mathbf{S}_2$ sum to $999999/1000000$; dividing each row by its positive rational row sum yields
exact stochastic matrices (`ProbabilityTheory.IsStochasticMatrix`).
-/

public section

open Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2504_21046

section PrivateHelpers

private lemma isStochasticMatrix_of_div_rowSum {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ}
    (hnonneg : ∀ i j, 0 ≤ M i j) (hpos : ∀ i, 0 < ∑ k, M i k) :
    IsStochasticMatrix (Matrix.of fun i j ↦ M i j / ∑ k, M i k) := by
  refine ⟨fun i j ↦ div_nonneg (hnonneg i j) (le_of_lt (hpos i)), fun i ↦ ?_⟩
  simp only [Matrix.of_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (hpos i))

private lemma isStochasticMatrix_map_ratCast {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ}
    (hM : IsStochasticMatrix M) :
    IsStochasticMatrix (M.map (Rat.cast : ℚ → ℝ)) := by
  refine ⟨fun i j ↦ Rat.cast_nonneg.mpr (hM.nonneg i j), fun i ↦ ?_⟩
  simp only [Matrix.map_apply, ← Rat.cast_sum, hM.row_sum i, Rat.cast_one]

end PrivateHelpers

section AppendixModel1

/-- Appendix A.1 Model 1 ($3 \times 3$) rational transition matrix $\mathbf{P}_1$. -/
@[expose]
def appendixP1 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1532 / 1000000 | 0, 1 => 998364 / 1000000 | 0, 2 => 104 / 1000000
    | 1, 0 => 915998 / 1000000 | 1, 1 => 14236 / 1000000 | 1, 2 => 69766 / 1000000
    | 2, 0 => 27333 / 1000000 | 2, 1 => 14714 / 1000000 | 2, 2 => 957953 / 1000000

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixP1`. -/
lemma appendixP1_def :
    appendixP1 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1532 / 1000000 | 0, 1 => 998364 / 1000000 | 0, 2 => 104 / 1000000
      | 1, 0 => 915998 / 1000000 | 1, 1 => 14236 / 1000000 | 1, 2 => 69766 / 1000000
      | 2, 0 => 27333 / 1000000 | 2, 1 => 14714 / 1000000 | 2, 2 => 957953 / 1000000 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixP1`. -/
@[simp, grind =]
lemma appendixP1_apply (i j : Fin 3) :
    appendixP1 i j = match i, j with
      | 0, 0 => 1532 / 1000000 | 0, 1 => 998364 / 1000000 | 0, 2 => 104 / 1000000
      | 1, 0 => 915998 / 1000000 | 1, 1 => 14236 / 1000000 | 1, 2 => 69766 / 1000000
      | 2, 0 => 27333 / 1000000 | 2, 1 => 14714 / 1000000 | 2, 2 => 957953 / 1000000 := rfl

/-- Entrywise nonnegativity of `Papers.arxiv_2504_21046.appendixP1`. -/
lemma appendixP1_nonneg (i j : Fin 3) : 0 ≤ appendixP1 i j := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Each row of `Papers.arxiv_2504_21046.appendixP1` sums exactly to $1$. -/
lemma appendixP1_row_sum (i : Fin 3) : ∑ j, appendixP1 i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `Papers.arxiv_2504_21046.appendixP1` is an exact rational row-stochastic matrix. -/
theorem appendixP1_isStochasticMatrix : IsStochasticMatrix appendixP1 :=
  ⟨appendixP1_nonneg, appendixP1_row_sum⟩

/-- Appendix A.1 Model 1 ($3 \times 3$) rational emission matrix $\mathbf{S}_1$. -/
@[expose]
def appendixS1 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 611939 / 1000000 | 0, 1 => 383932 / 1000000 | 0, 2 => 4129 / 1000000
    | 1, 0 => 597684 / 1000000 | 1, 1 => 390171 / 1000000 | 1, 2 => 12145 / 1000000
    | 2, 0 => 9617 / 1000000 | 2, 1 => 269177 / 1000000 | 2, 2 => 721207 / 1000000

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS1`. -/
lemma appendixS1_def :
    appendixS1 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 611939 / 1000000 | 0, 1 => 383932 / 1000000 | 0, 2 => 4129 / 1000000
      | 1, 0 => 597684 / 1000000 | 1, 1 => 390171 / 1000000 | 1, 2 => 12145 / 1000000
      | 2, 0 => 9617 / 1000000 | 2, 1 => 269177 / 1000000 | 2, 2 => 721207 / 1000000 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS1`. -/
@[simp, grind =]
lemma appendixS1_apply (i j : Fin 3) :
    appendixS1 i j = match i, j with
      | 0, 0 => 611939 / 1000000 | 0, 1 => 383932 / 1000000 | 0, 2 => 4129 / 1000000
      | 1, 0 => 597684 / 1000000 | 1, 1 => 390171 / 1000000 | 1, 2 => 12145 / 1000000
      | 2, 0 => 9617 / 1000000 | 2, 1 => 269177 / 1000000 | 2, 2 => 721207 / 1000000 := rfl

/-- Entrywise nonnegativity of `Papers.arxiv_2504_21046.appendixS1`. -/
lemma appendixS1_nonneg (i j : Fin 3) : 0 ≤ appendixS1 i j := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact row sums of `Papers.arxiv_2504_21046.appendixS1`: rows $0$ and $1$ sum to $1$,
while row $2$ sums to $1000001 / 1000000$ due to 6-decimal rounding. -/
theorem appendixS1_row_sums :
    (∑ j, appendixS1 0 j = 1) ∧
    (∑ j, appendixS1 1 j = 1) ∧
    (∑ j, appendixS1 2 j = 1000001 / 1000000) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Every row of `Papers.arxiv_2504_21046.appendixS1` has strictly positive sum. -/
lemma appendixS1_row_sum_pos (i : Fin 3) : 0 < ∑ j, appendixS1 i j := by
  rcases appendixS1_row_sums with ⟨h0, h1, h2⟩
  fin_cases i
  · change 0 < ∑ j, appendixS1 0 j; rw [h0]; norm_num
  · change 0 < ∑ j, appendixS1 1 j; rw [h1]; norm_num
  · change 0 < ∑ j, appendixS1 2 j; rw [h2]; norm_num

/-- Row-normalized rational emission matrix $\widetilde{\mathbf{S}}_1$ obtained by dividing
each row of `Papers.arxiv_2504_21046.appendixS1` by its exact row sum. -/
@[expose]
def appendixS1Normalized : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ appendixS1 i j / ∑ k, appendixS1 i k

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS1Normalized`. -/
lemma appendixS1Normalized_def :
    appendixS1Normalized = Matrix.of fun i j ↦ appendixS1 i j / ∑ k, appendixS1 i k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS1Normalized`. -/
@[simp, grind =]
lemma appendixS1Normalized_apply (i j : Fin 3) :
    appendixS1Normalized i j = appendixS1 i j / ∑ k, appendixS1 i k := rfl

/-- `Papers.arxiv_2504_21046.appendixS1Normalized` is an exact rational stochastic matrix. -/
theorem appendixS1Normalized_isStochasticMatrix : IsStochasticMatrix appendixS1Normalized :=
  isStochasticMatrix_of_div_rowSum appendixS1_nonneg appendixS1_row_sum_pos

end AppendixModel1

section AppendixModel2

/-- Appendix A.2 Model 2 ($4 \times 4$) rational transition matrix $\mathbf{P}_2$. -/
@[expose]
def appendixP2 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 927025 / 1000000 | 0, 1 => 5267 / 1000000
    | 0, 2 => 67344 / 1000000 | 0, 3 => 363 / 1000000
    | 1, 0 => 5510 / 1000000 | 1, 1 => 921437 / 1000000
    | 1, 2 => 68471 / 1000000 | 1, 3 => 4582 / 1000000
    | 2, 0 => 66956 / 1000000 | 2, 1 => 69051 / 1000000
    | 2, 2 => 863918 / 1000000 | 2, 3 => 75 / 1000000
    | 3, 0 => 145968 / 1000000 | 3, 1 => 120110 / 1000000
    | 3, 2 => 731595 / 1000000 | 3, 3 => 2327 / 1000000

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixP2`. -/
lemma appendixP2_def :
    appendixP2 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 927025 / 1000000 | 0, 1 => 5267 / 1000000
      | 0, 2 => 67344 / 1000000 | 0, 3 => 363 / 1000000
      | 1, 0 => 5510 / 1000000 | 1, 1 => 921437 / 1000000
      | 1, 2 => 68471 / 1000000 | 1, 3 => 4582 / 1000000
      | 2, 0 => 66956 / 1000000 | 2, 1 => 69051 / 1000000
      | 2, 2 => 863918 / 1000000 | 2, 3 => 75 / 1000000
      | 3, 0 => 145968 / 1000000 | 3, 1 => 120110 / 1000000
      | 3, 2 => 731595 / 1000000 | 3, 3 => 2327 / 1000000 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixP2`. -/
@[simp, grind =]
lemma appendixP2_apply (i j : Fin 4) :
    appendixP2 i j = match i, j with
      | 0, 0 => 927025 / 1000000 | 0, 1 => 5267 / 1000000
      | 0, 2 => 67344 / 1000000 | 0, 3 => 363 / 1000000
      | 1, 0 => 5510 / 1000000 | 1, 1 => 921437 / 1000000
      | 1, 2 => 68471 / 1000000 | 1, 3 => 4582 / 1000000
      | 2, 0 => 66956 / 1000000 | 2, 1 => 69051 / 1000000
      | 2, 2 => 863918 / 1000000 | 2, 3 => 75 / 1000000
      | 3, 0 => 145968 / 1000000 | 3, 1 => 120110 / 1000000
      | 3, 2 => 731595 / 1000000 | 3, 3 => 2327 / 1000000 := rfl

/-- Entrywise nonnegativity of `Papers.arxiv_2504_21046.appendixP2`. -/
lemma appendixP2_nonneg (i j : Fin 4) : 0 ≤ appendixP2 i j := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact row sums of `Papers.arxiv_2504_21046.appendixP2`: row $0$ sums to
$999999 / 1000000$ due to 6-decimal rounding, while rows $1$–$3$ sum to $1$. -/
theorem appendixP2_row_sums :
    (∑ j, appendixP2 0 j = 999999 / 1000000) ∧
    (∑ j, appendixP2 1 j = 1) ∧
    (∑ j, appendixP2 2 j = 1) ∧
    (∑ j, appendixP2 3 j = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Every row of `Papers.arxiv_2504_21046.appendixP2` has strictly positive sum. -/
lemma appendixP2_row_sum_pos (i : Fin 4) : 0 < ∑ j, appendixP2 i j := by
  rcases appendixP2_row_sums with ⟨h0, h1, h2, h3⟩
  fin_cases i
  · change 0 < ∑ j, appendixP2 0 j; rw [h0]; norm_num
  · change 0 < ∑ j, appendixP2 1 j; rw [h1]; norm_num
  · change 0 < ∑ j, appendixP2 2 j; rw [h2]; norm_num
  · change 0 < ∑ j, appendixP2 3 j; rw [h3]; norm_num

/-- Row-normalized rational transition matrix $\widetilde{\mathbf{P}}_2$ obtained by dividing
each row of `Papers.arxiv_2504_21046.appendixP2` by its exact row sum. -/
@[expose]
def appendixP2Normalized : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ appendixP2 i j / ∑ k, appendixP2 i k

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixP2Normalized`. -/
lemma appendixP2Normalized_def :
    appendixP2Normalized = Matrix.of fun i j ↦ appendixP2 i j / ∑ k, appendixP2 i k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixP2Normalized`. -/
@[simp, grind =]
lemma appendixP2Normalized_apply (i j : Fin 4) :
    appendixP2Normalized i j = appendixP2 i j / ∑ k, appendixP2 i k := rfl

/-- `Papers.arxiv_2504_21046.appendixP2Normalized` is an exact rational stochastic matrix. -/
theorem appendixP2Normalized_isStochasticMatrix : IsStochasticMatrix appendixP2Normalized :=
  isStochasticMatrix_of_div_rowSum appendixP2_nonneg appendixP2_row_sum_pos

/-- Appendix A.2 Model 2 ($4 \times 3$) rational emission matrix $\mathbf{S}_2$. -/
@[expose]
def appendixS2 : Matrix (Fin 4) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4554 / 1000000 | 0, 1 => 91130 / 1000000 | 0, 2 => 904317 / 1000000
    | 1, 0 => 914271 / 1000000 | 1, 1 => 85396 / 1000000 | 1, 2 => 332 / 1000000
    | 2, 0 => 102241 / 1000000 | 2, 1 => 811204 / 1000000 | 2, 2 => 86555 / 1000000
    | 3, 0 => 353744 / 1000000 | 3, 1 => 646253 / 1000000 | 3, 2 => 3 / 1000000

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS2`. -/
lemma appendixS2_def :
    appendixS2 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4554 / 1000000 | 0, 1 => 91130 / 1000000 | 0, 2 => 904317 / 1000000
      | 1, 0 => 914271 / 1000000 | 1, 1 => 85396 / 1000000 | 1, 2 => 332 / 1000000
      | 2, 0 => 102241 / 1000000 | 2, 1 => 811204 / 1000000 | 2, 2 => 86555 / 1000000
      | 3, 0 => 353744 / 1000000 | 3, 1 => 646253 / 1000000 | 3, 2 => 3 / 1000000 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS2`. -/
@[simp, grind =]
lemma appendixS2_apply (i : Fin 4) (j : Fin 3) :
    appendixS2 i j = match i, j with
      | 0, 0 => 4554 / 1000000 | 0, 1 => 91130 / 1000000 | 0, 2 => 904317 / 1000000
      | 1, 0 => 914271 / 1000000 | 1, 1 => 85396 / 1000000 | 1, 2 => 332 / 1000000
      | 2, 0 => 102241 / 1000000 | 2, 1 => 811204 / 1000000 | 2, 2 => 86555 / 1000000
      | 3, 0 => 353744 / 1000000 | 3, 1 => 646253 / 1000000 | 3, 2 => 3 / 1000000 := rfl

/-- Entrywise nonnegativity of `Papers.arxiv_2504_21046.appendixS2`. -/
lemma appendixS2_nonneg (i : Fin 4) (j : Fin 3) : 0 ≤ appendixS2 i j := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact row sums of `Papers.arxiv_2504_21046.appendixS2`: row $0$ sums to
$1000001 / 1000000$, row $1$ sums to $999999 / 1000000$, and rows $2$–$3$ sum to $1$. -/
theorem appendixS2_row_sums :
    (∑ j, appendixS2 0 j = 1000001 / 1000000) ∧
    (∑ j, appendixS2 1 j = 999999 / 1000000) ∧
    (∑ j, appendixS2 2 j = 1) ∧
    (∑ j, appendixS2 3 j = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Every row of `Papers.arxiv_2504_21046.appendixS2` has strictly positive sum. -/
lemma appendixS2_row_sum_pos (i : Fin 4) : 0 < ∑ j, appendixS2 i j := by
  rcases appendixS2_row_sums with ⟨h0, h1, h2, h3⟩
  fin_cases i
  · change 0 < ∑ j, appendixS2 0 j; rw [h0]; norm_num
  · change 0 < ∑ j, appendixS2 1 j; rw [h1]; norm_num
  · change 0 < ∑ j, appendixS2 2 j; rw [h2]; norm_num
  · change 0 < ∑ j, appendixS2 3 j; rw [h3]; norm_num

/-- Row-normalized rational emission matrix $\widetilde{\mathbf{S}}_2$ obtained by dividing
each row of `Papers.arxiv_2504_21046.appendixS2` by its exact row sum. -/
@[expose]
def appendixS2Normalized : Matrix (Fin 4) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ appendixS2 i j / ∑ k, appendixS2 i k

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS2Normalized`. -/
lemma appendixS2Normalized_def :
    appendixS2Normalized = Matrix.of fun i j ↦ appendixS2 i j / ∑ k, appendixS2 i k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS2Normalized`. -/
@[simp, grind =]
lemma appendixS2Normalized_apply (i : Fin 4) (j : Fin 3) :
    appendixS2Normalized i j = appendixS2 i j / ∑ k, appendixS2 i k := rfl

/-- `Papers.arxiv_2504_21046.appendixS2Normalized` is an exact rational stochastic matrix. -/
theorem appendixS2Normalized_isStochasticMatrix : IsStochasticMatrix appendixS2Normalized :=
  isStochasticMatrix_of_div_rowSum appendixS2_nonneg appendixS2_row_sum_pos

end AppendixModel2

section RealInstantiation

/-- Real-valued cast of Appendix A.1 Model 1 transition matrix `appendixP1`. -/
@[expose]
def appendixP1Real : Matrix (Fin 3) (Fin 3) ℝ :=
  appendixP1.map (Rat.cast : ℚ → ℝ)

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixP1Real`. -/
lemma appendixP1Real_def :
    appendixP1Real = appendixP1.map (Rat.cast : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixP1Real`. -/
@[simp, grind =]
lemma appendixP1Real_apply (i j : Fin 3) :
    appendixP1Real i j = (appendixP1 i j : ℝ) := rfl

/-- Real-valued cast of Appendix A.1 normalized Model 1 emission matrix `appendixS1Normalized`. -/
@[expose]
def appendixS1NormalizedReal : Matrix (Fin 3) (Fin 3) ℝ :=
  appendixS1Normalized.map (Rat.cast : ℚ → ℝ)

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS1NormalizedReal`. -/
lemma appendixS1NormalizedReal_def :
    appendixS1NormalizedReal = appendixS1Normalized.map (Rat.cast : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS1NormalizedReal`. -/
@[simp, grind =]
lemma appendixS1NormalizedReal_apply (i j : Fin 3) :
    appendixS1NormalizedReal i j = (appendixS1Normalized i j : ℝ) := rfl

/-- Real-valued cast of Appendix A.2 normalized Model 2 transition matrix
`appendixP2Normalized`. -/
@[expose]
def appendixP2NormalizedReal : Matrix (Fin 4) (Fin 4) ℝ :=
  appendixP2Normalized.map (Rat.cast : ℚ → ℝ)

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixP2NormalizedReal`. -/
lemma appendixP2NormalizedReal_def :
    appendixP2NormalizedReal = appendixP2Normalized.map (Rat.cast : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixP2NormalizedReal`. -/
@[simp, grind =]
lemma appendixP2NormalizedReal_apply (i j : Fin 4) :
    appendixP2NormalizedReal i j = (appendixP2Normalized i j : ℝ) := rfl

/-- Real-valued cast of Appendix A.2 normalized Model 2 emission matrix
`appendixS2Normalized`. -/
@[expose]
def appendixS2NormalizedReal : Matrix (Fin 4) (Fin 3) ℝ :=
  appendixS2Normalized.map (Rat.cast : ℚ → ℝ)

/-- Definition unfolding for `Papers.arxiv_2504_21046.appendixS2NormalizedReal`. -/
lemma appendixS2NormalizedReal_def :
    appendixS2NormalizedReal = appendixS2Normalized.map (Rat.cast : ℚ → ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.appendixS2NormalizedReal`. -/
@[simp, grind =]
lemma appendixS2NormalizedReal_apply (i : Fin 4) (j : Fin 3) :
    appendixS2NormalizedReal i j = (appendixS2Normalized i j : ℝ) := rfl

/-- `Papers.arxiv_2504_21046.appendixP1Real` is a real row-stochastic matrix. -/
theorem appendixP1Real_isStochasticMatrix : IsStochasticMatrix appendixP1Real :=
  isStochasticMatrix_map_ratCast appendixP1_isStochasticMatrix

/-- `Papers.arxiv_2504_21046.appendixS1NormalizedReal` is a real row-stochastic matrix. -/
theorem appendixS1NormalizedReal_isStochasticMatrix :
    IsStochasticMatrix appendixS1NormalizedReal :=
  isStochasticMatrix_map_ratCast appendixS1Normalized_isStochasticMatrix

/-- `Papers.arxiv_2504_21046.appendixP2NormalizedReal` is a real row-stochastic matrix. -/
theorem appendixP2NormalizedReal_isStochasticMatrix :
    IsStochasticMatrix appendixP2NormalizedReal :=
  isStochasticMatrix_map_ratCast appendixP2Normalized_isStochasticMatrix

/-- `Papers.arxiv_2504_21046.appendixS2NormalizedReal` is a real row-stochastic matrix. -/
theorem appendixS2NormalizedReal_isStochasticMatrix :
    IsStochasticMatrix appendixS2NormalizedReal :=
  isStochasticMatrix_map_ratCast appendixS2Normalized_isStochasticMatrix

/-- Uniform initial distribution on the 3 hidden states of Model 1. -/
@[expose]
noncomputable def uniformInit3 : Fin 3 → ℝ := fun _ ↦ 1 / 3

/-- Definition unfolding for `Papers.arxiv_2504_21046.uniformInit3`. -/
lemma uniformInit3_def : uniformInit3 = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.uniformInit3`. -/
@[simp, grind =]
lemma uniformInit3_apply (i : Fin 3) : uniformInit3 i = 1 / 3 := rfl

/-- Nonnegativity of `Papers.arxiv_2504_21046.uniformInit3`. -/
lemma uniformInit3_nonneg (i : Fin 3) : 0 ≤ uniformInit3 i := by
  simp only [uniformInit3_apply]
  norm_num

/-- Normalization of `Papers.arxiv_2504_21046.uniformInit3`. -/
lemma sum_uniformInit3 : ∑ i, uniformInit3 i = 1 := by
  simp

/-- Uniform initial distribution on the 4 hidden states of Model 2. -/
@[expose]
noncomputable def uniformInit4 : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- Definition unfolding for `Papers.arxiv_2504_21046.uniformInit4`. -/
lemma uniformInit4_def : uniformInit4 = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.uniformInit4`. -/
@[simp, grind =]
lemma uniformInit4_apply (i : Fin 4) : uniformInit4 i = 1 / 4 := rfl

/-- Nonnegativity of `Papers.arxiv_2504_21046.uniformInit4`. -/
lemma uniformInit4_nonneg (i : Fin 4) : 0 ≤ uniformInit4 i := by
  simp only [uniformInit4_apply]
  norm_num

/-- Normalization of `Papers.arxiv_2504_21046.uniformInit4`. -/
lemma sum_uniformInit4 : ∑ i, uniformInit4 i = 1 := by
  simp

/-- Total fragment likelihood normalization on the concrete 3-state Appendix A.1 model. -/
theorem sum_hmmFragmentLikelihood_appendixModel1 (r : ℕ) :
    ∑ s : Fin r → Fin 3,
      hmmFragmentLikelihood uniformInit3 appendixP1Real appendixS1NormalizedReal r s = 1 :=
  sum_hmmFragmentLikelihood_eq_one sum_uniformInit3
    appendixP1Real_isStochasticMatrix appendixS1NormalizedReal_isStochasticMatrix r

/-- Total fragment likelihood normalization on the concrete 4-state Appendix A.2 model. -/
theorem sum_hmmFragmentLikelihood_appendixModel2 (r : ℕ) :
    ∑ s : Fin r → Fin 3,
      hmmFragmentLikelihood uniformInit4 appendixP2NormalizedReal appendixS2NormalizedReal r s =
        1 :=
  sum_hmmFragmentLikelihood_eq_one sum_uniformInit4
    appendixP2NormalizedReal_isStochasticMatrix appendixS2NormalizedReal_isStochasticMatrix r

/-- Concrete length-$1$ fragment likelihood on category $0$ under the 3-state Model 1 is
strictly positive, witnessing non-degeneracy of the 3-state model. -/
theorem hmmFragmentLikelihood_appendixModel1_zero_pos :
    0 < hmmFragmentLikelihood uniformInit3 appendixP1Real appendixS1NormalizedReal 1
      (fun _ ↦ 0) := by
  rw [hmmFragmentLikelihood_succ]
  simp only [hmmForwardVec_zero, vecMul, dotProduct, Fin.sum_univ_three, uniformInit3_apply,
    appendixP1Real_apply, appendixS1NormalizedReal_apply, appendixS1Normalized_apply,
    appendixP1_apply, appendixS1_apply]
  norm_num

/-- Concrete length-$1$ fragment likelihood on category $0$ under the 4-state Model 2 is
strictly positive, witnessing non-degeneracy of the 4-state model. -/
theorem hmmFragmentLikelihood_appendixModel2_zero_pos :
    0 < hmmFragmentLikelihood uniformInit4 appendixP2NormalizedReal appendixS2NormalizedReal 1
      (fun _ ↦ 0) := by
  rw [hmmFragmentLikelihood_succ]
  simp only [hmmForwardVec_zero, vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
    uniformInit4_apply, appendixP2NormalizedReal_apply, appendixS2NormalizedReal_apply,
    appendixP2Normalized_apply, appendixS2Normalized_apply, appendixP2_apply, appendixS2_apply]
  norm_num

/-- The 3-state Model 1 and 4-state Model 2 assign distinct length-$1$ fragment likelihoods to
category $0$, confirming non-triviality of comparing the two empirical models. -/
theorem hmmFragmentLikelihood_appendixModel1_ne_model2_zero :
    hmmFragmentLikelihood uniformInit3 appendixP1Real appendixS1NormalizedReal 1 (fun _ ↦ 0) ≠
      hmmFragmentLikelihood uniformInit4 appendixP2NormalizedReal appendixS2NormalizedReal 1
        (fun _ ↦ 0) := by
  rw [hmmFragmentLikelihood_succ, hmmFragmentLikelihood_succ]
  simp only [hmmForwardVec_zero, vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
    uniformInit3_apply, uniformInit4_apply, appendixP1Real_apply, appendixS1NormalizedReal_apply,
    appendixP2NormalizedReal_apply, appendixS2NormalizedReal_apply, appendixS1Normalized_apply,
    appendixP2Normalized_apply, appendixS2Normalized_apply, appendixP1_apply, appendixS1_apply,
    appendixP2_apply, appendixS2_apply]
  norm_num

end RealInstantiation

end Papers.arxiv_2504_21046
