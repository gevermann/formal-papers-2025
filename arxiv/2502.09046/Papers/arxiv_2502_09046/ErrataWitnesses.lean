module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, "Criteria-Aware Graph Filtering: Extremely Fast Yet
Accurate Multi-Criteria Recommendation", arXiv:2502.09046 (v1), https://arxiv.org/abs/2502.09046v1,
published in WWW '25 (DOI 10.1145/3696410.3714799). Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_09046.CAGF

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Source Statement Counterexamples (`arXiv:2502.09046v1`)

This module constructs explicit finite counterexamples on the genuine matrix and graph-filtering
carriers witnessing five statement discrepancies in the compiled source of Jin-Duk Park, Jaemin Yoo,
and Won-Yong Shin, *"Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate Multi-Criteria
Recommendation"* (`arXiv:2502.09046v1`):

1. **Factor-2 smoothness discrepancy in Eq. (1) (`main.tex:395`)**:
   `Papers.arxiv_2502_09046.err1Adj`, `Papers.arxiv_2502_09046.err1Sig`, and
   `Papers.arxiv_2502_09046.err1_eq1_counterexample` witness that
   $\sum_{i,j} A_{i,j}(x_i - x_j)^2 = 2$ while $\mathbf{x}^{\mathsf{T}} L \mathbf{x} = 1$ on $K_2$
   for both the combinatorial and normalized graph Laplacians.
2. **Dimensional and symmetry discrepancy in Eq. (6) (`\label{gfcf}`, `main.tex:441`)**:
   `Papers.arxiv_2502_09046.gfcfIdealFilterLiteral`, `Papers.arxiv_2502_09046.err2R`,
   `Papers.arxiv_2502_09046.err2Ubar`, and `Papers.arxiv_2502_09046.err2_gfcf_not_symm` witness
   that $D_U^{-1/2} \bar{U}\bar{U}^{\mathsf{T}} D_I^{-1/2}$ is asymmetric (hence cannot be a graph
   filter of any Hermitian matrix) even for a square bipartite graph with top-1 right singular
   vector $\bar{U}$ and strictly positive degrees, whereas
   `Papers.arxiv_2502_09046.gfcfIdealFilter` is symmetric.
3. **Matrix-normalization discrepancy in Eq. (16) (`\label{pref_mat}`, `main.tex:594-600`)**:
   `Papers.arxiv_2502_09046.err3R` and `Papers.arxiv_2502_09046.err3_pref_mat_counterexample`
   witness that neither $X D_X^{-1} X$ nor $X \mathrm{diag}(X\mathbf{1}) X$ yields a row-stochastic
   criterion preference matrix even when $|\mathcal{U}| = C + 1 = 2$, whereas
   `Papers.arxiv_2502_09046.normPrefMat` is row-stochastic.
4. **Hadamard-adjusted low-pass failure for Corollaries 4.1--4.3 (`\label{thm_linear}`, Appendix
C `\label{app:proof}`)**:
   `Papers.arxiv_2502_09046.err4R`, `Papers.arxiv_2502_09046.err4AdjSim`, and
   `Papers.arxiv_2502_09046.err4_not_isKLowPassFilter` witness a connected $3 \times 4$ binary
   rating graph with $s_f = 1/8$ where $L = I - \bar{P}_f$ is not positive semidefinite and all
   three filters (`.linear`, `.inward`, `.outward`) fail
   `Papers.arxiv_2502_09046.IsKLowPassFilter` at cutoff $k = 3$ with strictly positive
   denominator.
5. **Nonzero-count discrepancy in Appendix D (`\label{app:complexity}`, `main.tex:1216`)**:
   `Papers.arxiv_2502_09046.err5_nnz_ne` witnesses on `Papers.arxiv_2502_09046.sampleRatings`
   that $\mathrm{nnz}(R_{\mathrm{MC}}^{\mathsf{T}} R_{\mathrm{MC}}) = 7$ differs from both the
   criterion-user pair count $\mathrm{nnz}(R_{\mathrm{MC}} R_{\mathrm{MC}}^{\mathsf{T}}) = 26$ and
   any user-pair count (bounded by $|\mathcal{U}|^2 = 4$).

## Source correspondence

- Section 2.2, Eq. (1): `err1Adj`, `err1Sig`, `err1_eq1_counterexample`.
- Section 2.3, Eq. (6): `gfcfIdealFilterLiteral`, `err2R`, `err2Ubar`,
  `err2_gfcf_not_symm`.
- Section 3.3.3, Eq. (16): `err3R`, `err3_pref_mat_counterexample`.
- Section 3.3.2 & Appendices A, C: `err4R`, `err4AdjSim`,
  `err4_not_posSemidef`, `err4_not_isKLowPassFilter`.
- Appendix D: `err5_nnz_ne`.

## Formalization Notes

This module contains the formal counterexamples documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2502_09046

noncomputable section

section Witness1Smoothness

/-- Adjacency matrix of the 2-vertex complete graph $K_2$ (symmetric, nonnegative, degree `1`). -/
def err1Adj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Unit indicator graph signal `[1, 0]` on `Fin 2`. -/
def err1Sig : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 0

/-- `err1Adj` is symmetric. -/
theorem err1Adj_isSymm : err1Adj.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [err1Adj]

/-- `err1Adj` is entrywise nonnegative. -/
theorem err1Adj_nonneg (i j : Fin 2) : 0 ≤ err1Adj i j := by
  fin_cases i <;> fin_cases j <;> norm_num [err1Adj]

/-- `graphSmoothness err1Adj err1Sig = 2`. -/
theorem graphSmoothness_err1 : graphSmoothness err1Adj err1Sig = 2 := by
  rw [graphSmoothness_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [err1Adj, err1Sig]

/-- `dotProduct err1Sig (combLaplacian err1Adj *ᵥ err1Sig) = 1`. -/
theorem dotProduct_combLaplacian_err1 :
    dotProduct err1Sig (combLaplacian err1Adj *ᵥ err1Sig) = 1 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, combLaplacian_apply]
  norm_num [err1Adj, err1Sig]

/-- `dotProduct err1Sig (normGraphLaplacian err1Adj *ᵥ err1Sig) = 1`. -/
theorem dotProduct_normGraphLaplacian_err1 :
    dotProduct err1Sig (normGraphLaplacian err1Adj *ᵥ err1Sig) = 1 := by
  have hdeg : ∀ i : Fin 2, (err1Adj *ᵥ 1) i = 1 := fun i ↦ by
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err1Adj]
  rw [normGraphLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hxx : dotProduct err1Sig err1Sig = 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    norm_num [err1Sig]
  have hnorm : dotProduct err1Sig ((invSqrtDiag (err1Adj *ᵥ 1) * err1Adj *
      invSqrtDiag (err1Adj *ᵥ 1)) *ᵥ err1Sig) = 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      invSqrtDiag_def]
    norm_num [err1Adj, err1Sig]
  rw [hxx, hnorm, sub_zero]

/-- Counterexample to Eq. (1) (`main.tex:395`): `S(x) = 2 ≠ 1 = xᵀ L x` for both the
combinatorial and normalized Laplacians on $K_2$, whereas `graphSmoothness = 2 * xᵀ L x`. -/
theorem err1_eq1_counterexample :
    graphSmoothness err1Adj err1Sig ≠ dotProduct err1Sig (combLaplacian err1Adj *ᵥ err1Sig) ∧
      graphSmoothness err1Adj err1Sig ≠
        dotProduct err1Sig (normGraphLaplacian err1Adj *ᵥ err1Sig) := by
  rw [graphSmoothness_err1, dotProduct_combLaplacian_err1, dotProduct_normGraphLaplacian_err1]
  norm_num

end Witness1Smoothness

section Witness2GFCF

/-- Literal expression $D_U^{-1/2} (\bar{U} \bar{U}^{\mathsf{T}}) D_I^{-1/2}$ from Eq. (6)
(`\label{gfcf}`, `main.tex:441`) when $|\mathcal{U}| = |\mathcal{I}|$. -/
def gfcfIdealFilterLiteral {U : Type*} [Fintype U] [DecidableEq U] (R : Matrix U U ℝ) {k : ℕ}
    (Ubar : Matrix U (Fin k) ℝ) : Matrix U U ℝ :=
  invSqrtDiag (R *ᵥ 1) * (Ubar * Ubarᵀ) * invSqrtDiag (1 ᵥ* R)

/-- Square $2 \times 2$ binary rating matrix `[[1, 1], [0, 1]]` with strictly positive user and
item degrees. -/
def err2R : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun u i ↦ if u = 1 ∧ i = 0 then 0 else 1

/-- Top-1 right singular vector $\bar{U} = [1/\sqrt{3}, \sqrt{2}/\sqrt{3}]^{\mathsf{T}}$ of
`normBipartiteMatrix err2R`. -/
def err2Ubar : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (Real.sqrt 3)⁻¹ else Real.sqrt 2 / Real.sqrt 3

/-- `err2R` is entrywise nonnegative. -/
theorem err2R_nonneg (u i : Fin 2) : 0 ≤ err2R u i := by
  fin_cases u <;> fin_cases i <;> norm_num [err2R]

/-- User and item degrees of `err2R` are strictly positive. -/
theorem err2R_degrees :
    (err2R *ᵥ 1) 0 = 2 ∧ (err2R *ᵥ 1) 1 = 1 ∧ (1 ᵥ* err2R) 0 = 1 ∧ (1 ᵥ* err2R) 1 = 2 := by
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.one_apply, mul_one, one_mul,
    Fin.sum_univ_two]
  norm_num [err2R]

/-- `err2Ubar` has unit Euclidean norm (`err2Ubarᵀ * err2Ubar = 1`) and is an eigenvector of
`itemSimMatrix err2R` with eigenvalue `1` (the maximum eigenvalue in `[0, 1]`). -/
theorem err2Ubar_is_top1_singular_vector :
    err2Ubarᵀ * err2Ubar = 1 ∧ itemSimMatrix err2R * err2Ubar = err2Ubar := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdeg : (err2R *ᵥ 1) 0 = 2 ∧ (err2R *ᵥ 1) 1 = 1 ∧
      (1 ᵥ* err2R) 0 = 1 ∧ (1 ᵥ* err2R) 1 = 2 := err2R_degrees
  have hP00 : itemSimMatrix err2R 0 0 = 1 / 2 := by
    rw [itemSimMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, normBipartiteMatrix_apply, hdeg.1, hdeg.2.1, hdeg.2.2.1]
    simp only [err2R, Matrix.of_apply]
    norm_num [Real.sqrt_one]
    field_simp [hs2]
    rw [h2sq']
  have hP01 : itemSimMatrix err2R 0 1 = (2 * Real.sqrt 2)⁻¹ := by
    rw [itemSimMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, normBipartiteMatrix_apply, hdeg.1, hdeg.2.1, hdeg.2.2.1,
      hdeg.2.2.2]
    simp only [err2R, Matrix.of_apply]
    norm_num [Real.sqrt_one]
    field_simp [hs2]
    nlinarith [h2sq]
  have hP10 : itemSimMatrix err2R 1 0 = (2 * Real.sqrt 2)⁻¹ := by
    rw [← (isSymm_itemSimMatrix err2R).apply 1 0]
    exact hP01
  have hP11 : itemSimMatrix err2R 1 1 = 3 / 4 := by
    rw [itemSimMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, normBipartiteMatrix_apply, hdeg.1, hdeg.2.1, hdeg.2.2.2]
    simp only [err2R, Matrix.of_apply]
    norm_num [Real.sqrt_one]
    field_simp [hs2]
    nlinarith [h2sq']
  constructor
  · ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, err2Ubar, Matrix.of_apply]
    norm_num
    field_simp [hs3]
    rw [h2sq', h3sq']
    norm_num
  · ext i j
    fin_cases j; dsimp
    fin_cases i <;> dsimp
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP01]
      simp only [err2Ubar, Matrix.of_apply]
      norm_num
      field_simp [hs2, hs3]
      norm_num
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hP10, hP11]
      simp only [err2Ubar, Matrix.of_apply]
      norm_num
      field_simp [hs2, hs3]
      norm_num

/-- Counterexample to Eq. (6) (`\label{gfcf}`, `main.tex:441`): the literal matrix
`gfcfIdealFilterLiteral err2R err2Ubar` is not symmetric (hence not equal to `gfcfIdealFilter` or
any `graphFilter hL h`), whereas `gfcfIdealFilter err2R err2Ubar` is symmetric. -/
theorem err2_gfcf_not_symm :
    ¬ (gfcfIdealFilterLiteral err2R err2Ubar).IsSymm ∧
      (gfcfIdealFilter err2R err2Ubar).IsSymm ∧
      gfcfIdealFilterLiteral err2R err2Ubar ≠ gfcfIdealFilter err2R err2Ubar := by
  have hdeg := err2R_degrees
  have h2sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h01 : gfcfIdealFilterLiteral err2R err2Ubar 0 1 = Real.sqrt 2 / 6 := by
    simp only [gfcfIdealFilterLiteral, invSqrtDiag_def, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.diagonal_apply, Matrix.transpose_apply, err2Ubar, Matrix.of_apply,
      hdeg.1, hdeg.2.2.2]
    norm_num
    field_simp [hs2, hs3]
    rw [h2sq', h3sq']
    ring
  have h10 : gfcfIdealFilterLiteral err2R err2Ubar 1 0 = Real.sqrt 2 / 3 := by
    simp only [gfcfIdealFilterLiteral, invSqrtDiag_def, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.diagonal_apply, Matrix.transpose_apply, err2Ubar, Matrix.of_apply,
      hdeg.2.1, hdeg.2.2.1]
    norm_num [Real.sqrt_one]
    field_simp [hs3]
    rw [h3sq']
  have hne : gfcfIdealFilterLiteral err2R err2Ubar 0 1 ≠
      gfcfIdealFilterLiteral err2R err2Ubar 1 0 := by
    rw [h01, h10]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hnot_symm : ¬ (gfcfIdealFilterLiteral err2R err2Ubar).IsSymm := fun hsymm ↦
    hne (hsymm.apply 1 0)
  refine ⟨hnot_symm, isSymm_gfcfIdealFilter err2R err2Ubar, fun heq ↦ hnot_symm ?_⟩
  rw [heq]
  exact isSymm_gfcfIdealFilter err2R err2Ubar

end Witness2GFCF

section Witness3PrefMat

/-- Two-user, two-item, two-criterion nonnegative rating matrices giving
`userCriterionSumMatrix err3R = [[1, 1], [2, 1]]`. -/
def err3R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun u i ↦ if u = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 2 else 0)
  | 1 => Matrix.of fun u i ↦ if u = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)

/-- `err3R` is entrywise nonnegative. -/
theorem err3R_nonneg (c u i : Fin 2) : 0 ≤ err3R c u i := by
  fin_cases c <;> fin_cases u <;> fin_cases i <;> norm_num [err3R]

/-- Counterexample to Eq. (16) (`\label{pref_mat}`, `main.tex:594-600`): when
`|\mathcal{U}| = C + 1 = 2`, neither `X * invDiag (X *ᵥ 1) * X` nor
`X * Matrix.diagonal (X *ᵥ 1) * X` is row-stochastic, whereas `normPrefMat err3R` has unit row sums
and matches the repaired normalization $\tilde{X} = D_X^{-1} X$. -/
theorem err3_pref_mat_counterexample :
    let X := userCriterionSumMatrix err3R
    (∑ c : Fin 2, (X * invDiag (X *ᵥ 1) * X) 0 c ≠ 1) ∧
      (∑ c : Fin 2, (X * Matrix.diagonal (X *ᵥ 1) * X) 0 c ≠ 1) ∧
      (∀ u : Fin 2, ∑ c : Fin 2, normPrefMat err3R u c = 1) := by
  intro X
  have hX00 : X 0 0 = 1 := by
    simp [X, userCriterionSumMatrix_apply, err3R]
  have hX01 : X 0 1 = 1 := by
    simp [X, userCriterionSumMatrix_apply, err3R]
  have hX10 : X 1 0 = 2 := by
    simp [X, userCriterionSumMatrix_apply, err3R]
  have hX11 : X 1 1 = 1 := by
    simp [X, userCriterionSumMatrix_apply, err3R]
  have hrow0 : (X *ᵥ 1) 0 = 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.one_apply, mul_one, hX00, hX01]
    norm_num
  have hrow1 : (X *ᵥ 1) 1 = 3 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.one_apply, mul_one, hX10, hX11]
    norm_num
  refine ⟨?_, ?_, fun u ↦ normPrefMat_row_sum_eq_one err3R ?_⟩
  · simp only [invDiag_def, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.succ_zero_eq_one, Matrix.diagonal_apply, hX00, hX01, hX10, hX11, hrow0, hrow1]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Matrix.diagonal_apply, hX00, hX01, hX10, hX11, hrow0, hrow1]
    norm_num
  · fin_cases u
    · simpa [X] using show (X *ᵥ 1) 0 ≠ 0 by rw [hrow0]; norm_num
    · simpa [X] using show (X *ᵥ 1) 1 ≠ 0 by rw [hrow1]; norm_num

end Witness3PrefMat

section Witness4AdjustedLPFFailure

/-- Three-user, four-item path-like binary rating matrix for `C = 0` (`1` criterion) whose
normalized item similarity matrix has entries in `{0, 1/4, 1/(2√2), 1/2}`. -/
def err4R : Fin 1 → Matrix (Fin 3) (Fin 4) ℝ
  | 0 => Matrix.of fun u i ↦ if u.val = i.val ∨ u.val + 1 = i.val then 1 else 0

/-- `err4R` is entrywise nonnegative. -/
theorem err4R_nonneg (c : Fin 1) (u : Fin 3) (i : Fin 4) : 0 ≤ err4R c u i := by
  fin_cases c; fin_cases u <;> fin_cases i <;> simp [err4R]

/-- Adjusted item--item similarity matrix $\bar{P}_f = \tilde{P}_{\mathrm{MC}}^{\circ (1/8)}$ for
`err4R` with adjustment exponent `s_f = 1 / 8`. -/
def err4AdjSim (kind : FilterKind) : Matrix (Fin 4) (Fin 4) ℝ :=
  criterionAdjItemSimMatrix err4R (fun _ ↦ kind) (fun _ ↦ 1 / 8) 0

private def err4T : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
private def err4A : ℝ := 1 - err4T ^ 2
private def err4B : ℝ := err4T ^ 3
private def err4C : ℝ := err4T ^ 4
private def err4Delta : ℝ := err4C / 2
private def err4D : ℝ := Real.sqrt (err4Delta ^ 2 + err4B ^ 2)
private def err4U : ℝ := Real.sqrt ((err4D + err4Delta) / (2 * err4D))
private def err4V : ℝ := Real.sqrt ((err4D - err4Delta) / (2 * err4D))

private lemma err4T_pos : 0 < err4T := by
  rw [err4T]
  exact Real.rpow_pos_of_pos (by norm_num) _

private lemma err4T_bounds : (0.957 : ℝ) < err4T ∧ err4T < 0.958 := by
  have h16 : err4T ^ 16 = (1 / 2 : ℝ) := by
    rw [err4T, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hlow : (0.957 : ℝ) ^ 16 < err4T ^ 16 := by
    rw [h16]
    norm_num
  have hhi : err4T ^ 16 < (0.958 : ℝ) ^ 16 := by
    rw [h16]
    norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 16 err4T_pos.le hlow,
    lt_of_pow_lt_pow_left₀ 16 (by norm_num) hhi⟩

private lemma err4D_pos : 0 < err4D := by
  rw [err4D]
  refine Real.sqrt_pos.mpr ?_
  have hb : 0 < err4B := pow_pos err4T_pos 3
  positivity

private lemma err4Delta_pos : 0 < err4Delta := by
  rw [err4Delta, err4C]
  exact div_pos (pow_pos err4T_pos 4) (by norm_num)

private lemma err4Delta_lt_D : err4Delta < err4D := by
  rw [err4D]
  have hb : 0 < err4B := pow_pos err4T_pos 3
  have hlt : err4Delta ^ 2 < err4Delta ^ 2 + err4B ^ 2 :=
    lt_add_of_pos_right _ (pow_pos hb 2)
  calc
    err4Delta ≤ Real.sqrt (err4Delta ^ 2) := by
      rw [Real.sqrt_sq err4Delta_pos.le]
    _ < Real.sqrt (err4Delta ^ 2 + err4B ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private lemma err4D_sq : err4D ^ 2 = err4Delta ^ 2 + err4B ^ 2 := by
  rw [err4D]
  exact Real.sq_sqrt (by positivity)

private lemma err4UV_sq :
    err4U ^ 2 = (err4D + err4Delta) / (2 * err4D) ∧
      err4V ^ 2 = (err4D - err4Delta) / (2 * err4D) := by
  have hd := err4D_pos
  have hsub : 0 < err4D - err4Delta := sub_pos.mpr err4Delta_lt_D
  have hdel := err4Delta_pos
  constructor <;> [rw [err4U]; rw [err4V]] <;> exact Real.sq_sqrt (by positivity)

private lemma err4UV_pos : 0 < err4U ∧ 0 < err4V := by
  have hd := err4D_pos
  have hsub : 0 < err4D - err4Delta := sub_pos.mpr err4Delta_lt_D
  have hdel := err4Delta_pos
  constructor <;> [rw [err4U]; rw [err4V]] <;> exact Real.sqrt_pos.mpr (by positivity)

private lemma err4UV_sum_sq : err4U ^ 2 + err4V ^ 2 = 1 := by
  rcases err4UV_sq with ⟨hu2, hv2⟩
  have hd := err4D_pos.ne'
  rw [hu2, hv2]
  field_simp [hd]
  ring

private lemma err4UV_prod : err4U * err4V = err4B / (2 * err4D) := by
  have hd := err4D_pos
  have hb : 0 < err4B := pow_pos err4T_pos 3
  have hsq : (err4U * err4V) ^ 2 = (err4B / (2 * err4D)) ^ 2 := by
    rw [mul_pow, err4UV_sq.1, err4UV_sq.2]
    have hdsq : err4D ^ 2 - err4Delta ^ 2 = err4B ^ 2 := by linarith [err4D_sq]
    field_simp [hd.ne']
    nlinarith [hdsq]
  have hnonneg1 : 0 ≤ err4U * err4V := mul_nonneg err4UV_pos.1.le err4UV_pos.2.le
  have hnonneg2 : 0 ≤ err4B / (2 * err4D) := div_nonneg hb.le (by positivity)
  nlinarith [sq_nonneg (err4U * err4V - err4B / (2 * err4D))]

private lemma err4UV_rel :
    (err4D - err4Delta) * err4U = err4B * err4V ∧
      (err4D + err4Delta) * err4V = err4B * err4U := by
  have hd := err4D_pos
  rcases err4UV_sq with ⟨hu2, hv2⟩
  have huv := err4UV_prod
  rcases err4UV_pos with ⟨hu, hv⟩
  constructor
  · apply mul_right_cancel₀ hu.ne'
    calc
      ((err4D - err4Delta) * err4U) * err4U = (err4D - err4Delta) * err4U ^ 2 := by ring
      _ = (err4D - err4Delta) * ((err4D + err4Delta) / (2 * err4D)) := by rw [hu2]
      _ = (err4D ^ 2 - err4Delta ^ 2) / (2 * err4D) := by ring
      _ = err4B ^ 2 / (2 * err4D) := by rw [err4D_sq]; ring
      _ = err4B * (err4B / (2 * err4D)) := by ring
      _ = (err4B * err4V) * err4U := by rw [← huv]; ring
  · apply mul_right_cancel₀ hv.ne'
    calc
      ((err4D + err4Delta) * err4V) * err4V = (err4D + err4Delta) * err4V ^ 2 := by ring
      _ = (err4D + err4Delta) * ((err4D - err4Delta) / (2 * err4D)) := by rw [hv2]
      _ = (err4D ^ 2 - err4Delta ^ 2) / (2 * err4D) := by ring
      _ = err4B ^ 2 / (2 * err4D) := by rw [err4D_sq]; ring
      _ = err4B * (err4B / (2 * err4D)) := by ring
      _ = (err4B * err4U) * err4V := by rw [← huv]; ring

private lemma err4AdjSim_entries (kind : FilterKind) :
    err4AdjSim kind = Matrix.of fun i j : Fin 4 ↦
      if i = j then err4T ^ 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then err4T ^ 3
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then err4T ^ 4
      else 0 := by
  have hmc : mcItemSimMatrix err4R = itemSimMatrix (err4R 0) :=
    mcItemSimMatrix_zero_eq_itemSimMatrix err4R
  have hrow : ∀ u : Fin 3, (err4R 0 *ᵥ 1) u = 2 := fun u ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases u <;> simp [err4R] <;> norm_num
  have hcol : ∀ i : Fin 4, (1 ᵥ* err4R 0) i = if i = 0 ∨ i = 3 then 1 else 2 := fun i ↦ by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [err4R] <;> norm_num
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : (2⁻¹ : ℝ) ^ (8⁻¹ : ℝ) = err4T ^ 2 := by
    rw [err4T, show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hquart : (4⁻¹ : ℝ) ^ (8⁻¹ : ℝ) = err4T ^ 4 := by
    rw [err4T, show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hthree : ((Real.sqrt 2)⁻¹ * 2⁻¹ : ℝ) ^ (8⁻¹ : ℝ) = err4T ^ 3 := by
    have hsqrt2 : (Real.sqrt 2)⁻¹ * 2⁻¹ = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hr : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
      calc
        (Real.sqrt 2)⁻¹ * 2⁻¹ = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((2 : ℝ) ^ (1 : ℝ))⁻¹ := by
          rw [hr]
          congr 2
          exact (Real.rpow_one 2).symm
        _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 : ℝ))⁻¹ := by rw [mul_inv]
        _ = ((2 : ℝ) ^ ((1 / 2 : ℝ) + 1))⁻¹ := by rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_neg (by norm_num)]; norm_num
    rw [err4T, hsqrt2, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsim :
      ∀ i j : Fin 4, itemSimMatrix (err4R 0) i j =
        if i = j then 1 / 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
          (2 * Real.sqrt 2)⁻¹
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 4
        else 0 := by
    intro i j
    rw [itemSimMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, normBipartiteMatrix_apply, hrow, hcol]
    fin_cases i <;> fin_cases j <;> simp [err4R, Real.sqrt_one] <;>
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] <;>
      nlinarith [h2sq]
  have hsim_nonneg : ∀ i j : Fin 4, 0 ≤ itemSimMatrix (err4R 0) i j := fun i j ↦ by
    rw [hsim]
    fin_cases i <;> fin_cases j <;> simp
  ext i j
  rw [err4AdjSim, criterionAdjItemSimMatrix_def, hmc, Matrix.of_apply,
    hadamardPower_apply_of_nonneg (hsim_nonneg i j) (by norm_num), hsim]
  split_ifs
  · simpa [one_div] using hhalf
  · simpa [one_div, _root_.mul_inv_rev] using hthree
  · simpa [one_div] using hquart
  · exact Real.zero_rpow (by norm_num)

private def err4Eig : Fin 4 → ℝ
  | 0 => err4A - err4Delta - err4D
  | 1 => err4A + err4Delta - err4D
  | 2 => err4A - err4Delta + err4D
  | 3 => err4A + err4Delta + err4D

private lemma err4Eig_mono : Monotone err4Eig := by
  have hdel := err4Delta_pos
  have hdl := err4Delta_lt_D
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [err4Eig] at hij ⊢ <;> linarith

private def err4RawVec (k : Fin 4) : Fin 4 → ℝ :=
  fun i ↦ (Real.sqrt 2)⁻¹ * match k, i with
    | 0, 0 => err4V | 0, 1 => err4U | 0, 2 => err4U | 0, 3 => err4V
    | 1, 0 => err4U | 1, 1 => err4V | 1, 2 => -err4V | 1, 3 => -err4U
    | 2, 0 => err4U | 2, 1 => -err4V | 2, 2 => -err4V | 2, 3 => err4U
    | 3, 0 => err4V | 3, 1 => -err4U | 3, 2 => err4U | 3, 3 => -err4V

private def err4Vec (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (err4RawVec k)

private lemma err4Vec_orthonormal : Orthonormal ℝ err4Vec := by
  rw [orthonormal_iff_ite]
  have h2sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    linarith [h2]
  have huv := err4UV_sum_sq
  intro j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial, err4Vec, WithLp.ofLp_toLp]
  fin_cases j <;> fin_cases k <;> simp [err4RawVec]
  all_goals nlinarith [h2sq, huv]

private lemma err4Vec_orth_eq_bot : (Submodule.span ℝ (Set.range err4Vec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx_ortho : ∀ k : Fin 4, inner ℝ (err4Vec k) x = 0 := fun k ↦
    (Submodule.mem_orthogonal _ x).mp hx (err4Vec k) (Submodule.subset_span ⟨k, rfl⟩)
  have h0 := hx_ortho 0
  have h1 := hx_ortho 1
  have h2 := hx_ortho 2
  have h3 := hx_ortho 3
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    star_trivial, err4Vec, err4RawVec] at h0 h1 h2 h3
  have hs2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs0 : err4V * x 0 + err4U * x 1 + err4U * x 2 + err4V * x 3 = 0 := by
    have : (Real.sqrt 2)⁻¹ * (x 0 * err4V + x 1 * err4U + x 2 * err4U + x 3 * err4V) = 0 := by
      linarith [h0]
    rcases mul_eq_zero.mp this with hz | hz
    · exact absurd hz hs2
    · linarith
  have hs1 : err4U * x 0 + err4V * x 1 - err4V * x 2 - err4U * x 3 = 0 := by
    have : (Real.sqrt 2)⁻¹ * (x 0 * err4U + x 1 * err4V + x 2 * (-err4V) + x 3 * (-err4U)) =
        0 := by
      linarith [h1]
    rcases mul_eq_zero.mp this with hz | hz
    · exact absurd hz hs2
    · linarith
  have hs2' : err4U * x 0 - err4V * x 1 - err4V * x 2 + err4U * x 3 = 0 := by
    have : (Real.sqrt 2)⁻¹ * (x 0 * err4U + x 1 * (-err4V) + x 2 * (-err4V) + x 3 * err4U) =
        0 := by
      linarith [h2]
    rcases mul_eq_zero.mp this with hz | hz
    · exact absurd hz hs2
    · linarith
  have hs3 : err4V * x 0 - err4U * x 1 + err4U * x 2 - err4V * x 3 = 0 := by
    have : (Real.sqrt 2)⁻¹ * (x 0 * err4V + x 1 * (-err4U) + x 2 * err4U + x 3 * (-err4V)) =
        0 := by
      linarith [h3]
    rcases mul_eq_zero.mp this with hz | hz
    · exact absurd hz hs2
    · linarith
  have huv := err4UV_sum_sq
  have hx03 : x 0 + x 3 = 0 := by
    have hsum : (err4U ^ 2 + err4V ^ 2) * (x 0 + x 3) = 0 := by
      calc
        (err4U ^ 2 + err4V ^ 2) * (x 0 + x 3)
            = err4V * (err4V * x 0 + err4U * x 1 + err4U * x 2 + err4V * x 3) +
                err4U * (err4U * x 0 - err4V * x 1 - err4V * x 2 + err4U * x 3) := by ring
        _ = 0 := by rw [hs0, hs2']; ring
    rw [huv, one_mul] at hsum
    exact hsum
  have hx12 : x 1 + x 2 = 0 := by
    have hsum : (err4U ^ 2 + err4V ^ 2) * (x 1 + x 2) = 0 := by
      calc
        (err4U ^ 2 + err4V ^ 2) * (x 1 + x 2)
            = err4U * (err4V * x 0 + err4U * x 1 + err4U * x 2 + err4V * x 3) -
                err4V * (err4U * x 0 - err4V * x 1 - err4V * x 2 + err4U * x 3) := by ring
        _ = 0 := by rw [hs0, hs2']; ring
    rw [huv, one_mul] at hsum
    exact hsum
  have hx03' : x 0 - x 3 = 0 := by
    have hsum : (err4U ^ 2 + err4V ^ 2) * (x 0 - x 3) = 0 := by
      calc
        (err4U ^ 2 + err4V ^ 2) * (x 0 - x 3)
            = err4U * (err4U * x 0 + err4V * x 1 - err4V * x 2 - err4U * x 3) +
                err4V * (err4V * x 0 - err4U * x 1 + err4U * x 2 - err4V * x 3) := by ring
        _ = 0 := by rw [hs1, hs3]; ring
    rw [huv, one_mul] at hsum
    exact hsum
  have hx12' : x 1 - x 2 = 0 := by
    have hsum : (err4U ^ 2 + err4V ^ 2) * (x 1 - x 2) = 0 := by
      calc
        (err4U ^ 2 + err4V ^ 2) * (x 1 - x 2)
            = err4V * (err4U * x 0 + err4V * x 1 - err4V * x 2 - err4U * x 3) -
                err4U * (err4V * x 0 - err4U * x 1 + err4U * x 2 - err4V * x 3) := by ring
        _ = 0 := by rw [hs1, hs3]; ring
    rw [huv, one_mul] at hsum
    exact hsum
  apply PiLp.ext
  intro i
  fin_cases i <;> simp <;> linarith

private noncomputable def err4Basis :
    OrthonormalBasis (Fin (Fintype.card (Fin 4))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot err4Vec_orthonormal err4Vec_orth_eq_bot

private lemma err4_ascEigenvalue (kind : FilterKind) :
    ascEigenvalue (isHermitian_one_sub (isSymm_hadamardPower (isSymm_mcItemSimMatrix err4R)
      (1 / 8))) = err4Eig := by
  refine ascEigenvalue_eq_of_orthonormalBasis _ err4Basis err4Eig err4Eig_mono fun k ↦ ?_
  have hB : ⇑(err4Basis) = err4Vec :=
    OrthonormalBasis.coe_of_orthogonal_eq_bot_mk err4Vec_orthonormal err4Vec_orth_eq_bot
  rw [hB]
  have hrel := err4UV_rel
  have hrel1' : (Real.sqrt 2)⁻¹ * ((err4D - err4Delta) * err4U) =
      (Real.sqrt 2)⁻¹ * (err4B * err4V) := congrArg _ hrel.1
  have hrel2' : (Real.sqrt 2)⁻¹ * ((err4D + err4Delta) * err4V) =
      (Real.sqrt 2)⁻¹ * (err4B * err4U) := congrArg _ hrel.2
  ring_nf at hrel1' hrel2'
  have hc2 : err4C = 2 * err4Delta := by rw [err4Delta]; ring
  have hP := err4AdjSim_entries kind
  change (1 - err4AdjSim kind) *ᵥ ⇑(err4Vec k) = err4Eig k • ⇑(err4Vec k)
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  change err4Vec k i - ∑ j : Fin 4, err4AdjSim kind i j * err4Vec k j = err4Eig k * err4Vec k i
  rw [hP, Fin.sum_univ_four]
  simp only [err4Vec, WithLp.ofLp_toLp]
  fin_cases k <;> fin_cases i <;>
    simp [err4RawVec, err4Eig, show err4T ^ 2 = 1 - err4A by rw [err4A]; ring,
      show err4T ^ 3 = err4B from rfl, show err4T ^ 4 = err4C from rfl, hc2] <;>
    ring_nf <;>
    linarith [hrel1', hrel2']

/-- The Laplacian `1 - err4AdjSim kind` is NOT positive semidefinite (its smallest eigenvalue
$\lambda_0 < 0$), refuting the positive-semidefiniteness assumption in Appendix C. -/
theorem err4_not_posSemidef (kind : FilterKind) :
    ¬ (1 - err4AdjSim kind).PosSemidef := by
  intro hpsd
  have hL := isHermitian_one_sub (isSymm_hadamardPower (isSymm_mcItemSimMatrix err4R) (1 / 8))
  have h0_mem :
      ascEigenvalue hL ⟨0, by decide⟩ ∈
        spectrum ℝ (1 - hadamardPower (mcItemSimMatrix err4R) (1 / 8)) :=
    ascEigenvalue_mem_spectrum hL ⟨0, by decide⟩
  rw [hL.spectrum_real_eq_range_eigenvalues] at h0_mem
  obtain ⟨m, hm⟩ := h0_mem
  have hnn : 0 ≤ ascEigenvalue hL ⟨0, by decide⟩ := by
    rw [← hm]
    exact hpsd.eigenvalues_nonneg m
  rw [err4_ascEigenvalue kind] at hnn
  dsimp only [err4Eig] at hnn
  rcases err4T_bounds with ⟨ht_lo, ht_hi⟩
  have ht2_lo : (0.957 : ℝ) ^ 2 < err4T ^ 2 := by nlinarith
  have ht2_hi : err4T ^ 2 < (0.958 : ℝ) ^ 2 := by nlinarith
  have ha_hi : err4A < 0.085 := by rw [err4A]; nlinarith
  have hdel_lo : 0.419 < err4Delta := by rw [err4Delta, err4C]; nlinarith
  have hd_lo : 0.96 < err4D := by
    have hb_lo : 0.876 < err4B := by rw [err4B]; nlinarith
    have hsq : (0.96 : ℝ) ^ 2 < err4D ^ 2 := by rw [err4D_sq]; nlinarith
    nlinarith [err4D_pos]
  linarith

/-- Counterexample to Corollaries 4.1--4.3 (`\label{thm_linear}`, Appendix C
`\label{app:proof}`): on `err4R` with $s_f = 1/8$, all three
predefined filters fail `IsKLowPassFilter` at cutoff $k = 3$ while having strictly nonzero
passband responses (`0 < lpfDenominator`). -/
theorem err4_not_isKLowPassFilter (kind : FilterKind) :
    (∀ i : Fin 4, i.val < 3 →
      filterResponse kind
        (ascEigenvalue
          (isHermitian_one_sub (isSymm_hadamardPower (isSymm_mcItemSimMatrix err4R) (1 / 8)))
          i) ≠ 0) ∧
      ¬ IsKLowPassFilter
        (isHermitian_one_sub (isSymm_hadamardPower (isSymm_mcItemSimMatrix err4R) (1 / 8)))
        (filterResponse kind) 3 := by
  let hL := isHermitian_one_sub (isSymm_hadamardPower (isSymm_mcItemSimMatrix err4R) (1 / 8))
  have heig : ascEigenvalue hL = err4Eig := err4_ascEigenvalue kind
  rcases err4T_bounds with ⟨ht_lo, ht_hi⟩
  have ht2_lo : (0.957 : ℝ) ^ 2 < err4T ^ 2 := by nlinarith
  have ht2_hi : err4T ^ 2 < (0.958 : ℝ) ^ 2 := by nlinarith
  have ha_lo : 0.082 < err4A := by rw [err4A]; nlinarith
  have ha_hi : err4A < 0.085 := by rw [err4A]; nlinarith
  have hb_lo : 0.876 < err4B := by rw [err4B]; nlinarith
  have hb_hi : err4B < 0.88 := by rw [err4B]; nlinarith
  have hdel_lo : 0.419 < err4Delta := by rw [err4Delta, err4C]; nlinarith
  have hdel_hi : err4Delta < 0.422 := by rw [err4Delta, err4C]; nlinarith
  have hd_lo : 0.96 < err4D := by
    have hsq : (0.96 : ℝ) ^ 2 < err4D ^ 2 := by rw [err4D_sq]; nlinarith
    nlinarith [err4D_pos]
  have hd_hi : err4D < 0.98 := by
    have hsq : err4D ^ 2 < (0.98 : ℝ) ^ 2 := by rw [err4D_sq]; nlinarith
    nlinarith [err4D_pos]
  have h0_lt : err4Eig 0 < -1.29 := by rw [err4Eig]; linarith
  have h1_lt : err4Eig 1 < -0.45 := by rw [err4Eig]; linarith
  have h1_gt : -0.48 < err4Eig 1 := by rw [err4Eig]; linarith
  have h2_gt : 0.61 < err4Eig 2 := by rw [err4Eig]; linarith
  have h2_lt : err4Eig 2 < 0.65 := by rw [err4Eig]; linarith
  have h3_gt : 1.46 < err4Eig 3 := by rw [err4Eig]; linarith
  have h_pass_nz : ∀ i : Fin 4, i.val < 3 → filterResponse kind (err4Eig i) ≠ 0 := by
    intro i hi
    fin_cases i
    · cases kind <;> simp [linearResponse_def, inwardResponse_def, outwardResponse_def] <;>
        nlinarith [h0_lt]
    · cases kind <;> simp [linearResponse_def, inwardResponse_def, outwardResponse_def] <;>
        nlinarith [h1_lt, h1_gt]
    · cases kind <;> simp [linearResponse_def, inwardResponse_def, outwardResponse_def] <;>
        nlinarith [h2_gt, h2_lt]
    · dsimp at hi
      omega
  have h_viol : |filterResponse kind (err4Eig 2)| < |filterResponse kind (err4Eig 3)| := by
    cases kind
    · simp only [filterResponse_linear, linearResponse_def]
      rw [abs_of_pos (by linarith [h2_lt]), abs_of_neg (by linarith [h3_gt])]
      linarith
    · simp only [filterResponse_inward, inwardResponse_eq_sq]
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      nlinarith [h2_gt, h2_lt, h3_gt]
    · simp only [filterResponse_outward, outwardResponse_def]
      rw [abs_of_pos (by nlinarith [h2_gt, h2_lt]), abs_of_neg (by nlinarith [h3_gt])]
      nlinarith [h2_gt, h2_lt, h3_gt]
  refine ⟨fun i hi ↦ ?_, fun hlpf ↦ ?_⟩
  · change filterResponse kind (ascEigenvalue hL i) ≠ 0
    rw [heig]
    exact h_pass_nz i hi
  · rw [isKLowPassFilter_iff] at hlpf
    have hle := hlpf.2.2.2 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
    rw [heig] at hle
    exact not_le_of_gt h_viol hle

end Witness4AdjustedLPFFailure

section Witness5ComplexityNnz

private def sampleSupport (c : Fin 3) (u : Fin 2) (i : Fin 3) : Bool :=
  match c, u, i with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 1 | 0, 1, 2 => true
  | 1, 0, 0 | 1, 0, 1 | 1, 1, 2 => true
  | 2, 0, 0 | 2, 1, 1 | 2, 1, 2 => true
  | _, _, _ => false

private lemma sampleRatings_ne_zero_iff (c : Fin 3) (u : Fin 2) (i : Fin 3) :
    sampleRatings c u i ≠ 0 ↔ sampleSupport c u i = true := by
  fin_cases c <;> fin_cases u <;> fin_cases i <;>
    norm_num [sampleRatings_zero, sampleRatings_one, sampleRatings_two, sampleSupport]

/-- Counterexample to Appendix D (`\label{app:complexity}`, `main.tex:1216`): on
`sampleRatings`, `nnz(R_{MC}ᵀ R_{MC}) = 7`, whereas `nnz(R_{MC} R_{MC}ᵀ) = 26` and the number of
ordered user pairs is at most `4`. -/
theorem err5_nnz_ne :
    matrixNnz ((mcExpansionMatrix sampleRatings)ᵀ * mcExpansionMatrix sampleRatings) = 7 ∧
      matrixNnz (mcExpansionMatrix sampleRatings * (mcExpansionMatrix sampleRatings)ᵀ) = 26 ∧
      matrixNnz ((mcExpansionMatrix sampleRatings)ᵀ * mcExpansionMatrix sampleRatings) ≠
        matrixNnz (mcExpansionMatrix sampleRatings * (mcExpansionMatrix sampleRatings)ᵀ) := by
  have hitem :
      matrixNnz ((mcExpansionMatrix sampleRatings)ᵀ * mcExpansionMatrix sampleRatings) = 7 := by
    rw [matrixNnz_mcUnnormItemCooccur_eq sampleRatings_nonneg]
    convert (by decide : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      ∃ c : Fin 3, ∃ u : Fin 2,
        sampleSupport c u p.1 = true ∧ sampleSupport c u p.2 = true).card = 7) using 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sampleRatings_ne_zero_iff]
  have huser :
      matrixNnz (mcExpansionMatrix sampleRatings * (mcExpansionMatrix sampleRatings)ᵀ) = 26 := by
    rw [matrixNnz_mcUnnormUserCooccur_eq sampleRatings_nonneg]
    convert (by decide : (Finset.univ.filter fun p : (Fin (2 + 1) × Fin 2) × (Fin (2 + 1) × Fin 2) ↦
      ∃ i : Fin 3, sampleSupport p.1.1 p.1.2 i = true ∧
        sampleSupport p.2.1 p.2.2 i = true).card = 26) using 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sampleRatings_ne_zero_iff]
  refine ⟨hitem, huser, by omega⟩

end Witness5ComplexityNnz

end

end Papers.arxiv_2502_09046
