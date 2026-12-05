module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Tiruvan, "Robust Randomized Low-Rank
   Approximation with Row-Wise Outlier Detection", arXiv:2504.02432 (v1),
   https://arxiv.org/abs/2504.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02432.Defs
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Submatrix Frobenius Bounds, Step 3b Randomized SVD, Wedin `sin Θ`, and Worked Analysis

This module formalizes the sound row-filtered matrix norm, rank, Step 3b randomized SVD,
Eckart–Young–Mirsky, and Wedin `sin Θ` submatrix perturbation results supporting Section 3.2/4
(`\label{sec:main_theorem}`, `main.tex:319–328, 439, 500–535`) together with the Appendix A.4
worked numerical example (`\label{app:example}`, `main.tex:1059–1078`) of `arXiv:2504.02432v1`:

1. **Row-filtered matrix Frobenius norm and rank properties** (`main.tex:500–516`):
   `frobenius_norm_filterRows_sq`, `frobenius_norm_sq_eq_filterRows_add_compl`,
   `frobenius_norm_filterRows_le`, `frobenius_norm_filterRows_noise_le`,
   `filterRows_eq_diagonal_mul`, `rank_filterRows_le`, `rank_filterRows_truncatedSVD_le`, and
   `eq_filterRows_add_filterRows_advRows`.
2. **Zeroed-row truncated-SVD, Step 3b Stage-B HMT, Eckart–Young, and Wedin `sin Θ` bounds**
   (`main.tex:319–328, 439, 505–535`):
   `robustLowRankApprox_apply_of_notMem`, `filterRows_robustLowRankApprox`,
   `algStep3bApprox_apply_of_notMem`, `filterRows_algStep3bApprox`,
   `frobenius_norm_filterRows_sub_robustLowRankApprox_le`,
   `frobenius_norm_filterRows_clean_sub_robustLowRankApprox_le`,
   `frobenius_norm_filterRows_sub_approx_le`, `frobenius_norm_filterRows_sub_algStep3bApprox_le`,
   `wedin_sinTheta_filterRows_le`, and `wedin_sinTheta_filterRows_clean_le`.
3. **Appendix A.4 worked numerical example and false-positive bound check**
   (`main.tex:1059–1078`):
   `falsePositiveBound_three_le_one`, `falsePositiveBound_three_gt`, and
   `worked_example_parameter_bounds`.

## Main declarations

- `Papers.arxiv_2504_02432.frobenius_norm_filterRows_sq`,
  `Papers.arxiv_2504_02432.frobenius_norm_sq_eq_filterRows_add_compl`,
  `Papers.arxiv_2504_02432.frobenius_norm_filterRows_le`,
  `Papers.arxiv_2504_02432.frobenius_norm_filterRows_noise_le`.
- `Papers.arxiv_2504_02432.filterRows_eq_diagonal_mul`,
  `Papers.arxiv_2504_02432.rank_filterRows_le`,
  `Papers.arxiv_2504_02432.rank_filterRows_truncatedSVD_le`,
  `Papers.arxiv_2504_02432.eq_filterRows_add_filterRows_advRows`.
- `Papers.arxiv_2504_02432.robustLowRankApprox_apply_of_notMem`,
  `Papers.arxiv_2504_02432.filterRows_robustLowRankApprox`,
  `Papers.arxiv_2504_02432.algStep3bApprox_apply_of_notMem`,
  `Papers.arxiv_2504_02432.filterRows_algStep3bApprox`.
- `Papers.arxiv_2504_02432.frobenius_norm_filterRows_sub_robustLowRankApprox_le`,
  `Papers.arxiv_2504_02432.frobenius_norm_filterRows_clean_sub_robustLowRankApprox_le`,
  `Papers.arxiv_2504_02432.frobenius_norm_filterRows_sub_approx_le`,
  `Papers.arxiv_2504_02432.frobenius_norm_filterRows_sub_algStep3bApprox_le`,
  `Papers.arxiv_2504_02432.wedin_sinTheta_filterRows_le`,
  `Papers.arxiv_2504_02432.wedin_sinTheta_filterRows_clean_le`.
- `Papers.arxiv_2504_02432.falsePositiveBound_three_le_one`,
  `Papers.arxiv_2504_02432.falsePositiveBound_three_gt`,
  `Papers.arxiv_2504_02432.worked_example_parameter_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2504.02432v1`):
  - Algorithm 1 Steps 3b–3c (`main.tex:319–328`):
    `robustLowRankApprox_apply_of_notMem`, `filterRows_robustLowRankApprox`,
    `algStep3bApprox_apply_of_notMem`, `filterRows_algStep3bApprox`.
  - Section 3.2 & Section 4, Proof of Theorem 4.1 (`main.tex:439, 500–535`):
    `frobenius_norm_filterRows_sq`, `frobenius_norm_sq_eq_filterRows_add_compl`,
    `frobenius_norm_filterRows_le`, `frobenius_norm_filterRows_noise_le`,
    `filterRows_eq_diagonal_mul`, `rank_filterRows_le`, `rank_filterRows_truncatedSVD_le`,
    `eq_filterRows_add_filterRows_advRows`,
    `frobenius_norm_filterRows_sub_robustLowRankApprox_le`,
    `frobenius_norm_filterRows_clean_sub_robustLowRankApprox_le`,
    `frobenius_norm_filterRows_sub_approx_le`,
    `frobenius_norm_filterRows_sub_algStep3bApprox_le`,
    `wedin_sinTheta_filterRows_le`, `wedin_sinTheta_filterRows_clean_le`.
  - Appendix A.4, Worked Example (`\label{app:example}`, `main.tex:1059–1078`):
    `falsePositiveBound_three_le_one`, `falsePositiveBound_three_gt`,
    `worked_example_parameter_bounds`.

## Formalization Notes

In Appendix A.4 (`main.tex:1064`), the worked example approximates $2\exp(-3^2/2) \approx 0.0027$,
underestimating the actual value `falsePositiveBound 3` $= 2\exp(-9/2) \approx 0.0222 > 0.01$, as
verified by `falsePositiveBound_three_gt`. See `MainTheorem.lean` and
`README.md#formalization-notes` for the full
Theorem 4.1 disproofs.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_02432

/-! ### 1. Row-filtered matrix Frobenius norm and rank properties -/

section FilterRowsProperties

variable {m n : ℕ}

/-- The squared Frobenius norm of the row-filtered matrix `filterRows M S_ret` equals the sum of
squared Euclidean row norms over `i ∈ S_ret`. -/
theorem frobenius_norm_filterRows_sq (M : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) :
    ‖filterRows M S_ret‖ ^ 2 = ∑ i ∈ S_ret, rowNorm M i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_rowNorm_sq, ← Finset.sum_add_sum_compl S_ret]
  have h1 : ∑ i ∈ S_ret, rowNorm (filterRows M S_ret) i ^ 2 =
      ∑ i ∈ S_ret, rowNorm M i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [rowNorm_filterRows_of_mem M hi]
  have h2 : ∑ i ∈ S_retᶜ, rowNorm (filterRows M S_ret) i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_compl] at hi
    rw [rowNorm_filterRows_of_notMem M hi, zero_pow two_ne_zero]
  rw [h1, h2, add_zero]

/-- Orthogonal row-partition decomposition of the squared Frobenius norm across `S_ret` and its
complement `S_retᶜ`. -/
theorem frobenius_norm_sq_eq_filterRows_add_compl (M : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) :
    ‖M‖ ^ 2 = ‖filterRows M S_ret‖ ^ 2 + ‖filterRows M S_retᶜ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_rowNorm_sq M, frobenius_norm_filterRows_sq,
    frobenius_norm_filterRows_sq, Finset.sum_add_sum_compl]

/-- Row filtering is a contraction in the Frobenius norm: `‖filterRows M S_ret‖ ≤ ‖M‖`. -/
theorem frobenius_norm_filterRows_le (M : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) :
    ‖filterRows M S_ret‖ ≤ ‖M‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [frobenius_norm_sq_eq_filterRows_add_compl M S_ret]
  linarith [sq_nonneg ‖filterRows M S_retᶜ‖]

/-- Clean-row noise Frobenius bound (`main.tex:516`): if every row `i ∈ S_clean` of `N` has
Euclidean norm at most `δ` (`0 ≤ δ`), then `‖filterRows N S_clean‖ ≤ √|S_clean| * δ`. -/
theorem frobenius_norm_filterRows_noise_le (N : Matrix (Fin m) (Fin n) ℝ)
    (S_clean : Finset (Fin m)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) :
    ‖filterRows N S_clean‖ ≤ √(S_clean.card : ℝ) * δ := by
  have hsq : ‖filterRows N S_clean‖ ^ 2 ≤ (√(S_clean.card : ℝ) * δ) ^ 2 := by
    rw [frobenius_norm_filterRows_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i ∈ S_clean, rowNorm N i ^ 2 ≤ ∑ _i ∈ S_clean, δ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact pow_le_pow_left₀ (rowNorm_nonneg N i) (hN i hi) 2
      _ = (S_clean.card : ℝ) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Row filtering equals left multiplication by the diagonal indicator projection matrix of
`S_ret`. -/
theorem filterRows_eq_diagonal_mul (M : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) :
    filterRows M S_ret =
      Matrix.diagonal (fun i : Fin m ↦ if i ∈ S_ret then (1 : ℝ) else 0) * M := by
  ext i j
  rw [filterRows_apply, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- Row filtering does not increase matrix rank: `(filterRows M S_ret).rank ≤ M.rank`. -/
theorem rank_filterRows_le (M : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) :
    (filterRows M S_ret).rank ≤ M.rank := by
  rw [filterRows_eq_diagonal_mul]
  exact Matrix.rank_mul_le_right _ M

/-- Filtering the rows of the rank-`k` truncated SVD `B.truncatedSVD k` yields a matrix of rank at
most `k`. -/
theorem rank_filterRows_truncatedSVD_le (B : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) (k : ℕ) :
    (filterRows (B.truncatedSVD k) S_ret).rank ≤ k :=
  (rank_filterRows_le (B.truncatedSVD k) S_ret).trans (B.rank_truncatedSVD_le k)

/-- Every matrix decomposes as the sum of its clean-row and adversarial-row filtered
submatrices. -/
theorem eq_filterRows_add_filterRows_advRows (M : Matrix (Fin m) (Fin n) ℝ)
    (S_clean : Finset (Fin m)) :
    M = filterRows M S_clean + filterRows M (advRows S_clean) := by
  ext i j
  simp only [Matrix.add_apply, filterRows_apply, mem_advRows]
  by_cases hi : i ∈ S_clean <;> simp [hi]

end FilterRowsProperties

/-! ### 2. Zeroed-row truncated-SVD structure and Eckart–Young submatrix bounds -/

section SubmatrixApproximationBounds

variable {m n : ℕ}

/-- Any row `i ∉ S_ret` discarded before SVD truncation remains identically zero in
`robustLowRankApprox A S_ret k` (Algorithm 1 Step 3c, `main.tex:323–328`). -/
theorem robustLowRankApprox_apply_of_notMem {A : Matrix (Fin m) (Fin n) ℝ}
    {S_ret : Finset (Fin m)} {k : ℕ} {i : Fin m} (hi : i ∉ S_ret) (j : Fin n) :
    robustLowRankApprox A S_ret k i j = 0 := by
  let M : Matrix (Fin m) (Fin n) ℝ := filterRows A S_ret
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hLHS : (Matrix.toEuclideanLin (robustLowRankApprox A S_ret k) e) i =
      robustLowRankApprox A S_ret k i j := by
    rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    change (robustLowRankApprox A S_ret k *ᵥ e.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct]
    have he : ∀ l : Fin n, e.ofLp l = if l = j then (1 : ℝ) else 0 :=
      PiLp.single_apply 2 ℝ j (1 : ℝ)
    simp [he]
  have hSVD : Matrix.toEuclideanLin (robustLowRankApprox A S_ret k) =
      M.toEuclideanLin ∘ₗ
        ((M.toEuclideanLin.rightSingularBasis.spanIndices {l | (l : ℕ) < k}).starProjection :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [robustLowRankApprox_def]
    exact PaperLib.Matrix.toEuclideanLin_truncatedSVD M k
  have hRHS : (Matrix.toEuclideanLin (robustLowRankApprox A S_ret k) e) i = 0 := by
    rw [hSVD, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    change (M *ᵥ _) i = 0
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [M, hi]
  exact hLHS.symm.trans hRHS

/-- Applying `filterRows` on `S_ret` to `robustLowRankApprox A S_ret k` leaves it unchanged, since
all rows outside `S_ret` are zero. -/
@[simp]
theorem filterRows_robustLowRankApprox (A : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) (k : ℕ) :
    filterRows (robustLowRankApprox A S_ret k) S_ret = robustLowRankApprox A S_ret k := by
  ext i j
  rw [filterRows_apply]
  split_ifs with hi
  · rfl
  · exact (robustLowRankApprox_apply_of_notMem hi j).symm

/-- **Eckart–Young Submatrix Perturbation Bound** (`main.tex:506–515`): if the row-filtered data
matrix decomposes as `filterRows A S_ret = filterRows B S_ret + E`, then the best rank-`k`
approximation `robustLowRankApprox A S_ret k` of `filterRows A S_ret` satisfies
`‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ ≤
  ‖filterRows B S_ret - filterRows (B.truncatedSVD k) S_ret‖ + ‖E‖` and is at most
`‖B - B.truncatedSVD k‖ + ‖E‖`. -/
theorem frobenius_norm_filterRows_sub_robustLowRankApprox_le
    (A B E : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) (k : ℕ)
    (hA : filterRows A S_ret = filterRows B S_ret + E) :
    ‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ ≤
        ‖filterRows B S_ret - filterRows (B.truncatedSVD k) S_ret‖ + ‖E‖ ∧
      ‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ ≤
        ‖B - B.truncatedSVD k‖ + ‖E‖ := by
  have hEY :
      ‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ ≤
        ‖filterRows A S_ret - filterRows (B.truncatedSVD k) S_ret‖ := by
    rw [robustLowRankApprox_def]
    exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le (filterRows A S_ret)
      (rank_filterRows_truncatedSVD_le B S_ret k)
  have hdecomp :
      filterRows A S_ret - filterRows (B.truncatedSVD k) S_ret =
        (filterRows B S_ret - filterRows (B.truncatedSVD k) S_ret) + E := by
    rw [hA, add_sub_right_comm]
  have h1 :
      ‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ ≤
        ‖filterRows B S_ret - filterRows (B.truncatedSVD k) S_ret‖ + ‖E‖ := by
    refine hEY.trans ?_
    rw [hdecomp]
    exact norm_add_le _ _
  have h2 :
      ‖filterRows B S_ret - filterRows (B.truncatedSVD k) S_ret‖ ≤ ‖B - B.truncatedSVD k‖ := by
    rw [← filterRows_sub]
    exact frobenius_norm_filterRows_le (B - B.truncatedSVD k) S_ret
  exact ⟨h1, by linarith⟩

/-- **Sound Clean-Submatrix and Full-Matrix Low-Rank Recovery Bounds** (`main.tex:506–535`): when
`A = B + N`, outlier filtering retains `S_clean`, and `rowNorm N i ≤ δ` (`0 ≤ δ`) for all
`i ∈ S_clean`, the rank-`k` reconstruction `robustLowRankApprox A S_clean k` approximates
`filterRows B S_clean` within `‖B - B.truncatedSVD k‖ + 2 * √|S_clean| * δ`, and approximates the
full matrix `B` within
`‖B - B.truncatedSVD k‖ + 2 * √|S_clean| * δ + ‖filterRows B (advRows S_clean)‖`. -/
theorem frobenius_norm_filterRows_clean_sub_robustLowRankApprox_le
    (A B N : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) (k : ℕ) {δ : ℝ}
    (hABN : A = B + N) (hδ : 0 ≤ δ) (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) :
    ‖filterRows B S_clean - robustLowRankApprox A S_clean k‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * √(S_clean.card : ℝ) * δ ∧
      ‖B - robustLowRankApprox A S_clean k‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * √(S_clean.card : ℝ) * δ +
          ‖filterRows B (advRows S_clean)‖ := by
  have hfilter : filterRows A S_clean = filterRows B S_clean + filterRows N S_clean := by
    rw [hABN, filterRows_add]
  have hA_bound :=
    (frobenius_norm_filterRows_sub_robustLowRankApprox_le A B (filterRows N S_clean)
      S_clean k hfilter).2
  have hN_bound := frobenius_norm_filterRows_noise_le N S_clean hδ hN
  have hB_decomp :
      filterRows B S_clean - robustLowRankApprox A S_clean k =
        (filterRows A S_clean - robustLowRankApprox A S_clean k) - filterRows N S_clean := by
    rw [hfilter, add_sub_right_comm, add_sub_cancel_right]
  have hclean :
      ‖filterRows B S_clean - robustLowRankApprox A S_clean k‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * √(S_clean.card : ℝ) * δ := by
    have htri :
        ‖filterRows B S_clean - robustLowRankApprox A S_clean k‖ ≤
          ‖filterRows A S_clean - robustLowRankApprox A S_clean k‖ +
            ‖filterRows N S_clean‖ := by
      rw [hB_decomp]
      exact norm_sub_le _ _
    linarith
  have hfull_decomp :
      B - robustLowRankApprox A S_clean k =
        (filterRows B S_clean - robustLowRankApprox A S_clean k) +
          filterRows B (advRows S_clean) := by
    rw [sub_add_eq_add_sub, ← eq_filterRows_add_filterRows_advRows B S_clean]
  have hfull :
      ‖B - robustLowRankApprox A S_clean k‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * √(S_clean.card : ℝ) * δ +
          ‖filterRows B (advRows S_clean)‖ := by
    have htri :
        ‖B - robustLowRankApprox A S_clean k‖ ≤
          ‖filterRows B S_clean - robustLowRankApprox A S_clean k‖ +
            ‖filterRows B (advRows S_clean)‖ := by
      rw [hfull_decomp]
      exact norm_add_le _ _
    linarith
  exact ⟨hclean, hfull⟩

/-- **General Perturbation Bound for Approximate Rank-`k` Reconstructions** (`main.tex:516–535`):
for any rank-`k` approximant `B_approx` (such as a randomized SVD of `filterRows A S_ret`), when
`filterRows A S_ret = filterRows B S_ret + E`, the triangle inequality combines Eckart–Young
submatrix optimality with the algorithm discrepancy `‖B_approx - robustLowRankApprox A S_ret k‖`
and the unretained-row mass `‖filterRows B (advRows S_ret)‖`. -/
theorem frobenius_norm_filterRows_sub_approx_le
    (A B E B_approx : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) (k : ℕ)
    (hA : filterRows A S_ret = filterRows B S_ret + E) :
    ‖filterRows B S_ret - B_approx‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖B_approx - robustLowRankApprox A S_ret k‖ ∧
      ‖B - B_approx‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖B_approx - robustLowRankApprox A S_ret k‖ +
            ‖filterRows B (advRows S_ret)‖ := by
  have hEY := (frobenius_norm_filterRows_sub_robustLowRankApprox_le A B E S_ret k hA).2
  have hB_decomp :
      filterRows B S_ret - robustLowRankApprox A S_ret k =
        (filterRows A S_ret - robustLowRankApprox A S_ret k) - E := by
    rw [hA, add_sub_right_comm, add_sub_cancel_right]
  have hclean_exact :
      ‖filterRows B S_ret - robustLowRankApprox A S_ret k‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ := by
    have htri :
        ‖filterRows B S_ret - robustLowRankApprox A S_ret k‖ ≤
          ‖filterRows A S_ret - robustLowRankApprox A S_ret k‖ + ‖E‖ := by
      rw [hB_decomp]
      exact norm_sub_le _ _
    linarith
  have happrox_decomp :
      filterRows B S_ret - B_approx =
        (filterRows B S_ret - robustLowRankApprox A S_ret k) -
          (B_approx - robustLowRankApprox A S_ret k) := by
    abel
  have hclean :
      ‖filterRows B S_ret - B_approx‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖B_approx - robustLowRankApprox A S_ret k‖ := by
    have htri :
        ‖filterRows B S_ret - B_approx‖ ≤
          ‖filterRows B S_ret - robustLowRankApprox A S_ret k‖ +
            ‖B_approx - robustLowRankApprox A S_ret k‖ := by
      rw [happrox_decomp]
      exact norm_sub_le _ _
    linarith
  have hfull_decomp :
      B - B_approx = (filterRows B S_ret - B_approx) + filterRows B (advRows S_ret) := by
    rw [sub_add_eq_add_sub, ← eq_filterRows_add_filterRows_advRows B S_ret]
  have hfull :
      ‖B - B_approx‖ ≤
        ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖B_approx - robustLowRankApprox A S_ret k‖ +
            ‖filterRows B (advRows S_ret)‖ := by
    have htri :
        ‖B - B_approx‖ ≤ ‖filterRows B S_ret - B_approx‖ + ‖filterRows B (advRows S_ret)‖ := by
      rw [hfull_decomp]
      exact norm_add_le _ _
    linarith
  exact ⟨hclean, hfull⟩

/-- Any discarded row `i` on which the Stage-B orthonormal range matrix `Q` vanishes remains
identically zero in `algStep3bApprox Q A_hat k` (Algorithm 1 Step 3b–3c,
`main.tex:319–328`). -/
theorem algStep3bApprox_apply_of_notMem {r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (A_hat : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) {i : Fin m}
    (hQi : ∀ t : Fin r, Q i t = 0) (j : Fin n) :
    algStep3bApprox Q A_hat k i j = 0 := by
  rw [algStep3bApprox_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp [hQi t]

/-- Applying `filterRows` on `S_ret` to `algStep3bApprox Q A_hat k` leaves it unchanged whenever `Q`
is supported on `S_ret` (`filterRows Q S_ret = Q`, e.g., when `Q` is an orthonormal basis of the
range of `Y = filterRows A S_ret * Ω` in Algorithm 1 Step 3b). -/
@[simp]
theorem filterRows_algStep3bApprox {r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (A_hat : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) (k : ℕ)
    (hQ : filterRows Q S_ret = Q) :
    filterRows (algStep3bApprox Q A_hat k) S_ret = algStep3bApprox Q A_hat k := by
  ext i j
  rw [filterRows_apply]
  split_ifs with hi
  · rfl
  · refine (algStep3bApprox_apply_of_notMem A_hat k (fun t ↦ ?_) j).symm
    have h0 := congrArg (fun M : Matrix (Fin m) (Fin r) ℝ ↦ M i t) hQ.symm
    simpa [filterRows_apply, hi] using h0

/-- **Stage-B Randomized SVD Submatrix Error Bound** (`main.tex:319–321, 516–535`): for an
orthonormal Stage-B range basis `Q : Matrix (Fin m) (Fin r) ℝ` (`hQ : Q.IsOrthonormalCols`) and
row-filtered decomposition `filterRows A S_ret = filterRows B S_ret + E`, the Halko–Martinsson–Tropp
Stage-B reconstruction `algStep3bApprox Q (filterRows A S_ret) k = Q * (Qᵀ * A_hat).truncatedSVD k`
satisfies
`‖A_hat - algStep3bApprox Q A_hat k‖ ≤ ‖(1 - Q * Qᵀ) * A_hat‖ + ‖B - B.truncatedSVD k‖ + ‖E‖`,
together with the corresponding bounds against `filterRows B S_ret` and `B`. -/
theorem frobenius_norm_filterRows_sub_algStep3bApprox_le {r : ℕ}
    (A B E : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin r) ℝ)
    (S_ret : Finset (Fin m)) (k : ℕ)
    (hQ : Q.IsOrthonormalCols)
    (hA : filterRows A S_ret = filterRows B S_ret + E) :
    ‖filterRows A S_ret - algStep3bApprox Q (filterRows A S_ret) k‖ ≤
        ‖(1 - Q * Qᵀ) * filterRows A S_ret‖ + ‖B - B.truncatedSVD k‖ + ‖E‖ ∧
      ‖filterRows B S_ret - algStep3bApprox Q (filterRows A S_ret) k‖ ≤
        ‖(1 - Q * Qᵀ) * filterRows A S_ret‖ + ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ ∧
      ‖B - algStep3bApprox Q (filterRows A S_ret) k‖ ≤
        ‖(1 - Q * Qᵀ) * filterRows A S_ret‖ + ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖filterRows B (advRows S_ret)‖ := by
  let A_hat := filterRows A S_ret
  let B_k_hat := filterRows (B.truncatedSVD k) S_ret
  have hsplit :
      A_hat - algStep3bApprox Q A_hat k =
        (1 - Q * Qᵀ) * A_hat + Q * (Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k) := by
    rw [algStep3bApprox_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have htri :
      ‖A_hat - algStep3bApprox Q A_hat k‖ ≤
        ‖(1 - Q * Qᵀ) * A_hat‖ + ‖Q * (Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hQiso :
      ‖Q * (Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k)‖ =
        ‖Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k‖ :=
    hQ.frobenius_norm_mul_left_eq _
  have hrank : (Qᵀ * B_k_hat).rank ≤ k :=
    (Matrix.rank_mul_le_right Qᵀ B_k_hat).trans (rank_filterRows_truncatedSVD_le B S_ret k)
  have hEY :
      ‖Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k‖ ≤ ‖Qᵀ * A_hat - Qᵀ * B_k_hat‖ :=
    PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le (Qᵀ * A_hat) hrank
  have hspec :
      ‖Qᵀ * A_hat - Qᵀ * B_k_hat‖ ≤ Matrix.spectralNorm Qᵀ * ‖A_hat - B_k_hat‖ := by
    rw [← Matrix.mul_sub]
    exact Matrix.frobenius_norm_mul_le_spectralNorm_mul Qᵀ (A_hat - B_k_hat)
  have hQspec : Matrix.spectralNorm Qᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]
    exact hQ.spectralNorm_le_one
  have hABk : ‖A_hat - B_k_hat‖ ≤ ‖B - B.truncatedSVD k‖ + ‖E‖ := by
    have hdecomp : A_hat - B_k_hat = filterRows (B - B.truncatedSVD k) S_ret + E := by
      rw [show A_hat = filterRows B S_ret + E from hA,
        show B_k_hat = filterRows (B.truncatedSVD k) S_ret from rfl,
        filterRows_sub, add_sub_right_comm]
    rw [hdecomp]
    linarith [norm_add_le (filterRows (B - B.truncatedSVD k) S_ret) E,
      frobenius_norm_filterRows_le (B - B.truncatedSVD k) S_ret]
  have hstageB :
      ‖Qᵀ * A_hat - (Qᵀ * A_hat).truncatedSVD k‖ ≤ ‖B - B.truncatedSVD k‖ + ‖E‖ :=
    hEY.trans (hspec.trans ((mul_le_of_le_one_left (norm_nonneg _) hQspec).trans hABk))
  have h1 :
      ‖A_hat - algStep3bApprox Q A_hat k‖ ≤
        ‖(1 - Q * Qᵀ) * A_hat‖ + ‖B - B.truncatedSVD k‖ + ‖E‖ := by
    linarith
  have hB_decomp :
      filterRows B S_ret - algStep3bApprox Q A_hat k =
        (A_hat - algStep3bApprox Q A_hat k) - E := by
    rw [show A_hat = filterRows B S_ret + E from hA, add_sub_right_comm, add_sub_cancel_right]
  have h2 :
      ‖filterRows B S_ret - algStep3bApprox Q A_hat k‖ ≤
        ‖(1 - Q * Qᵀ) * A_hat‖ + ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ := by
    have htriB :
        ‖filterRows B S_ret - algStep3bApprox Q A_hat k‖ ≤
          ‖A_hat - algStep3bApprox Q A_hat k‖ + ‖E‖ := by
      rw [hB_decomp]
      exact norm_sub_le _ _
    linarith
  have hfull_decomp :
      B - algStep3bApprox Q A_hat k =
        (filterRows B S_ret - algStep3bApprox Q A_hat k) + filterRows B (advRows S_ret) := by
    rw [sub_add_eq_add_sub, ← eq_filterRows_add_filterRows_advRows B S_ret]
  have h3 :
      ‖B - algStep3bApprox Q A_hat k‖ ≤
        ‖(1 - Q * Qᵀ) * A_hat‖ + ‖B - B.truncatedSVD k‖ + 2 * ‖E‖ +
          ‖filterRows B (advRows S_ret)‖ := by
    have htriF :
        ‖B - algStep3bApprox Q A_hat k‖ ≤
          ‖filterRows B S_ret - algStep3bApprox Q A_hat k‖ +
            ‖filterRows B (advRows S_ret)‖ := by
      rw [hfull_decomp]
      exact norm_add_le _ _
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Wedin `sin Θ` Submatrix Perturbation Bound** (`main.tex:439, 516–521`): for `1 ≤ k`, top-`k`
left singular bases `U, Uhat` of `filterRows B S_ret` and `filterRows A S_ret`, and decomposition
`filterRows A S_ret = filterRows B S_ret + E` satisfying the singular-value gap condition
`0 < (filterRows B S_ret).singularValue (k - 1) - (filterRows B S_ret).singularValue k - ‖E‖`,
the projector perturbation satisfies both the spectral-norm and Frobenius-norm Wedin bounds via
`Matrix.wedin_sinTheta_bound`. -/
theorem wedin_sinTheta_filterRows_le {A B E : Matrix (Fin m) (Fin n) ℝ}
    {S_ret : Finset (Fin m)} {k : ℕ} (hk : 1 ≤ k)
    {U Uhat : Matrix (Fin m) (Fin k) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (filterRows B S_ret) k U)
    (hUhat : Matrix.IsTopLeftSingularBasis (filterRows A S_ret) k Uhat)
    (hA : filterRows A S_ret = filterRows B S_ret + E)
    (hgap : 0 < (filterRows B S_ret).singularValue (k - 1) -
      (filterRows B S_ret).singularValue k - ‖E‖) :
    Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
        Matrix.spectralNorm E /
          ((filterRows B S_ret).singularValue (k - 1) -
            (filterRows B S_ret).singularValue k - Matrix.spectralNorm E) ∧
      Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
        ‖E‖ /
          ((filterRows B S_ret).singularValue (k - 1) -
            (filterRows B S_ret).singularValue k - ‖E‖) := by
  have hsub : filterRows A S_ret - filterRows B S_ret = E := by
    rw [hA, add_sub_cancel_left]
  have hspec_le : Matrix.spectralNorm E ≤ ‖E‖ := Matrix.spectralNorm_le_frobenius_norm E
  have hgap_spec :
      0 < (filterRows B S_ret).singularValue (k - 1) -
        (filterRows B S_ret).singularValue k - Matrix.spectralNorm E := by
    linarith
  have hwedin :
      Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
        Matrix.spectralNorm E /
          ((filterRows B S_ret).singularValue (k - 1) -
            (filterRows B S_ret).singularValue k - Matrix.spectralNorm E) := by
    have hw := Matrix.wedin_sinTheta_bound hk hU hUhat (by rwa [hsub])
    rwa [hsub] at hw
  refine ⟨hwedin, hwedin.trans ?_⟩
  rw [div_le_div_iff₀ hgap_spec hgap]
  have hspec_nn : 0 ≤ Matrix.spectralNorm E := Matrix.spectralNorm_nonneg E
  nlinarith

/-- **Clean-Submatrix Wedin `sin Θ` Perturbation Bound** (`main.tex:439, 516–521`): when
`A = B + N`, clean-row noise satisfies `rowNorm N i ≤ δ` on `S_clean`, and `U, Uhat` are top-`k`
left singular bases (`1 ≤ k`) of `filterRows B S_clean` and `filterRows A S_clean` with gap
`0 < (filterRows B S_clean).singularValue (k - 1) - (filterRows B S_clean).singularValue k -
√|S_clean| * δ`, the subspace distance `Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ)` is bounded
by `√|S_clean| * δ / ((filterRows B S_clean).singularValue (k - 1) -
(filterRows B S_clean).singularValue k - √|S_clean| * δ)`. -/
theorem wedin_sinTheta_filterRows_clean_le {A B N : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hABN : A = B + N) (hδ : 0 ≤ δ) (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ)
    {U Uhat : Matrix (Fin m) (Fin k) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (filterRows B S_clean) k U)
    (hUhat : Matrix.IsTopLeftSingularBasis (filterRows A S_clean) k Uhat)
    (hgap : 0 < (filterRows B S_clean).singularValue (k - 1) -
      (filterRows B S_clean).singularValue k - √(S_clean.card : ℝ) * δ) :
    Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      (√(S_clean.card : ℝ) * δ) /
        ((filterRows B S_clean).singularValue (k - 1) -
          (filterRows B S_clean).singularValue k - √(S_clean.card : ℝ) * δ) := by
  have hA : filterRows A S_clean = filterRows B S_clean + filterRows N S_clean := by
    rw [hABN, filterRows_add]
  have hE : ‖filterRows N S_clean‖ ≤ √(S_clean.card : ℝ) * δ :=
    frobenius_norm_filterRows_noise_le N S_clean hδ hN
  have hgapE :
      0 < (filterRows B S_clean).singularValue (k - 1) -
        (filterRows B S_clean).singularValue k - ‖filterRows N S_clean‖ := by
    linarith
  have hw := (wedin_sinTheta_filterRows_le hk hU hUhat hA hgapE).2
  refine hw.trans ?_
  rw [div_le_div_iff₀ hgapE hgap]
  have hEnn : 0 ≤ ‖filterRows N S_clean‖ := norm_nonneg _
  nlinarith

end SubmatrixApproximationBounds

/-! ### 3. Appendix A.4 worked numerical example and false-positive check -/

section WorkedExample

/-- Upper bound `falsePositiveBound 3 = 2 * exp (-9 / 2) ≤ 1` used in the Appendix A.2
evaluation. -/
theorem falsePositiveBound_three_le_one :
    falsePositiveBound 3 ≤ 1 := by
  rw [falsePositiveBound_def]
  have hexp : (9 / 2 : ℝ) + 1 ≤ Real.exp (9 / 2) := Real.add_one_le_exp (9 / 2)
  have hneg : (-(3 : ℝ) ^ 2 / 2) = -(9 / 2 : ℝ) := by norm_num
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp (9 / 2))⁻¹ ≤ (11 / 2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  linarith

/-- Lower bound `1 / 100 < falsePositiveBound 3`, certifying that Appendix A.4 (`main.tex:1064`)
underestimates `2 * exp (-9 / 2) ≈ 0.0222` when reporting `≈ 0.0027`. -/
theorem falsePositiveBound_three_gt :
    (1 / 100 : ℝ) < falsePositiveBound 3 := by
  rw [falsePositiveBound_def]
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpow : (5 / 6 : ℝ) ^ 27 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 27 :=
    pow_le_pow_left₀ (by norm_num) h1 27
  have hexp : Real.exp (-(1 / 6 : ℝ)) ^ 27 = Real.exp (-(3 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp] at hpow
  have hnum : (1 / 100 : ℝ) < 2 * (5 / 6 : ℝ) ^ 27 := by norm_num
  linarith

/-- **Appendix A.4 Worked Example Verification** (`main.tex:1059–1078`): for the concrete
parameters `ε = 1 / 10`, `κ = 5`, `α = 1 / 10`, `γ = 2`, `δ = 1`, `maxB = 5`, and rounded
constants `C₁ = 2.85 = 285 / 100` and `C₂ = 0.16 = 16 / 100`, we have
`crossTermConst (1 / 10) = 1.1`, `separationErrorPsi (1 / 10) 2 5 = 1.25`, and
`appendixErrorEta (285 / 100) (16 / 100) 1 5 (1 / 10) 2 5 = 0.77`. -/
theorem worked_example_parameter_bounds :
    crossTermConst (1 / 10) = 11 / 10 ∧
      separationErrorPsi (1 / 10) 2 5 = 5 / 4 ∧
      appendixErrorEta (285 / 100) (16 / 100) 1 5 (1 / 10) 2 5 = 77 / 100 := by
  rw [crossTermConst_def, separationErrorPsi_def, appendixErrorEta_def, separationErrorPsi_def]
  norm_num

end WorkedExample

end Papers.arxiv_2504_02432
