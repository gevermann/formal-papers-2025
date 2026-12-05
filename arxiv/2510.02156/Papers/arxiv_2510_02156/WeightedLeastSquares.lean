module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02156.BlockRegularization

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Least-Squares Convergence of Regularized Block-Kaczmarz and Intended-Domain Benchmark

This module formalizes under standard Lean axioms the weighted least-squares convergence theory
for regularized block-Kaczmarz sampling (Appendix Section 5.2 of `arXiv:2510.02156`), an
inconsistent-system counterexample separating the randomized inner loop from the greedy-residual
outer step, and a joint non-vacuity benchmark on an overdetermined ill-conditioned system:

1. **Block operators (`blockRegInv`, `blockWeightMatrix`, `blockProjMatrix`)**: positive
   definiteness / semidefiniteness, `P(S) = Aᵀ W(S) A`, the affine decomposition of `regBlockStep`,
   and `PosDef` contraction `1 - P(S) = lam • (A_Sᵀ A_S + lam • 1)⁻¹`.
2. **Expected operators (`expectedWeightMatrix`, `expectedProjMatrix`) and row-covering laws**:
   Bochner expectations over `μ.toMeasure`, `IsRowCoveringBlockLaw` (discharged unconditionally for
   `orthogonalityPMF` and `uniformBlockPMF` on contiguous partitions), `W̄.PosDef`,
   `(1 - P̄).PosDef`, `ker P̄ = ker A`, `range P̄ = range Aᵀ`, and `0 < σ_min⁺(P̄) < 1`.
3. **Weighted minimum-norm least-squares solution (`weightedMinNormLS`, `weightedLSResidual`)**:
   `weightedSqNorm`, `IsWeightedLeastSquaresSol`, row-space membership, `P̄ x^(μ) = Aᵀ W̄ b`, global
   `W̄`-least-squares optimality, unique row-space and minimum-Euclidean-norm characterizations, and
   consistent collapse `x^(μ) = x_⋆`.
4. **Mean-error convergence (`samplePathPMF`) and greedy-step bias counterexample**:
   exact mean recurrence `𝔼[x_T] - x^(μ) = (1 - P̄)^T (x₀ - x^(μ))`, exponential mean-error bound
   `‖𝔼[x_T] - x^(μ)‖ ≤ (1 - σ_min⁺(P̄))^T ‖x₀ - x^(μ)‖` for `x₀ ∈ range Aᵀ`, and a `3 × 1`
   inconsistent counterexample showing that the greedy top-residual step in `rorBkAlgoStep` biases
   the expected iterate to `1 / 2` away from `x^(μ) = 0`.
5. **Joint non-vacuity intended-domain benchmark (`intended_domain_ill_conditioned_benchmark`)**:
   a `4 × 3` full-column-rank ill-conditioned consistent system partitioned into `2` contiguous
   `2 × 3` rank-`2` underdetermined blocks, simultaneously inhabiting all paper hypotheses.

## Main declarations

- `blockRegInv`, `posDef_blockRegInv`, `blockWeightMatrix`, `posSemidef_blockWeightMatrix`,
  `blockProjMatrix`, `blockProjMatrix_eq_transpose_mul_blockWeightMatrix_mul`,
  `regBlockStep_rowSubmatrix_eq_affine`, `posSemidef_blockProjMatrix`,
  `posDef_one_sub_blockProjMatrix`.
- `expectedWeightMatrix`, `expectedProjMatrix`,
  `expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul`, `IsRowCoveringBlockLaw`,
  `uniformBlockPMF`, `isRowCoveringBlockLaw_orthogonalityPMF_contiguous`,
  `isRowCoveringBlockLaw_uniformBlockPMF_contiguous`, `posDef_expectedWeightMatrix`,
  `posDef_one_sub_expectedProjMatrix`, `ker_expectedProjMatrix_eq_ker`,
  `range_expectedProjMatrix_eq_range_transpose`, `minPosSingularValue_expectedProjMatrix_lt_one`.
- `weightedSqNorm`, `IsWeightedLeastSquaresSol`, `weightedMinNormLS`, `weightedLSResidual`,
  `weightedMinNormLS_mem_range_transpose`, `expectedProjMatrix_weightedMinNormLS_eq`,
  `isWeightedLeastSquaresSol_weightedMinNormLS`,
  `existsUnique_isWeightedLeastSquaresSol_mem_range_transpose`,
  `norm_weightedMinNormLS_le_of_isWeightedLeastSquaresSol`,
  `existsUnique_isWeightedLeastSquaresSol_norm_le`, `weightedMinNormLS_eq_minNormSol_of_consistent`.
- `samplePathPMF`, `expected_regBlockInnerLoop_sub_weightedMinNormLS`,
  `norm_expected_regBlockIter_sub_weightedMinNormLS_le`,
  `norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le`,
  `not_expected_rorBkAlgoStep_sub_le_inconsistent`, `intended_domain_ill_conditioned_benchmark`.

## Source correspondence

- `manuscript.tex`, Section 2 line 259 and Appendix Subsection 5.2
  (`\label{eq:w_p}`, lines 651–655): `blockRegInv`, `blockWeightMatrix`, `blockProjMatrix`,
  `expectedWeightMatrix`, `expectedProjMatrix`, `IsRowCoveringBlockLaw`, `uniformBlockPMF`,
  `posDef_expectedWeightMatrix`, `posDef_one_sub_expectedProjMatrix`,
  `ker_expectedProjMatrix_eq_ker`, `range_expectedProjMatrix_eq_range_transpose`,
  `minPosSingularValue_expectedProjMatrix_lt_one`.
- Appendix Subsection 5.2 (`\label{define_xr}`, lines 656–659): `weightedSqNorm`,
  `IsWeightedLeastSquaresSol`, `weightedMinNormLS`, `weightedLSResidual`,
  `weightedMinNormLS_mem_range_transpose`, `expectedProjMatrix_weightedMinNormLS_eq`,
  `isWeightedLeastSquaresSol_weightedMinNormLS`,
  `existsUnique_isWeightedLeastSquaresSol_mem_range_transpose`,
  `norm_weightedMinNormLS_le_of_isWeightedLeastSquaresSol`,
  `weightedMinNormLS_eq_minNormSol_of_consistent`.
- Appendix Subsection 5.2, Theorem `\label{thm:dobk_for_least_square_problems}` (lines 661–672):
  `samplePathPMF`, `expected_regBlockInnerLoop_sub_weightedMinNormLS`,
  `norm_expected_regBlockIter_sub_weightedMinNormLS_le`,
  `norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le`,
  `not_expected_rorBkAlgoStep_sub_le_inconsistent`, `intended_domain_ill_conditioned_benchmark`.

## Formalization notes

- Theorem `\label{thm:dobk_for_least_square_problems}` (lines 661–672 of `arXiv:2510.02156`)
  states `‖𝔼[x_T] - x^(μ)‖ ≤ (1 - α)^T ‖x_0 - x^(μ)‖` for `\label{algo:roar-bk}`, citing Theorem
  4.1 of Goldshlager, Hu, and Lin (`arXiv:2502.00882`, `\cite{ReRBK}`). That bound holds for the
  i.i.d. `μ`-sampled regularized block-Kaczmarz updates
  (`norm_expected_regBlockIter_sub_weightedMinNormLS_le`,
  `norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le`) and on consistent systems where
  `x^(μ) = x_⋆`, whereas on inconsistent least-squares problems the deterministic top-residual step
  (lines 201–203 of `\label{algo:roar-bk}`) biases the expected iterate away from `x^(μ)`
  (`not_expected_rorBkAlgoStep_sub_le_inconsistent`).
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

private lemma one_toEuclideanLin_apply {k : Type*} [Fintype k] [DecidableEq k]
    (v : EuclideanSpace ℝ k) : (1 : Matrix k k ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

private lemma dotProduct_mulVec_eq_inner {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (x : k → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪M.toEuclideanLin (WithLp.toLp 2 x), WithLp.toLp 2 x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

/-! ### 1. Block Regularized Inverse, Block Weight Operator, and Block Projection Operator -/

section BlockOperators

variable {m n ℓ : Type*} [Fintype n] [Fintype ℓ] [DecidableEq ℓ]

/-- Regularized outer-Gram inverse $M(B) = (B B^T + \tilde{\lambda} I)^{-1}$ of a row block `B`. -/
noncomputable def blockRegInv (B : Matrix ℓ n ℝ) (lam : ℝ) : Matrix ℓ ℓ ℝ :=
  (B * Bᵀ + lam • (1 : Matrix ℓ ℓ ℝ))⁻¹
/-- Definitional expansion of `blockRegInv`. -/
theorem blockRegInv_def (B : Matrix ℓ n ℝ) (lam : ℝ) :
    blockRegInv B lam = (B * Bᵀ + lam • (1 : Matrix ℓ ℓ ℝ))⁻¹ := rfl
/-- At the zero block matrix, `blockRegInv 0 lam` equals `lam⁻¹ • 1`. -/
@[simp, grind =] theorem blockRegInv_zero_left (lam : ℝ) :
    blockRegInv (0 : Matrix ℓ n ℝ) lam = lam⁻¹ • (1 : Matrix ℓ ℓ ℝ) := by
  rw [blockRegInv_def, Matrix.zero_mul, zero_add]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · exact Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hlam,
        one_smul]
/-- For `0 < lam`, `blockRegInv B lam` is symmetric positive definite (`PosDef`). -/
theorem posDef_blockRegInv (B : Matrix ℓ n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (blockRegInv B lam).PosDef := (posDef_mul_transpose_add_smul_one B hlam).inv
/-- Transpose invariance of `blockRegInv`. -/
@[simp, grind =] theorem transpose_blockRegInv (B : Matrix ℓ n ℝ) (lam : ℝ) :
    (blockRegInv B lam)ᵀ = blockRegInv B lam := by
  have hh : (blockRegInv B lam).IsHermitian := by
    rw [blockRegInv_def, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv]
    congr 1; simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_iff_isSymm.mp hh

/-- Block weight matrix $W(S) = I_S^T M(A_S) I_S \in M_{m \times m}(\mathbb{R})$. -/
noncomputable def blockWeightMatrix [DecidableEq m] (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    Matrix m m ℝ :=
  (rowSelectMatrix m ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam * rowSelectMatrix m ι
/-- Definitional expansion of `blockWeightMatrix`. -/
theorem blockWeightMatrix_def [DecidableEq m] (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    blockWeightMatrix A ι lam =
      (rowSelectMatrix m ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam * rowSelectMatrix m ι := rfl
/-- `blockWeightMatrix A ι lam` is symmetric (`W(S)ᵀ = W(S)`). -/
@[simp, grind =] theorem transpose_blockWeightMatrix [DecidableEq m] (A : Matrix m n ℝ)
    (ι : ℓ ↪ m) (lam : ℝ) : (blockWeightMatrix A ι lam)ᵀ = blockWeightMatrix A ι lam := by
  rw [blockWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_blockRegInv, Matrix.mul_assoc]
/-- For `0 < lam`, `blockWeightMatrix A ι lam` is symmetric positive semidefinite. -/
theorem posSemidef_blockWeightMatrix [Finite m] [DecidableEq m] (A : Matrix m n ℝ) (ι : ℓ ↪ m)
    {lam : ℝ} (hlam : 0 < lam) : (blockWeightMatrix A ι lam).PosSemidef := by
  rw [blockWeightMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_blockRegInv (A.rowSubmatrix ι) hlam).posSemidef.conjTranspose_mul_mul_same
    (rowSelectMatrix m ι)

private lemma dotProduct_blockWeightMatrix_mulVec [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (ι : ℓ ↪ m) (lam : ℝ) (x : m → ℝ) :
    star x ⬝ᵥ (blockWeightMatrix A ι lam *ᵥ x) =
      star (fun j : ℓ ↦ x (ι j)) ⬝ᵥ
        (blockRegInv (A.rowSubmatrix ι) lam *ᵥ fun j : ℓ ↦ x (ι j)) := by
  have hq := (rowSelectMatrix m ι).inner_toEuclideanLin_toEuclideanLin
    (blockRegInv (A.rowSubmatrix ι) lam) (WithLp.toLp 2 x)
  have hsub : (rowSelectMatrix m ι).toEuclideanLin (WithLp.toLp 2 x) =
      WithLp.toLp 2 (fun j : ℓ ↦ x (ι j)) := by
    rw [← rowSubvec_def]; exact WithLp.ofLp_injective 2 (by ext j; simp)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← blockWeightMatrix_def, hsub] at hq
  rw [dotProduct_mulVec_eq_inner, real_inner_comm, ← hq, real_inner_comm,
    ← dotProduct_mulVec_eq_inner]

/-- Block projection operator $P(S) = A_S^T M(A_S) A_S \in M_{n \times n}(\mathbb{R})$. -/
noncomputable def blockProjMatrix (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) : Matrix n n ℝ :=
  (A.rowSubmatrix ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam * A.rowSubmatrix ι
/-- Definitional expansion of `blockProjMatrix`. -/
theorem blockProjMatrix_def (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    blockProjMatrix A ι lam =
      (A.rowSubmatrix ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam * A.rowSubmatrix ι := rfl
/-- On the zero system matrix, `blockProjMatrix 0 ι lam = 0`. -/
@[simp, grind =] theorem blockProjMatrix_zero_left (ι : ℓ ↪ m) (lam : ℝ) :
    blockProjMatrix (0 : Matrix m n ℝ) ι lam = 0 := by
  have h0 : (0 : Matrix m n ℝ).rowSubmatrix ι = 0 := by ext j k; simp
  rw [blockProjMatrix_def, h0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul]
/-- `blockProjMatrix A ι lam` is symmetric (`P(S)ᵀ = P(S)`). -/
@[simp, grind =] theorem transpose_blockProjMatrix (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    (blockProjMatrix A ι lam)ᵀ = blockProjMatrix A ι lam := by
  rw [blockProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_blockRegInv, Matrix.mul_assoc]
/-- For `0 < lam`, `blockProjMatrix A ι lam` is symmetric positive semidefinite. -/
theorem posSemidef_blockProjMatrix (A : Matrix m n ℝ) (ι : ℓ ↪ m) {lam : ℝ} (hlam : 0 < lam) :
    (blockProjMatrix A ι lam).PosSemidef := by
  rw [blockProjMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_blockRegInv (A.rowSubmatrix ι) hlam).posSemidef.conjTranspose_mul_mul_same
    (A.rowSubmatrix ι)

private lemma transpose_rowSubmatrix_mul_blockRegInv_mul_rowSelectMatrix [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    (A.rowSubmatrix ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam * rowSelectMatrix m ι =
      Aᵀ * blockWeightMatrix A ι lam := by
  have hAt : (A.rowSubmatrix ι)ᵀ = Aᵀ * (rowSelectMatrix m ι)ᵀ := by
    rw [← rowSelectMatrix_mul_eq_rowSubmatrix A ι, Matrix.transpose_mul]
  rw [blockWeightMatrix_def, hAt]; simp only [Matrix.mul_assoc]

/-- **Block congruence identity**: `P(S) = Aᵀ * W(S) * A`. -/
theorem blockProjMatrix_eq_transpose_mul_blockWeightMatrix_mul [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (ι : ℓ ↪ m) (lam : ℝ) :
    blockProjMatrix A ι lam = Aᵀ * blockWeightMatrix A ι lam * A := by
  rw [← transpose_rowSubmatrix_mul_blockRegInv_mul_rowSelectMatrix, Matrix.mul_assoc,
    rowSelectMatrix_mul_eq_rowSubmatrix, ← blockProjMatrix_def]

/-- **Affine operator decomposition of `regBlockStep`**. -/
theorem regBlockStep_rowSubmatrix_eq_affine [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ℓ ↪ m) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    regBlockStep (A.rowSubmatrix ι) (rowSubvec b ι) lam x =
      ((1 : Matrix n n ℝ) - blockProjMatrix A ι lam).toEuclideanLin x +
        (Aᵀ * blockWeightMatrix A ι lam).toEuclideanLin b := by
  rw [regBlockStep_def, ← blockRegInv_def, rowSubvec_def, map_sub]
  have hb : ((A.rowSubmatrix ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam).toEuclideanLin
      ((rowSelectMatrix m ι).toEuclideanLin b) =
      (Aᵀ * blockWeightMatrix A ι lam).toEuclideanLin b := by
    rw [← transpose_rowSubmatrix_mul_blockRegInv_mul_rowSelectMatrix]
    exact WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  have hx : ((A.rowSubmatrix ι)ᵀ * blockRegInv (A.rowSubmatrix ι) lam).toEuclideanLin
      ((A.rowSubmatrix ι).toEuclideanLin x) = (blockProjMatrix A ι lam).toEuclideanLin x := by
    rw [blockProjMatrix_def]
    exact WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  rw [hb, hx, map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]; abel

/-- For `0 < lam`, `1 - blockProjMatrix A ι lam` is symmetric positive definite (`PosDef`). -/
theorem posDef_one_sub_blockProjMatrix [DecidableEq n] (A : Matrix m n ℝ) (ι : ℓ ↪ m) {lam : ℝ}
    (hlam : 0 < lam) : ((1 : Matrix n n ℝ) - blockProjMatrix A ι lam).PosDef := by
  rw [blockProjMatrix_def, blockRegInv_def,
    one_sub_transpose_mul_inv_mul_eq (A.rowSubmatrix ι) hlam]
  exact (posDef_transpose_mul_add_smul_one (A.rowSubmatrix ι) hlam).inv.smul hlam

end BlockOperators

/-! ### 2. Expected Weight `W̄`, Expected Projection `P̄`, Row-Covering Laws, and Spectrum -/

section ExpectedOperators

private lemma integral_pmf_fintype {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : PMF α) (f : α → E) :
    ∫ a, f a ∂D.toMeasure = ∑ a : α, (D a).toReal • f a := by
  have hfin : D.support.Finite := Set.toFinite _
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

private lemma sum_fintype_pmf_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, D a = 1 := by
  have h := D.tsum_coe; rwa [tsum_fintype] at h

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ D.apply_ne_top a), sum_fintype_pmf_eq_one D,
    ENNReal.toReal_one]

/-- Expected block weight matrix $\bar{W} = \mathbb{E}_{t \sim \mu}[W(\iota_t)]$ integrated against
`μ.toMeasure`. -/
noncomputable def expectedWeightMatrix {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [MeasurableSpace τ] {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) : Matrix m m ℝ :=
  ∫ t, blockWeightMatrix A (ι t) lam ∂μ.toMeasure
/-- Definitional expansion of `expectedWeightMatrix`. -/
theorem expectedWeightMatrix_def {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [MeasurableSpace τ] {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) :
    expectedWeightMatrix A ι lam μ = ∫ t, blockWeightMatrix A (ι t) lam ∂μ.toMeasure := rfl
/-- Finite-sum formula for `expectedWeightMatrix`. -/
@[simp] theorem expectedWeightMatrix_eq_sum {m n τ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) :
    expectedWeightMatrix A ι lam μ =
      ∑ t : τ, (μ t).toReal • blockWeightMatrix A (ι t) lam :=
  integral_pmf_fintype μ fun t ↦ blockWeightMatrix A (ι t) lam

/-- Expected block projection matrix $\bar{P} = \mathbb{E}_{t \sim \mu}[P(\iota_t)]$ integrated
against `μ.toMeasure`. -/
noncomputable def expectedProjMatrix {m n τ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace τ] {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) : Matrix n n ℝ :=
  ∫ t, blockProjMatrix A (ι t) lam ∂μ.toMeasure
/-- Definitional expansion of `expectedProjMatrix`. -/
theorem expectedProjMatrix_def {m n τ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace τ] {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) :
    expectedProjMatrix A ι lam μ = ∫ t, blockProjMatrix A (ι t) lam ∂μ.toMeasure := rfl
/-- Finite-sum formula for `expectedProjMatrix`. -/
@[simp] theorem expectedProjMatrix_eq_sum {m n τ : Type*} [Fintype n] [DecidableEq n]
    [Fintype τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) :
    expectedProjMatrix A ι lam μ =
      ∑ t : τ, (μ t).toReal • blockProjMatrix A (ι t) lam :=
  integral_pmf_fintype μ fun t ↦ blockProjMatrix A (ι t) lam

section RowCoveringLaws

/-- Row-covering block sampling predicate: every row index `i : m` lies in `Set.range (ι t)` for
at least one block `t : τ` sampled with nonzero probability `μ t ≠ 0`. -/
def IsRowCoveringBlockLaw {m τ : Type*} {r : τ → Type*} (ι : ∀ t : τ, r t ↪ m) (μ : PMF τ) :
    Prop := ∀ i : m, ∃ t : τ, μ t ≠ 0 ∧ i ∈ Set.range (ι t)
/-- Definitional expansion of `IsRowCoveringBlockLaw`. -/
theorem isRowCoveringBlockLaw_def {m τ : Type*} {r : τ → Type*} (ι : ∀ t : τ, r t ↪ m)
    (μ : PMF τ) :
    IsRowCoveringBlockLaw ι μ ↔ ∀ i : m, ∃ t : τ, μ t ≠ 0 ∧ i ∈ Set.range (ι t) := Iff.rfl
/-- Simplification characterization of `IsRowCoveringBlockLaw`. -/
@[simp, grind =] theorem isRowCoveringBlockLaw_iff {m τ : Type*} {r : τ → Type*}
    {ι : ∀ t : τ, r t ↪ m} {μ : PMF τ} :
    IsRowCoveringBlockLaw ι μ ↔ ∀ i : m, ∃ t : τ, μ t ≠ 0 ∧ i ∈ Set.range (ι t) := Iff.rfl

/-- Discrete uniform sampling distribution `PMF τ` over a nonempty finite block index type `τ`. -/
noncomputable def uniformBlockPMF (τ : Type*) [Fintype τ] [Nonempty τ] : PMF τ :=
  PMF.ofFintype (fun _ : τ ↦ (Fintype.card τ : ℝ≥0∞)⁻¹) <| by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]
/-- Definitional expansion of `uniformBlockPMF`. -/
theorem uniformBlockPMF_def (τ : Type*) [Fintype τ] [Nonempty τ] :
    uniformBlockPMF τ = PMF.ofFintype (fun _ : τ ↦ (Fintype.card τ : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]) := rfl
/-- Mass assigned to `t : τ` under `uniformBlockPMF τ`. -/
theorem uniformBlockPMF_apply (τ : Type*) [Fintype τ] [Nonempty τ] (t : τ) :
    uniformBlockPMF τ t = (Fintype.card τ : ℝ≥0∞)⁻¹ := by simp [uniformBlockPMF_def]
/-- Real probability mass `(uniformBlockPMF τ t).toReal = (Fintype.card τ : ℝ)⁻¹`. -/
@[simp, grind =] theorem toReal_uniformBlockPMF (τ : Type*) [Fintype τ] [Nonempty τ] (t : τ) :
    (uniformBlockPMF τ t).toReal = (Fintype.card τ : ℝ)⁻¹ := by
  rw [uniformBlockPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
/-- `uniformBlockPMF τ` has full support `Set.univ`. -/
@[simp, grind =] theorem support_uniformBlockPMF (τ : Type*) [Fintype τ] [Nonempty τ] :
    (uniformBlockPMF τ).support = Set.univ := by
  ext t; refine ⟨fun _ ↦ trivial, fun _ ↦ (PMF.mem_support_iff _ _).mpr ?_⟩
  rw [uniformBlockPMF_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Effective-orthogonality sampling `orthogonalityPMF A ι` satisfies `IsRowCoveringBlockLaw`
for every block family `ι` whose ranges cover `m`. -/
theorem isRowCoveringBlockLaw_orthogonalityPMF {m n τ : Type*} [Fintype n] [Fintype τ] [Nonempty τ]
    {r : τ → Type*} [∀ t, Fintype (r t)] (A : Matrix m n ℝ) (ι : ∀ t : τ, r t ↪ m)
    (hcov : ∀ i : m, ∃ t : τ, i ∈ Set.range (ι t)) :
    IsRowCoveringBlockLaw ι (orthogonalityPMF A ι) := fun i ↦ by
  obtain ⟨t, ht⟩ := hcov i; exact ⟨t, orthogonalityPMF_ne_zero A ι t, ht⟩

/-- Uniform block sampling `uniformBlockPMF τ` satisfies `IsRowCoveringBlockLaw` for every block
family `ι` whose ranges cover `m`. -/
theorem isRowCoveringBlockLaw_uniformBlockPMF {m τ : Type*} [Fintype τ] [Nonempty τ]
    {r : τ → Type*} (ι : ∀ t : τ, r t ↪ m) (hcov : ∀ i : m, ∃ t : τ, i ∈ Set.range (ι t)) :
    IsRowCoveringBlockLaw ι (uniformBlockPMF τ) := fun i ↦ by
  obtain ⟨t, ht⟩ := hcov i; exact ⟨t, (PMF.mem_support_iff _ t).mp (by simp), ht⟩

/-- Unconditional row-covering property of `orthogonalityPMF` on contiguous partitions (`0 < k`). -/
theorem isRowCoveringBlockLaw_orthogonalityPMF_contiguous {m k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (hk : 0 < k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    IsRowCoveringBlockLaw (contiguousBlockEmbed m k)
      (orthogonalityPMF A (contiguousBlockEmbed m k)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine isRowCoveringBlockLaw_orthogonalityPMF A (contiguousBlockEmbed m k) fun i ↦ ?_
  obtain ⟨t, ht, -⟩ := existsUnique_mem_contiguousBlockFinset hk i
  exact ⟨t, ⟨⟨i, ht⟩, rfl⟩⟩

/-- Unconditional row-covering property of `uniformBlockPMF` on contiguous partitions (`0 < k`). -/
theorem isRowCoveringBlockLaw_uniformBlockPMF_contiguous (m : ℕ) {k : ℕ} (hk : 0 < k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    IsRowCoveringBlockLaw (contiguousBlockEmbed m k) (uniformBlockPMF (Fin k)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine isRowCoveringBlockLaw_uniformBlockPMF (contiguousBlockEmbed m k) fun i ↦ ?_
  obtain ⟨t, ht, -⟩ := existsUnique_mem_contiguousBlockFinset hk i
  exact ⟨t, ⟨⟨i, ht⟩, rfl⟩⟩

end RowCoveringLaws

section PosDefAndSpectrum

variable {m n τ : Type*} [Fintype n] [DecidableEq n]
  [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
  {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]

omit [DecidableEq n] in
/-- For `0 < lam`, `expectedWeightMatrix A ι lam μ` is positive semidefinite. -/
theorem posSemidef_expectedWeightMatrix [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (ι : ∀ t, r t ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) :
    (expectedWeightMatrix A ι lam μ).PosSemidef := by
  cases nonempty_fintype τ; rw [expectedWeightMatrix_eq_sum]
  exact Matrix.posSemidef_sum Finset.univ fun t _ ↦
    (posSemidef_blockWeightMatrix A (ι t) hlam).smul ENNReal.toReal_nonneg

/-- For `0 < lam`, `expectedProjMatrix A ι lam μ` is positive semidefinite. -/
theorem posSemidef_expectedProjMatrix (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ}
    (hlam : 0 < lam) (μ : PMF τ) : (expectedProjMatrix A ι lam μ).PosSemidef := by
  cases nonempty_fintype τ; rw [expectedProjMatrix_eq_sum]
  exact Matrix.posSemidef_sum Finset.univ fun t _ ↦
    (posSemidef_blockProjMatrix A (ι t) hlam).smul ENNReal.toReal_nonneg

/-- **Expected congruence identity**: `expectedProjMatrix A ι lam μ =
Aᵀ * expectedWeightMatrix A ι lam μ * A` ($\bar{P} = A^T \bar{W} A$). -/
theorem expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) :
    expectedProjMatrix A ι lam μ = Aᵀ * expectedWeightMatrix A ι lam μ * A := by
  cases nonempty_fintype τ
  rw [expectedProjMatrix_eq_sum, expectedWeightMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, blockProjMatrix_eq_transpose_mul_blockWeightMatrix_mul]

private lemma one_sub_expectedProjMatrix_eq_sum {τ' : Type*} [Fintype τ'] [MeasurableSpace τ']
    [MeasurableSingletonClass τ'] {r' : τ' → Type*} [∀ t, Fintype (r' t)] [∀ t, DecidableEq (r' t)]
    (A : Matrix m n ℝ) (ι : ∀ t, r' t ↪ m) (lam : ℝ) (μ : PMF τ') :
    (1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ =
      ∑ t : τ', (μ t).toReal • ((1 : Matrix n n ℝ) - blockProjMatrix A (ι t) lam) := by
  rw [expectedProjMatrix_eq_sum]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_pmf_toReal_eq_one μ, one_smul]

/-- **Positive definiteness of `1 - P̄`**: for `0 < lam` and any `μ : PMF τ`,
`1 - expectedProjMatrix A ι lam μ` is symmetric positive definite (`PosDef`). -/
theorem posDef_one_sub_expectedProjMatrix (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ}
    (hlam : 0 < lam) (μ : PMF τ) :
    ((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ).PosDef := by
  classical
  cases nonempty_fintype τ
  let s : Finset τ := Finset.univ.filter fun t : τ ↦ μ t ≠ 0
  obtain ⟨t₀, ht₀⟩ := μ.support_nonempty
  have hs : s.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
  have hsum_eq : ∑ t : τ, (μ t).toReal • ((1 : Matrix n n ℝ) - blockProjMatrix A (ι t) lam) =
      ∑ t ∈ s, (μ t).toReal • ((1 : Matrix n n ℝ) - blockProjMatrix A (ι t) lam) := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun t _ ht ↦ ?_).symm
    have hμ0 : μ t = 0 := by
      by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
    simp [hμ0]
  rw [one_sub_expectedProjMatrix_eq_sum, hsum_eq]
  exact Matrix.posDef_sum hs fun t ht ↦ (posDef_one_sub_blockProjMatrix A (ι t) hlam).smul
    (ENNReal.toReal_pos (Finset.mem_filter.mp ht).2 (μ.apply_ne_top t))

omit [DecidableEq n] in
/-- **Positive definiteness of `expectedWeightMatrix`** ($\bar{W} \succ 0$): whenever `0 < lam` and
`IsRowCoveringBlockLaw ι μ`, `expectedWeightMatrix A ι lam μ` is symmetric positive definite. -/
theorem posDef_expectedWeightMatrix [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ) :
    (expectedWeightMatrix A ι lam μ).PosDef := by
  cases nonempty_fintype τ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_expectedWeightMatrix A ι hlam μ).isHermitian fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  obtain ⟨t₀, hμt₀, j₀, rfl⟩ := (isRowCoveringBlockLaw_def ι μ).mp hcov i₀
  rw [expectedWeightMatrix_eq_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
  · exact mul_nonneg ENNReal.toReal_nonneg
      ((posSemidef_blockWeightMatrix A (ι t) hlam).dotProduct_mulVec_nonneg x)
  · have hsub_ne : (fun j : r t₀ ↦ x (ι t₀ j)) ≠ 0 := fun h0 ↦ hi₀ (congr_fun h0 j₀)
    have hquad_pos : 0 < star x ⬝ᵥ (blockWeightMatrix A (ι t₀) lam *ᵥ x) := by
      rw [dotProduct_blockWeightMatrix_mulVec]
      exact (posDef_blockRegInv (A.rowSubmatrix (ι t₀)) hlam).dotProduct_mulVec_pos hsub_ne
    exact mul_pos (ENNReal.toReal_pos hμt₀ (μ.apply_ne_top t₀)) hquad_pos

private lemma expectedProjMatrix_eq_transpose_sqrt_mul [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) :
    let R := CFC.sqrt (expectedWeightMatrix A ι lam μ)
    expectedProjMatrix A ι lam μ = (R * A)ᵀ * (R * A) := by
  intro R
  have hWpsd := posSemidef_expectedWeightMatrix A ι hlam μ
  have hRR : Rᵀ * R = expectedWeightMatrix A ι lam μ := by
    have hRsymm : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    rw [hRsymm]; exact CFC.sqrt_mul_sqrt_self _ hWpsd.nonneg
  rw [Matrix.transpose_mul, expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul, ← hRR]
  simp only [Matrix.mul_assoc]

/-- **Kernel identity for `expectedProjMatrix`**: for `0 < lam` and `IsRowCoveringBlockLaw ι μ`,
`LinearMap.ker (expectedProjMatrix A ι lam μ).toEuclideanLin = LinearMap.ker A.toEuclideanLin`. -/
theorem ker_expectedProjMatrix_eq_ker [Finite m] (A : Matrix m n ℝ) {ι : ∀ t, r t ↪ m}
    {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ) :
    LinearMap.ker (expectedProjMatrix A ι lam μ).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin := by
  classical
  cases nonempty_fintype m
  set W := expectedWeightMatrix A ι lam μ
  set R := CFC.sqrt W
  let C := R * A
  have hW : W.PosDef := posDef_expectedWeightMatrix A hlam hcov
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  rw [expectedProjMatrix_eq_transpose_sqrt_mul A ι hlam μ]; ext v; simp only [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hq := C.inner_toEuclideanLin_toEuclideanLin 1 v
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, one_toEuclideanLin_apply,
      hv, inner_zero_right, real_inner_self_eq_norm_sq] at hq
    have hCv : C *ᵥ v.ofLp = 0 :=
      by simpa using congr_arg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))
    apply WithLp.ofLp_injective 2
    have hrec : (W⁻¹ * R) *ᵥ (C *ᵥ v.ofLp) = A *ᵥ v.ofLp := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc W⁻¹ R R, hRR,
        Matrix.nonsing_inv_mul W hdet, Matrix.one_mul]
    simpa [hCv] using hrec.symm
  · have hv0 : A *ᵥ v.ofLp = 0 := by simpa using congr_arg (WithLp.ofLp (p := 2)) hv
    exact WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, hv0])

/-- **Range identity for `expectedProjMatrix`**: for `0 < lam` and `IsRowCoveringBlockLaw ι μ`,
`range P̄.toEuclideanLin = range Aᵀ.toEuclideanLin`. -/
theorem range_expectedProjMatrix_eq_range_transpose [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ) :
    LinearMap.range (expectedProjMatrix A ι lam μ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin := by
  let P := expectedProjMatrix A ι lam μ
  have hPt : Pᵀ = P :=
    Matrix.isHermitian_iff_isSymm.mp (posSemidef_expectedProjMatrix A ι hlam μ).isHermitian
  calc LinearMap.range P.toEuclideanLin
      = LinearMap.range Pᵀ.toEuclideanLin := by rw [hPt]
    _ = (LinearMap.ker P.toEuclideanLin)ᗮ := range_transpose_eq_ker_orthogonal P
    _ = (LinearMap.ker A.toEuclideanLin)ᗮ := by rw [ker_expectedProjMatrix_eq_ker A hlam hcov]
    _ = LinearMap.range Aᵀ.toEuclideanLin := (range_transpose_eq_ker_orthogonal A).symm

private lemma singularValues_eq_eigenvalues_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hSymm : P.toEuclideanLin.IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n) (k : Fin (Fintype.card n)) :
    P.toEuclideanLin.singularValues k = hSymm.eigenvalues hn k := by
  have hμ_nonneg (j : Fin (Fintype.card n)) : 0 ≤ hSymm.eigenvalues hn j := by
    let ej := hSymm.eigenvectorBasis hn j
    have hnorm1 : ‖ej‖ = 1 := (hSymm.eigenvectorBasis hn).orthonormal.1 j
    have hinner : ⟪P.toEuclideanLin ej, ej⟫_ℝ = hSymm.eigenvalues hn j := by
      rw [hSymm.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
    have hpsd_inner : 0 ≤ ⟪P.toEuclideanLin ej, ej⟫_ℝ := by
      have h1 := hP.dotProduct_mulVec_nonneg ej.ofLp
      rwa [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp] at h1
    linarith
  have hadj : LinearMap.adjoint P.toEuclideanLin = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.isHermitian.eq]
  have heig_sq (j : Fin (Fintype.card n)) :
      (LinearMap.adjoint P.toEuclideanLin ∘ₗ P.toEuclideanLin) (hSymm.eigenvectorBasis hn j) =
        ((hSymm.eigenvalues hn j ^ 2 : ℝ) : ℝ) • hSymm.eigenvectorBasis hn j := by
    rw [LinearMap.comp_apply, hadj, hSymm.apply_eigenvectorBasis hn j, map_smul,
      hSymm.apply_eigenvectorBasis hn j, smul_smul, RCLike.ofReal_real_eq_id, id_eq, sq]
  have hant_sq : Antitone (fun j : Fin (Fintype.card n) ↦ hSymm.eigenvalues hn j ^ 2) :=
    fun i j hij ↦ pow_le_pow_left₀ (hμ_nonneg j) (hSymm.eigenvalues_antitone hn hij) 2
  exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg k) (hμ_nonneg k)).mp
    (P.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (hSymm.eigenvectorBasis hn) hant_sq heig_sq k)

private lemma eigenvalues_lt_one_of_posDef_one_sub {P : Matrix n n ℝ}
    (h1P : ((1 : Matrix n n ℝ) - P).PosDef) (hSymm : P.toEuclideanLin.IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n) (k : Fin (Fintype.card n)) :
    hSymm.eigenvalues hn k < 1 := by
  let ek := hSymm.eigenvectorBasis hn k
  have hnorm1 : ‖ek‖ = 1 := (hSymm.eigenvectorBasis hn).orthonormal.1 k
  have he_ne : ek.ofLp ≠ 0 := fun h0 ↦ by
    have : ek = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hnorm1
  have hpos := h1P.dotProduct_mulVec_pos he_ne
  rw [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp] at hpos
  have hinner : ⟪((1 : Matrix n n ℝ) - P).toEuclideanLin ek, ek⟫_ℝ =
      1 - hSymm.eigenvalues hn k := by
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, inner_sub_left,
      hSymm.apply_eigenvectorBasis hn k, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
  linarith

private lemma minPosSingularValue_lt_one_of_posSemidef_of_posDef_one_sub {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (h1P : ((1 : Matrix n n ℝ) - P).PosDef) :
    P.minPosSingularValue < 1 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · have hSymm : P.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
    have hpos : 0 < P.minPosSingularValue := P.minPosSingularValue_pos_iff.mpr hP0
    have hlt_range : P.rank - 1 < Module.finrank ℝ (LinearMap.range P.toEuclideanLin) := by
      rwa [P.minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos
    let k : Fin (Fintype.card n) :=
      ⟨P.rank - 1, hlt_range.trans_le (P.toEuclideanLin.finrank_range_le.trans_eq hn)⟩
    rw [P.minPosSingularValue_def]; change P.toEuclideanLin.singularValues k < 1
    rw [singularValues_eq_eigenvalues_of_posSemidef hP hSymm hn k]
    exact eigenvalues_lt_one_of_posDef_one_sub h1P hSymm hn k

private lemma norm_one_sub_toEuclideanLin_le_of_mem_orthogonal_ker {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (h1P : ((1 : Matrix n n ℝ) - P).PosDef)
    {v : EuclideanSpace ℝ n} (hv : v ∈ (LinearMap.ker P.toEuclideanLin)ᗮ) :
    ‖((1 : Matrix n n ℝ) - P).toEuclideanLin v‖ ≤ (1 - P.minPosSingularValue) * ‖v‖ := by
  rcases eq_or_ne P 0 with rfl | hP0
  · have hv0 : v = 0 := by
      have hker : LinearMap.ker (0 : Matrix n n ℝ).toEuclideanLin = ⊤ := by simp
      rw [hker, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv; exact hv
    simp [hv0]
  · let T := P.toEuclideanLin
    let S := ((1 : Matrix n n ℝ) - P).toEuclideanLin
    have hSymm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
    have hadjS : LinearMap.adjoint S = S := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h1P.isHermitian.eq]
    have hSe (i : Fin (Fintype.card n)) :
        S (hSymm.eigenvectorBasis hn i) =
          (1 - hSymm.eigenvalues hn i) • hSymm.eigenvectorBasis hn i := by
      change ((1 : Matrix n n ℝ) - P).toEuclideanLin (hSymm.eigenvectorBasis hn i) = _
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]
      change hSymm.eigenvectorBasis hn i - T (hSymm.eigenvectorBasis hn i) = _
      rw [hSymm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, sub_smul, one_smul]
    have heigS (i : Fin (Fintype.card n)) :
        (LinearMap.adjoint S ∘ₗ S) (hSymm.eigenvectorBasis hn i) =
          ((1 - hSymm.eigenvalues hn i) ^ 2 : ℝ) • hSymm.eigenvectorBasis hn i := by
      rw [LinearMap.comp_apply, hadjS, hSe i, map_smul, hSe i, smul_smul, sq]
    let s : Set (Fin (Fintype.card n)) := {i | (i : ℕ) < P.rank}
    have hc : 0 ≤ 1 - P.minPosSingularValue :=
      sub_nonneg.mpr (minPosSingularValue_lt_one_of_posSemidef_of_posDef_one_sub hP h1P).le
    have hbound : ∀ i ∈ s,
        (1 - hSymm.eigenvalues hn i) ^ 2 ≤ (1 - P.minPosSingularValue) ^ 2 := fun i hi ↦ by
      have hμ_ge : P.minPosSingularValue ≤ hSymm.eigenvalues hn i := by
        rw [← singularValues_eq_eigenvalues_of_posSemidef hP hSymm hn i, P.minPosSingularValue_def]
        exact T.singularValues_antitone (Nat.le_sub_one_of_lt hi)
      have hμ_lt := eigenvalues_lt_one_of_posDef_one_sub h1P hSymm hn i
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmem : v ∈ (hSymm.eigenvectorBasis hn).spanIndices s := by
      rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi
      have hμ0 : hSymm.eigenvalues hn i = 0 := by
        rw [← singularValues_eq_eigenvalues_of_posSemidef hP hSymm hn i,
          LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← P.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp hi
      have hker : hSymm.eigenvectorBasis hn i ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, hSymm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq,
          hμ0, zero_smul]
      rw [OrthonormalBasis.repr_apply_apply]; exact (Submodule.mem_orthogonal _ _).mp hv _ hker
    exact S.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis
      (hSymm.eigenvectorBasis hn) heigS hc hbound hmem

private lemma minPosSingularValue_expectedProjMatrix_lt_one_unconditional (A : Matrix m n ℝ)
    (ι : ∀ t, r t ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) :
    (expectedProjMatrix A ι lam μ).minPosSingularValue < 1 :=
  minPosSingularValue_lt_one_of_posSemidef_of_posDef_one_sub
    (posSemidef_expectedProjMatrix A ι hlam μ) (posDef_one_sub_expectedProjMatrix A ι hlam μ)

/-- **Two-sided strict spectral sandwich for `expectedProjMatrix`**: whenever `A ≠ 0`, `0 < lam`,
and `IsRowCoveringBlockLaw ι μ`, we have `0 < σ_min⁺(P̄)` and `σ_min⁺(P̄) < 1`. -/
theorem minPosSingularValue_expectedProjMatrix_lt_one [Finite m] {A : Matrix m n ℝ} (hA : A ≠ 0)
    {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ) :
    0 < (expectedProjMatrix A ι lam μ).minPosSingularValue ∧
      (expectedProjMatrix A ι lam μ).minPosSingularValue < 1 := by
  classical
  cases nonempty_fintype m
  refine ⟨(expectedProjMatrix A ι lam μ).minPosSingularValue_pos_iff.mpr fun hP0 ↦ hA ?_,
    minPosSingularValue_expectedProjMatrix_lt_one_unconditional A ι hlam μ⟩
  rw [← Matrix.toEuclideanLin.map_eq_zero_iff, ← LinearMap.ker_eq_top,
    ← ker_expectedProjMatrix_eq_ker A hlam hcov, hP0]
  simp

end PosDefAndSpectrum

end ExpectedOperators

/-! ### 3. Weighted Minimum-Norm Least-Squares Solution `x^(μ)` and Residual `r^(μ)` -/

section WeightedLeastSquaresSolution

/-- Quadratic `W`-weighted squared norm $\|v\|_W^2 = \langle W v, v \rangle_{\mathbb{R}}$. -/
noncomputable def weightedSqNorm {m : Type*} [Fintype m] [DecidableEq m] (W : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : ℝ := ⟪W.toEuclideanLin v, v⟫_ℝ
/-- Definitional expansion of `weightedSqNorm`. -/
theorem weightedSqNorm_def {m : Type*} [Fintype m] [DecidableEq m] (W : Matrix m m ℝ)
    (v : EuclideanSpace ℝ m) : weightedSqNorm W v = ⟪W.toEuclideanLin v, v⟫_ℝ := rfl
/-- Evaluating `weightedSqNorm` at `v = 0` yields `0`. -/
@[simp, grind =] theorem weightedSqNorm_zero_right {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m m ℝ) : weightedSqNorm W 0 = 0 := by simp [weightedSqNorm_def]
/-- At `W = 1`, `weightedSqNorm 1 v` recovers `‖v‖ ^ 2`. -/
@[simp, grind =] theorem weightedSqNorm_one {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℝ m) : weightedSqNorm (1 : Matrix m m ℝ) v = ‖v‖ ^ 2 := by
  rw [weightedSqNorm_def, one_toEuclideanLin_apply, real_inner_self_eq_norm_sq]

private lemma weightedSqNorm_eq_norm_sqrt_sq {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℝ} (hW : W.PosSemidef) (v : EuclideanSpace ℝ m) :
    weightedSqNorm W v = ‖(CFC.sqrt W).toEuclideanLin v‖ ^ 2 := by
  let R := CFC.sqrt W
  have hRR : Rᴴ * (1 : Matrix m m ℝ) * R = W := by
    have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
    rw [Matrix.mul_one, hRh.eq]; exact CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hq := R.inner_toEuclideanLin_toEuclideanLin 1 v
  rw [hRR, one_toEuclideanLin_apply, real_inner_self_eq_norm_sq, real_inner_comm] at hq
  rw [weightedSqNorm_def, ← hq]

private lemma weightedSqNorm_eq_zero_iff_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℝ} (hW : W.PosDef) (v : EuclideanSpace ℝ m) :
    weightedSqNorm W v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv
  have hpos := hW.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))
  rw [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp, ← weightedSqNorm_def] at hpos; linarith

/-- Variational predicate characterizing `x` as a global minimizer of `‖A y - b‖_W^2`. -/
def IsWeightedLeastSquaresSol {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (W : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : Prop :=
  ∀ y : EuclideanSpace ℝ n,
    weightedSqNorm W (A.toEuclideanLin x - b) ≤ weightedSqNorm W (A.toEuclideanLin y - b)
/-- Definitional expansion of `IsWeightedLeastSquaresSol`. -/
theorem isWeightedLeastSquaresSol_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (W : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsWeightedLeastSquaresSol A W b x ↔
      ∀ y : EuclideanSpace ℝ n,
        weightedSqNorm W (A.toEuclideanLin x - b) ≤ weightedSqNorm W (A.toEuclideanLin y - b) :=
  Iff.rfl
/-- Simplification characterization of `IsWeightedLeastSquaresSol`. -/
@[simp, grind =] theorem isWeightedLeastSquaresSol_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix m m ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    IsWeightedLeastSquaresSol A W b x ↔
      ∀ y : EuclideanSpace ℝ n,
        weightedSqNorm W (A.toEuclideanLin x - b) ≤ weightedSqNorm W (A.toEuclideanLin y - b) :=
  Iff.rfl

private lemma isWeightedLeastSquaresSol_iff_sqrt {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix m m ℝ} (hW : W.PosSemidef)
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    IsWeightedLeastSquaresSol A W b x ↔
      (CFC.sqrt W * A).IsLeastSquaresSol ((CFC.sqrt W).toEuclideanLin b) x := by
  let R := CFC.sqrt W
  have hmul (z : EuclideanSpace ℝ n) :
      R.toEuclideanLin (A.toEuclideanLin z - b) =
        (R * A).toEuclideanLin z - R.toEuclideanLin b := by
    rw [map_sub]; congr 1
    exact WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  rw [isWeightedLeastSquaresSol_def, (R * A).isLeastSquaresSol_def]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    rw [weightedSqNorm_eq_norm_sqrt_sq hW, weightedSqNorm_eq_norm_sqrt_sq hW, hmul x, hmul y] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy
  · rw [weightedSqNorm_eq_norm_sqrt_sq hW, weightedSqNorm_eq_norm_sqrt_sq hW, hmul x, hmul y]
    exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2

section ExpectedWeightedMinNormProps

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [MeasurableSpace τ] {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]

/-- Weighted minimum-norm least-squares solution
$x^{(\mu)} = \bar{P}^\dagger A^T \bar{W} b \in \mathbb{R}^n$. -/
noncomputable def weightedMinNormLS (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  (expectedProjMatrix A ι lam μ).pinv.toEuclideanLin
    ((Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b)
/-- Definitional expansion of `weightedMinNormLS`. -/
theorem weightedMinNormLS_def (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ)
    (b : EuclideanSpace ℝ m) :
    weightedMinNormLS A ι lam μ b =
      (expectedProjMatrix A ι lam μ).pinv.toEuclideanLin
        ((Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b) := rfl
/-- At `b = 0`, `weightedMinNormLS A ι lam μ 0 = 0`. -/
@[simp, grind =] theorem weightedMinNormLS_zero_right (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) (μ : PMF τ) : weightedMinNormLS A ι lam μ 0 = 0 := by simp [weightedMinNormLS_def]

/-- Weighted least-squares residual $r^{(\mu)} = b - A x^{(\mu)} \in \mathbb{R}^m$. -/
noncomputable def weightedLSResidual (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  b - A.toEuclideanLin (weightedMinNormLS A ι lam μ b)
/-- Definitional expansion of `weightedLSResidual`. -/
theorem weightedLSResidual_def (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ)
    (b : EuclideanSpace ℝ m) :
    weightedLSResidual A ι lam μ b = b - A.toEuclideanLin (weightedMinNormLS A ι lam μ b) := rfl
/-- At `b = 0`, `weightedLSResidual A ι lam μ 0 = 0`. -/
@[simp, grind =] theorem weightedLSResidual_zero_right (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) (μ : PMF τ) : weightedLSResidual A ι lam μ 0 = 0 := by simp [weightedLSResidual_def]

variable [Finite τ] [MeasurableSingletonClass τ]

omit [DecidableEq n] in
private lemma transpose_mul_expectedWeightMatrix_eq_sqrt (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) :
    let R := CFC.sqrt (expectedWeightMatrix A ι lam μ)
    Aᵀ * expectedWeightMatrix A ι lam μ = (R * A)ᵀ * R := by
  intro R
  have hWpsd := posSemidef_expectedWeightMatrix A ι hlam μ
  have hRsymm : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [Matrix.transpose_mul, hRsymm, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ hWpsd.nonneg]

private lemma weightedMinNormLS_eq_pinv_sqrt (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ}
    (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m) :
    let R := CFC.sqrt (expectedWeightMatrix A ι lam μ)
    weightedMinNormLS A ι lam μ b = (R * A).pinv.toEuclideanLin (R.toEuclideanLin b) := by
  intro R
  have hmat : (expectedProjMatrix A ι lam μ).pinv * (Aᵀ * expectedWeightMatrix A ι lam μ) =
      (R * A).pinv * R := by
    rw [expectedProjMatrix_eq_transpose_sqrt_mul A ι hlam μ,
      transpose_mul_expectedWeightMatrix_eq_sqrt A ι hlam μ, ← Matrix.mul_assoc,
      Matrix.pinv_transpose_mul_self_mul_transpose (R * A)]
  rw [weightedMinNormLS_def]; apply WithLp.ofLp_injective 2
  change (expectedProjMatrix A ι lam μ).pinv *ᵥ ((Aᵀ * expectedWeightMatrix A ι lam μ) *ᵥ b.ofLp) =
    (R * A).pinv *ᵥ (R *ᵥ b.ofLp)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

/-- **Row-space membership of `weightedMinNormLS`**: for `0 < lam`,
`weightedMinNormLS A ι lam μ b ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem weightedMinNormLS_mem_range_transpose (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ}
    (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m) :
    weightedMinNormLS A ι lam μ b ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  let R := CFC.sqrt (expectedWeightMatrix A ι lam μ)
  rw [weightedMinNormLS_eq_pinv_sqrt A ι hlam μ b, ← minNormSol_def]
  obtain ⟨u, hu⟩ := minNormSol_mem_range_transpose (R * A) (R.toEuclideanLin b)
  refine ⟨Rᵀ.toEuclideanLin u, ?_⟩; rw [← hu]
  exact WithLp.ofLp_injective 2
    (by simp [Matrix.toLpLin_apply, Matrix.transpose_mul, Matrix.mulVec_mulVec])

/-- **Weighted normal-equation identity for `weightedMinNormLS`**: for `0 < lam`,
`(expectedProjMatrix A ι lam μ).toEuclideanLin (weightedMinNormLS A ι lam μ b) =
  (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b` ($\bar{P} x^{(\mu)} = A^T \bar{W} b$). -/
theorem expectedProjMatrix_weightedMinNormLS_eq (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {lam : ℝ}
    (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m) :
    (expectedProjMatrix A ι lam μ).toEuclideanLin (weightedMinNormLS A ι lam μ b) =
      (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b := by
  let R := CFC.sqrt (expectedWeightMatrix A ι lam μ)
  have hprod : expectedProjMatrix A ι lam μ * (expectedProjMatrix A ι lam μ).pinv *
      (Aᵀ * expectedWeightMatrix A ι lam μ) = Aᵀ * expectedWeightMatrix A ι lam μ := by
    rw [expectedProjMatrix_eq_transpose_sqrt_mul A ι hlam μ,
      transpose_mul_expectedWeightMatrix_eq_sqrt A ι hlam μ, ← Matrix.mul_assoc,
      Matrix.transpose_mul_self_mul_pinv_mul_transpose (R * A)]
  rw [weightedMinNormLS_def]; apply WithLp.ofLp_injective 2
  change expectedProjMatrix A ι lam μ *ᵥ
      ((expectedProjMatrix A ι lam μ).pinv *ᵥ ((Aᵀ * expectedWeightMatrix A ι lam μ) *ᵥ b.ofLp)) =
    (Aᵀ * expectedWeightMatrix A ι lam μ) *ᵥ b.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hprod]

/-- **Global `W̄`-least-squares optimality of `weightedMinNormLS`** (`0 < lam`). -/
theorem isWeightedLeastSquaresSol_weightedMinNormLS (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m) :
    IsWeightedLeastSquaresSol A (expectedWeightMatrix A ι lam μ) b
      (weightedMinNormLS A ι lam μ b) := by
  rw [isWeightedLeastSquaresSol_iff_sqrt (posSemidef_expectedWeightMatrix A ι hlam μ),
    weightedMinNormLS_eq_pinv_sqrt A ι hlam μ b]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- **Minimum Euclidean norm property of `weightedMinNormLS`** (`0 < lam`). -/
theorem norm_weightedMinNormLS_le_of_isWeightedLeastSquaresSol (A : Matrix m n ℝ)
    (ι : ∀ t, r t ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m)
    {x : EuclideanSpace ℝ n}
    (hx : IsWeightedLeastSquaresSol A (expectedWeightMatrix A ι lam μ) b x) :
    ‖weightedMinNormLS A ι lam μ b‖ ≤ ‖x‖ := by
  have hx' :=
    (isWeightedLeastSquaresSol_iff_sqrt (posSemidef_expectedWeightMatrix A ι hlam μ)).mp hx
  rw [weightedMinNormLS_eq_pinv_sqrt A ι hlam μ b]; exact Matrix.norm_pinv_toEuclideanLin_le hx'

/-- **Unique minimum-Euclidean-norm `W̄`-least-squares characterization** (`0 < lam`). -/
theorem existsUnique_isWeightedLeastSquaresSol_norm_le (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n,
      IsWeightedLeastSquaresSol A (expectedWeightMatrix A ι lam μ) b x ∧
        ∀ y : EuclideanSpace ℝ n,
          IsWeightedLeastSquaresSol A (expectedWeightMatrix A ι lam μ) b y → ‖x‖ ≤ ‖y‖ := by
  refine ⟨weightedMinNormLS A ι lam μ b,
    ⟨isWeightedLeastSquaresSol_weightedMinNormLS A ι hlam μ b,
      fun y hy ↦ norm_weightedMinNormLS_le_of_isWeightedLeastSquaresSol A ι hlam μ b hy⟩, ?_⟩
  rintro x ⟨hx, hmin⟩
  have hx' :=
    (isWeightedLeastSquaresSol_iff_sqrt (posSemidef_expectedWeightMatrix A ι hlam μ)).mp hx
  have hnorm_eq : ‖x‖ = ‖weightedMinNormLS A ι lam μ b‖ := le_antisymm
    (hmin _ (isWeightedLeastSquaresSol_weightedMinNormLS A ι hlam μ b))
    (norm_weightedMinNormLS_le_of_isWeightedLeastSquaresSol A ι hlam μ b hx)
  rw [weightedMinNormLS_eq_pinv_sqrt A ι hlam μ b] at hnorm_eq ⊢
  exact (Matrix.norm_eq_norm_pinv_iff_eq hx').mp hnorm_eq

/-- **Unique row-space `W̄`-least-squares characterization**: under `0 < lam` and
`IsRowCoveringBlockLaw ι μ`, `weightedMinNormLS A ι lam μ b` is the unique minimizer of
`‖A x - b‖_{W̄}^2` belonging to `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem existsUnique_isWeightedLeastSquaresSol_mem_range_transpose (A : Matrix m n ℝ)
    {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ)
    (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n,
      IsWeightedLeastSquaresSol A (expectedWeightMatrix A ι lam μ) b x ∧
        x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  let x_μ := weightedMinNormLS A ι lam μ b
  let C := CFC.sqrt (expectedWeightMatrix A ι lam μ) * A
  have hWpsd := posSemidef_expectedWeightMatrix A ι hlam μ
  refine ⟨x_μ, ⟨isWeightedLeastSquaresSol_weightedMinNormLS A ι hlam μ b,
    weightedMinNormLS_mem_range_transpose A ι hlam μ b⟩, ?_⟩
  rintro x ⟨hx, hx_mem⟩
  have hx' := Matrix.isLeastSquaresSol_iff_normal_eq.mp
    ((isWeightedLeastSquaresSol_iff_sqrt hWpsd).mp hx)
  have hxμ' := Matrix.isLeastSquaresSol_iff_normal_eq.mp
    ((isWeightedLeastSquaresSol_iff_sqrt hWpsd).mp
      (isWeightedLeastSquaresSol_weightedMinNormLS A ι hlam μ b))
  have hkerP : x - x_μ ∈ LinearMap.ker (expectedProjMatrix A ι lam μ).toEuclideanLin := by
    rw [expectedProjMatrix_eq_transpose_sqrt_mul A ι hlam μ,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, LinearMap.mem_ker, map_sub, hx', hxμ',
      sub_self]
  rw [ker_expectedProjMatrix_eq_ker A hlam hcov] at hkerP
  have horth : x - x_μ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [← range_transpose_eq_ker_orthogonal]
    exact Submodule.sub_mem _ hx_mem (weightedMinNormLS_mem_range_transpose A ι hlam μ b)
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp
    ((Submodule.mem_orthogonal' _ _).mp horth (x - x_μ) hkerP))

/-- **Consistent-system collapse**: when `b ∈ LinearMap.range A.toEuclideanLin`, `0 < lam`, and
`IsRowCoveringBlockLaw ι μ`, `weightedMinNormLS A ι lam μ b = minNormSol A b`. -/
theorem weightedMinNormLS_eq_minNormSol_of_consistent {A : Matrix m n ℝ} {ι : ∀ t, r t ↪ m}
    {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ)
    {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    weightedMinNormLS A ι lam μ b = minNormSol A b := by
  obtain ⟨z, rfl⟩ := hb
  have hWpd := posDef_expectedWeightMatrix A hlam hcov
  have hle := isWeightedLeastSquaresSol_weightedMinNormLS A ι hlam μ (A.toEuclideanLin z) z
  rw [sub_self, weightedSqNorm_zero_right] at hle
  have hnn : 0 ≤ weightedSqNorm (expectedWeightMatrix A ι lam μ)
      (A.toEuclideanLin (weightedMinNormLS A ι lam μ (A.toEuclideanLin z)) - A.toEuclideanLin z) :=
    by rw [weightedSqNorm_eq_norm_sqrt_sq hWpd.posSemidef]; exact sq_nonneg _
  have hAx : A.toEuclideanLin (weightedMinNormLS A ι lam μ (A.toEuclideanLin z)) =
      A.toEuclideanLin z :=
    sub_eq_zero.mp ((weightedSqNorm_eq_zero_iff_of_posDef hWpd _).mp (le_antisymm hle hnn))
  exact eq_minNormSol_of_toEuclideanLin_eq_of_mem_range_transpose hAx
    (weightedMinNormLS_mem_range_transpose A ι hlam μ (A.toEuclideanLin z))

/-- On a consistent system `b ∈ LinearMap.range A.toEuclideanLin` (`0 < lam`,
`IsRowCoveringBlockLaw ι μ`), `weightedLSResidual A ι lam μ b = 0`. -/
theorem weightedLSResidual_eq_zero_of_consistent {A : Matrix m n ℝ} {ι : ∀ t, r t ↪ m}
    {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ)
    {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    weightedLSResidual A ι lam μ b = 0 := by
  rw [weightedLSResidual_def, weightedMinNormLS_eq_minNormSol_of_consistent hlam hcov hb,
    toEuclideanLin_minNormSol_of_consistent hb, sub_self]

end ExpectedWeightedMinNormProps

end WeightedLeastSquaresSolution

/-! ### 4. Trajectory Distribution, Mean Convergence, and Greedy-Step Bias Counterexample -/

section MeanConvergenceAndCounterexample

/-- Product i.i.d. trajectory probability mass function `PMF (Fin T → τ)` of `T` independent block
draws from `μ : PMF τ`. -/
noncomputable def samplePathPMF {τ : Type*} [Fintype τ] (μ : PMF τ) (T : ℕ) : PMF (Fin T → τ) :=
  PMF.ofFintype (fun ω : Fin T → τ ↦ ∏ s : Fin T, μ (ω s)) <| by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (t : τ) ↦ μ t), sum_fintype_pmf_eq_one μ]; simp
/-- Definitional expansion of `samplePathPMF`. -/
theorem samplePathPMF_def {τ : Type*} [Fintype τ] (μ : PMF τ) (T : ℕ) :
    samplePathPMF μ T = PMF.ofFintype (fun ω : Fin T → τ ↦ ∏ s : Fin T, μ (ω s))
      (by
        rw [← Fintype.prod_sum (fun (_ : Fin T) (t : τ) ↦ μ t), sum_fintype_pmf_eq_one μ]
        simp) := rfl
/-- Pointwise evaluation of `samplePathPMF μ T` at `ω : Fin T → τ`. -/
theorem samplePathPMF_apply {τ : Type*} [Fintype τ] (μ : PMF τ) (T : ℕ) (ω : Fin T → τ) :
    samplePathPMF μ T ω = ∏ s : Fin T, μ (ω s) := by simp [samplePathPMF_def]
/-- Real probability mass `(samplePathPMF μ T ω).toReal = ∏ s : Fin T, (μ (ω s)).toReal`. -/
@[simp, grind =] theorem toReal_samplePathPMF {τ : Type*} [Fintype τ] (μ : PMF τ) (T : ℕ)
    (ω : Fin T → τ) : (samplePathPMF μ T ω).toReal = ∏ s : Fin T, (μ (ω s)).toReal := by
  rw [samplePathPMF_apply, ENNReal.toReal_prod]

private lemma sum_fin_succ_snoc {τ E : Type*} [Fintype τ] [AddCommMonoid E] (T : ℕ)
    (g : (Fin (T + 1) → τ) → E) :
    ∑ ω : Fin (T + 1) → τ, g ω =
      ∑ ω₀ : Fin T → τ, ∑ t : τ, g (Fin.snoc (α := fun _ ↦ τ) ω₀ t) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun ω ↦ (fun j : Fin T ↦ ω j.castSucc, ω (Fin.last T))
      invFun := fun p ↦ Fin.snoc (α := fun _ ↦ τ) p.1 p.2
      left_inv := fun ω ↦ by
        ext s; rcases Fin.eq_castSucc_or_eq_last s with ⟨j, rfl⟩ | rfl <;> simp
      right_inv := fun ⟨ω₀, t⟩ ↦ by ext j <;> simp }
    g (fun p ↦ g (Fin.snoc (α := fun _ ↦ τ) p.1 p.2)) fun ω ↦ ?_
  congr 1; ext s; rcases Fin.eq_castSucc_or_eq_last s with ⟨j, rfl⟩ | rfl <;> simp

section TrajectoryMeanConvergence

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [MeasurableSpace τ] [MeasurableSingletonClass τ]
  {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]

private lemma expected_regBlockStep_eq_affine [Finite τ] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m) (lam : ℝ) (μ : PMF τ) (y : EuclideanSpace ℝ n) :
    ∫ t, regBlockStep (A.rowSubmatrix (ι t)) (rowSubvec b (ι t)) lam y ∂μ.toMeasure =
      ((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ).toEuclideanLin y +
        (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b := by
  cases nonempty_fintype τ; rw [integral_pmf_fintype]
  simp_rw [regBlockStep_rowSubmatrix_eq_affine, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [one_sub_expectedProjMatrix_eq_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, LinearMap.smul_apply]
  · rw [expectedWeightMatrix_eq_sum, Matrix.mul_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply]

private lemma pow_one_sub_expectedProjMatrix_mem_and_norm_le [Finite τ] (A : Matrix m n ℝ)
    {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ)
    (T : ℕ) {v : EuclideanSpace ℝ n} (hv : v ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    (((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ) ^ T).toEuclideanLin v ∈
        LinearMap.range Aᵀ.toEuclideanLin ∧
      ‖(((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ) ^ T).toEuclideanLin v‖ ≤
        (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T * ‖v‖ := by
  let Q : Matrix n n ℝ := (1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ
  let α : ℝ := (expectedProjMatrix A ι lam μ).minPosSingularValue
  have h1α : 0 ≤ 1 - α :=
    sub_nonneg.mpr (minPosSingularValue_expectedProjMatrix_lt_one_unconditional A ι hlam μ).le
  induction T with
  | zero => rw [pow_zero, pow_zero, one_mul, one_toEuclideanLin_apply]; exact ⟨hv, le_rfl⟩
  | succ T ih =>
      let u := (Q ^ T).toEuclideanLin v
      have hstep : (Q ^ (T + 1)).toEuclideanLin v = Q.toEuclideanLin u := by
        rw [pow_succ']
        exact WithLp.ofLp_injective 2 (by simp only [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
      have hmem : Q.toEuclideanLin u ∈ LinearMap.range Aᵀ.toEuclideanLin := by
        change ((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ).toEuclideanLin u ∈ _
        rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]
        refine Submodule.sub_mem _ ih.1 ?_
        rw [expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul]
        exact ⟨(expectedWeightMatrix A ι lam μ * A).toEuclideanLin u,
          WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])⟩
      have hu_orth : u ∈ (LinearMap.ker (expectedProjMatrix A ι lam μ).toEuclideanLin)ᗮ := by
        rw [ker_expectedProjMatrix_eq_ker A hlam hcov, ← range_transpose_eq_ker_orthogonal]
        exact ih.1
      rw [hstep]; refine ⟨hmem, ?_⟩
      calc ‖Q.toEuclideanLin u‖
          ≤ (1 - α) * ‖u‖ := norm_one_sub_toEuclideanLin_le_of_mem_orthogonal_ker
            (posSemidef_expectedProjMatrix A ι hlam μ)
            (posDef_one_sub_expectedProjMatrix A ι hlam μ) hu_orth
        _ ≤ (1 - α) * ((1 - α) ^ T * ‖v‖) := mul_le_mul_of_nonneg_left ih.2 h1α
        _ = (1 - α) ^ (T + 1) * ‖v‖ := by rw [pow_succ', mul_assoc]

variable [Fintype τ]

/-- **Exact mean-error evolution of `regBlockInnerLoop`**: for `0 < lam`, every `T : ℕ`, and any
`x₀ : EuclideanSpace ℝ n`,
`(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) - x^(μ) =
  ((1 - expectedProjMatrix A ι lam μ) ^ T).toEuclideanLin (x₀ - x^(μ))`. -/
theorem expected_regBlockInnerLoop_sub_weightedMinNormLS (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m) {lam : ℝ} (hlam : 0 < lam) (μ : PMF τ) (T : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    (∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) -
        weightedMinNormLS A ι lam μ b =
      (((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ) ^ T).toEuclideanLin
        (x₀ - weightedMinNormLS A ι lam μ b) := by
  let x_μ := weightedMinNormLS A ι lam μ b
  let Q : Matrix n n ℝ := (1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ
  induction T with
  | zero =>
      rw [integral_pmf_fintype]
      simp_rw [regBlockInnerLoop_zero, ← Finset.sum_smul,
        sum_pmf_toReal_eq_one (samplePathPMF μ 0), one_smul, pow_zero, one_toEuclideanLin_apply]
  | succ T ih =>
      let m_T := ∫ ω₀, regBlockInnerLoop A b ι lam ω₀ x₀ ∂(samplePathPMF μ T).toMeasure
      have hsucc : ∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ (T + 1)).toMeasure =
          Q.toEuclideanLin m_T + (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b := by
        rw [integral_pmf_fintype, sum_fin_succ_snoc]
        have hstep (ω₀ : Fin T → τ) :
            ∑ t : τ, (samplePathPMF μ (T + 1) (Fin.snoc (α := fun _ ↦ τ) ω₀ t)).toReal •
                regBlockInnerLoop A b ι lam (Fin.snoc (α := fun _ ↦ τ) ω₀ t) x₀ =
              (samplePathPMF μ T ω₀).toReal • (Q.toEuclideanLin (regBlockInnerLoop A b ι lam ω₀ x₀)
                + (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b) := by
          have hinner (t : τ) :
              (samplePathPMF μ (T + 1) (Fin.snoc (α := fun _ ↦ τ) ω₀ t)).toReal •
                  regBlockInnerLoop A b ι lam (Fin.snoc (α := fun _ ↦ τ) ω₀ t) x₀ =
                (samplePathPMF μ T ω₀).toReal • ((μ t).toReal •
                  regBlockStep (A.rowSubmatrix (ι t)) (rowSubvec b (ι t)) lam
                    (regBlockInnerLoop A b ι lam ω₀ x₀)) := by
            have hc : (fun j : Fin T ↦ (Fin.snoc (α := fun _ ↦ τ) ω₀ t) j.castSucc) = ω₀ := by
              ext j; simp
            rw [toReal_samplePathPMF, Fin.prod_univ_castSucc, regBlockInnerLoop_succ, Fin.snoc_last,
              hc]
            simp [toReal_samplePathPMF, mul_smul]
          simp_rw [hinner, ← Finset.smul_sum, ← integral_pmf_fintype,
            expected_regBlockStep_eq_affine]
          rfl
        simp_rw [hstep, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          sum_pmf_toReal_eq_one (samplePathPMF μ T), one_smul]
        congr 1; dsimp only [m_T]; rw [integral_pmf_fintype, map_sum]
        exact Finset.sum_congr rfl fun ω₀ _ ↦ (map_smul _ _ _).symm
      have hfix : Q.toEuclideanLin x_μ + (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b =
          x_μ := by
        change ((1 : Matrix n n ℝ) - expectedProjMatrix A ι lam μ).toEuclideanLin x_μ +
          (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b = x_μ
        rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply,
          expectedProjMatrix_weightedMinNormLS_eq A ι hlam μ b, sub_add_cancel]
      have hsub : Q.toEuclideanLin m_T + (Aᵀ * expectedWeightMatrix A ι lam μ).toEuclideanLin b -
          x_μ = Q.toEuclideanLin (m_T - x_μ) := by
        rw [LinearMap.map_sub Q.toEuclideanLin m_T x_μ]
        conv_lhs => enter [2]; rw [← hfix]
        abel
      rw [hsucc, hsub, ih, pow_succ']
      exact WithLp.ofLp_injective 2 (by simp only [Q, Matrix.toLpLin_apply, Matrix.mulVec_mulVec])

/-- **Mean convergence of regularized block-Kaczmarz to the weighted least-squares solution**:
assuming `0 < lam`, `IsRowCoveringBlockLaw ι μ`, and `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`,
for every `T : ℕ`,
`‖(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) - x^(μ)‖ ≤
  (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T * ‖x₀ - x^(μ)‖`. -/
theorem norm_expected_regBlockIter_sub_weightedMinNormLS_le (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam) {μ : PMF τ}
    (hcov : IsRowCoveringBlockLaw ι μ) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (T : ℕ) :
    ‖(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) -
        weightedMinNormLS A ι lam μ b‖ ≤
      (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T *
        ‖x₀ - weightedMinNormLS A ι lam μ b‖ := by
  have hmem : x₀ - weightedMinNormLS A ι lam μ b ∈ LinearMap.range Aᵀ.toEuclideanLin :=
    Submodule.sub_mem _ hx₀ (weightedMinNormLS_mem_range_transpose A ι hlam μ b)
  rw [expected_regBlockInnerLoop_sub_weightedMinNormLS A b ι hlam μ T x₀]
  exact (pow_one_sub_expectedProjMatrix_mem_and_norm_le A hlam hcov T hmem).2

/-- Consistent-system mean convergence specialization toward `minNormSol A b`. -/
theorem norm_expected_regBlockIter_sub_minNormSol_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) {ι : ∀ t, r t ↪ m} {lam : ℝ} (hlam : 0 < lam)
    {μ : PMF τ} (hcov : IsRowCoveringBlockLaw ι μ) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (T : ℕ) :
    ‖(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) - minNormSol A b‖ ≤
      (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T * ‖x₀ - minNormSol A b‖ := by
  rw [← weightedMinNormLS_eq_minNormSol_of_consistent hlam hcov hb]
  exact norm_expected_regBlockIter_sub_weightedMinNormLS_le A b hlam hcov hx₀ T

end TrajectoryMeanConvergence

/-- **Direct specialization of mean weighted least-squares convergence to `orthogonalityPMF`** on
the contiguous `k`-block partition (`0 < k`, `0 < lam`, `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`),
with zero auxiliary row-covering hypotheses. -/
theorem norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le {m k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix (Fin m) n ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hk : 0 < k) {lam : ℝ} (hlam : 0 < lam) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (T : ℕ) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let ι := contiguousBlockEmbed m k
    let μ := orthogonalityPMF A ι
    ‖(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) -
        weightedMinNormLS A ι lam μ b‖ ≤
      (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T *
        ‖x₀ - weightedMinNormLS A ι lam μ b‖ := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact norm_expected_regBlockIter_sub_weightedMinNormLS_le A b hlam
    (isRowCoveringBlockLaw_orthogonalityPMF_contiguous A hk) hx₀ T

section GreedyBiasCounterexample

private def onesThreeByOne : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
private noncomputable def biasedRhsFinThree : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -1, -1]

private lemma singleton_regBlockStep_onesThreeByOne {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    (ι : ℓ ↪ Fin 3) {i₀ : Fin 3} (hcard : Fintype.card ℓ = 1) (hrng : ∀ j : ℓ, ι j = i₀)
    (y : EuclideanSpace ℝ (Fin 1)) :
    (regBlockStep (onesThreeByOne.rowSubmatrix ι) (rowSubvec biasedRhsFinThree ι) 1 y).ofLp 0 =
      (1 / 2 : ℝ) * y.ofLp 0 + (1 / 2 : ℝ) * biasedRhsFinThree.ofLp i₀ := by
  let _ : Unique ℓ := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  let B := onesThreeByOne.rowSubmatrix ι
  have hBB : B * Bᵀ + (1 : ℝ) • (1 : Matrix ℓ ℓ ℝ) = (2 : ℝ) • (1 : Matrix ℓ ℓ ℝ) := by
    ext j₁ j₂; rw [Subsingleton.elim j₁ default, Subsingleton.elim j₂ default]
    simp [B, onesThreeByOne, Matrix.mul_apply]; norm_num
  have hinv : (B * Bᵀ + (1 : ℝ) • (1 : Matrix ℓ ℓ ℝ))⁻¹ = (1 / 2 : ℝ) • (1 : Matrix ℓ ℓ ℝ) := by
    rw [hBB]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  rw [regBlockStep_def, hinv]
  simp [onesThreeByOne, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrng default]; ring

private lemma contiguousBlockFinset_three_three (t : Fin 3) :
    contiguousBlockFinset 3 3 t = {t} := by
  ext i; rw [mem_contiguousBlockFinset_iff, Finset.mem_singleton]
  fin_cases t <;> fin_cases i <;> decide

private lemma regBlockStep_contiguous_three (t : Fin 3) (y : EuclideanSpace ℝ (Fin 1)) :
    (regBlockStep (onesThreeByOne.rowSubmatrix (contiguousBlockEmbed 3 3 t))
        (rowSubvec biasedRhsFinThree (contiguousBlockEmbed 3 3 t)) 1 y).ofLp 0 =
      (1 / 2 : ℝ) * y.ofLp 0 + (1 / 2 : ℝ) * biasedRhsFinThree.ofLp t := by
  apply singleton_regBlockStep_onesThreeByOne (contiguousBlockEmbed 3 3 t) (i₀ := t)
  · rw [Fintype.card_coe, contiguousBlockFinset_three_three, Finset.card_singleton]
  · intro j; exact Finset.mem_singleton.mp (contiguousBlockFinset_three_three t ▸ j.2)

private lemma regBlockInnerLoop_three_apply (ω : Fin 3 → Fin 3) :
    (regBlockInnerLoop onesThreeByOne biasedRhsFinThree (contiguousBlockEmbed 3 3) 1 ω 0).ofLp 0 =
      (1 / 8 : ℝ) * biasedRhsFinThree.ofLp (ω 0) +
        (1 / 4 : ℝ) * biasedRhsFinThree.ofLp (ω 1) +
        (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 2) := by
  rw [regBlockInnerLoop_succ, regBlockStep_contiguous_three,
    regBlockInnerLoop_succ, regBlockStep_contiguous_three,
    regBlockInnerLoop_succ, regBlockStep_contiguous_three, regBlockInnerLoop_zero]
  change (1 / 2 : ℝ) *
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 0)) +
        (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 1)) +
      (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 2) = _
  ring

private lemma greedyResidualStep_onesThreeByOne_apply {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y.ofLp 0 ≠ 1 / 2) :
    (greedyResidualStep onesThreeByOne biasedRhsFinThree 1 1 y).ofLp 0 =
      (1 / 2 : ℝ) * y.ofLp 0 + if y.ofLp 0 < 1 / 2 then 1 else -1 / 2 := by
  have hspec := topResidualBlock_spec onesThreeByOne biasedRhsFinThree y (by decide : 1 ≤ _)
  rw [isTopResidualBlock_def] at hspec
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hspec.1
  rw [greedyResidualStep_def]
  have hcard :
      Fintype.card {i : Fin 3 // i ∈ topResidualBlock onesThreeByOne biasedRhsFinThree y 1} = 1 :=
    by rw [Fintype.card_coe, hi₀, Finset.card_singleton]
  have hrng (j : {i : Fin 3 // i ∈ topResidualBlock onesThreeByOne biasedRhsFinThree y 1}) :
      topResidualEmbed onesThreeByOne biasedRhsFinThree y 1 j = i₀ := by
    rw [topResidualEmbed_apply]; exact Finset.mem_singleton.mp (hi₀ ▸ j.2)
  rw [singleton_regBlockStep_onesThreeByOne _ hcard hrng]
  have hr0 : (onesThreeByOne.linearResidual biasedRhsFinThree y).ofLp 0 = 2 - y.ofLp 0 := by
    simp [onesThreeByOne, biasedRhsFinThree, Matrix.mulVec, dotProduct]
  have hr1 : (onesThreeByOne.linearResidual biasedRhsFinThree y).ofLp 1 = -1 - y.ofLp 0 := by
    simp [onesThreeByOne, biasedRhsFinThree, Matrix.mulVec, dotProduct]
  have hr2 : (onesThreeByOne.linearResidual biasedRhsFinThree y).ofLp 2 = -1 - y.ofLp 0 := by
    simp [onesThreeByOne, biasedRhsFinThree, Matrix.mulVec, dotProduct]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
    have hi₀_eq : i₀ = 0 := by
      have hle := hspec.2 {0} (Finset.card_singleton 0)
      rw [hi₀, Finset.sum_singleton, Finset.sum_singleton, hr0] at hle
      fin_cases i₀
      · rfl
      · exfalso; simp only [Fin.mk_one] at hle; rw [hr1] at hle; nlinarith
      · exfalso; change (2 - y.ofLp 0) ^ 2 ≤ _ ^ 2 at hle
        simp only [Fin.reduceFinMk] at hle; rw [hr2] at hle; nlinarith
    rw [hi₀_eq]; simp [biasedRhsFinThree]
  · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt.le)]
    have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ by
      have hle := hspec.2 {1} (Finset.card_singleton 1)
      rw [hi₀, h0, Finset.sum_singleton, Finset.sum_singleton, hr0, hr1] at hle; nlinarith
    fin_cases i₀
    · exact absurd rfl hi₀_ne
    · simp [biasedRhsFinThree]; ring
    · simp [biasedRhsFinThree]; ring

private lemma orthogonalityWeight_onesThreeByOne (t : Fin 3) :
    orthogonalityWeight onesThreeByOne (contiguousBlockEmbed 3 3) t = 1 / 3 := by
  have hcent (s : Fin 3) : blockCentroid onesThreeByOne (contiguousBlockEmbed 3 3 s) =
      WithLp.toLp 2 ![1] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; rw [blockCentroid_apply]
    have hcard : Fintype.card {i : Fin 3 // i ∈ contiguousBlockFinset 3 3 s} = 1 := by
      rw [Fintype.card_coe, contiguousBlockFinset_three_three, Finset.card_singleton]
    let _ : Unique {i : Fin 3 // i ∈ contiguousBlockFinset 3 3 s} :=
      (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
    simp [onesThreeByOne]
  have hcos (s₁ s₂ : Fin 3) :
      blockCosineMatrix onesThreeByOne (contiguousBlockEmbed 3 3) s₁ s₂ = 1 := by
    rw [blockCosineMatrix_apply, hcent s₁, hcent s₂, real_inner_self_eq_norm_sq]
    have hnorm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [hnorm]; norm_num
  have hunnorm (s : Fin 3) :
      orthogonalityUnnormWeight onesThreeByOne (contiguousBlockEmbed 3 3) s =
        Real.exp (-9 / 2) := by
    rw [orthogonalityUnnormWeight_def]; simp_rw [hcos]; simp; ring_nf
  rw [orthogonalityWeight_def, hunnorm t]; simp_rw [hunnorm]; rw [Fin.sum_univ_three]
  have hexp_ne : Real.exp (-9 / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]; ring

/-- **Greedy-step bias counterexample on an inconsistent `3 × 1` least-squares problem**:
for `A = Matrix.of (fun _ _ ↦ 1) : Matrix (Fin 3) (Fin 1) ℝ`, `b = (2, -1, -1)`, `k = 3`
contiguous blocks, `lam = 1 > 0`, `μ = orthogonalityPMF A (contiguousBlockEmbed 3 3)`, and
`x₀ = weightedMinNormLS A (contiguousBlockEmbed 3 3) lam μ b = 0 ∈ range Aᵀ`, one outer iteration
of `rorBkAlgoStep` yields expected iterate `1 / 2`, violating
`‖𝔼[x_1] - x^(μ)‖ ≤ (1 - σ_min⁺(P̄))^1 * ‖x₀ - x^(μ)‖`. -/
theorem not_expected_rorBkAlgoStep_sub_le_inconsistent :
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -1, -1]
    let ι := contiguousBlockEmbed 3 3
    let lam : ℝ := 1
    let μ := orthogonalityPMF A ι
    let x₀ : EuclideanSpace ℝ (Fin 1) := weightedMinNormLS A ι lam μ b
    0 < lam ∧ A ≠ 0 ∧ b ∉ LinearMap.range A.toEuclideanLin ∧ x₀ = 0 ∧
      x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      (∫ ω, rorBkAlgoStep A b ι lam ω x₀ ∂(samplePathPMF μ 3).toMeasure).ofLp 0 = 1 / 2 ∧
      ¬ (‖(∫ ω, rorBkAlgoStep A b ι lam ω x₀ ∂(samplePathPMF μ 3).toMeasure) -
            weightedMinNormLS A ι lam μ b‖ ≤
          (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ 1 *
            ‖x₀ - weightedMinNormLS A ι lam μ b‖) := by
  dsimp only
  let ι := contiguousBlockEmbed 3 3
  let μ := orthogonalityPMF onesThreeByOne ι
  have hx0 : weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree = 0 := by
    have haff := expected_regBlockStep_eq_affine onesThreeByOne biasedRhsFinThree ι 1 μ 0
    rw [map_zero, zero_add] at haff
    have hrhs : (onesThreeByOneᵀ * expectedWeightMatrix onesThreeByOne ι 1 μ).toEuclideanLin
        biasedRhsFinThree = 0 := by
      rw [← haff, integral_pmf_fintype]; apply WithLp.ofLp_injective 2; ext j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      simp only [Fin.sum_univ_three, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        μ, ι, toReal_orthogonalityPMF, orthogonalityWeight_onesThreeByOne,
        regBlockStep_contiguous_three]
      simp [biasedRhsFinThree]; norm_num
    rw [weightedMinNormLS_def, hrhs, map_zero]
  have hA_ne : onesThreeByOne ≠ 0 := fun h ↦ by
    simpa [onesThreeByOne] using congr_fun (congr_fun h 0) 0
  have hb_incons : biasedRhsFinThree ∉ LinearMap.range onesThreeByOne.toEuclideanLin := by
    rintro ⟨v, hv⟩
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) 0
    have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) 1
    simp [onesThreeByOne, biasedRhsFinThree, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      at h0 h1; linarith
  have hexp : (∫ ω, rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω 0
      ∂(samplePathPMF μ 3).toMeasure).ofLp 0 = 1 / 2 := by
    rw [integral_pmf_fintype]
    have hcoord : (∑ ω : Fin 3 → Fin 3,
          (samplePathPMF μ 3 ω).toReal •
            rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω 0).ofLp 0 =
        ∑ ω : Fin 3 → Fin 3,
          (samplePathPMF μ 3 ω).toReal *
            (rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω 0).ofLp 0 := by simp
    rw [hcoord]
    have hstep (ω : Fin 3 → Fin 3) :
        (samplePathPMF μ 3 ω).toReal *
            (rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω 0).ofLp 0 =
          (1 / 27 : ℝ) * ((1 / 2 : ℝ) * ((1 / 8 : ℝ) * biasedRhsFinThree.ofLp (ω 0) +
              (1 / 4 : ℝ) * biasedRhsFinThree.ofLp (ω 1) +
              (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 2)) +
            if (1 / 8 : ℝ) * biasedRhsFinThree.ofLp (ω 0) +
                (1 / 4 : ℝ) * biasedRhsFinThree.ofLp (ω 1) +
                (1 / 2 : ℝ) * biasedRhsFinThree.ofLp (ω 2) < 1 / 2
            then 1 else -1 / 2) := by
      have hprob : (samplePathPMF μ 3 ω).toReal = 1 / 27 := by
        rw [toReal_samplePathPMF, Fin.prod_univ_three]; dsimp [μ, ι]
        rw [toReal_orthogonalityPMF, toReal_orthogonalityPMF, toReal_orthogonalityPMF,
          orthogonalityWeight_onesThreeByOne, orthogonalityWeight_onesThreeByOne,
          orthogonalityWeight_onesThreeByOne]; norm_num
      have hne : (regBlockInnerLoop onesThreeByOne biasedRhsFinThree ι 1 ω 0).ofLp 0 ≠ 1 / 2 := by
        rw [regBlockInnerLoop_three_apply]
        generalize ω 0 = a₀; generalize ω 1 = a₁; generalize ω 2 = a₂
        fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp [biasedRhsFinThree] <;> norm_num
      rw [hprob, rorBkAlgoStep_def, rorBkOuterStep_def]
      rw [show Fintype.card (Fin 3) / Fintype.card (Fin 3) = 1 by decide,
        greedyResidualStep_onesThreeByOne_apply hne, regBlockInnerLoop_three_apply]
    simp_rw [hstep]
    have heq : ∀ g : (Fin 3 → Fin 3) → ℝ,
        ∑ ω : Fin 3 → Fin 3, g ω =
          ∑ t₀ : Fin 3, ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, g ![t₀, t₁, t₂] := fun g ↦ by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        { toFun := fun ω ↦ ((ω 0, ω 1), ω 2)
          invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
          left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        g (fun p ↦ g ![p.1.1, p.1.2, p.2]) fun ω ↦ ?_
      congr 1; ext i; fin_cases i <;> rfl
    rw [heq]; simp [Fin.sum_univ_three, biasedRhsFinThree]; norm_num
  refine ⟨zero_lt_one, hA_ne, hb_incons, hx0, ?_, ?_, ?_⟩
  · change weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree ∈ _
    rw [hx0]; exact Submodule.zero_mem _
  · change (∫ ω, rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω
      (weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree)
      ∂(samplePathPMF μ 3).toMeasure).ofLp 0 = 1 / 2
    rw [hx0]; exact hexp
  · change ¬ (‖(∫ ω, rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω
        (weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree)
        ∂(samplePathPMF μ 3).toMeasure) -
      weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree‖ ≤
      _ * ‖weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree -
        weightedMinNormLS onesThreeByOne ι 1 μ biasedRhsFinThree‖)
    rw [hx0, sub_self, norm_zero, mul_zero, sub_zero]; intro hle
    let m₁ := ∫ ω, rorBkAlgoStep onesThreeByOne biasedRhsFinThree ι 1 ω 0
      ∂(samplePathPMF μ 3).toMeasure
    have hcoord_le : |m₁.ofLp 0| ≤ ‖m₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le m₁ 0
    rw [hexp] at hcoord_le; norm_num at hcoord_le; linarith

end GreedyBiasCounterexample

end MeanConvergenceAndCounterexample

/-! ### 5. Joint Non-Vacuity Intended-Domain Ill-Conditioned Benchmark -/

section IntendedDomainBenchmark

private noncomputable def illCondBenchmarkMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1 / 100], ![1, 1, 1 / 100]]
private noncomputable def illCondBenchmarkSol : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2, 100]

private lemma injective_illCondBenchmarkMatrix :
    Function.Injective illCondBenchmarkMatrix.toEuclideanLin := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) 0
  have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) 1
  have h2 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv) 2
  simp [illCondBenchmarkMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [h0, h1, h2]

private lemma rank_block_illCondBenchmarkMatrix (t : Fin 2) :
    (illCondBenchmarkMatrix.rowSubmatrix (contiguousBlockEmbed 4 2 t)).rank = 2 := by
  have hcard : Fintype.card {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 t} = 2 := by
    rw [Fintype.card_coe, card_contiguousBlockFinset]; fin_cases t <;> decide
  have hli : LinearIndependent ℝ
      (fun j : {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 t} ↦
        illCondBenchmarkMatrix (contiguousBlockEmbed 4 2 t j)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    fin_cases t
    · have hb0 : contiguousBlockFinset 4 2 0 = {0, 1} := by
        ext i; rw [mem_contiguousBlockFinset_iff]; fin_cases i <;> decide
      have hmem (u : {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 0}) :
          u = ⟨0, by decide⟩ ∨ u = ⟨1, by decide⟩ := by
        rcases u with ⟨i, hi⟩; rw [hb0] at hi; fin_cases i <;> simp at hi ⊢
      have huniv : (Finset.univ : Finset {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 0}) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext u; simp [hmem u]
      rw [huniv, Finset.sum_pair (by decide)] at hg
      have hg0 : g ⟨0, by decide⟩ = 0 := by simpa [illCondBenchmarkMatrix] using congr_fun hg 0
      have hg1 : g ⟨1, by decide⟩ = 0 := by simpa [illCondBenchmarkMatrix] using congr_fun hg 1
      rcases hmem j with rfl | rfl <;> assumption
    · have hb1 : contiguousBlockFinset 4 2 1 = {2, 3} := by
        ext i; rw [mem_contiguousBlockFinset_iff]; fin_cases i <;> decide
      have hmem (u : {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 1}) :
          u = ⟨2, by decide⟩ ∨ u = ⟨3, by decide⟩ := by
        rcases u with ⟨i, hi⟩; rw [hb1] at hi; fin_cases i <;> simp at hi ⊢
      have huniv : (Finset.univ : Finset {i : Fin 4 // i ∈ contiguousBlockFinset 4 2 1}) =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by ext u; simp [hmem u]
      rw [huniv, Finset.sum_pair (by decide)] at hg
      have hg3 : g ⟨3, by decide⟩ = 0 := by simpa [illCondBenchmarkMatrix] using congr_fun hg 0
      have hc2 : g ⟨2, by decide⟩ * (1 / 100 : ℝ) + g ⟨3, by decide⟩ * (1 / 100 : ℝ) = 0 := by
        simpa [illCondBenchmarkMatrix] using congr_fun hg 2
      have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
      rcases hmem j with rfl | rfl <;> assumption
  rw [(illCondBenchmarkMatrix.rank_rowSubmatrix_eq_card_iff_linearIndependent _).mpr hli, hcard]

/-- **Joint intended-domain ill-conditioned benchmark**: a `4 × 3` full-column-rank (`rank = 3`)
overdetermined consistent linear system `A x = b` with `100 : 1` singular-value scaling,
partitioned into `k = 2` contiguous `2 × 3` underdetermined rank-`2` blocks
(`contiguousBlockEmbed 4 2`), with `b = A x_true ≠ 0`, `lam = 1 / 1000 > 0`, `x₀ = 0 ∈ range Aᵀ`,
and `μ = orthogonalityPMF A (contiguousBlockEmbed 4 2)`, simultaneously verifying all hypotheses
and conclusions of the regularized block-Kaczmarz and weighted least-squares convergence
theorems. -/
theorem intended_domain_ill_conditioned_benchmark :
    let A : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1 / 100], ![1, 1, 1 / 100]]
    let x_true : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 100]
    let b : EuclideanSpace ℝ (Fin 4) := A.toEuclideanLin x_true
    let ι := contiguousBlockEmbed 4 2
    let lam : ℝ := 1 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let μ := orthogonalityPMF A ι
    b ∈ LinearMap.range A.toEuclideanLin ∧ b ≠ 0 ∧ A ≠ 0 ∧ A.rank = 3 ∧
      (∀ t : Fin 2, (contiguousBlockFinset 4 2 t).card = 2 ∧
        (A.rowSubmatrix (ι t)).rank = 2 ∧ A.rowSubmatrix (ι t) ≠ 0) ∧
      0 < lam ∧ x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin ∧ 1 ≤ problemCondNumber A b ∧
      IsRowCoveringBlockLaw ι μ ∧ (expectedWeightMatrix A ι lam μ).PosDef ∧
      0 < (expectedProjMatrix A ι lam μ).minPosSingularValue ∧
      (expectedProjMatrix A ι lam μ).minPosSingularValue < 1 ∧
      weightedMinNormLS A ι lam μ b = minNormSol A b ∧ minNormSol A b = x_true ∧
      (∀ T : ℕ,
        ‖(∫ ω, regBlockInnerLoop A b ι lam ω x₀ ∂(samplePathPMF μ T).toMeasure) -
            weightedMinNormLS A ι lam μ b‖ ≤
          (1 - (expectedProjMatrix A ι lam μ).minPosSingularValue) ^ T *
            ‖x₀ - weightedMinNormLS A ι lam μ b‖) := by
  dsimp only
  let A := illCondBenchmarkMatrix
  let x_true := illCondBenchmarkSol
  let b := A.toEuclideanLin x_true
  let ι := contiguousBlockEmbed 4 2
  let lam : ℝ := 1 / 1000
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  let μ := orthogonalityPMF A ι
  have hb_mem : b ∈ LinearMap.range A.toEuclideanLin := ⟨x_true, rfl⟩
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp [b, A, illCondBenchmarkMatrix, x_true, illCondBenchmarkSol, Matrix.toLpLin_apply] at h00
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    simpa [A, illCondBenchmarkMatrix] using congr_fun (congr_fun h0 0) 0
  have hlam : 0 < lam := by norm_num [lam]
  have hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := Submodule.zero_mem _
  have hcov : IsRowCoveringBlockLaw ι μ :=
    isRowCoveringBlockLaw_orthogonalityPMF_contiguous A (by decide)
  have hspec := minPosSingularValue_expectedProjMatrix_lt_one hA_ne hlam hcov
  have hrkA : A.rank = 3 := by
    rw [A.rank_eq_finrank_range_toEuclideanLin,
      LinearMap.finrank_range_of_inj injective_illCondBenchmarkMatrix, finrank_euclideanSpace,
      Fintype.card_fin]
  have hx_mem_range : x_true ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    rw [range_transpose_eq_ker_orthogonal,
      LinearMap.ker_eq_bot.mpr injective_illCondBenchmarkMatrix, Submodule.bot_orthogonal_eq_top]
    trivial
  refine ⟨hb_mem, hb_ne, hA_ne, hrkA, fun t ↦ ?_, hlam, hx₀,
    problemCondNumber_ge_one hb_mem hb_ne, hcov, posDef_expectedWeightMatrix A hlam hcov,
    hspec.1, hspec.2, weightedMinNormLS_eq_minNormSol_of_consistent hlam hcov hb_mem,
    (eq_minNormSol_of_toEuclideanLin_eq_of_mem_range_transpose rfl hx_mem_range).symm,
    norm_expected_regBlockIter_sub_weightedMinNormLS_le A b hlam hcov hx₀⟩
  have hrk := rank_block_illCondBenchmarkMatrix t
  refine ⟨by rw [card_contiguousBlockFinset]; fin_cases t <;> decide, hrk, fun h0 ↦ ?_⟩
  change illCondBenchmarkMatrix.rowSubmatrix (contiguousBlockEmbed 4 2 t) = 0 at h0
  rw [h0, Matrix.rank_zero] at hrk; omega

end IntendedDomainBenchmark

end Papers.arxiv_2510_02156

end
