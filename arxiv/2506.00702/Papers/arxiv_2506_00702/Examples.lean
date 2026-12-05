module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Dione, "Stabilization of the
   Gradient Method for Solving Linear Algebraic Systems -- A Method Related to the Normal
   Equation", arXiv:2506.00702 (v1), https://arxiv.org/abs/2506.00702. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_00702/README.md.
-/

public import Papers.arxiv_2506_00702.Algorithm
public import Papers.arxiv_2506_00702.Convergence

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nonsymmetric and Ill-Conditioned Benchmark Linear Systems

Formalizes Section 4 (`\label{sec5}`, Subsections 4.1 `\label{NEx1}` and 4.2 `\label{NEx2}`) of
Ibrahima Dione, *Stabilization of the Gradient Method for Solving Linear Algebraic Systems — A
Method Related to the Normal Equation* (`arXiv:2506.00702v1`), under standard Lean axioms on
`EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ`. Subsection 4.3 is
formalized in `Papers.arxiv_2506_00702.InverseAndPDEExamples`.

## Main declarations

- **Nonsymmetric $4 \times 4$ benchmark systems**: `Papers.arxiv_2506_00702.matA1`,
  `Papers.arxiv_2506_00702.matA2`, `Papers.arxiv_2506_00702.vecOnes4`,
  `Papers.arxiv_2506_00702.rhsB1`, `Papers.arxiv_2506_00702.rhsB2`,
  `Papers.arxiv_2506_00702.relErrorRatio`,
  `Papers.arxiv_2506_00702.spectralRadius_gaussSeidelMatrix_matA1_lt_one`,
  `Papers.arxiv_2506_00702.jacobi_diverges_matA1`,
  `Papers.arxiv_2506_00702.one_lt_spectralRadius_gaussSeidelMatrix_matA2`,
  `Papers.arxiv_2506_00702.jacobi_matA2_nonconvergence`,
  `Papers.arxiv_2506_00702.exists_gamma_kMax_sgAlgorithm_matA1_matA2`,
  `Papers.arxiv_2506_00702.one_lt_spectralRadius_stabIterMat_matA1_100_11`,
  `Papers.arxiv_2506_00702.one_lt_spectralRadius_stabIterMat_matA2_100_11`.
- **Beck $2 \times 2$ quadratic model & line search**: `Papers.arxiv_2506_00702.beckMat`,
  `Papers.arxiv_2506_00702.beckQuad`, `Papers.arxiv_2506_00702.l2CondNumber_beckMat`,
  `Papers.arxiv_2506_00702.forall_tendsto_gradientIter_beckMat_iff`,
  `Papers.arxiv_2506_00702.stabIterMat_beckMat`,
  `Papers.arxiv_2506_00702.l2_opNorm_stabIterMat_beckMat_strictAnti`,
  `Papers.arxiv_2506_00702.forall_tendsto_stabGradIter_beckMat_iff`,
  `Papers.arxiv_2506_00702.beckExactStepsize`, `Papers.arxiv_2506_00702.beckExactLineIter`,
  `Papers.arxiv_2506_00702.beckExactStepsize_unique_min`,
  `Papers.arxiv_2506_00702.beckExactStepsize_bounds`,
  `Papers.arxiv_2506_00702.tendsto_beckExactLineIter_zero`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_beckMat_of_mem_Icc`,
  `Papers.arxiv_2506_00702.exists_backtrack_exponent`,
  `Papers.arxiv_2506_00702.beckBacktrackStepsize`,
  `Papers.arxiv_2506_00702.beckBacktrackStepsize_mem_Ioc`,
  `Papers.arxiv_2506_00702.beckBacktrackStepsize_armijo`,
  `Papers.arxiv_2506_00702.beckBacktrackStepsize_minimality`,
  `Papers.arxiv_2506_00702.beckBacktrackIter`,
  `Papers.arxiv_2506_00702.beckBacktrackIter_eq_stabGradIter`,
  `Papers.arxiv_2506_00702.tendsto_beckBacktrackIter_zero`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`), lines 372–995:
- Subsection 4.1 (`\label{NEx1}`, `\eqref{Mats}`, `\eqref{CTR2}`, lines 377–618): `matA1`, `matA2`,
  `vecOnes4`, `rhsB1`, `rhsB2`, `relErrorRatio`, Jacobi/Gauss–Seidel/$\alpha = 1$ gradient results,
  stabilized gradient convergence, solver termination, 1-step `\eqref{CTR2}` limit, and
  $\alpha = 100, \gamma = 11$ threshold witnesses.
- Subsection 4.2 (`\label{NEx2}`, `\eqref{Function1}`–`\eqref{Exa461}`, Beck Examples 4.6, 4.8,
  4.9, lines 620–995): `beckMat`, `beckQuad`, `l2CondNumber_beckMat`, constant-step
  characterizations, 1-step `\eqref{SCI2}` limit, `beckExactStepsize`, `beckExactLineIter`,
  variable-step limits, and Armijo backtracking (`exists_backtrack_exponent`,
  `beckBacktrackStepsize`, `beckBacktrackIter`, `tendsto_beckBacktrackIter_zero`).

## Formalization notes

1. Subsection 4.1 (`arXiv:2506.00702v1`, line 392) states that Jacobi converges on $\mathbf{A}_2$ in
   `\eqref{Mats}`. For $\mathbf{A}_2$ as printed ($(\mathbf{A}_2)_{1, 4} = 1$), $\mathbf{J}_2^4 -
   \frac{1}{2}\mathbf{J}_2^2 + \mathbf{I} = \mathbf{0}$ and $\det(\mathbf{J}_2) = 1$, so
   $\varrho(\mathbf{J}_2) \ge 1$ (`jacobi_matA2_nonconvergence`).
2. Subsection 4.1 (`arXiv:2506.00702v1`, line 398), after plotting $\alpha = 10^i$ ($i = -5, -2, 0,
   2, 5$), states without qualifying $\alpha$ that the stabilized method converges for any $\gamma >
   10^1$. Consistent with Corollary 1, at $\alpha = 100, \gamma = 11 > 10^1$,
   both $\mathbf{A}_1$ and $\mathbf{A}_2$ have $\varrho(\mathbf{M}_{11}^{-1}\mathbf{N}_{100}) > 1$
   (`one_lt_spectralRadius_stabIterMat_matA1_100_11`,
   `one_lt_spectralRadius_stabIterMat_matA2_100_11`).
-/

public section
open Filter
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal ENNReal
namespace Papers.arxiv_2506_00702

/-! ### 1. Nonsymmetric $4 \times 4$ Benchmark Systems (`\eqref{Mats}`, `\eqref{CTR2}`) -/

/-- First $4 \times 4$ nonsymmetric benchmark matrix $A_1$. -/
def matA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 2, 3, 4], ![4, 5, 6, 7], ![4, 3, 2, 0], ![0, 2, 3, 4]]
theorem matA1_def :
    matA1 = Matrix.of ![![1, 2, 3, 4], ![4, 5, 6, 7], ![4, 3, 2, 0], ![0, 2, 3, 4]] := by rfl
/-- Second $4 \times 4$ nonsymmetric benchmark matrix $A_2$. -/
def matA2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, 4, -4, 1], ![2, 2, 2, 0], ![2, 2, 1, 0], ![2, 0, 0, 2]]
theorem matA2_def :
    matA2 = Matrix.of ![![2, 4, -4, 1], ![2, 2, 2, 0], ![2, 2, 1, 0], ![2, 0, 0, 2]] := by rfl
/-- Exact reference solution vector $x^\star = (1, 1, 1, 1)^T \in \mathbb{R}^4$. -/
noncomputable def vecOnes4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
theorem vecOnes4_def : vecOnes4 = WithLp.toLp 2 ![1, 1, 1, 1] := by rfl
@[simp, grind =] theorem norm_vecOnes4 : ‖vecOnes4‖ = 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num [vecOnes4_def]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- Right-hand side vector $b_1 = A_1 x^\star$ for the first $4 \times 4$ benchmark system. -/
noncomputable def rhsB1 : EuclideanSpace ℝ (Fin 4) := matA1.toEuclideanLin vecOnes4
theorem rhsB1_def : rhsB1 = matA1.toEuclideanLin vecOnes4 := by rfl
/-- Right-hand side vector $b_2 = A_2 x^\star$ for the second $4 \times 4$ benchmark system. -/
noncomputable def rhsB2 : EuclideanSpace ℝ (Fin 4) := matA2.toEuclideanLin vecOnes4
theorem rhsB2_def : rhsB2 = matA2.toEuclideanLin vecOnes4 := by rfl
/-- Relative Euclidean forward-error ratio $\|x^\star - x\|_2 / \|x^\star\|_2$. -/
noncomputable def relErrorRatio {n : ℕ} (x_star x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x_star - x‖ / ‖x_star‖
theorem relErrorRatio_def {n : ℕ} (x_star x : EuclideanSpace ℝ (Fin n)) :
    relErrorRatio x_star x = ‖x_star - x‖ / ‖x_star‖ := by rfl
private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det = M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]; norm_num [Fin.succAbove, Fin.lt_def]; ring
private lemma det_inv_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (N : Matrix (Fin n) (Fin n) ℝ) : (M⁻¹ * N).det = N.det / M.det := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM; refine (eq_div_iff hdet.ne_zero).mpr ?_
  rw [mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
/-- `matA1` is not symmetric. -/
theorem not_isSymm_matA1 : ¬ matA1.IsSymm := fun h ↦ by
  have h01 := congr_fun (congr_fun h 0) 1; norm_num [matA1_def, Matrix.transpose_apply] at h01
/-- `matA2` is not symmetric. -/
theorem not_isSymm_matA2 : ¬ matA2.IsSymm := fun h ↦ by
  have h01 := congr_fun (congr_fun h 0) 1; norm_num [matA2_def, Matrix.transpose_apply] at h01
/-- `matA1` is not positive definite. -/
theorem not_posDef_matA1 : ¬ matA1.PosDef := fun h ↦
  not_isSymm_matA1 (Matrix.isHermitian_iff_isSymm.mp h.isHermitian)
/-- `matA2` is not positive definite. -/
theorem not_posDef_matA2 : ¬ matA2.PosDef := fun h ↦
  not_isSymm_matA2 (Matrix.isHermitian_iff_isSymm.mp h.isHermitian)
/-- Exact determinant $\det(A_1) = 3$. -/
theorem det_matA1 : matA1.det = 3 := by rw [det_fin_four]; norm_num [matA1_def]
/-- Exact determinant $\det(A_2) = 12$. -/
theorem det_matA2 : matA2.det = 12 := by rw [det_fin_four]; norm_num [matA2_def]
/-- Nonsingularity of `matA1`. -/
theorem isUnit_matA1 : IsUnit matA1 := matA1.isUnit_iff_isUnit_det.mpr (by rw [det_matA1]; norm_num)
/-- Nonsingularity of `matA2`. -/
theorem isUnit_matA2 : IsUnit matA2 := matA2.isUnit_iff_isUnit_det.mpr (by rw [det_matA2]; norm_num)
/-- Full rank $\mathrm{rank}(A_1) = 4$. -/
theorem rank_matA1 : matA1.rank = 4 := by simpa using matA1.rank_of_isUnit isUnit_matA1
/-- Full rank $\mathrm{rank}(A_2) = 4$. -/
theorem rank_matA2 : matA2.rank = 4 := by simpa using matA2.rank_of_isUnit isUnit_matA2
@[simp, grind =] theorem exactSol_matA1_rhsB1 : exactSol matA1 rhsB1 = vecOnes4 := by
  rw [rhsB1_def, exactSol_toEuclideanLin isUnit_matA1]
@[simp, grind =] theorem exactSol_matA2_rhsB2 : exactSol matA2 rhsB2 = vecOnes4 := by
  rw [rhsB2_def, exactSol_toEuclideanLin isUnit_matA2]

/-! ### 2. Classical Jacobi, Gauss–Seidel, and Gradient Behavior on `matA1` and `matA2` -/

private lemma map_ofReal_pow {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal := by
  have hfn : ⇑Complex.ofRealHom = Complex.ofReal := rfl
  simpa only [RingHom.mapMatrix_apply, hfn] using
    ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix.map_pow T k).symm
/-- Exact annihilating relation $G_1^3 = \frac{37}{40} G_1^2$ for `matA1.gaussSeidelMatrix`. -/
theorem gaussSeidelMatrix_matA1_pow_three :
    matA1.gaussSeidelMatrix ^ 3 = (37 / 40 : ℝ) • (matA1.gaussSeidelMatrix ^ 2) := by
  have hinv : (matA1.diagPart - matA1.strictLowerNegPart)⁻¹ = Matrix.of ![![1, 0, 0, 0],
      ![-4 / 5, 1 / 5, 0, 0], ![-4 / 5, -3 / 10, 1 / 2, 0], ![1, 1 / 8, -3 / 8, 1 / 4]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA1_def, Matrix.diagPart_def, Matrix.mul_apply, Fin.sum_univ_four])
  have hG1 : matA1.gaussSeidelMatrix = Matrix.of ![![0, -2, -3, -4], ![0, 8 / 5, 6 / 5, 9 / 5],
      ![0, 8 / 5, 21 / 5, 53 / 10], ![0, -2, -15 / 4, -39 / 8]] := by
    rw [Matrix.gaussSeidelMatrix_def, hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA1_def, Matrix.mul_apply, Fin.sum_univ_four]
  have hsq : matA1.gaussSeidelMatrix ^ 2 = Matrix.of ![![0, 0, 0, 0],
      ![0, 22 / 25, 21 / 100, 93 / 200], ![0, -33 / 25, -63 / 200, -279 / 400],
      ![0, 11 / 20, 21 / 160, 93 / 320]] := by
    rw [sq, hG1]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  rw [pow_succ matA1.gaussSeidelMatrix 2, hsq, hG1]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
/-- The Gauss–Seidel iteration matrix of `matA1` has spectral radius strictly below $1$. -/
theorem spectralRadius_gaussSeidelMatrix_matA1_lt_one :
    spectralRadius ℂ (matA1.gaussSeidelMatrix.map Complex.ofReal) < 1 := by
  set Gc : Matrix (Fin 4) (Fin 4) ℂ := matA1.gaussSeidelMatrix.map Complex.ofReal
  rw [← Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one]
  have hpow : ∀ m : ℕ, matA1.gaussSeidelMatrix ^ (m + 2) =
      ((37 / 40 : ℝ) ^ m) • (matA1.gaussSeidelMatrix ^ 2) := fun m ↦ by induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, smul_mul_assoc, ← pow_succ, gaussSeidelMatrix_matA1_pow_three,
        smul_smul, ← pow_succ]
  have hpowc : (fun m : ℕ ↦ ‖Gc ^ (m + 2)‖) = fun m : ℕ ↦ (37 / 40 : ℝ) ^ m * ‖Gc ^ 2‖ := by
    funext m; have hm : Gc ^ (m + 2) = ((37 / 40 : ℂ) ^ m) • (Gc ^ 2) := by
      dsimp only [Gc]; rw [map_ofReal_pow, map_ofReal_pow, hpow m]
      ext i j; simp [Complex.ofReal_pow]
    rw [hm, norm_smul, norm_pow, show ‖(37 / 40 : ℂ)‖ = (37 / 40 : ℝ) by norm_num]
  rw [← tendsto_add_atTop_iff_nat 2, tendsto_zero_iff_norm_tendsto_zero, hpowc]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖Gc ^ 2‖
/-- Jacobi divergence on `matA1`: $\det(J_1) = -42 / 5$ and $\varrho(J_1) > 1$. -/
theorem jacobi_diverges_matA1 : matA1.jacobiMatrix.det = -42 / 5 ∧
    1 < spectralRadius ℂ (matA1.jacobiMatrix.map Complex.ofReal) := by
  have hdiag : IsUnit matA1.diagPart :=
    Matrix.isUnit_diagPart_iff.mpr fun i ↦ by fin_cases i <;> norm_num [matA1_def]
  have hdet : matA1.jacobiMatrix.det = -42 / 5 := by
    rw [Matrix.jacobiMatrix_def, det_inv_mul hdiag, Matrix.det_diagPart, Fin.prod_univ_four,
      det_fin_four]; norm_num [matA1_def, Matrix.diagPart_def]
  exact ⟨hdet, one_lt_spectralRadius_of_one_lt_abs_det (by rw [hdet]; norm_num)⟩
/-- Standard gradient ($\alpha = 1$) divergence on `matA1`: $\det(I - A_1) = -28$, $\varrho > 1$. -/
theorem gradient_one_diverges_matA1 :
    (1 - matA1).det = -28 ∧ 1 < spectralRadius ℂ ((1 - matA1).map Complex.ofReal) := by
  have hdet : (1 - matA1).det = -28 := by rw [det_fin_four]; norm_num [matA1_def]
  exact ⟨hdet, one_lt_spectralRadius_of_one_lt_abs_det (by rw [hdet]; norm_num)⟩
/-- Eigenvector $v = (-5, 5, 0, 5)^T$ of `matA2.gaussSeidelMatrix` with eigenvalue $5 / 2 > 1$. -/
theorem gaussSeidelMatrix_matA2_eigenvector :
    matA2.gaussSeidelMatrix *ᵥ ![-5, 5, 0, 5] = (5 / 2 : ℝ) • ![-5, 5, 0, 5] := by
  have hinv : (matA2.diagPart - matA2.strictLowerNegPart)⁻¹ = Matrix.of ![![1 / 2, 0, 0, 0],
      ![-1 / 2, 1 / 2, 0, 0], ![0, -1, 1, 0], ![-1 / 2, 0, 0, 1 / 2]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA2_def, Matrix.diagPart_def, Matrix.mul_apply, Fin.sum_univ_four])
  have hG2 : matA2.gaussSeidelMatrix = Matrix.of ![![0, -2, 2, -1 / 2], ![0, 2, -3, 1 / 2],
      ![0, 0, 2, 0], ![0, 2, -2, 1 / 2]] := by
    rw [Matrix.gaussSeidelMatrix_def, hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA2_def, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hG2]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- The Gauss–Seidel iteration matrix of `matA2` has spectral radius strictly greater than $1$. -/
theorem one_lt_spectralRadius_gaussSeidelMatrix_matA2 :
    1 < spectralRadius ℂ (matA2.gaussSeidelMatrix.map Complex.ofReal) := by
  set Gc : Matrix (Fin 4) (Fin 4) ℂ := matA2.gaussSeidelMatrix.map Complex.ofReal
  have hmem : (5 / 2 : ℂ) ∈ spectrum ℂ Gc := by rw [spectrum.mem_iff]; intro hunit; exact (by
    let A5 := algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (5 / 2 : ℂ) - Gc
    let vc : Fin 4 → ℂ := fun j ↦ ((![-5, 5, 0, 5] : Fin 4 → ℝ) j : ℂ)
    have hmul0 : A5 *ᵥ vc = 0 := by
      ext i; have hi := congr_fun gaussSeidelMatrix_matA2_eigenvector i
      have hmap : (Gc *ᵥ vc) i = ((matA2.gaussSeidelMatrix *ᵥ ![-5, 5, 0, 5]) i : ℂ) := by
        simp [Gc, vc, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [Matrix.sub_mulVec, Pi.sub_apply, hmap, hi, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec]; simp [vc]
    have hvc0 := congr_arg (A5⁻¹ *ᵥ ·) hmul0
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (A5.isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hvc0
    have h0 := congr_fun hvc0 0; norm_num [vc] at h0)
  rw [spectralRadius_eq_of_unital]
  exact (show (1 : ℝ≥0∞) < ((‖(5 / 2 : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) by
    exact_mod_cast (show (1 : ℝ) < ‖(5 / 2 : ℂ)‖ by norm_num)).trans_le
      (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Gc) ↦ (‖k‖₊ : ℝ≥0∞)) (5 / 2 : ℂ) hmem)
/-- Standard gradient ($\alpha = 1$) divergence on `matA2`: $\det(I - A_2) = 12$, $\varrho > 1$. -/
theorem gradient_one_diverges_matA2 :
    (1 - matA2).det = 12 ∧ 1 < spectralRadius ℂ ((1 - matA2).map Complex.ofReal) := by
  have hdet : (1 - matA2).det = 12 := by rw [det_fin_four]; norm_num [matA2_def]
  exact ⟨hdet, one_lt_spectralRadius_of_one_lt_abs_det (by rw [hdet]; norm_num)⟩
/-- Quartic annihilating identity $J_2^4 - \frac{1}{2} J_2^2 + I = 0$, unit determinant
$\det(J_2) = 1$, lower bound $1 \le \varrho(J_2)$, and real Jacobi non-convergence on `matA2`. -/
theorem jacobi_matA2_nonconvergence :
    matA2.jacobiMatrix ^ 4 - (1 / 2 : ℝ) • (matA2.jacobiMatrix ^ 2) + 1 = 0 ∧
      matA2.jacobiMatrix.det = 1 ∧ 1 ≤ spectralRadius ℂ (matA2.jacobiMatrix.map Complex.ofReal) ∧
      ¬ ∀ b x₀ : Fin 4 → ℝ, Tendsto (fun k : ℕ ↦
        (Matrix.splittingStep matA2.diagPart (matA2.diagPart - matA2) b)^[k] x₀)
        atTop (nhds (matA2⁻¹ *ᵥ b)) := by
  have hdinv : matA2.diagPart⁻¹ =
      Matrix.of ![![1 / 2, 0, 0, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1 / 2]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA2_def, Matrix.diagPart_def, Matrix.mul_apply, Fin.sum_univ_four])
  have hJ : matA2.jacobiMatrix =
      Matrix.of ![![0, -2, 2, -1 / 2], ![-1, 0, -1, 0], ![-2, -2, 0, 0], ![-1, 0, 0, 0]] := by
    rw [Matrix.jacobiMatrix_def, hdinv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA2_def, Matrix.diagPart_def, Matrix.mul_apply, Fin.sum_univ_four]
  have hJ2 : matA2.jacobiMatrix ^ 2 = Matrix.of ![![-3 / 2, -4, 2, 0], ![2, 4, -2, 1 / 2],
      ![2, 4, -2, 1], ![0, 2, -2, 1 / 2]] := by
    rw [sq, hJ]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  have hann : matA2.jacobiMatrix ^ 4 - (1 / 2 : ℝ) • (matA2.jacobiMatrix ^ 2) + 1 = 0 := by
    rw [pow_add _ 2 2, hJ2]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : matA2.jacobiMatrix.det = 1 := by rw [hJ, det_fin_four]; norm_num
  have hrho : 1 ≤ spectralRadius ℂ (matA2.jacobiMatrix.map Complex.ofReal) :=
    one_le_spectralRadius_of_one_le_abs_det (by rw [hdet]; norm_num)
  refine ⟨hann, hdet, hrho, fun hconv ↦ hrho.not_gt ?_⟩
  have hsplit := Matrix.isMatrixSplitting_jacobi (A := matA2) fun i ↦ by
    fin_cases i <;> norm_num [matA2_def]
  have hreal : ∀ v : Fin 4 → ℝ,
      Tendsto (fun k : ℕ ↦ (matA2.jacobiMatrix ^ k) *ᵥ v) atTop (nhds 0) := fun v ↦ by
    have h0 := hconv 0 v; simp only [Matrix.mulVec_zero] at h0
    have herr := fun k ↦ Matrix.splittingStep_iterate_sub_inv_mulVec hsplit isUnit_matA2 0 v k
    simp only [Matrix.mulVec_zero, sub_zero, Matrix.splittingIterMatrix_def,
      ← Matrix.jacobiMatrix_def] at herr; simpa [herr] using h0
  rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]; intro w
  have hre := hreal fun j ↦ (w j).re; have him := hreal fun j ↦ (w j).im; rw [tendsto_pi_nhds]
  intro i
  have hsp : ∀ k : ℕ, ((matA2.jacobiMatrix.map Complex.ofReal ^ k) *ᵥ w) i =
      (((matA2.jacobiMatrix ^ k) *ᵥ fun j ↦ (w j).re) i : ℂ) +
        (((matA2.jacobiMatrix ^ k) *ᵥ fun j ↦ (w j).im) i : ℂ) * Complex.I := fun k ↦ by
    rw [map_ofReal_pow]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa only [Complex.ofReal_mul] using (congrArg (((matA2.jacobiMatrix ^ k) i j : ℂ) * ·)
        (Complex.re_add_im (w j)).symm).trans (by ring)
  simp_rw [hsp]
  simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp ((tendsto_pi_nhds.mp hre) i)).add
    ((Complex.continuous_ofReal.tendsto 0 |>.comp ((tendsto_pi_nhds.mp him) i)).mul_const Complex.I)

/-! ### 3. Stabilized Gradient Convergence, Solver Termination, and Threshold Witnesses -/

/-- Convergence of `stabGradIter` on `(matA1, rhsB1)` and `(matA2, rhsB2)` to `vecOnes4`. -/
theorem tendsto_stabGradIter_matA1_matA2 (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    (∀ {γ : ℝ}, max 0 ((‖1 - α • matA1‖ - 1) /
        (Matrix.toEuclideanLin matA1).singularValues 3 ^ 2) < γ →
      Tendsto (stabGradIter matA1 rhsB1 (fun _ ↦ α) γ x₀) atTop (nhds vecOnes4)) ∧
    (∀ {γ : ℝ}, max 0 ((‖1 - α • matA2‖ - 1) /
        (Matrix.toEuclideanLin matA2).singularValues 3 ^ 2) < γ →
      Tendsto (stabGradIter matA2 rhsB2 (fun _ ↦ α) γ x₀) atTop (nhds vecOnes4)) :=
  ⟨fun hγ ↦ by rw [← exactSol_matA1_rhsB1]; exact
    tendsto_stabGradIter_const_exactSol_of_gt_threshold isUnit_matA1 rhsB1 α hγ x₀,
   fun hγ ↦ by rw [← exactSol_matA2_rhsB2]; exact
    tendsto_stabGradIter_const_exactSol_of_gt_threshold isUnit_matA2 rhsB2 α hγ x₀⟩
private lemma exists_gamma_kMax_sgAlgorithm_of_isUnit {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsUnit A) {b : EuclideanSpace ℝ (Fin 4)} (hb : b ≠ 0) (α : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ Γ > 0, ∀ γ > Γ, ∃ K : ℕ, ∀ kMax ≥ K,
      1 ≤ sgAlgorithmSteps A b 0 ε kMax γ α ∧ sgAlgorithmSteps A b 0 ε kMax γ α ≤ kMax ∧
        relResidualRatio A b 0 (sgAlgorithm A b 0 ε kMax γ α) ≤ ε := by
  have hr₀ : A.linearResidual b 0 ≠ 0 := by rwa [Matrix.linearResidual_zero_right]
  exact ⟨max 1 ((‖1 - α • A‖ - 1) / (Matrix.toEuclideanLin A).singularValues 3 ^ 2),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun γ hγ ↦
      exists_kMax_one_le_steps_and_relResidualRatio_le hA hε hε1 hr₀
        (tendsto_stabGradIter_const_exactSol_of_gt_threshold hA b α
          (lt_of_le_of_lt (max_le_max_right _ zero_le_one) hγ) 0)⟩
/-- Solver termination of `sgAlgorithm` from $x_0 = 0$ on `(matA1, rhsB1)` and `(matA2, rhsB2)`. -/
theorem exists_gamma_kMax_sgAlgorithm_matA1_matA2 (α : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ Γ > 0, ∀ γ > Γ, ∃ K : ℕ, ∀ kMax ≥ K, 1 ≤ sgAlgorithmSteps matA1 rhsB1 0 ε kMax γ α ∧
      sgAlgorithmSteps matA1 rhsB1 0 ε kMax γ α ≤ kMax ∧
      relResidualRatio matA1 rhsB1 0 (sgAlgorithm matA1 rhsB1 0 ε kMax γ α) ≤ ε) ∧
    (∃ Γ > 0, ∀ γ > Γ, ∃ K : ℕ, ∀ kMax ≥ K, 1 ≤ sgAlgorithmSteps matA2 rhsB2 0 ε kMax γ α ∧
      sgAlgorithmSteps matA2 rhsB2 0 ε kMax γ α ≤ kMax ∧
      relResidualRatio matA2 rhsB2 0 (sgAlgorithm matA2 rhsB2 0 ε kMax γ α) ≤ ε) :=
  ⟨exists_gamma_kMax_sgAlgorithm_of_isUnit isUnit_matA1 (fun h0 ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 0
    norm_num [rhsB1_def, matA1_def, vecOnes4_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h1) α hε hε1,
   exists_gamma_kMax_sgAlgorithm_of_isUnit isUnit_matA2 (fun h0 ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 0
    norm_num [rhsB2_def, matA2_def, vecOnes4_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h1) α hε hε1⟩
private lemma exists_gamma_relErrorRatio_lt {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A)
    {b : EuclideanSpace ℝ (Fin 4)} (hsol : exactSol A b = vecOnes4) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ > 0, ∀ γ > Γ, relErrorRatio vecOnes4 (stabGradIter A b (fun _ ↦ α) γ 0 1) < ε := by
  have hlim := tendsto_stabGradIter_gamma_atTop_exactSol hA b α 0 le_rfl; rw [hsol] at hlim
  have heq : (fun γ : ℝ ↦ relErrorRatio vecOnes4 (stabGradIter A b (fun _ ↦ α) γ 0 1)) =
      fun γ : ℝ ↦ ‖stabGradIter A b (fun _ ↦ α) γ 0 1 - vecOnes4‖ / 2 :=
    funext fun γ ↦ by rw [relErrorRatio_def, norm_vecOnes4, norm_sub_rev]
  have hrel : Tendsto (fun γ : ℝ ↦ relErrorRatio vecOnes4 (stabGradIter A b (fun _ ↦ α) γ 0 1))
      atTop (nhds 0) := by
    rw [heq]; simpa only [zero_div] using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).div_const 2
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hrel.eventually (gt_mem_nhds hε))
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun γ hγ ↦ hB γ ((le_max_right 1 B).trans hγ.le)⟩
/-- One-step convergence (`relErrorRatio < ε`) on `(matA1, rhsB1)` and `(matA2, rhsB2)`. -/
theorem exists_gamma_relErrorRatio_stabGradIter_one_lt (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ Γ > 0, ∀ γ > Γ, relErrorRatio vecOnes4 (stabGradIter matA1 rhsB1 (fun _ ↦ α) γ 0 1) < ε) ∧
    (∃ Γ > 0, ∀ γ > Γ, relErrorRatio vecOnes4 (stabGradIter matA2 rhsB2 (fun _ ↦ α) γ 0 1) < ε) :=
  ⟨exists_gamma_relErrorRatio_lt isUnit_matA1 exactSol_matA1_rhsB1 α hε,
   exists_gamma_relErrorRatio_lt isUnit_matA2 exactSol_matA2_rhsB2 α hε⟩
private lemma threshold_witness_of_det {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A)
    {b : EuclideanSpace ℝ (Fin 4)} (hsol : exactSol A b = vecOnes4) {dM dN : ℝ}
    (hM : (stabPrecond A 11).det = dM) (hN : (stabRem A 100).det = dN) (hgt : 1 < |dN / dM|) :
    1 < spectralRadius ℂ ((stabIterMat A 100 11).map Complex.ofReal) ∧ ¬ ∀ x₀,
      Tendsto (stabGradIter A b (fun _ ↦ 100) 11 x₀) atTop (nhds vecOnes4) := by
  have hrho : 1 < spectralRadius ℂ ((stabIterMat A 100 11).map Complex.ofReal) :=
    one_lt_spectralRadius_of_one_lt_abs_det (by
      rwa [stabIterMat_def, det_inv_mul (isUnit_stabPrecond A (by norm_num)), hM, hN])
  refine ⟨hrho, ?_⟩; rw [← hsol,
    forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one hA b 100 (by norm_num)]
  exact hrho.not_gt
/-- Step-size threshold witness on `matA1` at $\alpha = 100, \gamma = 11 > 10$. -/
theorem one_lt_spectralRadius_stabIterMat_matA1_100_11 :
    1 < spectralRadius ℂ ((stabIterMat matA1 100 11).map Complex.ofReal) ∧ ¬ ∀ x₀,
      Tendsto (stabGradIter matA1 rhsB1 (fun _ ↦ 100) 11 x₀) atTop (nhds vecOnes4) := by
  have hAtA : matA1ᵀ * matA1 = Matrix.of ![![33, 34, 35, 32], ![34, 42, 48, 51],
      ![35, 48, 58, 66], ![32, 51, 66, 81]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA1_def, Matrix.mul_apply, Fin.sum_univ_four]
  exact threshold_witness_of_det isUnit_matA1 exactSol_matA1_rhsB1 (dM := 2449217)
    (dN := 282968801) (by rw [stabPrecond_def, hAtA, det_fin_four]; norm_num)
    (by rw [stabRem_def, det_fin_four]; norm_num [matA1_def]) (by norm_num)
/-- Step-size threshold witness on `matA2` at $\alpha = 100, \gamma = 11 > 10$. -/
theorem one_lt_spectralRadius_stabIterMat_matA2_100_11 :
    1 < spectralRadius ℂ ((stabIterMat matA2 100 11).map Complex.ofReal) ∧ ¬ ∀ x₀,
      Tendsto (stabGradIter matA2 rhsB2 (fun _ ↦ 100) 11 x₀) atTop (nhds vecOnes4) := by
  have hAtA : matA2ᵀ * matA2 = Matrix.of ![![16, 16, -2, 6], ![16, 24, -10, 4],
      ![-2, -10, 21, -4], ![6, 4, -4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA2_def, Matrix.mul_apply, Fin.sum_univ_four]
  exact threshold_witness_of_det isUnit_matA2 exactSol_matA2_rhsB2 (dM := 7944256)
    (dN := 1194119301) (by rw [stabPrecond_def, hAtA, det_fin_four]; norm_num)
    (by rw [stabRem_def, det_fin_four]; norm_num [matA2_def]) (by norm_num)

/-! ### 4. Parameterized $2 \times 2$ Quadratic Model (`\eqref{Function1}`–`\eqref{MatV1}`) -/

/-- Parameterized $2 \times 2$ diagonal Hessian matrix $\mathbb{A}_a = \mathrm{diag}(1, a)$. -/
def beckMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, a]
theorem beckMat_def (a : ℝ) : beckMat a = Matrix.diagonal ![1, a] := by rfl
/-- Quadratic objective $\langle \mathbb{A}_a x, x\rangle_2$ on $\mathbb{R}^2$. -/
noncomputable def beckQuad (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪(beckMat a).toEuclideanLin x, x⟫_ℝ
theorem beckQuad_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    beckQuad a x = ⟪(beckMat a).toEuclideanLin x, x⟫_ℝ := by rfl
/-- Coordinate identity $\langle \mathbb{A}_a x, x\rangle_2 = x_0^2 + a x_1^2$. -/
theorem beckQuad_eq_add_sq (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    beckQuad a x = x.ofLp 0 ^ 2 + a * x.ofLp 1 ^ 2 := by
  rw [beckQuad_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, beckMat_def]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
/-- Symmetry of `beckMat a` for all $a \in \mathbb{R}$. -/
theorem isSymm_beckMat (a : ℝ) : (beckMat a).IsSymm := by
  rw [beckMat_def]; exact Matrix.diagonal_transpose _
/-- Positive definiteness of `beckMat a` for $a > 0$. -/
theorem posDef_beckMat {a : ℝ} (ha : 0 < a) : (beckMat a).PosDef := by
  rw [beckMat_def]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [ha]
/-- Invertibility of `beckMat a` for $a > 0$. -/
theorem isUnit_beckMat {a : ℝ} (ha : 0 < a) : IsUnit (beckMat a) := (posDef_beckMat ha).isUnit
/-- Full rank $\mathrm{rank}(\mathbb{A}_a) = 2$ for $a > 0$. -/
theorem rank_beckMat {a : ℝ} (ha : 0 < a) : (beckMat a).rank = 2 := by
  simpa using (beckMat a).rank_of_isUnit (isUnit_beckMat ha)
/-- Exact solution of $\mathbb{A}_a x = 0$ is $0$. -/
theorem exactSol_beckMat_zero (a : ℝ) : exactSol (beckMat a) 0 = 0 :=
  exactSol_zero_right (beckMat a)
@[simp, grind =] theorem gradient_beckQuad (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (beckQuad a) x = (2 : ℝ) • (beckMat a).toEuclideanLin x := by
  have heq : beckQuad a = quadEnergy ((2 : ℝ) • beckMat a) 0 := by
    funext y; simp only [beckQuad_def, quadEnergy_def, map_smul, LinearMap.smul_apply,
      real_inner_smul_left, inner_zero_left, sub_zero]; ring
  have hg := hasGradientAt_quadEnergy ((isSymm_beckMat a).smul (2 : ℝ)) 0 x
  rw [heq]; simpa only [map_smul, LinearMap.smul_apply, sub_zero] using hg.gradient
private lemma l2_opNorm_diagonal_two (c d : ℝ) :
    ‖(Matrix.diagonal ![c, d] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max |c| |d| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [Real.norm_eq_abs]
  · exact max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![c, d] 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![c, d] 1)
private lemma inv_diagonal_two {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (Matrix.diagonal ![c, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![c⁻¹, d⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hc, mul_inv_cancel₀ hd]
private lemma l2_opNorm_beckMat {a : ℝ} (ha : 0 < a) : ‖beckMat a‖ = max 1 a := by
  rw [beckMat_def, l2_opNorm_diagonal_two, abs_one, abs_of_pos ha]
private lemma singularValues_one_beckMat {a : ℝ} (ha : 0 < a) :
    (Matrix.toEuclideanLin (beckMat a)).singularValues 1 = min 1 a := by
  have hinv : ‖(beckMat a)⁻¹‖ = (min 1 a)⁻¹ := by
    rw [beckMat_def, inv_diagonal_two one_ne_zero ha.ne', l2_opNorm_diagonal_two, inv_one, abs_one,
      abs_of_pos (inv_pos.mpr ha)]; rcases le_total 1 a with h1a | ha1
    · rw [min_eq_left h1a, inv_one, max_eq_left (inv_le_one_of_one_le₀ h1a)]
    · rw [min_eq_right ha1, max_eq_right ((one_le_inv₀ ha).mpr ha1)]
  exact inv_injective ((Matrix.l2_opNorm_inv_eq_inv_singularValues_pred
    (isUnit_beckMat ha)).symm.trans hinv)
/-- Exact Euclidean condition number $\kappa_2(\mathbb{A}_a) = a$ if $1 \le a$, else $1 / a$. -/
theorem l2CondNumber_beckMat {a : ℝ} (ha : 0 < a) :
    (beckMat a).l2CondNumber = if 1 ≤ a then a else 1 / a := by
  rw [Matrix.l2CondNumber_eq_div_singularValues (isUnit_beckMat ha),
    ← Matrix.l2_opNorm_eq_singularValues_zero, l2_opNorm_beckMat ha, singularValues_one_beckMat ha]
  split_ifs with h1a
  · rw [max_eq_right h1a, min_eq_left h1a, div_one]
  · have ha1 : a ≤ 1 := le_of_not_ge h1a; rw [max_eq_left ha1, min_eq_right ha1]
/-- Diagonal formula and norm for $I - \alpha \mathbb{A}_a$. -/
theorem one_sub_smul_beckMat (a α : ℝ) : 1 - α • beckMat a = Matrix.diagonal ![1 - α, 1 - α * a] ∧
    ‖1 - α • beckMat a‖ = max |1 - α| |1 - α * a| := by
  have hd : 1 - α • beckMat a = Matrix.diagonal ![1 - α, 1 - α * a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [beckMat_def]
  exact ⟨hd, by rw [hd, l2_opNorm_diagonal_two]⟩
private lemma forall_tendsto_diagonal_two_pow_iff (c d : ℝ) : (∀ v : EuclideanSpace ℝ (Fin 2),
    Tendsto (fun k : ℕ ↦ ((Matrix.diagonal ![c, d] : Matrix (Fin 2) (Fin 2) ℝ) ^ k).toEuclideanLin
      v) atTop (nhds 0)) ↔ max |c| |d| < 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c, d]
  have hpow : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ((D ^ k).toEuclideanLin v).ofLp i = (![c, d] i) ^ k * v.ofLp i := fun k v i ↦ by
    rw [Matrix.diagonal_pow]; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have hi : ∀ i : Fin 2, |![c, d] i| < 1 := fun i ↦ by
      have hp := (tendsto_pi_nhds.mp (((PiLp.continuous_ofLp 2 _).tendsto 0).comp
        (h (WithLp.toLp 2 ![1, 1])))) i
      have heq : (fun k : ℕ ↦ ((D ^ k).toEuclideanLin (WithLp.toLp 2 ![1, 1])).ofLp i) =
          fun k : ℕ ↦ (![c, d] i) ^ k := funext fun k ↦ by rw [hpow]; fin_cases i <;> simp
      rw [Function.comp_def, heq, WithLp.ofLp_zero, Pi.zero_apply] at hp
      simpa [Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
    exact max_lt (hi 0) (hi 1)
  · have hvec : Tendsto (fun k : ℕ ↦ fun i : Fin 2 ↦ (![c, d] i) ^ k * v.ofLp i)
        atTop (nhds 0) := by
      rw [tendsto_pi_nhds]; intro i; have hi : |![c, d] i| < 1 := by fin_cases i <;> simp_all
      simpa only [Pi.zero_apply, zero_mul] using (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr
        (by rwa [Real.norm_eq_abs])).mul_const (v.ofLp i)
    have heq : (fun k : ℕ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ (![c, d] i) ^ k * v.ofLp i)) =
        fun k : ℕ ↦ (D ^ k).toEuclideanLin v := by
      funext k; apply WithLp.ofLp_injective 2; ext i; exact (hpow k v i).symm
    simpa only [Function.comp_def, WithLp.toLp_zero, heq] using
      ((PiLp.continuous_toLp 2 _).tendsto 0).comp hvec
/-- Constant-stepsize `gradientIter` on `beckMat a` ($a > 0$) converges iff
$0 < \alpha < \min(2, 2 / a)$. -/
theorem forall_tendsto_gradientIter_beckMat_iff {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      Tendsto (gradientIter (beckMat a) b (fun _ ↦ α) x₀) atTop (nhds (exactSol (beckMat a) b))) ↔
      0 < α ∧ α < min 2 (2 / a) := by
  have hsub : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      gradientIter (beckMat a) b (fun _ ↦ α) x₀ k - exactSol (beckMat a) b =
        ((1 - α • beckMat a) ^ k).toEuclideanLin (x₀ - exactSol (beckMat a) b) := fun x₀ k ↦ by
    induction k with
    | zero => rw [gradientIter_zero, pow_zero]; apply WithLp.ofLp_injective 2; simp
    | succ k ih =>
      rw [gradientIter_succ]; conv_lhs => rw [← gradientStep_apply_exactSol (isUnit_beckMat ha) b α]
      rw [gradientStep_eq_one_sub_smul_add, gradientStep_eq_one_sub_smul_add,
        add_sub_add_right_eq_sub, ← map_sub, ih]; apply WithLp.ofLp_injective 2
      change (1 - α • beckMat a) *ᵥ (((1 - α • beckMat a) ^ k) *ᵥ _) =
        ((1 - α • beckMat a) ^ (k + 1)) *ᵥ _; rw [Matrix.mulVec_mulVec, ← pow_succ']
  trans (∀ v : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k : ℕ ↦ ((1 - α • beckMat a) ^ k).toEuclideanLin v) atTop (nhds 0))
  · exact ⟨fun hc v ↦ by simpa only [hsub, add_sub_cancel_right] using
      tendsto_sub_nhds_zero_iff.mpr (hc (v + exactSol (beckMat a) b)),
     fun hp x₀ ↦ by rw [← tendsto_sub_nhds_zero_iff]; simp_rw [hsub x₀]; exact hp _⟩
  rw [(one_sub_smul_beckMat a α).1, forall_tendsto_diagonal_two_pow_iff, max_lt_iff, abs_lt, abs_lt]
  refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨by linarith, lt_min (by linarith) ((lt_div_iff₀ ha).mpr
    (by linarith))⟩, fun ⟨hα0, hαm⟩ ↦ ⟨⟨by linarith [lt_of_lt_of_le hαm (min_le_left 2 (2 / a))],
      by linarith⟩, ⟨?_, by nlinarith⟩⟩⟩
  have hlt := (lt_div_iff₀ ha).mp (lt_of_lt_of_le hαm (min_le_right 2 (2 / a))); linarith
/-- At $a = 2$ and $\alpha = 100$, `gradientIter` on `beckMat 2` fails to converge globally. -/
theorem not_forall_tendsto_gradientIter_beckMat_two_100 : ¬ ∀ x₀ : EuclideanSpace ℝ (Fin 2),
    Tendsto (gradientIter (beckMat 2) 0 (fun _ ↦ 100) x₀) atTop (nhds 0) := by
  have hiff := forall_tendsto_gradientIter_beckMat_iff (by norm_num : (0 : ℝ) < 2) 0 100
  rw [exactSol_beckMat_zero] at hiff; rw [hiff]; norm_num
/-- Diagonal formula and Euclidean norm for `stabIterMat (beckMat a) α γ` when $\gamma > 0$. -/
theorem stabIterMat_beckMat (a α : ℝ) {γ : ℝ} (hγ : 0 < γ) : stabIterMat (beckMat a) α γ =
      Matrix.diagonal ![(1 - α) / (1 + γ), (1 - α * a) / (1 + γ * a ^ 2)] ∧
    ‖stabIterMat (beckMat a) α γ‖ = max (|1 - α| / (1 + γ)) (|1 - α * a| / (1 + γ * a ^ 2)) := by
  have hM : stabPrecond (beckMat a) γ = Matrix.diagonal ![1 + γ, 1 + γ * a ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stabPrecond_def, beckMat_def, Matrix.diagonal_mul_diagonal, sq]
  have hd : stabIterMat (beckMat a) α γ =
      Matrix.diagonal ![(1 - α) / (1 + γ), (1 - α * a) / (1 + γ * a ^ 2)] := by
    rw [stabIterMat_def, stabRem_def, hM, inv_diagonal_two (by linarith) (by positivity),
      (one_sub_smul_beckMat a α).1, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]
  exact ⟨hd, by rw [hd, l2_opNorm_diagonal_two, abs_div, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + γ),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + γ * a ^ 2)]⟩
/-- Strict decrease of `‖stabIterMat (beckMat a) α γ‖` in $\gamma > 0$ ($a > 0$). -/
theorem l2_opNorm_stabIterMat_beckMat_strictAnti {a α : ℝ} (ha : 0 < a) (hαa : α ≠ 1 ∨ a ≠ 1)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    ‖stabIterMat (beckMat a) α γ₂‖ < ‖stabIterMat (beckMat a) α γ₁‖ := by
  rw [(stabIterMat_beckMat a α hγ₁).2, (stabIterMat_beckMat a α (hγ₁.trans hγ)).2, max_lt_iff]
  have hpos_rhs : 0 < max (|1 - α| / (1 + γ₁)) (|1 - α * a| / (1 + γ₁ * a ^ 2)) := by
    by_cases hα1 : α = 1
    · have ha1 : 1 - α * a ≠ 0 := by
        rw [hα1, one_mul]; exact sub_ne_zero.mpr (hαa.resolve_left (not_not.mpr hα1)).symm
      exact lt_of_lt_of_le (div_pos (abs_pos.mpr ha1) (by positivity)) (le_max_right _ _)
    · exact lt_of_lt_of_le (div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1)))
        (by linarith)) (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · by_cases h0 : |1 - α| = 0
    · simpa [h0] using hpos_rhs
    · exact (div_lt_div_of_pos_left (abs_pos.mpr (abs_ne_zero.mp h0))
        (by linarith) (by linarith)).trans_le (le_max_left _ _)
  · by_cases h0 : |1 - α * a| = 0
    · simpa [h0] using hpos_rhs
    · exact (div_lt_div_of_pos_left (abs_pos.mpr (abs_ne_zero.mp h0)) (by positivity)
        (by nlinarith [sq_pos_of_pos ha])).trans_le (le_max_right _ _)
private lemma tendsto_stabGradIter_beckMat_iff_lt {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) : (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      Tendsto (stabGradIter (beckMat a) b (fun _ ↦ α) γ x₀) atTop (nhds (exactSol (beckMat a) b))) ↔
      max (|1 - α| - 1) ((|1 - α * a| - 1) / a ^ 2) < γ := by
  trans (∀ v : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k : ℕ ↦ ((stabIterMat (beckMat a) α γ) ^ k).toEuclideanLin v) atTop (nhds 0))
  · exact ⟨fun hc v ↦ by
      simpa only [stabGradIter_const_sub_exactSol (isUnit_beckMat ha) b α hγ,
        add_sub_cancel_right] using tendsto_sub_nhds_zero_iff.mpr (hc (v + exactSol (beckMat a) b)),
     fun hp x₀ ↦ by rw [← tendsto_sub_nhds_zero_iff]; simp_rw [stabGradIter_const_sub_exactSol
      (isUnit_beckMat ha) b α hγ x₀]; exact hp _⟩
  rw [(stabIterMat_beckMat a α hγ).1, forall_tendsto_diagonal_two_pow_iff, abs_div, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + γ),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + γ * a ^ 2), max_lt_iff, max_lt_iff,
    div_lt_one (by linarith), div_lt_one (by positivity), div_lt_iff₀ (sq_pos_of_pos ha)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Convergence characterization for constant-stepsize `stabGradIter` on `beckMat a` ($a, \gamma >
0$). -/
theorem forall_tendsto_stabGradIter_beckMat_iff {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ((∀ x₀ : EuclideanSpace ℝ (Fin 2), Tendsto (stabGradIter (beckMat a) b (fun _ ↦ α) γ x₀) atTop
        (nhds (exactSol (beckMat a) b))) ↔ max (|1 - α| - 1) ((|1 - α * a| - 1) / a ^ 2) < γ) ∧
    (∀ x₀, Tendsto (stabGradIter (beckMat 2) 0 (fun _ ↦ 1 / 10) γ x₀) atTop (nhds 0)) ∧
    (98 < γ → ∀ x₀, Tendsto (stabGradIter (beckMat 2) 0 (fun _ ↦ 100) γ x₀) atTop (nhds 0)) := by
  refine ⟨tendsto_stabGradIter_beckMat_iff_lt ha b α hγ, fun x₀ ↦ ?_, fun hγ98 x₀ ↦ ?_⟩
  · have h := (tendsto_stabGradIter_beckMat_iff_lt (by norm_num : (0 : ℝ) < 2) 0 (1 / 10) hγ).mpr
      (lt_of_le_of_lt (by norm_num) hγ) x₀; rwa [exactSol_beckMat_zero] at h
  · have h := (tendsto_stabGradIter_beckMat_iff_lt (by norm_num : (0 : ℝ) < 2) 0 100 hγ).mpr
      (lt_of_eq_of_lt (by norm_num) hγ98) x₀; rwa [exactSol_beckMat_zero] at h
/-- One-step residual bound $\|\mathbb{A}_a x_\gamma^{[1]}\|_2 \le \varepsilon$ on `beckMat a`
($a > 0$). -/
theorem exists_gamma_norm_beckMat_stabGradIter_one_le {a : ℝ} (ha : 0 < a) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) : ∃ Γ > 0, ∀ γ > Γ,
      ‖(beckMat a).toEuclideanLin (stabGradIter (beckMat a) 0 (fun _ ↦ α) γ x₀ 1)‖ ≤ ε := by
  have hlim := tendsto_stabGradIter_gamma_atTop_exactSol (isUnit_beckMat ha) 0 α x₀ le_rfl
  rw [exactSol_beckMat_zero] at hlim
  have hg : Tendsto (fun γ : ℝ ↦
      ‖beckMat a‖ * ‖stabGradIter (beckMat a) 0 (fun _ ↦ α) γ x₀ 1‖) atTop (nhds 0) := by
    simpa only [norm_zero, mul_zero] using hlim.norm.const_mul ‖beckMat a‖
  have hnorm0 : Tendsto (fun γ : ℝ ↦
      ‖(beckMat a).toEuclideanLin (stabGradIter (beckMat a) 0 (fun _ ↦ α) γ x₀ 1)‖)
      atTop (nhds 0) := squeeze_zero (fun _ ↦ norm_nonneg _) (fun γ ↦ by
    set y := stabGradIter (beckMat a) 0 (fun _ ↦ α) γ x₀ 1
    have h := (beckMat a).l2_opNorm_mulVec y
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm ((beckMat a) *ᵥ y.ofLp) =
      (beckMat a).toEuclideanLin y from rfl] at h; exact h) hg
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hnorm0.eventually (gt_mem_nhds hε))
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun γ hγ ↦ (hB γ ((le_max_right 1 B).trans hγ.le)).le⟩

/-! ### 5. Exact Line Search and Backtracking Variable Stepsizes (`\eqref{Exa461}`) -/

/-- Exact line-search stepsize along $-\nabla(\mathrm{beckQuad}\, a)(x)$. -/
noncomputable def beckExactStepsize (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖(beckMat a).toEuclideanLin x‖ ^ 2 /
    (2 * ⟪(beckMat a).toEuclideanLin ((beckMat a).toEuclideanLin x),
      (beckMat a).toEuclideanLin x⟫_ℝ)
theorem beckExactStepsize_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    beckExactStepsize a x = ‖(beckMat a).toEuclideanLin x‖ ^ 2 /
      (2 * ⟪(beckMat a).toEuclideanLin ((beckMat a).toEuclideanLin x),
        (beckMat a).toEuclideanLin x⟫_ℝ) := by rfl
/-- Exact-line-search stabilized gradient sequence on `beckMat a` with $b = 0$. -/
noncomputable def beckExactLineIter (a γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x₀
  | k + 1 => stabGradStep (beckMat a) 0
      (beckExactStepsize a (beckExactLineIter a γ x₀ k)) γ (beckExactLineIter a γ x₀ k)
theorem beckExactLineIter_eq_stabGradIter (a γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    beckExactLineIter a γ x₀ = stabGradIter (beckMat a) 0
      (fun k ↦ beckExactStepsize a (beckExactLineIter a γ x₀ k)) γ x₀ := by
  funext k; induction k with
  | zero => simp [beckExactLineIter]
  | succ k ih => simp only [beckExactLineIter, stabGradIter_succ]; rw [← ih]
private lemma beckExactStepsize_coord (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(beckMat a).toEuclideanLin x‖ ^ 2 = x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2 ∧
      ⟪(beckMat a).toEuclideanLin ((beckMat a).toEuclideanLin x),
        (beckMat a).toEuclideanLin x⟫_ℝ = x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, beckMat_def]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
  · change beckQuad a ((beckMat a).toEuclideanLin x) = _; rw [beckQuad_eq_add_sq, beckMat_def]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
private lemma beck_cubic_denom_pos {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : 0 < x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2 := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hpos
  rcases ne_or_eq (x.ofLp 0) 0 with h0 | h0
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (by positivity)
  · have h1 : 0 < x.ofLp 1 ^ 2 := by simpa [h0, Real.norm_eq_abs, sq_abs] using hpos
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (pow_pos ha 3) h1)
/-- Unique minimization of $\alpha \mapsto \mathrm{beckQuad}\, a(x - \alpha \nabla(\mathrm{beckQuad}
\, a)(x))$ at `beckExactStepsize a x` ($a > 0$, $x \neq 0$). -/
theorem beckExactStepsize_unique_min {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : IsMinOn (fun α : ℝ ↦ beckQuad a (x - α • gradient (beckQuad a) x)) Set.univ
      (beckExactStepsize a x) ∧ ∀ α : ℝ, α ≠ beckExactStepsize a x →
      beckQuad a (x - beckExactStepsize a x • gradient (beckQuad a) x) <
        beckQuad a (x - α • gradient (beckQuad a) x) := by
  obtain ⟨hN, hD⟩ := beckExactStepsize_coord a x
  have hDpos : 0 < x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2 := beck_cubic_denom_pos ha hx
  have hexp : ∀ t : ℝ, beckQuad a (x - t • gradient (beckQuad a) x) =
      beckQuad a x - 4 * t * (x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2) +
        4 * t ^ 2 * (x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2) := fun t ↦ by
    rw [gradient_beckQuad, beckQuad_eq_add_sq, beckQuad_eq_add_sq, beckMat_def]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hsq : ∀ α : ℝ, beckQuad a (x - α • gradient (beckQuad a) x) -
      beckQuad a (x - beckExactStepsize a x • gradient (beckQuad a) x) =
      4 * (x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2) * (α - beckExactStepsize a x) ^ 2 := fun α ↦ by
    rw [hexp α, hexp (beckExactStepsize a x), beckExactStepsize_def, hN, hD]
    field_simp [hDpos.ne']; ring
  have hc : 0 < 4 * (x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2) := mul_pos (by norm_num) hDpos
  refine ⟨fun α _ ↦ ?_, fun α hne ↦ ?_⟩
  · change beckQuad a (x - beckExactStepsize a x • gradient (beckQuad a) x) ≤
      beckQuad a (x - α • gradient (beckQuad a) x)
    linarith [hsq α, mul_nonneg hc.le (sq_nonneg (α - beckExactStepsize a x))]
  · linarith [hsq α, mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
private lemma beckExactStepsize_mem_Icc {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    1 / (2 * max 1 a) ≤ beckExactStepsize a x ∧ beckExactStepsize a x ≤ 1 / (2 * min 1 a) := by
  have hmax_pos : 0 < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  obtain ⟨hN, hD⟩ := beckExactStepsize_coord a x; rw [beckExactStepsize_def, hN, hD]
  set N : ℝ := x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2; set D : ℝ := x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2
  have hDpos : 0 < D := beck_cubic_denom_pos ha hx
  have hD_le : D ≤ max 1 a * N := by
    nlinarith [le_max_left 1 a, le_max_right 1 a, sq_nonneg (x.ofLp 0),
      mul_nonneg (sq_nonneg a) (sq_nonneg (x.ofLp 1))]
  have hmin_le : min 1 a * N ≤ D := by
    nlinarith [min_le_left 1 a, min_le_right 1 a, sq_nonneg (x.ofLp 0),
      mul_nonneg (sq_nonneg a) (sq_nonneg (x.ofLp 1))]
  exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith⟩
/-- Rayleigh-quotient and uniform bounds on `beckExactStepsize a` ($a > 0$). -/
theorem beckExactStepsize_bounds {a : ℝ} (ha : 0 < a) :
    (∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      1 / (2 * max 1 a) ≤ beckExactStepsize a x ∧ beckExactStepsize a x ≤ 1 / (2 * min 1 a)) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), |beckExactStepsize a y| ≤ 1 / (2 * min 1 a)) := by
  have hmax_pos : 0 < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  refine ⟨fun hx ↦ beckExactStepsize_mem_Icc ha hx, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; rw [show beckExactStepsize a 0 = 0 by simp [beckExactStepsize_def], abs_zero]
    positivity
  · rw [abs_of_nonneg (le_trans (by positivity) (beckExactStepsize_mem_Icc ha hy).1)]
    exact (beckExactStepsize_mem_Icc ha hy).2
/-- Convergence of `beckExactLineIter` to $0$ ($a > 0$), including $a = 2, x_0 = (2, 1)^T$. -/
theorem tendsto_beckExactLineIter_zero :
    (∀ {a : ℝ}, 0 < a → ∀ {γ : ℝ}, max 1 a / (2 * min 1 a ^ 3) < γ →
      ∀ x₀ : EuclideanSpace ℝ (Fin 2), Tendsto (beckExactLineIter a γ x₀) atTop (nhds 0)) ∧
    (∀ {γ : ℝ}, 1 < γ →
      Tendsto (beckExactLineIter 2 γ (WithLp.toLp 2 ![2, 1])) atTop (nhds 0)) := by
  suffices hgen : ∀ {a : ℝ}, 0 < a → ∀ {γ : ℝ}, max 1 a / (2 * min 1 a ^ 3) < γ →
      ∀ x₀ : EuclideanSpace ℝ (Fin 2), Tendsto (beckExactLineIter a γ x₀) atTop (nhds 0) from
    ⟨hgen, fun {γ} hγ ↦ hgen (a := 2) (by norm_num) (lt_of_eq_of_lt (by norm_num) hγ) _⟩
  intro a ha γ hγ x₀; have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  have hγ' : (1 / (2 * min 1 a)) * ‖beckMat a‖ /
      (Matrix.toEuclideanLin (beckMat a)).singularValues (2 - 1) ^ 2 < γ := by
    rw [l2_opNorm_beckMat ha, singularValues_one_beckMat ha]
    rwa [show (1 / (2 * min 1 a)) * max 1 a / min 1 a ^ 2 = max 1 a / (2 * min 1 a ^ 3) by
      field_simp [hmin_pos.ne']]
  rw [beckExactLineIter_eq_stabGradIter]
  simpa only [exactSol_beckMat_zero] using tendsto_stabGradIter_variable_exactSol_of_abs_le
    (isUnit_beckMat ha) 0 (fun _ ↦ (beckExactStepsize_bounds ha).2 _) hγ' x₀
/-- Convergence to $0$ of `stabGradIter` on `beckMat a` ($a > 0$) for stepsizes in $[0, s]$,
including $a = 1 / 100, s = 2, x_0 = (1 / 100, 1)^T$ for $\gamma > 20000$. -/
theorem tendsto_stabGradIter_beckMat_of_mem_Icc :
    (∀ {a s : ℝ}, 0 < a → ∀ {α : ℕ → ℝ}, (∀ k, α k ∈ Set.Icc 0 s) →
      ∀ {γ : ℝ}, s * max 1 a / min 1 a ^ 2 < γ → ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (stabGradIter (beckMat a) 0 α γ x₀) atTop (nhds 0)) ∧
    (∀ {α : ℕ → ℝ}, (∀ k, α k ∈ Set.Icc 0 2) → ∀ {γ : ℝ}, 20000 < γ →
      Tendsto (stabGradIter (beckMat (1 / 100)) 0 α γ (WithLp.toLp 2 ![1 / 100, 1]))
        atTop (nhds 0)) := by
  suffices hgen : ∀ {a s : ℝ}, 0 < a → ∀ {α : ℕ → ℝ}, (∀ k, α k ∈ Set.Icc 0 s) →
      ∀ {γ : ℝ}, s * max 1 a / min 1 a ^ 2 < γ → ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (stabGradIter (beckMat a) 0 α γ x₀) atTop (nhds 0) from
    ⟨hgen, fun {α} hα {γ} hγ ↦ hgen (a := 1 / 100) (s := 2) (by norm_num) hα
      (lt_of_eq_of_lt (by norm_num) hγ) _⟩
  intro a s ha α hα γ hγ x₀
  have hγ' : s * ‖beckMat a‖ /
      (Matrix.toEuclideanLin (beckMat a)).singularValues (2 - 1) ^ 2 < γ := by
    rwa [l2_opNorm_beckMat ha, singularValues_one_beckMat ha]
  simpa only [exactSol_beckMat_zero] using tendsto_stabGradIter_variable_exactSol_of_abs_le
    (isUnit_beckMat ha) 0 (fun k ↦ by rw [abs_of_nonneg (hα k).1]; exact (hα k).2) hγ' x₀

private lemma beckQuad_sub_smul_gradient (a t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    beckQuad a (x - t • gradient (beckQuad a) x) =
      beckQuad a x - 4 * t * (x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2) +
        4 * t ^ 2 * (x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2) := by
  rw [gradient_beckQuad, beckQuad_eq_add_sq, beckQuad_eq_add_sq, beckMat_def]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma norm_gradient_beckQuad_sq (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (beckQuad a) x‖ ^ 2 = 4 * (x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2) := by
  rw [gradient_beckQuad, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
    (beckExactStepsize_coord a x).1]; ring

/-- Existence of a finite backtracking exponent satisfying the Armijo sufficient-decrease
condition for `beckQuad a` ($a > 0$, $s > 0$, $c < 1$, $0 < \beta < 1$). -/
theorem exists_backtrack_exponent {a s c β : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : c < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ m : ℕ, beckQuad a (x - (s * β ^ m) • gradient (beckQuad a) x) ≤
      beckQuad a x - c * (s * β ^ m) * ‖gradient (beckQuad a) x‖ ^ 2 := by
  have hmax_pos : 0 < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  have hlim : Tendsto (fun m : ℕ ↦ s * β ^ m) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul s
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hc) hmax_pos))).exists
  refine ⟨m, ?_⟩
  set t : ℝ := s * β ^ m
  set N : ℝ := x.ofLp 0 ^ 2 + a ^ 2 * x.ofLp 1 ^ 2
  set D : ℝ := x.ofLp 0 ^ 2 + a ^ 3 * x.ofLp 1 ^ 2
  have ht : 0 < t := mul_pos hs (pow_pos hβ0 m)
  have hN : 0 ≤ N := by positivity
  have hD_le : D ≤ max 1 a * N := by
    nlinarith [le_max_left 1 a, le_max_right 1 a, sq_nonneg (x.ofLp 0),
      mul_nonneg (sq_nonneg a) (sq_nonneg (x.ofLp 1))]
  have htmax : t * max 1 a ≤ 1 - c := (le_div_iff₀ hmax_pos).mp hm.le
  have hquad : t * D ≤ (1 - c) * N :=
    (mul_le_mul_of_nonneg_left hD_le ht.le).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htmax hN
  rw [beckQuad_sub_smul_gradient, norm_gradient_beckQuad_sq]
  nlinarith

/-- Armijo backtracking stepsize $s \beta^m$ for the smallest $m \in \mathbb{N}$ satisfying
sufficient decrease along $-\nabla(\mathrm{beckQuad}\, a)(x)$, defaulting to $0$ outside the valid
parameter regime ($a > 0$, $s > 0$, $c < 1$, $0 < \beta < 1$). -/
noncomputable def beckBacktrackStepsize (a s c β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if h : 0 < a ∧ 0 < s ∧ c < 1 ∧ 0 < β ∧ β < 1 then
    s * β ^ Nat.find (exists_backtrack_exponent h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x)
  else 0

/-- Under valid backtracking parameters, `beckBacktrackStepsize a s c β x` lies in $(0, s]$. -/
theorem beckBacktrackStepsize_mem_Ioc {a s c β : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : c < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    beckBacktrackStepsize a s c β x ∈ Set.Ioc 0 s := by
  unfold beckBacktrackStepsize
  split_ifs with h
  · exact ⟨mul_pos hs (pow_pos hβ0 _),
      mul_le_of_le_one_right hs.le (pow_le_one₀ hβ0.le hβ1.le)⟩
  · exact absurd ⟨ha, hs, hc, hβ0, hβ1⟩ h

/-- `beckBacktrackStepsize a s c β x` satisfies the Armijo sufficient-decrease inequality. -/
theorem beckBacktrackStepsize_armijo {a s c β : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : c < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    beckQuad a (x - beckBacktrackStepsize a s c β x • gradient (beckQuad a) x) ≤
      beckQuad a x - c * beckBacktrackStepsize a s c β x * ‖gradient (beckQuad a) x‖ ^ 2 := by
  unfold beckBacktrackStepsize
  split_ifs with h
  · exact Nat.find_spec (exists_backtrack_exponent h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x)
  · exact absurd ⟨ha, hs, hc, hβ0, hβ1⟩ h

/-- Minimality of the Armijo backtracking exponent: `beckBacktrackStepsize a s c β x = s * β ^ m`
for an exponent $m$ such that every strictly smaller exponent $k < m$ violates the Armijo
condition. -/
theorem beckBacktrackStepsize_minimality {a s c β : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : c < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ m : ℕ, beckBacktrackStepsize a s c β x = s * β ^ m ∧
      ∀ k < m, beckQuad a x - c * (s * β ^ k) * ‖gradient (beckQuad a) x‖ ^ 2 <
        beckQuad a (x - (s * β ^ k) • gradient (beckQuad a) x) := by
  unfold beckBacktrackStepsize
  split_ifs with h
  · refine ⟨_, rfl, fun k hk ↦ lt_of_not_ge (Nat.find_min
      (exists_backtrack_exponent h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x) hk)⟩
  · exact absurd ⟨ha, hs, hc, hβ0, hβ1⟩ h

/-- Armijo backtracking stabilized gradient sequence on `beckMat a` with $b = 0$. -/
noncomputable def beckBacktrackIter (a s c β γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x₀
  | k + 1 => stabGradStep (beckMat a) 0
      (beckBacktrackStepsize a s c β (beckBacktrackIter a s c β γ x₀ k)) γ
      (beckBacktrackIter a s c β γ x₀ k)

theorem beckBacktrackIter_eq_stabGradIter (a s c β γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    beckBacktrackIter a s c β γ x₀ = stabGradIter (beckMat a) 0
      (fun k ↦ beckBacktrackStepsize a s c β (beckBacktrackIter a s c β γ x₀ k)) γ x₀ := by
  funext k; induction k with
  | zero => simp [beckBacktrackIter]
  | succ k ih => simp only [beckBacktrackIter, stabGradIter_succ]; rw [← ih]

/-- Convergence of `beckBacktrackIter` to $0$ under valid Armijo backtracking parameters, including
$a = 1 / 100, s = 2, c = 1 / 4, \beta = 1 / 2, x_0 = (1 / 100, 1)^T$ for $\gamma > 20000$. -/
theorem tendsto_beckBacktrackIter_zero :
    (∀ {a s c β : ℝ}, 0 < a → 0 < s → c < 1 → 0 < β → β < 1 →
      ∀ {γ : ℝ}, s * max 1 a / min 1 a ^ 2 < γ → ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (beckBacktrackIter a s c β γ x₀) atTop (nhds 0)) ∧
    (∀ {γ : ℝ}, 20000 < γ →
      Tendsto (beckBacktrackIter (1 / 100) 2 (1 / 4) (1 / 2) γ (WithLp.toLp 2 ![1 / 100, 1]))
        atTop (nhds 0)) := by
  suffices hgen : ∀ {a s c β : ℝ}, 0 < a → 0 < s → c < 1 → 0 < β → β < 1 →
      ∀ {γ : ℝ}, s * max 1 a / min 1 a ^ 2 < γ → ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (beckBacktrackIter a s c β γ x₀) atTop (nhds 0) from
    ⟨hgen, fun {γ} hγ ↦ hgen (a := 1 / 100) (s := 2) (c := 1 / 4) (β := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_eq_of_lt (by norm_num) hγ) _⟩
  intro a s c β ha hs hc hβ0 hβ1 γ hγ x₀
  rw [beckBacktrackIter_eq_stabGradIter]
  exact tendsto_stabGradIter_beckMat_of_mem_Icc.1 ha (fun k ↦
    have hmem := beckBacktrackStepsize_mem_Ioc ha hs hc hβ0 hβ1
      (beckBacktrackIter a s c β γ x₀ k)
    ⟨hmem.1.le, hmem.2⟩) hγ x₀

end Papers.arxiv_2506_00702
