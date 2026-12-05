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

public import Papers.arxiv_2506_00702.StabilizedGradient

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Convergence Analysis of the Stabilized Gradient Method

This module formalizes Section 3 of Ibrahima Dione, *Stabilization of the
Gradient Method for Solving Linear Algebraic Systems — A Method Related to the Normal Equation*
(`arXiv:2506.00702v1`), under standard Lean axioms on canonical finite-dimensional Euclidean
carriers (`EuclideanSpace ℝ (Fin n)` and `Matrix (Fin m) (Fin n) ℝ`).

## Main declarations

- **Rectangular preconditioner & orthogonal conditioning**:
  `Papers.arxiv_2506_00702.stabPrecondRect`, `Papers.arxiv_2506_00702.isSymm_stabPrecondRect`,
  `Papers.arxiv_2506_00702.posDef_stabPrecondRect`,
  `Papers.arxiv_2506_00702.isUnit_stabPrecondRect`,
  `Papers.arxiv_2506_00702.l2_opNorm_of_mem_orthogonalGroup`,
  `Papers.arxiv_2506_00702.l2_opNorm_inv_of_mem_orthogonalGroup`,
  `Papers.arxiv_2506_00702.l2CondNumber_of_mem_orthogonalGroup`.
- **Inverse preconditioner norm, full-column-rank repair & general-rank spectrum**:
  `Papers.arxiv_2506_00702.col_le_row_of_rank_eq`,
  `Papers.arxiv_2506_00702.sub_one_lt_min_of_rank_eq`,
  `Papers.arxiv_2506_00702.sub_one_lt_min_self`,
  `Papers.arxiv_2506_00702.rank_sub_one_lt_min`,
  `Papers.arxiv_2506_00702.fullSVD_singularValues_last_pos_of_rank_eq`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecondRect_eq_of_rank_eq`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecondRect_le_of_rank_eq`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecond_eq_fullSVD`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecond_le_fullSVD`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecond_eq_singularValues`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecondRect_strictAnti_of_rank_eq`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecond_strictAnti`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecondRect_eq_one_of_rank_lt`,
  `Papers.arxiv_2506_00702.norm_inv_stabPrecondRect_on_range_transpose_le`,
  `Papers.arxiv_2506_00702.lemma1_rank_lt_col_counterexample`.
- **Consistency, error recurrence & one-step contraction**:
  `Papers.arxiv_2506_00702.smul_normalEq_of_toEuclideanLin_eq`,
  `Papers.arxiv_2506_00702.smul_normalEq_exactSol`,
  `Papers.arxiv_2506_00702.toEuclideanLin_stabPrecond_exactSol`,
  `Papers.arxiv_2506_00702.toEuclideanLin_stabPrecond_stabGradIter_sub_exactSol`,
  `Papers.arxiv_2506_00702.stabGradIter_succ_sub_exactSol`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_succ_sub_le_of_toEuclideanLin_eq`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_succ_sub_exactSol_le`.
- **Multi-step bounds, global stabilization & direct-method limit**:
  `Papers.arxiv_2506_00702.norm_stabGradIter_sub_exactSol_le_pow_prod`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_sub_exactSol_le_fullSVD`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_sub_exactSol_le`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_const_sub_exactSol_le_fullSVD`,
  `Papers.arxiv_2506_00702.norm_stabGradIter_const_sub_exactSol_le`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_const_exactSol_of_lt_one`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_const_exactSol_of_gt_threshold`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_variable_exactSol_of_abs_le`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_gamma_atTop_exactSol`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`), lines 243–334:
- Section 3, Lemma 1 (`\label{Lem1}`, `\eqref{Lim1}`, `\eqref{Est12}`,
  lines 245–273): `stabPrecondRect`, `l2CondNumber_of_mem_orthogonalGroup`, `col_le_row_of_rank_eq`,
  `sub_one_lt_min_of_rank_eq`, `sub_one_lt_min_self`, `rank_sub_one_lt_min`,
  `fullSVD_singularValues_last_pos_of_rank_eq`, `norm_inv_stabPrecondRect_eq_of_rank_eq`,
  `norm_inv_stabPrecondRect_le_of_rank_eq`, `norm_inv_stabPrecond_eq_fullSVD`,
  `norm_inv_stabPrecond_le_fullSVD`, `norm_inv_stabPrecond_eq_singularValues`,
  `norm_inv_stabPrecondRect_eq_one_of_rank_lt`, `norm_inv_stabPrecondRect_on_range_transpose_le`,
  `lemma1_rank_lt_col_counterexample`.
- Section 3, Theorem 1 (`\label{CorMSN1}`, `\eqref{Reslt1}`, `\eqref{Eq2Bis1}`, `\eqref{Eq2Bis2}`,
  `\eqref{EqP2}`, lines 276–305): `smul_normalEq_of_toEuclideanLin_eq`, `smul_normalEq_exactSol`,
  `toEuclideanLin_stabPrecond_exactSol`, `toEuclideanLin_stabPrecond_stabGradIter_sub_exactSol`,
  `stabGradIter_succ_sub_exactSol`, `norm_stabGradIter_succ_sub_le_of_toEuclideanLin_eq`,
  `norm_stabGradIter_succ_sub_exactSol_le`.
- Section 3, Corollary 1 (`\label{CorMSN12}`, `\eqref{Reslt1Fin2}`, `\eqref{Reslt1FinBis1}`,
  lines 308–324) and Remark 3 (`\eqref{Rm31}`, lines 326–334):
  `norm_inv_stabPrecondRect_strictAnti_of_rank_eq`, `norm_inv_stabPrecond_strictAnti`,
  `norm_stabGradIter_sub_exactSol_le_pow_prod`, `norm_stabGradIter_sub_exactSol_le_fullSVD`,
  `norm_stabGradIter_sub_exactSol_le`, `norm_stabGradIter_const_sub_exactSol_le_fullSVD`,
  `norm_stabGradIter_const_sub_exactSol_le`, `tendsto_stabGradIter_const_exactSol_of_lt_one`,
  `tendsto_stabGradIter_const_exactSol_of_gt_threshold`,
  `tendsto_stabGradIter_variable_exactSol_of_abs_le`, `tendsto_stabGradIter_gamma_atTop_exactSol`.

## Formalization notes

In Section 3 (`arXiv:2506.00702v1`, lines 245–273), Lemma 1 considers
$\mathbf{A} \in \mathbb{R}^{m \times n}$ of $\mathrm{rank}(\mathbf{A}) = r \le \min(m, n)$ with SVD
$\mathbf{A} = \mathbf{U}\mathbf{\Sigma}\mathbf{V}^t$ ($\sigma_1 \ge \cdots \ge \sigma_r > 0$), and
states in `\eqref{Lim1}` that $\|(\mathbf{I} + \gamma \mathbf{A}^t \mathbf{A})^{-1}\| \le
\kappa(\mathbf{V}) / (1 + \gamma \sigma_r^2)$ for all $\gamma > 0$. Line 272 writes
$(\mathbf{I} + \gamma \mathbf{\Sigma}^t \mathbf{\Sigma})^{-1}$ on $\mathbb{R}^n$ as
$\mathrm{diag}((1 + \gamma \sigma_1^2)^{-1}, \dots, (1 + \gamma \sigma_r^2)^{-1})$, omitting the
$n - r$ unit diagonal entries $(1 + \gamma \cdot 0)^{-1} = 1$ present whenever $r < n$ (either when
$r < \min(m, n)$ or when $m < n$). Whenever $r < n$ and $n \ge 1$,
$(\mathbf{I} + \gamma \mathbf{A}^t \mathbf{A})^{-1}$ fixes $\ker(\mathbf{A}) \neq \{0\}$, so
$\|(\mathbf{I} + \gamma \mathbf{A}^t \mathbf{A})^{-1}\| = 1$
(`norm_inv_stabPrecondRect_eq_one_of_rank_lt`), whereas $\kappa(\mathbf{V}) = 1$
(`l2CondNumber_of_mem_orthogonalGroup`); for $r \ge 1$ this exceeds
$\kappa(\mathbf{V}) / (1 + \gamma \sigma_r^2)$, as witnessed for both square rank-deficient and
wide full-row-rank matrices in `lemma1_rank_lt_col_counterexample`. Under full column rank $r = n$
(including every nonsingular square matrix in Theorem 1 and Corollary 1), both
$\|(\mathbf{I} + \gamma \mathbf{A}^t \mathbf{A})^{-1}\| = 1 / (1 + \gamma \sigma_n^2)$
(`norm_inv_stabPrecondRect_eq_of_rank_eq`) and `\eqref{Lim1}`
(`norm_inv_stabPrecondRect_le_of_rank_eq`) hold unconditionally; for arbitrary $1 \le r \le
\min(m, n)$, the bound holds on $\mathrm{range}(\mathbf{A}^t)$
(`norm_inv_stabPrecondRect_on_range_transpose_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2506_00702

/-! ### 1. Rectangular Stabilization Preconditioner and Orthogonal Conditioning -/

/-- Rectangular stabilization preconditioner $M_\gamma = I + \gamma A^T A$ on $\mathbb{R}^n$. -/
def stabPrecondRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + γ • (Aᵀ * A)

/-- Definitional expansion of `stabPrecondRect`. -/
theorem stabPrecondRect_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    stabPrecondRect A γ = 1 + γ • (Aᵀ * A) := by rfl

/-- At $\gamma = 0$, `stabPrecondRect A 0 = 1`. -/
@[simp, grind =] theorem stabPrecondRect_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    stabPrecondRect A 0 = 1 := by simp [stabPrecondRect_def]

/-- For square $A \in \mathbb{R}^{n \times n}$, `stabPrecondRect A γ = stabPrecond A γ`. -/
@[simp, grind =] theorem stabPrecondRect_square {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    stabPrecondRect A γ = stabPrecond A γ := by rw [stabPrecondRect_def, stabPrecond_def]

/-- Symmetry of `stabPrecondRect A γ` for all $A \in \mathbb{R}^{m \times n}$ and $\gamma$. -/
theorem isSymm_stabPrecondRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    (stabPrecondRect A γ).IsSymm := by
  rw [Matrix.IsSymm, stabPrecondRect_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive definiteness of `stabPrecondRect A γ` for all $A$ and $\gamma > 0$. -/
theorem posDef_stabPrecondRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecondRect A γ).PosDef := by
  rw [stabPrecondRect_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self A).smul hγ.le)

/-- Invertibility of `stabPrecondRect A γ` for all $A$ and $\gamma > 0$. -/
theorem isUnit_stabPrecondRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (stabPrecondRect A γ) := (posDef_stabPrecondRect A hγ).isUnit

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : V ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV

private lemma transpose_mem_orthogonalGroup {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr <| by
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV

/-- Every real orthogonal matrix $V \in O(n)$ ($n \ge 1$) satisfies $\|V\|_2 = 1$. -/
theorem l2_opNorm_of_mem_orthogonalGroup {n : ℕ} [NeZero n] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖V‖ = 1 := by
  have hmul := CStarRing.norm_coe_unitary_mul ⟨V, mem_unitaryGroup_of_mem_orthogonalGroup hV⟩ 1
  have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  simpa only [Matrix.mul_one, hone] using hmul

/-- Every real orthogonal matrix $V \in O(n)$ ($n \ge 1$) satisfies $\|V^{-1}\|_2 = 1$. -/
theorem l2_opNorm_inv_of_mem_orthogonalGroup {n : ℕ} [NeZero n] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖V⁻¹‖ = 1 := by
  rw [Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV)]
  exact l2_opNorm_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)

/-- Every real orthogonal matrix $V \in O(n)$ ($n \ge 1$) has condition number $\kappa_2(V) = 1$. -/
theorem l2CondNumber_of_mem_orthogonalGroup {n : ℕ} [NeZero n] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) : V.l2CondNumber = 1 := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_of_mem_orthogonalGroup hV,
    l2_opNorm_inv_of_mem_orthogonalGroup hV, mul_one]

/-! ### 2. Inverse Preconditioner Norm, Full-Column-Rank Bound, and General-Rank Spectrum -/

private def fullSVDColGramDiag {m n : ℕ} (D : Matrix.FullSVD m n) (i : Fin n) : ℝ :=
  if hi : i.1 < m then D.s ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2 else 0

private lemma fullSVDColGramDiag_nonneg {m n : ℕ} (D : Matrix.FullSVD m n) (i : Fin n) :
    0 ≤ fullSVDColGramDiag D i := by
  by_cases hi : i.1 < m <;> simp [fullSVDColGramDiag, hi, sq_nonneg]

private lemma fullSVD_transpose_sigmaMatrix_mul_self {m n : ℕ} (D : Matrix.FullSVD m n) :
    D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal (fullSVDColGramDiag D) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [ite_true, fullSVDColGramDiag]; split_ifs with hi
    · refine (Finset.sum_eq_single ⟨i.1, hi⟩ (fun a _ ha ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans
          (by simp [Matrix.FullSVD.sigmaMatrix_apply, sq])
      simp [Matrix.FullSVD.sigmaMatrix_apply, show a.1 ≠ i.1 from fun h ↦ ha (Fin.ext h)]
    · exact Finset.sum_eq_zero fun a _ ↦ by
        simp [Matrix.FullSVD.sigmaMatrix_apply, show a.1 ≠ i.1 from fun h ↦ hi (h ▸ a.2)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hai : a.1 = i.1
    · simp [Matrix.FullSVD.sigmaMatrix_apply,
        show a.1 ≠ j.1 from fun h ↦ hij (Fin.ext (hai.symm.trans h))]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, hai]

private lemma inv_stabPrecondRect_eq_orthogonal_diagonal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecondRect A γ)⁻¹ =
      D.V * Matrix.diagonal (fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) * D.Vᵀ := by
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hSVD.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hSVD.2.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hSVD.2.1
  have hU : D.Uᵀ * (D.U * (D.sigmaMatrix * D.Vᵀ)) = D.sigmaMatrix * D.Vᵀ := by
    rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hAtA : Aᵀ * A = D.V * Matrix.diagonal (fullSVDColGramDiag D) * D.Vᵀ := by
    rw [hSVD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, hU, ← Matrix.mul_assoc D.sigmaMatrixᵀ D.sigmaMatrix,
      fullSVD_transpose_sigmaMatrix_mul_self]
  have hd_smul : γ • Matrix.diagonal (fullSVDColGramDiag D) =
      Matrix.diagonal (fun i ↦ γ * fullSVDColGramDiag D i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hM : stabPrecondRect A γ =
      D.V * Matrix.diagonal (fun i : Fin n ↦ 1 + γ * fullSVDColGramDiag D i) * D.Vᵀ := by
    rw [stabPrecondRect_def, hAtA, ← Matrix.smul_mul, ← Matrix.mul_smul, hd_smul]
    conv_lhs => rw [show (1 : Matrix (Fin n) (Fin n) ℝ) =
      D.V * Matrix.diagonal (fun _ ↦ 1) * D.Vᵀ by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  rw [hM]; refine Matrix.inv_eq_right_inv ?_
  have hd : Matrix.diagonal (fun i : Fin n ↦ 1 + γ * fullSVDColGramDiag D i) *
      Matrix.diagonal (fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i : Fin n ↦
        (1 + γ * fullSVDColGramDiag D i) * (1 + γ * fullSVDColGramDiag D i)⁻¹) = 1 from funext
      fun i ↦ mul_inv_cancel₀ (by linarith [mul_nonneg hγ.le (fullSVDColGramDiag_nonneg D i)])]
    exact Matrix.diagonal_one
  have hVmid : D.Vᵀ * (D.V *
      (Matrix.diagonal (fun i ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) * D.Vᵀ)) =
      Matrix.diagonal (fun i ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) * D.Vᵀ := by
    rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hVmid, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    hd, Matrix.one_mul, hVVt]

private lemma norm_inv_stabPrecondRect_eq_pi_norm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecondRect A γ)⁻¹‖ = ‖fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹‖ := by
  have hV := mem_unitaryGroup_of_mem_orthogonalGroup hSVD.2.1
  have hVt := mem_unitaryGroup_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hSVD.2.1)
  rw [inv_stabPrecondRect_eq_orthogonal_diagonal hSVD hγ]
  change ‖((⟨D.V, hV⟩ : unitary (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) *
    ((⟨D.Vᵀ, hVt⟩ : unitary (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- Full column rank $\mathrm{rank}(A) = n$ of $A \in \mathbb{R}^{m \times n}$ implies $n \le m$. -/
theorem col_le_row_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hrank : A.rank = n) :
    n ≤ m := by simpa only [Fintype.card_fin, hrank] using A.rank_le_card_height

/-- Index bound $n - 1 < \min(m, n)$ when $A \in \mathbb{R}^{m \times n}$ has full column rank
$\mathrm{rank}(A) = n$ ($n \ge 1$). -/
theorem sub_one_lt_min_of_rank_eq {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hrank : A.rank = n) : n - 1 < min m n := by
  have := col_le_row_of_rank_eq hrank; have := NeZero.pos n; omega

/-- Index bound $n - 1 < \min(n, n)$ for $n \ge 1$. -/
theorem sub_one_lt_min_self (n : ℕ) [NeZero n] : n - 1 < min n n := by
  simp [Nat.sub_lt (NeZero.pos n) zero_lt_one]

/-- Index bound $\mathrm{rank}(A) - 1 < \min(m, n)$ when $\mathrm{rank}(A) \ge 1$. -/
theorem rank_sub_one_lt_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hr : 1 ≤ A.rank) :
    A.rank - 1 < min m n := by
  have := A.rank_le_card_height; have := A.rank_le_card_width
  simp only [Fintype.card_fin] at *; omega

/-- Positivity of the $n$-th singular value in any full SVD when $\mathrm{rank}(A) = n$. -/
theorem fullSVD_singularValues_last_pos_of_rank_eq {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A)
    (hrank : A.rank = n) :
    0 < D.s ⟨n - 1, sub_one_lt_min_of_rank_eq hrank⟩ := by
  rw [← Matrix.FullSVD.toThin_s, hSVD.toOrderedThinSVD.singularValues_pos_iff_lt_rank, hrank]
  exact Nat.sub_lt (NeZero.pos n) zero_lt_one

/-- Exact spectral norm $\|(I + \gamma A^T A)^{-1}\|_2 = 1 / (1 + \gamma \sigma_n^2)$ under full
column rank $\mathrm{rank}(A) = n$ ($n \ge 1$) and $\gamma > 0$. -/
theorem norm_inv_stabPrecondRect_eq_of_rank_eq {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A)
    (hrank : A.rank = n) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecondRect A γ)⁻¹‖ =
      1 / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_of_rank_eq hrank⟩ ^ 2) := by
  have hnm : n ≤ m := col_le_row_of_rank_eq hrank
  let idx : Fin (min m n) := ⟨n - 1, sub_one_lt_min_of_rank_eq hrank⟩
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hden_pos : 0 < 1 + γ * D.s idx ^ 2 := by positivity
  rw [norm_inv_stabPrecondRect_eq_pi_norm hSVD hγ, one_div]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hden_pos.le)).mpr fun i ↦ ?_) ?_
  · have him : i.1 < m := lt_of_lt_of_le i.2 hnm
    have hsq_le : D.s idx ^ 2 ≤ fullSVDColGramDiag D i := by
      simp only [fullSVDColGramDiag, him, dite_true]
      exact pow_le_pow_left₀ (hSVD.2.2.1 idx)
        (hSVD.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))) 2
    have hpos_i : 0 < 1 + γ * fullSVDColGramDiag D i := by
      linarith [mul_nonneg hγ.le (fullSVDColGramDiag_nonneg D i)]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_i)]
    exact inv_anti₀ hden_pos (by linarith [mul_le_mul_of_nonneg_left hsq_le hγ.le])
  · have hd_last : fullSVDColGramDiag D i_last = D.s idx ^ 2 := by
      simp [fullSVDColGramDiag, i_last, idx, lt_of_lt_of_le i_last.2 hnm]
    have hle := norm_le_pi_norm (fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) i_last
    rwa [hd_last, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)] at hle

/-- Condition-number bound $\|(I + \gamma A^T A)^{-1}\|_2 \le \kappa_2(V) / (1 + \gamma \sigma_n^2)$
under full column rank $\mathrm{rank}(A) = n$ ($n \ge 1$) and $\gamma > 0$. -/
theorem norm_inv_stabPrecondRect_le_of_rank_eq {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A)
    (hrank : A.rank = n) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecondRect A γ)⁻¹‖ ≤
      D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_of_rank_eq hrank⟩ ^ 2) := by
  rw [norm_inv_stabPrecondRect_eq_of_rank_eq hSVD hrank hγ,
    l2CondNumber_of_mem_orthogonalGroup hSVD.2.1]

/-- Full-SVD spectral norm identity for $(I + \gamma A^T A)^{-1}$ of nonsingular square $A$. -/
theorem norm_inv_stabPrecond_eq_fullSVD {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecond A γ)⁻¹‖ = 1 / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2) := by
  rw [← stabPrecondRect_square]; exact norm_inv_stabPrecondRect_eq_of_rank_eq hSVD
    (by simpa only [Fintype.card_fin] using A.rank_of_isUnit hA) hγ

/-- Full-SVD condition-number bound on $\|(I + \gamma A^T A)^{-1}\|_2$ for nonsingular $A$. -/
theorem norm_inv_stabPrecond_le_fullSVD {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecond A γ)⁻¹‖ ≤
      D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2) := by
  rw [← stabPrecondRect_square]; exact norm_inv_stabPrecondRect_le_of_rank_eq hSVD
    (by simpa only [Fintype.card_fin] using A.rank_of_isUnit hA) hγ

/-- Intrinsic singular-value formula for $\|(I + \gamma A^T A)^{-1}\|_2$ of nonsingular $A$. -/
theorem norm_inv_stabPrecond_eq_singularValues {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecond A γ)⁻¹‖ =
      1 / (1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2) := by
  have hSVD := Matrix.isFullSVD_canonicalFullSVD A
  rw [norm_inv_stabPrecond_eq_fullSVD hA hSVD hγ, hSVD.singularValues_eq]

/-- Strict monotonicity of $\|(I + \gamma A^T A)^{-1}\|_2$ in $\gamma > 0$ under full column
rank $\mathrm{rank}(A) = n$ ($n \ge 1$). -/
theorem norm_inv_stabPrecondRect_strictAnti_of_rank_eq {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hrank : A.rank = n) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    ‖(stabPrecondRect A γ₂)⁻¹‖ < ‖(stabPrecondRect A γ₁)⁻¹‖ := by
  have hSVD := Matrix.isFullSVD_canonicalFullSVD A
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  have hσ2 : 0 < (Matrix.canonicalFullSVD A).s ⟨n - 1, sub_one_lt_min_of_rank_eq hrank⟩ ^ 2 :=
    sq_pos_of_pos (fullSVD_singularValues_last_pos_of_rank_eq hSVD hrank)
  rw [norm_inv_stabPrecondRect_eq_of_rank_eq hSVD hrank hγ₂,
    norm_inv_stabPrecondRect_eq_of_rank_eq hSVD hrank hγ₁, one_div, one_div]
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- Strict monotonicity of $\|(I + \gamma A^T A)^{-1}\|_2$ in $\gamma > 0$ for nonsingular
square $A \in \mathbb{R}^{n \times n}$ ($n \ge 1$). -/
theorem norm_inv_stabPrecond_strictAnti {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    ‖(stabPrecond A γ₂)⁻¹‖ < ‖(stabPrecond A γ₁)⁻¹‖ := by
  rw [← stabPrecondRect_square, ← stabPrecondRect_square]
  exact norm_inv_stabPrecondRect_strictAnti_of_rank_eq
    (by simpa only [Fintype.card_fin] using A.rank_of_isUnit hA) hγ₁ hγ

/-- Whenever $\mathrm{rank}(A) < n$ ($n \ge 1$) and $\gamma > 0$,
$\|(I + \gamma A^T A)^{-1}\|_2 = 1$. -/
theorem norm_inv_stabPrecondRect_eq_one_of_rank_lt {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hrank : A.rank < n) {γ : ℝ} (hγ : 0 < γ) :
    ‖(stabPrecondRect A γ)⁻¹‖ = 1 := by
  let D := Matrix.canonicalFullSVD A
  have hSVD : D.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  rw [norm_inv_stabPrecondRect_eq_pi_norm hSVD hγ]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · have hge : 1 ≤ 1 + γ * fullSVDColGramDiag D i := by
      linarith [mul_nonneg hγ.le (fullSVDColGramDiag_nonneg D i)]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hge))]
    exact inv_le_one_of_one_le₀ hge
  · let i_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hd0 : fullSVDColGramDiag D i_last = 0 := by
      unfold fullSVDColGramDiag; split_ifs with hm
      · let idx : Fin (min m n) := ⟨n - 1, Nat.lt_min.2 ⟨hm, i_last.2⟩⟩
        have hnot_pos : ¬ 0 < D.s idx := by
          rw [← Matrix.FullSVD.toThin_s, hSVD.toOrderedThinSVD.singularValues_pos_iff_lt_rank]
          have := NeZero.pos n; change ¬ n - 1 < A.rank; omega
        exact pow_eq_zero_iff two_ne_zero |>.mpr (le_antisymm (not_lt.mp hnot_pos) (hSVD.2.2.1 idx))
      · rfl
    simpa only [hd0, mul_zero, add_zero, inv_one, norm_one] using
      norm_le_pi_norm (fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹) i_last

private lemma toEuclideanLin_mul_apply {k m n : ℕ} (M : Matrix (Fin k) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← toEuclideanLin_mul_apply, hQtQ]
  congr 1; apply WithLp.ofLp_injective 2; simp

/-- On $\mathrm{range}(A^T)$, $(I + \gamma A^T A)^{-1}$ contracts by $\kappa_2(V) / (1 + \gamma
\sigma_r^2)$ for every $A \in \mathbb{R}^{m \times n}$ of rank $r \ge 1$ and $\gamma > 0$. -/
theorem norm_inv_stabPrecondRect_on_range_transpose_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : 1 ≤ A.rank) {D : Matrix.FullSVD m n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    ‖(stabPrecondRect A γ)⁻¹.toEuclideanLin x‖ ≤ (D.V.l2CondNumber /
      (1 + γ * D.s ⟨A.rank - 1, rank_sub_one_lt_min A hr⟩ ^ 2)) * ‖x‖ := by
  have hrm : A.rank ≤ m := by simpa only [Fintype.card_fin] using A.rank_le_card_height
  have hrn : A.rank ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_width
  have hn_ne : NeZero n := ⟨by omega⟩
  obtain ⟨y, rfl⟩ := hx
  let idx_r : Fin (min m n) := ⟨A.rank - 1, rank_sub_one_lt_min A hr⟩
  set c : ℝ := 1 / (1 + γ * D.s idx_r ^ 2)
  have hc_pos : 0 < c := by positivity
  let z : EuclideanSpace ℝ (Fin n) := D.Vᵀ.toEuclideanLin (Aᵀ.toEuclideanLin y)
  have hz_norm : ‖z‖ = ‖Aᵀ.toEuclideanLin y‖ :=
    norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hSVD.2.1) _
  have hz_zero : ∀ i : Fin n, A.rank ≤ i.1 → z.ofLp i = 0 := fun i hi ↦ by
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hSVD.2.1
    have hVtAt : D.Vᵀ * Aᵀ = D.sigmaMatrixᵀ * D.Uᵀ := by
      rw [hSVD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc D.Vᵀ D.V, hVtV, Matrix.one_mul]
    rw [show z = (D.Vᵀ * Aᵀ).toEuclideanLin y from (toEuclideanLin_mul_apply _ _ _).symm, hVtAt]
    change ((D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ y.ofLp) i = 0
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]; split_ifs with hai
    · let idx_i : Fin (min m n) := ⟨a.1, Nat.lt_min.2 ⟨a.2, hai ▸ i.2⟩⟩
      have hnot : ¬ 0 < D.s idx_i := by
        rw [← Matrix.FullSVD.toThin_s, hSVD.toOrderedThinSVD.singularValues_pos_iff_lt_rank]
        change ¬ a.1 < A.rank; omega
      rw [show D.s idx_i = 0 from le_antisymm (not_lt.mp hnot) (hSVD.2.2.1 idx_i), zero_mul]
    · exact zero_mul _
  have hact : ‖(stabPrecondRect A γ)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin y)‖ =
      ‖(Matrix.diagonal fun i : Fin n ↦ (1 + γ * fullSVDColGramDiag D i)⁻¹).toEuclideanLin z‖ := by
    rw [inv_stabPrecondRect_eq_orthogonal_diagonal hSVD hγ, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    exact norm_toEuclideanLin_of_mem_orthogonalGroup hSVD.2.1 _
  rw [l2CondNumber_of_mem_orthogonalGroup hSVD.2.1, show 1 / (1 + γ * D.s idx_r ^ 2) = c from rfl,
    hact, ← hz_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_pos.le (norm_nonneg z))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  by_cases hir : i.1 < A.rank
  · have him : i.1 < m := lt_of_lt_of_le hir hrm
    have hsq_le : D.s idx_r ^ 2 ≤ fullSVDColGramDiag D i := by
      simp only [fullSVDColGramDiag, him, dite_true]
      exact pow_le_pow_left₀ (hSVD.2.2.1 idx_r)
        (hSVD.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hir))) 2
    have hpos_i : 0 < 1 + γ * fullSVDColGramDiag D i := by
      linarith [mul_nonneg hγ.le (fullSVDColGramDiag_nonneg D i)]
    have hinv_le : (1 + γ * fullSVDColGramDiag D i)⁻¹ ≤ c := by
      rw [show c = (1 + γ * D.s idx_r ^ 2)⁻¹ from one_div _]
      exact inv_anti₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hsq_le hγ.le])
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hpos_i.le) hinv_le 2) (sq_nonneg _)
  · rw [hz_zero i (not_lt.mp hir)]; simp

/-- Counterexample showing that for both rank-deficient square $A = \mathrm{diag}(1, 0) \in
\mathbb{R}^{2 \times 2}$ and wide full-row-rank $B = \begin{bmatrix} 1 & 0 \end{bmatrix} \in
\mathbb{R}^{1 \times 2}$ ($r = 1 < 2$), $\|(I + \gamma A^T A)^{-1}\|_2 = 1 >
\kappa_2(V) / (1 + \gamma \sigma_1^2)$ for all $\gamma > 0$. -/
theorem lemma1_rank_lt_col_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let DA : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let DB : Matrix.FullSVD 1 2 := ⟨1, ![1], 1⟩
    (DA.IsFullSVD A ∧ A.rank = 1 ∧ ∀ {γ : ℝ}, 0 < γ →
      ‖(stabPrecondRect A γ)⁻¹‖ = 1 ∧
        DA.V.l2CondNumber / (1 + γ * DA.s ⟨0, Nat.zero_lt_two⟩ ^ 2) <
          ‖(stabPrecondRect A γ)⁻¹‖) ∧
    (DB.IsFullSVD B ∧ B.rank = 1 ∧ ∀ {γ : ℝ}, 0 < γ →
      ‖(stabPrecondRect B γ)⁻¹‖ = 1 ∧
        DB.V.l2CondNumber / (1 + γ * DB.s ⟨0, Nat.zero_lt_one⟩ ^ 2) <
          ‖(stabPrecondRect B γ)⁻¹‖) := by
  intro A DA B DB
  have hDA : DA.IsFullSVD A := ⟨Submonoid.one_mem _, Submonoid.one_mem _,
    fun i ↦ by fin_cases i <;> norm_num [DA],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [DA] at hij ⊢,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, DA, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]⟩
  have hrankA : A.rank = 1 := by
    rw [← hDA.toOrderedThinSVD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < DA.toThin.s i) =
        {⟨0, by decide⟩} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]; fin_cases i
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, zero_lt_one⟩⟩
      · exact ⟨fun h ↦ absurd h.2 (lt_irrefl 0), fun h ↦ absurd (congrArg Fin.val h) (by decide)⟩
    rw [hfilt, Finset.card_singleton]
  have hDB : DB.IsFullSVD B := ⟨Submonoid.one_mem _, Submonoid.one_mem _,
    fun i ↦ by fin_cases i; norm_num [DB],
    fun i j hij ↦ by fin_cases i; fin_cases j; simp [DB],
    by ext i j; fin_cases i; fin_cases j <;>
        simp [B, DB, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]⟩
  have hrankB : B.rank = 1 := by
    rw [← hDB.toOrderedThinSVD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 1 2) ↦ 0 < DB.toThin.s i) =
        {⟨0, by decide⟩} := by ext i; fin_cases i; norm_num [DB]
    rw [hfilt, Finset.card_singleton]
  refine ⟨⟨hDA, hrankA, fun {γ} hγ ↦ ?_⟩, ⟨hDB, hrankB, fun {γ} hγ ↦ ?_⟩⟩
  · have hnorm : ‖(stabPrecondRect A γ)⁻¹‖ = 1 :=
      norm_inv_stabPrecondRect_eq_one_of_rank_lt (by omega) hγ
    refine ⟨hnorm, ?_⟩
    rw [hnorm, show DA.V = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.l2CondNumber_one,
      show DA.s ⟨0, by decide⟩ = 1 from rfl, one_pow, mul_one]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · have hnorm : ‖(stabPrecondRect B γ)⁻¹‖ = 1 :=
      norm_inv_stabPrecondRect_eq_one_of_rank_lt (by omega) hγ
    refine ⟨hnorm, ?_⟩
    rw [hnorm, show DB.V = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.l2CondNumber_one,
      show DB.s ⟨0, by decide⟩ = 1 from rfl, one_pow, mul_one]
    exact (div_lt_one (by linarith)).mpr (by linarith)

/-! ### 3. Normal Equation, Consistency, and One-Step Contraction Bound -/

/-- Scaled normal equation $\gamma A^T A x^\star = \gamma A^T b$ when $A x^\star = b$. -/
theorem smul_normalEq_of_toEuclideanLin_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x_star = b) (γ : ℝ) :
    γ • (Aᵀ * A).toEuclideanLin x_star = γ • Aᵀ.toEuclideanLin b := by
  rw [toEuclideanLin_mul_apply, hx]

/-- Scaled normal equation $\gamma A^T A x^\star = \gamma A^T b$ for `exactSol A b`. -/
theorem smul_normalEq_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    γ • (Aᵀ * A).toEuclideanLin (exactSol A b) = γ • Aᵀ.toEuclideanLin b :=
  smul_normalEq_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) γ

/-- Consistency identity $(I + \gamma A^T A) x^\star = (I - \alpha A) x^\star + \alpha b + \gamma
A^T b$ obtained by summing gradient consistency and the scaled normal equation. -/
theorem toEuclideanLin_stabPrecond_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) :
    (stabPrecond A γ).toEuclideanLin (exactSol A b) =
      (stabRem A α).toEuclideanLin (exactSol A b) + stabRhs A b α γ := by
  have hcons := (gradientStep_apply_exactSol hA b α).symm.trans
    (gradientStep_eq_one_sub_smul_add A b α (exactSol A b))
  have h1 : (stabPrecond A γ).toEuclideanLin (exactSol A b) =
      exactSol A b + γ • (Aᵀ * A).toEuclideanLin (exactSol A b) := by
    apply WithLp.ofLp_injective 2; simp [stabPrecond_def]
  conv_lhs => rw [h1, smul_normalEq_exactSol hA b γ, hcons]
  rw [← stabRem_def, stabRhs_def, add_assoc]

/-- Preconditioned error identity $(I + \gamma A^T A)(x_\gamma^{[k+1]} - x^\star) =
(I - \alpha_k A)(x_\gamma^{[k]} - x^\star)$ for nonsingular $A$ and $\gamma > 0$. -/
theorem toEuclideanLin_stabPrecond_stabGradIter_sub_exactSol {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (stabPrecond A γ).toEuclideanLin (stabGradIter A b α γ x₀ (k + 1) - exactSol A b) =
      (stabRem A (α k)).toEuclideanLin (stabGradIter A b α γ x₀ k - exactSol A b) := by
  rw [map_sub, stabGradIter_succ,
    toEuclideanLin_stabPrecond_stabGradStep A b (α k) hγ (stabGradIter A b α γ x₀ k),
    toEuclideanLin_stabPrecond_exactSol hA b (α k) γ, add_sub_add_right_eq_sub, ← map_sub]

/-- Explicit error recurrence $x_\gamma^{[k+1]} - x^\star = (I + \gamma A^T A)^{-1}(I - \alpha_k
A)(x_\gamma^{[k]} - x^\star)$ for nonsingular $A$ and $\gamma > 0$. -/
theorem stabGradIter_succ_sub_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stabGradIter A b α γ x₀ (k + 1) - exactSol A b =
      ((stabPrecond A γ)⁻¹ * stabRem A (α k)).toEuclideanLin
        (stabGradIter A b α γ x₀ k - exactSol A b) := by
  rw [stabGradIter_succ]
  exact stabGradStep_sub_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) (α k) hγ _

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

/-- One-step Euclidean error bound relative to any solution of $A x^\star = b$ for $\gamma > 0$. -/
theorem norm_stabGradIter_succ_sub_le_of_toEuclideanLin_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x_star : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x_star = b) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b α γ x₀ (k + 1) - x_star‖ ≤
      ‖(stabPrecond A γ)⁻¹‖ * ‖1 - α k • A‖ * ‖stabGradIter A b α γ x₀ k - x_star‖ := by
  rw [stabGradIter_succ, stabGradStep_sub_of_toEuclideanLin_eq hx (α k) hγ, stabRem_def]
  exact (norm_toEuclideanLin_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- One-step Euclidean error contraction bound $\|x_\gamma^{[k+1]} - x^\star\|_2 \le
\|(I + \gamma A^T A)^{-1}\|_2 \|I - \alpha_k A\|_2 \|x_\gamma^{[k]} - x^\star\|_2$. -/
theorem norm_stabGradIter_succ_sub_exactSol_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b α γ x₀ (k + 1) - exactSol A b‖ ≤
      ‖(stabPrecond A γ)⁻¹‖ * ‖1 - α k • A‖ * ‖stabGradIter A b α γ x₀ k - exactSol A b‖ :=
  norm_stabGradIter_succ_sub_le_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) α hγ x₀ k

/-! ### 4. Multi-Step Error Bounds, Global Stabilization, and Direct-Method Limit -/

/-- Telescoped multi-step error bound $\|x_\gamma^{[k]} - x^\star\|_2 \le
\|(I + \gamma A^T A)^{-1}\|_2^k (\prod_{i=0}^{k-1} \|I - \alpha_i A\|_2) \|x_0 - x^\star\|_2$. -/
theorem norm_stabGradIter_sub_exactSol_le_pow_prod {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b α γ x₀ k - exactSol A b‖ ≤
      ‖(stabPrecond A γ)⁻¹‖ ^ k * (∏ i ∈ Finset.range k, ‖1 - α i • A‖) * ‖x₀ - exactSol A b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (norm_stabGradIter_succ_sub_exactSol_le hA b α hγ x₀ k).trans ?_
    refine (mul_le_mul_of_nonneg_left ih
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    rw [pow_succ, Finset.prod_range_succ]; ring

/-- Full-SVD variable-stepsize error bound for nonsingular $A$ ($n \ge 1$) and $\gamma > 0$. -/
theorem norm_stabGradIter_sub_exactSol_le_fullSVD {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) {D : Matrix.FullSVD n n}
    (hSVD : D.IsFullSVD A) (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b α γ x₀ k - exactSol A b‖ ≤
      (D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2)) ^ k *
        (∏ i ∈ Finset.range k, ‖1 - α i • A‖) * ‖x₀ - exactSol A b‖ := by
  refine (norm_stabGradIter_sub_exactSol_le_pow_prod hA b α hγ x₀ k).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inv_stabPrecond_le_fullSVD hA hSVD hγ) k)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))

/-- Intrinsic variable-stepsize error bound in terms of $\sigma_{n-1}(A)$ for nonsingular $A$. -/
theorem norm_stabGradIter_sub_exactSol_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b α γ x₀ k - exactSol A b‖ ≤
      (1 / (1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2)) ^ k *
        (∏ i ∈ Finset.range k, ‖1 - α i • A‖) * ‖x₀ - exactSol A b‖ := by
  rw [← norm_inv_stabPrecond_eq_singularValues hA hγ]
  exact norm_stabGradIter_sub_exactSol_le_pow_prod hA b α hγ x₀ k

/-- Full-SVD constant-stepsize error bound for nonsingular $A$ ($n \ge 1$) and $\gamma > 0$. -/
theorem norm_stabGradIter_const_sub_exactSol_le_fullSVD {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) {D : Matrix.FullSVD n n}
    (hSVD : D.IsFullSVD A) (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b (fun _ ↦ α) γ x₀ k - exactSol A b‖ ≤
      ((D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2)) *
        ‖1 - α • A‖) ^ k * ‖x₀ - exactSol A b‖ := by
  simpa only [Finset.prod_const, Finset.card_range, ← mul_pow] using
    norm_stabGradIter_sub_exactSol_le_fullSVD hA hSVD b (fun _ ↦ α) hγ x₀ k

/-- Intrinsic constant-stepsize error bound in terms of $\sigma_{n-1}(A)$ for nonsingular $A$. -/
theorem norm_stabGradIter_const_sub_exactSol_le {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stabGradIter A b (fun _ ↦ α) γ x₀ k - exactSol A b‖ ≤
      ((1 / (1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2)) *
        ‖1 - α • A‖) ^ k * ‖x₀ - exactSol A b‖ := by
  simpa only [Finset.prod_const, Finset.card_range, ← mul_pow] using
    norm_stabGradIter_sub_exactSol_le hA b (fun _ ↦ α) hγ x₀ k

/-- Convergence of constant-stepsize `stabGradIter` to `exactSol A b` under
$(\kappa_2(V) / (1 + \gamma \sigma_n^2)) \|I - \alpha A\|_2 < 1$. -/
theorem tendsto_stabGradIter_const_exactSol_of_lt_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) {D : Matrix.FullSVD n n}
    (hSVD : D.IsFullSVD A) (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hq : (D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2)) *
      ‖1 - α • A‖ < 1) :
    Filter.Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) Filter.atTop (nhds (exactSol A b)) := by
  set q : ℝ := (D.V.l2CondNumber / (1 + γ * D.s ⟨n - 1, sub_one_lt_min_self n⟩ ^ 2)) *
    ‖1 - α • A‖
  have hq0 : 0 ≤ q := mul_nonneg (div_nonneg D.V.l2CondNumber_nonneg (by positivity))
    (norm_nonneg _)
  have hpow : Filter.Tendsto (fun k : ℕ ↦ q ^ k * ‖x₀ - exactSol A b‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖x₀ - exactSol A b‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_stabGradIter_const_sub_exactSol_le_fullSVD hA hSVD b α hγ x₀) hpow)

/-- Unconditional stabilization for any nonsingular $A \in \mathbb{R}^{n \times n}$ ($n \ge 1$),
any $\alpha \in \mathbb{R}$, and any
$\gamma > \max(0, (\|I - \alpha A\|_2 - 1) / \sigma_{n-1}(A)^2)$. -/
theorem tendsto_stabGradIter_const_exactSol_of_gt_threshold {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ}
    (hγ : max 0 ((‖1 - α • A‖ - 1) / (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2) < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) Filter.atTop (nhds (exactSol A b)) := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have hσ2_pos : 0 < (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2 :=
    sq_pos_of_pos (Matrix.singularValues_pred_pos_of_isUnit hA)
  have hlt : ‖1 - α • A‖ < 1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2 := by
    linarith [(div_lt_iff₀ hσ2_pos).mp (lt_of_le_of_lt (le_max_right _ _) hγ)]
  have hSVD := Matrix.isFullSVD_canonicalFullSVD A
  refine tendsto_stabGradIter_const_exactSol_of_lt_one hA hSVD b α hγ_pos x₀ ?_
  rw [l2CondNumber_of_mem_orthogonalGroup hSVD.2.1, hSVD.singularValues_eq]
  change (1 / (1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2)) * ‖1 - α • A‖ < 1
  rw [one_div_mul_eq_div]; exact (div_lt_one (by positivity)).mpr hlt

/-- Global convergence for bounded variable stepsizes $|\alpha_k| \le M$ whenever
$\gamma > M \|A\|_2 / \sigma_{n-1}(A)^2$. -/
theorem tendsto_stabGradIter_variable_exactSol_of_abs_le {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    {α : ℕ → ℝ} {M : ℝ} (hα : ∀ k, |α k| ≤ M) {γ : ℝ}
    (hγ : M * ‖A‖ / (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (stabGradIter A b α γ x₀) Filter.atTop (nhds (exactSol A b)) := by
  have hM : 0 ≤ M := (abs_nonneg (α 0)).trans (hα 0)
  have hσ2_pos : 0 < (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2 :=
    sq_pos_of_pos (Matrix.singularValues_pred_pos_of_isUnit hA)
  have hγ_pos : 0 < γ :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg hM (norm_nonneg A)) hσ2_pos.le) hγ
  have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hstep : ∀ i : ℕ, ‖1 - α i • A‖ ≤ 1 + M * ‖A‖ := fun i ↦ (norm_sub_le _ _).trans <| by
    rw [hone, norm_smul, Real.norm_eq_abs]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hα i) (norm_nonneg A)) 1
  set den : ℝ := 1 + γ * (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2
  have hden_pos : 0 < den := by positivity
  set q : ℝ := (1 + M * ‖A‖) / den
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hden_pos.le
  have hq1 : q < 1 := (div_lt_one hden_pos).mpr (by linarith [(div_lt_iff₀ hσ2_pos).mp hγ])
  have hbound : ∀ k : ℕ, ‖stabGradIter A b α γ x₀ k - exactSol A b‖ ≤
      q ^ k * ‖x₀ - exactSol A b‖ := fun k ↦ by
    refine (norm_stabGradIter_sub_exactSol_le hA b α hγ_pos x₀ k).trans ?_
    have hprod : ∏ i ∈ Finset.range k, ‖1 - α i • A‖ ≤ (1 + M * ‖A‖) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hstep k) (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity))
      (norm_nonneg _)).trans_eq (by rw [← mul_pow, one_div_mul_eq_div])
  have hpow : Filter.Tendsto (fun k : ℕ ↦ q ^ k * ‖x₀ - exactSol A b‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x₀ - exactSol A b‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hpow)

/-- Direct-method limit as $\gamma \to +\infty$: for any nonsingular $A \in \mathbb{R}^{n \times
n}$ ($n \ge 1$), any $b, x_0$, any $\alpha \in \mathbb{R}$, and any fixed $k \ge 1$ (including
$k = 1$), $x_\gamma^{[k]} \to x^\star$ as $\gamma \to +\infty$. -/
theorem tendsto_stabGradIter_gamma_atTop_exactSol {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun γ ↦ stabGradIter A b (fun _ ↦ α) γ x₀ k)
      Filter.atTop (nhds (exactSol A b)) := by
  set σ : ℝ := (Matrix.toEuclideanLin A).singularValues (n - 1)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos (Matrix.singularValues_pred_pos_of_isUnit hA)
  have hden : Filter.Tendsto (fun γ : ℝ ↦ 1 + γ * σ ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun γ ↦ by simp only [id_eq]; linarith)
      (Filter.tendsto_id.atTop_mul_const hσ2_pos)
  have hinv : Filter.Tendsto (fun γ : ℝ ↦ (1 / (1 + γ * σ ^ 2)) * ‖1 - α • A‖)
      Filter.atTop (nhds 0) := by
    simpa only [one_div, zero_mul, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hden).mul_const ‖1 - α • A‖
  have hupper : Filter.Tendsto
      (fun γ : ℝ ↦ ((1 / (1 + γ * σ ^ 2)) * ‖1 - α • A‖) ^ k * ‖x₀ - exactSol A b‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hk), zero_mul] using
      (hinv.pow k).mul_const ‖x₀ - exactSol A b‖
  have hev : ∀ᶠ γ : ℝ in Filter.atTop,
      ‖stabGradIter A b (fun _ ↦ α) γ x₀ k - exactSol A b‖ ≤
        ((1 / (1 + γ * σ ^ 2)) * ‖1 - α • A‖) ^ k * ‖x₀ - exactSol A b‖ :=
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun γ hγ ↦
      norm_stabGradIter_const_sub_exactSol_le hA b α hγ x₀ k
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hev hupper)

end Papers.arxiv_2506_00702
