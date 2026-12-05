module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Landweber
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Landweber Iteration, SVD Filtering, and Tikhonov Preconditioning

Formalization of Sections 1–2 (`\label{sec:intro}`, and `\label{sec:preconLand}`) of C. Drum, J.
G. Nagy, and L. Onisk,
*Projected iterated Tikhonov regularization in low precision* (arXiv:2512.00669), over
`EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`:
- Least-squares `\eqref{minProb}`, minimum-norm noise-free solution `\eqref{trueMinProb}`, and SVD
  filtering `\eqref{filteredSoln}` (`svdFilteredSol`, `svdFilteredSolFull`,
  `existsUnique_trueMinProb_eq_svdFilteredSol`).
- Discrete Landweber iteration `\eqref{landweber}` and filter factors `\eqref{filterLand}`
  (`landweberStep`, `landweberIterate`, `landweberFilter`, `landweberIterate_eq_svdFilteredSol`,
  `landweberFilter_mem_Icc`).
- Right-preconditioned least squares `\eqref{preconLS}`, preconditioned Landweber
  `\eqref{preconLand}`, iterated Tikhonov `\eqref{iterTik.}` and variational equivalence, the SVD
  preconditioner `M = D Vᵀ` (`tikhonovPrecond`, `transpose_tikhonovPrecond_mul_self`), the line-150
  transpose counterexample (`exists_transpose_precond_sq_ne_tikhonovNormal`), and a
  Section 2 non-vacuity witness (`exists_section2_compactSVD_landweber_witness`).
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2512_00669

/-! ### Helper identities for matrix actions on Euclidean space and singular columns -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (X * Y).toEuclideanLin x = X.toEuclideanLin (Y.toEuclideanLin x) :=
  (WithLp.ofLp_injective 2) <| by
    change (X * Y) *ᵥ x.ofLp = X *ᵥ (Y *ᵥ x.ofLp); rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x :=
  (WithLp.ofLp_injective 2) <| by
    change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp; rw [Matrix.one_mulVec]

private lemma inv_toEuclideanLin_cancel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (x : EuclideanSpace ℝ (Fin n)) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one_apply]

private lemma inner_col_eq_dotProduct {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) (j : Fin r)
    (b : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 (Q.col j), b⟫_ℝ = ∑ i : Fin m, Q i j * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Matrix.col_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma transpose_mulVec_eq_sum_col {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (w : EuclideanSpace ℝ (Fin r)) :
    Q.toEuclideanLin w = ∑ j : Fin r, w j • WithLp.toLp 2 (Q.col j) := by
  ext i; rw [WithLp.ofLp_sum]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, Matrix.col_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma transpose_toEuclideanLin_col_U {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (j : Fin r) :
    Aᵀ.toEuclideanLin (WithLp.toLp 2 (D.U.col j)) = D.s j • WithLp.toLp 2 (D.V.col j) :=
  (WithLp.ofLp_injective 2) (by
    change Aᵀ *ᵥ (fun i ↦ D.U i j) = D.s j • (fun l ↦ D.V l j)
    exact hD.transpose_mulVec_col_U j)

private lemma transpose_mul_self_toEuclideanLin_col_V {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (j : Fin r) :
    (Aᵀ * A).toEuclideanLin (WithLp.toLp 2 (D.V.col j)) =
      (D.s j ^ 2) • WithLp.toLp 2 (D.V.col j) :=
  (WithLp.ofLp_injective 2) (by
    change (Aᵀ * A) *ᵥ (fun l ↦ D.V l j) = (D.s j ^ 2) • (fun l ↦ D.V l j)
    exact hD.transpose_mul_self_mulVec_col_V j)

private lemma transpose_toEuclideanLin_eq_sum_compactSVD {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin b =
      ∑ j : Fin r,
        (D.s j * ⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ) • WithLp.toLp 2 (D.V.col j) := by
  have hA := (Matrix.CompactSVD.isCompactSVD_def D A).mp hD
  have hAt : Aᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [hA.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hAt, Matrix.mul_assoc, toEuclideanLin_mul_apply, transpose_mulVec_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.diagonal_mul, Matrix.transpose_apply, inner_col_eq_dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

end Helpers

/-! ### 1. SVD Filtered Solutions and Minimum-Norm Least-Squares Optimality -/

section SVDFilteredSolution

/-- The SVD-filtered vector `∑ j, (φ j * (⟪u_j, b⟫ / σ_j)) • v_j`. -/
noncomputable def svdFilteredSol {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b : EuclideanSpace ℝ (Fin m)) (φ : Fin r → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin r, (φ j * (⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ / D.s j)) • WithLp.toLp 2 (D.V.col j)

theorem svdFilteredSol_def {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b : EuclideanSpace ℝ (Fin m)) (φ : Fin r → ℝ) :
    svdFilteredSol D b φ =
      ∑ j : Fin r,
        (φ j * (⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ / D.s j)) • WithLp.toLp 2 (D.V.col j) := by rfl

@[simp, grind =] theorem svdFilteredSol_zero_right {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (φ : Fin r → ℝ) : svdFilteredSol D 0 φ = 0 := by simp [svdFilteredSol_def]

@[simp, grind =] theorem svdFilteredSol_zero_filter {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b : EuclideanSpace ℝ (Fin m)) : svdFilteredSol D b 0 = 0 := by simp [svdFilteredSol_def]

/-- Additivity of `svdFilteredSol` in the right-hand side `b`. -/
theorem svdFilteredSol_add_right {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) (φ : Fin r → ℝ) :
    svdFilteredSol D (b₁ + b₂) φ = svdFilteredSol D b₁ φ + svdFilteredSol D b₂ φ := by
  simp only [svdFilteredSol_def, inner_add_right, add_div, mul_add, add_smul,
    Finset.sum_add_distrib]

/-- Homogeneity of `svdFilteredSol` in the right-hand side `b`. -/
theorem svdFilteredSol_smul_right {m n r : ℕ} (D : Matrix.CompactSVD m n r) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (φ : Fin r → ℝ) :
    svdFilteredSol D (c • b) φ = c • svdFilteredSol D b φ := by
  simp only [svdFilteredSol_def, inner_smul_right, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring

/-- Additivity of `svdFilteredSol` in the filter factors `φ`. -/
theorem svdFilteredSol_add_filter {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b : EuclideanSpace ℝ (Fin m)) (φ₁ φ₂ : Fin r → ℝ) :
    svdFilteredSol D b (φ₁ + φ₂) = svdFilteredSol D b φ₁ + svdFilteredSol D b φ₂ := by
  simp only [svdFilteredSol_def, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

/-- Homogeneity of `svdFilteredSol` in the filter factors `φ`. -/
theorem svdFilteredSol_smul_filter {m n r : ℕ} (D : Matrix.CompactSVD m n r)
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) (φ : Fin r → ℝ) :
    svdFilteredSol D b (c • φ) = c • svdFilteredSol D b φ := by
  simp only [svdFilteredSol_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    mul_assoc]

/-- The SVD-filtered solution associated with a full SVD `D : Matrix.FullSVD m n` via `D.toThin`. -/
noncomputable def svdFilteredSolFull {m n : ℕ} (D : Matrix.FullSVD m n)
    (b : EuclideanSpace ℝ (Fin m)) (φ : Fin (min m n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  svdFilteredSol D.toThin b φ

theorem svdFilteredSolFull_def {m n : ℕ} (D : Matrix.FullSVD m n)
    (b : EuclideanSpace ℝ (Fin m)) (φ : Fin (min m n) → ℝ) :
    svdFilteredSolFull D b φ = svdFilteredSol D.toThin b φ := by rfl

@[simp, grind =] theorem svdFilteredSolFull_zero_right {m n : ℕ} (D : Matrix.FullSVD m n)
    (φ : Fin (min m n) → ℝ) : svdFilteredSolFull D 0 φ = 0 := by simp [svdFilteredSolFull_def]

@[simp, grind =] theorem svdFilteredSolFull_zero_filter {m n : ℕ} (D : Matrix.FullSVD m n)
    (b : EuclideanSpace ℝ (Fin m)) : svdFilteredSolFull D b 0 = 0 := by
      simp [svdFilteredSolFull_def]

/-- Action of `Aᵀ * A` on `svdFilteredSol D b φ` when zero singular values are annihilated. -/
theorem transpose_mul_self_toEuclideanLin_svdFilteredSol {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m)) (φ : Fin r → ℝ)
    (hφ : ∀ j, D.s j = 0 → φ j = 0) :
    (Aᵀ * A).toEuclideanLin (svdFilteredSol D b φ) =
      ∑ j : Fin r,
        (φ j * D.s j * ⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ) • WithLp.toLp 2 (D.V.col j) := by
  rw [svdFilteredSol_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, transpose_mul_self_toEuclideanLin_col_V hD j, smul_smul]; congr 1
  by_cases hs : D.s j = 0
  · simp [hs, hφ j hs]
  · field_simp [hs]

/-- When `D.IsCompactSVD A` and `φ j = 1` on positive singular values (and `0` on zero singular
values), `svdFilteredSol D b φ` is a Euclidean least-squares minimizer. -/
theorem svdFilteredSol_isLeastSquaresSol {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m))
    (φ : Fin r → ℝ) (hφ_pos : ∀ j, 0 < D.s j → φ j = 1) (hφ_zero : ∀ j, D.s j = 0 → φ j = 0) :
    A.IsLeastSquaresSol b (svdFilteredSol D b φ) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_mul_self_toEuclideanLin_svdFilteredSol hD b φ hφ_zero,
    transpose_toEuclideanLin_eq_sum_compactSVD hD b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_lt_of_le (((Matrix.CompactSVD.isCompactSVD_def D A).mp hD).2.2.1 j) with hs | hs
  · simp [← hs, hφ_zero j hs.symm]
  · simp [hφ_pos j hs]

/-- **Minimum-norm least-squares identification (unconditional indicator form)**: filtering with
`φ j = if 0 < D.s j then 1 else 0` produces `A.pinv.toEuclideanLin b`. -/
theorem svdFilteredSol_indicator_eq_pinv_toEuclideanLin {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m)) :
    svdFilteredSol D b (fun j ↦ if 0 < D.s j then 1 else 0) = A.pinv.toEuclideanLin b := by
  let φ : Fin r → ℝ := fun j ↦ if 0 < D.s j then 1 else 0
  let x := svdFilteredSol D b φ
  have hls : A.IsLeastSquaresSol b x :=
    svdFilteredSol_isLeastSquaresSol hD b φ (fun j hj ↦ by simp [φ, hj]) (fun j hj ↦ by simp [φ,
      hj])
  let w : EuclideanSpace ℝ (Fin m) :=
    ∑ j : Fin r, (if 0 < D.s j then ⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ / D.s j ^ 2 else 0) •
      WithLp.toLp 2 (D.U.col j)
  have hx_range : x = Aᵀ.toEuclideanLin w := by
    dsimp only [x]; rw [svdFilteredSol_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, transpose_toEuclideanLin_col_U hD j, smul_smul]; congr 1
    by_cases hs : 0 < D.s j
    · simp only [φ, hs, ↓reduceIte]; field_simp [hs.ne']
    · simp [φ, hs]
  have hAx : A.toEuclideanLin x = A.toEuclideanLin (A.pinv.toEuclideanLin b) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (Matrix.isLeastSquaresSol_pinv A b)]
  have horth : ⟪x, A.pinv.toEuclideanLin b - x⟫_ℝ = 0 := by
    nth_rw 1 [hx_range]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      map_sub, hAx, sub_self, inner_zero_right]
  have hpyth : ‖A.pinv.toEuclideanLin b‖ ^ 2 = ‖x‖ ^ 2 + ‖A.pinv.toEuclideanLin b - x‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel x (A.pinv.toEuclideanLin b)]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq]
  have hnorm_le : ‖x‖ ≤ ‖A.pinv.toEuclideanLin b‖ :=
    (sq_le_sq₀ (norm_nonneg _)
      (norm_nonneg _)).mp (by linarith [sq_nonneg ‖A.pinv.toEuclideanLin b - x‖])
  exact (Matrix.norm_eq_norm_pinv_iff_eq hls).mp
    (le_antisymm hnorm_le (Matrix.norm_pinv_toEuclideanLin_le hls))

/-- **Minimum-norm least-squares identification**: for strictly positive
singular values `∀ j, 0 < D.s j`, `svdFilteredSol D b (fun _ ↦ 1) = A.pinv.toEuclideanLin b`. -/
theorem svdFilteredSol_eq_pinv_toEuclideanLin {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hs : ∀ j, 0 < D.s j)
    (b : EuclideanSpace ℝ (Fin m)) :
    svdFilteredSol D b (fun _ ↦ 1) = A.pinv.toEuclideanLin b := by
  have hφ : (fun _ : Fin r ↦ (1 : ℝ)) = fun j ↦ if 0 < D.s j then 1 else 0 := by
    ext j; simp [hs j]
  rw [hφ]; exact svdFilteredSol_indicator_eq_pinv_toEuclideanLin hD b

/-- **Full-SVD filtered pseudoinverse identification**. -/
theorem svdFilteredSolFull_eq_pinv_toEuclideanLin {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (b : EuclideanSpace ℝ (Fin m)) :
    svdFilteredSolFull D b (fun j ↦ if 0 < D.s j then 1 else 0) = A.pinv.toEuclideanLin b :=
  (svdFilteredSolFull_def D b _).trans
    (svdFilteredSol_indicator_eq_pinv_toEuclideanLin hD.toOrderedThinSVD.1 b)

/-- **True minimum-norm least-squares solution**: the unique minimal-norm
least-squares solution `x†` of `min_x ‖A x - b_true‖` is `A.pinv.toEuclideanLin b_true` and equals
the SVD filtered solution. -/
theorem existsUnique_trueMinProb_eq_svdFilteredSol {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (hs : ∀ j, 0 < D.s j) (b_true : EuclideanSpace ℝ (Fin m)) :
    (∃! x : EuclideanSpace ℝ (Fin n),
      A.IsLeastSquaresSol b_true x ∧
        ∀ y : EuclideanSpace ℝ (Fin n), A.IsLeastSquaresSol b_true y → ‖x‖ ≤ ‖y‖) ∧
      svdFilteredSol D b_true (fun _ ↦ 1) = A.pinv.toEuclideanLin b_true :=
  ⟨Matrix.existsUnique_isLeastSquaresSol_norm_eq A b_true,
    svdFilteredSol_eq_pinv_toEuclideanLin hD hs b_true⟩

end SVDFilteredSolution

/-! ### 2. Discrete Landweber Iteration and Filter Factors -/

section LandweberIteration

/-- One step of the discrete Landweber iteration:
`x ↦ x + ζ * Aᵀ (b - A x)`. -/
noncomputable def landweberStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + zeta • Aᵀ.toEuclideanLin (b - A.toEuclideanLin x)

theorem landweberStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    landweberStep A b zeta x = x + zeta • Aᵀ.toEuclideanLin (b - A.toEuclideanLin x) := by rfl

/-- Bridge identifying `landweberStep` with `Matrix.landweberStep`. -/
@[simp, grind =]
theorem landweberStep_eq_matrix_landweberStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    landweberStep A b zeta x = WithLp.toLp 2 (A.landweberStep b.ofLp zeta x.ofLp) := by
  ext i; simp [landweberStep_def, Matrix.landweberStep_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]

theorem landweberStep_zero_zeta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    landweberStep A b 0 x = x := by rw [landweberStep_def]; simp

theorem landweberStep_zero_matrix {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    landweberStep (0 : Matrix (Fin m) (Fin n) ℝ) b zeta x = x := by rw [landweberStep_def]; simp

/-- Affine operator rewriting of `landweberStep`. -/
theorem landweberStep_eq_add_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    landweberStep A b zeta x =
      (1 - zeta • (Aᵀ * A)).toEuclideanLin x + zeta • Aᵀ.toEuclideanLin b := by
  rw [landweberStep_def, map_sub, smul_sub, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]; abel

/-- Fixed points of `landweberStep` (when `zeta ≠ 0`) are Euclidean least-squares minimizers. -/
theorem landweberStep_eq_self_iff_isLeastSquaresSol {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {zeta : ℝ}
    (hzeta : zeta ≠ 0) {x : EuclideanSpace ℝ (Fin n)} :
    landweberStep A b zeta x = x ↔ A.IsLeastSquaresSol b x := by
  rw [landweberStep_def, add_eq_left, smul_eq_zero, or_iff_right hzeta, map_sub, sub_eq_zero,
    ← toEuclideanLin_mul_apply, eq_comm, Matrix.isLeastSquaresSol_iff_normal_eq,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The discrete Landweber iteration sequence starting from `x₀`. -/
noncomputable def landweberIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => landweberStep A b zeta (landweberIterate A b zeta x₀ k)

theorem landweberIterate_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    landweberIterate A b zeta x₀ 0 = x₀ := by rfl

theorem landweberIterate_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    landweberIterate A b zeta x₀ (k + 1) =
      landweberStep A b zeta (landweberIterate A b zeta x₀ k) := by rfl

/-- Bridge identifying `landweberIterate` with `Matrix.landweberIter`. -/
@[simp, grind =]
theorem landweberIterate_eq_matrix_landweberIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    landweberIterate A b zeta x₀ k = WithLp.toLp 2 (A.landweberIter b.ofLp zeta x₀.ofLp k) := by
  induction k with
  | zero => rw [landweberIterate_zero, Matrix.landweberIter_zero, WithLp.toLp_ofLp]
  | succ k ih =>
    rw [landweberIterate_succ, ih, landweberStep_eq_matrix_landweberStep,
      Matrix.landweberIter_succ, WithLp.ofLp_toLp]

/-- The `k`-th discrete Landweber filter factor `1 - (1 - ζ * σ ^ 2) ^ k`. -/
def landweberFilter (σ ζ : ℝ) (k : ℕ) : ℝ := 1 - (1 - ζ * σ ^ 2) ^ k

theorem landweberFilter_def (σ ζ : ℝ) (k : ℕ) :
    landweberFilter σ ζ k = 1 - (1 - ζ * σ ^ 2) ^ k := by rfl

@[simp, grind =] theorem landweberFilter_zero_iter (σ ζ : ℝ) : landweberFilter σ ζ 0 = 0 := by
  simp [landweberFilter_def]

@[simp, grind =] theorem landweberFilter_zero_sigma (ζ : ℝ) (k : ℕ) :
    landweberFilter 0 ζ k = 0 := by simp [landweberFilter_def]

@[simp, grind =] theorem landweberFilter_zero_zeta (σ : ℝ) (k : ℕ) :
    landweberFilter σ 0 k = 0 := by simp [landweberFilter_def]

/-- Geometric-sum representation of `landweberFilter`. -/
theorem landweberFilter_eq_mul_geom_sum (σ ζ : ℝ) (k : ℕ) :
    landweberFilter σ ζ k = (ζ * σ ^ 2) * ∑ l ∈ Finset.range k, (1 - ζ * σ ^ 2) ^ l := by
  rw [landweberFilter_def]
  have h := geom_sum_mul_neg (1 - ζ * σ ^ 2) k
  linarith [show 1 - (1 - ζ * σ ^ 2) = ζ * σ ^ 2 by ring]

/-- **Polynomial expansion of Landweber iteration from `x₀ = 0`**. -/
theorem landweberIterate_zero_eq_sum_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (k : ℕ) :
    landweberIterate A b zeta 0 k =
      ∑ j ∈ Finset.range k,
        ((1 - zeta • (Aᵀ * A)) ^ j).toEuclideanLin (zeta • Aᵀ.toEuclideanLin b) := by
  induction k with
  | zero => rw [landweberIterate_zero, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [landweberIterate_succ, landweberStep_eq_add_sub, ih, map_sum]
    have hshift :
        ∑ j ∈ Finset.range k,
            (1 - zeta • (Aᵀ * A)).toEuclideanLin
              (((1 - zeta • (Aᵀ * A)) ^ j).toEuclideanLin (zeta • Aᵀ.toEuclideanLin b)) =
          ∑ j ∈ Finset.range k,
            ((1 - zeta • (Aᵀ * A)) ^ (j + 1)).toEuclideanLin (zeta • Aᵀ.toEuclideanLin b) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← toEuclideanLin_mul_apply, ← pow_succ']
    rw [hshift, Finset.sum_range_succ', pow_zero, toEuclideanLin_one_apply]

/-- General starting-vector affine decomposition of `landweberIterate`. -/
theorem landweberIterate_eq_pow_add_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    landweberIterate A b zeta x₀ k =
      ((1 - zeta • (Aᵀ * A)) ^ k).toEuclideanLin x₀ + landweberIterate A b zeta 0 k := by
  induction k with
  | zero => rw [landweberIterate_zero, landweberIterate_zero, pow_zero, toEuclideanLin_one_apply,
      add_zero]
  | succ k ih =>
    rw [landweberIterate_succ, landweberIterate_succ, landweberStep_eq_add_sub,
      landweberStep_eq_add_sub, ih, map_add, ← toEuclideanLin_mul_apply, ← pow_succ']; abel

private lemma pow_one_sub_smul_gram_col_V {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (zeta : ℝ) (j : Fin r) (l : ℕ) :
    ((1 - zeta • (Aᵀ * A)) ^ l).toEuclideanLin (WithLp.toLp 2 (D.V.col j)) =
      (1 - zeta * D.s j ^ 2) ^ l • WithLp.toLp 2 (D.V.col j) := by
  induction l with
  | zero => rw [pow_zero, toEuclideanLin_one_apply, pow_zero, one_smul]
  | succ l ih =>
    have hstep :
        WithLp.toLp 2 (D.V.col j) - (zeta * D.s j ^ 2) • WithLp.toLp 2 (D.V.col j) =
          (1 - zeta * D.s j ^ 2) • WithLp.toLp 2 (D.V.col j) := by rw [sub_smul, one_smul]
    rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply,
      transpose_mul_self_toEuclideanLin_col_V hD j, smul_smul, hstep, smul_smul, ← pow_succ]

/-- **Unconditional SVD expansion of Landweber iteration (`x₀ = 0`)**. -/
theorem landweberIterate_eq_sum_compactSVD {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (k : ℕ) :
    landweberIterate A b zeta 0 k =
      ∑ j : Fin r,
        (D.s j * (∑ l ∈ Finset.range k, (1 - zeta * D.s j ^ 2) ^ l) * zeta *
          ⟪WithLp.toLp 2 (D.U.col j), b⟫_ℝ) • WithLp.toLp 2 (D.V.col j) := by
  rw [landweberIterate_zero_eq_sum_pow, transpose_toEuclideanLin_eq_sum_compactSVD hD b]
  simp_rw [Finset.smul_sum, smul_smul, map_sum, map_smul,
    pow_one_sub_smul_gram_col_V hD zeta, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1; simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring

/-- **Filter-factor formula** for positive singular values. -/
theorem landweberIterate_eq_svdFilteredSol {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hs : ∀ j, 0 < D.s j)
    (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (k : ℕ) :
    landweberIterate A b zeta 0 k =
      svdFilteredSol D b (fun j ↦ landweberFilter (D.s j) zeta k) := by
  rw [landweberIterate_eq_sum_compactSVD hD b zeta k, svdFilteredSol_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [landweberFilter_eq_mul_geom_sum]; field_simp [(hs j).ne']

/-- **Unit-relaxation filter-factor formula (`\label{filterLand}` with `ζ = 1`)**. -/
theorem landweberIterate_one_eq_svdFilteredSol {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hs : ∀ j, 0 < D.s j)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    landweberIterate A b 1 0 k =
      svdFilteredSol D b (fun j ↦ landweberFilter (D.s j) 1 k) :=
  landweberIterate_eq_svdFilteredSol hD hs b 1 k

/-- **Unconditional filter-factor formula for compact SVD**. -/
theorem landweberIterate_eq_svdFilteredSol_indicator {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (b : EuclideanSpace ℝ (Fin m)) (zeta : ℝ) (k : ℕ) :
    landweberIterate A b zeta 0 k =
      svdFilteredSol D b (fun j ↦ if 0 < D.s j then landweberFilter (D.s j) zeta k else 0) := by
  rw [landweberIterate_eq_sum_compactSVD hD b zeta k, svdFilteredSol_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_lt_of_le (((Matrix.CompactSVD.isCompactSVD_def D A).mp hD).2.2.1 j) with hs | hs
  · simp [← hs]
  · simp only [hs, ↓reduceIte]; congr 1; rw [landweberFilter_eq_mul_geom_sum]; field_simp [hs.ne']

/-- **Relaxation interval bound**: under an ordered thin SVD of `A` with `0 < D.s ⟨0, h0⟩` and
`0 < zeta ≤ (D.s ⟨0, h0⟩ ^ 2)⁻¹`, every `1 - zeta * D.s j ^ 2` and `landweberFilter (D.s j) zeta k`
lies in `[0, 1]`. -/
theorem landweberFilter_mem_Icc {m n : ℕ} {D : Matrix.CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD A) (h0 : 0 < min m n)
    (hs0 : 0 < D.s ⟨0, h0⟩) {zeta : ℝ} (hzeta_pos : 0 < zeta)
    (hzeta_le : zeta ≤ (D.s ⟨0, h0⟩ ^ 2)⁻¹) (j : Fin (min m n)) (k : ℕ) :
    (1 - zeta * D.s j ^ 2) ∈ Set.Icc (0 : ℝ) 1 ∧
      landweberFilter (D.s j) zeta k ∈ Set.Icc (0 : ℝ) 1 := by
  have hD' := (Matrix.CompactSVD.isOrderedThinSVD_def D A).mp hD
  have hsj_nonneg : 0 ≤ D.s j := ((Matrix.CompactSVD.isCompactSVD_def D A).mp hD'.1).2.2.1 j
  have hsq_le : D.s j ^ 2 ≤ D.s ⟨0, h0⟩ ^ 2 :=
    pow_le_pow_left₀ hsj_nonneg (hD'.2 (Nat.zero_le _)) 2
  have hprod_nonneg : 0 ≤ zeta * D.s j ^ 2 := mul_nonneg hzeta_pos.le (sq_nonneg _)
  have hprod_le : zeta * D.s j ^ 2 ≤ 1 := by
    calc zeta * D.s j ^ 2 ≤ zeta * D.s ⟨0, h0⟩ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hzeta_pos.le
      _ ≤ (D.s ⟨0, h0⟩ ^ 2)⁻¹ * D.s ⟨0, h0⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right hzeta_le (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hs0).ne'
  have hstep : 1 - zeta * D.s j ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpow : (1 - zeta * D.s j ^ 2) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hstep.1 k, pow_le_one₀ hstep.1 hstep.2⟩
  refine ⟨hstep, ?_⟩; rw [landweberFilter_def]
  exact ⟨by linarith [hpow.2], by linarith [hpow.1]⟩

/-- When `‖A‖₂ = 1` and `zeta = 1`, the first filter factor equals `1` for every `k ≥ 1`. -/
theorem landweberFilter_first_eq_one_of_norm_eq_one {m n : ℕ}
    {D : Matrix.CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD A) (h0 : 0 < min m n)
    (hnorm : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1) {k : ℕ} (hk : 0 < k) :
    landweberFilter (D.s ⟨0, h0⟩) 1 k = 1 := by
  have hs1 : D.s ⟨0, h0⟩ = 1 := (hD.singularValues_zero_eq_l2_opNorm h0).trans hnorm
  rw [landweberFilter_def, hs1, one_pow, one_mul, sub_self, zero_pow hk.ne', sub_zero]

end LandweberIteration

/-! ### 3. Preconditioned Landweber, Iterated Tikhonov, and SVD Preconditioner -/

section PreconditionedLandweber

/-- Right-preconditioned residual invariance: for invertible `M`,
`(A * M⁻¹).linearResidual b (M.toEuclideanLin x) = A.linearResidual b x`. -/
theorem linearResidual_rightPrecond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * M⁻¹).linearResidual b (M.toEuclideanLin x) = A.linearResidual b x := by
  rw [Matrix.linearResidual_def, Matrix.linearResidual_def, toEuclideanLin_mul_apply,
    inv_toEuclideanLin_cancel hM]

/-- Right-preconditioned Euclidean residual norm invariance (`\label{preconLS}`, generalizing
`Matrix.norm_linearResidual_rightPrecond` to rectangular `m × n` matrices). -/
theorem norm_linearResidual_rightPrecond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(A * M⁻¹).linearResidual b (M.toEuclideanLin x)‖ = ‖A.linearResidual b x‖ := by
  rw [linearResidual_rightPrecond A hM b x]

/-- Right-preconditioned least-squares equivalence: for invertible `M`,
`M x` solves `min_y ‖(A * M⁻¹) y - b‖` if and only if `x` solves `min_x ‖A x - b‖`. -/
theorem isLeastSquaresSol_rightPrecond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    (A * M⁻¹).IsLeastSquaresSol b (M.toEuclideanLin x) ↔ A.IsLeastSquaresSol b x := by
  simp only [Matrix.isLeastSquaresSol_iff, toEuclideanLin_mul_apply, inv_toEuclideanLin_cancel hM]
  exact ⟨fun h y ↦ by simpa only [inv_toEuclideanLin_cancel hM] using h (M.toEuclideanLin y),
    fun h y ↦ h (M⁻¹.toEuclideanLin y)⟩

/-- One step of the preconditioned Landweber iteration:
`x ↦ x + (Mᵀ * M)⁻¹ * Aᵀ (b - A x)`. -/
noncomputable def precondLandweberStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + ((Mᵀ * M)⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x)

theorem precondLandweberStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    precondLandweberStep A M b x =
      x + ((Mᵀ * M)⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x) := by rfl

theorem precondLandweberStep_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    precondLandweberStep A 1 b x = landweberStep A b 1 x := by
  rw [precondLandweberStep_def, landweberStep_def]; simp

/-- The preconditioned Landweber iteration sequence starting from `x₀`. -/
noncomputable def precondLandweberIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => precondLandweberStep A M b (precondLandweberIterate A M b x₀ k)

@[simp, grind =] theorem precondLandweberIterate_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : precondLandweberIterate A M b x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem precondLandweberIterate_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    precondLandweberIterate A M b x₀ (k + 1) =
      precondLandweberStep A M b (precondLandweberIterate A M b x₀ k) := by rfl

theorem precondLandweberIterate_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    precondLandweberIterate A 1 b x₀ k = landweberIterate A b 1 x₀ k := by
  induction k with
  | zero => rw [precondLandweberIterate_zero, landweberIterate_zero]
  | succ k ih => rw [precondLandweberIterate_succ, landweberIterate_succ, precondLandweberStep_one,
      ih]

private lemma inv_transpose_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : (Mᵀ * M)⁻¹ = M⁻¹ * (Mᵀ)⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv Mᵀ (by simpa only [Matrix.det_transpose] using hdet)]

/-- **One-step right-preconditioned Landweber intertwining**: for invertible `M`,
`M (precondLandweberStep A M b x) = landweberStep (A * M⁻¹) b 1 (M x)`. -/
theorem toEuclideanLin_precondLandweberStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (precondLandweberStep A M b x) =
      landweberStep (A * M⁻¹) b 1 (M.toEuclideanLin x) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmat : M * ((Mᵀ * M)⁻¹ * Aᵀ) = (A * M⁻¹)ᵀ := by
    rw [inv_transpose_mul_self hM, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mul, Matrix.transpose_nonsing_inv]
  rw [precondLandweberStep_def, map_add, ← toEuclideanLin_mul_apply, hmat, landweberStep_def,
    one_smul, toEuclideanLin_mul_apply, inv_toEuclideanLin_cancel hM]

/-- **Right-preconditioned Landweber equivalence**: if `IsUnit M`, then
`M x^(k) = \hat{x}^(k)`, where `\hat{x}^(k)` is the Landweber iteration with `ζ = 1` applied to
`A * M⁻¹` from `M x₀`. -/
theorem toEuclideanLin_precondLandweberIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    M.toEuclideanLin (precondLandweberIterate A M b x₀ k) =
      landweberIterate (A * M⁻¹) b 1 (M.toEuclideanLin x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [precondLandweberIterate_succ, landweberIterate_succ,
      toEuclideanLin_precondLandweberStep A hM b _, ih]

/-- Inverse form of `toEuclideanLin_precondLandweberIterate`. -/
theorem precondLandweberIterate_eq_inv_landweberIterate {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    precondLandweberIterate A M b x₀ k =
      M⁻¹.toEuclideanLin (landweberIterate (A * M⁻¹) b 1 (M.toEuclideanLin x₀) k) := by
  rw [← toEuclideanLin_precondLandweberIterate A hM b x₀ k, inv_toEuclideanLin_cancel hM]

private lemma inv_mul_transpose_toEuclideanLin_sub_eq_zero_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    (P⁻¹ * Aᵀ).toEuclideanLin (b - A.toEuclideanLin x) = 0 ↔ A.IsLeastSquaresSol b x := by
  rw [toEuclideanLin_mul_apply, Matrix.isLeastSquaresSol_iff_normal_eq,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [map_sub, ← toEuclideanLin_mul_apply, h, sub_self, map_zero]⟩
  have hmul := congrArg P.toEuclideanLin h
  rwa [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
    toEuclideanLin_one_apply, map_zero, map_sub, sub_eq_zero, ← toEuclideanLin_mul_apply,
    eq_comm] at hmul

/-- Fixed points of `precondLandweberStep` (for invertible `M`) are least-squares minimizers. -/
theorem precondLandweberStep_eq_self_iff_isLeastSquaresSol {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    precondLandweberStep A M b x = x ↔ A.IsLeastSquaresSol b x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [precondLandweberStep_def, add_eq_left]
  refine inv_mul_transpose_toEuclideanLin_sub_eq_zero_iff
    ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact hdet.mul hdet

/-- One step of iterated Tikhonov regularization:
`x ↦ x + (Aᵀ * A + α ^ 2 • 1)⁻¹ * Aᵀ (b - A x)`. -/
noncomputable def iteratedTikhonovStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + (A.tikhonovMatrix (α ^ 2)).toEuclideanLin (b - A.toEuclideanLin x)

theorem iteratedTikhonovStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedTikhonovStep A b α x =
      x + (A.tikhonovMatrix (α ^ 2)).toEuclideanLin (b - A.toEuclideanLin x) := by rfl

/-- Iterated Tikhonov regularization sequence starting from `x₀`. -/
noncomputable def iteratedTikhonovIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => iteratedTikhonovStep A b α (iteratedTikhonovIterate A b α x₀ k)

@[simp, grind =] theorem iteratedTikhonovIterate_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    iteratedTikhonovIterate A b α x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem iteratedTikhonovIterate_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    iteratedTikhonovIterate A b α x₀ (k + 1) =
      iteratedTikhonovStep A b α (iteratedTikhonovIterate A b α x₀ k) := by rfl

/-- **Tikhonov variational optimality (`k = 1` from `x₀ = 0`)**: for `α ≠ 0`, the first
iterated Tikhonov iterate globally minimizes `A.tikhonovObjective b (α ^ 2)`. -/
theorem iteratedTikhonovIterate_one_isLeast_tikhonovObjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0) :
    IsLeast (Set.range (A.tikhonovObjective b (α ^ 2)))
      (A.tikhonovObjective b (α ^ 2) (iteratedTikhonovIterate A b α 0 1)) := by
  have h1 : iteratedTikhonovIterate A b α 0 1 = (A.tikhonovMatrix (α ^ 2)).toEuclideanLin b := by
    simp [iteratedTikhonovIterate_succ, iteratedTikhonovIterate_zero, iteratedTikhonovStep_def]
  rw [h1]; exact Matrix.isLeast_tikhonovObjective A b (sq_pos_of_ne_zero hα)

/-- **Stepwise Tikhonov residual-update variational optimality**: for `α ≠ 0`,
`iteratedTikhonovStep A b α x - x` globally minimizes
`A.tikhonovObjective (A.linearResidual b x) (α ^ 2)`. -/
theorem iteratedTikhonovStep_sub_isLeast_tikhonovObjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range (A.tikhonovObjective (A.linearResidual b x) (α ^ 2)))
      (A.tikhonovObjective (A.linearResidual b x) (α ^ 2)
        (iteratedTikhonovStep A b α x - x)) := by
  rw [iteratedTikhonovStep_def, add_sub_cancel_left, ← Matrix.linearResidual_def]
  exact Matrix.isLeast_tikhonovObjective A (A.linearResidual b x) (sq_pos_of_ne_zero hα)

/-- **Variational characterization of iterated Tikhonov**: for `α ≠ 0`,
`iteratedTikhonovStep A b α x` globally minimizes `y ↦ ‖A y - b‖² + α² ‖y - x‖²`. -/
theorem iteratedTikhonovStep_isLeast_variational {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖A.toEuclideanLin y - b‖ ^ 2 + α ^ 2 * ‖y - x‖ ^ 2)
      (‖A.toEuclideanLin (iteratedTikhonovStep A b α x) - b‖ ^ 2 +
        α ^ 2 * ‖iteratedTikhonovStep A b α x - x‖ ^ 2) := by
  have hobj : ∀ y : EuclideanSpace ℝ (Fin n),
      A.tikhonovObjective (A.linearResidual b x) (α ^ 2) (y - x) =
        ‖A.toEuclideanLin y - b‖ ^ 2 + α ^ 2 * ‖y - x‖ ^ 2 := fun y ↦ by
    rw [Matrix.tikhonovObjective_def, Matrix.linearResidual_def, map_sub]; congr 2; abel_nf
  have hrange : (Set.range fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖A.toEuclideanLin y - b‖ ^ 2 + α ^ 2 * ‖y - x‖ ^ 2) =
      Set.range (A.tikhonovObjective (A.linearResidual b x) (α ^ 2)) := by
    ext z; simp only [Set.mem_range, ← hobj]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y - x, hy⟩, fun ⟨δ, hδ⟩ ↦ ⟨δ + x, by simpa using hδ⟩⟩
  rw [hrange, ← hobj]; exact iteratedTikhonovStep_sub_isLeast_tikhonovObjective A b hα x

/-- **Equivalence between preconditioned Landweber and iterated Tikhonov (`\label{iterTik.}` &
`\label{preconLand}`)**: whenever `Mᵀ * M = Aᵀ * A + α ^ 2 • 1`, the iterates coincide. -/
theorem precondLandweberIterate_eq_iteratedTikhonovIterate {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (hM : Mᵀ * M = Aᵀ * A + α ^ 2 • 1) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    precondLandweberIterate A M b x₀ k = iteratedTikhonovIterate A b α x₀ k := by
  have hstep : ∀ x, precondLandweberStep A M b x = iteratedTikhonovStep A b α x := fun x ↦ by
    rw [precondLandweberStep_def, iteratedTikhonovStep_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, hM]
  induction k with
  | zero => rfl
  | succ k ih => rw [precondLandweberIterate_succ, iteratedTikhonovIterate_succ, ih, hstep]

/-- Fixed points of `iteratedTikhonovStep` (when `α ≠ 0`) are least-squares minimizers. -/
theorem iteratedTikhonovStep_eq_self_iff_isLeastSquaresSol {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hα : α ≠ 0) {x : EuclideanSpace ℝ (Fin n)} :
    iteratedTikhonovStep A b α x = x ↔ A.IsLeastSquaresSol b x := by
  have hunit : IsUnit (Aᵀ * A + α ^ 2 • 1) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one A (sq_pos_of_ne_zero hα)
  rw [iteratedTikhonovStep_def, add_eq_left, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
  exact inv_mul_transpose_toEuclideanLin_sub_eq_zero_iff hunit

/-- Explicit SVD-based Tikhonov preconditioner `M = diagonal (fun j ↦ √(σ j ^ 2 + α ^ 2)) * Vᵀ`,
matching `M = D Vᵀ` in Section `\label{sec:preconLand}`. -/
noncomputable def tikhonovPrecond {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)) * Vᵀ

theorem tikhonovPrecond_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → ℝ) (α : ℝ) :
    tikhonovPrecond V σ α = Matrix.diagonal (fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)) * Vᵀ := by rfl

/-- Extension of the `min m n` singular values of `D : Matrix.FullSVD m n` to `Fin n`. -/
def fullSingularValues {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin n) : ℝ :=
  if h : j.1 < m then D.s ⟨j.1, Nat.lt_min.2 ⟨h, j.2⟩⟩ else 0

theorem fullSingularValues_def {m n : ℕ} (D : Matrix.FullSVD m n) (j : Fin n) :
    fullSingularValues D j = if h : j.1 < m then D.s ⟨j.1, Nat.lt_min.2 ⟨h, j.2⟩⟩ else 0 := by rfl

@[simp, grind =] theorem fullSingularValues_of_lt {m n : ℕ} (D : Matrix.FullSVD m n) {j : Fin n}
    (hj : j.1 < m) : fullSingularValues D j = D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ := by
  rw [fullSingularValues_def, dite_eq_left hj]

@[simp, grind =] theorem fullSingularValues_of_ge {m n : ℕ} (D : Matrix.FullSVD m n) {j : Fin n}
    (hj : m ≤ j.1) : fullSingularValues D j = 0 := by
  rw [fullSingularValues_def, dite_eq_right (not_lt.mpr hj)]

/-- Invertibility of `tikhonovPrecond V σ α` when `α ≠ 0` and `V` is orthogonal. -/
theorem isUnit_tikhonovPrecond {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (σ : Fin n → ℝ) {α : ℝ} (hα : α ≠ 0) :
    IsUnit (tikhonovPrecond V σ α) := by
  have hdiag : IsUnit (Matrix.diagonal fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; intro j
    exact isUnit_iff_ne_zero.mpr
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα))).ne'
  have hVt : IsUnit Vᵀ :=
    isUnit_iff_exists_inv.mpr ⟨V, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV⟩
  rw [tikhonovPrecond_def]; exact hdiag.mul hVt

/-- Explicit inverse formula for `tikhonovPrecond V σ α`:
`(tikhonovPrecond V σ α)⁻¹ = V * diagonal (fun j ↦ (√(σ j ^ 2 + α ^ 2))⁻¹)`. -/
theorem inv_tikhonovPrecond {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (σ : Fin n → ℝ) {α : ℝ} (hα : α ≠ 0) :
    (tikhonovPrecond V σ α)⁻¹ =
      V * Matrix.diagonal (fun j ↦ (Real.sqrt (σ j ^ 2 + α ^ 2))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hdiag : Matrix.diagonal (fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)) *
      Matrix.diagonal (fun j ↦ (Real.sqrt (σ j ^ 2 + α ^ 2))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact mul_inv_cancel₀
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα))).ne'
  rw [tikhonovPrecond_def, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV, Matrix.one_mul, hdiag]

private lemma transpose_sigmaMatrix_mul_self {m n : ℕ} (D : Matrix.FullSVD m n) :
    D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal (fun j ↦ fullSingularValues D j ^ 2) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hi : i.1 < m
    · rw [fullSingularValues_of_lt D hi, Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, sq]
      · intro k _ hk; have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [fullSingularValues_of_ge D (not_lt.mp hi), zero_pow two_ne_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 ≠ i.1 := fun h ↦ hi (h ▸ k.2); simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.1 = i.1
    · have hij' : ¬ i.1 = j.1 := fun h ↦ hij (Fin.ext h)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hki, hij']
    · simp [Matrix.FullSVD.sigmaMatrix_apply, hki]

private lemma diagonal_sqrt_sq_eq {n : ℕ} (σ : Fin n → ℝ) (α : ℝ) :
    (Matrix.diagonal fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)) ^ 2 =
      Matrix.diagonal (fun j ↦ σ j ^ 2 + α ^ 2) := by
  rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext j; rw [← sq, Real.sq_sqrt (by positivity)]

/-- Unconditional normal matrix factorization `Mᵀ * M = V * D² * Vᵀ`. -/
theorem transpose_tikhonovPrecond_mul_self_eq_mul_sq {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ) (α : ℝ) :
    let D_diag := Matrix.diagonal fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)
    (tikhonovPrecond V σ α)ᵀ * tikhonovPrecond V σ α = V * D_diag ^ 2 * Vᵀ := by
  intro D_diag
  rw [tikhonovPrecond_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc D_diag, ← sq, Matrix.mul_assoc]

/-- **Repaired normal identity for the Tikhonov preconditioner (line 150–152 of
`LowPrecPIT_paper.tex`)**: `Mᵀ * M = D.V * D² * D.Vᵀ = Aᵀ * A + α ^ 2 • 1`. -/
theorem transpose_tikhonovPrecond_mul_self {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (α : ℝ) :
    let σ := fullSingularValues D
    let M := tikhonovPrecond D.V σ α
    let D_diag := Matrix.diagonal fun j ↦ Real.sqrt (σ j ^ 2 + α ^ 2)
    Mᵀ * M = D.V * D_diag ^ 2 * D.Vᵀ ∧ Mᵀ * M = Aᵀ * A + α ^ 2 • 1 := by
  intro σ M D_diag
  have hDfull := (Matrix.FullSVD.isFullSVD_def D A).mp hD
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hDfull.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDfull.2.1
  have hMsq : Mᵀ * M = D.V * D_diag ^ 2 * D.Vᵀ :=
    transpose_tikhonovPrecond_mul_self_eq_mul_sq D.V σ α
  have hAA : Aᵀ * A = D.V * Matrix.diagonal (fun j ↦ σ j ^ 2) * D.Vᵀ := by
    rw [hDfull.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc D.sigmaMatrixᵀ,
      transpose_sigmaMatrix_mul_self D]
  have hDsplit : D_diag ^ 2 =
      Matrix.diagonal (fun j ↦ σ j ^ 2) + α ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagonal_sqrt_sq_eq]; ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  refine ⟨hMsq, ?_⟩
  rw [hMsq, hDsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hVVt, hAA]

/-- `precondLandweberIterate` with `tikhonovPrecond` coincides with `iteratedTikhonovIterate`. -/
theorem precondLandweberIterate_tikhonovPrecond_eq_iteratedTikhonovIterate {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    precondLandweberIterate A (tikhonovPrecond D.V (fullSingularValues D) α) b x₀ k =
      iteratedTikhonovIterate A b α x₀ k :=
  precondLandweberIterate_eq_iteratedTikhonovIterate A
    (transpose_tikhonovPrecond_mul_self hD α).2 b x₀ k

private lemma isFullSVD_diag_fin_two {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    let D : Matrix.FullSVD 2 2 := ⟨1, fun j ↦ if j.1 = 0 then 1 else 1 / 2, V⟩
    D.IsFullSVD D.eval := by
  rw [Matrix.FullSVD.isFullSVD_def]
  refine ⟨OneMemClass.one_mem _, hV, ?_, ?_, rfl⟩
  · intro i; fin_cases i <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num

/-- **Counterexample to the line-150 transpose placement in `LowPrecPIT_paper.tex`**: there exist a
non-zero `2 × 2` matrix `A` with `‖A.toEuclideanLin.toContinuousLinearMap‖ = 1`, a full SVD
`D : Matrix.FullSVD 2 2` with `D.IsFullSVD A` and positive singular values `0 < D.s j`, and
`α = 1 > 0` with invertible `M = D_diag * D.Vᵀ` such that
`D.Vᵀ * D_diag ^ 2 * D.V ≠ Aᵀ * A + α ^ 2 • 1`, whereas
`Mᵀ * M = D.V * D_diag ^ 2 * D.Vᵀ = Aᵀ * A + α ^ 2 • 1`. -/
theorem exists_transpose_precond_sq_ne_tikhonovNormal :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.FullSVD 2 2) (α : ℝ),
      A ≠ 0 ∧ α ≠ 0 ∧ 0 < α ∧ D.IsFullSVD A ∧ (∀ j, 0 < D.s j) ∧
        ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
        let D_diag : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.diagonal fun j ↦ Real.sqrt (D.s j ^ 2 + α ^ 2)
        let M := tikhonovPrecond D.V (fullSingularValues D) α
        IsUnit M ∧
        D.Vᵀ * D_diag ^ 2 * D.V ≠ Aᵀ * A + α ^ 2 • 1 ∧
        Mᵀ * M = D.V * D_diag ^ 2 * D.Vᵀ ∧
        Mᵀ * M = Aᵀ * A + α ^ 2 • 1 := by
  let D : Matrix.FullSVD 2 2 := ⟨1, fun j ↦ if j.1 = 0 then 1 else 1 / 2, Matrix.givensFinTwo⟩
  have hV_mem : Matrix.givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr
      (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo)
  have hD : D.IsFullSVD D.eval := isFullSVD_diag_fin_two hV_mem
  have hnorm : ‖D.eval.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [← hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm (by decide)]; simp [D]
  have hA_ne : D.eval ≠ 0 := fun h0 ↦ by rw [h0] at hnorm; simp at hnorm
  have hfull_eq : fullSingularValues D = D.s := by ext j; fin_cases j <;> simp [D]
  have hid := transpose_tikhonovPrecond_mul_self hD 1
  dsimp only at hid; rw [hfull_eq] at hid
  refine ⟨D.eval, D, 1, hA_ne, one_ne_zero, one_pos, hD, fun j ↦ by fin_cases j <;> simp [D],
    hnorm, isUnit_tikhonovPrecond hV_mem _ one_ne_zero, ?_, hid.1, hid.2⟩
  intro hbad
  have hDsq : (Matrix.diagonal fun j : Fin 2 ↦ Real.sqrt (D.s j ^ 2 + (1 : ℝ) ^ 2)) ^ 2 =
      Matrix.diagonal (fun j : Fin 2 ↦ D.s j ^ 2 + 1) := by
    simpa only [one_pow] using diagonal_sqrt_sq_eq (fun j : Fin 2 ↦ D.s j) 1
  have h01 := congrFun (congrFun hbad 0) 1
  rw [← hid.2, hid.1, hDsq] at h01
  simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Matrix.givensFinTwo_def, Matrix.of_apply] at h01
  norm_num at h01

/-- **Unconditional non-vacuity witness** for the Section 2 compact-SVD, discrete Landweber, and
Tikhonov-preconditioning hypothesis bundle on a non-zero `2 × 2` matrix with distinct positive
singular values `1` and `1 / 2`. -/
theorem exists_section2_compactSVD_landweber_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D_full : Matrix.FullSVD 2 2)
      (D : Matrix.CompactSVD 2 2 (min 2 2)) (b : EuclideanSpace ℝ (Fin 2))
      (zeta α : ℝ),
      A ≠ 0 ∧ D_full.IsFullSVD A ∧ D.IsOrderedThinSVD A ∧
        (∀ j : Fin (min 2 2), 0 < D.s j) ∧
        ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
        0 < zeta ∧ zeta ≤ (D.s ⟨0, by decide⟩ ^ 2)⁻¹ ∧ 0 < α ∧
        IsUnit (tikhonovPrecond D_full.V (fullSingularValues D_full) α) ∧
        landweberIterate A b zeta 0 1 =
          svdFilteredSol D b (fun j ↦ landweberFilter (D.s j) zeta 1) ∧
        precondLandweberIterate A
            (tikhonovPrecond D_full.V (fullSingularValues D_full) α) b 0 1 =
          iteratedTikhonovIterate A b α 0 1 := by
  let D_full : Matrix.FullSVD 2 2 := ⟨1, fun j ↦ if j.1 = 0 then 1 else 1 / 2, 1⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := D_full.eval
  let D : Matrix.CompactSVD 2 2 (min 2 2) := D_full.toThin
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have hD_full : D_full.IsFullSVD A := isFullSVD_diag_fin_two (OneMemClass.one_mem _)
  have hD : D.IsOrderedThinSVD A := hD_full.toOrderedThinSVD
  have hs : ∀ j : Fin (min 2 2), 0 < D.s j := fun j ↦ by fin_cases j <;> simp [D, D_full]
  have hnorm : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [← hD.singularValues_zero_eq_l2_opNorm (by decide)]; simp [D, D_full]
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0] at hnorm; simp at hnorm
  have hzeta_le : (1 : ℝ) ≤ (D.s ⟨0, by decide⟩ ^ 2)⁻¹ := by simp [D, D_full]
  exact ⟨A, D_full, D, b, 1, 1, hA_ne, hD_full, hD, hs, hnorm, zero_lt_one, hzeta_le,
    zero_lt_one, isUnit_tikhonovPrecond hD_full.2.1 _ one_ne_zero,
    landweberIterate_one_eq_svdFilteredSol hD.1 hs b 1,
    precondLandweberIterate_tikhonovPrecond_eq_iteratedTikhonovIterate hD_full b 1 0 1⟩

end PreconditionedLandweber

end Papers.arxiv_2512_00669
