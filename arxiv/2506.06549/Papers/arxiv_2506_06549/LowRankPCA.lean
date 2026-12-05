module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Statistics.Whitening.Procedures
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Streaming Rank-$k$ PCA and Low-Rank GeoClip Algorithm

Formalization of rectangular low-rank geometry-aware clipping transformations, streaming rank-$k$
PCA covariance updates via compact singular value decomposition, exact covariance recovery when
the updated matrix has rank at most $k$, and the low-rank GeoClip trajectory and projection
invariants.

## Main declarations

- `Papers.arxiv_2506_06549.lowRankTransform`,
  `Papers.arxiv_2506_06549.lowRankTransformInv`,
  `Papers.arxiv_2506_06549.lowRankTransform_mul_inv`,
  `Papers.arxiv_2506_06549.lowRankTransformInv_mul_eq`,
  `Papers.arxiv_2506_06549.lowRankTransformInv_mul_isSymm`,
  `Papers.arxiv_2506_06549.lowRankTransformInv_mul_idemp`,
  `Papers.arxiv_2506_06549.trace_lowRankTransformInv_mul`,
  `Papers.arxiv_2506_06549.opNorm_lowRankTransform_le`,
  `Papers.arxiv_2506_06549.frobenius_lowRankTransform_le`,
  `Papers.arxiv_2506_06549.opNorm_lowRankTransformInv_le`, and
  `Papers.arxiv_2506_06549.frobenius_lowRankTransformInv_le`: rectangular low-rank clipping and
  back-projection transforms with right-inverse, orthogonal-projector, and operator/Frobenius norm
  bounds.
- `Papers.arxiv_2506_06549.pcaAugMatrix`, `Papers.arxiv_2506_06549.pcaSqrtFactor`,
  `Papers.arxiv_2506_06549.pcaSqrtFactor_mul_transpose`,
  `Papers.arxiv_2506_06549.streamingRankKPCA`,
  `Papers.arxiv_2506_06549.streamingRankKPCA_isOrthonormalCols`,
  `Papers.arxiv_2506_06549.streamingRankKPCA_eigenvalues_nonneg`,
  `Papers.arxiv_2506_06549.streamingRankKPCA_eigenvalues_antitone`,
  `Papers.arxiv_2506_06549.streamingRankKPCA_exact_of_singularValue_zero`,
  `Papers.arxiv_2506_06549.streamingRankKPCA_exact_of_rank_le`, and
  `Papers.arxiv_2506_06549.streamingRankKPCA_exact_of_eq`: streaming rank-$k$ PCA update
  and exact covariance reconstruction when rank is at most $k$.
- `Papers.arxiv_2506_06549.stdBasisCols`,
  `Papers.arxiv_2506_06549.GeoClipLowRankState`,
  `Papers.arxiv_2506_06549.geoClipLowRankInit`,
  `Papers.arxiv_2506_06549.geoClipLowRankStep`,
  `Papers.arxiv_2506_06549.geoClipLowRankRun`,
  `Papers.arxiv_2506_06549.geoClipLowRankRun_isOrthonormalCols_U`,
  `Papers.arxiv_2506_06549.geoClipLowRankRun_lam_pos`,
  `Papers.arxiv_2506_06549.geoClipLowRankRun_mul_inv`, and
  `Papers.arxiv_2506_06549.geoClipLowRankRun_inv_mul_proj_props`: low-rank GeoClip state
  transition and trajectory invariants under standard Lean axioms.

## Source correspondence

- `neurips_2025.tex`:
  - Section 3 (`\label{alg:rankkplus1}`, Eqs. (17)–(19)): streaming rank-$k$ PCA factorization and
    rank-one covariance update.
  - Appendix C (`\label{app:low-rank-pca}`, Eqs. (49)–(51)):
    complete low-rank PCA GeoClip algorithm and rectangular projection transforms.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2506_06549

/-! ### 1. Matrix conjugation and norm helpers -/

private lemma diagonal_transpose_mul_orth_diagonal {d k : ℕ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) (a b : Fin k → ℝ) :
    (Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b) =
      Matrix.diagonal (fun i ↦ a i * b i) := by
  have hd : Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i * b i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc (Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b)
    _ = Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b := by simp [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ a i * b i) := by
      rw [Matrix.isOrthonormalCols_iff.mp hU, mul_one, hd]

private lemma rect_diagonal_mul_diagonal_transpose {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (a b : Fin k → ℝ) :
    (U * Matrix.diagonal a) * (Matrix.diagonal b * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by
  have hd : Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i * b i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal a), hd, ← Matrix.mul_assoc]

private lemma trace_orth_conj_diagonal {d k : ℕ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) (a : Fin k → ℝ) :
    (U * Matrix.diagonal a * Uᵀ).trace = ∑ i : Fin k, a i := by
  calc (U * Matrix.diagonal a * Uᵀ).trace
    _ = (Uᵀ * U * Matrix.diagonal a).trace := Matrix.trace_mul_cycle U (Matrix.diagonal a) Uᵀ
    _ = ∑ i : Fin k, a i := by
      rw [Matrix.isOrthonormalCols_iff.mp hU, one_mul, Matrix.trace_diagonal]

open scoped Matrix.Norms.L2Operator in
private lemma l2OpNorm_of_isOrthonormalCols {d k : ℕ} [NeZero k] {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : ‖U‖ = 1 := by
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ = 1 := by simp
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.isOrthonormalCols_iff.mp hU, h1]
  nlinarith [norm_nonneg U]

private lemma sum_sqrt_Icc_bounds {d : ℕ} [NeZero d] (lam : Fin d → ℝ) (h₁ h₂ : ℝ)
    (hh₁ : 0 < h₁) (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hhi : ∀ i : Fin d, lam i ≤ h₂) :
    0 < ∑ i : Fin d, Real.sqrt (lam i) ∧
      (d : ℝ) * Real.sqrt h₁ ≤ ∑ i : Fin d, Real.sqrt (lam i) ∧
      ∑ i : Fin d, Real.sqrt (lam i) ≤ (d : ℝ) * Real.sqrt h₂ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  refine ⟨Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le hh₁ (hlo i))) hne, ?_, ?_⟩
  · calc (d : ℝ) * Real.sqrt h₁
      _ = ∑ _i : Fin d, Real.sqrt h₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, Real.sqrt (lam i) :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hlo i)
  · calc ∑ i : Fin d, Real.sqrt (lam i)
      _ ≤ ∑ _i : Fin d, Real.sqrt h₂ :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hhi i)
      _ = (d : ℝ) * Real.sqrt h₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 2. Rectangular low-rank geometry-aware clipping transforms -/

/-- Rectangular low-rank geometry-aware clipping transformation
`M = (γ / ∑ i, √(lam i))^{1/2} * diag((√√(lam i))⁻¹) * Uᵀ ∈ ℝ^{k × d}`. -/
noncomputable def lowRankTransform {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)) •
    (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ)

/-- Definitional expansion of `lowRankTransform`. -/
theorem lowRankTransform_def {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    lowRankTransform γ lam U =
      Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)) •
        (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ) := rfl

/-- Entrywise evaluation of `lowRankTransform`. -/
@[simp, grind =]
theorem lowRankTransform_apply {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (i : Fin k) (j : Fin d) :
    lowRankTransform γ lam U i j =
      Real.sqrt (γ / ∑ r : Fin k, Real.sqrt (lam r)) *
        ((Real.sqrt (Real.sqrt (lam i)))⁻¹ * U j i) := by simp [lowRankTransform]

/-- Rectangular low-rank inverse transformation
`M^{inv} = (γ / ∑ i, √(lam i))^{-1/2} * U * diag(√√(lam i)) ∈ ℝ^{d × k}`. -/
noncomputable def lowRankTransformInv {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  (Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)))⁻¹ •
    (U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i))))

/-- Definitional expansion of `lowRankTransformInv`. -/
theorem lowRankTransformInv_def {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    lowRankTransformInv γ lam U =
      (Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)))⁻¹ •
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i)))) := rfl

/-- Entrywise evaluation of `lowRankTransformInv`. -/
@[simp, grind =]
theorem lowRankTransformInv_apply {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (j : Fin k) :
    lowRankTransformInv γ lam U i j =
      (Real.sqrt (γ / ∑ r : Fin k, Real.sqrt (lam r)))⁻¹ *
        (U i j * Real.sqrt (Real.sqrt (lam j))) := by simp [lowRankTransformInv]

/-- Right-inverse identity `lowRankTransform γ lam U * lowRankTransformInv γ lam U = 1` in
`Matrix (Fin k) (Fin k) ℝ` when `U` has orthonormal columns, `lam > 0`, and `γ > 0`. -/
theorem lowRankTransform_mul_inv {d k : ℕ} [NeZero k] {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ : ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ i : Fin k, 0 < lam i) (hγ : 0 < γ) :
    lowRankTransform γ lam U * lowRankTransformInv γ lam U = 1 := by
  have hs : 0 < ∑ i : Fin k, Real.sqrt (lam i) :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hlam i)) ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
  rw [lowRankTransform, lowRankTransformInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (div_pos hγ hs)).ne', one_smul,
    diagonal_transpose_mul_orth_diagonal hU]
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hlam i))).ne']
  · simp [hij]

/-- Back-projection product `lowRankTransformInv γ lam U * lowRankTransform γ lam U = U * Uᵀ`
when `lam > 0` and `γ > 0`. -/
theorem lowRankTransformInv_mul_eq {d k : ℕ} {lam : Fin k → ℝ}
    (U : Matrix (Fin d) (Fin k) ℝ) {γ : ℝ} (hlam : ∀ i : Fin k, 0 < lam i) (hγ : 0 < γ) :
    lowRankTransformInv γ lam U * lowRankTransform γ lam U = U * Uᵀ := by
  by_cases hk0 : k = 0
  · subst hk0; ext i j; simp [lowRankTransform, lowRankTransformInv]
  · have hne_k : NeZero k := ⟨hk0⟩
    have hs : 0 < ∑ i : Fin k, Real.sqrt (lam i) :=
      Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hlam i)) ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
    rw [lowRankTransformInv, lowRankTransform, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (div_pos hγ hs)).ne', one_smul,
      rect_diagonal_mul_diagonal_transpose U]
    have h1 : (fun i ↦ Real.sqrt (Real.sqrt (lam i)) * (Real.sqrt (Real.sqrt (lam i)))⁻¹) =
        fun _ ↦ 1 := by
      ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hlam i))).ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- Symmetry of the back-projection matrix `M_inv * M`. -/
theorem lowRankTransformInv_mul_isSymm {d k : ℕ} (γ : ℝ) (lam : Fin k → ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    (lowRankTransformInv γ lam U * lowRankTransform γ lam U)ᵀ =
      lowRankTransformInv γ lam U * lowRankTransform γ lam U := by
  rw [lowRankTransformInv, lowRankTransform, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    rect_diagonal_mul_diagonal_transpose U, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Idempotence of the back-projection matrix `M_inv * M` when `U` has orthonormal columns,
`lam > 0`, and `γ > 0`. -/
theorem lowRankTransformInv_mul_idemp {d k : ℕ} {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ : ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ i : Fin k, 0 < lam i) (hγ : 0 < γ) :
    (lowRankTransformInv γ lam U * lowRankTransform γ lam U) *
      (lowRankTransformInv γ lam U * lowRankTransform γ lam U) =
      lowRankTransformInv γ lam U * lowRankTransform γ lam U := by
  rw [lowRankTransformInv_mul_eq U hlam hγ]
  calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]

/-- Trace of the back-projection matrix `(M_inv * M).trace = k` when `U` has orthonormal
columns, `lam > 0`, and `γ > 0`. -/
theorem trace_lowRankTransformInv_mul {d k : ℕ} {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ : ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ i : Fin k, 0 < lam i) (hγ : 0 < γ) :
    (lowRankTransformInv γ lam U * lowRankTransform γ lam U).trace = k := by
  rw [lowRankTransformInv_mul_eq U hlam hγ, Matrix.trace_mul_comm,
    Matrix.isOrthonormalCols_iff.mp hU, Matrix.trace_one, Fintype.card_fin]

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm bound on `lowRankTransform` when eigenvalues are bounded below by `h₁ > 0`. -/
theorem opNorm_lowRankTransform_le {d k : ℕ} [NeZero k] {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ h₁ : ℝ}
    (hU : U.IsOrthonormalCols) (hh₁ : 0 < h₁)
    (hlo : ∀ i : Fin k, h₁ ≤ lam i) (hγ : 0 < γ) :
    ‖(lowRankTransform γ lam U).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (γ / ((k : ℝ) * h₁)) := by
  suffices h : ‖lowRankTransform γ lam U‖ ≤ Real.sqrt (γ / ((k : ℝ) * h₁)) from h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hs_ge : (k : ℝ) * Real.sqrt h₁ ≤ ∑ i : Fin k, Real.sqrt (lam i) := by
    calc (k : ℝ) * Real.sqrt h₁
      _ = ∑ _i : Fin k, Real.sqrt h₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, Real.sqrt (lam i) :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hlo i)
  have hUt : ‖Uᵀ‖ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact l2OpNorm_of_isOrthonormalCols hU
  have hdiag : ‖(Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) :
      Matrix (Fin k) (Fin k) ℝ)‖ ≤ (Real.sqrt (Real.sqrt h₁))⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hh₁))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hlo i)))
  have hc : Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)) ≤
      Real.sqrt (γ / ((k : ℝ) * Real.sqrt h₁)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hγ.le
      (mul_pos hk_pos (Real.sqrt_pos.mpr hh₁)) hs_ge)
  rw [lowRankTransform, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)) *
        ‖Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ‖
    _ ≤ Real.sqrt (γ / ((k : ℝ) * Real.sqrt h₁)) * ((Real.sqrt (Real.sqrt h₁))⁻¹ * 1) := by
      have hmul := Matrix.l2_opNorm_mul
        (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹)) Uᵀ
      rw [hUt] at hmul
      exact mul_le_mul hc (hmul.trans (mul_le_mul_of_nonneg_right hdiag zero_le_one))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (γ / ((k : ℝ) * h₁)) := by
      rw [mul_one, ← Real.sqrt_inv, ← Real.sqrt_mul (div_nonneg hγ.le (by positivity))]
      congr 1; field_simp [(Real.sqrt_pos.mpr hh₁).ne', hk_pos.ne', hh₁.ne']
      rw [Real.sq_sqrt hh₁.le]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm bound on `lowRankTransform` when eigenvalues are bounded below by `h₁ > 0`. -/
theorem frobenius_lowRankTransform_le {d k : ℕ} [NeZero k] {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ h₁ : ℝ}
    (hU : U.IsOrthonormalCols) (hh₁ : 0 < h₁)
    (hlo : ∀ i : Fin k, h₁ ≤ lam i) (hγ : 0 < γ) :
    ‖lowRankTransform γ lam U‖ ≤ Real.sqrt (γ / h₁) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hs_ge : (k : ℝ) * Real.sqrt h₁ ≤ ∑ i : Fin k, Real.sqrt (lam i) := by
    calc (k : ℝ) * Real.sqrt h₁
      _ = ∑ _i : Fin k, Real.sqrt h₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, Real.sqrt (lam i) :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hlo i)
  have hs_pos : 0 < ∑ i : Fin k, Real.sqrt (lam i) :=
    lt_of_lt_of_le (mul_pos hk_pos (Real.sqrt_pos.mpr hh₁)) hs_ge
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (div_nonneg hγ.le hh₁.le), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹ *
      (Real.sqrt (Real.sqrt (lam i)))⁻¹) = Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) := by
    congr 1; funext i; rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg (lam i))]
  have hgram : (lowRankTransform γ lam U)ᵀ * lowRankTransform γ lam U =
      (γ / ∑ i : Fin k, Real.sqrt (lam i)) •
        (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) := by
    rw [lowRankTransform, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (div_nonneg hγ.le hs_pos.le), rect_diagonal_mul_diagonal_transpose U,
      hdiag]
  rw [hgram, Matrix.trace_smul, trace_orth_conj_diagonal hU, smul_eq_mul]
  have hsum_le : ∑ i : Fin k, (Real.sqrt (lam i))⁻¹ ≤ (k : ℝ) * (Real.sqrt h₁)⁻¹ := by
    calc ∑ i : Fin k, (Real.sqrt (lam i))⁻¹
      _ ≤ ∑ _i : Fin k, (Real.sqrt h₁)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ inv_anti₀ (Real.sqrt_pos.mpr hh₁) (Real.sqrt_le_sqrt (hlo i))
      _ = (k : ℝ) * (Real.sqrt h₁)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_h1_pos : 0 < (k : ℝ) * Real.sqrt h₁ := mul_pos hk_pos (Real.sqrt_pos.mpr hh₁)
  calc (γ / ∑ i : Fin k, Real.sqrt (lam i)) * ∑ i : Fin k, (Real.sqrt (lam i))⁻¹
    _ ≤ (γ / ((k : ℝ) * Real.sqrt h₁)) * ((k : ℝ) * (Real.sqrt h₁)⁻¹) :=
      mul_le_mul (div_le_div_of_nonneg_left hγ.le hk_h1_pos hs_ge) hsum_le
        (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
        (div_nonneg hγ.le hk_h1_pos.le)
    _ = γ / h₁ := by
      field_simp [(Real.sqrt_pos.mpr hh₁).ne', hk_pos.ne', hh₁.ne']; rw [Real.sq_sqrt hh₁.le]

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm bound on `lowRankTransformInv` when eigenvalues lie in `[h₁, h₂]`. -/
theorem opNorm_lowRankTransformInv_le {d k : ℕ} [NeZero k] {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ h₁ h₂ : ℝ}
    (hU : U.IsOrthonormalCols) (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (hlo : ∀ i : Fin k, h₁ ≤ lam i) (hhi : ∀ i : Fin k, lam i ≤ h₂) (hγ : 0 < γ) :
    ‖(lowRankTransformInv γ lam U).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((k : ℝ) * h₂ / γ) := by
  suffices h : ‖lowRankTransformInv γ lam U‖ ≤ Real.sqrt ((k : ℝ) * h₂ / γ) from h
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ h12
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  obtain ⟨_, _, hs_le⟩ := sum_sqrt_Icc_bounds lam h₁ h₂ hh₁ hlo hhi
  have hdiag : ‖(Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i))) :
      Matrix (Fin k) (Fin k) ℝ)‖ ≤ Real.sqrt (Real.sqrt h₂) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hhi i))
  have hc : (Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)))⁻¹ ≤
      Real.sqrt ((k : ℝ) * Real.sqrt h₂ / γ) := by
    rw [← Real.sqrt_inv, inv_div]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs_le hγ.le)
  rw [lowRankTransformInv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (γ / ∑ i : Fin k, Real.sqrt (lam i)))⁻¹ *
        ‖U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i)))‖
    _ ≤ Real.sqrt ((k : ℝ) * Real.sqrt h₂ / γ) * (1 * Real.sqrt (Real.sqrt h₂)) := by
      have hmul := Matrix.l2_opNorm_mul U (Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i))))
      rw [l2OpNorm_of_isOrthonormalCols hU] at hmul
      exact mul_le_mul hc (hmul.trans (mul_le_mul_of_nonneg_left hdiag zero_le_one))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((k : ℝ) * h₂ / γ) := by
      rw [one_mul, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hγ.ne']; rw [Real.sq_sqrt hh₂.le]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm bound on `lowRankTransformInv` when eigenvalues lie in `[h₁, h₂]`. -/
theorem frobenius_lowRankTransformInv_le {d k : ℕ} [NeZero k] {lam : Fin k → ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} {γ h₁ h₂ : ℝ}
    (hU : U.IsOrthonormalCols) (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (hlo : ∀ i : Fin k, h₁ ≤ lam i) (hhi : ∀ i : Fin k, lam i ≤ h₂) (hγ : 0 < γ) :
    ‖lowRankTransformInv γ lam U‖ ≤ (k : ℝ) * Real.sqrt (h₂ / γ) := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ h12
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  obtain ⟨hs_pos, _, hs_le⟩ := sum_sqrt_Icc_bounds lam h₁ h₂ hh₁ hlo hhi
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk_pos.le (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hh₂.le hγ.le), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i)) *
      Real.sqrt (Real.sqrt (lam i))) = Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
    congr 1; funext i; exact Real.mul_self_sqrt (Real.sqrt_nonneg (lam i))
  have hgram : (lowRankTransformInv γ lam U)ᵀ * lowRankTransformInv γ lam U =
      ((∑ i : Fin k, Real.sqrt (lam i)) / γ) • Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
    rw [lowRankTransformInv, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt (div_nonneg hγ.le hs_pos.le), inv_div,
      diagonal_transpose_mul_orth_diagonal hU, hdiag]
  rw [hgram, Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul]
  calc ((∑ i : Fin k, Real.sqrt (lam i)) / γ) * ∑ i : Fin k, Real.sqrt (lam i)
    _ ≤ ((k : ℝ) * Real.sqrt h₂ / γ) * ((k : ℝ) * Real.sqrt h₂) :=
      mul_le_mul (div_le_div_of_nonneg_right hs_le hγ.le) hs_le hs_pos.le
        (div_nonneg (mul_nonneg hk_pos.le (Real.sqrt_nonneg h₂)) hγ.le)
    _ = (k : ℝ) ^ 2 * (h₂ / γ) := by field_simp [hγ.ne']; rw [Real.sq_sqrt hh₂.le]

/-! ### 3. Streaming rank-k PCA and low-rank GeoClip -/

/-- Augmented matrix `[U | z] ∈ ℝ^{d × (k+1)}` formed by appending column `z` to `U`. -/
def pcaAugMatrix {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (z i) (fun j₀ ↦ U i j₀) j

/-- Definitional expansion of `pcaAugMatrix`. -/
theorem pcaAugMatrix_def {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    pcaAugMatrix U z = Matrix.of fun i j ↦ Fin.lastCases (z i) (fun j₀ ↦ U i j₀) j := rfl

@[simp, grind =]
theorem pcaAugMatrix_castSucc {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin k) :
    pcaAugMatrix U z i j.castSucc = U i j := by simp [pcaAugMatrix]

@[simp, grind =]
theorem pcaAugMatrix_last {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pcaAugMatrix U z i (Fin.last k) = z i := by simp [pcaAugMatrix]

/-- Weighted square-root factor `Z = [U | z] * diag(√(β₃ λ₁), ..., √(β₃ λₖ), √(1 - β₃))`
for streaming rank-`k` PCA. -/
noncomputable def pcaSqrtFactor {d k : ℕ} (β₃ : ℝ) (U : Matrix (Fin d) (Fin k) ℝ)
    (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (k + 1)) ℝ :=
  pcaAugMatrix U z *
    Matrix.diagonal (Fin.lastCases (Real.sqrt (1 - β₃)) (fun j ↦ Real.sqrt (β₃ * lam j)))

/-- Definitional expansion of `pcaSqrtFactor`. -/
theorem pcaSqrtFactor_def {d k : ℕ} (β₃ : ℝ) (U : Matrix (Fin d) (Fin k) ℝ)
    (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pcaSqrtFactor β₃ U lam z =
      pcaAugMatrix U z *
        Matrix.diagonal (Fin.lastCases (Real.sqrt (1 - β₃)) (fun j ↦ Real.sqrt (β₃ * lam j))) :=
  rfl

@[simp, grind =]
theorem pcaSqrtFactor_castSucc {d k : ℕ} (β₃ : ℝ) (U : Matrix (Fin d) (Fin k) ℝ)
    (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin k) :
    pcaSqrtFactor β₃ U lam z i j.castSucc = U i j * Real.sqrt (β₃ * lam j) := by
  simp [pcaSqrtFactor, Matrix.mul_diagonal]

@[simp, grind =]
theorem pcaSqrtFactor_last {d k : ℕ} (β₃ : ℝ) (U : Matrix (Fin d) (Fin k) ℝ)
    (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pcaSqrtFactor β₃ U lam z i (Fin.last k) = z i * Real.sqrt (1 - β₃) := by
  simp [pcaSqrtFactor, Matrix.mul_diagonal]

/-- Exact rank-one covariance update identity:
`pcaSqrtFactor β₃ U lam z * (pcaSqrtFactor β₃ U lam z)ᵀ =
  β₃ • (U * diag(lam) * Uᵀ) + (1 - β₃) • (z ⊗ z)`
for `0 ≤ β₃ ≤ 1` and `0 ≤ lam`. -/
theorem pcaSqrtFactor_mul_transpose {d k : ℕ} {β₃ : ℝ} (hβ₃_nonneg : 0 ≤ β₃) (hβ₃_le : β₃ ≤ 1)
    (U : Matrix (Fin d) (Fin k) ℝ) {lam : Fin k → ℝ} (hlam : ∀ i : Fin k, 0 ≤ lam i)
    (z : EuclideanSpace ℝ (Fin d)) :
    pcaSqrtFactor β₃ U lam z * (pcaSqrtFactor β₃ U lam z)ᵀ =
      β₃ • (U * Matrix.diagonal lam * Uᵀ) + (1 - β₃) • Matrix.vecMulVec z.ofLp z.ofLp := by
  have hmul : ∀ r j, (U * Matrix.diagonal lam) r j = U r j * lam j := fun r j ↦ by
    simp [Matrix.mul_diagonal]
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply, pcaSqrtFactor_castSucc, pcaSqrtFactor_last,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, hmul,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : Real.sqrt (β₃ * lam j) * Real.sqrt (β₃ * lam j) = β₃ * lam j :=
      Real.mul_self_sqrt (mul_nonneg hβ₃_nonneg (hlam j))
    calc (U r j * Real.sqrt (β₃ * lam j)) * (U c j * Real.sqrt (β₃ * lam j))
      _ = U r j * U c j * (Real.sqrt (β₃ * lam j) * Real.sqrt (β₃ * lam j)) := by ring
      _ = U r j * U c j * (β₃ * lam j) := by rw [hsq]
      _ = β₃ * (U r j * lam j * U c j) := by ring
  · have hsq : Real.sqrt (1 - β₃) * Real.sqrt (1 - β₃) = 1 - β₃ :=
      Real.mul_self_sqrt (sub_nonneg.mpr hβ₃_le)
    calc (z r * Real.sqrt (1 - β₃)) * (z c * Real.sqrt (1 - β₃))
      _ = (Real.sqrt (1 - β₃) * Real.sqrt (1 - β₃)) * (z r * z c) := by ring
      _ = (1 - β₃) * (z.ofLp r * z.ofLp c) := by rw [hsq]

/-- Streaming rank-`k` PCA update: extracts the top `k` left singular vectors and squared
singular values of `pcaSqrtFactor β₃ U lam z` via `Matrix.canonicalFullSVD`. -/
noncomputable def streamingRankKPCA {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin k) ℝ × (Fin k → ℝ) :=
  let svd := Matrix.canonicalFullSVD (pcaSqrtFactor β₃ U lam z)
  (svd.U.submatrix id (Fin.castLE hk),
   fun i : Fin k ↦ svd.s (Fin.castLE (le_min hk (Nat.le_succ k)) i) ^ 2)

/-- Definitional expansion of `streamingRankKPCA`. -/
theorem streamingRankKPCA_def {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    streamingRankKPCA hk β₃ U lam z =
      let svd := Matrix.canonicalFullSVD (pcaSqrtFactor β₃ U lam z)
      (svd.U.submatrix id (Fin.castLE hk),
       fun i : Fin k ↦ svd.s (Fin.castLE (le_min hk (Nat.le_succ k)) i) ^ 2) := rfl

/-- The updated basis returned by `streamingRankKPCA` has orthonormal columns. -/
theorem streamingRankKPCA_isOrthonormalCols {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (streamingRankKPCA hk β₃ U lam z).1.IsOrthonormalCols := by
  let svd := Matrix.canonicalFullSVD (pcaSqrtFactor β₃ U lam z)
  have hU := (Matrix.isFullSVD_canonicalFullSVD (pcaSqrtFactor β₃ U lam z)).1
  have hUgram : svd.Uᵀ * svd.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  rw [streamingRankKPCA_def, Matrix.isOrthonormalCols_iff]
  ext a b
  have hab : (svd.Uᵀ * svd.U) (Fin.castLE hk a) (Fin.castLE hk b) =
      (1 : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hk a) (Fin.castLE hk b) :=
    congrFun (congrFun hUgram _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- The updated eigenvalues returned by `streamingRankKPCA` are nonnegative. -/
theorem streamingRankKPCA_eigenvalues_nonneg {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    0 ≤ (streamingRankKPCA hk β₃ U lam z).2 i := sq_nonneg _

/-- The updated eigenvalues returned by `streamingRankKPCA` are ordered in nonincreasing order. -/
theorem streamingRankKPCA_eigenvalues_antitone {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Antitone (streamingRankKPCA hk β₃ U lam z).2 := by
  have h_svd := Matrix.isFullSVD_canonicalFullSVD (pcaSqrtFactor β₃ U lam z)
  intro i j hij
  exact pow_le_pow_left₀ (h_svd.2.2.1 _) (h_svd.2.2.2.1 hij) 2

/-- Exact covariance reconstruction when the `k`-th singular value of `pcaSqrtFactor β₃ U lam z`
vanishes (`singularValues k = 0`): `U_new * diag(lam_new) * U_newᵀ = Z * Zᵀ`. -/
theorem streamingRankKPCA_exact_of_singularValue_zero {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (hs : (Matrix.toEuclideanLin (pcaSqrtFactor β₃ U lam z)).singularValues k = 0) :
    (streamingRankKPCA hk β₃ U lam z).1 *
        Matrix.diagonal (streamingRankKPCA hk β₃ U lam z).2 *
        (streamingRankKPCA hk β₃ U lam z).1ᵀ =
      pcaSqrtFactor β₃ U lam z * (pcaSqrtFactor β₃ U lam z)ᵀ := by
  let Z := pcaSqrtFactor β₃ U lam z
  let svd := Matrix.canonicalFullSVD Z
  have h_svd : svd.IsFullSVD Z := Matrix.isFullSVD_canonicalFullSVD Z
  have hV : svd.Vᵀ * svd.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp h_svd.2.1
  have hZZ : Z * Zᵀ = svd.U * (svd.sigmaMatrix * svd.sigmaMatrixᵀ) * svd.Uᵀ := by
    rw [h_svd.2.2.2.2]
    calc (svd.U * svd.sigmaMatrix * svd.Vᵀ) * (svd.U * svd.sigmaMatrix * svd.Vᵀ)ᵀ
      _ = svd.U * svd.sigmaMatrix * (svd.Vᵀ * svd.V) * svd.sigmaMatrixᵀ * svd.Uᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = svd.U * (svd.sigmaMatrix * svd.sigmaMatrixᵀ) * svd.Uᵀ := by
        rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hss : ∀ a b : Fin d, (svd.sigmaMatrix * svd.sigmaMatrixᵀ) a b =
      if h : a = b ∧ a.1 < k then (streamingRankKPCA hk β₃ U lam z).2 ⟨a.1, h.2⟩ else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hak : a.1 < k
      · rw [dite_eq_left ⟨rfl, hak⟩]
        let j₀ : Fin (k + 1) := ⟨a.1, lt_trans hak (Nat.lt_succ_self k)⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
          split_ifs with h
          · change svd.s _ * svd.s _ = svd.s _ ^ 2; exact (sq _).symm
          · exact absurd rfl h
        · intro j _ hj
          have hne : a.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rw [dite_eq_right (fun h ↦ hak h.2)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases haj : a.1 = j.1
        · have ha_lt : a.1 < min d (k + 1) := Nat.lt_min.2 ⟨a.2, haj ▸ j.2⟩
          have hzero : svd.s ⟨a.1, ha_lt⟩ = 0 := by
            rw [h_svd.singularValues_eq ⟨a.1, ha_lt⟩]
            exact le_antisymm
              (hs ▸ (Matrix.toEuclideanLin Z).singularValues_antitone (Nat.le_of_not_lt hak))
              ((Matrix.toEuclideanLin Z).singularValues_nonneg a.1)
          simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left haj]
          have hidx_eq :
              (⟨a.1, Nat.lt_min.2 ⟨a.2, haj ▸ j.2⟩⟩ : Fin (min d (k + 1))) = ⟨a.1, ha_lt⟩ := rfl
          rw [hidx_eq, hzero, zero_mul]
        · simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, haj]
    · rw [dite_eq_right (fun h ↦ hab h.1)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases haj : a.1 = j.1
      · have hbj : b.1 ≠ j.1 := fun h ↦ hab (Fin.ext (haj.trans h.symm))
        simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, hbj]
      · simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, haj]
  rw [hZZ]; ext r c; rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ x : Fin d, (svd.U * (svd.sigmaMatrix * svd.sigmaMatrixᵀ)) r x * svd.Uᵀ x c =
      ∑ a : Fin d, svd.U r a * (svd.sigmaMatrix * svd.sigmaMatrixᵀ) a a * svd.U c a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [Matrix.transpose_apply]
    · intro b _ hba
      simp [show (svd.sigmaMatrix * svd.sigmaMatrixᵀ) b a = 0 by
        rw [hss b a, dite_eq_right (fun h ↦ hba h.1)]]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h1]
  refine Finset.sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn
    (fun j _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ ha
    have hak : ¬ a.1 < k := fun hlt ↦ ha ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hss a a, dite_eq_right (fun h ↦ hak h.2)]; simp
  · intro j _
    rw [hss (Fin.castLE hk j) (Fin.castLE hk j), dite_eq_left ⟨rfl, j.2⟩]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- Exact covariance reconstruction in `streamingRankKPCA` whenever
`(pcaSqrtFactor β₃ U lam z).rank ≤ k` (in particular whenever `k = d`). -/
theorem streamingRankKPCA_exact_of_rank_le {d k : ℕ} (hk : k ≤ d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (hrank : (pcaSqrtFactor β₃ U lam z).rank ≤ k) :
    (streamingRankKPCA hk β₃ U lam z).1 *
        Matrix.diagonal (streamingRankKPCA hk β₃ U lam z).2 *
        (streamingRankKPCA hk β₃ U lam z).1ᵀ =
      pcaSqrtFactor β₃ U lam z * (pcaSqrtFactor β₃ U lam z)ᵀ := by
  have hs : (Matrix.toEuclideanLin (pcaSqrtFactor β₃ U lam z)).singularValues k = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hrank
  exact streamingRankKPCA_exact_of_singularValue_zero hk β₃ U lam z hs

/-- Exact covariance reconstruction in `streamingRankKPCA` when `k = d`. -/
theorem streamingRankKPCA_exact_of_eq {d k : ℕ} (hkd : k = d) (β₃ : ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (streamingRankKPCA hkd.le β₃ U lam z).1 *
        Matrix.diagonal (streamingRankKPCA hkd.le β₃ U lam z).2 *
        (streamingRankKPCA hkd.le β₃ U lam z).1ᵀ =
      pcaSqrtFactor β₃ U lam z * (pcaSqrtFactor β₃ U lam z)ᵀ := by
  refine streamingRankKPCA_exact_of_rank_le hkd.le β₃ U lam z ?_
  calc (pcaSqrtFactor β₃ U lam z).rank
    _ ≤ Fintype.card (Fin d) := (pcaSqrtFactor β₃ U lam z).rank_le_card_height
    _ = d := Fintype.card_fin d
    _ = k := hkd.symm

/-- Matrix `U₀ = [e₁, ..., e_k] ∈ ℝ^{d × k}` whose columns are the first `k` standard basis
vectors of `ℝ^d`. -/
def stdBasisCols (d k : ℕ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `stdBasisCols`. -/
theorem stdBasisCols_def (d k : ℕ) :
    stdBasisCols d k = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := rfl

@[simp, grind =]
theorem stdBasisCols_apply (d k : ℕ) (i : Fin d) (j : Fin k) :
    stdBasisCols d k i j = if i.1 = j.1 then 1 else 0 := rfl

/-- For `k ≤ d`, the first `k` standard basis columns form an orthonormal-column matrix
`U₀ᵀ * U₀ = 1`. -/
theorem stdBasisCols_isOrthonormalCols {d k : ℕ} (hk : k ≤ d) :
    (stdBasisCols d k).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; rw [Matrix.mul_apply]
  let ia : Fin d := ⟨a.1, lt_of_lt_of_le a.2 hk⟩
  rw [Finset.sum_eq_single ia]
  · simp only [Matrix.transpose_apply, stdBasisCols_apply, ia, ↓reduceIte, one_mul,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  · intro i _ hi
    simp [Matrix.transpose_apply, stdBasisCols_apply, show i.1 ≠ a.1 from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ ia) h

/-- State of low-rank PCA GeoClip at iteration `t`. -/
@[ext]
structure GeoClipLowRankState (d k : ℕ) where
  /-- Current model parameter vector in `ℝ^d`. -/
  θ : EuclideanSpace ℝ (Fin d)
  /-- Running exponential moving average of privatized gradients in `ℝ^d`. -/
  a : EuclideanSpace ℝ (Fin d)
  /-- Current rank-`k` orthonormal eigenvector matrix in `ℝ^{d × k}`. -/
  U : Matrix (Fin d) (Fin k) ℝ
  /-- Current vector of `k` approximate covariance eigenvalues. -/
  lam : Fin k → ℝ
  /-- Forward low-rank clipping transformation matrix in `ℝ^{k × d}`. -/
  M : Matrix (Fin k) (Fin d) ℝ
  /-- Inverse low-rank back-projection transformation matrix in `ℝ^{d × k}`. -/
  M_inv : Matrix (Fin d) (Fin k) ℝ

/-- Initial state `geoClipLowRankInit k γ θ₀` of low-rank PCA GeoClip with `a₀ = 0`,
`U₀ = [e₁, ..., e_k]`, `Λ₀ = I_k`, `M₀ = (γ / k)^{1/2} Λ₀^{-1/4} U₀ᵀ`, and
`M₀^{inv} = (γ / k)^{-1/2} U₀ Λ₀^{1/4}`. -/
@[simps]
noncomputable def geoClipLowRankInit {d : ℕ} (k : ℕ) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    GeoClipLowRankState d k :=
  ⟨θ₀, 0, stdBasisCols d k, fun _ ↦ 1,
   lowRankTransform γ (fun _ ↦ 1) (stdBasisCols d k),
   lowRankTransformInv γ (fun _ ↦ 1) (stdBasisCols d k)⟩

/-- Definitional expansion of `geoClipLowRankInit`. -/
theorem geoClipLowRankInit_def {d : ℕ} (k : ℕ) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    geoClipLowRankInit k γ θ₀ =
      ⟨θ₀, 0, stdBasisCols d k, fun _ ↦ 1,
       lowRankTransform γ (fun _ ↦ 1) (stdBasisCols d k),
       lowRankTransformInv γ (fun _ ↦ 1) (stdBasisCols d k)⟩ := rfl

/-- Single iteration step of low-rank PCA GeoClip given stochastic gradient `g ∈ ℝ^d` and
low-dimensional injected noise vector `noise ∈ ℝ^k`. -/
@[simps]
noncomputable def geoClipLowRankStep {d k : ℕ} (hk : k ≤ d) (η h₁ h₂ β₁ β₃ γ : ℝ)
    (st : GeoClipLowRankState d k) (g : EuclideanSpace ℝ (Fin d))
    (noise : EuclideanSpace ℝ (Fin k)) : GeoClipLowRankState d k :=
  let ω := st.M.toEuclideanLin (g - st.a)
  let g_tilde := st.M_inv.toEuclideanLin ((max 1 ‖ω‖)⁻¹ • ω + noise) + st.a
  let a_next := β₁ • st.a + (1 - β₁) • g_tilde
  let pca := streamingRankKPCA hk β₃ st.U st.lam (g_tilde - a_next)
  let lam_clamped := fun i ↦ max h₁ (min h₂ (pca.2 i))
  ⟨st.θ - η • g_tilde, a_next, pca.1, lam_clamped,
   lowRankTransform γ lam_clamped pca.1, lowRankTransformInv γ lam_clamped pca.1⟩

/-- Definitional expansion of `geoClipLowRankStep`. -/
theorem geoClipLowRankStep_def {d k : ℕ} (hk : k ≤ d) (η h₁ h₂ β₁ β₃ γ : ℝ)
    (st : GeoClipLowRankState d k) (g : EuclideanSpace ℝ (Fin d))
    (noise : EuclideanSpace ℝ (Fin k)) :
    geoClipLowRankStep hk η h₁ h₂ β₁ β₃ γ st g noise =
      let ω := st.M.toEuclideanLin (g - st.a)
      let ω_bar := (max 1 ‖ω‖)⁻¹ • ω
      let ω_tilde := ω_bar + noise
      let g_tilde := st.M_inv.toEuclideanLin ω_tilde + st.a
      let a_next := β₁ • st.a + (1 - β₁) • g_tilde
      let pca := streamingRankKPCA hk β₃ st.U st.lam (g_tilde - a_next)
      let lam_clamped := fun i ↦ max h₁ (min h₂ (pca.2 i))
      ⟨st.θ - η • g_tilde, a_next, pca.1, lam_clamped,
       lowRankTransform γ lam_clamped pca.1, lowRankTransformInv γ lam_clamped pca.1⟩ := rfl

/-- Low-rank PCA GeoClip trajectory `t ↦ st_t` driven by per-sample gradient oracle `gradF`,
sample index schedule `idx`, and `k`-dimensional noise sequence `noise`. -/
noncomputable def geoClipLowRankRun {d k : ℕ} {ι : Type*} (hk : k ≤ d)
    (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η h₁ h₂ β₁ β₃ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (idx : ℕ → ι) (noise : ℕ → EuclideanSpace ℝ (Fin k)) : ℕ → GeoClipLowRankState d k
  | 0 => geoClipLowRankInit k γ θ₀
  | t + 1 =>
      let st := geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t
      geoClipLowRankStep hk η h₁ h₂ β₁ β₃ γ st (gradF (idx t) st.θ) (noise t)

section LowRankRun

variable {d k : ℕ} {ι : Type*} (hk : k ≤ d)
  (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (η h₁ h₂ β₁ β₃ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
  (idx : ℕ → ι) (noise : ℕ → EuclideanSpace ℝ (Fin k))

@[simp, grind =]
theorem geoClipLowRankRun_zero :
    geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise 0 = geoClipLowRankInit k γ θ₀ := rfl

@[simp, grind =]
theorem geoClipLowRankRun_succ (t : ℕ) :
    geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise (t + 1) =
      let st := geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t
      geoClipLowRankStep hk η h₁ h₂ β₁ β₃ γ st (gradF (idx t) st.θ) (noise t) := rfl

/-- Along `geoClipLowRankRun`, the basis matrix `U_t` has orthonormal columns for all `t`. -/
theorem geoClipLowRankRun_isOrthonormalCols_U (t : ℕ) :
    (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).U.IsOrthonormalCols := by
  rcases t with _ | t
  · exact stdBasisCols_isOrthonormalCols hk
  · rw [geoClipLowRankRun_succ, geoClipLowRankStep_U]
    exact streamingRankKPCA_isOrthonormalCols hk _ _ _ _

/-- Along `geoClipLowRankRun`, all stored eigenvalues `lam_t i` are strictly positive for
all `t`. -/
theorem geoClipLowRankRun_lam_pos (hh₁ : 0 < h₁) (t : ℕ) (i : Fin k) :
    0 < (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).lam i := by
  rcases t with _ | t
  · exact zero_lt_one
  · rw [geoClipLowRankRun_succ, geoClipLowRankStep_lam]
    exact lt_of_lt_of_le hh₁ (le_max_left h₁ _)

private lemma geoClipLowRankRun_M_eq (t : ℕ) :
    (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M =
      lowRankTransform γ (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).lam
        (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).U := by
  rcases t with _ | t <;> rfl

private lemma geoClipLowRankRun_M_inv_eq (t : ℕ) :
    (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M_inv =
      lowRankTransformInv γ (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).lam
        (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).U := by
  rcases t with _ | t <;> rfl

/-- Along `geoClipLowRankRun`, `M_t * M_inv_t = 1` in `Matrix (Fin k) (Fin k) ℝ` for all `t`. -/
theorem geoClipLowRankRun_mul_inv [NeZero k] (hh₁ : 0 < h₁) (hγ : 0 < γ) (t : ℕ) :
    (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M *
      (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M_inv = 1 := by
  rw [geoClipLowRankRun_M_eq, geoClipLowRankRun_M_inv_eq]
  exact lowRankTransform_mul_inv
    (geoClipLowRankRun_isOrthonormalCols_U hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t)
    (geoClipLowRankRun_lam_pos hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise hh₁ t) hγ

/-- Along `geoClipLowRankRun`, the back-projection matrix `M_inv_t * M_t` is symmetric, idempotent,
and has trace `k` for all `t`. -/
theorem geoClipLowRankRun_inv_mul_proj_props (hh₁ : 0 < h₁) (hγ : 0 < γ) (t : ℕ) :
    let P := (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M_inv *
      (geoClipLowRankRun hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t).M
    Pᵀ = P ∧ P * P = P ∧ P.trace = k := by
  have hU := geoClipLowRankRun_isOrthonormalCols_U hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise t
  have hlam := geoClipLowRankRun_lam_pos hk gradF η h₁ h₂ β₁ β₃ γ θ₀ idx noise hh₁ t
  dsimp only
  rw [geoClipLowRankRun_M_eq, geoClipLowRankRun_M_inv_eq]
  exact ⟨lowRankTransformInv_mul_isSymm _ _ _,
    lowRankTransformInv_mul_idemp hU hlam hγ, trace_lowRankTransformInv_mul hU hlam hγ⟩
end LowRankRun
end Papers.arxiv_2506_06549
