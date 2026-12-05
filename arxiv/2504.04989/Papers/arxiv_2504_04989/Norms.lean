module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Papers.arxiv_2504_04989.BlockTensors

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor Frobenius Norm, Spectral Norm, and DFT Diagonalization Bridge

Builds the paper-specific norm, DFT diagonalization, and Pythagorean identities of
`arXiv:2504.04989` directly on `Matrix.tFrobInner`, `Matrix.tFrobNormSq`, `Matrix.tFrobNorm`,
`Matrix.tCirc`, `Matrix.blockDiagRect`, `Matrix.posDFTMatrix`, `Matrix.dftMatrix`, and
`Matrix.l2OpNorm` under standard Lean axioms.

## Main declarations

1. **Frobenius norm extensions, Eq. `(2)`, and Lemma 14**:
   `tFrobNormSq_neg`, `tFrobNormSq_smul`, `tFrobNorm_neg`, `tFrobNorm_smul`,
   `tFrobNorm_tTranspose`, `tFrobNorm_add_le`, `tFrobNorm_tMul_isTOrthonormalCols_left`,
   `tFrobNormSq_tMul_isTOrthogonal_right`, `tFrobNorm_tMul_isTOrthogonal_right`,
   `tFrobNorm_eq_inv_sqrt_mul_frobenius_blockDiagRect`,
   `tFrobNormSq_add_of_tTranspose_tMul_eq_zero`, `tFrobNormSq_add_of_tMul_tTranspose_eq_zero`.
2. **Tensor spectral norm, DFT bridge, and Lemmas 2, 6, 7**:
   `tSpectralNorm`, `tFft_neg_eq_blockCirculantFreq`, `tFftReal_neg_eq_blockCirculantFreq`,
   `dftMatrix_kronecker_mul_tCirc_mul_conjTranspose`,
   `tSpectralNorm_eq_l2OpNorm_blockDiagRect_tFftReal`, `l2OpNorm_tFftReal_le_tSpectralNorm`,
   `tSpectralNorm_tMul_le`, `tSpectralNorm_tMul_isTOrthonormalCols_left`,
   `tSpectralNorm_tMul_isTOrthogonal_left`, `tSpectralNorm_tMul_isTOrthogonal_right`,
   `tSpectralNorm_tMul_isTOrthogonal`, `tSpectralNorm_sq_eq_tTranspose_tMul_self`,
   `tSpectralNorm_sq_eq_tMul_tTranspose_self`.

## Source correspondence

- `elsarticle-template-num.tex`:
  - Definition 5 (, lines 268--275): `Matrix.tFrobNorm`, `tSpectralNorm`.
  - Equation `(2)` (, line 277):
    `Matrix.tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal`,
    `tFrobNorm_eq_inv_sqrt_mul_frobenius_blockDiagRect`.
  - Lemma 2 (, line 280): `tSpectralNorm_tMul_le`.
  - Lemma 6 (, line 524): `tSpectralNorm_tMul_isTOrthogonal`.
  - Lemma 7 (, line 536): `tSpectralNorm_sq_eq_tTranspose_tMul_self`,
    `tSpectralNorm_sq_eq_tMul_tTranspose_self`.
  - Lemma 14 (, line 752): `tFrobNormSq_add_of_tTranspose_tMul_eq_zero`,
    `tFrobNormSq_add_of_tMul_tTranspose_eq_zero`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2504_04989

private lemma tCirc_eq_blockCirculant {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    Matrix.tCirc X = Matrix.blockCirculant X := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.tCirc_apply, Matrix.blockCirculant_apply]

private lemma tCirc_tComplexOfReal {n₁ n₂ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tCirc (Matrix.tComplexOfReal X) = (Matrix.tCirc X).map Complex.ofReal := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.tCirc_apply, Matrix.tComplexOfReal_apply]

/-! ### 1. Frobenius norm extensions, Eq. `(2)`, and Lemma 14 -/

@[simp]
theorem tFrobNormSq_neg {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNormSq (-X) = Matrix.tFrobNormSq X := by
  simp [Matrix.tFrobNormSq_def, Matrix.tFrobInner_def]

theorem tFrobNormSq_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNormSq (c • X) = c ^ 2 * Matrix.tFrobNormSq X := by
  simp only [Matrix.tFrobNormSq_def, Matrix.tFrobInner_def, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem tFrobNorm_neg {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNorm (-X) = Matrix.tFrobNorm X := by
  rw [Matrix.tFrobNorm_def, tFrobNormSq_neg, Matrix.tFrobNorm_def]

theorem tFrobNorm_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNorm (c • X) = |c| * Matrix.tFrobNorm X := by
  rw [Matrix.tFrobNorm_def, tFrobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    Matrix.tFrobNorm_def]

@[simp]
theorem tFrobNorm_tTranspose {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNorm (Matrix.tTranspose X) = Matrix.tFrobNorm X := by
  rw [Matrix.tFrobNorm_def, Matrix.tFrobNormSq_tTranspose, Matrix.tFrobNorm_def]

private noncomputable def toEuclTensor {n₁ n₂ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    EuclideanSpace ℝ (Fin n₃ × Fin n₁ × Fin n₂) :=
  WithLp.toLp 2 fun p ↦ X p.1 p.2.1 p.2.2

private lemma norm_toEuclTensor {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖toEuclTensor X‖ = Matrix.tFrobNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.tFrobNorm_nonneg X)).mp ?_
  rw [Matrix.sq_tFrobNorm, Matrix.tFrobNormSq_def, Matrix.tFrobInner_def,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp [toEuclTensor, sq]

theorem tFrobNorm_add_le {n₁ n₂ n₃ : ℕ} (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNorm (X + Y) ≤ Matrix.tFrobNorm X + Matrix.tFrobNorm Y := by
  rw [← norm_toEuclTensor (X + Y), ← norm_toEuclTensor X, ← norm_toEuclTensor Y]
  have hadd : toEuclTensor (X + Y) = toEuclTensor X + toEuclTensor Y := by ext p; rfl
  rw [hadd]
  exact norm_add_le _ _

theorem tFrobNorm_tMul_isTOrthonormalCols_left {n₁ n₂ n₄ n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    (X : Fin n₃ → Matrix (Fin n₂) (Fin n₄) ℝ) :
    Matrix.tFrobNorm (Matrix.tMul Q X) = Matrix.tFrobNorm X := by
  rw [Matrix.tFrobNorm_def, hQ.tFrobNormSq_tMul, Matrix.tFrobNorm_def]

theorem tFrobNormSq_tMul_isTOrthogonal_right {n₁ n₄ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₄) ℝ)
    {Q : Fin n₃ → Matrix (Fin n₄) (Fin n₄) ℝ} (hQ : Matrix.IsTOrthogonal Q) :
    Matrix.tFrobNormSq (Matrix.tMul X Q) = Matrix.tFrobNormSq X := by
  rw [← Matrix.tFrobNormSq_tTranspose (Matrix.tMul X Q), Matrix.tTranspose_tMul,
    hQ.tTranspose.isTOrthonormalCols.tFrobNormSq_tMul, Matrix.tFrobNormSq_tTranspose]

theorem tFrobNorm_tMul_isTOrthogonal_right {n₁ n₄ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₄) ℝ)
    {Q : Fin n₃ → Matrix (Fin n₄) (Fin n₄) ℝ} (hQ : Matrix.IsTOrthogonal Q) :
    Matrix.tFrobNorm (Matrix.tMul X Q) = Matrix.tFrobNorm X := by
  rw [Matrix.tFrobNorm_def, tFrobNormSq_tMul_isTOrthogonal_right X hQ, Matrix.tFrobNorm_def]

/-- **Equation `(2)` (, block-diagonal form)**:
`‖X‖_F = (√n₃)⁻¹ * ‖blockDiagRect (tFftReal X)‖_F`. -/
theorem tFrobNorm_eq_inv_sqrt_mul_frobenius_blockDiagRect {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tFrobNorm X =
      (Real.sqrt n₃)⁻¹ *
        (open scoped Matrix.Norms.Frobenius in ‖Matrix.blockDiagRect (Matrix.tFftReal X)‖) := by
  open scoped Matrix.Norms.Frobenius in
  have hbdiag :
      ‖Matrix.blockDiagRect (Matrix.tFftReal X)‖ ^ 2 =
        ∑ k : Fin n₃, ‖Matrix.tFftReal X k‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [Matrix.blockDiagRect_apply]
    · intro l _ hl
      have hne : k ≠ l := hl.symm
      simp [Matrix.blockDiagRect_apply, hne]
    · exact fun hm ↦ absurd (Finset.mem_univ k) hm
  rw [Matrix.tFrobNorm_def, Matrix.tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal, ← hbdiag,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n₃)), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Lemma 14**: Pythagorean identity for the squared Frobenius norm under
tensor-product orthogonality `Aᵀ * B = 0`. -/
theorem tFrobNormSq_add_of_tTranspose_tMul_eq_zero {n₁ n₂ n₃ : ℕ}
    {A B : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hAB : Matrix.tMul (Matrix.tTranspose A) B = 0) :
    Matrix.tFrobNormSq (A + B) = Matrix.tFrobNormSq A + Matrix.tFrobNormSq B := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · have hA : A = 0 := by ext k; exact k.elim0
    have hB : B = 0 := by ext k; exact k.elim0
    simp [hA, hB]
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    have hinner : Matrix.tFrobInner A B = 0 := by
      rw [Matrix.tFrobInner_eq_trace_firstSlice_tTranspose_tMul, hAB]
      simp
    rw [Matrix.tFrobNormSq_def, Matrix.tFrobInner_add_left, Matrix.tFrobInner_add_right,
      Matrix.tFrobInner_add_right, hinner, Matrix.tFrobInner_comm B A, hinner, add_zero, zero_add]
    rfl

/-- **Lemma 14 (, right-orthogonal form)**: Pythagorean identity under
`A * Bᵀ = 0`. -/
theorem tFrobNormSq_add_of_tMul_tTranspose_eq_zero {n₁ n₂ n₃ : ℕ}
    {A B : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hAB : Matrix.tMul A (Matrix.tTranspose B) = 0) :
    Matrix.tFrobNormSq (A + B) = Matrix.tFrobNormSq A + Matrix.tFrobNormSq B := by
  have htr : Matrix.tMul (Matrix.tTranspose (Matrix.tTranspose A)) (Matrix.tTranspose B) = 0 := by
    rw [Matrix.tTranspose_tTranspose, hAB]
  rw [← Matrix.tFrobNormSq_tTranspose (A + B), Matrix.tTranspose_add,
    tFrobNormSq_add_of_tTranspose_tMul_eq_zero htr,
    Matrix.tFrobNormSq_tTranspose, Matrix.tFrobNormSq_tTranspose]

/-! ### 2. Tensor spectral norm, DFT block-diagonal bridge, and Lemmas 2, 6, 7 -/

/-- Spectral norm `‖X‖₂ = ‖tCirc X‖₂` of a real third-order tensor (Definition 5). -/
noncomputable def tSpectralNorm {n₁ n₂ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  Matrix.l2OpNorm (Matrix.tCirc X)

theorem tSpectralNorm_def {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm X = Matrix.l2OpNorm (Matrix.tCirc X) := by rfl

theorem tSpectralNorm_nonneg {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ tSpectralNorm X :=
  Matrix.l2OpNorm_nonneg _

@[simp]
theorem tSpectralNorm_zero {n₁ n₂ n₃ : ℕ} :
    tSpectralNorm (0 : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) = 0 := by
  rw [tSpectralNorm_def, Matrix.tCirc_zero, Matrix.l2OpNorm_zero]

@[simp]
theorem tSpectralNorm_eq_zero_iff {n₁ n₂ n₃ : ℕ}
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} :
    tSpectralNorm X = 0 ↔ X = 0 := by
  rw [tSpectralNorm_def, Matrix.l2OpNorm_eq_zero_iff]
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · constructor
    · intro _; ext k; exact k.elim0
    · rintro rfl; ext ⟨k, _⟩; exact k.elim0
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [← Matrix.tCirc_zero, Matrix.tCirc_inj]

private lemma tSpectralNorm_fin_zero {n₁ n₂ : ℕ}
    (X : Fin 0 → Matrix (Fin n₁) (Fin n₂) ℝ) : tSpectralNorm X = 0 := by
  have hX : X = 0 := by ext k; exact k.elim0
  rw [hX, tSpectralNorm_zero]

@[simp]
theorem tSpectralNorm_neg {n₁ n₂ n₃ : ℕ} (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm (-X) = tSpectralNorm X := by
  have hc : Matrix.tCirc (-X) = -Matrix.tCirc X := by
    ext ⟨k, i⟩ ⟨l, j⟩
    simp [Matrix.tCirc_apply]
  rw [tSpectralNorm_def, hc, Matrix.l2OpNorm_neg, tSpectralNorm_def]

theorem tSpectralNorm_smul {n₁ n₂ n₃ : ℕ} (c : ℝ)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm (c • X) = |c| * tSpectralNorm X := by
  rw [tSpectralNorm_def, Matrix.tCirc_smul, Matrix.l2OpNorm_smul, Real.norm_eq_abs,
    tSpectralNorm_def]

theorem tSpectralNorm_add_le {n₁ n₂ n₃ : ℕ}
    (X Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm (X + Y) ≤ tSpectralNorm X + tSpectralNorm Y := by
  rw [tSpectralNorm_def, Matrix.tCirc_add]
  exact Matrix.l2OpNorm_add_le _ _

@[simp]
theorem tSpectralNorm_tTranspose {n₁ n₂ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm (Matrix.tTranspose X) = tSpectralNorm X := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · rw [tSpectralNorm_fin_zero, tSpectralNorm_fin_zero]
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [tSpectralNorm_def, Matrix.tCirc_tTranspose, Matrix.l2OpNorm_transpose, tSpectralNorm_def]

private lemma zmod_finEquiv_eq_intCast {N : ℕ} [NeZero N] (x : Fin N) :
    ZMod.finEquiv N x = (((x : ℕ) : ℤ) : ZMod N) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) x)).symm

/-- `Matrix.tFft B (-ξ)` agrees with `Matrix.blockCirculantFreq B ξ`. -/
theorem tFft_neg_eq_blockCirculantFreq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (B : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ) (ξ : Fin n₃) :
    Matrix.tFft B (-ξ) = Matrix.blockCirculantFreq B ξ := by
  ext i j
  rw [Matrix.tFft_entry, Matrix.blockCirculantFreq_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have harg : -(ZMod.finEquiv n₃ d * ZMod.finEquiv n₃ (-ξ)) =
      (((ξ : ℕ) * (d : ℕ) : ℤ) : ZMod n₃) := by
    rw [map_neg, mul_neg, neg_neg, zmod_finEquiv_eq_intCast, zmod_finEquiv_eq_intCast]
    push_cast; ring
  rw [harg, ZMod.stdAddChar_coe]
  push_cast
  simp only [mul_assoc]

/-- Real-tensor specialization:
`Matrix.tFftReal X (-ξ) = Matrix.blockCirculantFreq (tComplexOfReal X) ξ`. -/
theorem tFftReal_neg_eq_blockCirculantFreq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (ξ : Fin n₃) :
    Matrix.tFftReal X (-ξ) = Matrix.blockCirculantFreq (Matrix.tComplexOfReal X) ξ := by
  rw [Matrix.tFftReal_def, tFft_neg_eq_blockCirculantFreq]

/-- Unitary DFT Kronecker diagonalization of `Matrix.tCirc (Matrix.tComplexOfReal X)` into
`Matrix.blockDiagRect (Matrix.tFftReal X)`. -/
theorem dftMatrix_kronecker_mul_tCirc_mul_conjTranspose {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
        Matrix.tCirc (Matrix.tComplexOfReal X) *
        ((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
      Matrix.blockDiagRect (Matrix.tFftReal X) := by
  have hdft_neg (k s : Fin n₃) : Matrix.dftMatrix n₃ k s = Matrix.posDFTMatrix n₃ (-k) s := by
    rw [← Matrix.conjTranspose_posDFTMatrix, Matrix.conjTranspose_apply]
    have hsym : Matrix.posDFTMatrix n₃ s k = Matrix.posDFTMatrix n₃ k s := by
      have h := congrFun₂ (Matrix.transpose_posDFTMatrix n₃) k s
      simpa [Matrix.transpose_apply] using h
    rw [hsym, Matrix.star_posDFTMatrix_apply]
  have hadj_neg (r l : Fin n₃) :
      (Matrix.dftMatrix n₃)ᴴ r l = (Matrix.posDFTMatrix n₃)ᴴ r (-l) := by
    rw [← Matrix.posDFTMatrix_def, Matrix.conjTranspose_apply,
      Matrix.star_posDFTMatrix_apply, neg_neg]
    have h := congrFun₂ (Matrix.transpose_posDFTMatrix n₃) l r
    simpa [Matrix.transpose_apply] using h
  have hpos :=
    Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose
      (Matrix.tComplexOfReal X)
  ext ⟨k, i⟩ ⟨l, j⟩
  have hkl := congrFun₂ hpos (-k, i) (-l, j)
  rw [Matrix.mul_kronecker_one_apply, Matrix.blockDiagRect_apply] at hkl ⊢
  rw [tCirc_eq_blockCirculant]
  have hlhs :
      ∑ r : Fin n₃,
          ((Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
            Matrix.blockCirculant (Matrix.tComplexOfReal X)) (k, i) (r, j) *
            (Matrix.dftMatrix n₃)ᴴ r l =
        ∑ r : Fin n₃,
          ((Matrix.posDFTMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
            Matrix.blockCirculant (Matrix.tComplexOfReal X)) (-k, i) (r, j) *
            (Matrix.posDFTMatrix n₃)ᴴ r (-l) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.kronecker_one_mul_apply, Matrix.kronecker_one_mul_apply, hadj_neg r l]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hdft_neg k s]
  rw [hlhs, hkl, ← tFftReal_neg_eq_blockCirculantFreq X (-k), neg_neg]
  simp only [neg_inj]

private lemma l2OpNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    Matrix.l2OpNorm (M.map Complex.ofReal) = Matrix.l2OpNorm M := by
  rw [Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖z.ofLp j‖ ^ 2 = ‖(z.ofLp j).re‖ ^ 2 + ‖(z.ofLp j).im‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hTz :
        ‖Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z‖ ^ 2 =
          ‖Matrix.toEuclideanRectCLM M x‖ ^ 2 + ‖Matrix.toEuclideanRectCLM M y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z).ofLp i).re =
          (Matrix.toEuclideanRectCLM M x).ofLp i := by
        simp [x, Matrix.mulVec, dotProduct]
      have him : ((Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z).ofLp i).im =
          (Matrix.toEuclideanRectCLM M y).ofLp i := by
        simp [y, Matrix.mulVec, dotProduct]
      change ‖(Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z).ofLp i‖ ^ 2 =
        ‖(Matrix.toEuclideanRectCLM M x).ofLp i‖ ^ 2 +
          ‖(Matrix.toEuclideanRectCLM M y).ofLp i‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
    set C := ‖Matrix.toEuclideanRectCLM M‖
    have hC : 0 ≤ C := norm_nonneg _
    have hx := (Matrix.toEuclideanRectCLM M).le_opNorm x
    have hy := (Matrix.toEuclideanRectCLM M).le_opNorm y
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
    calc
      ‖Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z‖ ^ 2 =
          ‖Matrix.toEuclideanRectCLM M x‖ ^ 2 + ‖Matrix.toEuclideanRectCLM M y‖ ^ 2 := hTz
      _ ≤ (C * ‖x‖) ^ 2 + (C * ‖y‖) ^ 2 :=
        add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hx)
          ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hy)
      _ = C ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (C * ‖z‖) ^ 2 := by rw [← hz]; ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hz : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [z, EuclideanSpace.norm_sq_eq])
    have hTz : ‖Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z‖ =
        ‖Matrix.toEuclideanRectCLM M x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z).ofLp i =
          ((Matrix.toEuclideanRectCLM M x).ofLp i : ℂ) := by
        simp [z, Matrix.mulVec, dotProduct]
      change ‖(Matrix.toEuclideanRectCLM (M.map Complex.ofReal) z).ofLp i‖ ^ 2 =
        ‖(Matrix.toEuclideanRectCLM M x).ofLp i‖ ^ 2
      rw [hi, Complex.norm_real])
    have hb := (Matrix.toEuclideanRectCLM (M.map Complex.ofReal)).le_opNorm z
    rwa [hz, hTz] at hb

private lemma l2OpNorm_mul_left_of_conjTranspose_mul_self {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    Matrix.l2OpNorm (U * A) = Matrix.l2OpNorm A := by
  refine (sq_eq_sq₀ (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg _)).mp ?_
  open scoped Matrix.Norms.L2Operator in
  change ‖U * A‖ ^ 2 = ‖A‖ ^ 2
  open scoped Matrix.Norms.L2Operator in
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private lemma l2OpNorm_mul_right_of_mul_conjTranspose_self {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) {V : Matrix m n 𝕜} (hV : V * Vᴴ = 1) :
    Matrix.l2OpNorm (A * V) = Matrix.l2OpNorm A := by
  classical
  rw [← Matrix.l2OpNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    l2OpNorm_mul_left_of_conjTranspose_mul_self (by simpa using hV), Matrix.l2OpNorm_conjTranspose]

/-- Spectral norm equals the Euclidean operator norm of the Fourier block-diagonal matrix
`Matrix.blockDiagRect (Matrix.tFftReal X)` when `n₃ ≠ 0`. -/
theorem tSpectralNorm_eq_l2OpNorm_blockDiagRect_tFftReal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm X = Matrix.l2OpNorm (Matrix.blockDiagRect (Matrix.tFftReal X)) := by
  rw [tSpectralNorm_def, ← l2OpNorm_map_ofReal, ← tCirc_tComplexOfReal,
    ← dftMatrix_kronecker_mul_tCirc_mul_conjTranspose X]
  have hU₁ :
      ((Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ))ᴴ *
        (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ))) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
  have hU₂ :
      (((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) *
        ((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ))ᴴ) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [l2OpNorm_mul_right_of_mul_conjTranspose_self _ hU₂,
    l2OpNorm_mul_left_of_conjTranspose_mul_self hU₁]

/-- The Euclidean operator norm of every Fourier frontal slice `Matrix.tFftReal X k` is bounded
by `tSpectralNorm X` when `n₃ ≠ 0`. -/
theorem l2OpNorm_tFftReal_le_tSpectralNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (k : Fin n₃) :
    Matrix.l2OpNorm (Matrix.tFftReal X k) ≤ tSpectralNorm X := by
  rw [tSpectralNorm_eq_l2OpNorm_blockDiagRect_tFftReal, Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ (Fin n₃ × Fin n₂) :=
    WithLp.toLp 2 fun p ↦ if p.1 = k then v.ofLp p.2 else 0
  have hw : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp [w, EuclideanSpace.norm_sq_eq]
    · intro p _ hp; simp [w, hp]
    · exact fun hm ↦ absurd (Finset.mem_univ k) hm)
  have hTw : ‖Matrix.toEuclideanRectCLM (Matrix.blockDiagRect (Matrix.tFftReal X)) w‖ =
      ‖Matrix.toEuclideanRectCLM (Matrix.tFftReal X k) v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (Matrix.toEuclideanRectCLM
            (Matrix.blockDiagRect (Matrix.tFftReal X)) w).ofLp (k, i) =
            (Matrix.toEuclideanRectCLM (Matrix.tFftReal X k) v).ofLp i := by
          change (Matrix.blockDiagRect (Matrix.tFftReal X) *ᵥ w.ofLp) (k, i) =
            (Matrix.tFftReal X k *ᵥ v.ofLp) i
          rw [Matrix.blockDiagRect_mulVec]
          simp [w, Matrix.mulVec, dotProduct]
        change ‖(Matrix.toEuclideanRectCLM
            (Matrix.blockDiagRect (Matrix.tFftReal X)) w).ofLp (k, i)‖ ^ 2 =
          ‖(Matrix.toEuclideanRectCLM (Matrix.tFftReal X k) v).ofLp i‖ ^ 2
        rw [hi]
      · intro p _ hp
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : (Matrix.toEuclideanRectCLM
            (Matrix.blockDiagRect (Matrix.tFftReal X)) w).ofLp (p, i) = 0 := by
          change (Matrix.blockDiagRect (Matrix.tFftReal X) *ᵥ w.ofLp) (p, i) = 0
          rw [Matrix.blockDiagRect_mulVec]
          simp [w, hp, Matrix.mulVec, dotProduct]
        change ‖(Matrix.toEuclideanRectCLM
            (Matrix.blockDiagRect (Matrix.tFftReal X)) w).ofLp (p, i)‖ ^ 2 = 0
        rw [hi, norm_zero, sq, mul_zero]
      · exact fun hm ↦ absurd (Finset.mem_univ k) hm)
  have hb :=
    (Matrix.toEuclideanRectCLM (Matrix.blockDiagRect (Matrix.tFftReal X))).le_opNorm w
  rwa [hw, hTw] at hb

/-- **Lemma 2**: Submultiplicativity of the tensor spectral norm under the
T-product. -/
theorem tSpectralNorm_tMul_le {n₁ n₂ n₄ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (Y : Fin n₃ → Matrix (Fin n₂) (Fin n₄) ℝ) :
    tSpectralNorm (Matrix.tMul X Y) ≤ tSpectralNorm X * tSpectralNorm Y := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · rw [tSpectralNorm_fin_zero, tSpectralNorm_fin_zero, zero_mul]
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [tSpectralNorm_def, Matrix.tCirc_tMul, tSpectralNorm_def, tSpectralNorm_def]
    exact Matrix.l2OpNorm_mul_le _ _

/-- Left multiplication by a tensor with orthonormal lateral slices preserves the spectral norm. -/
theorem tSpectralNorm_tMul_isTOrthonormalCols_left {n₁ n₂ n₄ n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    (A : Fin n₃ → Matrix (Fin n₂) (Fin n₄) ℝ) :
    tSpectralNorm (Matrix.tMul Q A) = tSpectralNorm A := by
  rw [tSpectralNorm_def, Matrix.tCirc_tMul, tSpectralNorm_def]
  have hQc : (Matrix.tCirc Q)ᴴ * Matrix.tCirc Q = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.tCirc_tTranspose,
      ← Matrix.tCirc_tMul, Matrix.isTOrthonormalCols_iff.mp hQ, Matrix.tCirc_tIdentity]
  exact l2OpNorm_mul_left_of_conjTranspose_mul_self hQc _

theorem tSpectralNorm_tMul_isTOrthogonal_left {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ} (hU : Matrix.IsTOrthogonal U)
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm (Matrix.tMul U A) = tSpectralNorm A :=
  tSpectralNorm_tMul_isTOrthonormalCols_left hU.isTOrthonormalCols A

theorem tSpectralNorm_tMul_isTOrthogonal_right {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ} (hV : Matrix.IsTOrthogonal V) :
    tSpectralNorm (Matrix.tMul A V) = tSpectralNorm A := by
  rw [← tSpectralNorm_tTranspose (Matrix.tMul A V), Matrix.tTranspose_tMul,
    tSpectralNorm_tMul_isTOrthogonal_left hV.tTranspose, tSpectralNorm_tTranspose]

/-- **Lemma 6**: Two-sided orthogonal invariance of the tensor spectral norm. -/
theorem tSpectralNorm_tMul_isTOrthogonal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ} (hU : Matrix.IsTOrthogonal U)
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ} (hV : Matrix.IsTOrthogonal V) :
    tSpectralNorm (Matrix.tMul (Matrix.tMul U A) V) = tSpectralNorm A := by
  rw [tSpectralNorm_tMul_isTOrthogonal_right _ hV, tSpectralNorm_tMul_isTOrthogonal_left hU]

/-- **Lemma 7 (, part 1)**: `‖A‖₂^2 = ‖Aᵀ * A‖₂`. -/
theorem tSpectralNorm_sq_eq_tTranspose_tMul_self {n₁ n₂ n₃ : ℕ}
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm A ^ 2 = tSpectralNorm (Matrix.tMul (Matrix.tTranspose A) A) := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · rw [tSpectralNorm_fin_zero, tSpectralNorm_fin_zero, sq, mul_zero]
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [tSpectralNorm_def, tSpectralNorm_def, Matrix.tCirc_tMul, Matrix.tCirc_tTranspose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, sq]
    open scoped Matrix.Norms.L2Operator in
    exact (Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.tCirc A)).symm

/-- **Lemma 7 (, part 2)**: `‖A‖₂^2 = ‖A * Aᵀ‖₂`. -/
theorem tSpectralNorm_sq_eq_tMul_tTranspose_self {n₁ n₂ n₃ : ℕ}
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSpectralNorm A ^ 2 = tSpectralNorm (Matrix.tMul A (Matrix.tTranspose A)) := by
  have h := tSpectralNorm_sq_eq_tTranspose_tMul_self (Matrix.tTranspose A)
  rwa [tSpectralNorm_tTranspose, Matrix.tTranspose_tTranspose] at h

end Papers.arxiv_2504_04989
