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

public import Papers.arxiv_2504_04989.PseudoinverseBridge
public import Papers.arxiv_2504_04989.SpectralPositivity

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Source-Equation Counterexamples and Sharp Repairs for arXiv:2504.04989

Genuine-carrier counterexamples and sharp repairs for the three source-equation discrepancies in
`arXiv:2504.04989` on the canonical `TProduct` and `BlockToeplitzDFT` carriers under standard
Lean axioms:

1. **Equation `(1)` (, line 191)**: Conjugating `Matrix.tCirc` by the unnormalized
   DFT Kronecker factors gives `n₃ • Matrix.blockDiagRect (Matrix.tFftReal X)` rather than
   `Matrix.blockDiagRect`. Demonstrated on `erratumEq1CounterexampleTensor` (`4 ≠ 2`), with the
   scaled unnormalized, inverse-DFT, and unitary-DFT identities.
2. **Equation `(3)` (, lines 386--389)**: For a full T-SVD `A = U * S * Vᵀ`,
   `A * A† = U * Uᵀ` and `A† * A = V * Vᵀ` fail when `A` is rank-deficient (`U * Uᵀ = I`).
   Demonstrated on `erratumEq3Tensor` (`diag(1, 0)`), with full T-SVD and reduced-rank repairs.
3. **Equation `(4)` (, line 591) & Lemma 11 (, line 595)**: The
   claim `‖∑ A_i‖₂² ≥ ∑ ‖A_i‖₂²` fails for orthogonal PSD / `Matrix.IsTPSD` summands (`1 < 2`
   on `diag(1, 0) + diag(0, 1) = I₂`), paired with the sharp monotonicity bound
   `‖∑ A_i‖₂² ≥ ‖A_j‖₂²` used in line 608.

## Source correspondence

- `elsarticle-template-num.tex`:
  - Eq. `(1)` (, lines 189--193): `unnormDFT`, `erratumEq1CounterexampleTensor`,
    `erratum_eq1_unnormDFT_counterexample`, `erratum_eq1_unnormDFT_repaired`,
    `erratum_eq1_unnormDFT_inv_repaired`, `erratum_eq1_unitaryDFT_repaired`.
  - Eq. `(3)` (, lines 385--389): `erratumEq3Tensor`,
    `erratumEq3Tensor_isFullTSVD`, `erratumEq3Tensor_isTMoorePenroseReal`,
    `tMoorePenroseReal_erratumEq3Tensor`, `erratum_eq3_left_counterexample`,
    `erratum_eq3_right_counterexample`, `erratum_eq3_repaired`, `erratum_eq3_reducedRank_repaired`.
  - Eq. `(4)` (, lines 589--592) & Lemma 11 (, lines 594--608):
    `erratumMatA₁`, `erratumMatA₁_def`, `erratumMatA₂`, `erratumMatA₂_def`,
    `erratum_eq4_matrix_counterexample`, `erratumTensorA₁`, `erratumTensorA₁_def`,
    `erratumTensorA₂`, `erratumTensorA₂_def`, `erratum_lemma11_tensor_counterexample`,
    `erratum_eq4_matrix_repaired_le`, `erratum_eq4_matrix_repaired_sq_le`,
    `erratum_lemma11_tensor_repaired_le`, `erratum_lemma11_tensor_repaired_sq_le`.

See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Erratum 1: Equation `(1)` (, line 191) -/

/-- Unnormalized `n × n` discrete Fourier transform matrix `√n • Matrix.dftMatrix n`. -/
noncomputable def unnormDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt n : ℂ) • Matrix.dftMatrix n

theorem unnormDFT_def (n : ℕ) :
    unnormDFT n = (Real.sqrt n : ℂ) • Matrix.dftMatrix n := by
  rfl

@[simp, grind =]
theorem unnormDFT_apply (n : ℕ) (i j : Fin n) :
    unnormDFT n i j = (Real.sqrt n : ℂ) * Matrix.dftMatrix n i j := by
  rfl

theorem unnormDFT_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (unnormDFT n)ᴴ * unnormDFT n = (n : ℂ) • 1 := by
  rw [unnormDFT_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.dftMatrix_conjTranspose_mul_self, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

theorem unnormDFT_inv (n : ℕ) [NeZero n] :
    (unnormDFT n)⁻¹ = (n : ℂ)⁻¹ • (unnormDFT n)ᴴ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Matrix.inv_eq_right_inv ?_
  have hmul : Matrix.dftMatrix n * (Matrix.dftMatrix n)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem (Matrix.dftMatrix_mem_unitaryGroup n)
  have hmul_self : unnormDFT n * (unnormDFT n)ᴴ = (n : ℂ) • 1 := by
    rw [unnormDFT_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [Matrix.mul_smul, hmul_self, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Nonzero `1 × 1 × 2` real tensor with both frontal slices equal to `[1]`, witnessing the
missing `n₃ = 2` factor in Equation `(1)`. -/
def erratumEq1CounterexampleTensor : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 1

theorem erratumEq1CounterexampleTensor_def :
    erratumEq1CounterexampleTensor = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

@[simp, grind =]
theorem erratumEq1CounterexampleTensor_apply (k : Fin 2) (i j : Fin 1) :
    erratumEq1CounterexampleTensor k i j = 1 := by
  fin_cases i; fin_cases j; rfl

/-- `erratumEq1CounterexampleTensor` is a genuine nonzero tensor. -/
theorem erratumEq1CounterexampleTensor_ne_zero :
    erratumEq1CounterexampleTensor ≠ 0 := by
  intro h
  have h0 : erratumEq1CounterexampleTensor 0 0 0 =
      (0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 :=
    congrFun₂ (congrFun h 0) 0 0
  simp at h0

/-- **Repaired Equation `(1)` (unnormalized DFT with factor `n₃`)**:
`(F_{n₃} ⊗ I_{n₁}) * tCirc(X) * (F_{n₃}ᴴ ⊗ I_{n₂}) = n₃ • blockDiagRect(tFftReal X)`. -/
theorem erratum_eq1_unnormDFT_repaired {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (unnormDFT n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
        Matrix.tCirc (Matrix.tComplexOfReal X) *
        ((unnormDFT n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
      (n₃ : ℂ) • Matrix.blockDiagRect (Matrix.tFftReal X) := by
  rw [unnormDFT_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n₃),
    Complex.ofReal_natCast, dftMatrix_kronecker_mul_tCirc_mul_conjTranspose X]

/-- **Counterexample to Equation `(1)` (, line 191)**:
With `F₂ = unnormDFT 2`, `(F₂ ⊗ I₁) * tCirc(X) * (F₂ᴴ ⊗ I₁)` has `(0,0),(0,0)` entry `4`, whereas
`blockDiagRect (tFftReal X)` has `(0,0),(0,0)` entry `2`. -/
theorem erratum_eq1_unnormDFT_counterexample :
    (unnormDFT 2 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        Matrix.tCirc (Matrix.tComplexOfReal erratumEq1CounterexampleTensor) *
        ((unnormDFT 2)ᴴ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) ≠
      Matrix.blockDiagRect (Matrix.tFftReal erratumEq1CounterexampleTensor) := by
  rw [erratum_eq1_unnormDFT_repaired]
  intro h
  have hentry := congrFun₂ h (0, 0) (0, 0)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.blockDiagRect_apply, ↓reduceIte,
    Matrix.tFftReal_apply_zero, Matrix.map_apply, Fin.sum_univ_two] at hentry
  norm_num at hentry

/-- **Repaired Equation `(1)` (unnormalized DFT with inverse `(F_{n₃})⁻¹` on the right)**:
`(F_{n₃} ⊗ I_{n₁}) * tCirc(X) * ((F_{n₃})⁻¹ ⊗ I_{n₂}) = blockDiagRect(tFftReal X)`. -/
theorem erratum_eq1_unnormDFT_inv_repaired {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (unnormDFT n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
        Matrix.tCirc (Matrix.tComplexOfReal X) *
        ((unnormDFT n₃)⁻¹ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
      Matrix.blockDiagRect (Matrix.tFftReal X) := by
  have hn : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  have hkron :
      ((unnormDFT n₃)⁻¹ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
        ((unnormDFT n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) *
          (((n₃ : ℂ)⁻¹) • (1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℂ)) := by
    rw [← Matrix.one_kronecker_one, ← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, unnormDFT_inv, Matrix.mul_smul, Matrix.mul_one]
  rw [hkron, ← Matrix.mul_assoc _ ((unnormDFT n₃)ᴴ ⊗ₖ 1), erratum_eq1_unnormDFT_repaired,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **Repaired Equation `(1)` (normalized unitary DFT `Matrix.dftMatrix n₃`)**:
`(F_{n₃} ⊗ I_{n₁}) * tCirc(X) * (F_{n₃}ᴴ ⊗ I_{n₂}) = blockDiagRect(tFftReal X)`. -/
theorem erratum_eq1_unitaryDFT_repaired {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
        Matrix.tCirc (Matrix.tComplexOfReal X) *
        ((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
      Matrix.blockDiagRect (Matrix.tFftReal X) :=
  dftMatrix_kronecker_mul_tCirc_mul_conjTranspose X

/-! ### 2. Erratum 2: Equation `(3)` (, lines 386--389) -/

/-- Rank-deficient `2 × 2 × 1` real tensor with single frontal slice `diag(1, 0)`, witnessing the
failure of `A * A† = U * Uᵀ` and `A† * A = V * Vᵀ` in Equation `(3)`. -/
def erratumEq3Tensor : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.single 0 0 1

theorem erratumEq3Tensor_def :
    erratumEq3Tensor = fun _ : Fin 1 ↦ Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem erratumEq3Tensor_apply (k : Fin 1) (i j : Fin 2) :
    erratumEq3Tensor k i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) i j = _
  rw [Matrix.single_apply]
  simp [eq_comm]

/-- `erratumEq3Tensor` is nonzero. -/
theorem erratumEq3Tensor_ne_zero :
    erratumEq3Tensor ≠ 0 := by
  intro h
  have h0 : erratumEq3Tensor 0 0 0 = (0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 :=
    congrFun₂ (congrFun h 0) 0 0
  simp at h0

private lemma tTranspose_erratumEq3Tensor :
    Matrix.tTranspose erratumEq3Tensor = erratumEq3Tensor := by
  ext k i j
  simp [Matrix.tTranspose_apply, and_comm]

private lemma tMul_erratumEq3Tensor_self :
    Matrix.tMul erratumEq3Tensor erratumEq3Tensor = erratumEq3Tensor := by
  ext m i j
  rw [Matrix.tMul_entry, Fin.sum_univ_one, Fin.sum_univ_two]
  fin_cases m
  fin_cases i <;> fin_cases j <;> simp

/-- `erratumEq3Tensor` admits the full T-SVD `A = U * S * Vᵀ` with square T-orthogonal
`U = V = Matrix.tIdentity (Fin 2) 1 ℝ` and f-diagonal `S = erratumEq3Tensor`. -/
theorem erratumEq3Tensor_isFullTSVD :
    Matrix.IsFullTSVD erratumEq3Tensor (Matrix.tIdentity (Fin 2) 1 ℝ)
      erratumEq3Tensor (Matrix.tIdentity (Fin 2) 1 ℝ) := by
  rw [Matrix.isFullTSVD_iff, Matrix.isFDiagonal_iff]
  refine ⟨Matrix.isTOrthogonal_tIdentity, ?_, Matrix.isTOrthogonal_tIdentity, ?_⟩
  · intro k i j hij
    simp only [erratumEq3Tensor_apply]
    exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦
      absurd (congrArg Fin.val (hi.trans hj.symm)) hij
  · rw [Matrix.tIdentity_tMul, Matrix.tTranspose_tIdentity, Matrix.tMul_tIdentity]

/-- `G = erratumEq3Tensor` satisfies all four tensor Moore–Penrose equations for
`A = erratumEq3Tensor`. -/
theorem erratumEq3Tensor_isTMoorePenroseReal :
    Matrix.IsTMoorePenroseReal erratumEq3Tensor erratumEq3Tensor := by
  rw [Matrix.isTMoorePenroseReal_iff, tMul_erratumEq3Tensor_self, tMul_erratumEq3Tensor_self,
    tTranspose_erratumEq3Tensor]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `Matrix.tMoorePenroseReal erratumEq3Tensor = erratumEq3Tensor`. -/
theorem tMoorePenroseReal_erratumEq3Tensor :
    Matrix.tMoorePenroseReal erratumEq3Tensor = erratumEq3Tensor :=
  Matrix.tMoorePenroseReal_eq_iff.mpr erratumEq3Tensor_isTMoorePenroseReal

/-- **Counterexample to Equation `(3)` (, first identity)**:
`A * A† ≠ U * Uᵀ` for `A = erratumEq3Tensor` and `U = Matrix.tIdentity (Fin 2) 1 ℝ`. -/
theorem erratum_eq3_left_counterexample :
    Matrix.tMul erratumEq3Tensor (Matrix.tMoorePenroseReal erratumEq3Tensor) ≠
      Matrix.tMul (Matrix.tIdentity (Fin 2) 1 ℝ)
        (Matrix.tTranspose (Matrix.tIdentity (Fin 2) 1 ℝ)) := by
  rw [tMoorePenroseReal_erratumEq3Tensor, tMul_erratumEq3Tensor_self,
    Matrix.tTranspose_tIdentity, Matrix.tMul_tIdentity]
  intro h
  have h11 : erratumEq3Tensor 0 1 1 = Matrix.tIdentity (Fin 2) 1 ℝ 0 1 1 :=
    congrFun₂ (congrFun h 0) 1 1
  simp at h11

/-- **Counterexample to Equation `(3)` (, second identity)**:
`A† * A ≠ V * Vᵀ` for `A = erratumEq3Tensor` and `V = Matrix.tIdentity (Fin 2) 1 ℝ`. -/
theorem erratum_eq3_right_counterexample :
    Matrix.tMul (Matrix.tMoorePenroseReal erratumEq3Tensor) erratumEq3Tensor ≠
      Matrix.tMul (Matrix.tIdentity (Fin 2) 1 ℝ)
        (Matrix.tTranspose (Matrix.tIdentity (Fin 2) 1 ℝ)) := by
  simpa [tMoorePenroseReal_erratumEq3Tensor] using erratum_eq3_left_counterexample

/-- **Repaired Equation `(3)` (, full T-SVD)**:
Under `Matrix.IsFullTSVD A U S V`, `A * A† = U * (S * S†) * Uᵀ` and
`A† * A = V * (S† * S) * Vᵀ`. -/
theorem erratum_eq3_repaired {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD A U S V) :
    Matrix.tMul A (Matrix.tMoorePenroseReal A) =
        Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
          (Matrix.tTranspose U) ∧
      Matrix.tMul (Matrix.tMoorePenroseReal A) A =
        Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
          (Matrix.tTranspose V) :=
  ⟨tMul_tMoorePenroseReal_eq_of_isFullTSVD hSVD, tMoorePenroseReal_tMul_eq_of_isFullTSVD hSVD⟩

/-- **Repaired Equation `(3)` (, reduced-rank factorization)**:
When `A = U_r * S_r * V_rᵀ` with `Matrix.IsTOrthonormalCols U_r`,
`Matrix.IsTOrthonormalCols V_r`, and invertible `S_r`, `A * A† = U_r * U_rᵀ` and
`A† * A = V_r * V_rᵀ`. -/
theorem erratum_eq3_reducedRank_repaired {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_r : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {S_r S_r_inv : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {V_r : Fin n₃ → Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Matrix.IsTOrthonormalCols U_r) (hV : Matrix.IsTOrthonormalCols V_r)
    (hS₁ : Matrix.tMul S_r S_r_inv = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hS₂ : Matrix.tMul S_r_inv S_r = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hA : A = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) :
    Matrix.tMul A (Matrix.tMoorePenroseReal A) = Matrix.tMul U_r (Matrix.tTranspose U_r) ∧
      Matrix.tMul (Matrix.tMoorePenroseReal A) A = Matrix.tMul V_r (Matrix.tTranspose V_r) :=
  ⟨tMul_tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv hU hV hS₁ hS₂ hA,
   tMoorePenroseReal_tMul_eq_of_isTOrthonormalCols_mul_inv hU hV hS₁ hS₂ hA⟩

/-! ### 3. Erratum 3: Equation `(4)` & Lemma 11 -/

/-- First `2 × 2` real symmetric positive semidefinite matrix `diag(1, 0)` witnessing the
failure of Equation `(4)`. -/
def erratumMatA₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single 0 0 1

theorem erratumMatA₁_def :
    erratumMatA₁ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem erratumMatA₁_apply (i j : Fin 2) :
    erratumMatA₁ i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) i j = _
  rw [Matrix.single_apply]
  simp [eq_comm]

/-- Second `2 × 2` real symmetric positive semidefinite matrix `diag(0, 1)` witnessing the
failure of Equation `(4)`. -/
def erratumMatA₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single 1 1 1

theorem erratumMatA₂_def :
    erratumMatA₂ = Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem erratumMatA₂_apply (i j : Fin 2) :
    erratumMatA₂ i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) i j = _
  rw [Matrix.single_apply]
  simp [eq_comm]

/-- `erratumMatA₁` is symmetric positive semidefinite. -/
theorem erratumMatA₁_posSemidef : erratumMatA₁.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [and_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, erratumMatA₁_apply]
    norm_num
    exact mul_self_nonneg (x 0)

/-- `erratumMatA₂` is symmetric positive semidefinite. -/
theorem erratumMatA₂_posSemidef : erratumMatA₂.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [and_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, erratumMatA₂_apply]
    norm_num
    exact mul_self_nonneg (x 1)

/-- The sum `erratumMatA₁ + erratumMatA₂` equals the `2 × 2` identity matrix. -/
theorem erratumMatA₁_add_erratumMatA₂ :
    erratumMatA₁ + erratumMatA₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Counterexample to Equation `(4)` (, line 591)**:
`‖erratumMatA₁ + erratumMatA₂‖₂² = 1 < 2 = ‖erratumMatA₁‖₂² + ‖erratumMatA₂‖₂²`. -/
theorem erratum_eq4_matrix_counterexample :
    Matrix.l2OpNorm (erratumMatA₁ + erratumMatA₂) ^ 2 <
      Matrix.l2OpNorm erratumMatA₁ ^ 2 + Matrix.l2OpNorm erratumMatA₂ ^ 2 := by
  have hn1 : Matrix.l2OpNorm erratumMatA₁ = 1 := by
    rw [erratumMatA₁_def, Matrix.l2OpNorm_single]; norm_num
  have hn2 : Matrix.l2OpNorm erratumMatA₂ = 1 := by
    rw [erratumMatA₂_def, Matrix.l2OpNorm_single]; norm_num
  rw [erratumMatA₁_add_erratumMatA₂, Matrix.l2OpNorm_one, hn1, hn2]
  norm_num

/-- First `2 × 2 × 1` T-symmetric T-positive semidefinite tensor with frontal slice
`erratumMatA₁ = diag(1, 0)`. -/
def erratumTensorA₁ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ erratumMatA₁

theorem erratumTensorA₁_def :
    erratumTensorA₁ = fun _ : Fin 1 ↦ erratumMatA₁ := by
  rfl

@[simp, grind =]
theorem erratumTensorA₁_apply (k : Fin 1) (i j : Fin 2) :
    erratumTensorA₁ k i j = if i = 0 ∧ j = 0 then 1 else 0 :=
  erratumMatA₁_apply i j

/-- Second `2 × 2 × 1` T-symmetric T-positive semidefinite tensor with frontal slice
`erratumMatA₂ = diag(0, 1)`. -/
def erratumTensorA₂ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ erratumMatA₂

theorem erratumTensorA₂_def :
    erratumTensorA₂ = fun _ : Fin 1 ↦ erratumMatA₂ := by
  rfl

@[simp, grind =]
theorem erratumTensorA₂_apply (k : Fin 1) (i j : Fin 2) :
    erratumTensorA₂ k i j = if i = 1 ∧ j = 1 then 1 else 0 :=
  erratumMatA₂_apply i j

/-- `erratumTensorA₁` is T-positive semidefinite (`Matrix.IsTPSD`). -/
theorem erratumTensorA₁_isTPSD : Matrix.IsTPSD erratumTensorA₁ := by
  rw [Matrix.isTPSD_iff, Matrix.isTSymmetric_iff]
  refine ⟨?_, fun X ↦ ?_⟩
  · ext k i j; simp [Matrix.tTranspose_apply, and_comm]
  · rw [Matrix.tFrobInner_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.tMul_entry, erratumTensorA₁_apply, Fin.sum_univ_two]
    norm_num
    exact mul_self_nonneg (X 0 0 0)

/-- `erratumTensorA₂` is T-positive semidefinite (`Matrix.IsTPSD`). -/
theorem erratumTensorA₂_isTPSD : Matrix.IsTPSD erratumTensorA₂ := by
  rw [Matrix.isTPSD_iff, Matrix.isTSymmetric_iff]
  refine ⟨?_, fun X ↦ ?_⟩
  · ext k i j; simp [Matrix.tTranspose_apply, and_comm]
  · rw [Matrix.tFrobInner_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.tMul_entry, erratumTensorA₂_apply, Fin.sum_univ_two]
    norm_num
    exact mul_self_nonneg (X 0 1 0)

/-- **Counterexample to Lemma 11 (, line 595)**:
`‖erratumTensorA₁ + erratumTensorA₂‖₂² = 1 < 2 = ‖erratumTensorA₁‖₂² + ‖erratumTensorA₂‖₂²`. -/
theorem erratum_lemma11_tensor_counterexample :
    tSpectralNorm (erratumTensorA₁ + erratumTensorA₂) ^ 2 <
      tSpectralNorm erratumTensorA₁ ^ 2 + tSpectralNorm erratumTensorA₂ ^ 2 := by
  have hsum : erratumTensorA₁ + erratumTensorA₂ = Matrix.tIdentity (Fin 2) 1 ℝ := by
    ext k i j; fin_cases k; fin_cases i <;> fin_cases j <;> simp [Matrix.tIdentity_apply]
  have hb1 : Matrix.tCirc erratumTensorA₁ =
      Matrix.single ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2)) (1 : ℝ) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p; fin_cases q; fin_cases i <;> fin_cases j <;> simp [Matrix.tCirc_apply]
  have hb2 : Matrix.tCirc erratumTensorA₂ =
      Matrix.single ((0 : Fin 1), (1 : Fin 2)) ((0 : Fin 1), (1 : Fin 2)) (1 : ℝ) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p; fin_cases q; fin_cases i <;> fin_cases j <;> simp [Matrix.tCirc_apply]
  have hn1 : tSpectralNorm erratumTensorA₁ = 1 := by
    rw [tSpectralNorm_def, hb1, Matrix.l2OpNorm_single]; norm_num
  have hn2 : tSpectralNorm erratumTensorA₂ = 1 := by
    rw [tSpectralNorm_def, hb2, Matrix.l2OpNorm_single]; norm_num
  rw [hsum, tSpectralNorm_def, Matrix.tCirc_tIdentity, Matrix.l2OpNorm_one, hn1, hn2]
  norm_num

private lemma dotProduct_mulVec_eq_errata {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma l2OpNorm_le_l2OpNorm_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.l2OpNorm A ≤ Matrix.l2OpNorm (A + B) := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · have hA0 : A = 0 := Subsingleton.elim A 0
    rw [hA0, Matrix.l2OpNorm_zero]
    exact Matrix.l2OpNorm_nonneg _
  · have hA_herm : A.IsHermitian := hA.isHermitian
    let U : Matrix n n ℝ := (hA_herm.eigenvectorUnitary : Matrix n n ℝ)
    let d : n → ℝ := hA_herm.eigenvalues
    have hU_mul_self : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    have hU_self_mul : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
    have hspec : A = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA_herm.spectral_theorem
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
    have hd_nonneg : ∀ i : n, 0 ≤ d i := fun i ↦ by
      have heig : A *ᵥ (fun r ↦ U r i) = d i • (fun r ↦ U r i) := by
        simpa [U, d] using hA_herm.mulVec_eigenvectorBasis i
      have hnorm : (fun r ↦ U r i) ⬝ᵥ (fun r ↦ U r i) = 1 := by
        simpa [Matrix.mul_apply, dotProduct] using congrFun₂ hU_mul_self i i
      have hquad := hA.dotProduct_mulVec_nonneg (fun r ↦ U r i)
      rwa [star_trivial, heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hquad
    have hA_le_d : Matrix.l2OpNorm A ≤ d i₀ := by
      rw [Matrix.l2OpNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (hd_nonneg i₀) fun x ↦ ?_
      let z : n → ℝ := Uᵀ *ᵥ x.ofLp
      have hz_sq : ∑ i : n, z i ^ 2 = ‖x‖ ^ 2 := by
        have hz_dot : ∑ i : n, z i ^ 2 = z ⬝ᵥ z := by simp [dotProduct, sq]
        rw [hz_dot]
        have hz_eq : z ⬝ᵥ z = x.ofLp ⬝ᵥ x.ofLp := by
          calc
            (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) =
                ((Uᵀ)ᵀ *ᵥ (Uᵀ *ᵥ x.ofLp)) ⬝ᵥ x.ofLp := dotProduct_mulVec_eq_errata Uᵀ _ x.ofLp
            _ = ((U * Uᵀ) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by
              rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
            _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU_self_mul, Matrix.one_mulVec]
        rw [hz_eq, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have hAx_sq : ‖Matrix.toEuclideanRectCLM A x‖ ^ 2 = ∑ i : n, (d i * z i) ^ 2 := by
        have h1 : ‖Matrix.toEuclideanRectCLM A x‖ ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
        have hAx : A *ᵥ x.ofLp = U *ᵥ (Matrix.diagonal d *ᵥ z) := by
          rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1, hAx, dotProduct_mulVec_eq_errata U, Matrix.mulVec_mulVec, hU_mul_self,
          Matrix.one_mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.mulVec_diagonal, sq]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hd_nonneg i₀) (norm_nonneg x))).mp ?_
      calc
        ‖Matrix.toEuclideanRectCLM A x‖ ^ 2 = ∑ i : n, (d i * z i) ^ 2 := hAx_sq
        _ ≤ ∑ i : n, d i₀ ^ 2 * z i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (hd_nonneg i) (hd_nonneg i₀)).mpr (hi₀ i (Finset.mem_univ i)))
            (sq_nonneg (z i))
        _ = d i₀ ^ 2 * ∑ i : n, z i ^ 2 := by rw [← Finset.mul_sum]
        _ = (d i₀ * ‖x‖) ^ 2 := by rw [hz_sq]; ring
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun r ↦ U r i₀
    have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [v, Matrix.mul_apply, dotProduct, sq] using congrFun₂ hU_mul_self i₀ i₀)
    have hAv : A *ᵥ v.ofLp = d i₀ • v.ofLp := by
      simpa [U, d, v] using hA_herm.mulVec_eigenvectorBasis i₀
    have hvAv : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = d i₀ := by
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        simpa [v, Matrix.mul_apply, dotProduct] using congrFun₂ hU_mul_self i₀ i₀
      rw [hAv, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hBv : 0 ≤ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
      simpa [star_trivial] using hB.dotProduct_mulVec_nonneg v.ofLp
    have hd_le_quad : d i₀ ≤ v.ofLp ⬝ᵥ ((A + B) *ᵥ v.ofLp) := by
      rw [Matrix.add_mulVec, dotProduct_add, hvAv]; linarith
    have hquad_le : v.ofLp ⬝ᵥ ((A + B) *ᵥ v.ofLp) ≤ Matrix.l2OpNorm (A + B) := by
      have hinner :
          inner ℝ v (Matrix.toEuclideanRectCLM (A + B) v) =
            v.ofLp ⬝ᵥ ((A + B) *ᵥ v.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp [dotProduct, Matrix.add_mulVec]
      rw [← hinner]
      calc
        inner ℝ v (Matrix.toEuclideanRectCLM (A + B) v) ≤
            ‖v‖ * ‖Matrix.toEuclideanRectCLM (A + B) v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (Matrix.l2OpNorm (A + B) * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanRectCLM (A + B)).le_opNorm v)
            (norm_nonneg v)
        _ = Matrix.l2OpNorm (A + B) := by rw [hv_norm]; ring
    exact hA_le_d.trans (hd_le_quad.trans hquad_le)

/-- **Repaired Equation `(4)` (, linear spectral-norm monotonicity)**:
For a finite family of symmetric positive semidefinite matrices `A i`,
`‖A j‖₂ ≤ ‖∑ i ∈ s, A i‖₂` for every `j ∈ s`. -/
theorem erratum_eq4_matrix_repaired_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (A : ι → Matrix n n ℝ) (hA : ∀ i ∈ s, (A i).PosSemidef)
    {j : ι} (hj : j ∈ s) :
    Matrix.l2OpNorm (A j) ≤ Matrix.l2OpNorm (∑ i ∈ s, A i) := by
  classical
  have hsplit : ∑ i ∈ s, A i = A j + ∑ i ∈ s.erase j, A i :=
    (Finset.add_sum_erase s A hj).symm
  have hrest : (∑ i ∈ s.erase j, A i).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun i hi ↦ ?_
    exact hA i (Finset.mem_of_mem_erase hi)
  rw [hsplit]
  exact l2OpNorm_le_l2OpNorm_add_of_posSemidef (hA j hj) hrest

/-- **Repaired Equation `(4)` (, squared form used in line 608)**:
For a finite family of symmetric positive semidefinite matrices `A i`,
`‖A j‖₂² ≤ ‖∑ i ∈ s, A i‖₂²` for every `j ∈ s`. -/
theorem erratum_eq4_matrix_repaired_sq_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (A : ι → Matrix n n ℝ) (hA : ∀ i ∈ s, (A i).PosSemidef)
    {j : ι} (hj : j ∈ s) :
    Matrix.l2OpNorm (A j) ^ 2 ≤ Matrix.l2OpNorm (∑ i ∈ s, A i) ^ 2 :=
  (sq_le_sq₀ (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg _)).mpr
    (erratum_eq4_matrix_repaired_le s A hA hj)

/-- **Repaired Lemma 11 (, linear spectral-norm monotonicity)**:
For a finite family of T-positive semidefinite tensors `A i`,
`‖A j‖₂ ≤ ‖∑ i ∈ s, A i‖₂` for every `j ∈ s`. -/
theorem erratum_lemma11_tensor_repaired_le {ι : Type*} {n n₃ : ℕ}
    (s : Finset ι) (A : ι → Fin n₃ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i ∈ s, Matrix.IsTPSD (A i)) {j : ι} (hj : j ∈ s) :
    tSpectralNorm (A j) ≤ tSpectralNorm (∑ i ∈ s, A i) :=
  tSpectralNorm_le_sum_of_isTPSD hA hj

/-- **Repaired Lemma 11 (, squared form used in line 608)**:
For a finite family of T-positive semidefinite tensors `A i`,
`‖A j‖₂² ≤ ‖∑ i ∈ s, A i‖₂²` for every `j ∈ s`. -/
theorem erratum_lemma11_tensor_repaired_sq_le {ι : Type*} {n n₃ : ℕ}
    (s : Finset ι) (A : ι → Fin n₃ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i ∈ s, Matrix.IsTPSD (A i)) {j : ι} (hj : j ∈ s) :
    tSpectralNorm (A j) ^ 2 ≤ tSpectralNorm (∑ i ∈ s, A i) ^ 2 :=
  tSpectralNorm_sq_le_sum_sq_of_isTPSD hA hj

end Papers.arxiv_2504_04989
