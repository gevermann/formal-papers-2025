module

public import Papers.arxiv_2511_13354.SpectralDecoupling.Diagonalization

/-!
# Orthogonal Rotation Matrix, Diagonalization, and Zero-Coupling Limits

Orthogonal `2 × 2` rotation matrix `Q(ψ)` (`\eqref{eq72}`), complexification `Q_ℂ(ψ)`, diagonal
eigenvalue matrix `diag(a₁, a₂)`, orthogonality and inverse formulas, frequency-matrix invariance
`Q_ℂ(ψ)ᵀ Γ Q_ℂ(ψ) = Γ`, similarity diagonalization `Q(ψ)ᵀ C Q(ψ) = diag(a₁, a₂)` under
`IsWellPosedQC`, decoupled `R3 = 0` diagonalizations (Remark `\ref{rem1}`), and zero-coupling
asymptotic limits as `R3 → 0` for Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva,
*"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354`,
CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff Topology

/-! ### Orthogonal Rotation Matrix `Q`, Diagonalization, and Zero-Coupling Limits -/

section EigenvectorsAndRotation

/-- `2 × 2` real orthogonal rotation matrix `Q(ψ) = [[cos ψ, -sin ψ], [sin ψ, cos ψ]]`. -/
noncomputable def qcRotationMatrix (psi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos psi else -Real.sin psi)
    else (if j = 0 then Real.sin psi else Real.cos psi)

/-- Definitional unfolding of `qcRotationMatrix`. -/
lemma qcRotationMatrix_def (psi : ℝ) :
    qcRotationMatrix psi = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos psi else -Real.sin psi)
      else (if j = 0 then Real.sin psi else Real.cos psi) := by rfl

/-- Entrywise evaluation of `qcRotationMatrix psi`. -/
@[simp, grind =] lemma qcRotationMatrix_apply (psi : ℝ) (i j : Fin 2) :
    qcRotationMatrix psi i j =
      if i = 0 then (if j = 0 then Real.cos psi else -Real.sin psi)
      else (if j = 0 then Real.sin psi else Real.cos psi) := by rfl

/-- At angle `0`, `qcRotationMatrix 0` is the identity matrix. -/
@[simp, grind =] lemma qcRotationMatrix_zero :
    qcRotationMatrix 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Complexified `2 × 2` rotation matrix `(qcRotationMatrix psi).map Complex.ofReal`. -/
noncomputable def qcRotationMatrixC (psi : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (qcRotationMatrix psi).map Complex.ofReal

/-- Definitional unfolding of `qcRotationMatrixC`. -/
lemma qcRotationMatrixC_def (psi : ℝ) :
    qcRotationMatrixC psi = (qcRotationMatrix psi).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `qcRotationMatrixC psi`. -/
@[simp, grind =] lemma qcRotationMatrixC_apply (psi : ℝ) (i j : Fin 2) :
    qcRotationMatrixC psi i j = ((qcRotationMatrix psi i j : ℝ) : ℂ) := by rfl

/-- At angle `0`, `qcRotationMatrixC 0` is the identity matrix. -/
@[simp, grind =] lemma qcRotationMatrixC_zero :
    qcRotationMatrixC 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `2 × 2` real diagonal matrix `diag(a₁, a₂)`. -/
def qcDiagMatrix (a1 a2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then a1 else a2) else 0

/-- Definitional unfolding of `qcDiagMatrix`. -/
lemma qcDiagMatrix_def (a1 a2 : ℝ) :
    qcDiagMatrix a1 a2 = Matrix.of fun i j ↦ if i = j then (if i = 0 then a1 else a2) else 0 := by
  rfl

/-- Entrywise evaluation of `qcDiagMatrix a1 a2`. -/
@[simp, grind =] lemma qcDiagMatrix_apply (a1 a2 : ℝ) (i j : Fin 2) :
    qcDiagMatrix a1 a2 i j = if i = j then (if i = 0 then a1 else a2) else 0 := by rfl

/-- `qcDiagMatrix a1 a2` is symmetric. -/
@[simp] lemma qcDiagMatrix_isSymm (a1 a2 : ℝ) : (qcDiagMatrix a1 a2).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Complexified `2 × 2` diagonal matrix `(qcDiagMatrix a1 a2).map Complex.ofReal`. -/
def qcDiagMatrixC (a1 a2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (qcDiagMatrix a1 a2).map Complex.ofReal

/-- Definitional unfolding of `qcDiagMatrixC`. -/
lemma qcDiagMatrixC_def (a1 a2 : ℝ) :
    qcDiagMatrixC a1 a2 = (qcDiagMatrix a1 a2).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `qcDiagMatrixC a1 a2`. -/
@[simp, grind =] lemma qcDiagMatrixC_apply (a1 a2 : ℝ) (i j : Fin 2) :
    qcDiagMatrixC a1 a2 i j = ((qcDiagMatrix a1 a2 i j : ℝ) : ℂ) := by rfl

/-- `qcDiagMatrixC a1 a2` is symmetric. -/
@[simp] lemma qcDiagMatrixC_isSymm (a1 a2 : ℝ) : (qcDiagMatrixC a1 a2).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Left orthogonality `Q(ψ)ᵀ * Q(ψ) = I₂` for all `ψ : ℝ`. -/
@[simp, grind =] theorem qcRotationMatrix_transpose_mul (psi : ℝ) :
    (qcRotationMatrix psi)ᵀ * qcRotationMatrix psi = 1 := by
  have hsc := Real.sin_sq_add_cos_sq psi
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Right orthogonality `Q(ψ) * Q(ψ)ᵀ = I₂` for all `ψ : ℝ`. -/
@[simp, grind =] theorem qcRotationMatrix_mul_transpose (psi : ℝ) :
    qcRotationMatrix psi * (qcRotationMatrix psi)ᵀ = 1 := by
  have hsc := Real.sin_sq_add_cos_sq psi
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Unit determinant `det Q(ψ) = 1` for all `ψ : ℝ`. -/
@[simp, grind =] theorem det_qcRotationMatrix (psi : ℝ) :
    (qcRotationMatrix psi).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [qcRotationMatrix_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  linarith [Real.sin_sq_add_cos_sq psi]

/-- `qcRotationMatrix psi` is invertible (`IsUnit`) for all `ψ : ℝ`. -/
lemma isUnit_qcRotationMatrix (psi : ℝ) : IsUnit (qcRotationMatrix psi) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_qcRotationMatrix]
  exact isUnit_one

/-- Exact inverse `Q(ψ)⁻¹ = Q(ψ)ᵀ` for all `ψ : ℝ`. -/
@[simp, grind =] theorem inv_qcRotationMatrix (psi : ℝ) :
    (qcRotationMatrix psi)⁻¹ = (qcRotationMatrix psi)ᵀ :=
  Matrix.inv_eq_right_inv (qcRotationMatrix_mul_transpose psi)

private lemma matrix_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_map_ofReal_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := by rfl

/-- Complexified left orthogonality `Q_ℂ(ψ)ᵀ * Q_ℂ(ψ) = I₂` for all `ψ : ℝ`. -/
@[simp, grind =] theorem qcRotationMatrixC_transpose_mul (psi : ℝ) :
    (qcRotationMatrixC psi)ᵀ * qcRotationMatrixC psi = 1 := by
  rw [qcRotationMatrixC_def, matrix_map_ofReal_transpose, matrix_map_ofReal_mul,
    qcRotationMatrix_transpose_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Complexified right orthogonality `Q_ℂ(ψ) * Q_ℂ(ψ)ᵀ = I₂` for all `ψ : ℝ`. -/
@[simp, grind =] theorem qcRotationMatrixC_mul_transpose (psi : ℝ) :
    qcRotationMatrixC psi * (qcRotationMatrixC psi)ᵀ = 1 := by
  rw [qcRotationMatrixC_def, matrix_map_ofReal_transpose, matrix_map_ofReal_mul,
    qcRotationMatrix_mul_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Unit determinant `det Q_ℂ(ψ) = 1` for all `ψ : ℝ`. -/
@[simp, grind =] theorem det_qcRotationMatrixC (psi : ℝ) :
    (qcRotationMatrixC psi).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [qcRotationMatrixC_apply, qcRotationMatrix_apply, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false]
  norm_cast
  linarith [Real.sin_sq_add_cos_sq psi, show Real.cos psi * Real.cos psi = Real.cos psi ^ 2 by ring,
    show -Real.sin psi * Real.sin psi = -(Real.sin psi ^ 2) by ring]

/-- `qcRotationMatrixC psi` is invertible (`IsUnit`) for all `ψ : ℝ`. -/
lemma isUnit_qcRotationMatrixC (psi : ℝ) : IsUnit (qcRotationMatrixC psi) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_qcRotationMatrixC]
  exact isUnit_one

/-- Exact complexified inverse `Q_ℂ(ψ)⁻¹ = Q_ℂ(ψ)ᵀ` for all `ψ : ℝ`. -/
@[simp, grind =] theorem inv_qcRotationMatrixC (psi : ℝ) :
    (qcRotationMatrixC psi)⁻¹ = (qcRotationMatrixC psi)ᵀ :=
  Matrix.inv_eq_right_inv (qcRotationMatrixC_mul_transpose psi)

/-- Invariance of the frequency matrix under orthogonal rotation:
`Q_ℂ(ψ)ᵀ * Γ * Q_ℂ(ψ) = Γ`. -/
@[simp, grind =] theorem qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul
    (psi rho omega : ℝ) :
    (qcRotationMatrixC psi)ᵀ * qcFrequencyMatrixC rho omega * qcRotationMatrixC psi =
      qcFrequencyMatrixC rho omega := by
  rw [qcFrequencyMatrixC_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    qcRotationMatrixC_transpose_mul]

/-- Inverse-conjugation invariance of the frequency matrix:
`Q_ℂ(ψ)⁻¹ * Γ * Q_ℂ(ψ) = Γ`. -/
theorem inv_qcRotationMatrixC_mul_qcFrequencyMatrixC_mul (psi rho omega : ℝ) :
    (qcRotationMatrixC psi)⁻¹ * qcFrequencyMatrixC rho omega * qcRotationMatrixC psi =
      qcFrequencyMatrixC rho omega := by
  rw [inv_qcRotationMatrixC, qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul]

private lemma qcRotationMatrix_qcAngle_eq_eigenvectors {c44 R3 K2 : ℝ}
    (h : R3 ≠ 0 ∨ c44 < K2) :
    qcRotationMatrix (qcAngle c44 R3 K2) =
      Matrix.of fun i j ↦
        if j = 0 then qcEigenvectorOne c44 R3 K2 i else qcEigenvectorTwo c44 R3 K2 i := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · simp [cos_qcAngle h]
  · simp only [Matrix.of_apply, qcRotationMatrix_apply, Fin.isValue, Fin.reduceEq, ite_true,
      ite_false]
    rw [qcEigenvectorTwo_eq_div_qcEigenvectorNorm, sin_qcAngle_of_ne_or_lt h]
    simp only [Fin.isValue, ite_true, neg_div]
  · simp [sin_qcAngle_of_ne_or_lt h]
  · simp only [Matrix.of_apply, qcRotationMatrix_apply, Fin.isValue, Fin.reduceEq, ite_false]
    rw [qcEigenvectorTwo_eq_div_qcEigenvectorNorm, cos_qcAngle h]
    simp only [Fin.isValue, Fin.reduceEq, ite_false]

private theorem qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul_of_norm_pos
    {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    (qcRotationMatrix (qcAngle c44 R3 K2))ᵀ * qcConstitutiveMatrix c44 R3 K2 *
        qcRotationMatrix (qcAngle c44 R3 K2) =
      qcDiagMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) := by
  have hQ := qcRotationMatrix_qcAngle_eq_eigenvectors h
  have h1 := qcConstitutiveMatrix_mulVec_eigenvectorOne h
  have h2 := qcConstitutiveMatrix_mulVec_eigenvectorTwo h
  have h11 := qcEigenvectorOne_dotProduct_self h
  have h22 := qcEigenvectorTwo_dotProduct_self h
  have h12 := qcEigenvectorOne_dotProduct_qcEigenvectorTwo h
  have h21 : qcEigenvectorTwo c44 R3 K2 ⬝ᵥ qcEigenvectorOne c44 R3 K2 = 0 := by
    rw [dotProduct_comm]; exact h12
  have hcol0 : ∀ k, (qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix (qcAngle c44 R3 K2)) k 0 =
      qcEigenvaluePos c44 R3 K2 * qcEigenvectorOne c44 R3 K2 k := fun k ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ] using congr_fun h1 k
  have hcol1 : ∀ k, (qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix (qcAngle c44 R3 K2)) k 1 =
      qcEigenvalueNeg c44 R3 K2 * qcEigenvectorTwo c44 R3 K2 k := fun k ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ] using congr_fun h2 k
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one];
     rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply])
  · rw [hcol0 0, hcol0 1, hQ]
    simp only [Matrix.of_apply, qcDiagMatrix_apply, Fin.isValue, ite_true]
    rw [dotProduct, Fin.sum_univ_two] at h11
    linear_combination qcEigenvaluePos c44 R3 K2 * h11
  · rw [hcol1 0, hcol1 1, hQ]
    simp only [Matrix.of_apply, qcDiagMatrix_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [dotProduct, Fin.sum_univ_two] at h12
    linear_combination qcEigenvalueNeg c44 R3 K2 * h12
  · rw [hcol0 0, hcol0 1, hQ]
    simp only [Matrix.of_apply, qcDiagMatrix_apply, Fin.isValue, Fin.reduceEq, ite_false]
    rw [dotProduct, Fin.sum_univ_two] at h21
    linear_combination qcEigenvaluePos c44 R3 K2 * h21
  · rw [hcol1 0, hcol1 1, hQ]
    simp only [Matrix.of_apply, qcDiagMatrix_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [dotProduct, Fin.sum_univ_two] at h22
    linear_combination qcEigenvalueNeg c44 R3 K2 * h22

/-- Similarity diagonalization `Q(ψ)ᵀ * C * Q(ψ) = diag(a₁, a₂)` whenever `R3 ≠ 0`. -/
theorem qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul_of_ne
    {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    (qcRotationMatrix (qcAngle c44 R3 K2))ᵀ * qcConstitutiveMatrix c44 R3 K2 *
        qcRotationMatrix (qcAngle c44 R3 K2) =
      qcDiagMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) :=
  qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul_of_norm_pos (Or.inl hR3)

/-- Under `IsWellPosedQC c44 R3 K2`, `Q(ψ)ᵀ * C * Q(ψ) = diag(a₁, a₂)`. -/
theorem qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    (qcRotationMatrix (qcAngle c44 R3 K2))ᵀ * qcConstitutiveMatrix c44 R3 K2 *
        qcRotationMatrix (qcAngle c44 R3 K2) =
      qcDiagMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) :=
  qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul_of_ne
    ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne'

/-- Complexified similarity diagonalization `Q_ℂ(ψ)ᵀ * C_ℂ * Q_ℂ(ψ) = diag_ℂ(a₁, a₂)` under
`IsWellPosedQC c44 R3 K2`. -/
theorem qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    (qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ * qcConstitutiveMatrixC c44 R3 K2 *
        qcRotationMatrixC (qcAngle c44 R3 K2) =
      qcDiagMatrixC (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) := by
  rw [qcRotationMatrixC_def, qcConstitutiveMatrixC_def, qcDiagMatrixC_def,
    matrix_map_ofReal_transpose, matrix_map_ofReal_mul, matrix_map_ofReal_mul,
    qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h]

/-- Inverse form `Q(ψ)⁻¹ * C * Q(ψ) = diag(a₁, a₂)` under `IsWellPosedQC c44 R3 K2`. -/
theorem inv_qcRotationMatrix_mul_qcConstitutiveMatrix_mul
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    (qcRotationMatrix (qcAngle c44 R3 K2))⁻¹ * qcConstitutiveMatrix c44 R3 K2 *
        qcRotationMatrix (qcAngle c44 R3 K2) =
      qcDiagMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) := by
  rw [inv_qcRotationMatrix, qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h]

/-- Complexified inverse form `Q_ℂ(ψ)⁻¹ * C_ℂ * Q_ℂ(ψ) = diag_ℂ(a₁, a₂)` under
`IsWellPosedQC c44 R3 K2`. -/
theorem inv_qcRotationMatrixC_mul_qcConstitutiveMatrixC_mul
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    (qcRotationMatrixC (qcAngle c44 R3 K2))⁻¹ * qcConstitutiveMatrixC c44 R3 K2 *
        qcRotationMatrixC (qcAngle c44 R3 K2) =
      qcDiagMatrixC (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) := by
  rw [inv_qcRotationMatrixC, qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul h]

/-- Decoupled `R3 = 0` diagonalization at `ψ = 0`:
`Q(0)ᵀ * C(c44, 0, K2) * Q(0) = diag(c44, K2)`. -/
theorem qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul (c44 K2 : ℝ) :
    (qcRotationMatrix 0)ᵀ * qcConstitutiveMatrix c44 0 K2 * qcRotationMatrix 0 =
      qcDiagMatrix c44 K2 := by
  rw [qcRotationMatrix_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- When `R3 = 0` and `K2 ≤ c44`, `Q(0)` diagonalizes `C(c44, 0, K2)` to `diag(a₁, a₂)`. -/
theorem qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul_of_le
    {c44 K2 : ℝ} (hle : K2 ≤ c44) :
    (qcRotationMatrix 0)ᵀ * qcConstitutiveMatrix c44 0 K2 * qcRotationMatrix 0 =
      qcDiagMatrix (qcEigenvaluePos c44 0 K2) (qcEigenvalueNeg c44 0 K2) := by
  rw [qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul,
    qcEigenvaluePos_zero_coupling, qcEigenvalueNeg_zero_coupling, max_eq_left hle,
    min_eq_right hle]

/-- Complexified decoupled `R3 = 0` diagonalization at `ψ = 0`:
`Q_ℂ(0)ᵀ * C_ℂ(c44, 0, K2) * Q_ℂ(0) = diag_ℂ(c44, K2)`. -/
theorem qcRotationMatrixC_zero_transpose_mul_qcConstitutiveMatrixC_mul (c44 K2 : ℝ) :
    (qcRotationMatrixC 0)ᵀ * qcConstitutiveMatrixC c44 0 K2 * qcRotationMatrixC 0 =
      qcDiagMatrixC c44 K2 := by
  rw [qcRotationMatrixC_def, qcConstitutiveMatrixC_def, qcDiagMatrixC_def,
    matrix_map_ofReal_transpose, matrix_map_ofReal_mul, matrix_map_ofReal_mul,
    qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul]

/-- Decoupled `R3 = 0` diagonalization at `ψ = π / 2`:
`Q(π / 2)ᵀ * C(c44, 0, K2) * Q(π / 2) = diag(K2, c44)`. -/
theorem qcRotationMatrix_pi_div_two_transpose_mul_qcConstitutiveMatrix_mul (c44 K2 : ℝ) :
    (qcRotationMatrix (Real.pi / 2))ᵀ * qcConstitutiveMatrix c44 0 K2 *
        qcRotationMatrix (Real.pi / 2) =
      qcDiagMatrix K2 c44 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, qcRotationMatrix_apply,
      qcConstitutiveMatrix_apply, qcDiagMatrix_apply]

/-- When `R3 = 0` and `c44 < K2`, `qcAngle c44 0 K2 = π / 2` and `Q(qcAngle c44 0 K2)` diagonalizes
`C(c44, 0, K2)` to `diag(a₁, a₂) = diag(K2, c44)`. -/
theorem qcRotationMatrix_qcAngle_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) :
    (qcRotationMatrix (qcAngle c44 0 K2))ᵀ * qcConstitutiveMatrix c44 0 K2 *
        qcRotationMatrix (qcAngle c44 0 K2) =
      qcDiagMatrix (qcEigenvaluePos c44 0 K2) (qcEigenvalueNeg c44 0 K2) :=
  qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul_of_norm_pos (Or.inr hlt)

/-- Zero-coupling limit of the larger eigenvalue: `a₁(R3) → max c44 K2` as `R3 → 0`. -/
theorem tendsto_qcEigenvaluePos_zero_coupling (c44 K2 : ℝ) :
    Filter.Tendsto (fun R3 ↦ qcEigenvaluePos c44 R3 K2) (𝓝 0) (𝓝 (max c44 K2)) := by
  have hc : Continuous (fun R3 ↦ qcEigenvaluePos c44 R3 K2) := by
    simp only [qcEigenvaluePos_def, qcDiscriminant_def]; fun_prop
  simpa [qcEigenvaluePos_zero_coupling] using (hc.continuousAt (x := 0)).tendsto

/-- Zero-coupling limit of the smaller eigenvalue: `a₂(R3) → min c44 K2` as `R3 → 0`. -/
theorem tendsto_qcEigenvalueNeg_zero_coupling (c44 K2 : ℝ) :
    Filter.Tendsto (fun R3 ↦ qcEigenvalueNeg c44 R3 K2) (𝓝 0) (𝓝 (min c44 K2)) := by
  have hc : Continuous (fun R3 ↦ qcEigenvalueNeg c44 R3 K2) := by
    simp only [qcEigenvalueNeg_def, qcDiscriminant_def]; fun_prop
  simpa [qcEigenvalueNeg_zero_coupling] using (hc.continuousAt (x := 0)).tendsto

private lemma qcEigenvectorNorm_eq_mul_sqrt_one_add_sq {c44 R3 K2 : ℝ} (hR3 : 0 < R3) :
    qcEigenvectorNorm c44 R3 K2 =
      R3 * Real.sqrt (1 + ((qcEigenvaluePos c44 R3 K2 - c44) / R3) ^ 2) := by
  rw [qcEigenvectorNorm_def,
    show (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 + R3 ^ 2 =
      R3 ^ 2 * (1 + ((qcEigenvaluePos c44 R3 K2 - c44) / R3) ^ 2) by
      field_simp [hR3.ne']; ring,
    Real.sqrt_mul (sq_nonneg R3), Real.sqrt_sq hR3.le]

private lemma tendsto_qcEigenvaluePos_sub_div_zero_coupling_of_gt {c44 K2 : ℝ} (hlt : K2 < c44) :
    Filter.Tendsto (fun R3 ↦ (qcEigenvaluePos c44 R3 K2 - c44) / R3) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun R3 : ℝ ↦
      2 * R3 / (Real.sqrt (qcDiscriminant c44 R3 K2) + (c44 - K2))) := by
    refine Continuous.div (by fun_prop) ?_ fun R3 ↦ ?_
    · simp only [qcDiscriminant_def]; fun_prop
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sub_pos.mpr hlt))
  have ht : Filter.Tendsto
      (fun R3 : ℝ ↦ 2 * R3 / (Real.sqrt (qcDiscriminant c44 R3 K2) + (c44 - K2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R3 (hR3 : 0 < R3)
  have hden : Real.sqrt (qcDiscriminant c44 R3 K2) + (c44 - K2) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sub_pos.mpr hlt))
  have hsq : Real.sqrt (qcDiscriminant c44 R3 K2) ^ 2 = (c44 - K2) ^ 2 + 4 * R3 ^ 2 := by
    rw [Real.sq_sqrt (qcDiscriminant_nonneg c44 R3 K2), qcDiscriminant_def]
  rw [qcEigenvaluePos_def]
  field_simp [hR3.ne', hden]
  nlinarith

/-- Right-hand zero-coupling limit `cos ψ(R3) → 1` as `R3 → 0⁺` when `K2 < c44`. -/
theorem tendsto_cos_qcAngle_zero_coupling_of_gt {c44 K2 : ℝ} (hlt : K2 < c44) :
    Filter.Tendsto (fun R3 ↦ Real.cos (qcAngle c44 R3 K2)) (𝓝[>] 0) (𝓝 1) := by
  have ht := tendsto_qcEigenvaluePos_sub_div_zero_coupling_of_gt hlt
  have hlim : Filter.Tendsto (fun R3 ↦
      1 / Real.sqrt (1 + ((qcEigenvaluePos c44 R3 K2 - c44) / R3) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((ht.pow 2).const_add 1).sqrt
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div h1 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R3 (hR3 : 0 < R3)
  rw [cos_qcAngle (Or.inl hR3.ne'), qcEigenvectorNorm_eq_mul_sqrt_one_add_sq hR3]
  field_simp [hR3.ne']

/-- Right-hand zero-coupling limit `sin ψ(R3) → 0` as `R3 → 0⁺` when `K2 < c44`. -/
theorem tendsto_sin_qcAngle_zero_coupling_of_gt {c44 K2 : ℝ} (hlt : K2 < c44) :
    Filter.Tendsto (fun R3 ↦ Real.sin (qcAngle c44 R3 K2)) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_qcEigenvaluePos_sub_div_zero_coupling_of_gt hlt
  have hlim : Filter.Tendsto (fun R3 ↦
      ((qcEigenvaluePos c44 R3 K2 - c44) / R3) /
        Real.sqrt (1 + ((qcEigenvaluePos c44 R3 K2 - c44) / R3) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((ht.pow 2).const_add 1).sqrt
    simpa [Pi.div_def] using ht.div h1 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R3 (hR3 : 0 < R3)
  rw [sin_qcAngle hR3.ne', qcEigenvectorNorm_eq_mul_sqrt_one_add_sq hR3, div_mul_eq_div_div]

private lemma tendsto_qcEigenvectorNorm_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) :
    Filter.Tendsto (fun R3 ↦ qcEigenvectorNorm c44 R3 K2) (𝓝[>] 0) (𝓝 (K2 - c44)) := by
  have hc : Continuous (fun R3 ↦ qcEigenvectorNorm c44 R3 K2) := by
    simp only [qcEigenvectorNorm_def, qcEigenvaluePos_def, qcDiscriminant_def]; fun_prop
  have h0 : qcEigenvectorNorm c44 0 K2 = K2 - c44 := by
    rw [qcEigenvectorNorm_def, qcEigenvaluePos_zero_coupling, max_eq_right hlt.le]
    simpa using Real.sqrt_sq (sub_pos.mpr hlt).le
  simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand zero-coupling limit `cos ψ(R3) → 0` as `R3 → 0⁺` when `c44 < K2`. -/
theorem tendsto_cos_qcAngle_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) :
    Filter.Tendsto (fun R3 ↦ Real.cos (qcAngle c44 R3 K2)) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).div
    (tendsto_qcEigenvectorNorm_zero_coupling_of_lt hlt) (sub_pos.mpr hlt).ne'
  refine Filter.Tendsto.congr (fun R3 ↦ (cos_qcAngle (Or.inr hlt)).symm) ?_
  simpa [Pi.div_def] using hlim

/-- Right-hand zero-coupling limit `sin ψ(R3) → 1` as `R3 → 0⁺` when `c44 < K2`. -/
theorem tendsto_sin_qcAngle_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) :
    Filter.Tendsto (fun R3 ↦ Real.sin (qcAngle c44 R3 K2)) (𝓝[>] 0) (𝓝 1) := by
  have hnum : Filter.Tendsto (fun R3 ↦ qcEigenvaluePos c44 R3 K2 - c44)
      (𝓝[>] 0) (𝓝 (K2 - c44)) := by
    simpa [max_eq_right hlt.le] using
      ((tendsto_qcEigenvaluePos_zero_coupling c44 K2).mono_left nhdsWithin_le_nhds).sub_const c44
  have hlim := hnum.div (tendsto_qcEigenvectorNorm_zero_coupling_of_lt hlt) (sub_pos.mpr hlt).ne'
  refine Filter.Tendsto.congr (fun R3 ↦ (sin_qcAngle_of_ne_or_lt (Or.inr hlt)).symm) ?_
  simpa [Pi.div_def, div_self (sub_pos.mpr hlt).ne'] using hlim

end EigenvectorsAndRotation

end Papers.arxiv_2511_13354
