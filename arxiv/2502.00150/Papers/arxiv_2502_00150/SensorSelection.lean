module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2502_00150.ExpectedInformationGain

import PaperLib.Analysis.Matrix.LogDetLoewner
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sensor Selection Operators and Experimental Design Criterion for WC4D-Var

This module formalizes Section 3.3 of Alexanderian, Díaz, Rao, and
Saibaba (`arXiv:2502.00150`):

- **Sensor selection operators**: selection matrices
  `S ∈ ℝ^{n_s × k}` choosing `k` distinct candidate sensor indices, orthonormality
  `S^\top S = I_k`, orthogonal-projector bounds `S S^\top ≤ I_{n_s}`, and spatiotemporal
  Kronecker extension `I_{n_T+1} ⊗ S`.
- **Homoscedastic diagonal noise assumption**:
  `R_\ell = \sigma_\ell^2 I_{n_s}` for `0 ≤ \ell ≤ n_T`.
- **Selected WC4D-Var D-optimality criterion**:
  `\phi_{\mathrm{EIG}}(S) = \log\det(I + A (I \otimes S)(I \otimes S)^\top A^\top)`,
  nonnegativity, dominance `\phi_{\mathrm{EIG}}(S) ≤ \phi_{\mathrm{EIG}}`, and monotonicity
  under enlarging the selected sensor set.

## Source correspondence

- `3eig.tex`:
  - `\label{assumption:diag_R}`: `LinearGaussianAssimilation.IsHomoscedasticDiagNoise`.
  - `\label{def:EIG_S}`: `SensorSelection`, `SensorSelection.toMatrix`,
    `SensorSelection.spatioTemporalMatrix`, `LinearGaussianAssimilation.wcCriterionSelected`,
    `LinearGaussianAssimilation.wcCriterionSelected_mono`.
-/

public section

noncomputable section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_00150

/-! ### Sensor Selection Operators (Section 3.3) -/

/-- A binary sensor placement selecting `k` distinct candidate locations out of `ns`. -/
@[ext]
structure SensorSelection (ns k : ℕ) where
  /-- Injection mapping each active sensor slot `Fin k` to a distinct candidate sensor `Fin ns`. -/
  idx : Fin k ↪ Fin ns

namespace SensorSelection

variable {ns k : ℕ} (S : SensorSelection ns k)

/-- Binary selection matrix `S ∈ ℝ^{n_s × k}` whose columns are standard basis vectors
`e_{idx(j)}`. -/
def toMatrix : Matrix (Fin ns) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = S.idx j then 1 else 0

@[simp]
theorem toMatrix_apply (i : Fin ns) (j : Fin k) :
    S.toMatrix i j = if i = S.idx j then 1 else 0 := by
  simp [toMatrix]

/-- Orthonormality of selected columns: `S^\top S = I_k`. -/
theorem transpose_mul_self : S.toMatrixᵀ * S.toMatrix = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply, Matrix.one_apply]
  by_cases h : j₁ = j₂
  · subst h
    simp [Finset.sum_ite_eq']
  · have hne : S.idx j₁ ≠ S.idx j₂ := fun heq ↦ h (S.idx.injective heq)
    simp only [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = S.idx j₁
    · subst hi
      simp [hne]
    · simp [hi]

/-- Diagonal projection entries of `S S^\top`. -/
theorem mul_transpose_apply (i₁ i₂ : Fin ns) :
    (S.toMatrix * S.toMatrixᵀ) i₁ i₂ =
      if i₁ = i₂ ∧ i₁ ∈ Set.range S.idx then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply, Set.mem_range]
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hmem : ∃ j, S.idx j = i₁
    · obtain ⟨j₀, hj₀⟩ := hmem
      have hcond : i₁ = i₁ ∧ ∃ y, S.idx y = i₁ := ⟨rfl, j₀, hj₀⟩
      rw [show (if i₁ = i₁ ∧ ∃ y, S.idx y = i₁ then (1 : ℝ) else 0) = 1 from by
        simp [hcond]]
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀.symm]
      · intro j _ hj_ne
        have hne : i₁ ≠ S.idx j := fun heq ↦ hj_ne (S.idx.injective (hj₀.trans heq).symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    · simp only [hmem, and_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i₁ ≠ S.idx j := fun heq ↦ hmem ⟨j, heq.symm⟩
      simp [hne]
  · simp only [hi, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : i₁ = S.idx j
    · subst hj
      simp [Ne.symm hi]
    · simp [hj]

/-- Orthogonal projector contraction bound `S S^\top ≤ I_{n_s}` in the Loewner order. -/
theorem mul_transpose_le_one : S.toMatrix * S.toMatrixᵀ ≤ 1 := by
  have hdiag :
      S.toMatrix * S.toMatrixᵀ =
        Matrix.diagonal (fun i : Fin ns ↦ if i ∈ Set.range S.idx then (1 : ℝ) else 0) := by
    ext i₁ i₂
    rw [S.mul_transpose_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi]
  rw [hdiag, Matrix.le_iff]
  have hdiff :
      (1 : Matrix (Fin ns) (Fin ns) ℝ) -
        Matrix.diagonal (fun i : Fin ns ↦ if i ∈ Set.range S.idx then (1 : ℝ) else 0) =
      Matrix.diagonal (fun i : Fin ns ↦ if i ∈ Set.range S.idx then (0 : ℝ) else 1) := by
    ext i₁ i₂
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hmem : i₁ ∈ Set.range S.idx <;> simp [hmem]
    · simp [hi]
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hmem : i ∈ Set.range S.idx <;> simp [hmem]

/-- Monotonicity of the sensor projector `S_1 S_1^\top ≤ S_2 S_2^\top` when
`range S_1.idx ⊆ range S_2.idx`. -/
theorem mul_transpose_le_of_range_subset {k₂ : ℕ} {S₂ : SensorSelection ns k₂}
    (hsub : Set.range S.idx ⊆ Set.range S₂.idx) :
    S.toMatrix * S.toMatrixᵀ ≤ S₂.toMatrix * S₂.toMatrixᵀ := by
  rw [Matrix.le_iff]
  have hdiff :
      S₂.toMatrix * S₂.toMatrixᵀ - S.toMatrix * S.toMatrixᵀ =
        Matrix.diagonal
          (fun i : Fin ns ↦ if i ∈ Set.range S₂.idx \ Set.range S.idx then (1 : ℝ) else 0) := by
    ext i₁ i₂
    simp only [Matrix.sub_apply, S₂.mul_transpose_apply, S.mul_transpose_apply,
      Matrix.diagonal_apply, Set.mem_sdiff]
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases h2 : i₁ ∈ Set.range S₂.idx <;> by_cases h1 : i₁ ∈ Set.range S.idx
      · simp [h2, h1]
      · simp [h2, h1]
      · exact absurd (hsub h1) h2
      · simp [h2, h1]
    · simp [hi]
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hmem : i ∈ Set.range S₂.idx \ Set.range S.idx <;> simp [hmem]

/-- Spatiotemporal sensor selection matrix `I_{n_T+1} ⊗ S ∈ ℝ^{((n_T+1)n_s) × ((n_T+1)k)}`. -/
def spatioTemporalMatrix (nT : ℕ) :
    Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin k) ℝ :=
  (1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ S.toMatrix

theorem spatioTemporalMatrix_def (nT : ℕ) :
    S.spatioTemporalMatrix nT =
      (1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ S.toMatrix := by rfl

/-- Column orthonormality `(I_{n_T+1} ⊗ S)^\top (I_{n_T+1} ⊗ S) = I`. -/
theorem spatioTemporalMatrix_transpose_mul_self (nT : ℕ) :
    (S.spatioTemporalMatrix nT)ᵀ * S.spatioTemporalMatrix nT = 1 := by
  rw [spatioTemporalMatrix, Matrix.transpose_kronecker, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, S.transpose_mul_self, Matrix.one_kronecker_one]

/-- Projector contraction `(I_{n_T+1} ⊗ S)(I_{n_T+1} ⊗ S)^\top ≤ I` in the Loewner order. -/
theorem spatioTemporalMatrix_mul_transpose_le_one (nT : ℕ) :
    S.spatioTemporalMatrix nT * (S.spatioTemporalMatrix nT)ᵀ ≤ 1 := by
  have hdiff :
      (1 : Matrix (Fin (nT + 1) × Fin ns) (Fin (nT + 1) × Fin ns) ℝ) -
        S.spatioTemporalMatrix nT * (S.spatioTemporalMatrix nT)ᵀ =
      (1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ
        (1 - S.toMatrix * S.toMatrixᵀ) := by
    rw [spatioTemporalMatrix, Matrix.transpose_kronecker, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.one_kronecker_one]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply]
    ring
  rw [Matrix.le_iff, hdiff]
  exact (Matrix.PosDef.one (n := Fin (nT + 1)) (R := ℝ)).posSemidef.kronecker
    (Matrix.le_iff.mp S.mul_transpose_le_one)

end SensorSelection

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-! ### Homoscedastic Diagonal Noise Assumption and Selected WC4D-Var Criterion -/

/-- **Assumption 3.1**: spatially uncorrelated measurement noise with
constant variance `R_\ell = \sigma_\ell^2 I_{n_s}` (`0 < \sigma_\ell`) at every snapshot `\ell`. -/
def IsHomoscedasticDiagNoise (σ : Fin (nT + 1) → ℝ) : Prop :=
  (∀ l, 0 < σ l) ∧ ∀ l, M.measCovStep l = (σ l ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ)

@[simp]
theorem isHomoscedasticDiagNoise_iff (σ : Fin (nT + 1) → ℝ) :
    M.IsHomoscedasticDiagNoise σ ↔
      (∀ l, 0 < σ l) ∧ ∀ l, M.measCovStep l = (σ l ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ) := by
  rfl

/-- Sensor-selected WC4D-Var D-optimality criterion
`\phi_{\mathrm{EIG}}(S) = \log\det(I + A (I \otimes S)(I \otimes S)^\top A^\top)` for an arbitrary
matrix `S ∈ ℝ^{n_s × k}`. -/
def wcCriterionSelectedMatrix {k : ℕ} (S : Matrix (Fin ns) (Fin k) ℝ) : ℝ :=
  Real.log
    (1 + M.precondObsMatrix *
      ((1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ S) *
      ((1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ S)ᵀ *
      M.precondObsMatrixᵀ).det

/-- Sensor-selected WC4D-Var D-optimality criterion `\phi_{\mathrm{EIG}}(S)` for a binary sensor
placement `S`. -/
def wcCriterionSelected {k : ℕ} (S : SensorSelection ns k) : ℝ :=
  M.wcCriterionSelectedMatrix S.toMatrix

theorem wcCriterionSelected_def {k : ℕ} (S : SensorSelection ns k) :
    M.wcCriterionSelected S =
      Real.log
        (1 + M.precondObsMatrix * S.spatioTemporalMatrix nT *
          (S.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ).det := by rfl

/-- Nonnegativity `\phi_{\mathrm{EIG}}(S) ≥ 0` for any sensor selection `S`. -/
theorem wcCriterionSelected_nonneg {k : ℕ} (S : SensorSelection ns k) :
    0 ≤ M.wcCriterionSelected S := by
  have hpsd :
      (M.precondObsMatrix * S.spatioTemporalMatrix nT *
        (S.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ).PosSemidef := by
    have h :=
      (Matrix.PosDef.one (n := Fin (nT + 1) × Fin k) (R := ℝ)).posSemidef.mul_mul_conjTranspose_same
        (M.precondObsMatrix * S.spatioTemporalMatrix nT)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.mul_assoc] using h
  exact hpsd.log_det_one_add_nonneg

/-- Full-sensor dominance: `\phi_{\mathrm{EIG}}(S) ≤ \phi_{\mathrm{EIG}}` for every sensor
selection `S`. -/
theorem wcCriterionSelected_le_wcCriterion {k : ℕ} (S : SensorSelection ns k) :
    M.wcCriterionSelected S ≤ M.wcCriterion := by
  rw [M.wcCriterionSelected_def, M.wcCriterion_eq_log_det_one_add_mul_transpose]
  have hdet_comm :
      (1 + M.precondObsMatrix * S.spatioTemporalMatrix nT *
        (S.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ).det =
      (1 + (S.spatioTemporalMatrix nT)ᵀ *
        (M.precondObsMatrixᵀ * M.precondObsMatrix) *
        S.spatioTemporalMatrix nT).det := by
    calc (1 + M.precondObsMatrix * S.spatioTemporalMatrix nT *
            (S.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ).det
        = (1 + (M.precondObsMatrix * S.spatioTemporalMatrix nT) *
            (M.precondObsMatrix * S.spatioTemporalMatrix nT)ᵀ).det := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 + (M.precondObsMatrix * S.spatioTemporalMatrix nT)ᵀ *
            (M.precondObsMatrix * S.spatioTemporalMatrix nT)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + (S.spatioTemporalMatrix nT)ᵀ *
            (M.precondObsMatrixᵀ * M.precondObsMatrix) *
            S.spatioTemporalMatrix nT).det := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hdet_comm, Matrix.det_one_add_mul_comm M.precondObsMatrix M.precondObsMatrixᵀ]
  have hAtA_psd : (M.precondObsMatrixᵀ * M.precondObsMatrix).PosSemidef := by
    have h :=
      (Matrix.PosDef.one (n := Fin (nT + 1) × Fin dS)
        (R := ℝ)).posSemidef.conjTranspose_mul_mul_same M.precondObsMatrix
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using h
  simpa only [Matrix.transpose_transpose] using
    hAtA_psd.log_det_one_add_conj_le (U := (S.spatioTemporalMatrix nT)ᵀ)
      (by simpa only [Matrix.transpose_transpose] using
        S.spatioTemporalMatrix_mul_transpose_le_one nT)

/-- Monotonicity of `\phi_{\mathrm{EIG}}(S)` under enlarging the selected sensor set
(`3eig.tex` line 256). -/
theorem wcCriterionSelected_mono {k₁ k₂ : ℕ} {S₁ : SensorSelection ns k₁}
    {S₂ : SensorSelection ns k₂} (hsub : Set.range S₁.idx ⊆ Set.range S₂.idx) :
    M.wcCriterionSelected S₁ ≤ M.wcCriterionSelected S₂ := by
  rw [M.wcCriterionSelected_def, M.wcCriterionSelected_def]
  have hP_le :
      S₁.spatioTemporalMatrix nT * (S₁.spatioTemporalMatrix nT)ᵀ ≤
        S₂.spatioTemporalMatrix nT * (S₂.spatioTemporalMatrix nT)ᵀ := by
    have hdiff :
        S₂.spatioTemporalMatrix nT * (S₂.spatioTemporalMatrix nT)ᵀ -
          S₁.spatioTemporalMatrix nT * (S₁.spatioTemporalMatrix nT)ᵀ =
        (1 : Matrix (Fin (nT + 1)) (Fin (nT + 1)) ℝ) ⊗ₖ
          (S₂.toMatrix * S₂.toMatrixᵀ - S₁.toMatrix * S₁.toMatrixᵀ) := by
      rw [SensorSelection.spatioTemporalMatrix, SensorSelection.spatioTemporalMatrix,
        Matrix.transpose_kronecker, Matrix.transpose_kronecker, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.sub_apply, Matrix.kronecker_apply]
      ring
    rw [Matrix.le_iff, hdiff]
    exact (Matrix.PosDef.one (n := Fin (nT + 1)) (R := ℝ)).posSemidef.kronecker
      (Matrix.le_iff.mp (S₁.mul_transpose_le_of_range_subset hsub))
  have hM_le :
      M.precondObsMatrix * S₁.spatioTemporalMatrix nT *
        (S₁.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ ≤
      M.precondObsMatrix * S₂.spatioTemporalMatrix nT *
        (S₂.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ := by
    rw [Matrix.le_iff] at hP_le ⊢
    have hdiff :
        M.precondObsMatrix * S₂.spatioTemporalMatrix nT *
          (S₂.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ -
        M.precondObsMatrix * S₁.spatioTemporalMatrix nT *
          (S₁.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ =
        M.precondObsMatrix *
          (S₂.spatioTemporalMatrix nT * (S₂.spatioTemporalMatrix nT)ᵀ -
            S₁.spatioTemporalMatrix nT * (S₁.spatioTemporalMatrix nT)ᵀ) *
          M.precondObsMatrixᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hdiff]
    have h := hP_le.mul_mul_conjTranspose_same M.precondObsMatrix
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hpsd₁ :
      (M.precondObsMatrix * S₁.spatioTemporalMatrix nT *
        (S₁.spatioTemporalMatrix nT)ᵀ * M.precondObsMatrixᵀ).PosSemidef := by
    have h :=
      (Matrix.PosDef.one (n := Fin (nT + 1) × Fin k₁)
        (R := ℝ)).posSemidef.mul_mul_conjTranspose_same
        (M.precondObsMatrix * S₁.spatioTemporalMatrix nT)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.mul_assoc] using h
  exact hpsd₁.log_det_one_add_le_log_det_one_add hM_le

end LinearGaussianAssimilation

end Papers.arxiv_2502_00150
