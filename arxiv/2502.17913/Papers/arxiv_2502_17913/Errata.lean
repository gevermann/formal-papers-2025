module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Dannemann, Gero Junike, "Batch
   normalization does not improve initialization", arXiv:2502.17913 (v1),
   https://arxiv.org/abs/2502.17913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17913.NeuralNetBatchNorm

/-!
# Source Discrepancies and Sharp Repairs

Formal verification of the identity-recovery parameter formula discrepancy in Remark 2.7
(`NN_BA_v6.tex:213`, `arXiv:2502.17913v1`) together with the corrected identity-recovery
statement.

## Main declarations

- `errataWitnessMatrix`: `1 × 2` activation matrix `[[1, 5]]` with non-zero batch mean `3` and
  non-unit standard deviation `2`.
- `remark_identity_recovery_literal_fails`: counterexample showing that setting `γ_j = σ_j` and
  `β_j = μ_j / σ_j` does not recover `Z` when `μ_j ≠ 0` and `σ_j ≠ 1`.
- `batchNormTransform_eq_self_of_std_mean`: corrected identity-recovery theorem showing that
  setting `γ_j = σ_j` and `β_j = μ_j` recovers `batchNormTransform Z γ β = Z` whenever
  `σ_j ≠ 0` for every channel `j`.

## Source correspondence

- `NN_BA_v6.tex:210-219`: Remark on recovering original activations via `γ_j` and `β_j`.
-/

public section

namespace Papers.arxiv_2502_17913

/-- A `1 × 2` batch activation matrix `[[1, 5]]` with mean `3` and standard deviation `2`. -/
def errataWitnessMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ m ↦ if m = 0 then 1 else 5

lemma errataWitnessMatrix_apply (m : Fin 2) :
    errataWitnessMatrix 0 m = if m = 0 then 1 else 5 := by
  unfold errataWitnessMatrix
  rfl

theorem errataWitnessMatrix_mean : batchRowMean errataWitnessMatrix 0 = 3 := by
  rw [batchRowMean_def, Fin.sum_univ_two]
  simp only [errataWitnessMatrix_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  norm_num

theorem errataWitnessMatrix_std : batchRowStd errataWitnessMatrix 0 = 2 := by
  rw [batchRowStd_def, Fin.sum_univ_two, errataWitnessMatrix_mean]
  simp only [errataWitnessMatrix_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample to the literal formula `γ_j = σ_j`, `β_j = μ_j / σ_j` in Remark 2.7
(`NN_BA_v6.tex:213`): on `errataWitnessMatrix = [[1, 5]]`, those parameters yield entry `-1/2`
instead of `1` in column `0`. -/
theorem remark_identity_recovery_literal_fails :
    let γ : Fin 1 → ℝ := fun j ↦ batchRowStd errataWitnessMatrix j
    let β : Fin 1 → ℝ := fun j ↦
      batchRowMean errataWitnessMatrix j / batchRowStd errataWitnessMatrix j
    batchNormTransform errataWitnessMatrix γ β 0 0 = -(1 / 2 : ℝ) ∧
      batchNormTransform errataWitnessMatrix γ β 0 0 ≠ errataWitnessMatrix 0 0 := by
  dsimp only
  rw [batchNormTransform_apply, errataWitnessMatrix_mean, errataWitnessMatrix_std,
    errataWitnessMatrix_apply]
  simp only [↓reduceIte]
  constructor <;> norm_num

/-- Corrected identity-recovery property: when every row `j` has non-zero batch standard
deviation `σ_j ≠ 0`, setting `γ_j = σ_j` and `β_j = μ_j` recovers the original layer output
matrix `Z`. -/
theorem batchNormTransform_eq_self_of_std_mean {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ)
    (hσ : ∀ j : Fin n, batchRowStd Z j ≠ 0) :
    batchNormTransform Z (batchRowStd Z) (batchRowMean Z) = Z := by
  ext j m
  rw [batchNormTransform_apply]
  have hj : batchRowStd Z j ≠ 0 := hσ j
  field_simp [hj]
  ring

end Papers.arxiv_2502_17913
