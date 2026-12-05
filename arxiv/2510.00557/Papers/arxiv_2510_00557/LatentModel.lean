module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvyn K. Bladen, D. Richard Cutler, Alan
   Wisler, "Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance
   Measures", arXiv:2510.00557 (v1), https://arxiv.org/abs/2510.00557. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equicorrelated Latent Regression Framework, Covariance Algebra, and Baseline Validation Risk

Formalization under standard Lean axioms of the equicorrelated latent predictor transformation,
Sherman--Morrison Gram-matrix inversion, centered Helmert design-matrix construction, and
measure-theoretic latent regression model from `arXiv:2510.00557v1`.

## Main declarations

- **Equicorrelated transformation & covariance algebra**:
  `Papers.arxiv_2510_00557.onesMatrix`, `Papers.arxiv_2510_00557.collinearityMatrix`,
  `Papers.arxiv_2510_00557.collinearityMatrix_mul_transpose`,
  `Papers.arxiv_2510_00557.det_collinearityMatrix`,
  `Papers.arxiv_2510_00557.isUnit_collinearityMatrix_of_mem_Ico`,
  `Papers.arxiv_2510_00557.posDef_collinearityMatrix_mul_transpose`.
- **Sherman--Morrison inverse & Gram diagonal closed forms**:
  `Papers.arxiv_2510_00557.inv_one_add_smul_onesMatrix`,
  `Papers.arxiv_2510_00557.inv_collinearityMatrix_mul_transpose`,
  `Papers.arxiv_2510_00557.inv_collinearityMatrix_mul_transpose_diag`,
  `Papers.arxiv_2510_00557.inv_gramMatrix_diag_of_eq_smul`.
- **Centered orthogonal Helmert design matrix witness**:
  `Papers.arxiv_2510_00557.helmertLatentMatrix`,
  `Papers.arxiv_2510_00557.helmertLatentMatrix_col_sum_eq_zero`,
  `Papers.arxiv_2510_00557.transpose_mul_helmertLatentMatrix`,
  `Papers.arxiv_2510_00557.gramMatrix_helmert_collinearity`,
  `Papers.arxiv_2510_00557.helmert_collinearity_col_sum_eq_zero`.
- **Measure-theoretic latent regression & baseline validation MSE**:
  `Papers.arxiv_2510_00557.covMatrix`,
  `Papers.arxiv_2510_00557.integral_dotProduct_sq_eq_quadForm`,
  `Papers.arxiv_2510_00557.IsStandardLatentVector`,
  `Papers.arxiv_2510_00557.latentPredictors`,
  `Papers.arxiv_2510_00557.covMatrix_latentPredictors`,
  `Papers.arxiv_2510_00557.latentResponse`,
  `Papers.arxiv_2510_00557.popMseLoss`, `Papers.arxiv_2510_00557.sampleMseLoss`,
  `Papers.arxiv_2510_00557.IsStandardLatentSample`,
  `Papers.arxiv_2510_00557.latentSamplePredictors`,
  `Papers.arxiv_2510_00557.latentSampleResponse`,
  `Papers.arxiv_2510_00557.popMseLoss_dotProduct_eq_variance_add_quadForm`,
  `Papers.arxiv_2510_00557.popMseLoss_latentPredictors_of_eq`,
  `Papers.arxiv_2510_00557.sampleMseLoss_latentSamplePredictors_of_eq`.

## Source correspondence

From `main.tex` (`arXiv:2510.00557v1`):

- `\label{ss2:latent}`: `onesMatrix`, `collinearityMatrix`, `IsStandardLatentVector`,
  `IsStandardLatentSample`, `latentPredictors`, `latentSamplePredictors`.
- `\label{eq:reg_latent}`: `latentResponse`, `latentResponse_eq_dotProduct_mulVec`,
  `latentSampleResponse`, `latentSampleResponse_apply`.
- `\label{eq:cov_x}`: `collinearityMatrix_mul_transpose`, `transpose_mul_collinearityMatrix`,
  `collinearityMatrix_mul_transpose_diag`, `collinearityMatrix_mul_transpose_offDiag`,
  `covMatrix`, `covMatrix_latentPredictors`, `covMatrix_latentPredictors_eq_add_smul`,
  `variance_latentPredictors`.
- `\label{eq:imp_og}`: `popMseLoss`, `sampleMseLoss`,
  `popMseLoss_dotProduct_eq_variance_add_quadForm`, `popMseLoss_latentPredictors_of_eq`,
  `sampleMseLoss_latentSamplePredictors_of_eq`.
- `\label{app:t_stat}`, `\label{eq:xtxi_simp3}`:
  `det_collinearityMatrix`, `isUnit_collinearityMatrix_of_mem_Ico`,
  `posDef_collinearityMatrix_mul_transpose`, `inv_one_add_smul_onesMatrix`,
  `inv_collinearityMatrix_mul_transpose`, `inv_collinearityMatrix_mul_transpose_diag`,
  `inv_gramMatrix_diag_of_eq_smul`, `helmertLatentMatrix`,
  `helmertLatentMatrix_col_sum_eq_zero`, `transpose_mul_helmertLatentMatrix`,
  `gramMatrix_helmert_collinearity`, `helmert_collinearity_col_sum_eq_zero`.

## Formalization Notes

None in the sections formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

namespace Papers.arxiv_2510_00557

/-! ### 1. Equicorrelated Transformation Matrix and Covariance Algebra -/

section OnesAndCollinearityMatrix

/-- The all-ones matrix $\mathbf{J} \in \mathbb{R}^{\kappa \times \kappa}$ with every entry equal
to $1$. -/
def onesMatrix (κ : Type*) : Matrix κ κ ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma onesMatrix_def (κ : Type*) :
    onesMatrix κ = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
lemma onesMatrix_apply (κ : Type*) (i j : κ) :
    onesMatrix κ i j = 1 := rfl

@[simp, grind =]
lemma onesMatrix_transpose (κ : Type*) :
    (onesMatrix κ)ᵀ = onesMatrix κ := by
  ext i j
  rfl

/-- Symmetry of the all-ones matrix `onesMatrix κ`. -/
lemma onesMatrix_isSymm (κ : Type*) :
    (onesMatrix κ).IsSymm :=
  onesMatrix_transpose κ

/-- Rank-one outer-product representation $\mathbf{J} = \mathbf{1} \mathbf{1}^{\mathsf{T}}$. -/
lemma onesMatrix_eq_vecMulVec (κ : Type*) :
    onesMatrix κ = Matrix.vecMulVec (fun _ : κ ↦ (1 : ℝ)) (fun _ : κ ↦ (1 : ℝ)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Multiplication identity $\mathbf{J}^2 = p \mathbf{J}$ for a finite index type `κ` of
cardinality $p$. -/
theorem onesMatrix_mul_onesMatrix (κ : Type*) [Fintype κ] :
    onesMatrix κ * onesMatrix κ = (Fintype.card κ : ℝ) • onesMatrix κ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Action of `onesMatrix κ` on a vector `v`: every coordinate equals the sum of entries of `v`. -/
@[simp]
lemma onesMatrix_mulVec {κ : Type*} [Fintype κ] (v : κ → ℝ) (i : κ) :
    (onesMatrix κ *ᵥ v) i = ∑ j : κ, v j := by
  simp [Matrix.mulVec, dotProduct]

/-- Quadratic form of the all-ones matrix:
$v^{\mathsf{T}} (\mathbf{J} v) = (\sum_{j \in \kappa} v_j)^2$. -/
theorem dotProduct_onesMatrix_mulVec {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    v ⬝ᵥ (onesMatrix κ *ᵥ v) = (∑ j : κ, v j) ^ 2 := by
  simp [dotProduct, sq, Finset.sum_mul]

/-- Positive semidefiniteness of `onesMatrix κ`. -/
lemma posSemidef_onesMatrix (κ : Type*) [Finite κ] :
    (onesMatrix κ).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [onesMatrix_eq_vecMulVec]
  simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : κ ↦ (1 : ℝ))

/-- Equicorrelated transformation matrix $\mathbf{A} = \Delta \mathbf{J} + (1 - \Delta) \mathbf{I}$
over predictor index type `κ` with collinearity parameter $\Delta \in \mathbb{R}$. -/
def collinearityMatrix (κ : Type*) [DecidableEq κ] (Δ : ℝ) : Matrix κ κ ℝ :=
  Δ • onesMatrix κ + (1 - Δ) • (1 : Matrix κ κ ℝ)

lemma collinearityMatrix_def (κ : Type*) [DecidableEq κ] (Δ : ℝ) :
    collinearityMatrix κ Δ = Δ • onesMatrix κ + (1 - Δ) • (1 : Matrix κ κ ℝ) := rfl

@[simp, grind =]
lemma collinearityMatrix_apply (κ : Type*) [DecidableEq κ] (Δ : ℝ) (i j : κ) :
    collinearityMatrix κ Δ i j = Δ + (1 - Δ) * (1 : Matrix κ κ ℝ) i j := by
  simp [collinearityMatrix_def]

/-- Diagonal entries of `collinearityMatrix κ Δ` equal `1`. -/
@[grind =]
lemma collinearityMatrix_apply_diag (κ : Type*) [DecidableEq κ] (Δ : ℝ) (i : κ) :
    collinearityMatrix κ Δ i i = 1 := by
  simp

/-- Off-diagonal entries of `collinearityMatrix κ Δ` equal `Δ`. -/
lemma collinearityMatrix_apply_offDiag {κ : Type*} [DecidableEq κ] (Δ : ℝ) {i j : κ}
    (hij : i ≠ j) :
    collinearityMatrix κ Δ i j = Δ := by
  simp [Matrix.one_apply_ne hij]

@[simp, grind =]
lemma collinearityMatrix_transpose (κ : Type*) [DecidableEq κ] (Δ : ℝ) :
    (collinearityMatrix κ Δ)ᵀ = collinearityMatrix κ Δ := by
  rw [collinearityMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, onesMatrix_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Symmetry of `collinearityMatrix κ Δ`. -/
lemma collinearityMatrix_isSymm (κ : Type*) [DecidableEq κ] (Δ : ℝ) :
    (collinearityMatrix κ Δ).IsSymm :=
  collinearityMatrix_transpose κ Δ

@[simp]
lemma collinearityMatrix_zero (κ : Type*) [DecidableEq κ] :
    collinearityMatrix κ 0 = 1 := by
  simp [collinearityMatrix_def]

@[simp]
lemma collinearityMatrix_one (κ : Type*) [DecidableEq κ] :
    collinearityMatrix κ 1 = onesMatrix κ := by
  simp [collinearityMatrix_def]

/-- Closed-form matrix product
$\mathbf{A} \mathbf{A}^{\mathsf{T}} =
  (2\Delta + (p - 2)\Delta^2)\mathbf{J} + (1 - \Delta)^2\mathbf{I}$
for predictor dimension $p = |\kappa|$. -/
theorem collinearityMatrix_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ) :
    collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ =
      (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) • onesMatrix κ +
        (1 - Δ) ^ 2 • (1 : Matrix κ κ ℝ) := by
  rw [collinearityMatrix_transpose, collinearityMatrix_def]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    onesMatrix_mul_onesMatrix, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq]
    ring
  · simp only [Matrix.one_apply_ne hij]
    ring

/-- Symmetric Gram product
$\mathbf{A}^{\mathsf{T}} \mathbf{A} =
  (2\Delta + (p - 2)\Delta^2)\mathbf{J} + (1 - \Delta)^2\mathbf{I}$. -/
theorem transpose_mul_collinearityMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ) :
    (collinearityMatrix κ Δ)ᵀ * collinearityMatrix κ Δ =
      (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) • onesMatrix κ +
        (1 - Δ) ^ 2 • (1 : Matrix κ κ ℝ) := by
  rw [collinearityMatrix_transpose, ← collinearityMatrix_mul_transpose Δ,
    collinearityMatrix_transpose]

/-- Diagonal entries of $\mathbf{A} \mathbf{A}^{\mathsf{T}}$ equal $1 + (p - 1)\Delta^2$. -/
theorem collinearityMatrix_mul_transpose_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ)
    (i : κ) :
    (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i i =
      1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2 := by
  rw [collinearityMatrix_mul_transpose]
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, Matrix.one_apply_eq,
    smul_eq_mul]
  ring

/-- Off-diagonal entries of $\mathbf{A} \mathbf{A}^{\mathsf{T}}$ equal
$2\Delta + (p - 2)\Delta^2$. -/
theorem collinearityMatrix_mul_transpose_offDiag {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ)
    {i j : κ} (hij : i ≠ j) :
    (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j =
      2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2 := by
  rw [collinearityMatrix_mul_transpose]
  simp [Matrix.one_apply_ne hij]

end OnesAndCollinearityMatrix

/-! ### 2. Determinant, Invertibility, Positive Definiteness, and Sherman--Morrison Inverses -/

section DeterminantAndShermanMorrison

/-- Determinant of the equicorrelated matrix on a nonempty finite index type `κ`:
$\det(\mathbf{A}) = (1 - \Delta)^{p - 1} (1 + (p - 1)\Delta)$. -/
theorem det_collinearityMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (Δ : ℝ) :
    (collinearityMatrix κ Δ).det =
      (1 - Δ) ^ (Fintype.card κ - 1) * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) := by
  have hp_pos : 1 ≤ Fintype.card κ := Fintype.card_pos
  by_cases hΔ : Δ = 1
  · subst hΔ
    rw [collinearityMatrix_one]
    obtain hp1 | hp2 : Fintype.card κ = 1 ∨ 2 ≤ Fintype.card κ := by omega
    · have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hp1.le
      have huniq : Unique κ := uniqueOfSubsingleton (Classical.arbitrary κ)
      rw [Matrix.det_unique, hp1]
      norm_num
    · have hpow : (0 : ℝ) ^ (Fintype.card κ - 1) = 0 := zero_pow (by omega)
      obtain ⟨i₀⟩ := ‹Nonempty κ›
      obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
      have hdet0 : (onesMatrix κ).det = 0 :=
        Matrix.det_zero_of_row_eq hi₁ rfl
      rw [hdet0, sub_self, hpow, zero_mul]
  · have h1Δ : 1 - Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hΔ)
    let c : ℝ := 1 - Δ
    have hc : c ≠ 0 := h1Δ
    let B : Matrix κ κ ℝ := c • (1 : Matrix κ κ ℝ)
    have hB_det : B.det = c ^ Fintype.card κ := by simp [B]
    have hB_unit : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, hB_det, isUnit_iff_ne_zero]
      exact pow_ne_zero _ hc
    have hB_inv : B⁻¹ = c⁻¹ • (1 : Matrix κ κ ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
    have hA_eq : collinearityMatrix κ Δ =
        B + Matrix.vecMulVec (fun _ : κ ↦ Δ) (fun _ : κ ↦ (1 : ℝ)) := by
      ext i j
      simp [B, c, Matrix.vecMulVec_apply, add_comm]
    rw [hA_eq, Matrix.det_add_vecMulVec hB_unit, hB_det, hB_inv]
    have hdot : (fun _ : κ ↦ (1 : ℝ)) ⬝ᵥ ((c⁻¹ • (1 : Matrix κ κ ℝ)) *ᵥ fun _ : κ ↦ Δ) =
        (Fintype.card κ : ℝ) * (c⁻¹ * Δ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [hdot]
    set m : ℕ := Fintype.card κ - 1
    have hcard : Fintype.card κ = m + 1 := (Nat.sub_add_cancel hp_pos).symm
    have hcard_real : (Fintype.card κ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hcard
    rw [hcard_real, hcard, pow_succ]
    dsimp [c]
    field_simp [h1Δ]
    ring

/-- For $\Delta \in [0, 1)$, `collinearityMatrix κ Δ` is invertible (even when `κ` is empty). -/
theorem isUnit_collinearityMatrix_of_mem_Ico {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    IsUnit (collinearityMatrix κ Δ) := by
  rcases hΔ with ⟨hΔ0, hΔ1⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_cases hne : Nonempty κ
  · rw [det_collinearityMatrix]
    have hp1 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
      have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos
      exact sub_nonneg.mpr (by exact_mod_cast hpos)
    have hpos1 : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have hpos2 : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ := by nlinarith
    exact mul_ne_zero (pow_ne_zero _ hpos1.ne') hpos2.ne'
  · have hemp : IsEmpty κ := not_nonempty_iff.mp hne
    simp

/-- For $\Delta \in [0, 1)$, $\mathbf{A} \mathbf{A}^{\mathsf{T}}$ is symmetric positive definite. -/
theorem posDef_collinearityMatrix_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ).PosDef := by
  have hpsd : (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ).PosSemidef := by
    rw [← collinearityMatrix_transpose κ Δ]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (collinearityMatrix κ Δ)
  rw [hpsd.posDef_iff_isUnit]
  have hU := isUnit_collinearityMatrix_of_mem_Ico (κ := κ) hΔ
  rw [collinearityMatrix_transpose]
  exact hU.mul hU

/-- Sherman--Morrison inverse of $\mathbf{I} + \alpha \mathbf{J}$ whenever $1 + p\alpha \ne 0$:
$(\mathbf{I} + \alpha \mathbf{J})^{-1} = \mathbf{I} - \frac{\alpha}{1 + p\alpha}\mathbf{J}$. -/
theorem inv_one_add_smul_onesMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] {α : ℝ}
    (hα : 1 + (Fintype.card κ : ℝ) * α ≠ 0) :
    ((1 : Matrix κ κ ℝ) + α • onesMatrix κ)⁻¹ =
      1 - (α / (1 + (Fintype.card κ : ℝ) * α)) • onesMatrix κ := by
  have hdot1 : (fun _ : κ ↦ (1 : ℝ)) ⬝ᵥ (fun _ : κ ↦ (1 : ℝ)) = (Fintype.card κ : ℝ) := by
    simp [dotProduct]
  have hdot : (fun _ : κ ↦ (1 : ℝ)) ⬝ᵥ (((1 : Matrix κ κ ℝ)⁻¹) *ᵥ fun _ : κ ↦ (1 : ℝ)) =
      (Fintype.card κ : ℝ) := by
    simpa using hdot1
  have hd : 1 + α * ((fun _ : κ ↦ (1 : ℝ)) ⬝ᵥ (((1 : Matrix κ κ ℝ)⁻¹) *ᵥ fun _ : κ ↦ (1 : ℝ))) ≠
      0 := by
    rwa [hdot, mul_comm]
  rw [onesMatrix_eq_vecMulVec, Matrix.sherman_morrison_inv_add_smul_vecMulVec isUnit_one α hd]
  simp [hdot1, mul_comm]

/-- Explicit Sherman--Morrison inverse of $\mathbf{A} \mathbf{A}^{\mathsf{T}}$ for
$\Delta \in [0, 1)$ as a linear combination of $\mathbf{I}$ and $\mathbf{J}$. -/
theorem inv_collinearityMatrix_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ)⁻¹ =
      ((1 - Δ) ^ 2)⁻¹ •
        ((1 : Matrix κ κ ℝ) -
          ((2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) /
            ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) *
              (1 - Δ) ^ 2) • onesMatrix κ) := by
  rcases hΔ with ⟨hΔ0, hΔ1⟩
  set p : ℝ := (Fintype.card κ : ℝ)
  have h1Δ : 1 - Δ ≠ 0 := (sub_pos.mpr hΔ1).ne'
  have h1Δ2 : (1 - Δ) ^ 2 ≠ 0 := pow_ne_zero 2 h1Δ
  let α : ℝ := (2 * Δ + (p - 2) * Δ ^ 2) / (1 - Δ) ^ 2
  have hden_eq : 1 + p * α = (1 + (p - 1) * Δ) ^ 2 / (1 - Δ) ^ 2 := by
    dsimp [α]
    field_simp [h1Δ2]
    ring
  have hp_pos_or_zero : p = 0 ∨ 1 ≤ p := by
    by_cases hne : Nonempty κ
    · right
      have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos
      change (1 : ℝ) ≤ (Fintype.card κ : ℝ)
      exact_mod_cast hpos
    · left
      have hemp : IsEmpty κ := not_nonempty_iff.mp hne
      simp [p]
  have h1pΔ : 1 + (p - 1) * Δ ≠ 0 := by
    rcases hp_pos_or_zero with hp0 | hp1
    · rw [hp0]
      linarith
    · have : 0 < 1 + (p - 1) * Δ := by nlinarith
      exact this.ne'
  have hα : 1 + p * α ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (pow_ne_zero 2 h1pΔ) h1Δ2
  have hfac : collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ =
      (1 - Δ) ^ 2 • ((1 : Matrix κ κ ℝ) + α • onesMatrix κ) := by
    rw [collinearityMatrix_mul_transpose, smul_add, smul_smul]
    have hmul : (1 - Δ) ^ 2 * α = 2 * Δ + (p - 2) * Δ ^ 2 := mul_div_cancel₀ _ h1Δ2
    rw [hmul, add_comm]
  have hunit_inner : IsUnit ((1 : Matrix κ κ ℝ) + α • onesMatrix κ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    rw [onesMatrix_eq_vecMulVec, Matrix.sherman_morrison_isUnit_add_smul_iff isUnit_one]
    simpa [dotProduct, p, mul_comm] using hα
  let _ : Invertible ((1 - Δ) ^ 2) := invertibleOfNonzero h1Δ2
  have hsmul_inv : ((1 - Δ) ^ 2 • ((1 : Matrix κ κ ℝ) + α • onesMatrix κ))⁻¹ =
      ((1 - Δ) ^ 2)⁻¹ • ((1 : Matrix κ κ ℝ) + α • onesMatrix κ)⁻¹ := by
    simpa [invOf_eq_inv] using
      Matrix.inv_smul (A := (1 : Matrix κ κ ℝ) + α • onesMatrix κ) ((1 - Δ) ^ 2) hunit_inner
  rw [hfac, hsmul_inv, inv_one_add_smul_onesMatrix hα]
  congr 2
  have hcoef : α / (1 + p * α) =
      (2 * Δ + (p - 2) * Δ ^ 2) / ((1 - Δ) ^ 2 * (1 + (p - 1) * Δ) ^ 2) * (1 - Δ) ^ 2 := by
    rw [hden_eq]
    dsimp [α]
    field_simp [h1Δ2, h1pΔ]
  rw [hcoef]

/-- Closed-form diagonal entries of $(\mathbf{A} \mathbf{A}^{\mathsf{T}})^{-1}$ for
$\Delta \in [0, 1)$:
$((\mathbf{A} \mathbf{A}^{\mathsf{T}})^{-1})_{ii} =
  \frac{(1 + (p - 2)\Delta)^2 + (p - 1)\Delta^2}{(1 - \Delta)^2 (1 + (p - 1)\Delta)^2}$. -/
theorem inv_collinearityMatrix_mul_transpose_diag {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (i : κ) :
    (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ)⁻¹ i i =
      ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) /
        ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) := by
  have : Nonempty κ := ⟨i⟩
  rcases hΔ with ⟨hΔ0, hΔ1⟩
  have hp_nat : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hp1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hp_nat
  have h1Δ : 1 - Δ ≠ 0 := (sub_pos.mpr hΔ1).ne'
  have h1pΔ : 1 + ((Fintype.card κ : ℝ) - 1) * Δ ≠ 0 :=
    (by nlinarith : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ).ne'
  have h1Δ2 : (1 - Δ) ^ 2 ≠ 0 := pow_ne_zero 2 h1Δ
  have h1pΔ2 : (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 ≠ 0 := pow_ne_zero 2 h1pΔ
  rw [inv_collinearityMatrix_mul_transpose ⟨hΔ0, hΔ1⟩]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, onesMatrix_apply,
    smul_eq_mul, mul_one]
  rw [inv_eq_one_div]
  field_simp [h1Δ2, h1pΔ2]
  ring

/-- Closed-form diagonal entries of $(\mathbf{X}^{\mathsf{T}} \mathbf{X})^{-1}$ whenever
$\mathbf{X}^{\mathsf{T}} \mathbf{X} = (n - 1) \mathbf{A} \mathbf{A}^{\mathsf{T}}$ with $n > 1$
and $\Delta \in [0, 1)$. -/
theorem inv_gramMatrix_diag_of_eq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {Δ : ℝ} (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (i : κ) :
    (gramMatrix X)⁻¹ i i =
      ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) /
        (((Fintype.card ι : ℝ) - 1) * (1 - Δ) ^ 2 *
          (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) := by
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have h1Δ : 1 - Δ ≠ 0 := (sub_pos.mpr hΔ.2).ne'
  have h1pΔ : 1 + ((Fintype.card κ : ℝ) - 1) * Δ ≠ 0 := by
    have : Nonempty κ := ⟨i⟩
    have hp_nat : 1 ≤ Fintype.card κ := Fintype.card_pos
    have hp1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hp_nat
    have hΔ0 : 0 ≤ Δ := hΔ.1
    exact (by nlinarith : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ).ne'
  have hU : IsUnit (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_collinearityMatrix_mul_transpose hΔ).isUnit
  let _ : Invertible ((Fintype.card ι : ℝ) - 1) := invertibleOfNonzero hn1_ne
  have hsmul_inv :
      (((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))⁻¹ =
        ((Fintype.card ι : ℝ) - 1)⁻¹ • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ)⁻¹ := by
    simpa [invOf_eq_inv] using
      Matrix.inv_smul (A := collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ)
        ((Fintype.card ι : ℝ) - 1) hU
  rw [hX, hsmul_inv, Matrix.smul_apply, smul_eq_mul,
    inv_collinearityMatrix_mul_transpose_diag hΔ i]
  field_simp [hn1_ne, h1Δ, h1pΔ]

end DeterminantAndShermanMorrison

/-! ### 3. Centered Standardized Helmert Design Matrix Witness -/

section HelmertDesignWitness

/-- Centered orthogonal Helmert latent design matrix $\mathbf{Z} \in \mathbb{R}^{n \times p}$ whose
columns have zero sample sum and pairwise inner product $(n - 1)\delta_{j_1 j_2}$ whenever
$p + 1 \le n$. -/
noncomputable def helmertLatentMatrix (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun (k : Fin n) (j : Fin p) ↦
    let scale := Real.sqrt (((n : ℝ) - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
    if (k : ℕ) < (j : ℕ) + 1 then scale
    else if (k : ℕ) = (j : ℕ) + 1 then -((j : ℝ) + 1) * scale
    else 0

lemma helmertLatentMatrix_def (n p : ℕ) :
    helmertLatentMatrix n p =
      Matrix.of fun (k : Fin n) (j : Fin p) ↦
        let scale := Real.sqrt (((n : ℝ) - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
        if (k : ℕ) < (j : ℕ) + 1 then scale
        else if (k : ℕ) = (j : ℕ) + 1 then -((j : ℝ) + 1) * scale
        else 0 := rfl

@[simp, grind =]
lemma helmertLatentMatrix_apply (n p : ℕ) (k : Fin n) (j : Fin p) :
    helmertLatentMatrix n p k j =
      if (k : ℕ) < (j : ℕ) + 1 then
        Real.sqrt (((n : ℝ) - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
      else if (k : ℕ) = (j : ℕ) + 1 then
        -((j : ℝ) + 1) * Real.sqrt (((n : ℝ) - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
      else 0 := rfl

/-- Every column of `helmertLatentMatrix n p` has zero sample sum when $p + 1 \le n$. -/
theorem helmertLatentMatrix_col_sum_eq_zero {n p : ℕ} (hnp : p + 1 ≤ n) (j : Fin p) :
    (∑ k : Fin n, helmertLatentMatrix n p k j) = 0 := by
  set scale : ℝ := Real.sqrt (((n : ℝ) - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
  let g : ℕ → ℝ := fun k ↦
    if k < (j : ℕ) + 1 then scale
    else if k = (j : ℕ) + 1 then -(((j : ℕ) : ℝ) + 1) * scale
    else 0
  have hsum : (∑ k : Fin n, helmertLatentMatrix n p k j) = ∑ k ∈ Finset.range n, g k :=
    Fin.sum_univ_eq_sum_range g n
  rw [hsum]
  have hj_le : (j : ℕ) + 2 ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico g hj_le]
  have htail : (∑ k ∈ Finset.Ico ((j : ℕ) + 2) n, g k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : ¬ k < (j : ℕ) + 1 := by omega
    have hk2 : k ≠ (j : ℕ) + 1 := by omega
    dsimp [g]
    rw [ite_eq_right hk1, ite_eq_right hk2]
  rw [htail, add_zero, Finset.sum_range_succ]
  have hhead : (∑ k ∈ Finset.range ((j : ℕ) + 1), g k) = (((j : ℕ) : ℝ) + 1) * scale := by
    have hconst : ∀ k ∈ Finset.range ((j : ℕ) + 1), g k = scale := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      dsimp [g]
      rw [ite_eq_left hk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  have htop : g ((j : ℕ) + 1) = -(((j : ℕ) : ℝ) + 1) * scale := by
    dsimp [g]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  rw [hhead, htop]
  ring

private lemma helmert_offDiag_orthog {n p : ℕ} (hnp : p + 1 ≤ n) {j₁ j₂ : Fin p}
    (hlt : (j₁ : ℕ) < (j₂ : ℕ)) :
    (∑ k : Fin n, helmertLatentMatrix n p k j₁ * helmertLatentMatrix n p k j₂) = 0 := by
  set s₁ : ℝ := Real.sqrt (((n : ℝ) - 1) / (((j₁ : ℝ) + 1) * ((j₁ : ℝ) + 2)))
  set s₂ : ℝ := Real.sqrt (((n : ℝ) - 1) / (((j₂ : ℝ) + 1) * ((j₂ : ℝ) + 2)))
  let g : ℕ → ℝ := fun k ↦
    (if k < (j₁ : ℕ) + 1 then s₁
      else if k = (j₁ : ℕ) + 1 then -(((j₁ : ℕ) : ℝ) + 1) * s₁ else 0) *
    (if k < (j₂ : ℕ) + 1 then s₂
      else if k = (j₂ : ℕ) + 1 then -(((j₂ : ℕ) : ℝ) + 1) * s₂ else 0)
  have hsum : (∑ k : Fin n, helmertLatentMatrix n p k j₁ * helmertLatentMatrix n p k j₂) =
      ∑ k ∈ Finset.range n, g k :=
    Fin.sum_univ_eq_sum_range g n
  rw [hsum]
  have hj_le : (j₁ : ℕ) + 2 ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico g hj_le]
  have htail : (∑ k ∈ Finset.Ico ((j₁ : ℕ) + 2) n, g k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : ¬ k < (j₁ : ℕ) + 1 := by omega
    have hk2 : k ≠ (j₁ : ℕ) + 1 := by omega
    dsimp [g]
    rw [ite_eq_right hk1, ite_eq_right hk2, zero_mul]
  rw [htail, add_zero, Finset.sum_range_succ]
  have hhead : (∑ k ∈ Finset.range ((j₁ : ℕ) + 1), g k) =
      (((j₁ : ℕ) : ℝ) + 1) * (s₁ * s₂) := by
    have hconst : ∀ k ∈ Finset.range ((j₁ : ℕ) + 1), g k = s₁ * s₂ := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hk2 : k < (j₂ : ℕ) + 1 := by omega
      dsimp [g]
      rw [ite_eq_left hk, ite_eq_left hk2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  have htop : g ((j₁ : ℕ) + 1) = -(((j₁ : ℕ) : ℝ) + 1) * (s₁ * s₂) := by
    have hk2 : (j₁ : ℕ) + 1 < (j₂ : ℕ) + 1 := by omega
    dsimp [g]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left hk2]
    ring
  rw [hhead, htop]
  ring

/-- Sample Gram identity $\mathbf{Z}^{\mathsf{T}} \mathbf{Z} = (n - 1)\mathbf{I}$ for
`helmertLatentMatrix n p` whenever $p + 1 \le n$. -/
theorem transpose_mul_helmertLatentMatrix {n p : ℕ} (hnp : p + 1 ≤ n) :
    (helmertLatentMatrix n p)ᵀ * helmertLatentMatrix n p =
      ((n : ℝ) - 1) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext j₁ j₂
  rw [Matrix.mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    set s : ℝ := Real.sqrt (((n : ℝ) - 1) / (((j₁ : ℝ) + 1) * ((j₁ : ℝ) + 2)))
    let g : ℕ → ℝ := fun k ↦
      (if k < (j₁ : ℕ) + 1 then s
        else if k = (j₁ : ℕ) + 1 then -(((j₁ : ℕ) : ℝ) + 1) * s else 0) *
      (if k < (j₁ : ℕ) + 1 then s
        else if k = (j₁ : ℕ) + 1 then -(((j₁ : ℕ) : ℝ) + 1) * s else 0)
    have hsum : (∑ k : Fin n, helmertLatentMatrix n p k j₁ * helmertLatentMatrix n p k j₁) =
        ∑ k ∈ Finset.range n, g k :=
      Fin.sum_univ_eq_sum_range g n
    rw [hsum]
    have hj_le : (j₁ : ℕ) + 2 ≤ n := by omega
    rw [← Finset.sum_range_add_sum_Ico g hj_le]
    have htail : (∑ k ∈ Finset.Ico ((j₁ : ℕ) + 2) n, g k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk1 : ¬ k < (j₁ : ℕ) + 1 := by omega
      have hk2 : k ≠ (j₁ : ℕ) + 1 := by omega
      dsimp [g]
      rw [ite_eq_right hk1, ite_eq_right hk2, zero_mul]
    rw [htail, add_zero, Finset.sum_range_succ]
    have hhead : (∑ k ∈ Finset.range ((j₁ : ℕ) + 1), g k) = (((j₁ : ℕ) : ℝ) + 1) * s ^ 2 := by
      have hconst : ∀ k ∈ Finset.range ((j₁ : ℕ) + 1), g k = s ^ 2 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        dsimp [g]
        rw [ite_eq_left hk, sq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    have htop : g ((j₁ : ℕ) + 1) = (((j₁ : ℕ) : ℝ) + 1) ^ 2 * s ^ 2 := by
      dsimp [g]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      ring
    rw [hhead, htop]
    have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hden_pos : (0 : ℝ) < ((j₁ : ℝ) + 1) * ((j₁ : ℝ) + 2) := by positivity
    have hs_sq : s ^ 2 = ((n : ℝ) - 1) / (((j₁ : ℝ) + 1) * ((j₁ : ℝ) + 2)) :=
      Real.sq_sqrt (div_nonneg hn1_nonneg hden_pos.le)
    rw [hs_sq]
    field_simp [hden_pos.ne']
    ring
  · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_ne hj, smul_eq_mul,
      mul_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · exact helmert_offDiag_orthog hnp hlt
    · have hcomm : (∑ k : Fin n, helmertLatentMatrix n p k j₁ * helmertLatentMatrix n p k j₂) =
          ∑ k : Fin n, helmertLatentMatrix n p k j₂ * helmertLatentMatrix n p k j₁ :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]
      exact helmert_offDiag_orthog hnp hgt

/-- Concrete witness for the exact centered sample Gram equation
$\mathbf{X}^{\mathsf{T}} \mathbf{X} = (n - 1)\mathbf{A}\mathbf{A}^{\mathsf{T}}$: setting
$\mathbf{X} = \mathbf{Z}\mathbf{A}$ with $\mathbf{Z} =$ `helmertLatentMatrix n p` yields
`gramMatrix (Z * A) = (n - 1) • (A * Aᵀ)` whenever $p + 1 \le n$. -/
theorem gramMatrix_helmert_collinearity {n p : ℕ} (hnp : p + 1 ≤ n) (Δ : ℝ) :
    gramMatrix (helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ) =
      ((n : ℝ) - 1) • (collinearityMatrix (Fin p) Δ * (collinearityMatrix (Fin p) Δ)ᵀ) := by
  rw [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (helmertLatentMatrix n p)ᵀ, transpose_mul_helmertLatentMatrix hnp,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, collinearityMatrix_transpose]

/-- Every predictor column of `helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ` is centered
(zero sample sum) whenever $p + 1 \le n$. -/
theorem helmert_collinearity_col_sum_eq_zero {n p : ℕ} (hnp : p + 1 ≤ n) (Δ : ℝ) (j : Fin p) :
    (∑ k : Fin n, (helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ) k j) = 0 := by
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [← Finset.sum_mul, helmertLatentMatrix_col_sum_eq_zero hnp m, zero_mul]

end HelmertDesignWitness

/-! ### 4. Measure-Theoretic Covariance Matrix and Standard Latent Vector Model -/

section MeasureCovarianceAndLatentVector

/-- Population covariance matrix $\mathrm{cov}(W) \in \mathbb{R}^{\kappa \times \kappa}$ of a
random vector $W : \Omega \to (\kappa \to \mathbb{R})$ with respect to measure $\mu$. -/
noncomputable def covMatrix {Ω κ : Type*} [MeasurableSpace Ω] (W : Ω → (κ → ℝ))
    (μ : Measure Ω) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ covariance (fun ω ↦ W ω i) (fun ω ↦ W ω j) μ

lemma covMatrix_def {Ω κ : Type*} [MeasurableSpace Ω] (W : Ω → (κ → ℝ)) (μ : Measure Ω) :
    covMatrix W μ = Matrix.of fun i j ↦ covariance (fun ω ↦ W ω i) (fun ω ↦ W ω j) μ := rfl

@[simp, grind =]
lemma covMatrix_apply {Ω κ : Type*} [MeasurableSpace Ω] (W : Ω → (κ → ℝ)) (μ : Measure Ω)
    (i j : κ) :
    covMatrix W μ i j = covariance (fun ω ↦ W ω i) (fun ω ↦ W ω j) μ := rfl

/-- Diagonal entries of `covMatrix W μ` equal the marginal variances. -/
lemma covMatrix_diag {Ω κ : Type*} [MeasurableSpace Ω] {W : Ω → (κ → ℝ)} {μ : Measure Ω} {i : κ}
    (hW : AEMeasurable (fun ω ↦ W ω i) μ) :
    covMatrix W μ i i = variance (fun ω ↦ W ω i) μ := by
  rw [covMatrix_apply, covariance_self hW]

/-- Symmetry of the population covariance matrix `covMatrix W μ`. -/
lemma covMatrix_isSymm {Ω κ : Type*} [MeasurableSpace Ω] (W : Ω → (κ → ℝ)) (μ : Measure Ω) :
    (covMatrix W μ).IsSymm := by
  ext i j
  simp [covariance_comm]

/-- Second-moment quadratic form identity: for a zero-mean `L²` random vector $W$ on a probability
space, $\mathbb{E}[(W \cdot v)^2] = v^{\mathsf{T}} (\mathrm{cov}(W) v)$. -/
theorem integral_dotProduct_sq_eq_quadForm {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] {W : Ω → (κ → ℝ)}
    (hL2 : ∀ j : κ, MemLp (fun ω ↦ W ω j) 2 μ)
    (hMean : ∀ j : κ, ∫ ω, W ω j ∂μ = 0) (v : κ → ℝ) :
    ∫ ω, (W ω ⬝ᵥ v) ^ 2 ∂μ = v ⬝ᵥ (covMatrix W μ *ᵥ v) := by
  let L : Ω → ℝ := fun ω ↦ ∑ j : κ, v j * W ω j
  have hL_pt : ∀ ω, (W ω ⬝ᵥ v) = L ω := fun ω ↦ by
    simp [L, dotProduct, mul_comm]
  have hL_mem : MemLp L 2 μ :=
    memLp_finsetSum Finset.univ (f := fun j ω ↦ v j * W ω j) fun j _ ↦ (hL2 j).const_mul (v j)
  have hL_mean : ∫ ω, L ω ∂μ = 0 := by
    dsimp [L]
    rw [integral_finsetSum Finset.univ (f := fun j ω ↦ v j * W ω j)
      fun j _ ↦ ((hL2 j).const_mul (v j)).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hMean j, mul_zero]
  have hvar : variance L μ = ∫ ω, L ω ^ 2 ∂μ :=
    variance_of_integral_eq_zero hL_mem.aemeasurable hL_mean
  simp_rw [hL_pt]
  rw [← hvar, ← covariance_self hL_mem.aemeasurable]
  dsimp [L]
  rw [covariance_fun_sum_fun_sum (fun j ↦ (hL2 j).const_mul (v j))
    (fun j ↦ (hL2 j).const_mul (v j))]
  simp only [dotProduct, Matrix.mulVec, covMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Mixin class for a standard latent random vector $Z : \Omega \to (\kappa \to \mathbb{R})$ with
mutually independent, mean-zero, unit-variance `L²` coordinates. -/
class IsStandardLatentVector {Ω κ : Type*} [MeasurableSpace Ω] (Z : Ω → (κ → ℝ))
    (μ : Measure Ω) : Prop where
  /-- Every coordinate of `Z` belongs to `L²(μ)`. -/
  memLp_two : ∀ j : κ, MemLp (fun ω ↦ Z ω j) 2 μ
  /-- Every coordinate of `Z` has expectation zero. -/
  mean_zero : ∀ j : κ, ∫ ω, Z ω j ∂μ = 0
  /-- Every coordinate of `Z` has variance equal to one. -/
  var_one : ∀ j : κ, variance (fun ω ↦ Z ω j) μ = 1
  /-- The coordinates of `Z` are mutually independent under `μ`. -/
  indep_coords : iIndepFun (fun j ω ↦ Z ω j) μ

/-- The population covariance matrix of a standard latent vector is the identity matrix
$\mathrm{cov}(Z) = \mathbf{I}$. -/
theorem covMatrix_of_isStandardLatentVector {Ω κ : Type*} [MeasurableSpace Ω] (Z : Ω → (κ → ℝ))
    (μ : Measure Ω) [DecidableEq κ] [IsStandardLatentVector Z μ] :
    covMatrix Z μ = 1 := by
  ext i j
  rw [covMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (IsStandardLatentVector.memLp_two i).aemeasurable,
      IsStandardLatentVector.var_one i, Matrix.one_apply_eq]
  · have hind : (fun ω ↦ Z ω i) ⟂ᵢ[μ] (fun ω ↦ Z ω j) :=
      IsStandardLatentVector.indep_coords.indepFun hij
    rw [hind.covariance_eq_zero (IsStandardLatentVector.memLp_two i)
      (IsStandardLatentVector.memLp_two j), Matrix.one_apply_ne hij]

/-- Standard Gaussian product measure $\bigotimes_{j \in \kappa} \mathcal{N}(0, 1)$ satisfies
`IsStandardLatentVector` under the identity random vector. -/
instance instIsStandardLatentVectorIdGaussianPi (κ : Type*) [Fintype κ] :
    IsStandardLatentVector (id : (κ → ℝ) → (κ → ℝ))
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) where
  memLp_two j := by
    have hmp := measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j
    exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
  mean_zero j := by
    have hlaw : HasLaw (fun ω : κ → ℝ ↦ ω j) (gaussianReal 0 1)
        (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j).hasLaw
    change (∫ ω : κ → ℝ, ω j ∂Measure.pi fun _ : κ ↦ gaussianReal 0 1) = 0
    rw [hlaw.integral_eq, integral_id_gaussianReal]
  var_one j := by
    have hlaw : HasLaw (fun ω : κ → ℝ ↦ ω j) (gaussianReal 0 1)
        (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j).hasLaw
    change variance (fun ω : κ → ℝ ↦ ω j) (Measure.pi fun _ : κ ↦ gaussianReal 0 1) = 1
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    norm_num
  indep_coords := iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Any random vector $Z : \Omega \to (\kappa \to \mathbb{R})$ with standard multivariate normal
product law $\bigotimes_{j \in \kappa} \mathcal{N}(0, 1)$ satisfies `IsStandardLatentVector`. -/
theorem IsStandardLatentVector.of_hasLaw_gaussianPi {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {Z : Ω → (κ → ℝ)} {μ : Measure Ω}
    (hZ : HasLaw Z (Measure.pi fun _ : κ ↦ gaussianReal 0 1) μ) :
    IsStandardLatentVector Z μ := by
  have hprob : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  have hcoord : ∀ j : κ, HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) μ := fun j ↦
    ((measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j).hasLaw).fun_comp hZ
  refine
    { memLp_two := fun j ↦ (hcoord j).memLp (memLp_id_gaussianReal 2)
      mean_zero := fun j ↦ by rw [(hcoord j).integral_eq, integral_id_gaussianReal]
      var_one := fun j ↦ by rw [(hcoord j).variance_eq, variance_id_gaussianReal]; norm_num
      indep_coords := ?_ }
  exact (iIndepFun_iff_hasLaw_pi_pi hcoord).mpr hZ

/-- Equicorrelated predictor vector $X(\omega) = Z(\omega) \mathbf{A}$ induced by latent vector
$Z$ and collinearity parameter $\Delta$. -/
def latentPredictors {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ)
    (ω : Ω) : κ → ℝ :=
  Z ω ᵥ* collinearityMatrix κ Δ

lemma latentPredictors_def {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ) :
    latentPredictors Z Δ = fun ω ↦ Z ω ᵥ* collinearityMatrix κ Δ := rfl

@[simp, grind =]
lemma latentPredictors_apply {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ)
    (ω : Ω) (j : κ) :
    latentPredictors Z Δ ω j = (Z ω ᵥ* collinearityMatrix κ Δ) j := rfl

/-- Each coordinate of `latentPredictors Z Δ` belongs to `L²(μ)` whenever `Z` has `L²`
coordinates. -/
lemma memLp_two_latentPredictors {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} {μ : Measure Ω} (hL2 : ∀ j : κ, MemLp (fun ω ↦ Z ω j) 2 μ) (Δ : ℝ)
    (j : κ) :
    MemLp (fun ω ↦ latentPredictors Z Δ ω j) 2 μ := by
  have heq : (fun ω ↦ latentPredictors Z Δ ω j) =
      fun ω ↦ ∑ m : κ, Z ω m * collinearityMatrix κ Δ m j := by
    ext ω
    simp [Matrix.vecMul, dotProduct]
  rw [heq]
  exact memLp_finsetSum Finset.univ
    (f := fun m ω ↦ Z ω m * collinearityMatrix κ Δ m j) fun m _ ↦ (hL2 m).mul_const _

/-- Each coordinate of `latentPredictors Z Δ` has zero mean whenever `Z` has zero-mean `L²`
coordinates. -/
lemma integral_latentPredictors_eq_zero {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] {Z : Ω → (κ → ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hL2 : ∀ j : κ, MemLp (fun ω ↦ Z ω j) 2 μ) (hMean : ∀ j : κ, ∫ ω, Z ω j ∂μ = 0) (Δ : ℝ)
    (j : κ) :
    ∫ ω, latentPredictors Z Δ ω j ∂μ = 0 := by
  have hpt : ∀ ω, latentPredictors Z Δ ω j = ∑ m : κ, Z ω m * collinearityMatrix κ Δ m j :=
    fun ω ↦ by simp [Matrix.vecMul, dotProduct]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ
    (f := fun m ω ↦ Z ω m * collinearityMatrix κ Δ m j)
    fun m _ ↦ ((hL2 m).mul_const _).integrable one_le_two]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_mul_const, hMean m, zero_mul]

/-- Population covariance identity $\mathrm{cov}(Z \mathbf{A}) = \mathbf{A} \mathbf{A}^{\mathsf{T}}$
under `IsStandardLatentVector Z μ`. -/
theorem covMatrix_latentPredictors {Ω κ : Type*} [MeasurableSpace Ω] {Z : Ω → (κ → ℝ)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    [IsStandardLatentVector Z μ] (Δ : ℝ) :
    covMatrix (latentPredictors Z Δ) μ =
      collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ := by
  ext i j
  rw [covMatrix_apply]
  have hXi : (fun ω ↦ latentPredictors Z Δ ω i) =
      fun ω ↦ ∑ m : κ, collinearityMatrix κ Δ m i * Z ω m := by
    ext ω
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have hXj : (fun ω ↦ latentPredictors Z Δ ω j) =
      fun ω ↦ ∑ l : κ, collinearityMatrix κ Δ l j * Z ω l := by
    ext ω
    simp [Matrix.vecMul, dotProduct, mul_comm]
  rw [hXi, hXj, covariance_fun_sum_fun_sum
    (fun m ↦ (IsStandardLatentVector.memLp_two m).const_mul _)
    (fun l ↦ (IsStandardLatentVector.memLp_two l).const_mul _)]
  have hcovZ := covMatrix_of_isStandardLatentVector Z μ
  calc
    (∑ m : κ, ∑ l : κ,
        covariance (fun ω ↦ collinearityMatrix κ Δ m i * Z ω m)
          (fun ω ↦ collinearityMatrix κ Δ l j * Z ω l) μ)
      = ∑ m : κ, ∑ l : κ,
          collinearityMatrix κ Δ m i * collinearityMatrix κ Δ l j * (covMatrix Z μ m l) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, covMatrix_apply]
        ring
    _ = ∑ m : κ, collinearityMatrix κ Δ i m * (collinearityMatrix κ Δ)ᵀ m j := by
        rw [hcovZ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single m]
        · simp only [Matrix.one_apply_eq, mul_one, Matrix.transpose_apply]
          have hsym := Matrix.IsSymm.apply (collinearityMatrix_isSymm κ Δ) m i
          have hsym' := Matrix.IsSymm.apply (collinearityMatrix_isSymm κ Δ) m j
          rw [hsym, hsym']
        · intro l _ hlm
          simp [Matrix.one_apply_ne (Ne.symm hlm)]
        · intro hm
          exact False.elim (hm (Finset.mem_univ m))
    _ = (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j := (Matrix.mul_apply).symm

/-- Explicit equicorrelated population covariance expansion
$\mathrm{cov}(Z \mathbf{A}) = (2\Delta + (p - 2)\Delta^2)\mathbf{J} + (1 - \Delta)^2\mathbf{I}$. -/
theorem covMatrix_latentPredictors_eq_add_smul {Ω κ : Type*} [MeasurableSpace Ω] {Z : Ω → (κ → ℝ)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    [IsStandardLatentVector Z μ] (Δ : ℝ) :
    covMatrix (latentPredictors Z Δ) μ =
      (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) • onesMatrix κ +
        (1 - Δ) ^ 2 • (1 : Matrix κ κ ℝ) := by
  rw [covMatrix_latentPredictors, collinearityMatrix_mul_transpose]

/-- Closed-form predictor marginal variance
$\mathrm{Var}(X_i) = 1 + (p - 1)\Delta^2$ under `IsStandardLatentVector Z μ`. -/
theorem variance_latentPredictors {Ω κ : Type*} [MeasurableSpace Ω] {Z : Ω → (κ → ℝ)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    [IsStandardLatentVector Z μ] (Δ : ℝ) (i : κ) :
    variance (fun ω ↦ latentPredictors Z Δ ω i) μ =
      1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2 := by
  have hmem := memLp_two_latentPredictors (Z := Z) (μ := μ) IsStandardLatentVector.memLp_two Δ i
  rw [← covMatrix_diag hmem.aemeasurable, covMatrix_latentPredictors,
    collinearityMatrix_mul_transpose_diag]

/-- Population latent linear response $Y(\omega) = X(\omega) \cdot \beta + \varepsilon(\omega)$
with $X(\omega) = Z(\omega) \mathbf{A}$. -/
def latentResponse {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ)
    (β : κ → ℝ) (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  latentPredictors Z Δ ω ⬝ᵥ β + ε ω

lemma latentResponse_def {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ)
    (β : κ → ℝ) (ε : Ω → ℝ) :
    latentResponse Z Δ β ε = fun ω ↦ latentPredictors Z Δ ω ⬝ᵥ β + ε ω := rfl

@[simp, grind =]
lemma latentResponse_apply {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ)
    (β : κ → ℝ) (ε : Ω → ℝ) (ω : Ω) :
    latentResponse Z Δ β ε ω = latentPredictors Z Δ ω ⬝ᵥ β + ε ω := rfl

/-- Latent-coordinate form of the linear response:
$Y(\omega) = Z(\omega) \cdot (\mathbf{A} \beta) + \varepsilon(\omega)$. -/
theorem latentResponse_eq_dotProduct_mulVec {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → (κ → ℝ)) (Δ : ℝ) (β : κ → ℝ) (ε : Ω → ℝ) (ω : Ω) :
    latentResponse Z Δ β ε ω = Z ω ⬝ᵥ (collinearityMatrix κ Δ *ᵥ β) + ε ω := by
  rw [latentResponse_apply, latentPredictors_def, Matrix.dotProduct_mulVec]

end MeasureCovarianceAndLatentVector

/-! ### 5. Sample-Matrix Latent Model and Baseline Validation MSE -/

section SampleModelAndBaselineMSE

/-- Population mean-squared-error loss functional
$\mathbb{E}[(\hat{f}(W) - Y)^2]$ with respect to measure $\mu$. -/
noncomputable def popMseLoss {Ω α : Type*} [MeasurableSpace Ω] (fHat : α → ℝ) (W : Ω → α)
    (Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (fHat (W ω) - Y ω) ^ 2 ∂μ

lemma popMseLoss_def {Ω α : Type*} [MeasurableSpace Ω] (fHat : α → ℝ) (W : Ω → α) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    popMseLoss fHat W Y μ = ∫ ω, (fHat (W ω) - Y ω) ^ 2 ∂μ := rfl

@[simp, grind =]
lemma popMseLoss_apply {Ω α : Type*} [MeasurableSpace Ω] (fHat : α → ℝ) (W : Ω → α) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    popMseLoss fHat W Y μ = ∫ ω, (fHat (W ω) - Y ω) ^ 2 ∂μ := rfl

/-- Expected sample-average mean-squared-error loss functional
$\mathbb{E}\!\left[\frac{1}{|\iota|} \sum_{k \in \iota} (\hat{f}(\mathbf{X})_k - y_k)^2\right]$
for an $|\iota| \times |\kappa|$ random design matrix $\mathbf{X}$ and response vector $y$. -/
noncomputable def sampleMseLoss {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) : ℝ :=
  ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ k : ι, (fHat (X ω) k - y ω k) ^ 2) ∂μ

lemma sampleMseLoss_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) :
    sampleMseLoss fHat X y μ =
      ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ k : ι, (fHat (X ω) k - y ω k) ^ 2) ∂μ := rfl

@[simp, grind =]
lemma sampleMseLoss_apply {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) :
    sampleMseLoss fHat X y μ =
      ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ k : ι, (fHat (X ω) k - y ω k) ^ 2) ∂μ := rfl

/-- Mixin class for an $|\iota| \times |\kappa|$ random latent matrix
$\mathbf{Z} : \Omega \to \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{R}$ with mutually independent,
mean-zero, unit-variance `L²` entries. -/
class IsStandardLatentSample {Ω ι κ : Type*} [MeasurableSpace Ω] (Z : Ω → Matrix ι κ ℝ)
    (μ : Measure Ω) : Prop where
  /-- Every matrix entry `Z ω k j` belongs to `L²(μ)`. -/
  memLp_two : ∀ (k : ι) (j : κ), MemLp (fun ω ↦ Z ω k j) 2 μ
  /-- Every matrix entry `Z ω k j` has expectation zero. -/
  mean_zero : ∀ (k : ι) (j : κ), ∫ ω, Z ω k j ∂μ = 0
  /-- Every matrix entry `Z ω k j` has unit variance. -/
  var_one : ∀ (k : ι) (j : κ), variance (fun ω ↦ Z ω k j) μ = 1
  /-- All $|\iota| \times |\kappa|$ entries of `Z` are mutually independent under `μ`. -/
  indep_entries : iIndepFun (fun (p : ι × κ) ω ↦ Z ω p.1 p.2) μ

/-- Every observation row $k \in \iota$ of an `IsStandardLatentSample` matrix satisfies
`IsStandardLatentVector`. -/
theorem IsStandardLatentSample.row_isStandardLatentVector {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Z : Ω → Matrix ι κ ℝ} {μ : Measure Ω} [IsStandardLatentSample Z μ] (k : ι) :
    IsStandardLatentVector (fun ω j ↦ Z ω k j) μ where
  memLp_two j := IsStandardLatentSample.memLp_two k j
  mean_zero j := IsStandardLatentSample.mean_zero k j
  var_one j := IsStandardLatentSample.var_one k j
  indep_coords :=
    IsStandardLatentSample.indep_entries.precomp (g := fun j : κ ↦ (k, j)) fun _ _ h ↦
      (Prod.mk.inj h).2

/-- Distinct observation rows $k_1 \ne k_2$ of an `IsStandardLatentSample` matrix are independent
random vectors. -/
theorem IsStandardLatentSample.indepFun_rows {Ω ι κ : Type*} [MeasurableSpace Ω] [Finite κ]
    {Z : Ω → Matrix ι κ ℝ} {μ : Measure Ω} [IsStandardLatentSample Z μ] {k₁ k₂ : ι}
    (hk : k₁ ≠ k₂) :
    (fun ω j ↦ Z ω k₁ j) ⟂ᵢ[μ] (fun ω j ↦ Z ω k₂ j) := by
  classical
  have := Fintype.ofFinite κ
  let S : Finset (ι × κ) := Finset.univ.map ⟨fun j : κ ↦ (k₁, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let T : Finset (ι × κ) := Finset.univ.map ⟨fun j : κ ↦ (k₂, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and] at hpS hpT
    rcases hpS with ⟨j₁, rfl⟩
    rcases hpT with ⟨j₂, heq⟩
    exact hk (Prod.mk.inj heq).1.symm
  have hind := (IsStandardLatentSample.indep_entries (Z := Z) (μ := μ)).indepFun_finset₀ S T hST
    fun p ↦ (IsStandardLatentSample.memLp_two (Z := Z) (μ := μ) p.1 p.2).aemeasurable
  let φ₁ : (S → ℝ) → (κ → ℝ) := fun f j ↦
    f ⟨(k₁, j), Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let φ₂ : (T → ℝ) → (κ → ℝ) := fun f j ↦
    f ⟨(k₂, j), Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hφ₁ : Measurable φ₁ := .of_eval fun _ ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := .of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hφ₁ hφ₂

/-- Canonical measurable equivalence between `(ι × κ) → ℝ` and `Matrix ι κ ℝ`. -/
def prodPiMeasurableEquivMatrix (ι κ : Type*) : ((ι × κ) → ℝ) ≃ᵐ Matrix ι κ ℝ :=
  (MeasurableEquiv.curry ι κ ℝ).trans (Matrix.ofMeasurableEquiv ι κ ℝ)

lemma prodPiMeasurableEquivMatrix_def (ι κ : Type*) :
    prodPiMeasurableEquivMatrix ι κ =
      (MeasurableEquiv.curry ι κ ℝ).trans (Matrix.ofMeasurableEquiv ι κ ℝ) := rfl

@[simp, grind =]
lemma prodPiMeasurableEquivMatrix_apply (ι κ : Type*) (f : (ι × κ) → ℝ) (k : ι) (j : κ) :
    prodPiMeasurableEquivMatrix ι κ f k j = f (k, j) := rfl

@[simp, grind =]
lemma prodPiMeasurableEquivMatrix_symm_apply (ι κ : Type*) (M : Matrix ι κ ℝ) (p : ι × κ) :
    (prodPiMeasurableEquivMatrix ι κ).symm M p = M p.1 p.2 := rfl

/-- Any random matrix $\mathbf{Z} : \Omega \to \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{R}$ whose
flattened entry tuple has law $\bigotimes_{p \in \iota \times \kappa} \mathcal{N}(0, 1)$ satisfies
`IsStandardLatentSample`. -/
theorem IsStandardLatentSample.of_hasLaw_gaussianMatrix {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {Z : Ω → Matrix ι κ ℝ} {μ : Measure Ω}
    (hZ : HasLaw Z
      ((Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1).map (prodPiMeasurableEquivMatrix ι κ)) μ) :
    IsStandardLatentSample Z μ := by
  let e := prodPiMeasurableEquivMatrix ι κ
  have hflat : HasLaw (fun ω ↦ e.symm (Z ω)) (Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1) μ := by
    have hsymm : HasLaw e.symm (Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1)
        ((Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1).map e) :=
      { aemeasurable := e.symm.measurable.aemeasurable
        map_eq := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] }
    exact hsymm.fun_comp hZ
  have hvec : IsStandardLatentVector (fun ω (p : ι × κ) ↦ Z ω p.1 p.2) μ :=
    IsStandardLatentVector.of_hasLaw_gaussianPi hflat
  exact
    { memLp_two := fun k j ↦ hvec.memLp_two (k, j)
      mean_zero := fun k j ↦ hvec.mean_zero (k, j)
      var_one := fun k j ↦ hvec.var_one (k, j)
      indep_entries := hvec.indep_coords }

/-- Pushforward of the standard Gaussian product measure onto `Matrix ι κ ℝ` satisfies
`IsStandardLatentSample` under the identity random matrix. -/
instance instIsStandardLatentSampleIdGaussianMatrix (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsStandardLatentSample (id : Matrix ι κ ℝ → Matrix ι κ ℝ)
      ((Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1).map (prodPiMeasurableEquivMatrix ι κ)) :=
  IsStandardLatentSample.of_hasLaw_gaussianMatrix HasLaw.id

/-- Sample predictor matrix $\mathbf{X}(\omega) = \mathbf{Z}(\omega) \mathbf{A}$ of dimensions
$|\iota| \times |\kappa|$. -/
def latentSamplePredictors {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → Matrix ι κ ℝ)
    (Δ : ℝ) (ω : Ω) : Matrix ι κ ℝ :=
  Z ω * collinearityMatrix κ Δ

lemma latentSamplePredictors_def {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → Matrix ι κ ℝ) (Δ : ℝ) :
    latentSamplePredictors Z Δ = fun ω ↦ Z ω * collinearityMatrix κ Δ := rfl

@[simp, grind =]
lemma latentSamplePredictors_apply {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → Matrix ι κ ℝ) (Δ : ℝ) (ω : Ω) (k : ι) (j : κ) :
    latentSamplePredictors Z Δ ω k j = (Z ω * collinearityMatrix κ Δ) k j := rfl

/-- Row $k$ of `latentSamplePredictors Z Δ` agrees with `latentPredictors` applied to row $k$ of
`Z`. -/
theorem latentSamplePredictors_row {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → Matrix ι κ ℝ) (Δ : ℝ) (ω : Ω) (k : ι) :
    (fun j : κ ↦ latentSamplePredictors Z Δ ω k j) =
      latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω := by
  ext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Sample linear response vector
$\mathbf{y}(\omega) = \mathbf{X}(\omega)\beta + \varepsilon(\omega) =
  \mathbf{Z}(\omega)\mathbf{A}\beta + \varepsilon(\omega)$. -/
def latentSampleResponse {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ] (Z : Ω → Matrix ι κ ℝ)
    (Δ : ℝ) (β : κ → ℝ) (ε : Ω → (ι → ℝ)) (ω : Ω) : ι → ℝ :=
  latentSamplePredictors Z Δ ω *ᵥ β + ε ω

lemma latentSampleResponse_def {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → Matrix ι κ ℝ) (Δ : ℝ) (β : κ → ℝ) (ε : Ω → (ι → ℝ)) :
    latentSampleResponse Z Δ β ε = fun ω ↦ latentSamplePredictors Z Δ ω *ᵥ β + ε ω := rfl

@[simp, grind =]
lemma latentSampleResponse_apply {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → Matrix ι κ ℝ) (Δ : ℝ) (β : κ → ℝ) (ε : Ω → (ι → ℝ)) (ω : Ω) (k : ι) :
    latentSampleResponse Z Δ β ε ω k =
      latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k) ω := by
  rw [latentSampleResponse_def, latentResponse_apply, ← latentSamplePredictors_row]
  rfl

/-- Population MSE excess-risk decomposition for a linear predictor
$\hat{f}(x) = x \cdot \hat{\beta}$ evaluated on centered `L²` predictors $W$ and independent
centered `L²` noise $\varepsilon$:
$\mathrm{MSE}(\hat{\beta}) = \mathrm{Var}(\varepsilon) +
  (\hat{\beta} - \beta)^{\mathsf{T}} \mathrm{cov}(W) (\hat{\beta} - \beta)$. -/
theorem popMseLoss_dotProduct_eq_variance_add_quadForm {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] {W : Ω → (κ → ℝ)} {ε : Ω → ℝ}
    (hWL2 : ∀ j : κ, MemLp (fun ω ↦ W ω j) 2 μ) (hWMean : ∀ j : κ, ∫ ω, W ω j ∂μ = 0)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : W ⟂ᵢ[μ] ε)
    (βHat β : κ → ℝ) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) W (fun ω ↦ W ω ⬝ᵥ β + ε ω) μ =
      variance ε μ + (βHat - β) ⬝ᵥ (covMatrix W μ *ᵥ (βHat - β)) := by
  let δ : κ → ℝ := βHat - β
  let U : Ω → ℝ := fun ω ↦ W ω ⬝ᵥ δ
  have hdiff : ∀ ω, ((W ω ⬝ᵥ βHat) - (W ω ⬝ᵥ β + ε ω)) ^ 2 = (U - ε) ω ^ 2 := fun ω ↦ by
    have hlin : (W ω ⬝ᵥ βHat) - (W ω ⬝ᵥ β + ε ω) = U ω - ε ω := by
      simp only [U, δ, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [Pi.sub_apply, hlin]
  have hUL2 : MemLp U 2 μ := by
    have heq : U = fun ω ↦ ∑ j : κ, W ω j * δ j := rfl
    rw [heq]
    exact memLp_finsetSum Finset.univ
      (f := fun j ω ↦ W ω j * δ j) fun j _ ↦ (hWL2 j).mul_const (δ j)
  have hUMean : ∫ ω, U ω ∂μ = 0 := by
    change ∫ ω, (∑ j : κ, W ω j * δ j) ∂μ = 0
    rw [integral_finsetSum Finset.univ (f := fun j ω ↦ W ω j * δ j)
      fun j _ ↦ ((hWL2 j).mul_const (δ j)).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_mul_const, hWMean j, zero_mul]
  have hUE_mean : ∫ ω, (U - ε) ω ∂μ = 0 := by
    change ∫ ω, (U ω - ε ω) ∂μ = 0
    rw [integral_sub (hUL2.integrable one_le_two) (hεL2.integrable one_le_two), hUMean, hεMean,
      sub_zero]
  have hU_indep : U ⟂ᵢ[μ] ε := by
    have hmeas : Measurable (fun x : κ → ℝ ↦ x ⬝ᵥ δ) := by
      change Measurable (fun x : κ → ℝ ↦ ∑ j : κ, x j * δ j)
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const
    exact hIndep.comp hmeas measurable_id
  rw [popMseLoss_def]
  simp_rw [hdiff]
  rw [← variance_of_integral_eq_zero (hUL2.sub hεL2).aemeasurable hUE_mean,
    variance_sub hUL2 hεL2, hU_indep.covariance_eq_zero hUL2 hεL2,
    variance_of_integral_eq_zero hUL2.aemeasurable hUMean,
    integral_dotProduct_sq_eq_quadForm hWL2 hWMean δ]
  ring

/-- Baseline validation population MSE under exact parameter recovery ($\hat{\beta} = \beta$):
$\mathrm{MSE}(\hat{f}(X), Y) = \mathbb{E}[\varepsilon^2] = \mathrm{Var}(\varepsilon)$. -/
theorem popMseLoss_latentPredictors_of_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] [DecidableEq κ] (Z : Ω → (κ → ℝ)) (Δ : ℝ) {βHat β : κ → ℝ} {ε : Ω → ℝ}
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      variance ε μ := by
  subst hβ
  rw [popMseLoss_def]
  have hsq : ∀ ω, (latentPredictors Z Δ ω ⬝ᵥ βHat - latentResponse Z Δ βHat ε ω) ^ 2 =
      ε ω ^ 2 := fun ω ↦ by
    rw [latentResponse_apply]
    ring
  simp_rw [hsq]
  exact (variance_of_integral_eq_zero hεL2.aemeasurable hεMean).symm

/-- Baseline sample-average validation MSE on `Fin n` ($n > 0$) under exact parameter recovery
($\hat{\beta} = \beta$):
$\mathrm{MSE}(\hat{f}(\mathbf{X}), \mathbf{y}) = v$ when each noise coordinate has mean zero and
variance $v$. -/
theorem sampleMseLoss_latentSamplePredictors_of_eq {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ}
    (hβ : βHat = β) (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleMseLoss (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat) (latentSamplePredictors Z Δ)
        (latentSampleResponse Z Δ β ε) μ = v := by
  subst hβ
  rw [sampleMseLoss_def]
  have hterm : ∀ (ω : Ω) (k : Fin n),
      ((latentSamplePredictors Z Δ ω *ᵥ βHat) k - latentSampleResponse Z Δ βHat ε ω k) ^ 2 =
        ε ω k ^ 2 := fun ω k ↦ by
    change ((latentSamplePredictors Z Δ ω *ᵥ βHat) k -
      ((latentSamplePredictors Z Δ ω *ᵥ βHat) k + ε ω k)) ^ 2 = ε ω k ^ 2
    ring
  simp_rw [hterm]
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun k ω ↦ ε ω k ^ 2)
    fun k _ ↦ (hεL2 k).integrable_sq]
  have hk_int : ∀ k ∈ (Finset.univ : Finset (Fin n)), ∫ ω, ε ω k ^ 2 ∂μ = v := fun k _ ↦ by
    rw [← variance_of_integral_eq_zero (hεL2 k).aemeasurable (hεMean k), hεVar k]
  rw [Finset.sum_congr rfl hk_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

end SampleModelAndBaselineMSE

end Papers.arxiv_2510_00557
