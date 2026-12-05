module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20096.NormalizationLayer
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.Probability.Moments.Variance

import PaperLib.Optimization.FirstOrder.PreconditionedGradient
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficient Empirical Fisher Information, AdaFisher Algorithm, and Multi-GPU Aggregation

Formalization of Section 3.3 (`Chapter_3.tex`, lines 110–128), Chapter 4 Sections 4.1–4.2
(`Chapter_4.tex`, lines 1–84), and Appendix A Proposition A.0.2 (`Appendix_A.tex`, lines 36–67)
of `arXiv:2504.20096v1` (*Towards Practical Second-Order Optimizers in Deep Learning: Insights
from Fisher Information Analysis* by Damien Martins Gomes), under standard Lean axioms.

## Main declarations

- **Neuronal independence & diagonal Kronecker (`Appendix_A.tex`, L46–55)**:
  `covMatrix_eq_diagPart_of_pairwise_indepFun`, `diagonal_kronecker_diagonal`,
  `diagPart_kronecker_diagPart`.
- **Min-max diagonal normalization (`Appendix_A.tex`, L56–66)**: `diagMin`, `diagMax`,
  `minMaxDiag`, `minMaxDiag_eq_inv_sqrt_congruence`, Loewner/spectral `[0, 1]` bounds, endpoint
  attainment, and positive-affine invariance.
- **Proposition 3.3.2 / A.0.2 (`prop:proposition1`, `eq:FIMDiag`)**: `efficientFIM`,
  `blockEfficientFIM`, Loewner `[λ, 1 + λ]` and inverse `[(1 + λ)⁻¹, λ⁻¹]` bounds,
  `adaFisherPrecondGrad`, quadratic-model optimality, and `relative_inv_perturbation_le`.
- **Algorithm 1 (`alg:adaFisher1`) & multi-GPU KFs (`Chapter_4.tex`, L48–84)**:
  `AdaFisherHyperparams`, `AdaFisherLayerState`, `adaFisherFirstMomentHat`, `firstMomentRollout`,
  `adaFisherWStep`, `adaFisherStep`, `adaFisherRollout`, `distributedKFAvg`, and
  `distributedEfficientFIM`.
-/

public section

namespace Papers.arxiv_2504_20096

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder
  RealInnerProductSpace

/-! ### Section 1: Neuronal Independence Diagonalization & Diagonal Kronecker Products -/

/-- Under pairwise coordinate independence on a probability space, the population covariance
matrix has zero off-diagonal entries and equals its `diagPart` (`Appendix_A.tex`, lines 48–49). -/
theorem covMatrix_eq_diagPart_of_pairwise_indepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι] (X : Ω → ι → ℝ)
    (hInt : ∀ i : ι, Integrable (fun ω ↦ X ω i) μ)
    (hIndep : ∀ i j : ι, i ≠ j → IndepFun (fun ω ↦ X ω i) (fun ω ↦ X ω j) μ) :
    let covMat : Matrix ι ι ℝ :=
      Matrix.of fun i j ↦ ∫ ω, (X ω i - ∫ ω', X ω' i ∂μ) * (X ω j - ∫ ω', X ω' j ∂μ) ∂μ
    covMat = diagPart covMat := by
  intro covMat; ext i j; by_cases hij : i = j
  · subst hij; simp [diagPart_apply]
  · simp only [diagPart_apply, hij, ↓reduceIte, covMat, Matrix.of_apply]
    let m : ι → ℝ := fun k ↦ ∫ ω', X ω' k ∂μ
    have hSubInt : ∀ k : ι, Integrable (fun ω ↦ X ω k - m k) μ :=
      fun k ↦ (hInt k).sub (integrable_const (m k))
    have hCenterIndep : IndepFun (fun ω ↦ X ω i - m i) (fun ω ↦ X ω j - m j) μ :=
      (hIndep i j hij).comp (measurable_id.sub measurable_const)
        (measurable_id.sub measurable_const)
    have hZeroMean : ∫ ω, (X ω i - m i) ∂μ = 0 := by
      rw [integral_sub (hInt i) (integrable_const (m i)), integral_const]; simp [m]
    change ∫ ω, (X ω i - m i) * (X ω j - m j) ∂μ = 0
    rw [hCenterIndep.integral_fun_mul_eq_mul_integral (hSubInt i).aestronglyMeasurable
      (hSubInt j).aestronglyMeasurable, hZeroMean, zero_mul]

/-- The Kronecker product of two diagonal matrices is diagonal (`Appendix_A.tex`, lines 50–53). -/
theorem diagonal_kronecker_diagonal {m n : Type*} [DecidableEq m] [DecidableEq n]
    (d₁ : m → ℝ) (d₂ : n → ℝ) :
    Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal fun ij : m × n ↦ d₁ ij.1 * d₂ ij.2 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [Matrix.kroneckerMap_apply, Prod.ext_iff, hi, hj]
/-- `diagPart A ⊗ₖ diagPart B` is diagonal with entries `A i i * B j j` (`Appendix_A.tex`). -/
theorem diagPart_kronecker_diagPart {m n : Type*} [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    diagPart A ⊗ₖ diagPart B = Matrix.diagonal fun ij : m × n ↦ A ij.1 ij.1 * B ij.2 ij.2 := by
  rw [diagPart_def, diagPart_def]; exact diagonal_kronecker_diagonal A.diag B.diag

/-! ### Section 2: Min-Max Diagonal Normalization (`Appendix_A.tex`, lines 56–66) -/

section DiagExtrema
variable {n : Type*} [Fintype n] [Nonempty n]

/-- Minimum diagonal entry `m_min = min_i M_{i,i}` of a nonempty finite square matrix `M`. -/
def diagMin (M : Matrix n n ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty M.diag
/-- Definitional unfolding of `diagMin`. -/
theorem diagMin_def (M : Matrix n n ℝ) :
    diagMin M = Finset.univ.inf' Finset.univ_nonempty M.diag := by rfl
/-- `diagMin M` bounds every diagonal entry of `M` from below. -/
theorem diagMin_le (M : Matrix n n ℝ) (i : n) : diagMin M ≤ M i i :=
  Finset.univ.inf'_le M.diag (Finset.mem_univ i)
/-- `diagMin M` is attained at some diagonal index `i : n`. -/
theorem exists_diag_eq_diagMin (M : Matrix n n ℝ) : ∃ i : n, M i i = diagMin M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M.diag; exact ⟨i, hi.symm⟩
/-- Universal lower-bound characterization of `diagMin M`. -/
theorem le_diagMin_iff (M : Matrix n n ℝ) (c : ℝ) : c ≤ diagMin M ↔ ∀ i : n, c ≤ M i i := by
  simp [diagMin]

/-- Maximum diagonal entry `m_max = max_i M_{i,i}` of a nonempty finite square matrix `M`. -/
def diagMax (M : Matrix n n ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty M.diag
/-- Definitional unfolding of `diagMax`. -/
theorem diagMax_def (M : Matrix n n ℝ) :
    diagMax M = Finset.univ.sup' Finset.univ_nonempty M.diag := by rfl
/-- Every diagonal entry of `M` is bounded above by `diagMax M`. -/
theorem le_diagMax (M : Matrix n n ℝ) (i : n) : M i i ≤ diagMax M :=
  Finset.univ.le_sup' M.diag (Finset.mem_univ i)
/-- `diagMax M` is attained at some diagonal index `i : n`. -/
theorem exists_diag_eq_diagMax (M : Matrix n n ℝ) : ∃ i : n, M i i = diagMax M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty M.diag; exact ⟨i, hi.symm⟩
/-- Universal upper-bound characterization of `diagMax M`. -/
theorem diagMax_le_iff (M : Matrix n n ℝ) (c : ℝ) : diagMax M ≤ c ↔ ∀ i : n, M i i ≤ c := by
  simp [diagMax]
/-- `diagMin M` never exceeds `diagMax M`. -/
theorem diagMin_le_diagMax (M : Matrix n n ℝ) : diagMin M ≤ diagMax M :=
  let i := Classical.arbitrary n; (diagMin_le M i).trans (le_diagMax M i)
end DiagExtrema

section MinMaxNormalization
variable {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]

/-- Min-max diagonal normalization `M' = diag((M_{i,i} - m_min) / (m_max - m_min))`. -/
noncomputable def minMaxDiag (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ (M i i - diagMin M) / (diagMax M - diagMin M)
/-- Definitional unfolding of `minMaxDiag`. -/
theorem minMaxDiag_def (M : Matrix n n ℝ) :
    minMaxDiag M = Matrix.diagonal fun i ↦ (M i i - diagMin M) / (diagMax M - diagMin M) := by rfl
/-- Entrywise evaluation of `minMaxDiag`. -/
@[simp] theorem minMaxDiag_apply (M : Matrix n n ℝ) (i j : n) :
    minMaxDiag M i j =
      if i = j then (M i i - diagMin M) / (diagMax M - diagMin M) else 0 := by
  rw [minMaxDiag_def, Matrix.diagonal_apply]
/-- `minMaxDiag` depends only on `diagPart M`. -/
@[simp] theorem minMaxDiag_diagPart (M : Matrix n n ℝ) :
    minMaxDiag (diagPart M) = minMaxDiag M := by
  have hMin : diagMin (diagPart M) = diagMin M := by simp [diagMin]
  have hMax : diagMax (diagPart M) = diagMax M := by simp [diagMax]
  ext i j; simp [minMaxDiag_apply, hMin, hMax]

/-- Symmetric inverse-square-root congruence identity `D⁻¹ * (diagPart M - m_min • 1) * D⁻¹ = M'`
for `D = diag(√(m_max - m_min))` when `diagMin M < diagMax M` (`Appendix_A.tex`, line 60). -/
theorem minMaxDiag_eq_inv_sqrt_congruence {M : Matrix n n ℝ} (h : diagMin M < diagMax M) :
    let D : Matrix n n ℝ := Matrix.diagonal fun _ : n ↦ Real.sqrt (diagMax M - diagMin M)
    IsUnit D ∧ D⁻¹ * (diagPart M - diagMin M • 1) * D⁻¹ = minMaxDiag M := by
  intro D; set δ : ℝ := diagMax M - diagMin M; have hδ : 0 < δ := sub_pos.mpr h
  set r : ℝ := Real.sqrt δ; have hr : 0 < r := Real.sqrt_pos.mpr hδ
  have hDet : D.det = r ^ Fintype.card n := by simp [D, r, δ, Matrix.det_diagonal]
  have hUnitD : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det D).mpr (IsUnit.mk0 _ (hDet ▸ pow_ne_zero _ hr.ne'))
  have hInvD : D⁻¹ = Matrix.diagonal fun _ : n ↦ r⁻¹ := Matrix.inv_eq_right_inv (by
    rw [show D = Matrix.diagonal (fun _ : n ↦ r) from rfl, Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.one_apply, mul_inv_cancel₀ hr.ne'])
  have hSubDiag : diagPart M - diagMin M • (1 : Matrix n n ℝ) =
      Matrix.diagonal fun i ↦ M i i - diagMin M := by ext i j; by_cases hij : i = j <;> simp [hij]
  refine ⟨hUnitD, ?_⟩
  rw [hInvD, hSubDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, minMaxDiag_def]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    calc r⁻¹ * (M i i - diagMin M) * r⁻¹
      = (M i i - diagMin M) * (r * r)⁻¹ := by rw [mul_inv]; ring
      _ = (M i i - diagMin M) / (diagMax M - diagMin M) := by
          rw [Real.mul_self_sqrt hδ.le, div_eq_mul_inv]
  · simp [hij]

/-- Every diagonal entry of `minMaxDiag M` is nonnegative. -/
theorem minMaxDiag_diag_nonneg (M : Matrix n n ℝ) (i : n) : 0 ≤ minMaxDiag M i i := by
  simp only [minMaxDiag_apply, ↓reduceIte]
  exact div_nonneg (sub_nonneg.mpr (diagMin_le M i)) (sub_nonneg.mpr (diagMin_le_diagMax M))
/-- Every diagonal entry of `minMaxDiag M` is at most `1`. -/
theorem minMaxDiag_diag_le_one (M : Matrix n n ℝ) (i : n) : minMaxDiag M i i ≤ 1 := by
  simp only [minMaxDiag_apply, ↓reduceIte]
  rcases (diagMin_le_diagMax M).eq_or_lt with hEq | hLt
  · rw [← hEq, sub_self, div_zero]; norm_num
  · exact (div_le_one (sub_pos.mpr hLt)).mpr (sub_le_sub_right (le_diagMax M i) _)
/-- `minMaxDiag M` is symmetric. -/
theorem isSymm_minMaxDiag (M : Matrix n n ℝ) : (minMaxDiag M).IsSymm := Matrix.isSymm_diagonal _
/-- `minMaxDiag M` is Hermitian. -/
theorem isHermitian_minMaxDiag (M : Matrix n n ℝ) : (minMaxDiag M).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
/-- `minMaxDiag M` is positive semidefinite. -/
theorem posSemidef_minMaxDiag (M : Matrix n n ℝ) : (minMaxDiag M).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simpa using minMaxDiag_diag_nonneg M i
/-- Loewner lower bound `0 ≤ minMaxDiag M` (`Appendix_A.tex`, line 62). -/
theorem zero_le_minMaxDiag (M : Matrix n n ℝ) : 0 ≤ minMaxDiag M :=
  Matrix.nonneg_iff_posSemidef.mpr (posSemidef_minMaxDiag M)
/-- Loewner upper bound `minMaxDiag M ≤ 1` (`Appendix_A.tex`, line 62). -/
theorem minMaxDiag_le_one (M : Matrix n n ℝ) : minMaxDiag M ≤ (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]
  have hEq : (1 : Matrix n n ℝ) - minMaxDiag M =
      Matrix.diagonal fun i ↦ 1 - (M i i - diagMin M) / (diagMax M - diagMin M) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hEq, Matrix.posSemidef_diagonal_iff]; intro i; have hle := minMaxDiag_diag_le_one M i
  simp only [minMaxDiag_apply, ↓reduceIte] at hle; linarith

/-- Spectral enclosure `spectrum ℝ (minMaxDiag M) ⊆ [0, 1]` (`Appendix_A.tex`, line 66). -/
theorem spectrum_minMaxDiag_subset_Icc (M : Matrix n n ℝ) :
    spectrum ℝ (minMaxDiag M) ⊆ Set.Icc 0 1 := by
  rw [minMaxDiag_def, spectrum_diagonal]; rintro _ ⟨i, rfl⟩
  have hlo := minMaxDiag_diag_nonneg M i; have hhi := minMaxDiag_diag_le_one M i
  simp only [minMaxDiag_apply, ↓reduceIte] at hlo hhi; exact ⟨hlo, hhi⟩
/-- When `diagMin M < diagMax M`, `0` belongs to `spectrum ℝ (minMaxDiag M)`. -/
theorem zero_mem_spectrum_minMaxDiag {M : Matrix n n ℝ} (h : diagMin M < diagMax M) :
    (0 : ℝ) ∈ spectrum ℝ (minMaxDiag M) := by
  rw [minMaxDiag_def, spectrum_diagonal]; obtain ⟨i, hi⟩ := exists_diag_eq_diagMin M
  exact ⟨i, (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr (by simp [hi])⟩
/-- When `diagMin M < diagMax M`, `1` belongs to `spectrum ℝ (minMaxDiag M)`. -/
theorem one_mem_spectrum_minMaxDiag {M : Matrix n n ℝ} (h : diagMin M < diagMax M) :
    (1 : ℝ) ∈ spectrum ℝ (minMaxDiag M) := by
  rw [minMaxDiag_def, spectrum_diagonal]; obtain ⟨i, hi⟩ := exists_diag_eq_diagMax M
  exact ⟨i, by dsimp; rw [hi, div_self (sub_ne_zero.mpr h.ne')]⟩

/-- Positive-scale and identity-shift invariance `minMaxDiag (c • M + b • 1) = minMaxDiag M`. -/
theorem minMaxDiag_smul_add_smul_one (M : Matrix n n ℝ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    minMaxDiag (c • M + b • 1) = minMaxDiag M := by
  have hMin : diagMin (c • M + b • (1 : Matrix n n ℝ)) = c * diagMin M + b := by
    refine le_antisymm ?_ ((le_diagMin_iff _ _).mpr fun i ↦ ?_)
    · obtain ⟨i, hi⟩ := exists_diag_eq_diagMin M
      simpa [hi] using diagMin_le (c • M + b • (1 : Matrix n n ℝ)) i
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left (diagMin_le M i) hc.le) b
  have hMax : diagMax (c • M + b • (1 : Matrix n n ℝ)) = c * diagMax M + b := by
    refine le_antisymm ((diagMax_le_iff _ _).mpr fun i ↦ ?_) ?_
    · simpa using add_le_add_right (mul_le_mul_of_nonneg_left (le_diagMax M i) hc.le) b
    · obtain ⟨i, hi⟩ := exists_diag_eq_diagMax M
      simpa [hi] using le_diagMax (c • M + b • (1 : Matrix n n ℝ)) i
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [minMaxDiag_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, hMin, hMax]
    have hNum : c * M i i + b - (c * diagMin M + b) = c * (M i i - diagMin M) := by ring
    have hDen : c * diagMax M + b - (c * diagMin M + b) = c * (diagMax M - diagMin M) := by ring
    rw [hNum, hDen, mul_div_mul_left _ _ hc.ne']
  · simp [minMaxDiag_apply, hij]
end MinMaxNormalization

/-! ### Section 3: Proposition 3.3.2 / A.0.2 — Efficient Empirical Fisher Information -/

section EfficientFIM
variable {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]

/-- Spectral enclosure `spectrum ℝ (minMaxDiag H ⊗ₖ minMaxDiag S) ⊆ [0, 1]`. -/
theorem spectrum_minMaxDiag_kronecker_subset_Icc (H : Matrix m m ℝ) (S : Matrix n n ℝ) :
    spectrum ℝ (minMaxDiag H ⊗ₖ minMaxDiag S) ⊆ Set.Icc 0 1 := by
  rw [minMaxDiag_def H, minMaxDiag_def S, diagonal_kronecker_diagonal, spectrum_diagonal]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hH0 := minMaxDiag_diag_nonneg H i; have hH1 := minMaxDiag_diag_le_one H i
  have hS0 := minMaxDiag_diag_nonneg S j; have hS1 := minMaxDiag_diag_le_one S j
  simp only [minMaxDiag_apply, ↓reduceIte] at hH0 hH1 hS0 hS1
  exact ⟨mul_nonneg hH0 hS0, by nlinarith⟩

/-- **Efficient Empirical FIM** `F̃_{D_i} = H'_{D_{i-1}} ⊗ₖ S'_{D_i} + λ I` (`eq:FIMDiag`). -/
noncomputable def efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    Matrix (m × n) (m × n) ℝ := minMaxDiag H ⊗ₖ minMaxDiag S + lam • 1
/-- Definitional unfolding of `efficientFIM`. -/
theorem efficientFIM_def (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    efficientFIM H S lam = minMaxDiag H ⊗ₖ minMaxDiag S + lam • 1 := by rfl
/-- Explicit diagonal-matrix representation of `efficientFIM H S lam`. -/
theorem efficientFIM_eq_diagonal (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    efficientFIM H S lam =
      Matrix.diagonal fun ij : m × n ↦ minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam := by
  rw [efficientFIM_def, minMaxDiag_def H, minMaxDiag_def S, diagonal_kronecker_diagonal]
  ext ij kl; by_cases h : ij = kl <;> simp [h]
/-- Entrywise evaluation of `efficientFIM`. -/
@[simp] theorem efficientFIM_apply (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ)
    (ij kl : m × n) :
    efficientFIM H S lam ij kl =
      if ij = kl then minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam else 0 := by
  rw [efficientFIM_eq_diagonal, Matrix.diagonal_apply]
/-- Diagonal entry bounds `lam ≤ efficientFIM H S lam ij ij ≤ 1 + lam`. -/
theorem efficientFIM_diag_mem_Icc (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) (ij : m × n) :
    lam ≤ efficientFIM H S lam ij ij ∧ efficientFIM H S lam ij ij ≤ 1 + lam := by
  simp only [efficientFIM_apply, ↓reduceIte]
  refine ⟨?_, ?_⟩ <;> nlinarith [minMaxDiag_diag_nonneg H ij.1, minMaxDiag_diag_le_one H ij.1,
    minMaxDiag_diag_nonneg S ij.2, minMaxDiag_diag_le_one S ij.2]
/-- `efficientFIM` is symmetric. -/
theorem isSymm_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    (efficientFIM H S lam).IsSymm := by
  rw [efficientFIM_eq_diagonal]; exact Matrix.isSymm_diagonal _
/-- `efficientFIM` is Hermitian. -/
theorem isHermitian_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    (efficientFIM H S lam).IsHermitian := by
  ext ij kl; by_cases h : ij = kl <;> simp [h, Ne.symm]

/-- Loewner lower bound `lam • 1 ≤ efficientFIM H S lam` (`Appendix_A.tex`, line 64). -/
theorem smul_one_le_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    lam • (1 : Matrix (m × n) (m × n) ℝ) ≤ efficientFIM H S lam := by
  rw [Matrix.le_iff]
  have hSub : efficientFIM H S lam - lam • (1 : Matrix (m × n) (m × n) ℝ) =
      Matrix.diagonal fun ij : m × n ↦ minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 := by
    rw [efficientFIM_eq_diagonal]; ext ij kl; by_cases h : ij = kl <;> simp [h]
  rw [hSub, Matrix.posSemidef_diagonal_iff]
  exact fun ij ↦ mul_nonneg (minMaxDiag_diag_nonneg H ij.1) (minMaxDiag_diag_nonneg S ij.2)

/-- Loewner upper bound `efficientFIM H S lam ≤ (1 + lam) • 1` (`Appendix_A.tex`, line 64). -/
theorem efficientFIM_le_one_add_smul_one (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    efficientFIM H S lam ≤ (1 + lam) • (1 : Matrix (m × n) (m × n) ℝ) := by
  rw [Matrix.le_iff]
  have hSub : (1 + lam) • (1 : Matrix (m × n) (m × n) ℝ) - efficientFIM H S lam =
      Matrix.diagonal fun ij : m × n ↦ 1 - minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 := by
    rw [efficientFIM_eq_diagonal]; ext ij kl; by_cases h : ij = kl <;> simp [h]
  rw [hSub, Matrix.posSemidef_diagonal_iff]; intro ij
  have hHi := (efficientFIM_diag_mem_Icc H S lam ij).2
  simp only [efficientFIM_apply, ↓reduceIte] at hHi; linarith

/-- Spectral enclosure `spectrum ℝ (efficientFIM H S lam) ⊆ [lam, 1 + lam]`. -/
theorem spectrum_efficientFIM_subset_Icc (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ) :
    spectrum ℝ (efficientFIM H S lam) ⊆ Set.Icc lam (1 + lam) := by
  rw [efficientFIM_eq_diagonal, spectrum_diagonal]; rintro _ ⟨ij, rfl⟩; rw [Set.mem_Icc]
  simpa only [efficientFIM_apply, ↓reduceIte] using efficientFIM_diag_mem_Icc H S lam ij
/-- For `0 < lam`, `efficientFIM H S lam` is strictly positive definite. -/
theorem posDef_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (efficientFIM H S lam).PosDef :=
  Optimization.posDef_of_smul_one_le hlam (smul_one_le_efficientFIM H S lam)
/-- For `0 < lam`, `efficientFIM H S lam` is invertible (`IsUnit`). -/
theorem isUnit_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (efficientFIM H S lam) :=
  Optimization.isUnit_of_smul_one_le hlam (smul_one_le_efficientFIM H S lam)
/-- Closed-form diagonal inverse of `efficientFIM H S lam` for `0 < lam`. -/
theorem inv_efficientFIM_eq_diagonal (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) : (efficientFIM H S lam)⁻¹ = Matrix.diagonal fun ij : m × n ↦
      (minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [efficientFIM_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext ij kl; by_cases h : ij = kl
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (add_pos_of_nonneg_of_pos
      (mul_nonneg (minMaxDiag_diag_nonneg H ij.1) (minMaxDiag_diag_nonneg S ij.2)) hlam).ne'
  · simp [h]
/-- Inverse Loewner lower bound `(1 + lam)⁻¹ • 1 ≤ (efficientFIM H S lam)⁻¹` for `0 < lam`. -/
theorem inv_one_add_smul_one_le_inv_efficientFIM (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (1 + lam)⁻¹ • (1 : Matrix (m × n) (m × n) ℝ) ≤ (efficientFIM H S lam)⁻¹ := by
  simpa only [one_div] using Optimization.div_smul_one_le_inv hlam
    (smul_one_le_efficientFIM H S lam) (efficientFIM_le_one_add_smul_one H S lam)
/-- Inverse Loewner upper bound `(efficientFIM H S lam)⁻¹ ≤ lam⁻¹ • 1` for `0 < lam`. -/
theorem inv_efficientFIM_le_inv_smul_one (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) : (efficientFIM H S lam)⁻¹ ≤ lam⁻¹ • (1 : Matrix (m × n) (m × n) ℝ) := by
  simpa only [one_div] using Optimization.inv_le_div_smul_one hlam
    (smul_one_le_efficientFIM H S lam)

/-- Closed-form AdaFisher preconditioned gradient `ḡ = (F̃_D)⁻¹ *ᵥ g` (`Chapter_3.tex`, L120). -/
noncomputable def adaFisherPrecondGrad (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ)
    (g : m × n → ℝ) : m × n → ℝ := (efficientFIM H S lam)⁻¹ *ᵥ g
/-- Definitional unfolding of `adaFisherPrecondGrad`. -/
theorem adaFisherPrecondGrad_def (H : Matrix m m ℝ) (S : Matrix n n ℝ) (lam : ℝ)
    (g : m × n → ℝ) : adaFisherPrecondGrad H S lam g = (efficientFIM H S lam)⁻¹ *ᵥ g := by rfl
/-- Coordinate formula for `adaFisherPrecondGrad` when `0 < lam`. -/
@[simp] theorem adaFisherPrecondGrad_apply (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : m × n → ℝ) (ij : m × n) :
    adaFisherPrecondGrad H S lam g ij =
      g ij / (minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam) := by
  rw [adaFisherPrecondGrad_def, inv_efficientFIM_eq_diagonal H S hlam, Matrix.mulVec_diagonal,
    div_eq_inv_mul]
/-- Normal equation `efficientFIM H S lam *ᵥ adaFisherPrecondGrad H S lam g = g` for `0 < lam`. -/
theorem efficientFIM_mulVec_adaFisherPrecondGrad (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : m × n → ℝ) :
    efficientFIM H S lam *ᵥ adaFisherPrecondGrad H S lam g = g := by
  ext ij; rw [efficientFIM_eq_diagonal, Matrix.mulVec_diagonal,
    adaFisherPrecondGrad_apply H S hlam]
  exact mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos
    (mul_nonneg (minMaxDiag_diag_nonneg H ij.1) (minMaxDiag_diag_nonneg S ij.2)) hlam).ne'
/-- `-adaFisherPrecondGrad H S lam g` is the unique global minimizer of the local quadratic
curvature model `d ↦ g ⬝ᵥ d + (1 / 2) * (d ⬝ᵥ (efficientFIM H S lam *ᵥ d))` for `0 < lam`. -/
theorem isMinOn_quadModel_neg_adaFisherPrecondGrad (H : Matrix m m ℝ) (S : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g d : m × n → ℝ) :
    IsMinOn (fun u : m × n → ℝ ↦ g ⬝ᵥ u + (1 / 2 : ℝ) * (u ⬝ᵥ (efficientFIM H S lam *ᵥ u)))
      Set.univ d ↔ d = -adaFisherPrecondGrad H S lam g := by
  let c : m × n → ℝ := fun ij ↦ minMaxDiag H ij.1 ij.1 * minMaxDiag S ij.2 ij.2 + lam
  have hc : ∀ ij : m × n, 0 < c ij := fun ij ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (minMaxDiag_diag_nonneg H ij.1) (minMaxDiag_diag_nonneg S ij.2)) hlam
  let dStar : m × n → ℝ := -adaFisherPrecondGrad H S lam g
  have hdStar : ∀ ij : m × n, dStar ij = -g ij / c ij := fun ij ↦ by
    simp [dStar, adaFisherPrecondGrad_apply H S hlam, c, neg_div]
  let Q : (m × n → ℝ) → ℝ := fun u ↦ g ⬝ᵥ u + (1 / 2 : ℝ) * (u ⬝ᵥ (efficientFIM H S lam *ᵥ u))
  have hQ : ∀ u : m × n → ℝ,
      Q u = ∑ ij : m × n, (g ij * u ij + (1 / 2 : ℝ) * c ij * u ij ^ 2) := by
    intro u; simp only [Q, efficientFIM_eq_diagonal, dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ by dsimp [c]; ring
  have hDiff : ∀ u : m × n → ℝ,
      Q u - Q dStar = (1 / 2 : ℝ) * ∑ ij : m × n, c ij * (u ij - dStar ij) ^ 2 := by
    intro u; rw [hQ u, hQ dStar, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hne := (hc ij).ne'; rw [hdStar ij]; field_simp [hne]; ring
  have hStarLe : ∀ u : m × n → ℝ, Q dStar ≤ Q u := fun u ↦ by
    have hd := hDiff u
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ ij : m × n, c ij * (u ij - dStar ij) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hc ij).le (sq_nonneg _))
    linarith
  change IsMinOn Q Set.univ d ↔ d = dStar; rw [isMinOn_iff]; refine ⟨fun hMin ↦ ?_, ?_⟩
  · have hZeroSum : ∑ ij : m × n, c ij * (d ij - dStar ij) ^ 2 = 0 := by
      have := hDiff d; have := hStarLe d; have := hMin dStar (Set.mem_univ dStar); linarith
    have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ ↦
      mul_nonneg (hc ij).le (sq_nonneg (d ij - dStar ij))).mp hZeroSum
    ext ij
    have hSq := (mul_eq_zero.mp (hTermZero ij (Finset.mem_univ ij))).resolve_left (hc ij).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
  · rintro rfl u _; exact hStarLe u
end EfficientFIM

section BlockEfficientFIM
variable {L : ℕ} {m n : Fin L → Type*}
  [∀ i, Fintype (m i)] [∀ i, Nonempty (m i)] [∀ i, DecidableEq (m i)]
  [∀ i, Fintype (n i)] [∀ i, Nonempty (n i)] [∀ i, DecidableEq (n i)]

/-- Multi-layer block-diagonal assembly across all `L` network layers (`Chapter_3.tex`). -/
noncomputable def blockEfficientFIM (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) : Matrix (Σ i, m i × n i) (Σ i, m i × n i) ℝ :=
  Matrix.blockDiagonal' fun i ↦ efficientFIM (H i) (S i) lam
/-- Definitional unfolding of `blockEfficientFIM`. -/
theorem blockEfficientFIM_def (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) :
    blockEfficientFIM H S lam = Matrix.blockDiagonal' fun i ↦ efficientFIM (H i) (S i) lam := by
  rfl
/-- Diagonal-block evaluation of `blockEfficientFIM`. -/
@[simp] theorem blockEfficientFIM_apply_eq (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) (i : Fin L) (pq rs : m i × n i) :
    blockEfficientFIM H S lam ⟨i, pq⟩ ⟨i, rs⟩ = efficientFIM (H i) (S i) lam pq rs := by
  simp [blockEfficientFIM]
/-- Off-diagonal-block evaluation of `blockEfficientFIM`. -/
@[simp] theorem blockEfficientFIM_apply_ne (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) {i j : Fin L} (hij : i ≠ j)
    (pq : m i × n i) (rs : m j × n j) :
    blockEfficientFIM H S lam ⟨i, pq⟩ ⟨j, rs⟩ = 0 := by
  rw [blockEfficientFIM_def]
  exact Matrix.blockDiagonal'_apply_ne (m' := fun k ↦ m k × n k)
    (fun k ↦ efficientFIM (H k) (S k) lam) pq rs hij
/-- Global diagonal representation of `blockEfficientFIM`. -/
theorem blockEfficientFIM_eq_diagonal (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) (lam : ℝ) :
    blockEfficientFIM H S lam =
      Matrix.diagonal fun idx : Σ i, m i × n i ↦
        minMaxDiag (H idx.1) idx.2.1 idx.2.1 * minMaxDiag (S idx.1) idx.2.2 idx.2.2 + lam := by
  rw [blockEfficientFIM_def]
  have hFun : (fun i ↦ efficientFIM (H i) (S i) lam) = fun i ↦
      Matrix.diagonal fun pq : m i × n i ↦
        minMaxDiag (H i) pq.1 pq.1 * minMaxDiag (S i) pq.2 pq.2 + lam := by
    ext i pq rs; rw [efficientFIM_eq_diagonal]
  rw [hFun, Matrix.blockDiagonal'_diagonal]
/-- For `0 < lam`, `blockEfficientFIM H S lam` is strictly positive definite. -/
theorem posDef_blockEfficientFIM (H : ∀ i, Matrix (m i) (m i) ℝ)
    (S : ∀ i, Matrix (n i) (n i) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (blockEfficientFIM H S lam).PosDef := by
  rw [blockEfficientFIM_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact fun idx ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (minMaxDiag_diag_nonneg (H idx.1) idx.2.1)
      (minMaxDiag_diag_nonneg (S idx.1) idx.2.2)) hlam
end BlockEfficientFIM

/-- Relative inverse perturbation bound in `L²` operator norm (`Appendix_A.tex`, line 66):
for invertible `F`, approximation `F_hat` with `‖F_hat - F‖ ≤ ε`, and Tikhonov-regularized
`F_tilde = F_hat + lam • 1` satisfying `lam • 1 ≤ F_tilde` (`0 < lam`), `F_tilde` is invertible,
`‖F_tilde⁻¹‖ ≤ lam⁻¹`, and `‖F_tilde⁻¹ - F⁻¹‖ / ‖F⁻¹‖ ≤ lam⁻¹ * (ε + lam)`. -/
theorem relative_inv_perturbation_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F F_hat : Matrix ι ι ℝ} {ε lam : ℝ} (hF : IsUnit F) (hApprox : ‖F_hat - F‖ ≤ ε)
    (hlam : 0 < lam) (hLo : lam • (1 : Matrix ι ι ℝ) ≤ F_hat + lam • 1) :
    let F_tilde : Matrix ι ι ℝ := F_hat + lam • 1
    IsUnit F_tilde ∧ ‖F_tilde⁻¹‖ ≤ lam⁻¹ ∧
      ‖F_tilde⁻¹ - F⁻¹‖ / ‖F⁻¹‖ ≤ lam⁻¹ * (ε + lam) := by
  intro F_tilde
  have hUnitTilde : IsUnit F_tilde := Optimization.isUnit_of_smul_one_le hlam hLo
  have hR : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF)
  have hInvBound : ‖F_tilde⁻¹‖ ≤ lam⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) F_tilde⁻¹).opNorm_le_bound
      (by positivity) fun v ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h1 := Optimization.norm_sq_toEuclideanLin_inv_le hlam hLo v
    have h2 := Optimization.precondNormSq_inv_le_div_norm_sq hlam hLo v
    calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) F_tilde⁻¹) v‖ ^ 2
      = ‖Matrix.toEuclideanLin F_tilde⁻¹ v‖ ^ 2 := rfl
      _ ≤ (1 / lam) * ((1 / lam) * ‖v‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (lam⁻¹ * ‖v‖) ^ 2 := by ring
  have hFInvPos : 0 < ‖F⁻¹‖ := by
    let i₀ : ι := Classical.arbitrary ι
    have hOneGe : (1 : ℝ) ≤ ‖(1 : Matrix ι ι ℝ)‖ := by
      simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix ι ι ℝ) i₀ i₀
    have hProd : (1 : ℝ) ≤ ‖F‖ * ‖F⁻¹‖ := hOneGe.trans (hR ▸ Matrix.l2_opNorm_mul F F⁻¹)
    by_contra hNotPos; have := not_lt.mp hNotPos; nlinarith [norm_nonneg F, norm_nonneg F⁻¹]
  have hResolv : F_tilde⁻¹ - F⁻¹ = F_tilde⁻¹ * (F - F_tilde) * F⁻¹ := by
    have hL : F_tilde⁻¹ * F_tilde = 1 :=
      Matrix.nonsing_inv_mul F_tilde ((Matrix.isUnit_iff_isUnit_det F_tilde).mp hUnitTilde)
    calc F_tilde⁻¹ - F⁻¹
      = F_tilde⁻¹ * (F * F⁻¹) - (F_tilde⁻¹ * F_tilde) * F⁻¹ := by rw [hR, hL, mul_one, one_mul]
      _ = F_tilde⁻¹ * (F - F_tilde) * F⁻¹ := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hDiffBound : ‖F - F_tilde‖ ≤ ε + lam := by
    have hEq : F - F_tilde = -(F_hat - F) - lam • (1 : Matrix ι ι ℝ) := by simp [F_tilde]; abel
    rw [hEq]
    calc ‖-(F_hat - F) - lam • (1 : Matrix ι ι ℝ)‖
      ≤ ‖-(F_hat - F)‖ + ‖lam • (1 : Matrix ι ι ℝ)‖ := norm_sub_le _ _
      _ = ‖F_hat - F‖ + |lam| * ‖(1 : Matrix ι ι ℝ)‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ ε + lam * 1 := add_le_add hApprox (by
          rw [abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hlam.le)
      _ = ε + lam := by ring
  refine ⟨hUnitTilde, hInvBound, (div_le_iff₀ hFInvPos).mpr ?_⟩; rw [hResolv]
  calc ‖F_tilde⁻¹ * (F - F_tilde) * F⁻¹‖
    ≤ ‖F_tilde⁻¹ * (F - F_tilde)‖ * ‖F⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖F_tilde⁻¹‖ * ‖F - F_tilde‖) * ‖F⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (lam⁻¹ * (ε + lam)) * ‖F⁻¹‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul hInvBound hDiffBound (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = lam⁻¹ * (ε + lam) * ‖F⁻¹‖ := by ring

/-! ### Section 4: Algorithm 1 (`alg:adaFisher1`) & Distributed Multi-GPU Aggregation -/

/-- Hyperparameters `(α, γ, λ, β, κ)` of **AdaFisher** / **AdaFisherW** (`Chapter_4.tex`). -/
@[ext]
structure AdaFisherHyperparams where
  /-- Step size `α`. -/ lr : ℝ
  /-- Kronecker-factor EMA decay `γ`. -/ gamma : ℝ
  /-- Tikhonov damping `λ`. -/ lam : ℝ
  /-- First-moment decay `β`. -/ beta : ℝ
  /-- Decoupled weight decay `κ`. -/ weightDecay : ℝ

/-- Admissibility conditions on `AdaFisherHyperparams`. -/
def AdaFisherHyperparams.IsAdmissible (cfg : AdaFisherHyperparams) : Prop :=
  0 < cfg.lr ∧ 0 < cfg.gamma ∧ cfg.gamma ≤ 1 ∧ 0 < cfg.lam ∧
    0 ≤ cfg.beta ∧ cfg.beta < 1 ∧ 0 ≤ cfg.weightDecay
/-- Characterization of `AdaFisherHyperparams.IsAdmissible`. -/
@[simp] theorem AdaFisherHyperparams.isAdmissible_iff (cfg : AdaFisherHyperparams) :
    cfg.IsAdmissible ↔ 0 < cfg.lr ∧ 0 < cfg.gamma ∧ cfg.gamma ≤ 1 ∧ 0 < cfg.lam ∧
      0 ≤ cfg.beta ∧ cfg.beta < 1 ∧ 0 ≤ cfg.weightDecay := Iff.rfl
/-- Default hyperparameters `α = 0.001, γ = 0.8, λ = 0.001, β = 0.9, κ = 0` from Algorithm 1. -/
noncomputable def adaFisherDefaultHyperparams : AdaFisherHyperparams :=
  { lr := 1 / 1000, gamma := 4 / 5, lam := 1 / 1000, beta := 9 / 10, weightDecay := 0 }
/-- Definitional unfolding of `adaFisherDefaultHyperparams`. -/
theorem adaFisherDefaultHyperparams_def : adaFisherDefaultHyperparams =
    { lr := 1 / 1000, gamma := 4 / 5, lam := 1 / 1000, beta := 9 / 10, weightDecay := 0 } := by
  rfl
/-- `adaFisherDefaultHyperparams` satisfies `IsAdmissible`. -/
theorem adaFisherDefaultHyperparams_isAdmissible : adaFisherDefaultHyperparams.IsAdmissible := by
  simp [AdaFisherHyperparams.IsAdmissible, adaFisherDefaultHyperparams]; norm_num

/-- Per-layer optimizer state of Algorithm 1 (`Chapter_4.tex`, lines 53–71). -/
@[ext]
structure AdaFisherLayerState (m n : Type*) where
  /-- Iteration counter `t`. -/ step : ℕ
  /-- Layer parameters `θ^{(t)}`. -/ params : m × n → ℝ
  /-- Biased first moment `m^{(t)}`. -/ firstMoment : m × n → ℝ
  /-- Running EMA activation KF `H_{D_{i-1}}^{(t)}`. -/ actKF : Matrix m m ℝ
  /-- Running EMA gradient KF `S_{D_i}^{(t)}`. -/ gradKF : Matrix n n ℝ
  /-- Running diagonal FIM `F̃_{D_i}^{(t)}`. -/ fimDiag : Matrix (m × n) (m × n) ℝ
/-- Algorithm 1 line 53 state initialization (`t = 0, m = 0, actKF = 1, gradKF = 1`). -/
def AdaFisherLayerState.init {m n : Type*} [DecidableEq m] [DecidableEq n] (θ₀ : m × n → ℝ) :
    AdaFisherLayerState m n := ⟨0, θ₀, 0, 1, 1, 1⟩
/-- Definitional unfolding of `AdaFisherLayerState.init`. -/
theorem AdaFisherLayerState.init_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θ₀ : m × n → ℝ) : AdaFisherLayerState.init θ₀ = ⟨0, θ₀, 0, 1, 1, 1⟩ := by rfl
/-- Initial step counter is `0`. -/
@[simp] theorem AdaFisherLayerState.init_step {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θ₀ : m × n → ℝ) : (AdaFisherLayerState.init θ₀).step = 0 := by rfl
/-- Initial parameters equal `θ₀`. -/
@[simp] theorem AdaFisherLayerState.init_params {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θ₀ : m × n → ℝ) : (AdaFisherLayerState.init θ₀).params = θ₀ := by rfl
/-- Initial first moment is `0`. -/
@[simp] theorem AdaFisherLayerState.init_firstMoment {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θ₀ : m × n → ℝ) : (AdaFisherLayerState.init θ₀).firstMoment = 0 := by rfl

/-- Bias-corrected first moment `(1 / (1 - β^{t+1})) • m_next` (`Chapter_4.tex`, Table 4.1). -/
noncomputable def adaFisherFirstMomentHat {ι : Type*} (beta : ℝ) (t : ℕ) (m_next : ι → ℝ) :
    ι → ℝ := (1 / (1 - beta ^ (t + 1))) • m_next
/-- Definitional unfolding of `adaFisherFirstMomentHat`. -/
theorem adaFisherFirstMomentHat_def {ι : Type*} (beta : ℝ) (t : ℕ) (m_next : ι → ℝ) :
    adaFisherFirstMomentHat beta t m_next = (1 / (1 - beta ^ (t + 1))) • m_next := by rfl
/-- Entrywise evaluation of `adaFisherFirstMomentHat`. -/
@[simp] theorem adaFisherFirstMomentHat_apply {ι : Type*} (beta : ℝ) (t : ℕ) (m_next : ι → ℝ)
    (i : ι) : adaFisherFirstMomentHat beta t m_next i = m_next i / (1 - beta ^ (t + 1)) := by
  simp [adaFisherFirstMomentHat, div_eq_inv_mul]
/-- Exact agreement between `adaFisherFirstMomentHat` and `Optimization.adamFirstMomentHat`. -/
theorem adaFisherFirstMomentHat_eq_adamFirstMomentHat {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) :
    adaFisherFirstMomentHat cfg.beta1 st.step (Optimization.adamStep cfg st g).firstMoment =
      Optimization.adamFirstMomentHat cfg (Optimization.adamStep cfg st g) := by
  ext i; rw [adaFisherFirstMomentHat_apply, Optimization.adamFirstMomentHat_def,
    Optimization.adamStep_step]

/-- Raw first-moment exponential moving average rollout from `m₀ = 0`. -/
def firstMomentRollout {ι : Type*} (beta : ℝ) (g_seq : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => beta • firstMomentRollout beta g_seq t + (1 - beta) • g_seq t
/-- Unfolding of `firstMomentRollout` at step `0`. -/
@[simp] theorem firstMomentRollout_zero {ι : Type*} (beta : ℝ) (g_seq : ℕ → ι → ℝ) :
    firstMomentRollout beta g_seq 0 = 0 := by rfl
/-- Unfolding of `firstMomentRollout` at step `t + 1`. -/
@[simp] theorem firstMomentRollout_succ {ι : Type*} (beta : ℝ) (g_seq : ℕ → ι → ℝ) (t : ℕ) :
    firstMomentRollout beta g_seq (t + 1) =
      beta • firstMomentRollout beta g_seq t + (1 - beta) • g_seq t := by rfl
/-- Closed-form geometric sum `(1 - β) ∑_{k=0}^t β^{t-k} g_k` of `firstMomentRollout`. -/
theorem firstMomentRollout_eq_sum {ι : Type*} (beta : ℝ) (g_seq : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    firstMomentRollout beta g_seq (t + 1) i =
      (1 - beta) * ∑ k ∈ Finset.range (t + 1), beta ^ (t - k) * g_seq k i := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [firstMomentRollout_succ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, ih]
    have hShift : ∑ k ∈ Finset.range (n + 1), beta * (beta ^ (n - k) * g_seq k i) =
        ∑ k ∈ Finset.range (n + 1), beta ^ (n + 1 - k) * g_seq k i := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_range_succ (f := fun k ↦ beta ^ (n + 1 - k) * g_seq k i), Nat.sub_self,
      pow_zero, one_mul, ← hShift, ← Finset.mul_sum]; ring
/-- Table 4.1 (`Chapter_4.tex`, line 27) closed-form identity for `adaFisherFirstMomentHat`. -/
theorem adaFisherFirstMomentHat_rollout_eq_sum {ι : Type*} (beta : ℝ) (g_seq : ℕ → ι → ℝ) (t : ℕ)
    (i : ι) :
    adaFisherFirstMomentHat beta t (firstMomentRollout beta g_seq (t + 1)) i =
      ((1 - beta) * ∑ k ∈ Finset.range (t + 1), beta ^ (t - k) * g_seq k i) /
        (1 - beta ^ (t + 1)) := by
  rw [adaFisherFirstMomentHat_apply, firstMomentRollout_eq_sum]

section AdaFisherAlgorithm
variable {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]

/-- Single step of **AdaFisherW** with decoupled weight decay `κ = cfg.weightDecay`. -/
noncomputable def adaFisherWStep (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) : AdaFisherLayerState m n :=
  let H_ema := emaKF cfg.gamma H_new st.actKF; let S_ema := emaKF cfg.gamma S_new st.gradKF
  let F_tilde := efficientFIM H_ema S_ema cfg.lam
  let m_raw := cfg.beta • st.firstMoment + (1 - cfg.beta) • g
  let m_hat := adaFisherFirstMomentHat cfg.beta st.step m_raw
  { step := st.step + 1
    params := st.params - cfg.lr • (F_tilde⁻¹ *ᵥ m_hat + cfg.weightDecay • st.params)
    firstMoment := m_raw, actKF := H_ema, gradKF := S_ema, fimDiag := F_tilde }
/-- Definitional unfolding of `adaFisherWStep`. -/
theorem adaFisherWStep_def (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) :
    adaFisherWStep cfg st H_new S_new g =
      let H_ema := emaKF cfg.gamma H_new st.actKF; let S_ema := emaKF cfg.gamma S_new st.gradKF
      let F_tilde := efficientFIM H_ema S_ema cfg.lam
      let m_raw := cfg.beta • st.firstMoment + (1 - cfg.beta) • g
      let m_hat := adaFisherFirstMomentHat cfg.beta st.step m_raw
      { step := st.step + 1
        params := st.params - cfg.lr • (F_tilde⁻¹ *ᵥ m_hat + cfg.weightDecay • st.params)
        firstMoment := m_raw, actKF := H_ema, gradKF := S_ema, fimDiag := F_tilde } := by rfl
/-- Parameter update of `adaFisherWStep`. -/
@[simp] theorem adaFisherWStep_params (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) :
    (adaFisherWStep cfg st H_new S_new g).params =
      st.params - cfg.lr • ((efficientFIM (emaKF cfg.gamma H_new st.actKF)
        (emaKF cfg.gamma S_new st.gradKF) cfg.lam)⁻¹ *ᵥ
        adaFisherFirstMomentHat cfg.beta st.step
          (cfg.beta • st.firstMoment + (1 - cfg.beta) • g) +
        cfg.weightDecay • st.params) := by rfl
/-- Single step of **AdaFisher** (`weightDecay = 0`, Algorithm 1 line 67). -/
noncomputable def adaFisherStep (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) : AdaFisherLayerState m n :=
  adaFisherWStep { cfg with weightDecay := 0 } st H_new S_new g
/-- Definitional unfolding of `adaFisherStep`. -/
theorem adaFisherStep_def (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) :
    adaFisherStep cfg st H_new S_new g =
      adaFisherWStep { cfg with weightDecay := 0 } st H_new S_new g := by rfl
/-- Step-counter update of `adaFisherStep`. -/
@[simp] theorem adaFisherStep_step (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) :
    (adaFisherStep cfg st H_new S_new g).step = st.step + 1 := by rfl
/-- Parameter update of `adaFisherStep`. -/
@[simp] theorem adaFisherStep_params (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (g : m × n → ℝ) :
    (adaFisherStep cfg st H_new S_new g).params =
      st.params - cfg.lr • ((efficientFIM (emaKF cfg.gamma H_new st.actKF)
        (emaKF cfg.gamma S_new st.gradKF) cfg.lam)⁻¹ *ᵥ
        adaFisherFirstMomentHat cfg.beta st.step
          (cfg.beta • st.firstMoment + (1 - cfg.beta) • g)) := by simp [adaFisherStep]
/-- At `cfg.weightDecay = 0`, `adaFisherWStep` coincides with `adaFisherStep`. -/
theorem adaFisherWStep_weightDecay_zero (cfg : AdaFisherHyperparams) (hκ : cfg.weightDecay = 0)
    (st : AdaFisherLayerState m n) (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ)
    (g : m × n → ℝ) :
    adaFisherWStep cfg st H_new S_new g = adaFisherStep cfg st H_new S_new g := by
  cases cfg; subst hκ; rfl
/-- Stationary-point preservation at `g = 0`, `st.firstMoment = 0`, and `cfg.weightDecay = 0`. -/
theorem adaFisherWStep_params_of_zero (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (hm : st.firstMoment = 0)
    (hκ : cfg.weightDecay = 0) : (adaFisherWStep cfg st H_new S_new 0).params = st.params := by
  simp [adaFisherWStep_params, hm, hκ, adaFisherFirstMomentHat]
/-- Stationary-point preservation for `adaFisherStep` when `g = 0` and `st.firstMoment = 0`. -/
theorem adaFisherStep_params_of_zero (cfg : AdaFisherHyperparams) (st : AdaFisherLayerState m n)
    (H_new : Matrix m m ℝ) (S_new : Matrix n n ℝ) (hm : st.firstMoment = 0) :
    (adaFisherStep cfg st H_new S_new 0).params = st.params := by
  simp [adaFisherStep_params, hm, adaFisherFirstMomentHat]
/-- Coordinatewise step-size bound `|θ^{(t+1)}_{ij} - θ^{(t)}_{ij}| ≤ α * |m̂_{ij}| / λ`. -/
theorem abs_adaFisherStep_params_sub_le (cfg : AdaFisherHyperparams) (hlr : 0 ≤ cfg.lr)
    (hlam : 0 < cfg.lam) (st : AdaFisherLayerState m n) (H_new : Matrix m m ℝ)
    (S_new : Matrix n n ℝ) (g : m × n → ℝ) (ij : m × n) :
    let m_hat := adaFisherFirstMomentHat cfg.beta st.step
      (cfg.beta • st.firstMoment + (1 - cfg.beta) • g)
    |(adaFisherStep cfg st H_new S_new g).params ij - st.params ij| ≤
      cfg.lr * |m_hat ij| / cfg.lam := by
  intro m_hat
  let H_ema := emaKF cfg.gamma H_new st.actKF; let S_ema := emaKF cfg.gamma S_new st.gradKF
  let d_ij := minMaxDiag H_ema ij.1 ij.1 * minMaxDiag S_ema ij.2 ij.2 + cfg.lam
  have hCoord : (adaFisherStep cfg st H_new S_new g).params ij - st.params ij =
      -(cfg.lr * (m_hat ij / d_ij)) := by
    rw [adaFisherStep_params]
    change (st.params ij - cfg.lr * adaFisherPrecondGrad H_ema S_ema cfg.lam m_hat ij) -
      st.params ij = _
    rw [adaFisherPrecondGrad_apply H_ema S_ema hlam]; dsimp [d_ij]; ring
  have hDenGe : cfg.lam ≤ d_ij := by
    dsimp [d_ij]
    have := mul_nonneg (minMaxDiag_diag_nonneg H_ema ij.1) (minMaxDiag_diag_nonneg S_ema ij.2)
    linarith
  have hDenPos : 0 < d_ij := hlam.trans_le hDenGe
  rw [hCoord, abs_neg, abs_mul, abs_of_nonneg hlr, abs_div, abs_of_pos hDenPos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg hlr (abs_nonneg _)) hlam hDenGe
/-- Multi-step rollout of `adaFisherWStep` along KF streams `H_seq, S_seq` and gradient `grad`. -/
noncomputable def adaFisherRollout (cfg : AdaFisherHyperparams) (H_seq : ℕ → Matrix m m ℝ)
    (S_seq : ℕ → Matrix n n ℝ) (grad : ℕ → (m × n → ℝ) → (m × n → ℝ)) :
    ℕ → AdaFisherLayerState m n → AdaFisherLayerState m n
  | 0, st => st
  | k + 1, st =>
    let st' := adaFisherRollout cfg H_seq S_seq grad k st
    adaFisherWStep cfg st' (H_seq k) (S_seq k) (grad st'.step st'.params)
/-- Unfolding of `adaFisherRollout` at step `0`. -/
@[simp] theorem adaFisherRollout_zero (cfg : AdaFisherHyperparams) (H_seq : ℕ → Matrix m m ℝ)
    (S_seq : ℕ → Matrix n n ℝ) (grad : ℕ → (m × n → ℝ) → (m × n → ℝ))
    (st : AdaFisherLayerState m n) : adaFisherRollout cfg H_seq S_seq grad 0 st = st := by rfl
/-- Unfolding of `adaFisherRollout` at step `k + 1`. -/
@[simp] theorem adaFisherRollout_succ (cfg : AdaFisherHyperparams) (H_seq : ℕ → Matrix m m ℝ)
    (S_seq : ℕ → Matrix n n ℝ) (grad : ℕ → (m × n → ℝ) → (m × n → ℝ)) (k : ℕ)
    (st : AdaFisherLayerState m n) :
    adaFisherRollout cfg H_seq S_seq grad (k + 1) st =
      let st' := adaFisherRollout cfg H_seq S_seq grad k st
      adaFisherWStep cfg st' (H_seq k) (S_seq k) (grad st'.step st'.params) := by rfl
end AdaFisherAlgorithm

/-! ### Section 5: Distributed Multi-GPU Kronecker-Factor Aggregation (`eq:distributedkf`) -/

/-- `K`-GPU average `K⁻¹ • ∑_{k=1}^K M_k` of local Kronecker factors (`eq:distributedkf`). -/
noncomputable def distributedKFAvg {K : ℕ} {n : Type*}
    (M : Fin K → Matrix n n ℝ) : Matrix n n ℝ := (K : ℝ)⁻¹ • ∑ k : Fin K, M k
/-- Definitional unfolding of `distributedKFAvg`. -/
theorem distributedKFAvg_def {K : ℕ} {n : Type*} (M : Fin K → Matrix n n ℝ) :
    distributedKFAvg M = (K : ℝ)⁻¹ • ∑ k : Fin K, M k := by rfl
/-- Entrywise evaluation of `distributedKFAvg`. -/
@[simp] theorem distributedKFAvg_apply {K : ℕ} {n : Type*} (M : Fin K → Matrix n n ℝ) (i j : n) :
    distributedKFAvg M i j = (K : ℝ)⁻¹ * ∑ k : Fin K, M k i j := by
  simp [distributedKFAvg, Matrix.sum_apply]
/-- `distributedKFAvg` preserves matrix symmetry. -/
theorem isSymm_distributedKFAvg {K : ℕ} {n : Type*} {M : Fin K → Matrix n n ℝ}
    (hM : ∀ k : Fin K, (M k).IsSymm) : (distributedKFAvg M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, distributedKFAvg_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ hM k |>.apply i j
/-- `distributedKFAvg` preserves positive semidefiniteness. -/
theorem posSemidef_distributedKFAvg {K : ℕ} {n : Type*} {M : Fin K → Matrix n n ℝ}
    (hM : ∀ k : Fin K, (M k).PosSemidef) : (distributedKFAvg M).PosSemidef := by
  rw [distributedKFAvg_def]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hM k).smul (by positivity)
/-- Unbiasedness of `K`-GPU Kronecker-factor averaging (`Chapter_4.tex`, line 80). -/
theorem distributedKFAvg_unbiased {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} [NeZero K] (M_rv : Fin K → Ω → Matrix n n ℝ) (M_true : Matrix n n ℝ)
    (hInt : ∀ (k : Fin K) (i j : n), Integrable (fun ω ↦ M_rv k ω i j) μ)
    (hUnbiased : ∀ (k : Fin K) (i j : n), ∫ ω, M_rv k ω i j ∂μ = M_true i j) :
    (∀ i j : n, Integrable (fun ω ↦ distributedKFAvg (fun k ↦ M_rv k ω) i j) μ) ∧
      ∀ i j : n, ∫ ω, distributedKFAvg (fun k ↦ M_rv k ω) i j ∂μ = M_true i j := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp_rw [distributedKFAvg_apply]
    exact (integrable_finsetSum _ fun k _ ↦ hInt k i j).const_mul _
  · simp_rw [distributedKFAvg_apply]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hInt k i j]
    simp_rw [hUnbiased]; simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK]
/-- `1 / K` entrywise variance reduction of `distributedKFAvg` across `K` pairwise independent
GPUs with local entrywise variance bounded by `σ ^ 2`. -/
theorem distributedKFAvg_variance_le {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} [NeZero K] (M_rv : Fin K → Ω → Matrix n n ℝ)
    (i j : n) {σ : ℝ} (hMem : ∀ k : Fin K, MemLp (fun ω ↦ M_rv k ω i j) 2 μ)
    (hIndep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      IndepFun (fun ω ↦ M_rv k₁ ω i j) (fun ω ↦ M_rv k₂ ω i j) μ)
    (hVar : ∀ k : Fin K, Var[fun ω ↦ M_rv k ω i j; μ] ≤ σ ^ 2) :
    Var[fun ω ↦ distributedKFAvg (fun k ↦ M_rv k ω) i j; μ] ≤ σ ^ 2 / (K : ℝ) := by
  have hKPos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hFun : (fun ω ↦ distributedKFAvg (fun k ↦ M_rv k ω) i j) =
      fun ω ↦ (K : ℝ)⁻¹ * (∑ k : Fin K, fun ω' ↦ M_rv k ω' i j) ω := by
    ext ω; simp [distributedKFAvg_apply]
  rw [hFun, variance_const_mul, variance_sum hMem]
  have hDiag : ∀ k₁ : Fin K,
      ∑ k₂ : Fin K, cov[fun ω ↦ M_rv k₁ ω i j, fun ω ↦ M_rv k₂ ω i j; μ] =
        Var[fun ω ↦ M_rv k₁ ω i j; μ] := by
    intro k₁; rw [Finset.sum_eq_single k₁]
    · exact covariance_self (hMem k₁).aemeasurable
    · intro k₂ _ hne; exact (hIndep k₁ k₂ hne.symm).covariance_eq_zero (hMem k₁) (hMem k₂)
    · intro hk; exact (hk (Finset.mem_univ k₁)).elim
  simp_rw [hDiag]
  have hSumLe : ∑ k₁ : Fin K, Var[fun ω ↦ M_rv k₁ ω i j; μ] ≤ (K : ℝ) * σ ^ 2 :=
    (Finset.sum_le_sum fun k₁ _ ↦ hVar k₁).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  calc ((K : ℝ)⁻¹) ^ 2 * ∑ k₁ : Fin K, Var[fun ω ↦ M_rv k₁ ω i j; μ]
    ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hSumLe (sq_nonneg _)
    _ = σ ^ 2 / (K : ℝ) := by field_simp [hKPos.ne']

section DistributedFIM
variable {K : ℕ} {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
  [Fintype n] [Nonempty n] [DecidableEq n]

/-- Aggregated multi-GPU Efficient FIM `F̃_{D_i}^{SUM}` (`Chapter_4.tex`, line 82). -/
noncomputable def distributedEfficientFIM (H_gpus : Fin K → Matrix m m ℝ)
    (S_gpus : Fin K → Matrix n n ℝ) (lam : ℝ) : Matrix (m × n) (m × n) ℝ :=
  efficientFIM (distributedKFAvg H_gpus) (distributedKFAvg S_gpus) lam
/-- Definitional unfolding of `distributedEfficientFIM`. -/
theorem distributedEfficientFIM_def (H_gpus : Fin K → Matrix m m ℝ)
    (S_gpus : Fin K → Matrix n n ℝ) (lam : ℝ) :
    distributedEfficientFIM H_gpus S_gpus lam =
      efficientFIM (distributedKFAvg H_gpus) (distributedKFAvg S_gpus) lam := by rfl
/-- Entrywise evaluation of `distributedEfficientFIM`. -/
@[simp] theorem distributedEfficientFIM_apply (H_gpus : Fin K → Matrix m m ℝ)
    (S_gpus : Fin K → Matrix n n ℝ) (lam : ℝ) (ij kl : m × n) :
    distributedEfficientFIM H_gpus S_gpus lam ij kl =
      if ij = kl then
        minMaxDiag (distributedKFAvg H_gpus) ij.1 ij.1 *
            minMaxDiag (distributedKFAvg S_gpus) ij.2 ij.2 + lam
      else 0 :=
  efficientFIM_apply _ _ lam ij kl
/-- For `0 < lam`, `distributedEfficientFIM` is strictly positive definite and satisfies the
Loewner sandwich `lam • 1 ≤ distributedEfficientFIM ≤ (1 + lam) • 1`. -/
theorem posDef_and_loewner_distributedEfficientFIM (H_gpus : Fin K → Matrix m m ℝ)
    (S_gpus : Fin K → Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (distributedEfficientFIM H_gpus S_gpus lam).PosDef ∧
      lam • (1 : Matrix (m × n) (m × n) ℝ) ≤ distributedEfficientFIM H_gpus S_gpus lam ∧
      distributedEfficientFIM H_gpus S_gpus lam ≤ (1 + lam) • (1 : Matrix (m × n) (m × n) ℝ) :=
  ⟨posDef_efficientFIM _ _ hlam, smul_one_le_efficientFIM _ _ lam,
    efficientFIM_le_one_add_smul_one _ _ lam⟩
end DistributedFIM

end Papers.arxiv_2504_20096
