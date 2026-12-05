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

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianNormMoments
public import Papers.arxiv_2502_00150.SubsetSelection

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GordonEscape
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Randomized Adjoint-Free OED (RAF-OED) and Singular-Value Concentration

This module formalizes the randomized subset selection method (RAF-OED) from Section 5
(`5subset.tex`, lines 79–103) of Alexanderian, Díaz, Rao, and Saibaba (`arXiv:2502.00150`):

- **Sketched matrix `Y = Ω A`, reshaping, and adjoint-free transpose** (`5subset.tex:79-93`):
  `rafSketch`, `rafSketchReshaped`, the adjoint-free formula
  `Yᵀ = Γ_R^{-1/2} H L⁻¹ Γ_{\mathrm{mod}}^{1/2} Ωᵀ` (`rafSketchProd_transpose_eq` and
  `rafSketch_transpose_eq`), and column selection commutativity `Y (I ⊗ S) = Ω C`.
- **Deterministic singular-value sandwich** (`5subset.tex:98`): for `C = U_C Σ_C V_Cᵀ` and any
  sketch matrix `Ω`,
  `σ_min(Ω U_C) σ_j(C) ≤ σ_j(Ω C) ≤ σ_j(C) ‖Ω U_C‖_2`, together with
  `σ_j(C) / ‖(Ω U_C)⁺‖_2 ≤ σ_j(Ω C)` when `Ω U_C` has full column rank (`1 ≤ K`).
- **Orthogonal invariance and Vershynin §7.3 concentration** (`5subset.tex:99-103`):
  right-orthogonal pushforward `(scaledGaussianMatrix D N σ).map (· * R) =
  scaledGaussianMatrix D K σ`, an elementary Gamma-ratio proof of `√D - √K ≤ a_D - a_K`
  (`1 ≤ K ≤ D`), two-sided extreme singular-value concentration for `stdGaussianMatrix D K` via
  Gordon's Escape Through a Mesh and Gaussian Lipschitz concentration, and the `(ε, δ)`
  oversampling guarantee `D ≥ ε⁻² (√K + √(2 ln(2/δ)))²` yielding
  `(1 - ε) σ_j(C) ≤ σ_j(Ytilde) ≤ (1 + ε) σ_j(C)` with probability at least `1 - δ`.

## Source correspondence

- `5subset.tex`:
  - Lines 79–85: `LinearGaussianAssimilation.rafSketch`,
    `LinearGaussianAssimilation.rafSketchBlock`, `LinearGaussianAssimilation.rafSketchReshaped`.
  - Lines 90–93: `LinearGaussianAssimilation.rafSketchProd_transpose_eq`,
    `LinearGaussianAssimilation.rafSketch_transpose_eq`.
  - Lines 96–98: `LinearGaussianAssimilation.selectedPrecondCols`,
    `LinearGaussianAssimilation.sketchedSelectedCols`,
    `LinearGaussianAssimilation.sketchedSelectedCols_eq_mul_selectedPrecondCols`,
    `singularValue_mul_le_singularValue_mul_spectralNorm`,
    `minSingularValue_mul_singularValue_le_mul`,
    `singularValue_div_spectralNorm_pinv_le_mul`,
    `LinearGaussianAssimilation.selectedPrecondCols_singularValue_sandwich`.
  - Lines 99–103: `measurePreserving_mul_right_scaledGaussianMatrix`,
    `map_mul_right_scaledGaussianMatrix`, `measureReal_stdGaussianMatrix_extreme_singularValues`,
    `measureReal_scaledGaussianMatrix_mul_singularValues`,
    `measureReal_scaledGaussianMatrix_mul_singularValue_sandwich_eps`,
    `LinearGaussianAssimilation.rafOed_singularValues_concentration`.

## Formalization Notes

In `5subset.tex` line 79, the sketch dimension is printed as `D × N_n` instead of `D × N_d`
(`N_d = (n_T + 1) d_S`), line 84 prints `D n_T × n_s` instead of `D (n_T + 1) × n_s`, lines
96–97 write `S ⊗ I` for `I_{n_T+1} ⊗ S`, and lines 100 and 102 print `\sigma_j(C) / (1 - \dots)`
instead of `(1 - \dots) \sigma_j(C)` (proved empty in `NumericalModels.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2502_00150

/-! ### 1. RAF-OED Sketch Matrix, Reshaping, and Adjoint-Free Transpose Formula -/

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- Randomized sketch `Y = Ω A ∈ ℝ^{D × N_m}` (`\label{eq:Rand_sensor_selection}`,
`5subset.tex:79-82`) of the flattened preconditioned observation matrix `A`. -/
def rafSketch {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) :
    Matrix (Fin D) (Fin ((nT + 1) * ns)) ℝ :=
  Ω * M.precondObsMatrixFin

theorem rafSketch_def {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) :
    M.rafSketch Ω = Ω * M.precondObsMatrixFin := by rfl

@[simp]
theorem rafSketch_apply {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ)
    (i : Fin D) (j : Fin ((nT + 1) * ns)) :
    M.rafSketch Ω i j = ∑ r : Fin ((nT + 1) * dS), Ω i r * M.precondObsMatrixFin r j := by
  rfl

/-- Snapshot block `Y_\ell ∈ ℝ^{D × n_s}` (`0 ≤ \ell ≤ n_T`) of the sketched matrix `Y = Ω A`. -/
def rafSketchBlock {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) (l : Fin (nT + 1)) :
    Matrix (Fin D) (Fin ns) ℝ :=
  fun i s ↦ M.rafSketch Ω i (finProdFinEquiv (l, s))

theorem rafSketchBlock_def {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ)
    (l : Fin (nT + 1)) :
    M.rafSketchBlock Ω l = fun i s ↦ M.rafSketch Ω i (finProdFinEquiv (l, s)) := by rfl

/-- Reshaped sketch matrix `Y_R ∈ ℝ^{(n_T + 1) D × n_s}` stacking the snapshot blocks `Y_\ell`
(`5subset.tex:84`). -/
def rafSketchReshaped {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) :
    Matrix (Fin (nT + 1) × Fin D) (Fin ns) ℝ :=
  fun li s ↦ M.rafSketchBlock Ω li.1 li.2 s

theorem rafSketchReshaped_def {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) :
    M.rafSketchReshaped Ω = fun li s ↦ M.rafSketchBlock Ω li.1 li.2 s := by rfl

/-- Block-wise equality `Y_\ell = Ω_{\mathrm{prod}} * A_\ell`. -/
theorem rafSketchBlock_eq_mul_snapshotObsBlock {D : ℕ}
    (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) (l : Fin (nT + 1)) :
    M.rafSketchBlock Ω l = Ω.submatrix id finProdFinEquiv * M.snapshotObsBlock l := by
  ext i s
  simp only [rafSketchBlock, rafSketch_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    snapshotObsBlock_apply, precondObsMatrixFin_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin (nT + 1) × Fin dS ≃ Fin ((nT + 1) * dS))
    (fun r ↦ Ω i r * M.precondObsMatrix (finProdFinEquiv.symm r) (l, s))]
  simp

/-- **Adjoint-free transpose identity (`5subset.tex:91`, product-indexed)**:
`(Ω A)ᵀ = \Gamma_R^{-1/2} H L⁻¹ \Gamma_{\mathrm{mod}}^{1/2} Ωᵀ`. -/
theorem rafSketchProd_transpose_eq {D : ℕ} (Ω : Matrix (Fin D) (Fin (nT + 1) × Fin dS) ℝ) :
    (Ω * M.precondObsMatrix)ᵀ =
      M.posDef_measCov.invSqrt * M.obsOp * M.trajectoryPropagatorOp *
        CFC.sqrt M.modCov * Ωᵀ := by
  have hsqrt_symm : (CFC.sqrt M.modCov)ᵀ = CFC.sqrt M.modCov := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M.modCov)).isHermitian.eq
  calc (Ω * M.precondObsMatrix)ᵀ
      = M.precondObsMatrixᵀ * Ωᵀ := Matrix.transpose_mul _ _
    _ = M.posDef_measCov.invSqrt * M.obsOp * M.trajectoryPropagatorOp *
          CFC.sqrt M.modCov * Ωᵀ := by
        simp only [precondObsMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          M.posDef_measCov.isSymm_invSqrt.eq, hsqrt_symm, Matrix.mul_assoc]

/-- **Adjoint-free transpose identity (`5subset.tex:91`, flattened `Fin`-indexed)** for
`Y = M.rafSketch Ω`. -/
theorem rafSketch_transpose_eq {D : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) :
    (M.rafSketch Ω)ᵀ =
      (M.posDef_measCov.invSqrt * M.obsOp * M.trajectoryPropagatorOp * CFC.sqrt M.modCov *
        (Ω.submatrix id finProdFinEquiv)ᵀ).submatrix finProdFinEquiv.symm id := by
  have hprod :
      M.rafSketch Ω = (Ω.submatrix id finProdFinEquiv * M.precondObsMatrix).submatrix
        id finProdFinEquiv.symm := by
    ext i j
    simp only [rafSketch_apply, precondObsMatrixFin_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, id_eq]
    exact (Equiv.sum_comp (finProdFinEquiv : Fin (nT + 1) × Fin dS ≃ Fin ((nT + 1) * dS))
      (fun r ↦ Ω i r *
        M.precondObsMatrix (finProdFinEquiv.symm r) (finProdFinEquiv.symm j))).symm.trans (by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp)
  rw [hprod]
  change (Ω.submatrix id finProdFinEquiv * M.precondObsMatrix)ᵀ.submatrix
      finProdFinEquiv.symm id = _
  rw [M.rafSketchProd_transpose_eq]

/-- Selected columns `C := A (I_{n_T+1} ⊗ S) ∈ ℝ^{N_d × (n_T + 1) k}` (`5subset.tex:96`). -/
def selectedPrecondCols {k : ℕ} (S : SensorSelection ns k) :
    Matrix (Fin ((nT + 1) * dS)) (Fin ((nT + 1) * k)) ℝ :=
  M.precondObsMatrixFin * (S.spatioTemporalMatrix nT).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem selectedPrecondCols_def {k : ℕ} (S : SensorSelection ns k) :
    M.selectedPrecondCols S =
      M.precondObsMatrixFin * (S.spatioTemporalMatrix nT).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Sketched selected columns `\widetilde{Y} := Y (I_{n_T+1} ⊗ S) ∈ ℝ^{D × (n_T + 1) k}`
(`5subset.tex:97`). -/
def sketchedSelectedCols {D k : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ)
    (S : SensorSelection ns k) : Matrix (Fin D) (Fin ((nT + 1) * k)) ℝ :=
  M.rafSketch Ω * (S.spatioTemporalMatrix nT).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem sketchedSelectedCols_def {D k : ℕ} (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ)
    (S : SensorSelection ns k) :
    M.sketchedSelectedCols Ω S =
      M.rafSketch Ω * (S.spatioTemporalMatrix nT).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Identity `\widetilde{Y} = Y (I ⊗ S) = Ω A (I ⊗ S) = Ω C` (`5subset.tex:97`). -/
theorem sketchedSelectedCols_eq_mul_selectedPrecondCols {D k : ℕ}
    (Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ) (S : SensorSelection ns k) :
    M.sketchedSelectedCols Ω S = Ω * M.selectedPrecondCols S := by
  rw [sketchedSelectedCols_def, rafSketch_def, selectedPrecondCols_def, Matrix.mul_assoc]

end LinearGaussianAssimilation

/-! ### 2. Deterministic Singular-Value Sketching Sandwich (`5subset.tex:98`) -/

section SubspaceSketchBounds

private lemma isCompactSVD_left_project {N K : ℕ} {C : Matrix (Fin N) (Fin K) ℝ}
    {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C) :
    E.U * (E.Uᵀ * C) = C := by
  rcases hE with ⟨hU, _, _, hC⟩
  have hU1 : E.Uᵀ * E.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  calc E.U * (E.Uᵀ * C)
      = E.U * (E.Uᵀ * (E.U * Matrix.diagonal E.s * E.Vᵀ)) := by
        rw [hC, Matrix.CompactSVD.eval_def]
    _ = E.U * ((E.Uᵀ * E.U) * Matrix.diagonal E.s * E.Vᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = C := by
        rw [hU1, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.CompactSVD.eval_def, ← hC]

private lemma singularValue_transpose_left_mul_eq {N K : ℕ} {C : Matrix (Fin N) (Fin K) ℝ}
    {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C) (j : ℕ) :
    (E.Uᵀ * C).singularValue j = C.singularValue j := by
  have hU : E.U.IsOrthonormalCols := hE.1
  have hcomp1 : (E.Uᵀ * C).toEuclideanLin = E.Uᵀ.toEuclideanLin ∘ₗ C.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hcomp2 : C.toEuclideanLin = E.U.toEuclideanLin ∘ₗ (E.Uᵀ * C).toEuclideanLin := by
    have hmul : C = E.U * (E.Uᵀ * C) := (isCompactSVD_left_project hE).symm
    conv_lhs => rw [hmul]
    ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hle1 : (E.Uᵀ * C).singularValue j ≤ C.singularValue j := by
    rw [Matrix.singularValue_def, Matrix.singularValue_def, hcomp1]
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin N), ‖E.Uᵀ.toEuclideanLin y‖ ≤ 1 * ‖y‖ := fun y ↦ by
      refine (Matrix.norm_toEuclideanLin_le_spectralNorm E.Uᵀ y).trans ?_
      rw [Matrix.spectralNorm_transpose, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg y) hU.spectralNorm_le_one
    simpa only [one_mul] using
      LinearMap.singularValues_comp_le E.Uᵀ.toEuclideanLin C.toEuclideanLin hnorm j
  have hle2 : C.singularValue j ≤ (E.Uᵀ * C).singularValue j := by
    rw [Matrix.singularValue_def, Matrix.singularValue_def, hcomp2]
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin K), ‖E.U.toEuclideanLin y‖ ≤ 1 * ‖y‖ := fun y ↦ by
      refine (Matrix.norm_toEuclideanLin_le_spectralNorm E.U y).trans ?_
      rw [one_mul]
      exact mul_le_of_le_one_left (norm_nonneg y) hU.spectralNorm_le_one
    simpa only [one_mul] using
      LinearMap.singularValues_comp_le E.U.toEuclideanLin (E.Uᵀ * C).toEuclideanLin hnorm j
  exact le_antisymm hle1 hle2

/-- Deterministic upper singular-value sketching inequality (`5subset.tex:98`):
`\sigma_j(\Omega C) \le \sigma_j(C) \|\Omega U_C\|_2` for every `j`. -/
theorem singularValue_mul_le_singularValue_mul_spectralNorm {D N K : ℕ}
    (Ω : Matrix (Fin D) (Fin N) ℝ) {C : Matrix (Fin N) (Fin K) ℝ}
    {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C) (j : ℕ) :
    (Ω * C).singularValue j ≤ C.singularValue j * Matrix.spectralNorm (Ω * E.U) := by
  have hfact : Ω * C = (Ω * E.U) * (E.Uᵀ * C) := by
    conv_lhs => rw [← isCompactSVD_left_project hE, ← Matrix.mul_assoc]
  have hcomp : (Ω * C).toEuclideanLin =
      (Ω * E.U).toEuclideanLin ∘ₗ (E.Uᵀ * C).toEuclideanLin := by
    rw [hfact]
    ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [Matrix.singularValue_def, hcomp]
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin K),
      ‖(Ω * E.U).toEuclideanLin y‖ ≤ Matrix.spectralNorm (Ω * E.U) * ‖y‖ :=
    fun y ↦ Matrix.norm_toEuclideanLin_le_spectralNorm (Ω * E.U) y
  have hle := LinearMap.singularValues_comp_le (Ω * E.U).toEuclideanLin
    (E.Uᵀ * C).toEuclideanLin hnorm j
  rw [← Matrix.singularValue_def, singularValue_transpose_left_mul_eq hE j] at hle
  rwa [mul_comm] at hle

/-- Deterministic lower singular-value sketching inequality via minimum singular value:
`\sigma_{\min}(\Omega U_C) \sigma_j(C) \le \sigma_j(\Omega C)` for every `j`. -/
theorem minSingularValue_mul_singularValue_le_mul {D N K : ℕ}
    (Ω : Matrix (Fin D) (Fin N) ℝ) {C : Matrix (Fin N) (Fin K) ℝ}
    {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C) (j : ℕ) :
    (Ω * E.U).minSingularValue * C.singularValue j ≤ (Ω * C).singularValue j := by
  by_cases hpos : 0 < (Ω * E.U).minSingularValue
  · have hfact : Ω * C = (Ω * E.U) * (E.Uᵀ * C) := by
      conv_lhs => rw [← isCompactSVD_left_project hE, ← Matrix.mul_assoc]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin K),
        ‖(E.Uᵀ * C).toEuclideanLin x‖ ≤
          ((Ω * E.U).minSingularValue)⁻¹ * ‖(Ω * C).toEuclideanLin x‖ := by
      intro x
      have hmin := (Ω * E.U).minSingularValue_mul_norm_le ((E.Uᵀ * C).toEuclideanLin x)
      have hcomp : (Ω * E.U).toEuclideanLin ((E.Uᵀ * C).toEuclideanLin x) =
          (Ω * C).toEuclideanLin x := by
        rw [hfact]
        ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp] at hmin
      exact (le_inv_mul_iff₀ hpos).mpr hmin
    have hle := LinearMap.singularValues_le_mul_of_norm_apply_le hnorm j
    rw [← Matrix.singularValue_def, ← Matrix.singularValue_def,
      singularValue_transpose_left_mul_eq hE j] at hle
    calc (Ω * E.U).minSingularValue * C.singularValue j
        ≤ (Ω * E.U).minSingularValue *
            (((Ω * E.U).minSingularValue)⁻¹ * (Ω * C).singularValue j) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = (Ω * C).singularValue j := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · have hzero : (Ω * E.U).minSingularValue = 0 :=
      le_antisymm (not_lt.mp hpos) (Ω * E.U).minSingularValue_nonneg
    rw [hzero, zero_mul]
    exact Matrix.singularValue_nonneg (Ω * C) j

/-- Deterministic lower singular-value sketching inequality via pseudoinverse norm
(`5subset.tex:98`): when `1 ≤ K` and `\Omega U_C` has full column rank,
`0 < \|(\Omega U_C)^+\|_2` and `\sigma_j(C) / \|(\Omega U_C)^+\|_2 \le \sigma_j(\Omega C)`. -/
theorem singularValue_div_spectralNorm_pinv_le_mul {D N K : ℕ} (hK : 1 ≤ K)
    (Ω : Matrix (Fin D) (Fin N) ℝ) {C : Matrix (Fin N) (Fin K) ℝ}
    {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C)
    (hinj : Function.Injective (Ω * E.U).mulVec) (j : ℕ) :
    0 < Matrix.spectralNorm (Ω * E.U).pinv ∧
      C.singularValue j / Matrix.spectralNorm (Ω * E.U).pinv ≤ (Ω * C).singularValue j := by
  have hpinv : (Ω * E.U).pinv * (Ω * E.U) = 1 :=
    Matrix.pinv_mul_self_eq_one_of_mulVec_injective hinj
  have hpos_norm : 0 < Matrix.spectralNorm (Ω * E.U).pinv := by
    by_contra hle
    have h0 : Matrix.spectralNorm (Ω * E.U).pinv = 0 :=
      le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg _)
    have hp0 : (Ω * E.U).pinv = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp h0
    rw [hp0, Matrix.zero_mul] at hpinv
    have hentry := congr_fun (congr_fun hpinv ⟨0, hK⟩) ⟨0, hK⟩
    norm_num at hentry
  have hfact : Ω * C = (Ω * E.U) * (E.Uᵀ * C) := by
    conv_lhs => rw [← isCompactSVD_left_project hE, ← Matrix.mul_assoc]
  have hprod : (Ω * E.U).pinv * (Ω * C) = E.Uᵀ * C := by
    rw [hfact, ← Matrix.mul_assoc, hpinv, Matrix.one_mul]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin K),
      ‖(E.Uᵀ * C).toEuclideanLin x‖ ≤
        Matrix.spectralNorm (Ω * E.U).pinv * ‖(Ω * C).toEuclideanLin x‖ := by
    intro x
    set y := (E.Uᵀ * C).toEuclideanLin x
    have hy : (Ω * E.U).pinv.toEuclideanLin ((Ω * C).toEuclideanLin x) = y := by
      ext i
      simp [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hprod]
    calc ‖y‖ = ‖(Ω * E.U).pinv.toEuclideanLin ((Ω * C).toEuclideanLin x)‖ := by rw [hy]
      _ ≤ Matrix.spectralNorm (Ω * E.U).pinv * ‖(Ω * C).toEuclideanLin x‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
  have hle := LinearMap.singularValues_le_mul_of_norm_apply_le hnorm j
  rw [← Matrix.singularValue_def, ← Matrix.singularValue_def,
    singularValue_transpose_left_mul_eq hE j] at hle
  exact ⟨hpos_norm, (div_le_iff₀ hpos_norm).mpr (by rwa [mul_comm])⟩

end SubspaceSketchBounds

/-! ### 3. Orthogonal Invariance and Vershynin §7.3 Gaussian Matrix Bounds -/

section GaussianRandomMatrixConcentration

/-- **Right isometric / orthogonal invariance for scaled Gaussian matrices**:
if `Rᵀ * R = 1`, then `Ω ↦ Ω * R` pushes `scaledGaussianMatrix D N σ` forward to
`scaledGaussianMatrix D K σ`. -/
theorem measurePreserving_mul_right_scaledGaussianMatrix {D N K : ℕ} (σ : ℝ)
    {R : Matrix (Fin N) (Fin K) ℝ} (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ Ω * R)
      (scaledGaussianMatrix D N σ) (scaledGaussianMatrix D K σ) := by
  have hm1 : Measurable (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ Ω * R) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hm2 : Measurable (fun G : Matrix (Fin D) (Fin N) ℝ ↦ σ • G) :=
    (continuous_const_smul σ).measurable
  have hm3 : Measurable (fun G : Matrix (Fin D) (Fin K) ℝ ↦ σ • G) :=
    (continuous_const_smul σ).measurable
  have hm4 : Measurable (fun G : Matrix (Fin D) (Fin N) ℝ ↦ G * R) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hm1, ?_⟩
  have hmp_std := measurePreserving_mul_right_stdGaussianMatrix (m := D) hR
  have hcomm :
      (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ Ω * R) ∘ (fun G ↦ σ • G) =
        (fun G : Matrix (Fin D) (Fin K) ℝ ↦ σ • G) ∘ (fun G ↦ G * R) := by
    funext G
    simp [Matrix.smul_mul]
  rw [scaledGaussianMatrix_def, scaledGaussianMatrix_def,
    Measure.map_map hm1 hm2, hcomm, ← Measure.map_map hm3 hm4, hmp_std.map_eq]

/-- Pushforward law of `Ω * R` under `scaledGaussianMatrix D N σ` (`5subset.tex:99`). -/
theorem map_mul_right_scaledGaussianMatrix {D N K : ℕ} (σ : ℝ)
    {R : Matrix (Fin N) (Fin K) ℝ} (hR : Rᵀ * R = 1) :
    (scaledGaussianMatrix D N σ).map (fun Ω ↦ Ω * R) = scaledGaussianMatrix D K σ :=
  (measurePreserving_mul_right_scaledGaussianMatrix σ hR).map_eq

/-- Rescaling by `√D` sends `Ω * R` under `scaledGaussianMatrix D N (√D)⁻¹` (`D ≥ 1`) to a
standard Gaussian `D × K` matrix `stdGaussianMatrix D K` (`5subset.tex:99`). -/
theorem measurePreserving_sqrt_mul_right_scaledGaussianMatrix {D N K : ℕ} (hD : 1 ≤ D)
    {R : Matrix (Fin N) (Fin K) ℝ} (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ √(D : ℝ) • (Ω * R))
      (scaledGaussianMatrix D N (√(D : ℝ))⁻¹) (stdGaussianMatrix D K) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt : √(D : ℝ) * (√(D : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hDpos).ne'
  have hmp1 := measurePreserving_mul_right_scaledGaussianMatrix (D := D) (√(D : ℝ))⁻¹ hR
  have hmp2 : MeasurePreserving (fun G : Matrix (Fin D) (Fin K) ℝ ↦ √(D : ℝ) • G)
      (scaledGaussianMatrix D K (√(D : ℝ))⁻¹) (stdGaussianMatrix D K) := by
    refine ⟨(continuous_const_smul _).measurable, ?_⟩
    rw [scaledGaussianMatrix_def,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    have hfun :
        ((fun G : Matrix (Fin D) (Fin K) ℝ ↦ √(D : ℝ) • G) ∘ fun G ↦ (√(D : ℝ))⁻¹ • G) = id := by
      funext G
      simp [smul_smul, hsqrt]
    rw [hfun, Measure.map_id]
  exact hmp2.comp hmp1

private def gaussNormMean (m : ℕ) : ℝ :=
  ∫ g : EuclideanSpace ℝ (Fin m), ‖g‖ ∂stdGaussian _

private lemma gaussNormMean_eq_gamma {m : ℕ} (hm : 1 ≤ m) :
    gaussNormMean m = √2 * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  rw [gaussNormMean, integral_norm_stdGaussian_eq_integral_chiMeasure, finrank_euclideanSpace_fin,
    integral_id_chiMeasure hm0 zero_lt_one, one_mul]

private lemma gaussNormMean_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gaussNormMean m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [gaussNormMean, integral_norm_stdGaussian_eq_integral_chiMeasure, finrank_euclideanSpace_fin]
  exact integral_id_chiMeasure_pos hmpos zero_lt_one

private lemma gaussNormMean_mul_succ {m : ℕ} (hm : 1 ≤ m) :
    gaussNormMean m * gaussNormMean (m + 1) = (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (m : ℝ) / 2 ≠ 0 := by positivity
  have hgm1 : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgm2 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hstep : (((m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
  have hstep2 : ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 := by push_cast; ring
  rw [gaussNormMean_eq_gamma hm, gaussNormMean_eq_gamma (by omega), hstep, hstep2,
    Real.Gamma_add_one hm2]
  field_simp [hgm1, hgm2]
  rw [Real.sq_sqrt (by norm_num)]

private lemma gaussNormMean_add_two {m : ℕ} (hm : 1 ≤ m) :
    gaussNormMean (m + 2) = ((m + 1 : ℝ) / m) * gaussNormMean m := by
  have h1 := gaussNormMean_mul_succ hm
  have h2 := gaussNormMean_mul_succ (by omega : 1 ≤ m + 1)
  have hpos1 : 0 < gaussNormMean (m + 1) := gaussNormMean_pos (by omega)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hcast : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  rw [hcast] at h2
  calc gaussNormMean (m + 2)
      = (m + 1 : ℝ) / gaussNormMean (m + 1) := by
        field_simp [hpos1.ne']; linarith [h2]
    _ = ((m + 1 : ℝ) / m) * (m / gaussNormMean (m + 1)) := by field_simp [hm0]
    _ = ((m + 1 : ℝ) / m) * gaussNormMean m := by
        congr 1; field_simp [hpos1.ne']; linarith [h1]

private def chiMeanUpperQuad (m : ℝ) : ℝ :=
  (4 * m - 1) * (2 * m + 1) / (2 * (4 * m + 3))

private lemma chiMeanUpperQuad_pos {m : ℝ} (hm : 1 ≤ m) : 0 < chiMeanUpperQuad m := by
  rw [chiMeanUpperQuad]
  have h1 : 0 < 4 * m - 1 := by linarith
  have h2 : 0 < 2 * m + 1 := by linarith
  have h3 : 0 < 2 * (4 * m + 3) := by linarith
  positivity

private lemma gaussNormMean_sq_le_chiMeanUpperQuad {m : ℕ} (hm : 1 ≤ m) :
    gaussNormMean m ^ 2 ≤ chiMeanUpperQuad m := by
  let b : ℕ → ℝ := fun n ↦ gaussNormMean n ^ 2 / chiMeanUpperQuad n
  have hb_step : ∀ n : ℕ, 1 ≤ n → b n ≤ b (n + 2) := by
    intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2R : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hv1 : 0 < chiMeanUpperQuad n := chiMeanUpperQuad_pos hnR
    have hv2 : 0 < chiMeanUpperQuad ((n + 2 : ℕ) : ℝ) := chiMeanUpperQuad_pos hn2R
    have hmean := gaussNormMean_add_two hn
    have hcast2 : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; ring
    have hpoly :
        (n : ℝ) ^ 2 * (4 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (4 * (n : ℝ) + 3) ≤
          ((n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 11) := by
      have hdiff :
          ((n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 11) -
            (n : ℝ) ^ 2 * (4 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (4 * (n : ℝ) + 3) =
          16 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 11 := by ring
      have hpos_diff : 0 < 16 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 11 := by nlinarith
      linarith
    have hratio : 1 ≤ ((n + 1 : ℝ) / n) ^ 2 * (chiMeanUpperQuad n / chiMeanUpperQuad (n + 2)) := by
      simp only [chiMeanUpperQuad]
      have hd1 : (0 : ℝ) < 2 * (4 * ((n : ℝ) + 2) + 3) := by linarith
      have hd2 : (0 : ℝ) < 2 * (4 * (n : ℝ) + 3) := by linarith
      have hd3 : (0 : ℝ) < 4 * ((n : ℝ) + 2) - 1 := by linarith
      have hd4 : (0 : ℝ) < 2 * ((n : ℝ) + 2) + 1 := by linarith
      rw [div_div_div_eq, div_pow, div_mul_div_comm, one_le_div (by positivity)]
      calc (n : ℝ) ^ 2 * (2 * (4 * (n : ℝ) + 3) *
              ((4 * ((n : ℝ) + 2) - 1) * (2 * ((n : ℝ) + 2) + 1)))
          = 2 * ((n : ℝ) ^ 2 * (4 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (4 * (n : ℝ) + 3)) := by
            ring
        _ ≤ 2 * (((n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) *
              (4 * (n : ℝ) + 11)) := by linarith
        _ = ((n : ℝ) + 1) ^ 2 * ((4 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) *
              (2 * (4 * ((n : ℝ) + 2) + 3))) := by ring
    dsimp only [b]
    rw [hmean, hcast2, mul_pow]
    calc gaussNormMean n ^ 2 / chiMeanUpperQuad n
        = (gaussNormMean n ^ 2 / chiMeanUpperQuad n) * 1 := (mul_one _).symm
      _ ≤ (gaussNormMean n ^ 2 / chiMeanUpperQuad n) *
            (((n + 1 : ℝ) / n) ^ 2 * (chiMeanUpperQuad n / chiMeanUpperQuad (n + 2))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((n + 1 : ℝ) / n) ^ 2 * gaussNormMean n ^ 2 / chiMeanUpperQuad (n + 2) := by
          field_simp [hv1.ne', hv2.ne']
  have hb_even : ∀ k : ℕ, b m ≤ b (m + 2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 from by ring]
      exact ih.trans (hb_step (m + 2 * k) (by omega))
  have hb_le_one : b m ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    let N : ℕ := m + 2 * k
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hNk : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
    have hmean_le : gaussNormMean N ^ 2 ≤ (N : ℝ) := by
      have h0 : 0 ≤ gaussNormMean N := (gaussNormMean_pos (by omega)).le
      have hle := integral_norm_stdGaussian_fin_le N
      calc gaussNormMean N ^ 2 ≤ (√(N : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hle 2
        _ = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hvN : 0 < chiMeanUpperQuad (N : ℝ) := chiMeanUpperQuad_pos hN1
    have hN_ratio : (N : ℝ) / chiMeanUpperQuad (N : ℝ) ≤ 1 + 1 / (N : ℝ) := by
      simp only [chiMeanUpperQuad]
      have hd1 : (0 : ℝ) < (4 * (N : ℝ) - 1) * (2 * (N : ℝ) + 1) := by nlinarith
      rw [div_div_eq_mul_div, div_le_iff₀ hd1]
      have hident :
          (1 + 1 / (N : ℝ)) * ((4 * (N : ℝ) - 1) * (2 * (N : ℝ) + 1)) -
              (N : ℝ) * (2 * (4 * (N : ℝ) + 3)) =
            (4 * (N : ℝ) ^ 2 + (N : ℝ) - 1) / (N : ℝ) := by
        field_simp [show (N : ℝ) ≠ 0 by linarith]
        ring
      have hpos_num : 0 ≤ (4 * (N : ℝ) ^ 2 + (N : ℝ) - 1) / (N : ℝ) := by
        have : 0 ≤ 4 * (N : ℝ) ^ 2 + (N : ℝ) - 1 := by nlinarith
        positivity
      linarith
    have h1N_lt : 1 / (N : ℝ) < b m - 1 :=
      (one_div_le_one_div_of_le (by positivity) hNk).trans_lt hk
    have hbN_le : b N ≤ (N : ℝ) / chiMeanUpperQuad (N : ℝ) :=
      div_le_div_of_nonneg_right hmean_le hvN.le
    linarith [hb_even k]
  have hvm : 0 < chiMeanUpperQuad m := chiMeanUpperQuad_pos (by exact_mod_cast hm)
  exact (div_le_one hvm).mp hb_le_one

private lemma sqrt_succ_sub_sqrt_le_gaussNormMean_succ_sub {m : ℕ} (hm : 1 ≤ m) :
    √((m : ℝ) + 1) - √(m : ℝ) ≤ gaussNormMean (m + 1) - gaussNormMean m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hvm : 0 < chiMeanUpperQuad m := chiMeanUpperQuad_pos hmR
  have hmean_pos : 0 < gaussNormMean m := gaussNormMean_pos hm
  have hsq_le : gaussNormMean m ^ 2 ≤ chiMeanUpperQuad m := gaussNormMean_sq_le_chiMeanUpperQuad hm
  have hmean_le : gaussNormMean m ≤ √(chiMeanUpperQuad m) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsucc : gaussNormMean (m + 1) = (m : ℝ) / gaussNormMean m := by
    field_simp [hmean_pos.ne']
    linarith [gaussNormMean_mul_succ hm]
  have hm_sub : (m : ℝ) - chiMeanUpperQuad m = (4 * m + 1) / (2 * (4 * m + 3)) := by
    simp only [chiMeanUpperQuad]
    field_simp [show (2 : ℝ) * (4 * m + 3) ≠ 0 by linarith]
    ring
  have hstep1 :
      (4 * (m : ℝ) + 1) / (2 * (4 * m + 3) * √(chiMeanUpperQuad m)) ≤
        gaussNormMean (m + 1) - gaussNormMean m := by
    have hnum_le : (m : ℝ) - chiMeanUpperQuad m ≤ m - gaussNormMean m ^ 2 := by linarith
    have hdiv1 :
        ((m : ℝ) - chiMeanUpperQuad m) / √(chiMeanUpperQuad m) ≤
          ((m : ℝ) - gaussNormMean m ^ 2) / √(chiMeanUpperQuad m) :=
      div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
    have hsub_nonneg : 0 ≤ (m : ℝ) - chiMeanUpperQuad m := by
      rw [hm_sub]
      positivity
    have hdiv2 :
        ((m : ℝ) - gaussNormMean m ^ 2) / √(chiMeanUpperQuad m) ≤
          ((m : ℝ) - gaussNormMean m ^ 2) / gaussNormMean m :=
      div_le_div_of_nonneg_left (by linarith [hsub_nonneg, hnum_le]) hmean_pos hmean_le
    have heqL :
        (4 * (m : ℝ) + 1) / (2 * (4 * m + 3) * √(chiMeanUpperQuad m)) =
          ((m : ℝ) - chiMeanUpperQuad m) / √(chiMeanUpperQuad m) := by
      rw [hm_sub, div_div]
    have heqR : gaussNormMean (m + 1) - gaussNormMean m =
        ((m : ℝ) - gaussNormMean m ^ 2) / gaussNormMean m := by
      rw [hsucc]
      field_simp [hmean_pos.ne']
    rw [heqL, heqR]
    exact hdiv1.trans hdiv2
  have hs_lb_sq : ((m : ℝ) + 1 / 2 - 1 / (4 * m + 2)) ^ 2 ≤ m * (m + 1) := by
    have hdiff : (m : ℝ) * (m + 1) - (m + 1 / 2 - 1 / (4 * m + 2)) ^ 2 =
        (4 * m ^ 2 + 4 * m) / (4 * m + 2) ^ 2 := by
      field_simp [show (4 : ℝ) * m + 2 ≠ 0 by linarith]
      ring
    have hpos : 0 ≤ (4 * (m : ℝ) ^ 2 + 4 * m) / (4 * m + 2) ^ 2 := by positivity
    linarith
  have hs_lb_le : (m : ℝ) + 1 / 2 - 1 / (4 * m + 2) ≤ √(m * (m + 1)) :=
    Real.le_sqrt_of_sq_le hs_lb_sq
  have hsum_sq_ge :
      (8 * (m : ℝ) ^ 2 + 8 * m + 1) / (2 * m + 1) ≤ (√(m + 1) + √(m : ℝ)) ^ 2 := by
    have hlhs : (8 * (m : ℝ) ^ 2 + 8 * m + 1) / (2 * m + 1) =
        2 * m + 1 + 2 * (m + 1 / 2 - 1 / (4 * m + 2)) := by
      field_simp [show (2 : ℝ) * m + 1 ≠ 0 by linarith]
      ring
    have hrhs : (√(m + 1) + √(m : ℝ)) ^ 2 = 2 * m + 1 + 2 * √(m * (m + 1)) := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        mul_assoc (2 : ℝ), ← Real.sqrt_mul (by positivity)]
      ring_nf
    rw [hlhs, hrhs]
    linarith
  have hcross_sq :
      (2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) / (4 * m + 1)) ^ 2 ≤
        (√(m + 1) + √(m : ℝ)) ^ 2 := by
    have hval :
        (2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) / (4 * m + 1)) ^ 2 =
          2 * (4 * m + 3) * (4 * m - 1) * (2 * m + 1) / (4 * m + 1) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hvm.le, chiMeanUpperQuad]
      field_simp [show (4 : ℝ) * m + 3 ≠ 0 by linarith, show (4 : ℝ) * m + 1 ≠ 0 by linarith]
    have hpoly :
        2 * (4 * (m : ℝ) + 3) * (4 * m - 1) * (2 * m + 1) / (4 * m + 1) ^ 2 ≤
          (8 * m ^ 2 + 8 * m + 1) / (2 * m + 1) := by
      have hd1 : (0 : ℝ) < (4 * m + 1) ^ 2 := by positivity
      have hd2 : (0 : ℝ) < 2 * m + 1 := by linarith
      rw [div_le_div_iff₀ hd1 hd2]
      have hdiff :
          (8 * (m : ℝ) ^ 2 + 8 * m + 1) * (4 * m + 1) ^ 2 -
            2 * (4 * m + 3) * (4 * m - 1) * (2 * m + 1) * (2 * m + 1) =
          16 * m ^ 2 + 24 * m + 7 := by ring
      have hpos : 0 < 16 * (m : ℝ) ^ 2 + 24 * m + 7 := by nlinarith
      linarith
    exact (hval.trans_le hpoly).trans hsum_sq_ge
  have hsum_pos : 0 < √((m : ℝ) + 1) + √(m : ℝ) := by positivity
  have hcross_le :
      2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) / (4 * m + 1) ≤ √(m + 1) + √(m : ℝ) := by
    nlinarith [sq_nonneg (√((m : ℝ) + 1) + √(m : ℝ) -
      2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) / (4 * m + 1))]
  have hinv_le :
      1 / (√((m : ℝ) + 1) + √(m : ℝ)) ≤
        (4 * m + 1) / (2 * (4 * m + 3) * √(chiMeanUpperQuad m)) := by
    have hden_pos : 0 < 2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) := by positivity
    have hcross_pos : 0 < 2 * (4 * (m : ℝ) + 3) * √(chiMeanUpperQuad m) / (4 * m + 1) := by
      positivity
    calc 1 / (√((m : ℝ) + 1) + √(m : ℝ))
        ≤ 1 / (2 * (4 * m + 3) * √(chiMeanUpperQuad m) / (4 * m + 1)) :=
          one_div_le_one_div_of_le hcross_pos hcross_le
      _ = (4 * m + 1) / (2 * (4 * m + 3) * √(chiMeanUpperQuad m)) := by
          rw [one_div_div]
  have hconj : √((m : ℝ) + 1) - √(m : ℝ) = 1 / (√(m + 1) + √(m : ℝ)) := by
    field_simp [hsum_pos.ne']
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hconj]
  exact hinv_le.trans hstep1

private lemma sqrt_sub_sqrt_le_gaussNormMean_sub {D K : ℕ} (hK : 1 ≤ K) (hKD : K ≤ D) :
    √(D : ℝ) - √(K : ℝ) ≤ gaussNormMean D - gaussNormMean K := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hKD
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := sqrt_succ_sub_sqrt_le_gaussNormMean_succ_sub (m := K + r) (by omega)
    have ih' := ih (by omega)
    have hcast : ((K + r : ℕ) : ℝ) + 1 = ((K + r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    rw [← add_assoc]
    linarith

/-- **Vershynin §7.3 mean-norm gap inequality**:
for `1 ≤ K ≤ D`, `\sqrt{D} - \sqrt{K} \le \mathbf{E}\|g_D\|_2 - \mathbf{E}\|g_K\|_2`. -/
theorem sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub {D K : ℕ} (hK : 1 ≤ K) (hKD : K ≤ D) :
    √(D : ℝ) - √(K : ℝ) ≤
      (∫ g : EuclideanSpace ℝ (Fin D), ‖g‖ ∂stdGaussian _) -
        ∫ g : EuclideanSpace ℝ (Fin K), ‖g‖ ∂stdGaussian _ :=
  sqrt_sub_sqrt_le_gaussNormMean_sub hK hKD

private lemma continuous_minSingularValue (D K : ℕ) :
    Continuous (fun G : Matrix (Fin D) (Fin K) ℝ ↦ G.minSingularValue) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Matrix.minSingularValue_of_isEmpty]
    exact continuous_const
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    let L : Matrix (Fin D) (Fin K) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
      { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
        map_add' := fun A B ↦ by ext x i; simp [Matrix.toEuclideanLin]
        map_smul' := fun c A ↦ by ext x i; simp [Matrix.toEuclideanLin] }
    have hL_cont : Continuous L := LinearMap.continuous_of_finiteDimensional L
    rw [continuous_iff_continuousAt]
    intro A
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun B ↦ ‖L B - L A‖) (fun B ↦ norm_nonneg _) (fun B ↦ ?_) ?_
    · change |B.minSingularValue - A.minSingularValue| ≤ ‖L B - L A‖
      rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def, Fintype.card_fin]
      have hsub := LinearMap.abs_singularValues_sub_singularValues_le
        B.toEuclideanLin A.toEuclideanLin (K - 1)
      have hL_eq : LinearMap.toContinuousLinearMap (B.toEuclideanLin - A.toEuclideanLin) =
          L B - L A := by
        ext x i; simp [L, Matrix.toEuclideanLin]
      rwa [hL_eq] at hsub
    · simpa [sub_self, norm_zero] using ((hL_cont.continuousAt (x := A)).tendsto.sub_const
        (L A)).norm

private lemma continuous_spectralNorm (D K : ℕ) :
    Continuous (fun G : Matrix (Fin D) (Fin K) ℝ ↦ Matrix.spectralNorm G) := by
  let L : Matrix (Fin D) (Fin K) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x i; simp [Matrix.toEuclideanLin]
      map_smul' := fun c A ↦ by ext x i; simp [Matrix.toEuclideanLin] }
  have hcont : Continuous (fun G : Matrix (Fin D) (Fin K) ℝ ↦ ‖L G‖) :=
    (LinearMap.continuous_of_finiteDimensional L).norm
  convert hcont using 1
  ext G
  exact Matrix.spectralNorm_def G

/-- **Lower tail of minimum singular value for `stdGaussianMatrix D K`** (Vershynin §7.3):
for `1 ≤ K` and `u ≥ 0`,
`\mathbb{P}(\sigma_{\min}(G) < \sqrt{D} - \sqrt{K} - u) \le e^{-u^2 / 2}`. -/
theorem measureReal_stdGaussianMatrix_minSingularValue_lt_le {D K : ℕ} (hK : 1 ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix D K).real
        {G : Matrix (Fin D) (Fin K) ℝ | G.minSingularValue < √(D : ℝ) - √(K : ℝ) - u} ≤
      Real.exp (-u ^ 2 / 2) := by
  by_cases hpos : √(D : ℝ) - √(K : ℝ) - u ≤ 0
  · have hempty :
        {G : Matrix (Fin D) (Fin K) ℝ | G.minSingularValue < √(D : ℝ) - √(K : ℝ) - u} = ∅ := by
      ext G
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hpos.trans G.minSingularValue_nonneg
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hpos
    have hKD : K ≤ D := by
      have hsqrt_lt : √(K : ℝ) < √(D : ℝ) := by linarith
      have hlt : (K : ℝ) < D := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ K by positivity),
          Real.sq_sqrt (show (0 : ℝ) ≤ D by positivity), Real.sqrt_nonneg K, Real.sqrt_nonneg D]
      exact_mod_cast hlt.le
    let S : Set (EuclideanSpace ℝ (Fin K)) := Metric.sphere 0 1
    have hSne : S.Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp [S]⟩
    have hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := Set.Subset.rfl
    have hw_le : gaussianWidthSet S ≤ gaussNormMean K :=
      gaussianWidthSet_le_integral_norm Metric.sphere_subset_closedBall
    have hgap := sqrt_sub_sqrt_le_gaussNormMean_sub hK hKD
    let t : ℝ := √(D : ℝ) - √(K : ℝ) - u
    have ht_le : t ≤ gaussNormMean D - gaussianWidthSet S - u := by
      dsimp only [t]
      linarith
    have ht_gordon : t ≤ gaussNormMean D - gaussianWidthSet S := by linarith
    have hsub :
        {G : Matrix (Fin D) (Fin K) ℝ | G.minSingularValue < t} ⊆
          {G : Matrix (Fin D) (Fin K) ℝ | ∃ v ∈ S, ‖G.toEuclideanLin v‖ ≤ t} := by
      intro G hG
      simp only [Set.mem_ofPred] at hG ⊢
      let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K))) :=
        ⟨K - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
      let v : EuclideanSpace ℝ (Fin K) := G.toEuclideanLin.rightSingularBasis idx
      refine ⟨v, ?_, ?_⟩
      · simp [S, v]
      · have hnorm := G.toEuclideanLin.norm_apply_rightSingularBasis idx
        have hmin : G.minSingularValue = G.toEuclideanLin.singularValues (K - 1) := by
          rw [Matrix.minSingularValue_def, Fintype.card_fin]
        rw [hnorm]
        change G.toEuclideanLin.singularValues (K - 1) ≤ t
        rw [← hmin]
        exact hG.le
    have hgordon := gordon_escape_through_mesh (M := D) (N := K) hSne hS ht_gordon
    have hexp_le :
        Real.exp (-(gaussNormMean D - gaussianWidthSet S - t) ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      have husq : u ^ 2 ≤ (gaussNormMean D - gaussianWidthSet S - t) ^ 2 := by
        nlinarith [ht_le]
      linarith
    exact (measureReal_mono hsub).trans (hgordon.trans hexp_le)

/-- **Upper tail of spectral norm for `stdGaussianMatrix D K`** (Vershynin §7.3):
for `u ≥ 0`,
`\mathbb{P}(\|G\|_2 > \sqrt{D} + \sqrt{K} + u) \le e^{-u^2 / 2}`. -/
theorem measureReal_stdGaussianMatrix_spectralNorm_gt_le (D K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix D K).real
        {G : Matrix (Fin D) (Fin K) ℝ | √(D : ℝ) + √(K : ℝ) + u < Matrix.spectralNorm G} ≤
      Real.exp (-u ^ 2 / 2) := by
  let e : Matrix (Fin D) (Fin K) ℝ → EuclideanSpace ℝ (Fin D × Fin K) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin D × Fin K ↦ G p.1 p.2
  let inv : EuclideanSpace ℝ (Fin D × Fin K) → Matrix (Fin D) (Fin K) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x.ofLp (i, j)
  let g : EuclideanSpace ℝ (Fin D × Fin K) → ℝ := fun x ↦ Matrix.spectralNorm (inv x)
  have hge_inv : ∀ G : Matrix (Fin D) (Fin K) ℝ, inv (e G) = G := fun G ↦ by
    ext i j; rfl
  have hle_norm : ∀ z : EuclideanSpace ℝ (Fin D × Fin K), g z ≤ ‖z‖ := by
    intro z
    rw [show g z = Matrix.spectralNorm (inv z) by rfl, Matrix.spectralNorm_def]
    refine (Matrix.l2_opNorm_le_sqrt_sum_sq_entries (inv z)).trans_eq ?_
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [inv, Real.norm_eq_abs, sq_abs]
  have hinv_sub : ∀ x y : EuclideanSpace ℝ (Fin D × Fin K), inv (x - y) = inv x - inv y := by
    intro x y; ext i j; rfl
  have hlip : LipschitzWith 1 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h1 : g x - g y ≤ g (x - y) := by
      have hadd := Matrix.spectralNorm_add_le (inv (x - y)) (inv y)
      have heq : inv (x - y) + inv y = inv x := by
        rw [hinv_sub, sub_add_cancel]
      rw [heq] at hadd
      dsimp only [g]
      linarith
    have h2 : g y - g x ≤ g (x - y) := by
      have hadd := Matrix.spectralNorm_add_le (inv (y - x)) (inv x)
      have heq : inv (y - x) + inv x = inv y := by
        rw [hinv_sub, sub_add_cancel]
      have hneg : Matrix.spectralNorm (inv (y - x)) = g (x - y) := by
        have : inv (y - x) = -inv (x - y) := by ext i j; simp [inv]
        rw [this, Matrix.spectralNorm_neg]
      rw [heq, hneg] at hadd
      dsimp only [g]
      linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hle_norm (x - y))
  have hmp : MeasurePreserving e (stdGaussianMatrix D K)
      (stdGaussian (EuclideanSpace ℝ (Fin D × Fin K))) :=
    measurePreserving_toEuclidean_stdGaussianMatrix D K
  have hmean_eq :
      ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin K)) =
        ∫ G, Matrix.spectralNorm G ∂stdGaussianMatrix D K := by
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    simp [g, hge_inv G]
  have hint_le :
      ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin K)) ≤ √(D : ℝ) + √(K : ℝ) := by
    rw [hmean_eq]
    let I_D : Matrix (Fin D) (Fin D) ℝ := 1
    let I_K : Matrix (Fin K) (Fin K) ℝ := 1
    have hnorm_D : ‖I_D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      rw [← Matrix.spectralNorm_def]
      exact (Matrix.isOrthonormalCols_iff.mpr (by simp [I_D])).spectralNorm_le_one
    have hnorm_K : ‖I_K.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      rw [← Matrix.spectralNorm_def]
      exact (Matrix.isOrthonormalCols_iff.mpr (by simp [I_K])).spectralNorm_le_one
    have htr_D : (I_Dᵀ * I_D).trace = (D : ℝ) := by simp [I_D]
    have htr_K : (I_Kᵀ * I_K).trace = (K : ℝ) := by simp [I_K]
    have hint_op := integral_opNorm_mul_mul_stdGaussianMatrix_le I_D I_K
    have hfun : (fun G : Matrix (Fin D) (Fin K) ℝ ↦ Matrix.spectralNorm G) =
        fun G ↦ ‖(I_D * G * I_K).toEuclideanLin.toContinuousLinearMap‖ := by
      funext G
      have hmul : I_D * G * I_K = G := by simp [I_D, I_K]
      rw [hmul, Matrix.spectralNorm_def]
    rw [hfun]
    refine hint_op.trans ?_
    rw [htr_D, htr_K]
    have h1 : ‖I_D.toEuclideanLin.toContinuousLinearMap‖ * √(K : ℝ) ≤ √(K : ℝ) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hnorm_D
    have h2 : √(D : ℝ) * ‖I_K.toEuclideanLin.toContinuousLinearMap‖ ≤ √(D : ℝ) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hnorm_K
    linarith
  have hconc :=
    ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hu
  have hconc' :
      (stdGaussian (EuclideanSpace ℝ (Fin D × Fin K))).real
          {y | u ≤ g y - ∫ z, g z ∂stdGaussian _} ≤
        Real.exp (-u ^ 2 / 2) := by
    simpa [NNReal.coe_one, one_pow, mul_one] using hconc
  let T : Set (EuclideanSpace ℝ (Fin D × Fin K)) := {y | u ≤ g y - ∫ z, g z ∂stdGaussian _}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const (hlip.continuous.sub continuous_const)).measurableSet
  have hpre_eq :
      (stdGaussianMatrix D K).real (e ⁻¹' T) =
        (stdGaussian (EuclideanSpace ℝ (Fin D × Fin K))).real T := by
    rw [Measure.real, Measure.real, hmp.measure_preimage hT_meas.nullMeasurableSet]
  have hsub :
      {G : Matrix (Fin D) (Fin K) ℝ | √(D : ℝ) + √(K : ℝ) + u < Matrix.spectralNorm G} ⊆
        e ⁻¹' T := by
    intro G hG
    simp only [Set.mem_preimage, Set.mem_ofPred, T, g, hge_inv G] at hG ⊢
    linarith
  exact (measureReal_mono hsub).trans (hpre_eq ▸ hconc')

/-- **Two-sided extreme singular-value concentration for `stdGaussianMatrix D K`**
(Vershynin §7.3): for `1 ≤ K` and `u ≥ 0`,
`1 - 2 e^{-u^2/2} \le \mathbb{P}(\sqrt{D} - \sqrt{K} - u \le \sigma_{\min}(G) \text{ and }
\|G\|_2 \le \sqrt{D} + \sqrt{K} + u)`. -/
theorem measureReal_stdGaussianMatrix_extreme_singularValues {D K : ℕ} (hK : 1 ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    1 - 2 * Real.exp (-u ^ 2 / 2) ≤
      (stdGaussianMatrix D K).real
        {G : Matrix (Fin D) (Fin K) ℝ |
          √(D : ℝ) - √(K : ℝ) - u ≤ G.minSingularValue ∧
            Matrix.spectralNorm G ≤ √(D : ℝ) + √(K : ℝ) + u} := by
  let E := {G : Matrix (Fin D) (Fin K) ℝ |
    √(D : ℝ) - √(K : ℝ) - u ≤ G.minSingularValue ∧
      Matrix.spectralNorm G ≤ √(D : ℝ) + √(K : ℝ) + u}
  let B₁ := {G : Matrix (Fin D) (Fin K) ℝ | G.minSingularValue < √(D : ℝ) - √(K : ℝ) - u}
  let B₂ := {G : Matrix (Fin D) (Fin K) ℝ | √(D : ℝ) + √(K : ℝ) + u < Matrix.spectralNorm G}
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_minSingularValue D K)).measurableSet.inter
      (isClosed_le (continuous_spectralNorm D K) continuous_const).measurableSet
  have hcompl : Eᶜ = B₁ ∪ B₂ := by
    ext G
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred, E, B₁, B₂, not_and_or, not_le]
  have hbad : (stdGaussianMatrix D K).real Eᶜ ≤ 2 * Real.exp (-u ^ 2 / 2) := by
    rw [hcompl]
    calc (stdGaussianMatrix D K).real (B₁ ∪ B₂)
        ≤ (stdGaussianMatrix D K).real B₁ + (stdGaussianMatrix D K).real B₂ :=
          measureReal_union_le B₁ B₂
      _ ≤ Real.exp (-u ^ 2 / 2) + Real.exp (-u ^ 2 / 2) :=
          add_le_add (measureReal_stdGaussianMatrix_minSingularValue_lt_le hK hu)
            (measureReal_stdGaussianMatrix_spectralNorm_gt_le D K hu)
      _ = 2 * Real.exp (-u ^ 2 / 2) := by ring
  rw [probReal_compl_eq_one_sub hE_meas] at hbad
  linarith

private lemma minSingularValue_pos_smul {D K : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (G : Matrix (Fin D) (Fin K) ℝ) :
    (c • G).minSingularValue = c * G.minSingularValue := by
  have hlin : (c • G).toEuclideanLin = c • G.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin]
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def, hlin, LinearMap.singularValues_smul]
  simp [Real.norm_of_nonneg hc]

/-- **Vershynin §7.3 concentration for `Ω * R` with `Ω ~ N(0, 1/D)`** (`5subset.tex:100`):
if `Rᵀ * R = 1`, `1 ≤ D`, `1 ≤ K`, and `t ≥ 0`, then
`1 - 2 e^{-t^2/2} ≤ \mathbb{P}(1 - \sqrt{K/D} - t ≤ \sigma_{\min}(\Omega R) \text{ and }
\|\Omega R\|_2 ≤ 1 + \sqrt{K/D} + t)`. -/
theorem measureReal_scaledGaussianMatrix_mul_singularValues {D N K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K)
    {R : Matrix (Fin N) (Fin K) ℝ} (hR : Rᵀ * R = 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤
      (scaledGaussianMatrix D N (√(D : ℝ))⁻¹).real
        {Ω : Matrix (Fin D) (Fin N) ℝ |
          1 - √((K : ℝ) / D) - t ≤ (Ω * R).minSingularValue ∧
            Matrix.spectralNorm (Ω * R) ≤ 1 + √((K : ℝ) / D) + t} := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsqrtD_pos : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  let u : ℝ := t * √(D : ℝ)
  have hu : 0 ≤ u := mul_nonneg ht hsqrtD_pos.le
  have hstd := measureReal_stdGaussianMatrix_extreme_singularValues (D := D) hK hu
  have hexp : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 2) := by
    rw [Real.exp_le_exp]
    have hsq : u ^ 2 = (D : ℝ) * t ^ 2 := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt hDpos.le]; ring
    rw [hsq]
    have hle : t ^ 2 ≤ (D : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  have hmp := measurePreserving_sqrt_mul_right_scaledGaussianMatrix hD hR
  let T : Set (Matrix (Fin D) (Fin K) ℝ) :=
    {G | √(D : ℝ) - √(K : ℝ) - u ≤ G.minSingularValue ∧
      Matrix.spectralNorm G ≤ √(D : ℝ) + √(K : ℝ) + u}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const (continuous_minSingularValue D K)).measurableSet.inter
      (isClosed_le (continuous_spectralNorm D K) continuous_const).measurableSet
  have hpre :
      (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ √(D : ℝ) • (Ω * R)) ⁻¹' T =
        {Ω : Matrix (Fin D) (Fin N) ℝ |
          1 - √((K : ℝ) / D) - t ≤ (Ω * R).minSingularValue ∧
            Matrix.spectralNorm (Ω * R) ≤ 1 + √((K : ℝ) / D) + t} := by
    ext Ω
    simp only [Set.mem_preimage, Set.mem_ofPred, T,
      minSingularValue_pos_smul hsqrtD_pos.le (Ω * R), Matrix.spectralNorm_smul,
      abs_of_nonneg hsqrtD_pos.le]
    have hsqrt_div : √(D : ℝ) * √((K : ℝ) / D) = √(K : ℝ) := by
      rw [Real.sqrt_div (show (0 : ℝ) ≤ K by positivity), mul_div_cancel₀ _ hsqrtD_pos.ne']
    have h1 : (√(D : ℝ) - √(K : ℝ) - u ≤ √(D : ℝ) * (Ω * R).minSingularValue) ↔
        1 - √((K : ℝ) / D) - t ≤ (Ω * R).minSingularValue := by
      symm
      rw [← mul_le_mul_iff_right₀ hsqrtD_pos, mul_sub, mul_sub, mul_one, hsqrt_div]
      simp only [u, mul_comm (√(D : ℝ)) t]
    have h2 : (√(D : ℝ) * Matrix.spectralNorm (Ω * R) ≤ √(D : ℝ) + √(K : ℝ) + u) ↔
        Matrix.spectralNorm (Ω * R) ≤ 1 + √((K : ℝ) / D) + t := by
      symm
      rw [← mul_le_mul_iff_right₀ hsqrtD_pos, mul_add, mul_add, mul_one, hsqrt_div]
      simp only [u, mul_comm (√(D : ℝ)) t]
    rw [h1, h2]
  have hmeasure :
      (scaledGaussianMatrix D N (√(D : ℝ))⁻¹).real
          {Ω : Matrix (Fin D) (Fin N) ℝ |
            1 - √((K : ℝ) / D) - t ≤ (Ω * R).minSingularValue ∧
              Matrix.spectralNorm (Ω * R) ≤ 1 + √((K : ℝ) / D) + t} =
        (stdGaussianMatrix D K).real T := by
    rw [← hpre, Measure.real, Measure.real,
      hmp.measure_preimage hT_meas.nullMeasurableSet]
  rw [hmeasure]
  linarith [hstd, hexp]

/-- **Quantitative `(ε, δ)` singular-value concentration for Gaussian sketches**
(`5subset.tex:101-103`, repaired lower bound `(1 - ε) σ_j(C)`):
if `0 < ε < 1`, `0 < δ < 1`, `1 ≤ K`, and `D ≥ ε⁻² (√K + √(2 ln(2/δ)))²` (`1 ≤ D`), then with
probability at least `1 - δ` under `Ω ~ N(0, 1/D)^{D × N}`, every singular value satisfies
`(1 - ε) σ_j(C) ≤ σ_j(Ω C) ≤ (1 + ε) σ_j(C)`. -/
theorem measureReal_scaledGaussianMatrix_mul_singularValue_sandwich_eps {D N K : ℕ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hD_samp : (√(K : ℝ) + √(2 * Real.log (2 / δ))) ^ 2 / ε ^ 2 ≤ (D : ℝ))
    {C : Matrix (Fin N) (Fin K) ℝ} {E : Matrix.CompactSVD N K K} (hE : E.IsCompactSVD C) :
    1 - δ ≤
      (scaledGaussianMatrix D N (√(D : ℝ))⁻¹).real
        {Ω : Matrix (Fin D) (Fin N) ℝ |
          ∀ j : ℕ, (1 - ε) * C.singularValue j ≤ (Ω * C).singularValue j ∧
            (Ω * C).singularValue j ≤ (1 + ε) * C.singularValue j} := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrtD_pos : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  have h2d_gt_one : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos h2d_gt_one
  let u : ℝ := √(2 * Real.log (2 / δ))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have husq : u ^ 2 / 2 = Real.log (2 / δ) := by
    dsimp only [u]; rw [Real.sq_sqrt (by positivity)]; ring
  have hexp_delta : 2 * Real.exp (-u ^ 2 / 2) = δ := by
    rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, husq, Real.exp_neg, Real.exp_log (by positivity),
      inv_div]
    field_simp [hδ0.ne']
  have hU_orth : E.Uᵀ * E.U = 1 := Matrix.isOrthonormalCols_iff.mp hE.1
  have hstd := measureReal_stdGaussianMatrix_extreme_singularValues (D := D) hK hu
  have hmp := measurePreserving_sqrt_mul_right_scaledGaussianMatrix hD hU_orth
  let T : Set (Matrix (Fin D) (Fin K) ℝ) :=
    {G | √(D : ℝ) - √(K : ℝ) - u ≤ G.minSingularValue ∧
      Matrix.spectralNorm G ≤ √(D : ℝ) + √(K : ℝ) + u}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const (continuous_minSingularValue D K)).measurableSet.inter
      (isClosed_le (continuous_spectralNorm D K) continuous_const).measurableSet
  have hpre_sub :
      (fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ √(D : ℝ) • (Ω * E.U)) ⁻¹' T ⊆
        {Ω : Matrix (Fin D) (Fin N) ℝ |
          ∀ j : ℕ, (1 - ε) * C.singularValue j ≤ (Ω * C).singularValue j ∧
            (Ω * C).singularValue j ≤ (1 + ε) * C.singularValue j} := by
    intro Ω hΩ j
    simp only [Set.mem_preimage, Set.mem_ofPred, T,
      minSingularValue_pos_smul hsqrtD_pos.le (Ω * E.U), Matrix.spectralNorm_smul,
      abs_of_nonneg hsqrtD_pos.le] at hΩ
    have hKu_le : √(K : ℝ) + u ≤ ε * √(D : ℝ) := by
      have hsq : (√(K : ℝ) + u) ^ 2 ≤ (ε * √(D : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hDpos.le, mul_comm]
        exact (div_le_iff₀ (sq_pos_of_pos hε0)).mp hD_samp
      nlinarith [sq_nonneg (ε * √(D : ℝ) - (√(K : ℝ) + u)),
        show (0 : ℝ) ≤ √(K : ℝ) + u by positivity, mul_nonneg hε0.le hsqrtD_pos.le]
    have hmin_ge : 1 - ε ≤ (Ω * E.U).minSingularValue := by
      rw [← mul_le_mul_iff_right₀ hsqrtD_pos, mul_sub, mul_one]
      linarith [hΩ.1, hKu_le, mul_comm ε √(D : ℝ)]
    have hnorm_le : Matrix.spectralNorm (Ω * E.U) ≤ 1 + ε := by
      rw [← mul_le_mul_iff_right₀ hsqrtD_pos, mul_add, mul_one]
      linarith [hΩ.2, hKu_le, mul_comm ε √(D : ℝ)]
    have hC_lo := minSingularValue_mul_singularValue_le_mul Ω hE j
    have hC_hi := singularValue_mul_le_singularValue_mul_spectralNorm Ω hE j
    have hsv_nonneg : 0 ≤ C.singularValue j := C.singularValue_nonneg j
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hmin_ge hsv_nonneg).trans hC_lo
    · refine hC_hi.trans ?_
      rw [mul_comm (1 + ε)]
      exact mul_le_mul_of_nonneg_left hnorm_le hsv_nonneg
  have hconc :
      1 - δ ≤
        (scaledGaussianMatrix D N (√(D : ℝ))⁻¹).real
          ((fun Ω : Matrix (Fin D) (Fin N) ℝ ↦ √(D : ℝ) • (Ω * E.U)) ⁻¹' T) := by
    rw [Measure.real, hmp.measure_preimage hT_meas.nullMeasurableSet]
    change 1 - δ ≤ (stdGaussianMatrix D K).real T
    linarith [hstd, hexp_delta]
  exact hconc.trans (measureReal_mono hpre_sub)

/-! ### 4. Application to RAF-OED `Ytilde` and `C = A (I ⊗ S)` -/

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- **RAF-OED singular-value sandwich (`5subset.tex:98-103`)**:
for any `0 < k ≤ d_S` (`K = (n_T + 1) k`), any `0 < ε, δ < 1`, and any sketch size
`D ≥ ε⁻² (√K + √(2 ln(2/δ)))²` (`1 ≤ D`), drawing `Ω ~ N(0, 1/D)^{D × N_d}` guarantees
`(1 - ε) σ_j(C) ≤ σ_j(\widetilde{Y}) ≤ (1 + ε) σ_j(C)` for all `j` with probability at least
`1 - δ`, where `C = M.selectedPrecondCols S` and `\widetilde{Y} = M.sketchedSelectedCols Ω S`. -/
theorem rafOed_singularValues_concentration {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (hkd : k ≤ dS)
    (S : SensorSelection ns k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hD_samp :
      (√(((nT + 1) * k : ℕ) : ℝ) + √(2 * Real.log (2 / δ))) ^ 2 / ε ^ 2 ≤ (D : ℝ)) :
    1 - δ ≤
      (scaledGaussianMatrix D ((nT + 1) * dS) (√(D : ℝ))⁻¹).real
        {Ω : Matrix (Fin D) (Fin ((nT + 1) * dS)) ℝ |
          ∀ j : ℕ,
            (1 - ε) * (M.selectedPrecondCols S).singularValue j ≤
                (M.sketchedSelectedCols Ω S).singularValue j ∧
              (M.sketchedSelectedCols Ω S).singularValue j ≤
                (1 + ε) * (M.selectedPrecondCols S).singularValue j} := by
  have hK : 1 ≤ (nT + 1) * k := Nat.mul_pos (Nat.succ_pos nT) hk
  have hKN : (nT + 1) * k ≤ (nT + 1) * dS := Nat.mul_le_mul_left (nT + 1) hkd
  let E := (Matrix.canonicalThinSVD (M.selectedPrecondCols S)).castRank (min_eq_right hKN)
  have hE : E.IsCompactSVD (M.selectedPrecondCols S) :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD (M.selectedPrecondCols S)).1.castRank
      (min_eq_right hKN)
  have hconc := measureReal_scaledGaussianMatrix_mul_singularValue_sandwich_eps
    (N := (nT + 1) * dS) (K := (nT + 1) * k) hD hK hε0 hε1 hδ0 hδ1 hD_samp hE
  simpa only [M.sketchedSelectedCols_eq_mul_selectedPrecondCols] using hconc

end LinearGaussianAssimilation

end GaussianRandomMatrixConcentration

end Papers.arxiv_2502_00150
