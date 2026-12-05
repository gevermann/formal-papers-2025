module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mesh Density Functions, Point-Observation Metric Tensors, and Meshing Energy Optimality

This module formalizes the mesh density functions (metric tensors) and Huang's moving-mesh
variational theory in Lean under standard Lean axioms.

First, we define the symmetric matrix absolute value $|H| = \sqrt{H^{\mathsf{T}} H}$ via the
continuous functional calculus, prove that it agrees with the orthogonal eigen-decomposition
formula $Q\,\mathrm{diag}(|\lambda_1|, \dots, |\lambda_d|)\,Q^{\mathsf{T}}$ for symmetric
matrices, establish symmetry, positive semidefiniteness, idempotence on the PSD cone, and the
quadratic form bound $|v^{\mathsf{T}} H v| \le v^{\mathsf{T}} |H| v$, and verify positive
definiteness and determinant bounds for the regularized forecast Hessian metric tensor
$$\mathbb{M}_K = \det\!\left(I + \alpha_h^{-1} |H_K|\right)^{-\frac{1}{d+4}}
  \left(I + \alpha_h^{-1} |H_K|\right).$$

Second, we formalize the ad hoc Gaussian point-observation metric tensor $\mathbb{M}_{\mathrm{obs}}$
and its scalar weight $\chi(w)$, proving positivity, global peak optimality at $w = 0$,
monotonicity in the distance $w \ge 0$, positive definiteness, and Loewner dominance over $I$.

Third, we formalize the element-averaged metric tensor $\mathbb{M}_K = |K|^{-1} \int_K \mathbb{M}$,
the global mesh volume $\sigma_h$, the equidistribution and alignment conditions, the SPD
trace-determinant AM-GM inequality with exact equality characterization, the equivalence between
primal and dual alignment conditions, and the sharp lower bound and necessary-and-sufficient
optimality characterization for Huang's meshing energy functional $I_h$.

## Main declarations

* `Papers.arxiv_2502_09754.symmMatrixAbs` and
  `Papers.arxiv_2502_09754.symmMatrixAbs_eq_orthogonal_diagonal`: matrix absolute value via
  `CFC.sqrt (Hᵀ * H)` and its equivalence with orthogonal diagonalization
  $U\,\mathrm{diag}(|\lambda|)\,U^{\mathsf{T}}$, symmetry, positive semidefiniteness, and quadratic
  form dominance.
* `Papers.arxiv_2502_09754.hessianMetricTensor`,
  `Papers.arxiv_2502_09754.posDef_hessianMetricTensor`, and
  `Papers.arxiv_2502_09754.det_hessianMetricTensor`: regularized forecast Hessian metric tensor,
  SPD preservation, and exact determinant formula.
* `Papers.arxiv_2502_09754.maxSqrtDetMetric`, `Papers.arxiv_2502_09754.pointObsWeight`, and
  `Papers.arxiv_2502_09754.pointObsMetricTensor`: point-observation metric tensor, peak value,
  radial monotonicity, SPD preservation, and Loewner dominance over $I$.
* `Papers.arxiv_2502_09754.elementAvgMetric`, `Papers.arxiv_2502_09754.meshSigma`,
  `Papers.arxiv_2502_09754.IsEquidistributed`, `Papers.arxiv_2502_09754.IsElementAligned`, and
  `Papers.arxiv_2502_09754.IsElementDualAligned`: element-averaged SPD metric tensor and
  equidistribution/alignment criteria.
* `Papers.arxiv_2502_09754.det_rpow_le_trace_div` and
  `Papers.arxiv_2502_09754.det_rpow_eq_trace_div_iff`: SPD trace-determinant AM-GM inequality
  and scalar-multiple equality characterization.
* `Papers.arxiv_2502_09754.meshingEnergyFunctional` and
  `Papers.arxiv_2502_09754.meshingEnergyFunctional_ge_and_eq_iff`: Huang's meshing energy
  functional and proof that its sharp global lower bound is attained if and only if the mesh is
  both equidistributed and aligned.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 4.2
  (`\label{MTsec}`, lines 667–706): forecast Hessian metric
  tensor and ad hoc point-observation metric tensor.
* `main.tex` (`arXiv:2502.09754v1`), Section 5.1
  (`\label{eq:equidistribution}`, lines 773–803):
  element-averaged metric tensor, equidistribution and alignment conditions, and Huang's meshing
  energy functional.
* `main.tex` (`arXiv:2502.09754v1`), Appendix A (lines 1668, 1677):
  $|H_K| = \sqrt{H_K^2}$ representation and dual alignment condition.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2502_09754

/-! ### Symmetric Matrix Absolute Value and Forecast Hessian Metric Tensor -/

/-- Absolute value of a square real matrix $H$ via the continuous functional calculus square root
$|H| = \sqrt{H^{\mathsf{T}} H}$. When $H$ is symmetric, this agrees with both $\sqrt{H^2}$ and the
spectral absolute value $Q\,\mathrm{diag}(|\lambda_1|, \dots, |\lambda_d|)\,Q^{\mathsf{T}}$. -/
noncomputable def symmMatrixAbs {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (Hᵀ * H)

theorem symmMatrixAbs_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    symmMatrixAbs H = CFC.sqrt (Hᵀ * H) :=
  rfl

/-- Agreement between `symmMatrixAbs` and `CFC.abs` for square real matrices. -/
theorem symmMatrixAbs_eq_cfc_abs {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    symmMatrixAbs H = CFC.abs H := by
  rw [symmMatrixAbs_def, CFC.abs]
  simp [Matrix.star_eq_conjTranspose]

/-- `symmMatrixAbs H` is always positive semidefinite. -/
theorem posSemidef_symmMatrixAbs {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (symmMatrixAbs H).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Hᵀ * H))

/-- `symmMatrixAbs H` is always symmetric. -/
theorem isSymm_symmMatrixAbs {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (symmMatrixAbs H).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_symmMatrixAbs H).isHermitian

/-- Squaring `symmMatrixAbs H` recovers $H^{\mathsf{T}} H$. -/
theorem symmMatrixAbs_mul_self {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    symmMatrixAbs H * symmMatrixAbs H = Hᵀ * H := by
  have hpos : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Hᵀ * H :=
    (Matrix.posSemidef_conjTranspose_mul_self H).nonneg
  simpa [symmMatrixAbs_def] using CFC.sqrt_mul_sqrt_self (Hᵀ * H) hpos

/-- For a symmetric matrix $H$, squaring `symmMatrixAbs H` recovers $H^2$. -/
theorem symmMatrixAbs_mul_symmMatrixAbs {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) :
    symmMatrixAbs H * symmMatrixAbs H = H * H := by
  rw [symmMatrixAbs_mul_self, hH.eq]

/-- For a symmetric matrix $H$, `symmMatrixAbs H` equals $\sqrt{H^2}$. -/
theorem symmMatrixAbs_eq_sqrt_sq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    symmMatrixAbs H = CFC.sqrt (H * H) := by
  rw [symmMatrixAbs_def, hH.eq]

/-- On positive semidefinite matrices, `symmMatrixAbs` is the identity map. -/
theorem symmMatrixAbs_eq_self_of_posSemidef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) :
    symmMatrixAbs H = H := by
  have hsymm : Hᵀ = H := (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).eq
  rw [symmMatrixAbs_def, hsymm]
  exact CFC.sqrt_mul_self H hH.nonneg

/-- `symmMatrixAbs` vanishes at the zero matrix. -/
@[simp, grind =]
theorem symmMatrixAbs_zero {d : ℕ} :
    symmMatrixAbs (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [symmMatrixAbs_def]

/-- `symmMatrixAbs` is invariant under negation. -/
@[simp, grind =]
theorem symmMatrixAbs_neg {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    symmMatrixAbs (-H) = symmMatrixAbs H := by
  simp [symmMatrixAbs_def]

/-- Helper: $U U^{\mathsf{T}} = I$ implies `IsUnit U` and $U^{\mathsf{T}} U = I$. -/
private theorem transpose_mul_eq_one_of_mul_transpose_eq_one {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    IsUnit U ∧ Uᵀ * U = 1 := by
  have hU_unit : IsUnit U := IsUnit.of_mul_eq_one Uᵀ hU
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU_unit
  have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU
  exact ⟨hU_unit, by simpa [hinv] using Matrix.nonsing_inv_mul U hdet⟩

/-- Spectral characterization of `symmMatrixAbs`: for any orthogonal eigen-decomposition
$U U^{\mathsf{T}} = I$ and $H = U\,\mathrm{diag}(\lambda)\,U^{\mathsf{T}}$, we have
$|H| = U\,\mathrm{diag}(|\lambda|)\,U^{\mathsf{T}}$. -/
theorem symmMatrixAbs_eq_orthogonal_diagonal {d : ℕ}
    {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : U * Uᵀ = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    symmMatrixAbs H = U * Matrix.diagonal (fun i ↦ |lam i|) * Uᵀ := by
  obtain ⟨hU_unit, hUTU⟩ := transpose_mul_eq_one_of_mul_transpose_eq_one hU
  let A : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i ↦ |lam i|) * Uᵀ
  have hA_psd : A.PosSemidef := by
    have hdiag : (Matrix.diagonal (fun i ↦ |lam i|)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ abs_nonneg (lam i)
    have hiff := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (x := Matrix.diagonal (fun i ↦ |lam i|)) hU_unit
    simpa [A, Matrix.star_eq_conjTranspose] using hiff.mpr hdiag
  have hHT : Hᵀ = H := by
    rw [hH]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiag_sq :
      Matrix.diagonal (fun i ↦ |lam i|) * Matrix.diagonal (fun i ↦ |lam i|) =
        Matrix.diagonal lam * Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact abs_mul_abs_self (lam i)
  have hAA : A * A = Hᵀ * H := by
    calc
      A * A = U * (Matrix.diagonal (fun i ↦ |lam i|) *
          ((Uᵀ * U) * (Matrix.diagonal (fun i ↦ |lam i|) * Uᵀ))) := by
            simp only [A, Matrix.mul_assoc]
      _ = U * ((Matrix.diagonal (fun i ↦ |lam i|) * Matrix.diagonal (fun i ↦ |lam i|)) * Uᵀ) := by
            rw [hUTU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * ((Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ) := by rw [hdiag_sq]
      _ = U * (Matrix.diagonal lam * ((Uᵀ * U) * (Matrix.diagonal lam * Uᵀ))) := by
            rw [hUTU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Hᵀ * H := by rw [hHT, hH]; simp only [Matrix.mul_assoc]
  rw [symmMatrixAbs_def]
  exact CFC.sqrt_unique hAA hA_psd.nonneg

/-- Unitary-group spectral characterization of `symmMatrixAbs`: for any
$U \in \mathrm{unitaryGroup}(\mathrm{Fin}\,d, \mathbb{R})$ with
$H = U\,\mathrm{diag}(\lambda)\,U^{\mathsf{T}}$, we have
$|H| = U\,\mathrm{diag}(|\lambda|)\,U^{\mathsf{T}}$. -/
theorem symmMatrixAbs_eq_unitary_diagonal {d : ℕ}
    {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    symmMatrixAbs H = U * Matrix.diagonal (fun i ↦ |lam i|) * Uᵀ :=
  symmMatrixAbs_eq_orthogonal_diagonal
    (by simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU) hH

/-- Canonical spectral-theorem representation of `symmMatrixAbs H` for a symmetric matrix $H$. -/
theorem symmMatrixAbs_spectral {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    symmMatrixAbs H =
      ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i|) *
        ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorUnitary :
          Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  let hHh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  let U : Matrix (Fin d) (Fin d) ℝ := (hHh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHh.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hHh.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hHh.spectral_theorem
  exact symmMatrixAbs_eq_orthogonal_diagonal hU hspec

/-- For any symmetric matrix $H$, $|H| - H$ is positive semidefinite. -/
theorem posSemidef_symmMatrixAbs_sub {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    (symmMatrixAbs H - H).PosSemidef := by
  let hHh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  let U : Matrix (Fin d) (Fin d) ℝ := (hHh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hHh.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHh.eigenvectorUnitary
  have hU_unit : IsUnit U := (transpose_mul_eq_one_of_mul_transpose_eq_one hU).1
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hHh.spectral_theorem
  have habs : symmMatrixAbs H = U * Matrix.diagonal (fun i ↦ |lam i|) * Uᵀ :=
    symmMatrixAbs_eq_orthogonal_diagonal hU hspec
  have hsub : symmMatrixAbs H - H = U * Matrix.diagonal (fun i ↦ |lam i| - lam i) * Uᵀ := by
    have hdiag :
        Matrix.diagonal (fun i ↦ |lam i|) - Matrix.diagonal lam =
          Matrix.diagonal (fun i ↦ |lam i| - lam i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [habs, hspec]
    rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hdiag_psd : (Matrix.diagonal (fun i ↦ |lam i| - lam i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (le_abs_self (lam i))
  have hiff := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (x := Matrix.diagonal (fun i ↦ |lam i| - lam i)) hU_unit
  simpa [Matrix.star_eq_conjTranspose] using hiff.mpr hdiag_psd

/-- For any symmetric matrix $H$, $|H| + H$ is positive semidefinite. -/
theorem posSemidef_symmMatrixAbs_add {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    (symmMatrixAbs H + H).PosSemidef := by
  simpa [symmMatrixAbs_neg, sub_neg_eq_add] using posSemidef_symmMatrixAbs_sub hH.neg

/-- Quadratic form dominance for symmetric matrices:
$|v^{\mathsf{T}} H v| \le v^{\mathsf{T}} |H| v$ for every $v \in \mathbb{R}^d$. -/
theorem abs_dotProduct_mulVec_le_symmMatrixAbs {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (v : Fin d → ℝ) :
    |dotProduct v (H *ᵥ v)| ≤ dotProduct v (symmMatrixAbs H *ᵥ v) := by
  have hsub := (posSemidef_symmMatrixAbs_sub hH).dotProduct_mulVec_nonneg v
  have hadd := (posSemidef_symmMatrixAbs_add hH).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
    dotProduct_add] at hsub hadd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Regularized forecast Hessian metric tensor
$$\mathbb{M}_K = \det\!\left(I + \alpha_h^{-1} |H_K|\right)^{-\frac{1}{d+4}}
  \left(I + \alpha_h^{-1} |H_K|\right),$$
optimal in the $L^2$-norm for piecewise linear interpolation error. -/
noncomputable def hessianMetricTensor {d : ℕ} (α_h : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let B := 1 + α_h⁻¹ • symmMatrixAbs H
  (B.det ^ (-(1 : ℝ) / ((d : ℝ) + 4))) • B

theorem hessianMetricTensor_def {d : ℕ} (α_h : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    hessianMetricTensor α_h H =
      ((1 + α_h⁻¹ • symmMatrixAbs H).det ^ (-(1 : ℝ) / ((d : ℝ) + 4))) •
        (1 + α_h⁻¹ • symmMatrixAbs H) :=
  rfl

/-- Helper: if $S$ is positive semidefinite, then $1 \le \det(I + S)$. -/
private theorem one_le_det_one_add_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    1 ≤ (1 + S).det := by
  let hSh := hS.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hSh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hSh.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hSh.spectral_theorem
  have h1S : 1 + S = U * Matrix.diagonal (fun i ↦ 1 + lam i) * Uᵀ := by
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ 1 + lam i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]
  have hUdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [h1S, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (1 : ℝ) ≤ ∏ i : Fin d, (1 + lam i) :=
    Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (hS.eigenvalues_nonneg i)
  calc
    (1 : ℝ) ≤ ∏ i : Fin d, (1 + lam i) := hprod
    _ = (U.det * Uᵀ.det) * ∏ i : Fin d, (1 + lam i) := by rw [hUdet, one_mul]
    _ = U.det * (∏ i : Fin d, (1 + lam i)) * Uᵀ.det := by ring

/-- For $\alpha_h > 0$, $I + \alpha_h^{-1} |H|$ is symmetric positive definite. -/
theorem posDef_one_add_inv_smul_symmMatrixAbs {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (1 + α_h⁻¹ • symmMatrixAbs H).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_symmMatrixAbs H).smul (inv_pos.mpr hα).le)

/-- For $\alpha_h > 0$, $\det(I + \alpha_h^{-1} |H|) \ge 1$. -/
theorem one_le_det_one_add_inv_smul_symmMatrixAbs {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ (1 + α_h⁻¹ • symmMatrixAbs H).det :=
  one_le_det_one_add_posSemidef ((posSemidef_symmMatrixAbs H).smul (inv_pos.mpr hα).le)

/-- For $\alpha_h > 0$, `hessianMetricTensor α_h H` is symmetric positive definite. -/
theorem posDef_hessianMetricTensor {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (hessianMetricTensor α_h H).PosDef :=
  have hB := posDef_one_add_inv_smul_symmMatrixAbs hα H
  hB.smul (Real.rpow_pos_of_pos hB.det_pos _)

/-- For $\alpha_h > 0$, `hessianMetricTensor α_h H` is symmetric. -/
theorem isSymm_hessianMetricTensor {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (hessianMetricTensor α_h H).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_hessianMetricTensor hα H).isHermitian

/-- Exact determinant formula for the forecast Hessian metric tensor:
$\det(\mathbb{M}_K) = \det(I + \alpha_h^{-1} |H_K|)^{\frac{4}{d+4}}$. -/
theorem det_hessianMetricTensor {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (hessianMetricTensor α_h H).det =
      (1 + α_h⁻¹ • symmMatrixAbs H).det ^ ((4 : ℝ) / ((d : ℝ) + 4)) := by
  let B := 1 + α_h⁻¹ • symmMatrixAbs H
  have hB_pos : 0 < B.det := (posDef_one_add_inv_smul_symmMatrixAbs hα H).det_pos
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  rw [hessianMetricTensor_def, Matrix.det_smul, Fintype.card_fin]
  change (B.det ^ (-(1 : ℝ) / ((d : ℝ) + 4))) ^ d * B.det =
    B.det ^ ((4 : ℝ) / ((d : ℝ) + 4))
  rw [← Real.rpow_natCast (B.det ^ (-(1 : ℝ) / ((d : ℝ) + 4))) d,
    ← Real.rpow_mul hB_pos.le]
  nth_rw 2 [← Real.rpow_one B.det]
  rw [← Real.rpow_add hB_pos]
  congr 1; field_simp [hd4]; ring

/-- For $\alpha_h > 0$, $\det(\mathbb{M}_K) \ge 1$. -/
theorem one_le_det_hessianMetricTensor {d : ℕ} {α_h : ℝ} (hα : 0 < α_h)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ (hessianMetricTensor α_h H).det := by
  rw [det_hessianMetricTensor hα H]
  exact Real.one_le_rpow (one_le_det_one_add_inv_smul_symmMatrixAbs hα H) (by positivity)

/-- When the Hessian vanishes, `hessianMetricTensor` reduces to the identity matrix. -/
@[simp, grind =]
theorem hessianMetricTensor_zero {d : ℕ} (α_h : ℝ) :
    hessianMetricTensor α_h (0 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [hessianMetricTensor_def]

/-- Non-trivial $2 \times 2$ indefinite symmetric benchmark for `symmMatrixAbs` and
`hessianMetricTensor`: for $H = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (eigenvalues
$\pm 1$), $|H| = I$ and $\mathbb{M}_K(1, H) = 2^{2/3} I$. -/
theorem symmMatrixAbs_hessianMetricTensor_swapBenchmark :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    H.IsSymm ∧ ¬H.PosSemidef ∧ symmMatrixAbs H = 1 ∧
      hessianMetricTensor 1 H = ((2 : ℝ) ^ ((2 : ℝ) / 3)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hH_symm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_npsd : ¬H.PosSemidef := fun hpsd ↦ by
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp [H, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    norm_num at hq
  have hsq : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = Hᵀ * H := by
    rw [Matrix.mul_one, hH_symm.eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have habs : symmMatrixAbs H = 1 := by
    rw [symmMatrixAbs_def]; exact CFC.sqrt_unique hsq zero_le_one
  refine ⟨hH_symm, hH_npsd, habs, ?_⟩
  rw [hessianMetricTensor_def, habs, inv_one, one_smul]
  have htwo : (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [htwo, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, smul_smul]
  congr 1
  have h16 : -(1 : ℝ) / (((2 : ℕ) : ℝ) + 4) = -(1 : ℝ) / 6 := by norm_num
  have h4 : ((2 : ℝ) ^ (2 : ℕ)) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h16, h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (2 : ℝ) ^ ((2 : ℝ) * (-(1 : ℝ) / 6)) * (2 : ℝ)
      = (2 : ℝ) ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one, show (2 : ℝ) * (-(1 : ℝ) / 6) = -(1 : ℝ) / 3 by norm_num]
    _ = (2 : ℝ) ^ (-(1 : ℝ) / 3 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ ((2 : ℝ) / 3) := by rw [show -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 by norm_num]

/-! ### Point-Observation Ad Hoc Metric Tensor -/

/-- Maximum square-root determinant $\max_K \sqrt{\det(\mathbb{M}_K^{\mathrm{ens}})}$ across a
nonempty finite mesh of element metric tensors. -/
noncomputable def maxSqrtDetMetric {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (M_ens : ι → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun K ↦ Real.sqrt (M_ens K).det)

theorem maxSqrtDetMetric_def {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (M_ens : ι → Matrix (Fin d) (Fin d) ℝ) :
    maxSqrtDetMetric M_ens =
      Finset.univ.sup' Finset.univ_nonempty (fun K ↦ Real.sqrt (M_ens K).det) :=
  rfl

/-- Every element's $\sqrt{\det(\mathbb{M}_K^{\mathrm{ens}})}$ is bounded above by
`maxSqrtDetMetric M_ens`. -/
theorem sqrt_det_le_maxSqrtDetMetric {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (M_ens : ι → Matrix (Fin d) (Fin d) ℝ) (K : ι) :
    Real.sqrt (M_ens K).det ≤ maxSqrtDetMetric M_ens :=
  Finset.le_sup' (fun k ↦ Real.sqrt (M_ens k).det) (Finset.mem_univ K)

/-- If every ensemble element metric tensor is SPD, then `maxSqrtDetMetric M_ens > 0`. -/
theorem maxSqrtDetMetric_pos {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M_ens : ι → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ K, (M_ens K).PosDef) :
    0 < maxSqrtDetMetric M_ens := by
  obtain ⟨K₀⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hM K₀).det_pos)
    (sqrt_det_le_maxSqrtDetMetric M_ens K₀)

/-- Gaussian indicator weight for the ad hoc point-observation metric tensor:
$$\chi(w) = \left[e^{w^2 / \sigma^2} - 1 +
  \frac{2}{\max_K \sqrt{\det(\mathbb{M}_K^{\mathrm{ens}})}}\right]^{-1}.$$ -/
noncomputable def pointObsWeight (σ maxSqrtDet w : ℝ) : ℝ :=
  (Real.exp (w ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet)⁻¹

theorem pointObsWeight_def (σ maxSqrtDet w : ℝ) :
    pointObsWeight σ maxSqrtDet w =
      (Real.exp (w ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet)⁻¹ :=
  rfl

/-- The point-observation weight $\chi(w)$ is strictly positive whenever `0 < maxSqrtDet`. -/
theorem pointObsWeight_pos {maxSqrtDet : ℝ} (hm : 0 < maxSqrtDet) (σ w : ℝ) :
    0 < pointObsWeight σ maxSqrtDet w := by
  rw [pointObsWeight_def, inv_pos]
  have hexp : 1 ≤ Real.exp (w ^ 2 / σ ^ 2) :=
    Real.one_le_exp (div_nonneg (sq_nonneg w) (sq_nonneg σ))
  have h2m : 0 < 2 / maxSqrtDet := div_pos two_pos hm
  linarith

/-- At zero distance ($w = 0$),
$\chi(0) = \frac{1}{2}\max_K \sqrt{\det(\mathbb{M}_K^{\mathrm{ens}})}$. -/
@[simp, grind =]
theorem pointObsWeight_zero (σ maxSqrtDet : ℝ) :
    pointObsWeight σ maxSqrtDet 0 = maxSqrtDet / 2 := by
  rw [pointObsWeight_def]
  simp [inv_div]

/-- The point-observation weight attains its global maximum at $w = 0$:
$\chi(w) \le \chi(0)$ for all $w \in \mathbb{R}$. -/
theorem pointObsWeight_le_zero {maxSqrtDet : ℝ} (hm : 0 < maxSqrtDet) (σ w : ℝ) :
    pointObsWeight σ maxSqrtDet w ≤ pointObsWeight σ maxSqrtDet 0 := by
  rw [pointObsWeight_def, pointObsWeight_def]
  have hexp : 1 ≤ Real.exp (w ^ 2 / σ ^ 2) :=
    Real.one_le_exp (div_nonneg (sq_nonneg w) (sq_nonneg σ))
  have h0_pos : 0 < Real.exp (0 ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet := by
    simp [div_pos two_pos hm]
  refine inv_anti₀ h0_pos ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    sub_self, zero_add]
  linarith

/-- For $\sigma > 0$ and $\mathrm{maxSqrtDet} > 0$, $\chi(w) < \chi(0)$ whenever $w \ne 0$. -/
theorem pointObsWeight_lt_zero {σ maxSqrtDet w : ℝ} (hσ : 0 < σ) (hm : 0 < maxSqrtDet)
    (hw : w ≠ 0) :
    pointObsWeight σ maxSqrtDet w < pointObsWeight σ maxSqrtDet 0 := by
  rw [pointObsWeight_def, pointObsWeight_def]
  have hexp : 1 < Real.exp (w ^ 2 / σ ^ 2) :=
    Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_ne_zero hw) (sq_pos_of_pos hσ))
  have h2m : 0 < 2 / maxSqrtDet := div_pos two_pos hm
  have h0_pos : 0 < Real.exp (0 ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet := by simp [h2m]
  rw [inv_lt_inv₀ (by linarith) h0_pos]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    sub_self, zero_add]
  linarith

/-- On $[0, \infty)$, `pointObsWeight σ maxSqrtDet` is antitone (nonincreasing with distance). -/
theorem antitoneOn_pointObsWeight_Ici {maxSqrtDet : ℝ} (hm : 0 < maxSqrtDet) (σ : ℝ) :
    AntitoneOn (pointObsWeight σ maxSqrtDet) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ _ hw
  have hw₁_nonneg : 0 ≤ w₁ := hw₁
  rw [pointObsWeight_def, pointObsWeight_def]
  have hd₁ : 0 < Real.exp (w₁ ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet := by
    have := Real.one_le_exp (div_nonneg (sq_nonneg w₁) (sq_nonneg σ))
    have := div_pos two_pos hm
    linarith
  refine inv_anti₀ hd₁ ?_
  have hsq : w₁ ^ 2 ≤ w₂ ^ 2 := sq_le_sq' (by linarith) hw
  have hexp : Real.exp (w₁ ^ 2 / σ ^ 2) ≤ Real.exp (w₂ ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsq (sq_nonneg σ))
  linarith

/-- For $\sigma > 0$ and $\mathrm{maxSqrtDet} > 0$, `pointObsWeight σ maxSqrtDet` is strictly
antitone on $[0, \infty)$. -/
theorem strictAntiOn_pointObsWeight_Ici {σ maxSqrtDet : ℝ} (hσ : 0 < σ) (hm : 0 < maxSqrtDet) :
    StrictAntiOn (pointObsWeight σ maxSqrtDet) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ _ hw
  have hw₁_nonneg : 0 ≤ w₁ := hw₁
  rw [pointObsWeight_def, pointObsWeight_def]
  have h2m : 0 < 2 / maxSqrtDet := div_pos two_pos hm
  have hd₁ : 0 < Real.exp (w₁ ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet := by
    have := Real.one_le_exp (div_nonneg (sq_nonneg w₁) (sq_nonneg σ)); linarith
  have hd₂ : 0 < Real.exp (w₂ ^ 2 / σ ^ 2) - 1 + 2 / maxSqrtDet := by
    have := Real.one_le_exp (div_nonneg (sq_nonneg w₂) (sq_nonneg σ)); linarith
  rw [inv_lt_inv₀ hd₂ hd₁]
  have hsq : w₁ ^ 2 < w₂ ^ 2 := sq_lt_sq' (by linarith) hw
  have hexp : Real.exp (w₁ ^ 2 / σ ^ 2) < Real.exp (w₂ ^ 2 / σ ^ 2) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hsq (sq_pos_of_pos hσ))
  linarith

/-- Ad hoc metric tensor for point observations located at $x_j^o$:
$$\mathbb{M}_{\mathrm{obs}}(x) =
  \left(1 + \sum_{j=1}^{N_y} \chi(\|x - x_j^o\|)\right) I.$$ -/
noncomputable def pointObsMetricTensor {d N_y : ℕ} (σ maxSqrtDet : ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + ∑ j : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs j‖) •
    (1 : Matrix (Fin d) (Fin d) ℝ)

theorem pointObsMetricTensor_def {d N_y : ℕ} (σ maxSqrtDet : ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointObsMetricTensor σ maxSqrtDet x_obs x =
      (1 + ∑ j : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs j‖) •
        (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp, grind =]
theorem pointObsMetricTensor_apply {d N_y : ℕ} (σ maxSqrtDet : ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    pointObsMetricTensor σ maxSqrtDet x_obs x i j =
      (1 + ∑ k : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs k‖) *
        (if i = j then 1 else 0) := by
  simp [pointObsMetricTensor_def, Matrix.one_apply]

/-- For `0 < maxSqrtDet`, `pointObsMetricTensor` is symmetric positive definite everywhere. -/
theorem posDef_pointObsMetricTensor {d N_y : ℕ} {σ maxSqrtDet : ℝ} (hm : 0 < maxSqrtDet)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pointObsMetricTensor σ maxSqrtDet x_obs x).PosDef := by
  have hsum : 0 ≤ ∑ j : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs j‖ :=
    Finset.sum_nonneg fun j _ ↦ (pointObsWeight_pos hm σ _).le
  rw [pointObsMetricTensor_def]
  exact Matrix.PosDef.one.smul (by linarith)

/-- For `0 < maxSqrtDet`, `pointObsMetricTensor` is symmetric everywhere. -/
theorem isSymm_pointObsMetricTensor {d N_y : ℕ} {σ maxSqrtDet : ℝ} (hm : 0 < maxSqrtDet)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pointObsMetricTensor σ maxSqrtDet x_obs x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_pointObsMetricTensor hm x_obs x).isHermitian

/-- For `0 < maxSqrtDet`, `pointObsMetricTensor` Loewner-dominates the identity matrix $I$. -/
theorem posSemidef_pointObsMetricTensor_sub_one {d N_y : ℕ} {σ maxSqrtDet : ℝ}
    (hm : 0 < maxSqrtDet) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (pointObsMetricTensor σ maxSqrtDet x_obs x - 1).PosSemidef := by
  have hsum : 0 ≤ ∑ j : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs j‖ :=
    Finset.sum_nonneg fun j _ ↦ (pointObsWeight_pos hm σ _).le
  rw [pointObsMetricTensor_def, add_smul, one_smul, add_sub_cancel_left]
  exact Matrix.PosSemidef.one.smul hsum

/-- Determinant formula for the point-observation metric tensor. -/
theorem det_pointObsMetricTensor {d N_y : ℕ} (σ maxSqrtDet : ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pointObsMetricTensor σ maxSqrtDet x_obs x).det =
      (1 + ∑ j : Fin N_y, pointObsWeight σ maxSqrtDet ‖x - x_obs j‖) ^ d := by
  rw [pointObsMetricTensor_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Combined ensemble corollary: for any nonempty mesh of SPD ensemble metric tensors `M_ens`, the
point-observation metric tensor is SPD and Loewner-dominates $I$. -/
theorem pointObsMetricTensor_posDef_and_ge_one_of_ens
    {ι : Type*} [Fintype ι] [Nonempty ι] {d N_y : ℕ}
    {M_ens : ι → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ K, (M_ens K).PosDef)
    (σ : ℝ) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pointObsMetricTensor σ (maxSqrtDetMetric M_ens) x_obs x).PosDef ∧
      (pointObsMetricTensor σ (maxSqrtDetMetric M_ens) x_obs x - 1).PosSemidef :=
  let hm := maxSqrtDetMetric_pos hM
  ⟨posDef_pointObsMetricTensor hm x_obs x, posSemidef_pointObsMetricTensor_sub_one hm x_obs x⟩

/-! ### Element-Averaged Metric, Equidistribution, Alignment, and SPD Trace–Det AM–GM -/

/-- Element-averaged metric tensor over a measurable subset $K \subset \mathbb{R}^d$:
$$\mathbb{M}_K = \frac{1}{|K|} \int_K \mathbb{M}(x)\,dx.$$ -/
noncomputable def elementAvgMetric {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((MeasureTheory.volume K).toReal)⁻¹ • Matrix.of fun i j ↦ ∫ x in K, M x i j

theorem elementAvgMetric_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    elementAvgMetric K M =
      ((MeasureTheory.volume K).toReal)⁻¹ • Matrix.of fun i j ↦ ∫ x in K, M x i j :=
  rfl

@[simp, grind =]
theorem elementAvgMetric_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    elementAvgMetric K M i j = ((MeasureTheory.volume K).toReal)⁻¹ * ∫ x in K, M x i j :=
  rfl

/-- Averaging a globally constant metric tensor over a positive-volume element returns $M_0$. -/
theorem elementAvgMetric_const {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hvol : 0 < (MeasureTheory.volume K).toReal) (M_0 : Matrix (Fin d) (Fin d) ℝ) :
    elementAvgMetric K (fun _ ↦ M_0) = M_0 := by
  ext i j
  rw [elementAvgMetric_apply, MeasureTheory.setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_def, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-- Averaging a metric tensor that equals $M_0$ on a measurable positive-volume element $K$
returns $M_0$. -/
theorem elementAvgMetric_const_on {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) (hvol : 0 < (MeasureTheory.volume K).toReal)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {M_0 : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ x ∈ K, M x = M_0) :
    elementAvgMetric K M = M_0 := by
  ext i j
  have hint : ∫ x in K, M x i j = ∫ _ in K, M_0 i j :=
    MeasureTheory.setIntegral_congr_fun hK fun x hx ↦ by rw [hM x hx]
  rw [elementAvgMetric_apply, hint, MeasureTheory.setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_def, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-- The element-averaged metric tensor of an entrywise integrable, pointwise SPD metric field over
a measurable positive-volume element is symmetric positive definite. -/
theorem posDef_elementAvgMetric {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) (hvol : 0 < (MeasureTheory.volume K).toReal)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hint : ∀ i j, MeasureTheory.IntegrableOn (fun x ↦ M x i j) K MeasureTheory.volume)
    (hM : ∀ x ∈ K, (M x).PosDef) :
    (elementAvgMetric K M).PosDef := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ∫ x in K, M x i j
  have hA_herm : A.IsHermitian := by
    ext i j
    change ∫ x in K, M x j i = ∫ x in K, M x i j
    exact MeasureTheory.setIntegral_congr_fun hK fun x hx ↦
      ((Matrix.isHermitian_iff_isSymm.mp (hM x hx).isHermitian).apply j i).symm
  have hA_pos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun v hv ↦ ?_
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ dotProduct v (M x *ᵥ v)
    have hf_eq : f = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, v i * (M x i j * v j) := by
      ext x; simp [f, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hf_row : ∀ i : Fin d, MeasureTheory.IntegrableOn
        (fun x ↦ ∑ j : Fin d, v i * (M x i j * v j)) K MeasureTheory.volume := fun i ↦ by
      change MeasureTheory.Integrable (fun x ↦ ∑ j : Fin d, v i * (M x i j * v j))
        (MeasureTheory.volume.restrict K)
      simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum Finset.univ
        fun j _ ↦ ((hint i j).mul_const (v j)).const_mul (v i)
    have hf_int : MeasureTheory.IntegrableOn f K MeasureTheory.volume := by
      rw [hf_eq]
      change MeasureTheory.Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, v i * (M x i j * v j))
        (MeasureTheory.volume.restrict K)
      simpa only [Finset.sum_apply] using
        MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hf_row i
    have hdot_eq : dotProduct v (A *ᵥ v) = ∫ x in K, f x := by
      have hterm : ∀ i j : Fin d,
          v i * ((∫ x in K, M x i j) * v j) = ∫ x in K, v i * (M x i j * v j) := fun i j ↦ by
        rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
      calc
        dotProduct v (A *ᵥ v)
          = ∑ i : Fin d, ∑ j : Fin d, v i * ((∫ x in K, M x i j) * v j) := by
            simp [A, dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ i : Fin d, ∑ j : Fin d, ∫ x in K, v i * (M x i j * v j) := by
            congr 1; ext i; congr 1; ext j; exact hterm i j
        _ = ∑ i : Fin d, ∫ x in K, ∑ j : Fin d, v i * (M x i j * v j) := by
            congr 1; ext i
            exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
              ((hint i j).mul_const (v j)).const_mul (v i)).symm
        _ = ∫ x in K, ∑ i : Fin d, ∑ j : Fin d, v i * (M x i j * v j) :=
            (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hf_row i).symm
        _ = ∫ x in K, f x := by rw [hf_eq]
    rw [star_trivial, hdot_eq]
    have hpos_on : ∀ x ∈ K, 0 < f x := fun x hx ↦ by
      simpa [f] using (hM x hx).dotProduct_mulVec_pos hv
    have hae : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[MeasureTheory.volume.restrict K] f :=
      (MeasureTheory.ae_restrict_iff' hK).mpr (Eventually.of_forall fun x hx ↦ (hpos_on x hx).le)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae hf_int]
    have hsupp : Function.support f ∩ K = K := by
      ext x
      simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun hx ↦ (hpos_on x hx).ne'
    rw [hsupp]
    by_contra hzero
    have h0 : MeasureTheory.volume K = 0 := le_antisymm (le_of_not_gt hzero) bot_le
    simp [h0] at hvol
  rw [elementAvgMetric_def]
  exact hA_pos.smul (inv_pos.mpr hvol)

/-- Total metric volume of a finite mesh:
$$\sigma_h = \sum_{K} |K| \sqrt{\det(\mathbb{M}_K)}.$$ -/
noncomputable def meshSigma {ι : Type*} [Fintype ι] {d : ℕ} (vol : ι → ℝ)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ K : ι, vol K * Real.sqrt (M K).det

theorem meshSigma_def {ι : Type*} [Fintype ι] {d : ℕ} (vol : ι → ℝ)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) :
    meshSigma vol M = ∑ K : ι, vol K * Real.sqrt (M K).det :=
  rfl

/-- `meshSigma` is strictly positive on any nonempty mesh of positive-volume elements with SPD
metric tensors. -/
theorem meshSigma_pos {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {vol : ι → ℝ} {M : ι → Matrix (Fin d) (Fin d) ℝ}
    (hvol : ∀ K, 0 < vol K) (hM : ∀ K, (M K).PosDef) :
    0 < meshSigma vol M :=
  Finset.sum_pos (fun K _ ↦ mul_pos (hvol K) (Real.sqrt_pos.mpr (hM K).det_pos))
    Finset.univ_nonempty

/-- Equidistribution condition: every mesh element has equal metric volume
$\sqrt{\det(\mathbb{M}_K)}\, |K| = \sigma_h / N$. -/
def IsEquidistributed {ι : Type*} [Fintype ι] {d : ℕ} (vol : ι → ℝ)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ K : ι, Real.sqrt (M K).det * vol K = meshSigma vol M / (Fintype.card ι : ℝ)

theorem isEquidistributed_def {ι : Type*} [Fintype ι] {d : ℕ} (vol : ι → ℝ)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) :
    IsEquidistributed vol M =
      (∀ K : ι, Real.sqrt (M K).det * vol K = meshSigma vol M / (Fintype.card ι : ℝ)) :=
  rfl

@[simp, grind =]
theorem isEquidistributed_iff {ι : Type*} [Fintype ι] {d : ℕ} {vol : ι → ℝ}
    {M : ι → Matrix (Fin d) (Fin d) ℝ} :
    IsEquidistributed vol M ↔
      ∀ K : ι, Real.sqrt (M K).det * vol K = meshSigma vol M / (Fintype.card ι : ℝ) :=
  Iff.rfl

/-- Primal alignment condition for an element Jacobian $F_K'$ and metric tensor $\mathbb{M}_K$:
$$\frac{1}{d}\mathrm{tr}\!\left((F_K')^{-1}\mathbb{M}_K^{-1}(F_K')^{-\mathsf{T}}\right) =
  \det\!\left((F_K')^{-1}\mathbb{M}_K^{-1}(F_K')^{-\mathsf{T}}\right)^{1/d}.$$ -/
def IsElementAligned {d : ℕ} (F_jac M_K : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (d : ℝ)⁻¹ * (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).trace =
    (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).det ^ ((d : ℝ)⁻¹)

theorem isElementAligned_def {d : ℕ} (F_jac M_K : Matrix (Fin d) (Fin d) ℝ) :
    IsElementAligned F_jac M_K =
      ((d : ℝ)⁻¹ * (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).trace =
        (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).det ^ ((d : ℝ)⁻¹)) :=
  rfl

@[simp, grind =]
theorem isElementAligned_iff {d : ℕ} {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} :
    IsElementAligned F_jac M_K ↔
      (d : ℝ)⁻¹ * (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).trace =
        (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).det ^ ((d : ℝ)⁻¹) :=
  Iff.rfl

/-- Dual alignment condition for an element Jacobian $F_K'$ and metric tensor $\mathbb{M}_K$:
$$\frac{1}{d}\mathrm{tr}\!\left((F_K')^{\mathsf{T}}\mathbb{M}_K F_K'\right) =
  \det\!\left((F_K')^{\mathsf{T}}\mathbb{M}_K F_K'\right)^{1/d}.$$ -/
def IsElementDualAligned {d : ℕ} (F_jac M_K : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (d : ℝ)⁻¹ * (F_jacᵀ * M_K * F_jac).trace =
    (F_jacᵀ * M_K * F_jac).det ^ ((d : ℝ)⁻¹)

theorem isElementDualAligned_def {d : ℕ} (F_jac M_K : Matrix (Fin d) (Fin d) ℝ) :
    IsElementDualAligned F_jac M_K =
      ((d : ℝ)⁻¹ * (F_jacᵀ * M_K * F_jac).trace =
        (F_jacᵀ * M_K * F_jac).det ^ ((d : ℝ)⁻¹)) :=
  rfl

@[simp, grind =]
theorem isElementDualAligned_iff {d : ℕ} {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} :
    IsElementDualAligned F_jac M_K ↔
      (d : ℝ)⁻¹ * (F_jacᵀ * M_K * F_jac).trace =
        (F_jacᵀ * M_K * F_jac).det ^ ((d : ℝ)⁻¹) :=
  Iff.rfl

/-- Trace-determinant AM-GM inequality for a real $d \times d$ SPD matrix ($d \ge 1$):
$(\det C)^{1/d} \le \frac{1}{d}\mathrm{tr}(C)$. -/
theorem det_rpow_le_trace_div {d : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) :
    C.det ^ ((d : ℝ)⁻¹) ≤ (d : ℝ)⁻¹ * C.trace := by
  let hCh := hC.isHermitian
  let lam := hCh.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hC.eigenvalues_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ :=
    fun _ _ ↦ (inv_pos.mpr hd_pos).le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hd_pos.ne']
  have hAMGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ (d : ℝ)⁻¹) lam hw_nonneg hw_sum (fun i _ ↦ (hlam_pos i).le)
  have hdet : C.det = ∏ i : Fin d, lam i := by simpa using hCh.det_eq_prod_eigenvalues
  have htr : C.trace = ∑ i : Fin d, lam i := by simpa using hCh.trace_eq_sum_eigenvalues
  rw [hdet, htr,
    ← Real.finsetProd_rpow Finset.univ lam (fun i _ ↦ (hlam_pos i).le) (d : ℝ)⁻¹, Finset.mul_sum]
  exact hAMGM

/-- Exact equality characterization for the SPD trace-determinant AM-GM inequality:
$(\det C)^{1/d} = \frac{1}{d}\mathrm{tr}(C)$ if and only if $C = \mu I$ for some $\mu > 0$. -/
theorem det_rpow_eq_trace_div_iff {d : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) :
    C.det ^ ((d : ℝ)⁻¹) = (d : ℝ)⁻¹ * C.trace ↔
      ∃ μ : ℝ, 0 < μ ∧ C = μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  constructor
  · intro heq
    let hCh := hC.isHermitian
    let lam := hCh.eigenvalues
    let U : Matrix (Fin d) (Fin d) ℝ := (hCh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    have hlam_pos : ∀ i, 0 < lam i := hC.eigenvalues_pos
    have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) < (d : ℝ)⁻¹ :=
      fun _ _ ↦ inv_pos.mpr hd_pos
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hd_pos.ne']
    have hAMGM_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
      (fun _ ↦ (d : ℝ)⁻¹) lam hw_pos hw_sum (fun i _ ↦ (hlam_pos i).le)
    have hdet : C.det = ∏ i : Fin d, lam i := by simpa using hCh.det_eq_prod_eigenvalues
    have htr : C.trace = ∑ i : Fin d, lam i := by simpa using hCh.trace_eq_sum_eigenvalues
    rw [hdet, htr,
      ← Real.finsetProd_rpow Finset.univ lam (fun i _ ↦ (hlam_pos i).le) (d : ℝ)⁻¹,
      Finset.mul_sum] at heq
    have hconst := hAMGM_iff.mp heq
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    refine ⟨lam i₀, hlam_pos i₀, ?_⟩
    have hdiag : Matrix.diagonal lam = lam i₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hconst i (Finset.mem_univ i) i₀ (Finset.mem_univ i₀)]
      · simp [hij]
    have hU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hCh.eigenvectorUnitary
    have hspec : C = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hCh.spectral_theorem
    calc
      C = U * (lam i₀ • (1 : Matrix (Fin d) (Fin d) ℝ)) * Uᵀ := by rw [hspec, hdiag]
      _ = lam i₀ • (U * Uᵀ) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = lam i₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [hU]
  · rintro ⟨μ, hμ, rfl⟩
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast μ d, ← Real.rpow_mul hμ.le, mul_inv_cancel₀ hd_pos.ne', Real.rpow_one,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hd_pos.ne']

/-- Helper: congruence $F^{\mathsf{T}} M F$ is SPD and its inverse equals
$F^{-1} M^{-1} (F^{-1})^{\mathsf{T}}$ when $F$ is invertible and $M$ is SPD. -/
private theorem posDef_congr_and_inv_eq {d : ℕ} {F_jac M_K : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnit F_jac) (hM : M_K.PosDef) :
    (F_jacᵀ * M_K * F_jac).PosDef ∧
      F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ = (F_jacᵀ * M_K * F_jac)⁻¹ := by
  have hG : (F_jacᵀ * M_K * F_jac).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hF)
  have hF_det : IsUnit F_jac.det := F_jac.isUnit_iff_isUnit_det.mp hF
  have hFT_det : IsUnit F_jacᵀ.det := by simpa [Matrix.det_transpose] using hF_det
  have hM_det : IsUnit M_K.det := M_K.isUnit_iff_isUnit_det.mp hM.isUnit
  have hinv_eq : F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ = (F_jacᵀ * M_K * F_jac)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc
      (F_jacᵀ * M_K * F_jac) * (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ)
        = F_jacᵀ * M_K * (F_jac * F_jac⁻¹) * (M_K⁻¹ * (F_jacᵀ)⁻¹) := by
          rw [F_jac.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = F_jacᵀ * (M_K * M_K⁻¹) * (F_jacᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv F_jac hF_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F_jacᵀ * (F_jacᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv M_K hM_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv F_jacᵀ hFT_det
  exact ⟨hG, hinv_eq⟩

/-- Primal alignment `IsElementAligned F_jac M_K` holds if and only if
$F_K^{\mathsf{T}} \mathbb{M}_K F_K = c I$ for some $c > 0$. -/
theorem isElementAligned_iff_exists_congr_eq_smul_one {d : ℕ} [NeZero d]
    {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F_jac) (hM : M_K.PosDef) :
    IsElementAligned F_jac M_K ↔
      ∃ c : ℝ, 0 < c ∧ F_jacᵀ * M_K * F_jac = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨hG, hinv⟩ := posDef_congr_and_inv_eq hF hM
  have hC : (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).PosDef := hinv ▸ hG.inv
  rw [isElementAligned_iff, eq_comm, det_rpow_eq_trace_div_iff hC, hinv]
  constructor
  · rintro ⟨μ, hμ, hGinv⟩
    refine ⟨μ⁻¹, inv_pos.mpr hμ, ?_⟩
    have hG_det : IsUnit (F_jacᵀ * M_K * F_jac).det :=
      (F_jacᵀ * M_K * F_jac).isUnit_iff_isUnit_det.mp hG.isUnit
    have h1 : (F_jacᵀ * M_K * F_jac) * (F_jacᵀ * M_K * F_jac)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hG_det
    rw [hGinv, Matrix.mul_smul, Matrix.mul_one] at h1
    calc
      F_jacᵀ * M_K * F_jac = μ⁻¹ • (μ • (F_jacᵀ * M_K * F_jac)) := by
        rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
      _ = μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [h1]
  · rintro ⟨c, hc, hGeq⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, Matrix.inv_eq_right_inv ?_⟩
    rw [hGeq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]

/-- Dual alignment `IsElementDualAligned F_jac M_K` holds if and only if
$F_K^{\mathsf{T}} \mathbb{M}_K F_K = c I$ for some $c > 0$. -/
theorem isElementDualAligned_iff_exists_congr_eq_smul_one {d : ℕ} [NeZero d]
    {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F_jac) (hM : M_K.PosDef) :
    IsElementDualAligned F_jac M_K ↔
      ∃ c : ℝ, 0 < c ∧ F_jacᵀ * M_K * F_jac = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hG : (F_jacᵀ * M_K * F_jac).PosDef := (posDef_congr_and_inv_eq hF hM).1
  rw [isElementDualAligned_iff, eq_comm, det_rpow_eq_trace_div_iff hG]

/-- Equivalence of the primal and dual alignment conditions for nonsingular $F_K'$ and SPD
$\mathbb{M}_K$. -/
theorem isElementAligned_iff_isElementDualAligned {d : ℕ} [NeZero d]
    {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F_jac) (hM : M_K.PosDef) :
    IsElementAligned F_jac M_K ↔ IsElementDualAligned F_jac M_K :=
  (isElementAligned_iff_exists_congr_eq_smul_one hF hM).trans
    (isElementDualAligned_iff_exists_congr_eq_smul_one hF hM).symm

/-! ### Huang's Meshing Energy Functional and Variational Optimality -/

/-- Huang's moving-mesh energy functional combining alignment and equidistribution penalties:
$$I_h = \frac{1}{3}\sum_K |K|\det(\mathbb{M}_K)^{1/2}
  \mathrm{tr}\!\left((F_K')^{-1}\mathbb{M}_K^{-1}(F_K')^{-\mathsf{T}}\right)^{\frac{3d}{4}}
  + \frac{1}{3} d^{\frac{3d}{4}} \sum_K |K|\det(\mathbb{M}_K)^{1/2}
  \left(\det(F_K')\det(\mathbb{M}_K)^{1/2}\right)^{-3/2}.$$ -/
noncomputable def meshingEnergyFunctional {ι : Type*} [Fintype ι] {d : ℕ}
    (vol : ι → ℝ) (F_jac M : ι → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ K : ι, vol K * (M K).det ^ (1 / 2 : ℝ) *
      ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) +
    (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * ∑ K : ι, vol K * (M K).det ^ (1 / 2 : ℝ) *
      ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ))

theorem meshingEnergyFunctional_def {ι : Type*} [Fintype ι] {d : ℕ}
    (vol : ι → ℝ) (F_jac M : ι → Matrix (Fin d) (Fin d) ℝ) :
    meshingEnergyFunctional vol F_jac M =
      (1 / 3 : ℝ) * ∑ K : ι, vol K * (M K).det ^ (1 / 2 : ℝ) *
          ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) +
        (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * ∑ K : ι, vol K * (M K).det ^ (1 / 2 : ℝ) *
          ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) :=
  rfl

/-- Elementwise 3-term AM-GM inequality: for positive $w, m$,
$(2 w^{-1/2} + w m^{-3/2}) / 3 \ge m^{-1/2}$, with equality iff $w = m$. -/
private theorem three_term_equidist_amgm {w m : ℝ} (hw : 0 < w) (hm : 0 < m) :
    m ^ (-(1 / 2 : ℝ)) ≤ (2 * w ^ (-(1 / 2 : ℝ)) + w * m ^ (-(3 / 2 : ℝ))) / 3 ∧
      (m ^ (-(1 / 2 : ℝ)) = (2 * w ^ (-(1 / 2 : ℝ)) + w * m ^ (-(3 / 2 : ℝ))) / 3 ↔
        w = m) := by
  let z : Fin 3 → ℝ := ![w ^ (-(1 / 2 : ℝ)), w ^ (-(1 / 2 : ℝ)), w * m ^ (-(3 / 2 : ℝ))]
  let wt : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hwt_pos : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) < wt i := fun _ _ ↦ by norm_num
  have hwt_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), wt i = 1 := by
    norm_num [Fin.sum_univ_three, wt]
  have hz_pos : ∀ i : Fin 3, 0 < z i := fun i ↦ by
    fin_cases i
    · exact Real.rpow_pos_of_pos hw _
    · exact Real.rpow_pos_of_pos hw _
    · exact mul_pos hw (Real.rpow_pos_of_pos hm _)
  have hgeom : ∏ i ∈ (Finset.univ : Finset (Fin 3)), z i ^ wt i = m ^ (-(1 / 2 : ℝ)) := by
    rw [Real.finsetProd_rpow Finset.univ z (fun i _ ↦ (hz_pos i).le) (1 / 3 : ℝ),
      Fin.prod_univ_three]
    have hww : w ^ (-(1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) * w = 1 := by
      rw [← Real.rpow_add hw]
      nth_rw 2 [← Real.rpow_one w]
      rw [← Real.rpow_add hw]; norm_num
    have hprod_eq : z 0 * z 1 * z 2 = m ^ (-(3 / 2 : ℝ)) := by
      dsimp [z]
      calc
        w ^ (-(1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) * (w * m ^ (-(3 / 2 : ℝ)))
          = (w ^ (-(1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) * w) * m ^ (-(3 / 2 : ℝ)) := by ring
        _ = m ^ (-(3 / 2 : ℝ)) := by rw [hww, one_mul]
    rw [hprod_eq, ← Real.rpow_mul hm.le]
    congr 1; norm_num
  have harith :
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), wt i * z i =
        (2 * w ^ (-(1 / 2 : ℝ)) + w * m ^ (-(3 / 2 : ℝ))) / 3 := by
    simp only [Fin.sum_univ_three, wt, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hineq := Real.geom_mean_le_arith_mean_weighted Finset.univ wt z
    (fun i hi ↦ (hwt_pos i hi).le) hwt_sum (fun i _ ↦ (hz_pos i).le)
  have heq_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ wt z hwt_pos
    hwt_sum (fun i _ ↦ (hz_pos i).le)
  rw [hgeom, harith] at hineq heq_iff
  refine ⟨hineq, heq_iff.trans ?_⟩
  constructor
  · intro hconst
    have h02 : w ^ (-(1 / 2 : ℝ)) = w * m ^ (-(3 / 2 : ℝ)) :=
      hconst 0 (Finset.mem_univ 0) 2 (Finset.mem_univ 2)
    have hw32 : w ^ (3 / 2 : ℝ) = w * (w ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hw.le, neg_neg]
      calc
        w ^ (3 / 2 : ℝ) = w ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by congr 1; norm_num
        _ = w ^ (1 : ℝ) * w ^ (1 / 2 : ℝ) := Real.rpow_add hw 1 (1 / 2)
        _ = w * w ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    have hpow : w ^ (3 / 2 : ℝ) = m ^ (3 / 2 : ℝ) := by
      calc
        w ^ (3 / 2 : ℝ) = w * (w ^ (-(1 / 2 : ℝ)))⁻¹ := hw32
        _ = w * (w * m ^ (-(3 / 2 : ℝ)))⁻¹ := by rw [h02]
        _ = (w * w⁻¹) * (m ^ (-(3 / 2 : ℝ)))⁻¹ := by rw [mul_inv]; ring
        _ = m ^ (3 / 2 : ℝ) := by
          rw [mul_inv_cancel₀ hw.ne', one_mul, ← Real.rpow_neg hm.le, neg_neg]
    exact Real.rpow_left_injOn (by norm_num : (3 / 2 : ℝ) ≠ 0) hw.le hm.le hpow
  · rintro rfl j _ k _
    have h02 : w ^ (-(1 / 2 : ℝ)) = w * w ^ (-(3 / 2 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one w]; rw [← Real.rpow_add hw]; norm_num
    dsimp [z]; fin_cases j <;> fin_cases k <;> first | rfl | exact h02 | exact h02.symm

/-- Global equidistribution lower bound on `∑ K, (vol K * √(det M_K)) ^ (-1/2)`:
$N^{3/2} \sigma^{-1/2} \le \sum_K w_K^{-1/2}$, with equality iff $w_K = \sigma / N$ for all $K$. -/
private theorem sum_rpow_neg_half_ge_and_eq_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ K, 0 < w K) :
    let σ := ∑ K : ι, w K
    let N := (Fintype.card ι : ℝ)
    N ^ (3 / 2 : ℝ) * σ ^ (-(1 / 2 : ℝ)) ≤ ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) ∧
      (N ^ (3 / 2 : ℝ) * σ ^ (-(1 / 2 : ℝ)) = ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) ↔
        ∀ K : ι, w K = σ / N) := by
  dsimp only
  set σ : ℝ := ∑ K : ι, w K
  set N : ℝ := (Fintype.card ι : ℝ)
  have hσ : 0 < σ := Finset.sum_pos (fun K _ ↦ hw K) Finset.univ_nonempty
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℝ := σ / N
  have hm : 0 < m := div_pos hσ hN
  have hterm : ∀ K : ι,
      m ^ (-(1 / 2 : ℝ)) ≤ (2 * w K ^ (-(1 / 2 : ℝ)) + w K * m ^ (-(3 / 2 : ℝ))) / 3 ∧
        (m ^ (-(1 / 2 : ℝ)) = (2 * w K ^ (-(1 / 2 : ℝ)) + w K * m ^ (-(3 / 2 : ℝ))) / 3 ↔
          w K = m) :=
    fun K ↦ three_term_equidist_amgm (hw K) hm
  have hsum_le : ∑ _K : ι, m ^ (-(1 / 2 : ℝ)) ≤
      ∑ K : ι, (2 * w K ^ (-(1 / 2 : ℝ)) + w K * m ^ (-(3 / 2 : ℝ))) / 3 :=
    Finset.sum_le_sum fun K _ ↦ (hterm K).1
  have hsum_lhs : ∑ _K : ι, m ^ (-(1 / 2 : ℝ)) = N * m ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_rhs :
      ∑ K : ι, (2 * w K ^ (-(1 / 2 : ℝ)) + w K * m ^ (-(3 / 2 : ℝ))) / 3 =
        (2 * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) + N * m ^ (-(1 / 2 : ℝ))) / 3 := by
    have hσm : σ * m ^ (-(3 / 2 : ℝ)) = N * m ^ (-(1 / 2 : ℝ)) := by
      have hσ_eq : σ = N * m := by dsimp [m]; field_simp [hN.ne']
      rw [hσ_eq, mul_assoc]
      congr 1; nth_rw 1 [← Real.rpow_one m]; rw [← Real.rpow_add hm]; norm_num
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change (2 * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) + σ * m ^ (-(3 / 2 : ℝ))) / 3 = _
    rw [hσm]
  have htarget_eq : N ^ (3 / 2 : ℝ) * σ ^ (-(1 / 2 : ℝ)) = N * m ^ (-(1 / 2 : ℝ)) := by
    have hm_rpow : m ^ (-(1 / 2 : ℝ)) = σ ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 : ℝ) := by
      dsimp [m]
      rw [div_eq_mul_inv, Real.mul_rpow hσ.le (inv_nonneg.mpr hN.le),
        Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, neg_neg]
    have hNpow : N ^ (3 / 2 : ℝ) = N * N ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; norm_num
    rw [hm_rpow, hNpow]; ring
  rw [hsum_lhs, hsum_rhs] at hsum_le
  refine ⟨by rw [htarget_eq]; linarith, ?_⟩
  rw [htarget_eq]
  have heq_sum : N * m ^ (-(1 / 2 : ℝ)) = ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) ↔
      N * m ^ (-(1 / 2 : ℝ)) =
        (2 * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) + N * m ^ (-(1 / 2 : ℝ))) / 3 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq_sum, ← hsum_rhs, ← hsum_lhs,
    Finset.sum_eq_sum_iff_of_le (fun K _ ↦ (hterm K).1)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun K ↦ (hterm K).2

/-- Helper: elementwise alignment bound for Huang's meshing energy functional. -/
private theorem element_alignment_rpow_ge_and_eq_iff {d : ℕ} [NeZero d]
    {F_jac M_K : Matrix (Fin d) (Fin d) ℝ} (hF : 0 < F_jac.det) (hM : M_K.PosDef) :
    (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
        (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
      (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) ∧
    ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
        (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) =
      (F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) ↔
        IsElementAligned F_jac M_K) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hF_unit : IsUnit F_jac := F_jac.isUnit_iff_isUnit_det.mpr hF.ne'.isUnit
  obtain ⟨hG, hinv⟩ := posDef_congr_and_inv_eq hF_unit hM
  let C := F_jac⁻¹ * M_K⁻¹ * (F_jac⁻¹)ᵀ
  have hC : C.PosDef := by dsimp [C]; rw [hinv]; exact hG.inv
  have hCdet_pos : 0 < C.det := hC.det_pos
  have hp_pos : 0 < F_jac.det * M_K.det ^ (1 / 2 : ℝ) :=
    mul_pos hF (Real.rpow_pos_of_pos hM.det_pos _)
  have hC_det : C.det = (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) ^ (-2 : ℝ) := by
    have hG_det : (F_jacᵀ * M_K * F_jac).det = (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_pow,
        ← Real.rpow_natCast (M_K.det ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hM.det_pos.le]
      norm_num; ring
    dsimp [C]
    rw [hinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hG_det,
      ← Real.rpow_natCast (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_neg hp_pos.le]
    norm_num
  have hbase : (d : ℝ) * C.det ^ ((d : ℝ)⁻¹) ≤ C.trace := by
    have h' := mul_le_mul_of_nonneg_left (det_rpow_le_trace_div hC) hd_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h'
  have hexp_pos : 0 < (3 * (d : ℝ)) / 4 := by positivity
  have hlhs_eq : ((d : ℝ) * C.det ^ ((d : ℝ)⁻¹)) ^ ((3 * (d : ℝ)) / 4) =
      (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
        (F_jac.det * M_K.det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow hd_pos.le (Real.rpow_pos_of_pos hCdet_pos _).le,
      ← Real.rpow_mul hCdet_pos.le,
      show (d : ℝ)⁻¹ * (3 * (d : ℝ) / 4) = (3 / 4 : ℝ) by field_simp [hd_pos.ne']]
    rw [hC_det, ← Real.rpow_mul hp_pos.le]
    congr 2; norm_num
  refine ⟨?_, ?_⟩
  · rw [← hlhs_eq]
    exact Real.rpow_le_rpow (mul_pos hd_pos (Real.rpow_pos_of_pos hCdet_pos _)).le hbase
      hexp_pos.le
  · rw [← hlhs_eq]
    have hinj : ((d : ℝ) * C.det ^ ((d : ℝ)⁻¹)) ^ ((3 * (d : ℝ)) / 4) =
          C.trace ^ ((3 * (d : ℝ)) / 4) ↔ (d : ℝ) * C.det ^ ((d : ℝ)⁻¹) = C.trace :=
      ⟨fun he ↦ Real.rpow_left_injOn hexp_pos.ne'
        (mul_pos hd_pos (Real.rpow_pos_of_pos hCdet_pos _)).le hC.trace_pos.le he,
        fun he ↦ by rw [he]⟩
    rw [hinj, isElementAligned_iff]
    change (d : ℝ) * C.det ^ ((d : ℝ)⁻¹) = C.trace ↔ (d : ℝ)⁻¹ * C.trace = C.det ^ ((d : ℝ)⁻¹)
    constructor
    · intro h
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    · intro h
      change (d : ℝ)⁻¹ * C.trace = C.det ^ ((d : ℝ)⁻¹) at h
      rw [← h, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]

/-- Sharp lower bound and variational optimality characterization of Huang's meshing energy
functional: on a nonempty finite mesh with positive reference simplex volume $v_{\mathrm{ref}}$,
orientation-preserving affine maps ($\det F_K' > 0$), element volumes
$|K| = v_{\mathrm{ref}} \det F_K'$, and SPD metric tensors $\mathbb{M}_K$:
1. $\sigma_h > 0$;
2. $\frac{2}{3} d^{3d/4} v_{\mathrm{ref}}^{3/2} N^{3/2} \sigma_h^{-1/2} \le I_h$;
3. equality holds in (2) if and only if the mesh satisfies both equidistribution and alignment. -/
theorem meshingEnergyFunctional_ge_and_eq_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
    {v_ref : ℝ} (hv_ref : 0 < v_ref)
    {vol : ι → ℝ} {F_jac M : ι → Matrix (Fin d) (Fin d) ℝ}
    (hF_det : ∀ K, 0 < (F_jac K).det)
    (hvol : ∀ K, vol K = v_ref * (F_jac K).det)
    (hM : ∀ K, (M K).PosDef) :
    0 < meshSigma vol M ∧
      (2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
          (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ)) ≤
        meshingEnergyFunctional vol F_jac M ∧
      ((2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
          (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ)) =
          meshingEnergyFunctional vol F_jac M ↔
        IsEquidistributed vol M ∧ ∀ K : ι, IsElementAligned (F_jac K) (M K)) := by
  have hvol_pos : ∀ K, 0 < vol K := fun K ↦ hvol K ▸ mul_pos hv_ref (hF_det K)
  have hσ_pos : 0 < meshSigma vol M := meshSigma_pos hvol_pos hM
  let w : ι → ℝ := fun K ↦ vol K * Real.sqrt (M K).det
  have hw_pos : ∀ K, 0 < w K := fun K ↦ mul_pos (hvol_pos K) (Real.sqrt_pos.mpr (hM K).det_pos)
  have hw_rpow : ∀ K, w K = vol K * (M K).det ^ (1 / 2 : ℝ) := by
    intro K; simp [w, Real.sqrt_eq_rpow]
  have hmid_simp : ∀ K, vol K * (M K).det ^ (1 / 2 : ℝ) *
        ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) =
      v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) := by
    intro K
    have hp : (F_jac K).det * (M K).det ^ (1 / 2 : ℝ) = w K / v_ref := by
      rw [hw_rpow K, hvol K]; field_simp [hv_ref.ne']
    rw [← hw_rpow K, hp, div_eq_mul_inv,
      Real.mul_rpow (hw_pos K).le (inv_nonneg.mpr hv_ref.le),
      Real.inv_rpow hv_ref.le, ← Real.rpow_neg hv_ref.le, neg_neg]
    have hw_comb : w K * w K ^ (-(3 / 2 : ℝ)) = w K ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (w K)]; rw [← Real.rpow_add (hw_pos K)]; norm_num
    calc
      w K * (w K ^ (-(3 / 2 : ℝ)) * v_ref ^ (3 / 2 : ℝ))
        = v_ref ^ (3 / 2 : ℝ) * (w K * w K ^ (-(3 / 2 : ℝ))) := by ring
      _ = v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) := by rw [hw_comb]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let c₀ : ℝ := (2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let mid : ℝ := c₀ * ∑ K : ι, w K ^ (-(1 / 2 : ℝ))
  have hterm_scale : ∀ K : ι, w K * ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
        ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ))) =
      (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) := by
    intro K
    calc
      w K * ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
          ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)))
        = (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * (vol K * (M K).det ^ (1 / 2 : ℝ) *
            ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ))) := by
          rw [hw_rpow K]; ring
      _ = (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * (v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ))) := by
          rw [hmid_simp K]
      _ = (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) := by ring
  have hterm_w : ∀ K : ι,
      (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) ≤
        w K * ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) :=
    fun K ↦ hterm_scale K ▸
      mul_le_mul_of_nonneg_left (element_alignment_rpow_ge_and_eq_iff (hF_det K) (hM K)).1
        (hw_pos K).le
  have hterm_eq : ∀ K : ι,
      ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) * w K ^ (-(1 / 2 : ℝ)) =
        w K * ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4)) ↔
        IsElementAligned (F_jac K) (M K) := fun K ↦ by
    rw [← hterm_scale K, mul_right_inj' (hw_pos K).ne']
    exact (element_alignment_rpow_ge_and_eq_iff (hF_det K) (hM K)).2
  have hsum2 : ∑ K : ι, vol K * (M K).det ^ (1 / 2 : ℝ) *
        ((F_jac K).det * (M K).det ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) =
      v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ ↦ hmid_simp K
  have henergy_eq : meshingEnergyFunctional vol F_jac M =
      (1 / 3 : ℝ) * ∑ K : ι, w K *
          ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) +
        (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
          (v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ))) := by
    rw [meshingEnergyFunctional_def, hsum2]
    congr 2; exact Finset.sum_congr rfl fun K _ ↦ by rw [hw_rpow K]
  have hmid_split : mid = (1 / 3 : ℝ) * ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
        ∑ K : ι, w K ^ (-(1 / 2 : ℝ))) +
      (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
        (v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ))) := by
    dsimp [mid, c₀]; ring
  have hsum1 : (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
        ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) ≤
      ∑ K : ι, w K * ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K _ ↦ hterm_w K
  have halign_sum : mid ≤ meshingEnergyFunctional vol F_jac M ∧
      (mid = meshingEnergyFunctional vol F_jac M ↔
        ∀ K : ι, IsElementAligned (F_jac K) (M K)) := by
    refine ⟨by rw [hmid_split, henergy_eq]; linarith, ?_⟩
    rw [hmid_split, henergy_eq]
    have hsimp :
        ((1 / 3 : ℝ) * ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
            ∑ K : ι, w K ^ (-(1 / 2 : ℝ))) +
          (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
            (v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ))) =
        (1 / 3 : ℝ) * ∑ K : ι, w K *
            ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4) +
          (1 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) *
            (v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)))) ↔
        ((d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) * ∑ K : ι, w K ^ (-(1 / 2 : ℝ)) =
          ∑ K : ι, w K *
            ((F_jac K)⁻¹ * (M K)⁻¹ * ((F_jac K)⁻¹)ᵀ).trace ^ ((3 * (d : ℝ)) / 4)) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hsimp, Finset.mul_sum, Finset.sum_eq_sum_iff_of_le (fun K _ ↦ hterm_w K)]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' hterm_eq
  obtain ⟨hsigma_le, hsigma_eq⟩ := sum_rpow_neg_half_ge_and_eq_iff hw_pos
  have hσ_eq_sum : meshSigma vol M = ∑ K : ι, w K := by simp [meshSigma_def, w]
  let lhs : ℝ := (2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
    (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ))
  have hlhs_eq : lhs = c₀ * ((Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) *
      (∑ K : ι, w K) ^ (-(1 / 2 : ℝ))) := by
    dsimp [lhs, c₀]; rw [hσ_eq_sum]; ring
  have heq_equiv : (∀ K : ι, w K = (∑ K : ι, w K) / (Fintype.card ι : ℝ)) ↔
      IsEquidistributed vol M := by
    rw [isEquidistributed_iff, ← hσ_eq_sum]
    exact forall_congr' fun K ↦ by simp [w, mul_comm]
  have hequidist_step : lhs ≤ mid ∧ (lhs = mid ↔ IsEquidistributed vol M) := by
    rw [hlhs_eq]
    refine ⟨mul_le_mul_of_nonneg_left hsigma_le hc₀_pos.le, ?_⟩
    rw [mul_right_inj' hc₀_pos.ne']
    exact hsigma_eq.trans heq_equiv
  refine ⟨hσ_pos, le_trans hequidist_step.1 halign_sum.1, ?_⟩
  constructor
  · intro heq
    change lhs = meshingEnergyFunctional vol F_jac M at heq
    have hlhs_mid : lhs = mid := by linarith [hequidist_step.1, halign_sum.1, heq]
    have hmid_rhs : mid = meshingEnergyFunctional vol F_jac M := by
      linarith [hequidist_step.1, halign_sum.1, heq]
    exact ⟨hequidist_step.2.mp hlhs_mid, halign_sum.2.mp hmid_rhs⟩
  · rintro ⟨hequi, halign⟩
    exact (hequidist_step.2.mpr hequi).trans (halign_sum.2.mpr halign)

/-- Standalone inequality corollary of `meshingEnergyFunctional_ge_and_eq_iff`: Huang's meshing
energy functional is bounded below by the ideal equidistributed-and-aligned value. -/
theorem meshingEnergyFunctional_ge
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
    {v_ref : ℝ} (hv_ref : 0 < v_ref)
    {vol : ι → ℝ} {F_jac M : ι → Matrix (Fin d) (Fin d) ℝ}
    (hF_det : ∀ K, 0 < (F_jac K).det)
    (hvol : ∀ K, vol K = v_ref * (F_jac K).det)
    (hM : ∀ K, (M K).PosDef) :
    (2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ)) ≤
      meshingEnergyFunctional vol F_jac M :=
  (meshingEnergyFunctional_ge_and_eq_iff hv_ref hF_det hvol hM).2.1

/-- Standalone equality-characterization corollary of `meshingEnergyFunctional_ge_and_eq_iff`:
Huang's meshing energy functional attains its lower bound if and only if the mesh is both
equidistributed and aligned. -/
theorem meshingEnergyFunctional_eq_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
    {v_ref : ℝ} (hv_ref : 0 < v_ref)
    {vol : ι → ℝ} {F_jac M : ι → Matrix (Fin d) (Fin d) ℝ}
    (hF_det : ∀ K, 0 < (F_jac K).det)
    (hvol : ∀ K, vol K = v_ref * (F_jac K).det)
    (hM : ∀ K, (M K).PosDef) :
    (2 / 3 : ℝ) * (d : ℝ) ^ ((3 * (d : ℝ)) / 4) * v_ref ^ (3 / 2 : ℝ) *
        (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ)) =
        meshingEnergyFunctional vol F_jac M ↔
      IsEquidistributed vol M ∧ ∀ K : ι, IsElementAligned (F_jac K) (M K) :=
  (meshingEnergyFunctional_ge_and_eq_iff hv_ref hF_det hvol hM).2.2

/-- Non-degenerate 2D anisotropic benchmark verifying joint satisfiability and attainment of the
global minimum of `meshingEnergyFunctional`: on two elements with anisotropic metrics
$M_0 = \mathrm{diag}(1, 4)$, $M_1 = \mathrm{diag}(4, 9)$ and aligned Jacobians
$F_0 = \mathrm{diag}(2, 1)$, $F_1 = \mathrm{diag}(1, 2/3)$ (equal metric volume
$\sqrt{\det M_K}\, |K| = 2$, $v_{\mathrm{ref}} = 1/2$), the energy attains its exact lower bound. -/
theorem meshingEnergyFunctional_anisotropicBenchmark :
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, 4], Matrix.diagonal ![4, 9]]
    let F_jac : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, (2 : ℝ) / 3]]
    let vol : Fin 2 → ℝ := fun K ↦ (1 / 2 : ℝ) * (F_jac K).det
    IsEquidistributed vol M ∧
      (∀ K, IsElementAligned (F_jac K) (M K)) ∧
      meshingEnergyFunctional vol F_jac M =
        (2 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          (2 : ℝ) ^ (3 / 2 : ℝ) * (meshSigma vol M) ^ (-(1 / 2 : ℝ)) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![1, 4], Matrix.diagonal ![4, 9]]
  let F_jac : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, (2 : ℝ) / 3]]
  let vol : Fin 2 → ℝ := fun K ↦ (1 / 2 : ℝ) * (F_jac K).det
  have hM : ∀ K, (M K).PosDef := fun K ↦ by
    fin_cases K <;> apply Matrix.PosDef.diagonal <;> intro i <;> fin_cases i <;> norm_num
  have hF_det : ∀ K, 0 < (F_jac K).det := fun K ↦ by
    fin_cases K <;> (dsimp [F_jac]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num)
  have hvol : ∀ K, vol K = (1 / 2 : ℝ) * (F_jac K).det := fun _ ↦ rfl
  have hF_unit : ∀ K, IsUnit (F_jac K) := fun K ↦
    (F_jac K).isUnit_iff_isUnit_det.mpr (hF_det K).ne'.isUnit
  have halign : ∀ K, IsElementAligned (F_jac K) (M K) := fun K ↦ by
    rw [isElementAligned_iff_exists_congr_eq_smul_one (hF_unit K) (hM K)]
    refine ⟨4, by norm_num, ?_⟩
    fin_cases K <;> (
      dsimp [F_jac, M]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp [Matrix.diagonal, Matrix.one_apply]; norm_num))
  have hw0 : Real.sqrt (M 0).det * vol 0 = 2 := by
    have hM0 : (M 0).det = 4 := by
      dsimp [M]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hF0 : (F_jac 0).det = 2 := by
      dsimp [F_jac]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    dsimp [vol]
    rw [hM0, hF0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hw1 : Real.sqrt (M 1).det * vol 1 = 2 := by
    have hM1 : (M 1).det = 36 := by
      dsimp [M]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hF1 : (F_jac 1).det = (2 : ℝ) / 3 := by
      dsimp [F_jac]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    dsimp [vol]
    rw [hM1, hF1, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hequi : IsEquidistributed vol M := by
    have hsig : meshSigma vol M = 4 := by
      rw [meshSigma_def, Fin.sum_univ_two, mul_comm (vol 0), mul_comm (vol 1), hw0, hw1]
      norm_num
    intro K
    rw [hsig, Fintype.card_fin]
    fin_cases K
    · change Real.sqrt (M 0).det * vol 0 = 4 / (2 : ℝ); rw [hw0]; norm_num
    · change Real.sqrt (M 1).det * vol 1 = 4 / (2 : ℝ); rw [hw1]; norm_num
  have heq :=
    ((meshingEnergyFunctional_ge_and_eq_iff (by norm_num : (0 : ℝ) < 1 / 2) hF_det hvol hM).2.2).mpr
      ⟨hequi, halign⟩
  refine ⟨hequi, halign, ?_⟩
  convert heq.symm using 2
  norm_num

end Papers.arxiv_2502_09754
