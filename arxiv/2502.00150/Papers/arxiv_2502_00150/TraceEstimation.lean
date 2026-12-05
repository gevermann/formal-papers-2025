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

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.SaddlePoint.Inertia
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_00150.ExpectedInformationGain

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Evaluating the EIG Criterion via Trace Estimation, SLQ, Inertia, and XNysTrace

This module formalizes Section 2 (`\subsubsection*{Matrix functions}`, lines 280–311) and Section 4
(`\label{sec:preclanc}`, lines 1–107) of Alexanderian, Díaz, Rao, and Saibaba (`arXiv:2502.00150`):

- **Log-determinant as trace of `absLog`** (`2back.tex:293-311`): for any nonsingular real
  symmetric (`IsHermitian`) matrix `E`, `B := CFC.sqrt (E * E) = cfc (abs : ℝ → ℝ) E` is positive
  definite, `Real.log B.det = (cfc Real.log B).trace = Real.log |E.det|`, and
  `Real.log |E.det| = (cfc absLog E).trace = Matrix.traceSpectralFun absLog ⟨E, hE.isSelfAdjoint⟩`
  where `absLog x := Real.log |x|`.
- **Trace-of-matrix-function EIG formulations** (`4eval.tex:8-24`): expression of
  `M.wcCriterion` (up to additive data-independent constants) as `(cfc f E).trace` for the
  preconditioned formulation `E = I + A Aᵀ`, the unpreconditioned formulation
  `E = \Gamma_{\mathrm{post}}^{-1}`, Saddle-Point Formulation I (`E = W_I`), and Saddle-Point
  Formulation II (`E = W_{II}`).
- **Sylvester inertia of `W_I` and `W_{II}`** (`4eval.tex:21-22`): invertibility of `W_I` and
  `W_{II}`, exact inertia `((nT + 1) * dS + (nT + 1) * ns, (nT + 1) * dS, 0)` of `W_I`, and exact
  inertia `((nT + 1) * dS, (nT + 1) * dS, 0)` of `W_{II}`.
- **Hutchinson estimator and Stochastic Lanczos Quadrature (SLQ)** (`4eval.tex:31-53`):
  Rademacher unbiasedness, exact variance, and Hanson–Wright tail bound for
  `eigHutchinsonEst` / `eigHutchinsonSampleEst`; SLQ estimators `slqSingleEst` and `slqSampleEst`,
  norm-squared identity `‖z‖₂² = d` for Rademacher probes, exact polynomial quadrature of degree
  `< 2 * m` (`slqSingleEst_poly_eq_quadForm`), and unbiasedness of `slqSampleEst` on polynomials
  of degree `< 2 * m`.
- **Nyström approximation and `XNysTrace`** (`4eval.tex:67-88`): positive semidefiniteness of
  `\Psi := \log(I + A Aᵀ)`, Nyström approximation `\Psi⟨X⟩ = (\Psi X)(Xᵀ \Psi X)⁺ (\Psi X)ᵀ`
  with symmetry, positive semidefiniteness, Loewner upper bound `\Psi⟨X⟩ ≤ \Psi`, trace bounds,
  column reproduction `\Psi⟨X⟩ X = \Psi X`, exact recovery when `rank(Xᵀ \Psi X) = rank(\Psi)`,
  leave-one-out orthogonal residuals `\nu_j` satisfying `\Omega_{-j}ᵀ \nu_j = 0`, and
  nonnegativity of `xNysTraceEst \Psi \Omega`.

## Source correspondence

- `2back.tex` (`\subsubsection*{Matrix functions}`):
  - `absLog`, `cfc_sqrt_mul_self_eq_cfc_abs`, `posDef_cfc_abs_of_det_ne_zero`,
    `det_cfc_abs_eq_abs_det`, `log_det_cfc_abs_eq`, `log_abs_det_eq_trace_cfc_absLog`,
    `log_abs_det_eq_traceSpectralFun_absLog`.
- `4eval.tex`:
  - Trace formulations: `LinearGaussianAssimilation.wcCriterion_eq_trace_precond`,
    `LinearGaussianAssimilation.wcCriterion_eq_trace_unprecond`,
    `LinearGaussianAssimilation.wcCriterion_eq_trace_saddleI`,
    `LinearGaussianAssimilation.wcCriterion_eq_trace_saddleII`.
  - Sylvester inertia: `LinearGaussianAssimilation.isUnit_saddleMatrixI`,
    `LinearGaussianAssimilation.isUnit_saddleMatrixII`,
    `LinearGaussianAssimilation.matrixInertia_saddleMatrixI`,
    `LinearGaussianAssimilation.matrixInertia_saddleMatrixII`.
  - Hutchinson and SLQ: `eigHutchinsonEst`, `eigHutchinsonSampleEst`,
    `integral_eigHutchinsonEst_eq_trace_rademacher`, `variance_eigHutchinsonEst_rademacher`,
    `measureReal_abs_eigHutchinsonSampleEst_sub_trace_ge_le_rademacher`, `slqSingleEst`,
    `slqSampleEst`, `rademacher_norm_sq_eq_card`, `slqSingleEst_poly_eq_quadForm`,
    `slqSampleEst_poly_eq_hutchinsonSampleEst`, `integral_slqSampleEst_poly_eq_trace_rademacher`.
  - Nyström and `XNysTrace`: `LinearGaussianAssimilation.wcPrecondPsi`,
    `LinearGaussianAssimilation.posSemidef_wcPrecondPsi`, `nystromMatrixApprox`,
    `posSemidef_nystromMatrixApprox`, `nystromMatrixApprox_le`, `nystromMatrixApprox_mul_self`,
    `nystromMatrixApprox_eq_self_of_rank_eq`, `leaveOneOutCols`, `xTraceOrthResidual`,
    `xTraceOrthResidual_orth`, `xNysTraceEst`, `xNysTraceEst_nonneg`.

## Formalization Notes

- In `4eval.tex` line 21, the SP-I trace formulation prints `\phi_{\mathrm{EIG}} = \tr f(W_I) + C_I`
  with `C_I = \log\det(\Gamma_R)`; as in `3eig.tex` line 148, the exact identity is
  `\phi_{\mathrm{EIG}} = \tr(\widetilde{\log}(W_I)) - C_I` (`wcCriterion_eq_trace_saddleI`).
- In `4eval.tex` line 21, the paper states that `W_I` has `2 N_d` positive and `N_m` negative
  eigenvalues, where `N_d = (n_T + 1) d_S` and `N_m = (n_T + 1) n_s`. From the congruence
  factorization `W_I = L_I \mathrm{blkdiag}(\Gamma_{\mathrm{mod}}, \Gamma_R,
  -\Gamma_{\mathrm{post}}^{-1}) L_Iᵀ` (`saddleMatrixI_congruence`), `W_I` actually has
  `N_d + N_m` positive and `N_d` negative eigenvalues (`matrixInertia_saddleMatrixI`).
-/

public section

noncomputable section

open MeasureTheory Polynomial ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2502_00150

/-! ### Section 1: Matrix Functions and `log |det E| = tr(absLog E)` (`2back.tex:280-311`) -/

section MatrixFunctions

/-- Scalar logarithm of the absolute value `\widetilde{\log}(x) := \log |x|` used to express
`\log|\det E|` as a matrix trace for nonsingular symmetric matrices `E` (`2back.tex:299`). -/
def absLog (x : ℝ) : ℝ := Real.log |x|

theorem absLog_def : absLog = fun x : ℝ ↦ Real.log |x| := by rfl

@[simp, grind =]
theorem absLog_apply (x : ℝ) : absLog x = Real.log |x| := by rfl

/-- For any real positive-definite matrix `P`, `\log\det(P) = \tr(\log(P))`. -/
theorem log_det_eq_trace_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    Real.log P.det = (cfc Real.log P).trace := by
  have hHerm : P.IsHermitian := hP.isHermitian
  have hEigPos : ∀ i : ι, hHerm.eigenvalues i ≠ 0 :=
    fun i ↦ (hP.eigenvalues_pos i).ne'
  rw [hHerm.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ ↦ hEigPos i), hHerm.trace_cfc Real.log]
  simp

/-- For any real symmetric matrix `E`, `B := (E^2)^{1/2} = \mathrm{cfc}(|\cdot|, E)`
(`2back.tex:310`). -/
theorem cfc_sqrt_mul_self_eq_cfc_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) :
    CFC.sqrt (E * E) = cfc (abs : ℝ → ℝ) E := by
  have hsq : E * E = (cfc (abs : ℝ → ℝ) E) ^ 2 := by
    have hmul : cfc (abs : ℝ → ℝ) E * cfc (abs : ℝ → ℝ) E =
        cfc (fun x : ℝ ↦ |x| * |x|) E :=
      (cfc_mul (abs : ℝ → ℝ) (abs : ℝ → ℝ) E
        (E.finite_real_spectrum.continuousOn _)
        (E.finite_real_spectrum.continuousOn _)).symm
    have hsq_fun : cfc (fun x : ℝ ↦ |x| * |x|) E = cfc (fun x : ℝ ↦ x ^ 2) E :=
      cfc_congr fun x _ ↦ by rw [← sq, sq_abs]
    rw [sq, hmul, hsq_fun, cfc_pow_id E 2 hE.isSelfAdjoint, sq]
  have hnonneg : (0 : Matrix ι ι ℝ) ≤ cfc (abs : ℝ → ℝ) E := by
    refine cfc_nonneg (R := ℝ) (a := E) fun x _ ↦ abs_nonneg x
  rw [hsq]
  exact CFC.sqrt_sq (cfc (abs : ℝ → ℝ) E) hnonneg

/-- For a nonsingular real symmetric matrix `E`, `B = \mathrm{cfc}(|\cdot|, E)` is positive
definite (`2back.tex:309-310`). -/
theorem posDef_cfc_abs_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) (hdet : E.det ≠ 0) :
    (cfc (abs : ℝ → ℝ) E).PosDef := by
  have hEigNe : ∀ i : ι, hE.eigenvalues i ≠ 0 := by
    have hprod : (∏ i : ι, hE.eigenvalues i) ≠ 0 := by
      simpa [hE.det_eq_prod_eigenvalues] using hdet
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hdiag : (Matrix.diagonal (fun i : ι ↦ |hE.eigenvalues i|)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ abs_pos.mpr (hEigNe i)
  have hU : Function.Injective (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec := by
    intro x y hxy
    have hUU : (hE.eigenvectorUnitary : Matrix ι ι ℝ) *
        (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
        ← Unitary.coe_star]
      exact Unitary.coe_mul_star_self hE.eigenvectorUnitary
    have h := congrArg ((hE.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] using h
  have hcfc : cfc (abs : ℝ → ℝ) E =
      (hE.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i : ι ↦ |hE.eigenvalues i|) *
        (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [hE.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def]
  rw [hcfc]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hdiag.conjTranspose_mul_mul_same hU

/-- For any real symmetric matrix `E`, `\det(\mathrm{cfc}(|\cdot|, E)) = |\det E|`. -/
theorem det_cfc_abs_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) :
    (cfc (abs : ℝ → ℝ) E).det = |E.det| := by
  have hcfc : cfc (abs : ℝ → ℝ) E =
      (hE.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i : ι ↦ |hE.eigenvalues i|) *
        (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    rw [hE.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp [Matrix.star_eq_conjTranspose, Function.comp_def]
  have hU : (hE.eigenvectorUnitary : Matrix ι ι ℝ).det *
      (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
      Unitary.coe_mul_star_self hE.eigenvectorUnitary, Matrix.det_one]
  rw [hcfc, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.diagonal _).det _,
    ← mul_assoc, hU, one_mul, Matrix.det_diagonal, hE.det_eq_prod_eigenvalues]
  simp [Finset.abs_prod]

/-- Intermediate identity `\log\det(B) = \tr(\log(B)) = \log|\det E|` for
`B = \mathrm{cfc}(|\cdot|, E)` (`2back.tex:307-310`). -/
theorem log_det_cfc_abs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) (hdet : E.det ≠ 0) :
    Real.log (cfc (abs : ℝ → ℝ) E).det = (cfc Real.log (cfc (abs : ℝ → ℝ) E)).trace ∧
      Real.log (cfc (abs : ℝ → ℝ) E).det = Real.log |E.det| := by
  have hB := posDef_cfc_abs_of_det_ne_zero hE hdet
  exact ⟨log_det_eq_trace_cfc_log hB, congrArg Real.log (det_cfc_abs_eq_abs_det hE)⟩

/-- **Proposition (`2back.tex:293-300`)**: for any nonsingular real symmetric matrix `E`,
`\log|\det E| = \tr(\widetilde{\log}(E))`. -/
theorem log_abs_det_eq_trace_cfc_absLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) (hdet : E.det ≠ 0) :
    Real.log |E.det| = (cfc absLog E).trace := by
  have hUnitE : IsUnit E := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hcomp : cfc Real.log (cfc (abs : ℝ → ℝ) E) = cfc absLog E := by
    rw [← cfc_comp' Real.log (abs : ℝ → ℝ) E
      (ContinuousOn.mono (by fun_prop) (by
        rintro y ⟨x, hx, rfl⟩
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0] at hx
          exact (spectrum.zero_notMem_iff ℝ).mpr hUnitE hx
        exact abs_ne_zero.mpr hx0))
      (E.finite_real_spectrum.continuousOn _) hE.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ rfl
  have hB := log_det_cfc_abs_eq hE hdet
  rw [← hB.2, hB.1, hcomp]

/-- `Matrix.traceSpectralFun` version of `log_abs_det_eq_trace_cfc_absLog`. -/
theorem log_abs_det_eq_traceSpectralFun_absLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) (hdet : E.det ≠ 0) :
    Real.log |E.det| = Matrix.traceSpectralFun absLog ⟨E, hE.isSelfAdjoint⟩ := by
  rw [log_abs_det_eq_trace_cfc_absLog hE hdet, Matrix.traceSpectralFun_def]

end MatrixFunctions

/-! ### Section 2: Trace-of-Matrix-Function Formulations of EIG (`4eval.tex:8-24`) -/

namespace LinearGaussianAssimilation

section TraceFormulations

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- The preconditioned matrix `I + A Aᵀ` is positive definite. -/
theorem posDef_one_add_precondObsMatrix_mul_transpose :
    (1 + M.precondObsMatrix * M.precondObsMatrixᵀ).PosDef := by
  have hpsd : (M.precondObsMatrix * M.precondObsMatrixᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M.precondObsMatrix
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- **Preconditioned trace formulation (`4eval.tex:12-14`)**:
`\phi_{\mathrm{EIG}} = \tr(\log(I + A Aᵀ))`. -/
theorem wcCriterion_eq_trace_precond :
    M.wcCriterion =
      (cfc Real.log (1 + M.precondObsMatrix * M.precondObsMatrixᵀ)).trace := by
  rw [M.wcCriterion_eq_log_det_one_add_mul_transpose,
    log_det_eq_trace_cfc_log M.posDef_one_add_precondObsMatrix_mul_transpose]

/-- **Unpreconditioned trace formulation (`4eval.tex:16-18`)**:
`\phi_{\mathrm{EIG}} = \tr(\log(\Gamma_{\mathrm{post}}^{-1})) + C_U`. -/
theorem wcCriterion_eq_trace_unprecond :
    M.wcCriterion = (cfc Real.log M.wcPostPrecision).trace + M.unprecondConst := by
  rw [M.wcCriterion_def, Matrix.det_mul,
    Real.log_mul M.posDef_priorCov.det_pos.ne' M.posDef_wcPostPrecision.det_pos.ne',
    log_det_eq_trace_cfc_log M.posDef_wcPostPrecision, M.unprecondConst_def, add_comm]

/-- Nonvanishing determinant of the `3 × 3` saddle-point matrix `W_I` (`4eval.tex:21`). -/
theorem saddleMatrixI_det_ne_zero : M.saddleMatrixI.det ≠ 0 := by
  have habs : 0 < |M.saddleMatrixI.det| := by
    rw [M.abs_det_saddleMatrixI]
    exact mul_pos (mul_pos M.posDef_modCov.det_pos M.posDef_measCov.det_pos)
      M.posDef_wcPostPrecision.det_pos
  exact abs_pos.mp habs

/-- Invertibility of the `3 × 3` saddle-point matrix `W_I` (`4eval.tex:21`). -/
theorem isUnit_saddleMatrixI : IsUnit M.saddleMatrixI :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr M.saddleMatrixI_det_ne_zero)

/-- **Corrected SP-I trace formulation (`4eval.tex:19-21`)**:
`\phi_{\mathrm{EIG}} = \tr(\widetilde{\log}(W_I)) - C_I` with `C_I = \log\det(\Gamma_R)`. -/
theorem wcCriterion_eq_trace_saddleI :
    M.wcCriterion = (cfc absLog M.saddleMatrixI).trace - M.saddleConstI := by
  rw [M.wcCriterion_eq_saddleI,
    log_abs_det_eq_trace_cfc_absLog M.isHermitian_saddleMatrixI M.saddleMatrixI_det_ne_zero]

/-- Nonvanishing determinant of the `2 × 2` saddle-point matrix `W_{II}` (`4eval.tex:22`). -/
theorem saddleMatrixII_det_ne_zero : M.saddleMatrixII.det ≠ 0 := by
  have habs : 0 < |M.saddleMatrixII.det| := by
    rw [M.abs_det_saddleMatrixII]
    exact mul_pos M.posDef_modCov.det_pos M.posDef_wcPostPrecision.det_pos
  exact abs_pos.mp habs

/-- Invertibility of the `2 × 2` saddle-point matrix `W_{II}` (`4eval.tex:22`). -/
theorem isUnit_saddleMatrixII : IsUnit M.saddleMatrixII :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr M.saddleMatrixII_det_ne_zero)

/-- **SP-II trace formulation (`4eval.tex:22`)**:
`\phi_{\mathrm{EIG}} = \tr(\widetilde{\log}(W_{II}))`. -/
theorem wcCriterion_eq_trace_saddleII :
    M.wcCriterion = (cfc absLog M.saddleMatrixII).trace := by
  rw [M.wcCriterion_eq_saddleII,
    log_abs_det_eq_trace_cfc_absLog M.isHermitian_saddleMatrixII M.saddleMatrixII_det_ne_zero]

end TraceFormulations

/-! ### Section 3: Sylvester Inertia of `W_I` and `W_{II}` (`4eval.tex:21-22`) -/

section InertiaFormulations

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- Invertibility of the lower-triangular block congruence factor `L_I` of `W_I`. -/
theorem isUnit_saddleFactorI : IsUnit M.saddleFactorI := by
  rw [M.saddleFactorI_def, Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  exact ⟨isUnit_one, isUnit_one, isUnit_one⟩

/-- Invertibility of the lower-triangular block congruence factor `L_{II}` of `W_{II}`. -/
theorem isUnit_saddleFactorII : IsUnit M.saddleFactorII := by
  rw [M.saddleFactorII_def, Matrix.isUnit_fromBlocks_zero₁₂]
  exact ⟨isUnit_one, isUnit_one⟩

/-- **Sylvester inertia of `W_I` (corrected `4eval.tex:21`)**: `W_I` has
`N_d + N_m = (nT + 1) * dS + (nT + 1) * ns` positive eigenvalues, `N_d = (nT + 1) * dS` negative
eigenvalues, and `0` zero eigenvalues. -/
theorem matrixInertia_saddleMatrixI :
    Matrix.matrixInertia M.isHermitian_saddleMatrixI =
      ((nT + 1) * dS + (nT + 1) * ns, (nT + 1) * dS, 0) := by
  let D12 := Matrix.fromBlocks M.modCov 0 0 M.measCov
  let D := Matrix.fromBlocks D12 0 0 (-M.wcPostPrecision)
  have hD12_herm : D12.IsHermitian :=
    Matrix.IsHermitian.fromBlocks M.posDef_modCov.isHermitian Matrix.conjTranspose_zero
      M.posDef_measCov.isHermitian
  have hneg_herm : (-M.wcPostPrecision).IsHermitian := M.posDef_wcPostPrecision.isHermitian.neg
  have hD_herm : D.IsHermitian :=
    Matrix.IsHermitian.fromBlocks hD12_herm Matrix.conjTranspose_zero hneg_herm
  have hD_eq :
      Matrix.fromBlocks3 M.modCov 0 0 0 M.measCov 0 0 0 (-M.wcPostPrecision) = D := by
    rw [Matrix.fromBlocks3_def, Matrix.fromRows_zero, Matrix.fromCols_zero]
  have hcong : M.saddleMatrixI = M.saddleFactorI * D * M.saddleFactorIᵀ := by
    rw [← hD_eq]
    exact M.saddleMatrixI_congruence
  have hLDL_herm : (M.saddleFactorI * D * M.saddleFactorIᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose M.saddleFactorI hD_herm
  have hmod_in :
      Matrix.matrixInertia M.posDef_modCov.isHermitian = ((nT + 1) * dS, 0, 0) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (Matrix.matrixInertia_eq_card_iff_posDef M.posDef_modCov.isHermitian).mpr M.posDef_modCov
  have hmeas_in :
      Matrix.matrixInertia M.posDef_measCov.isHermitian = ((nT + 1) * ns, 0, 0) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (Matrix.matrixInertia_eq_card_iff_posDef M.posDef_measCov.isHermitian).mpr M.posDef_measCov
  have hneg_in : Matrix.matrixInertia hneg_herm = (0, (nT + 1) * dS, 0) := by
    have hneg_pd : (-(-M.wcPostPrecision)).PosDef := by
      simpa only [neg_neg] using M.posDef_wcPostPrecision
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Matrix.matrixInertia_eq_zero_card_of_neg_posDef hneg_herm hneg_pd
  rw [Matrix.matrixInertia_eq_iff] at hmod_in hmeas_in hneg_in
  rw [Matrix.matrixInertia_congr hcong M.isHermitian_saddleMatrixI hLDL_herm,
    Matrix.matrixInertia_mul_mul_transpose hD_herm M.isUnit_saddleFactorI hLDL_herm,
    Matrix.matrixInertia_fromBlocks_zero hD12_herm hneg_herm hD_herm]
  have hD12_in :=
    Matrix.matrixInertia_fromBlocks_zero M.posDef_modCov.isHermitian
      M.posDef_measCov.isHermitian hD12_herm
  rw [Matrix.matrixInertia_eq_iff] at hD12_in
  rw [hD12_in.1, hD12_in.2.1, hD12_in.2.2,
    hmod_in.1, hmod_in.2.1, hmod_in.2.2,
    hmeas_in.1, hmeas_in.2.1, hmeas_in.2.2,
    hneg_in.1, hneg_in.2.1, hneg_in.2.2]
  simp

theorem posEigCount_saddleMatrixI :
    Matrix.posEigCount M.isHermitian_saddleMatrixI = (nT + 1) * dS + (nT + 1) * ns := by
  have h := congrArg Prod.fst M.matrixInertia_saddleMatrixI
  simpa using h

theorem negEigCount_saddleMatrixI :
    Matrix.negEigCount M.isHermitian_saddleMatrixI = (nT + 1) * dS := by
  have h := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) M.matrixInertia_saddleMatrixI
  simpa using h

/-- **Sylvester inertia of `W_{II}` (`4eval.tex:22`)**: `W_{II}` has `N_d = (nT + 1) * dS`
positive eigenvalues, `N_d = (nT + 1) * dS` negative eigenvalues, and `0` zero eigenvalues. -/
theorem matrixInertia_saddleMatrixII :
    Matrix.matrixInertia M.isHermitian_saddleMatrixII =
      ((nT + 1) * dS, (nT + 1) * dS, 0) := by
  let D := Matrix.fromBlocks M.modCov 0 0 (-M.wcPostPrecision)
  have hneg_herm : (-M.wcPostPrecision).IsHermitian := M.posDef_wcPostPrecision.isHermitian.neg
  have hD_herm : D.IsHermitian :=
    Matrix.IsHermitian.fromBlocks M.posDef_modCov.isHermitian Matrix.conjTranspose_zero hneg_herm
  have hLDL_herm : (M.saddleFactorII * D * M.saddleFactorIIᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose M.saddleFactorII hD_herm
  have hmod_in :
      Matrix.matrixInertia M.posDef_modCov.isHermitian = ((nT + 1) * dS, 0, 0) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (Matrix.matrixInertia_eq_card_iff_posDef M.posDef_modCov.isHermitian).mpr M.posDef_modCov
  have hneg_in : Matrix.matrixInertia hneg_herm = (0, (nT + 1) * dS, 0) := by
    have hneg_pd : (-(-M.wcPostPrecision)).PosDef := by
      simpa only [neg_neg] using M.posDef_wcPostPrecision
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Matrix.matrixInertia_eq_zero_card_of_neg_posDef hneg_herm hneg_pd
  rw [Matrix.matrixInertia_eq_iff] at hmod_in hneg_in
  rw [Matrix.matrixInertia_congr M.saddleMatrixII_congruence
      M.isHermitian_saddleMatrixII hLDL_herm,
    Matrix.matrixInertia_mul_mul_transpose hD_herm M.isUnit_saddleFactorII hLDL_herm,
    Matrix.matrixInertia_fromBlocks_zero M.posDef_modCov.isHermitian hneg_herm hD_herm,
    hmod_in.1, hmod_in.2.1, hmod_in.2.2,
    hneg_in.1, hneg_in.2.1, hneg_in.2.2]
  simp

theorem posEigCount_saddleMatrixII :
    Matrix.posEigCount M.isHermitian_saddleMatrixII = (nT + 1) * dS := by
  have h := congrArg Prod.fst M.matrixInertia_saddleMatrixII
  simpa using h

theorem negEigCount_saddleMatrixII :
    Matrix.negEigCount M.isHermitian_saddleMatrixII = (nT + 1) * dS := by
  have h := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) M.matrixInertia_saddleMatrixII
  simpa using h

end InertiaFormulations

end LinearGaussianAssimilation

/-! ### Section 4: Hutchinson Estimator and Stochastic Lanczos Quadrature (`4eval.tex:31-53`) -/

section HutchinsonAndSLQ

/-- Single-sample Hutchinson estimator `zᵀ f(E) z` for `\tr(f(E))` (`4eval.tex:33`). -/
def eigHutchinsonEst {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (z : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.hutchinsonEst (cfc f E) z ω

theorem eigHutchinsonEst_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (z : ι → Ω → ℝ) :
    eigHutchinsonEst f E z = fun ω ↦ ProbabilityTheory.hutchinsonEst (cfc f E) z ω := by
  rfl

@[simp, grind =]
theorem eigHutchinsonEst_apply {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (z : ι → Ω → ℝ) (ω : Ω) :
    eigHutchinsonEst f E z ω = ProbabilityTheory.hutchinsonEst (cfc f E) z ω := by
  rfl

/-- Multi-sample Hutchinson estimator `N⁻¹ ∑_{ℓ=1}^N z_ℓᵀ f(E) z_ℓ` (`4eval.tex:33`). -/
def eigHutchinsonSampleEst {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (N : ℕ) (z : Fin N → ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.hutchinsonSampleEst (cfc f E) N z ω

theorem eigHutchinsonSampleEst_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (N : ℕ) (z : Fin N → ι → Ω → ℝ) :
    eigHutchinsonSampleEst f E N z =
      fun ω ↦ ProbabilityTheory.hutchinsonSampleEst (cfc f E) N z ω := by
  rfl

@[simp, grind =]
theorem eigHutchinsonSampleEst_apply {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (N : ℕ) (z : Fin N → ι → Ω → ℝ) (ω : Ω) :
    eigHutchinsonSampleEst f E N z ω =
      ProbabilityTheory.hutchinsonSampleEst (cfc f E) N z ω := by
  rfl

@[grind =]
theorem eigHutchinsonSampleEst_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (z : Fin 0 → ι → Ω → ℝ) (ω : Ω) :
    eigHutchinsonSampleEst f E 0 z ω = 0 := by
  simp [eigHutchinsonSampleEst_apply]

@[grind =]
theorem eigHutchinsonSampleEst_one {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (E : Matrix ι ι ℝ) (z : Fin 1 → ι → Ω → ℝ) (ω : Ω) :
    eigHutchinsonSampleEst f E 1 z ω = eigHutchinsonEst f E (z 0) ω := by
  simp [eigHutchinsonSampleEst_apply, eigHutchinsonEst_apply]

/-- Unbiasedness of the single-sample Rademacher Hutchinson estimator for `\tr(f(E))`. -/
theorem integral_eigHutchinsonEst_eq_trace_rademacher {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} (f : ℝ → ℝ) (E : Matrix ι ι ℝ)
    {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, eigHutchinsonEst f E z ω ∂P = (cfc f E).trace := by
  simp_rw [eigHutchinsonEst_apply]
  exact ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher (cfc f E) hindep hz

/-- Unbiasedness of the `N`-sample Rademacher Hutchinson estimator (`N > 0`) for `\tr(f(E))`. -/
theorem integral_eigHutchinsonSampleEst_eq_trace_rademacher {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} (f : ℝ → ℝ) (E : Matrix ι ι ℝ)
    {N : ℕ} (hN : 0 < N) {z : Fin N → ι → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N × ι ↦ z p.1 p.2) P)
    (hz : ∀ ℓ i, HasLaw (z ℓ i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, eigHutchinsonSampleEst f E N z ω ∂P = (cfc f E).trace := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hint_single : ∀ ℓ : Fin N, Integrable (eigHutchinsonEst f E (z ℓ)) P := by
    intro ℓ
    have hbound : ∀ᵐ ω ∂P, ∀ i : ι, z ℓ i ω = 1 ∨ z ℓ i ω = -1 :=
      ae_all_iff.mpr fun i ↦
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz ℓ i).map_eq
    have hmeas : AEMeasurable (eigHutchinsonEst f E (z ℓ)) P := by
      rw [eigHutchinsonEst_def]
      simp_rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          ((hz ℓ i).aemeasurable.const_mul (cfc f E i j)).mul (hz ℓ j).aemeasurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∑ i : ι, ∑ j : ι, |(cfc f E) i j|) (hbound.mono fun ω hω ↦ ?_)
    simp_rw [eigHutchinsonEst_apply, ProbabilityTheory.hutchinsonEst_def,
      ProbabilityTheory.quadForm_def, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hi : |z ℓ i ω| = 1 := by rcases hω i with h | h <;> simp [h]
    have hj : |z ℓ j ω| = 1 := by rcases hω j with h | h <;> simp [h]
    simp [abs_mul, hi, hj]
  have hfun : (fun ω ↦ eigHutchinsonSampleEst f E N z ω) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ ℓ : Fin N, eigHutchinsonEst f E (z ℓ) ω := by
    funext ω
    simp [eigHutchinsonSampleEst_apply, ProbabilityTheory.hutchinsonSampleEst_def,
      eigHutchinsonEst_apply]
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun ℓ _ ↦ hint_single ℓ)]
  have hsingle (ℓ : Fin N) : ∫ ω, eigHutchinsonEst f E (z ℓ) ω ∂P = (cfc f E).trace :=
    integral_eigHutchinsonEst_eq_trace_rademacher f E
      (hindep.precomp (g := fun i ↦ (ℓ, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hz ℓ)
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Exact variance of the Rademacher Hutchinson estimator for `f(E)`. -/
theorem variance_eigHutchinsonEst_rademacher {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} (f : ℝ → ℝ) (E : Matrix ι ι ℝ)
    {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    variance (eigHutchinsonEst f E z) P =
      2 * ∑ i : ι, ∑ j : ι, (cfc f E).offDiagPart i j ^ 2 := by
  have hsymm : (cfc f E).IsSymm :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f E)).isSymm
  have hfun : eigHutchinsonEst f E z = ProbabilityTheory.hutchinsonEst (cfc f E) z := by
    funext ω; rfl
  rw [hfun]
  exact ProbabilityTheory.variance_hutchinsonEst_rademacher hsymm hindep hz

/-- Finite-sample Rademacher Hanson–Wright tail bound for `eigHutchinsonSampleEst`. -/
theorem measureReal_abs_eigHutchinsonSampleEst_sub_trace_ge_le_rademacher
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ → ℝ) (E : Matrix ι ι ℝ) {N : ℕ} (hN : 0 < N) {z : Fin N → ι → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N × ι ↦ z p.1 p.2) P)
    (hz : ∀ ℓ i, HasLaw (z ℓ i) TauCeti.Probability.rademacherMeasure P)
    {t : ℝ} (ht : 0 ≤ t) :
    open scoped Matrix.Norms.L2Operator in
    P.real {ω | t ≤ |eigHutchinsonSampleEst f E N z ω - (cfc f E).trace|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2) /
        (2 * (16 * (∑ i : ι, ∑ j : ι, (cfc f E).offDiagPart i j ^ 2) +
          4 * ‖(cfc f E).offDiagPart‖ * t))) := by
  simp_rw [eigHutchinsonSampleEst_apply]
  exact ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher
    (cfc f E) hN hindep hz ht

/-- Unbiasedness of the preconditioned EIG Hutchinson estimator for `M.wcCriterion`. -/
theorem LinearGaussianAssimilation.integral_eigHutchinsonEst_wcPrecond_eq_wcCriterion
    {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : (Fin (nT + 1) × Fin dS) → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, eigHutchinsonEst Real.log (1 + M.precondObsMatrix * M.precondObsMatrixᵀ) z ω ∂P =
      M.wcCriterion := by
  rw [integral_eigHutchinsonEst_eq_trace_rademacher _ _ hindep hz,
    ← M.wcCriterion_eq_trace_precond]

/-- Single-sample Stochastic Lanczos Quadrature (SLQ) estimator
`d · e_0ᵀ f(T_m) e_0` (`4eval.tex:47`), guarded to return `0` when `m = 0`. -/
def slqSingleEst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m : ℕ) (z : ι → ℝ) : ℝ :=
  if hm : m = 0 then 0
  else
    let e0 : Fin m → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
    (Fintype.card ι : ℝ) *
      (e0 ⬝ᵥ (cfc f (Matrix.lanczosT E (WithLp.toLp 2 z) m) *ᵥ e0))

theorem slqSingleEst_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m : ℕ) :
    slqSingleEst E f m = fun z ↦
      if hm : m = 0 then 0
      else
        let e0 : Fin m → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
        (Fintype.card ι : ℝ) *
          (e0 ⬝ᵥ (cfc f (Matrix.lanczosT E (WithLp.toLp 2 z) m) *ᵥ e0)) := by
  rfl

@[simp, grind =]
theorem slqSingleEst_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (z : ι → ℝ) :
    slqSingleEst E f 0 z = 0 := by
  simp [slqSingleEst_def]

theorem slqSingleEst_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (z : ι → ℝ) :
    slqSingleEst E f m z =
      let e0 : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
      (Fintype.card ι : ℝ) *
        (e0 ⬝ᵥ (cfc f (Matrix.lanczosT E (WithLp.toLp 2 z) m) *ᵥ e0)) := by
  rw [slqSingleEst_def]
  dsimp only
  split_ifs with h
  · exact absurd h hm.ne'
  · rfl

theorem slqSingleEst_of_neZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) {m : ℕ} [NeZero m] (z : ι → ℝ) :
    slqSingleEst E f m z =
      (Fintype.card ι : ℝ) *
        ((Pi.single (0 : Fin m) 1) ⬝ᵥ
          (cfc f (Matrix.lanczosT E (WithLp.toLp 2 z) m) *ᵥ Pi.single (0 : Fin m) 1)) := by
  rw [slqSingleEst_of_pos E f (NeZero.pos m) z]
  rfl

/-- Multi-sample Stochastic Lanczos Quadrature (SLQ) estimator
`(d / N) ∑_{ℓ=1}^N e_0ᵀ f(T_m^ℓ) e_0` (`4eval.tex:47`), returning `0` when `N = 0` or `m = 0`. -/
def slqSampleEst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m N : ℕ) (z : Fin N → ι → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ ℓ : Fin N, slqSingleEst E f m (z ℓ)

theorem slqSampleEst_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m N : ℕ) :
    slqSampleEst E f m N = fun z ↦ (N : ℝ)⁻¹ * ∑ ℓ : Fin N, slqSingleEst E f m (z ℓ) := by
  rfl

@[simp, grind =]
theorem slqSampleEst_zero_steps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (N : ℕ) (z : Fin N → ι → ℝ) :
    slqSampleEst E f 0 N z = 0 := by
  simp [slqSampleEst_def]

@[simp, grind =]
theorem slqSampleEst_zero_samples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m : ℕ) (z : Fin 0 → ι → ℝ) :
    slqSampleEst E f m 0 z = 0 := by
  simp [slqSampleEst_def]

@[simp, grind =]
theorem slqSampleEst_one_sample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) (m : ℕ) (z : Fin 1 → ι → ℝ) :
    slqSampleEst E f m 1 z = slqSingleEst E f m (z 0) := by
  simp [slqSampleEst_def]

theorem slqSampleEst_eq_div_mul_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (f : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (N : ℕ) (z : Fin N → ι → ℝ) :
    slqSampleEst E f m N z =
      ((Fintype.card ι : ℝ) / (N : ℝ)) *
        ∑ ℓ : Fin N,
          (Pi.single (⟨0, hm⟩ : Fin m) 1) ⬝ᵥ
            (cfc f (Matrix.lanczosT E (WithLp.toLp 2 (z ℓ)) m) *ᵥ
              Pi.single (⟨0, hm⟩ : Fin m) 1) := by
  rw [slqSampleEst_def]
  simp_rw [slqSingleEst_of_pos E f hm, ← Finset.mul_sum]
  ring

/-- For any Rademacher vector `z ∈ {±1}^ι`, `‖z‖₂² = |ι|` (`4eval.tex:50`). -/
theorem rademacher_norm_sq_eq_card {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : ∀ i : ι, z i = 1 ∨ z i = -1) :
    ‖WithLp.toLp 2 z‖ ^ 2 = (Fintype.card ι : ℝ) := by
  have hterm : ∀ i : ι, z i ^ 2 = 1 := fun i ↦ by rcases hz i with hi | hi <;> simp [hi]
  simp [EuclideanSpace.norm_sq_eq, hterm]

/-- Almost-sure Euclidean norm-squared identity `‖z(ω)‖₂² = |ι|` for independent Rademacher
coordinates. -/
theorem ae_rademacher_norm_sq_eq_card {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {z : ι → Ω → ℝ}
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (fun i ↦ z i ω)‖ ^ 2 = (Fintype.card ι : ℝ) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz i).map_eq]
    with ω hω
  exact rademacher_norm_sq_eq_card hω

private lemma quadForm_lanczos_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) {m : ℕ} [NeZero m] {v : EuclideanSpace ℝ ι}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v m) = m)
    {n : ℕ} (hn : n < 2 * m) :
    ‖v‖ ^ 2 *
        ((Pi.single (0 : Fin m) (1 : ℝ)) ⬝ᵥ
          ((Matrix.lanczosT E v m ^ n) *ᵥ Pi.single (0 : Fin m) 1)) =
      v.ofLp ⬝ᵥ ((E ^ n) *ᵥ v.ofLp) := by
  let Q := Matrix.lanczosQ E v m
  let T := Matrix.lanczosT E v m
  let e0 : Fin m → ℝ := Pi.single (0 : Fin m) 1
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_lanczosQ_mul_self hE hdim
  have hQEQ : Qᵀ * E * Q = T := by
    simpa [Q, T, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_lanczosQ_mul_mul hE hdim
  have hT_herm : T.IsHermitian := Matrix.isHermitian_lanczosT hE v m
  have hE_symm : Eᵀ = E := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.eq
  have hT_symm : Tᵀ = T := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT_herm.eq
  have hQ_dot (x y : Fin m → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
      Matrix.one_mulVec]
  by_cases hnm : n < m
  · have hv0 : v.ofLp = ‖v‖ • (Q *ᵥ e0) :=
      (Matrix.norm_smul_lanczosQ_mulVec_single_zero E v).symm
    have hvn : (E ^ n) *ᵥ v.ofLp = ‖v‖ • (Q *ᵥ ((T ^ n) *ᵥ e0)) :=
      Matrix.lanczos_pow_mulVec_eq E v hnm
    conv_rhs => rhs; rw [hvn]
    conv_rhs => lhs; rw [hv0]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hQ_dot]
    ring
  · have hm_pos : 0 < m := NeZero.pos m
    have hm_le : m ≤ n := not_lt.mp hnm
    let j : ℕ := m - 1
    let k : ℕ := n - m
    have hj : j < m := Nat.sub_lt hm_pos Nat.one_pos
    have hk : k < m := by omega
    have hn_eq : n = j + 1 + k := by omega
    have hEn : E ^ n = E ^ j * E * E ^ k := by
      rw [hn_eq, pow_add, pow_add, pow_one]
    have hTn : T ^ n = T ^ j * T * T ^ k := by
      rw [hn_eq, pow_add, pow_add, pow_one]
    have hvj : (E ^ j) *ᵥ v.ofLp = ‖v‖ • (Q *ᵥ ((T ^ j) *ᵥ e0)) :=
      Matrix.lanczos_pow_mulVec_eq E v hj
    have hvk : (E ^ k) *ᵥ v.ofLp = ‖v‖ • (Q *ᵥ ((T ^ k) *ᵥ e0)) :=
      Matrix.lanczos_pow_mulVec_eq E v hk
    have hEj_symm : (E ^ j)ᵀ = E ^ j := by rw [Matrix.transpose_pow, hE_symm]
    have hTj_symm : (T ^ j)ᵀ = T ^ j := by rw [Matrix.transpose_pow, hT_symm]
    calc ‖v‖ ^ 2 * (e0 ⬝ᵥ ((T ^ n) *ᵥ e0))
        = ‖v‖ ^ 2 * (e0 ⬝ᵥ ((T ^ j) *ᵥ (T *ᵥ ((T ^ k) *ᵥ e0)))) := by
          rw [hTn, ← Matrix.mulVec_mulVec _ (T ^ j * T), ← Matrix.mulVec_mulVec _ (T ^ j)]
      _ = ‖v‖ ^ 2 * (((T ^ j) *ᵥ e0) ⬝ᵥ (T *ᵥ ((T ^ k) *ᵥ e0))) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hTj_symm]
      _ = ‖v‖ ^ 2 * (((T ^ j) *ᵥ e0) ⬝ᵥ ((Qᵀ * E * Q) *ᵥ ((T ^ k) *ᵥ e0))) := by
          rw [hQEQ]
      _ = ‖v‖ ^ 2 * ((Q *ᵥ ((T ^ j) *ᵥ e0)) ⬝ᵥ (E *ᵥ (Q *ᵥ ((T ^ k) *ᵥ e0)))) := by
          rw [← Matrix.mulVec_mulVec _ (Qᵀ * E) Q, ← Matrix.mulVec_mulVec _ Qᵀ E,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (‖v‖ • (Q *ᵥ ((T ^ j) *ᵥ e0))) ⬝ᵥ (E *ᵥ (‖v‖ • (Q *ᵥ ((T ^ k) *ᵥ e0)))) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
      _ = ((E ^ j) *ᵥ v.ofLp) ⬝ᵥ (E *ᵥ ((E ^ k) *ᵥ v.ofLp)) := by rw [hvj, hvk]
      _ = v.ofLp ⬝ᵥ ((E ^ n) *ᵥ v.ofLp) := by
          rw [← hEj_symm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hEn]

/-- **Lanczos quadrature exactness on polynomials of degree `< 2 * m`**: for Hermitian `E`,
`0 < m`, full `m`-step Krylov rank, and `‖z‖₂² = |ι|`,
`slqSingleEst E (p.eval) m z = z ⬝ᵥ (cfc (p.eval) E *ᵥ z)` whenever `p.natDegree < 2 * m`. -/
theorem slqSingleEst_poly_eq_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) {m : ℕ} (hm : 0 < m) {z : ι → ℝ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin (WithLp.toLp 2 z) m) = m)
    (hv : ‖WithLp.toLp 2 z‖ ^ 2 = (Fintype.card ι : ℝ))
    {p : ℝ[X]} (hp : p.natDegree < 2 * m) :
    slqSingleEst E (fun x ↦ p.eval x) m z = z ⬝ᵥ (cfc (fun x ↦ p.eval x) E *ᵥ z) := by
  have : NeZero m := ⟨hm.ne'⟩
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 z
  let T := Matrix.lanczosT E v m
  let e0 : Fin m → ℝ := Pi.single (0 : Fin m) 1
  have hT_herm : T.IsHermitian := Matrix.isHermitian_lanczosT hE v m
  have hcfc_E : cfc (fun x ↦ p.eval x) E = Polynomial.aeval E p :=
    cfc_polynomial p E hE.isSelfAdjoint
  have hcfc_T : cfc (fun x ↦ p.eval x) T = Polynomial.aeval T p :=
    cfc_polynomial p T hT_herm.isSelfAdjoint
  rw [slqSingleEst_of_neZero E _ z]
  change (Fintype.card ι : ℝ) * (e0 ⬝ᵥ (cfc (fun x ↦ p.eval x) T *ᵥ e0)) =
    v.ofLp ⬝ᵥ (cfc (fun x ↦ p.eval x) E *ᵥ v.ofLp)
  rw [hcfc_T, hcfc_E, ← hv, p.as_sum_range' (2 * m) hp, map_sum, map_sum]
  simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n < 2 * m := Finset.mem_range.mp hn
  have hmono := quadForm_lanczos_monomial hE hdim hn_lt
  rw [mul_left_comm, hmono]

/-- Multi-sample SLQ matches multi-sample Hutchinson on polynomials of degree `< 2 * m`. -/
theorem slqSampleEst_poly_eq_hutchinsonSampleEst {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E.IsHermitian) {m N : ℕ} (hm : 0 < m)
    (z : Fin N → ι → Ω → ℝ) (ω : Ω)
    (hdim : ∀ ℓ : Fin N,
      Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin
        (WithLp.toLp 2 (fun i ↦ z ℓ i ω)) m) = m)
    (hv : ∀ ℓ : Fin N, ‖WithLp.toLp 2 (fun i ↦ z ℓ i ω)‖ ^ 2 = (Fintype.card ι : ℝ))
    {p : ℝ[X]} (hp : p.natDegree < 2 * m) :
    slqSampleEst E (fun x ↦ p.eval x) m N (fun ℓ i ↦ z ℓ i ω) =
      eigHutchinsonSampleEst (fun x ↦ p.eval x) E N z ω := by
  rw [slqSampleEst_def, eigHutchinsonSampleEst_apply,
    ProbabilityTheory.hutchinsonSampleEst_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [slqSingleEst_poly_eq_quadForm hE hm (hdim ℓ) (hv ℓ) hp,
    ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unbiasedness of Rademacher SLQ on polynomials of degree `< 2 * m` (`0 < N`, `0 < m`)
under non-breakdown (`finrank krylovSubspace = m` almost surely). -/
theorem integral_slqSampleEst_poly_eq_trace_rademacher {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    {m N : ℕ} (hm : 0 < m) (hN : 0 < N) {z : Fin N → ι → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N × ι ↦ z p.1 p.2) P)
    (hz : ∀ ℓ i, HasLaw (z ℓ i) TauCeti.Probability.rademacherMeasure P)
    (hdim : ∀ᵐ ω ∂P, ∀ ℓ : Fin N,
      Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin
        (WithLp.toLp 2 (fun i ↦ z ℓ i ω)) m) = m)
    {p : ℝ[X]} (hp : p.natDegree < 2 * m) :
    ∫ ω, slqSampleEst E (fun x ↦ p.eval x) m N (fun ℓ i ↦ z ℓ i ω) ∂P =
      (cfc (fun x ↦ p.eval x) E).trace := by
  have hnorm_ae : ∀ᵐ ω ∂P, ∀ ℓ : Fin N,
      ‖WithLp.toLp 2 (fun i ↦ z ℓ i ω)‖ ^ 2 = (Fintype.card ι : ℝ) :=
    ae_all_iff.mpr fun ℓ ↦ ae_rademacher_norm_sq_eq_card (hz ℓ)
  have heq : (fun ω ↦ slqSampleEst E (fun x ↦ p.eval x) m N (fun ℓ i ↦ z ℓ i ω)) =ᵐ[P]
      fun ω ↦ eigHutchinsonSampleEst (fun x ↦ p.eval x) E N z ω := by
    filter_upwards [hdim, hnorm_ae] with ω hω_dim hω_norm
    exact slqSampleEst_poly_eq_hutchinsonSampleEst hE hm z ω hω_dim hω_norm hp
  rw [integral_congr_ae heq]
  exact integral_eigHutchinsonSampleEst_eq_trace_rademacher _ E hN hindep hz

end HutchinsonAndSLQ

/-! ### Section 5: Nyström Approximation and `XNysTrace` (`4eval.tex:67-88`) -/

section NystromAndXNysTrace

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- Preconditioned EIG target matrix `\Psi := \log(I + A Aᵀ)` (`4eval.tex:74`). -/
def wcPrecondPsi :
    Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
  cfc Real.log (1 + M.precondObsMatrix * M.precondObsMatrixᵀ)

theorem wcPrecondPsi_def :
    M.wcPrecondPsi = cfc Real.log (1 + M.precondObsMatrix * M.precondObsMatrixᵀ) := by
  rfl

theorem isHermitian_wcPrecondPsi : M.wcPrecondPsi.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)

/-- `\Psi = \log(I + A Aᵀ)` is positive semidefinite because `I + A Aᵀ ≥ I` has all
eigenvalues `≥ 1` (`4eval.tex:74`). -/
theorem posSemidef_wcPrecondPsi : M.wcPrecondPsi.PosSemidef := by
  let K := 1 + M.precondObsMatrix * M.precondObsMatrixᵀ
  have hK_pd : K.PosDef := M.posDef_one_add_precondObsMatrix_mul_transpose
  have hK_herm : K.IsHermitian := hK_pd.isHermitian
  have hAA : (M.precondObsMatrix * M.precondObsMatrixᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M.precondObsMatrix
  let U : Matrix (Fin (nT + 1) × Fin dS) (Fin (nT + 1) × Fin dS) ℝ :=
    hK_herm.eigenvectorUnitary
  have hUtU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hK_herm.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hK_herm.eigenvectorUnitary
  have hK_spec : K = U * Matrix.diagonal hK_herm.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hK_herm.spectral_theorem
  have hdiag_diff :
      Uᴴ * (M.precondObsMatrix * M.precondObsMatrixᵀ) * U =
        Matrix.diagonal (fun i ↦ hK_herm.eigenvalues i - 1) := by
    have hK_sub : M.precondObsMatrix * M.precondObsMatrixᵀ = K - 1 := by
      dsimp [K]; abel
    have hdiag_eq : Uᴴ * K * U = Matrix.diagonal hK_herm.eigenvalues := by
      calc Uᴴ * K * U
          = (Uᴴ * U) * Matrix.diagonal hK_herm.eigenvalues * (Uᴴ * U) := by
            conv_lhs => rw [hK_spec]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hK_herm.eigenvalues := by
            rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    calc Uᴴ * (M.precondObsMatrix * M.precondObsMatrixᵀ) * U
        = Uᴴ * (K - 1) * U := by rw [hK_sub]
      _ = Uᴴ * K * U - Uᴴ * U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Matrix.diagonal hK_herm.eigenvalues - (1 : Matrix _ _ ℝ) := by rw [hdiag_eq, hUtU]
      _ = Matrix.diagonal (fun i ↦ hK_herm.eigenvalues i - 1) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hAA_conj : (Uᴴ * (M.precondObsMatrix * M.precondObsMatrixᵀ) * U).PosSemidef :=
    hAA.conjTranspose_mul_mul_same U
  have hEig_ge : ∀ i : Fin (nT + 1) × Fin dS, 1 ≤ hK_herm.eigenvalues i := by
    intro i
    have hi : 0 ≤ (Uᴴ * (M.precondObsMatrix * M.precondObsMatrixᵀ) * U) i i :=
      hAA_conj.diag_nonneg
    rw [hdiag_diff, Matrix.diagonal_apply_eq] at hi
    linarith
  have hlog_nonneg : ∀ i : Fin (nT + 1) × Fin dS, 0 ≤ Real.log (hK_herm.eigenvalues i) :=
    fun i ↦ Real.log_nonneg (hEig_ge i)
  have hcfc : M.wcPrecondPsi =
      U * Matrix.diagonal (fun i ↦ Real.log (hK_herm.eigenvalues i)) * Uᴴ := by
    rw [M.wcPrecondPsi_def]
    change cfc Real.log K = _
    rw [hK_herm.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp [U, Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [hcfc]
  exact (Matrix.PosSemidef.diagonal hlog_nonneg).mul_mul_conjTranspose_same U

theorem trace_wcPrecondPsi : M.wcPrecondPsi.trace = M.wcCriterion := by
  rw [M.wcPrecondPsi_def, M.wcCriterion_eq_trace_precond]

end LinearGaussianAssimilation

/-- Randomized Nyström approximation `\Psi⟨X⟩ := (\Psi X)(Xᵀ \Psi X)⁺ (\Psi X)ᵀ`
(`4eval.tex:71`), expressed via `Matrix.sketchNystromApprox`. -/
def nystromMatrixApprox {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Psi : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Matrix.sketchNystromApprox X (Psi * X)

theorem nystromMatrixApprox_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Psi : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    nystromMatrixApprox Psi X = Matrix.sketchNystromApprox X (Psi * X) := by
  rfl

theorem nystromMatrixApprox_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Psi : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    nystromMatrixApprox Psi X = (Psi * X) * (Xᵀ * Psi * X).pinv * (Psi * X)ᵀ := by
  rw [nystromMatrixApprox_def, Matrix.sketchNystromApprox_def]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

@[simp, grind =]
theorem nystromMatrixApprox_zero_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : nystromMatrixApprox (0 : Matrix ι ι ℝ) X = 0 := by
  simp [nystromMatrixApprox_def]

@[simp, grind =]
theorem nystromMatrixApprox_zero_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Psi : Matrix ι ι ℝ) : nystromMatrixApprox Psi (0 : Matrix ι κ ℝ) = 0 := by
  simp [nystromMatrixApprox_def]

theorem isHermitian_nystromMatrixApprox {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.IsHermitian) (X : Matrix ι κ ℝ) :
    (nystromMatrixApprox Psi X).IsHermitian := by
  rw [nystromMatrixApprox_def]
  refine Matrix.isHermitian_sketchNystromApprox ?_
  rw [← Matrix.mul_assoc]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul X hPsi

theorem posSemidef_nystromMatrixApprox {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    (nystromMatrixApprox Psi X).PosSemidef := by
  rw [nystromMatrixApprox_eq]
  have hS : (Xᵀ * Psi * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPsi.conjTranspose_mul_mul_same X
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.pinv.mul_mul_conjTranspose_same (Psi * X)

private lemma fromBlocks_nystrom_posSemidef {ι κ : Type*} [Fintype ι] [Finite κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    (Matrix.fromBlocks Psi (Psi * X) (Psi * X)ᵀ (Xᵀ * Psi * X)).PosSemidef := by
  classical
  let Z : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 X
  have hZ : (Zᵀ * Psi * Z).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPsi.conjTranspose_mul_mul_same Z
  have hPsi_symm : Psiᵀ = Psi := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPsi.isHermitian.eq
  have heq :
      Zᵀ * Psi * Z = Matrix.fromBlocks Psi (Psi * X) (Psi * X)ᵀ (Xᵀ * Psi * X) := by
    dsimp [Z]
    rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.transpose_fromCols,
      Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul,
      hPsi_symm, Matrix.mul_assoc]
  rwa [heq] at hZ

/-- **Loewner upper bound for Nyström approximation**: if `\Psi ≥ 0`, then `\Psi⟨X⟩ ≤ \Psi`. -/
theorem nystromMatrixApprox_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    nystromMatrixApprox Psi X ≤ Psi := by
  classical
  have hS : (Xᵀ * Psi * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPsi.conjTranspose_mul_mul_same X
  have hblk := fromBlocks_nystrom_posSemidef hPsi X
  have hschur := ((Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₂₂ Psi (Psi * X) hS).mp hblk).2
  rw [Matrix.le_iff, nystromMatrixApprox_eq]
  exact hschur

/-- **Sketch column reproduction**: if `\Psi ≥ 0`, then `\Psi⟨X⟩ X = \Psi X`. -/
theorem nystromMatrixApprox_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    nystromMatrixApprox Psi X * X = Psi * X := by
  classical
  have hS : (Xᵀ * Psi * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPsi.conjTranspose_mul_mul_same X
  have hblk := fromBlocks_nystrom_posSemidef hPsi X
  have hrange := ((Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₂₂ Psi (Psi * X) hS).mp hblk).1
  have hS_herm : (Xᵀ * Psi * X).IsHermitian := hS.isHermitian
  have hS_symm : (Xᵀ * Psi * X).IsSymm := hS_herm.isSymm
  have habsorb : (Psi * X) * (Xᵀ * Psi * X).pinv * (Xᵀ * Psi * X) = Psi * X :=
    (hS_symm.one_sub_mul_pinv_transpose_eq_zero_iff (Psi * X)).mp hrange
  have hPsi_symm : Psiᵀ = Psi := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPsi.isHermitian.eq
  calc nystromMatrixApprox Psi X * X
      = ((Psi * X) * (Xᵀ * Psi * X).pinv * ((Psi * X)ᵀ * X)) := by
          rw [nystromMatrixApprox_eq]
          simp only [Matrix.mul_assoc]
    _ = (Psi * X) * (Xᵀ * Psi * X).pinv * (Xᵀ * Psi * X) := by
          rw [Matrix.transpose_mul, hPsi_symm, Matrix.mul_assoc]
    _ = Psi * X := habsorb

theorem trace_nystromMatrixApprox_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    0 ≤ (nystromMatrixApprox Psi X).trace :=
  (posSemidef_nystromMatrixApprox hPsi X).trace_nonneg

theorem trace_nystromMatrixApprox_le_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (X : Matrix ι κ ℝ) :
    (nystromMatrixApprox Psi X).trace ≤ Psi.trace := by
  have hpsd : (Psi - nystromMatrixApprox Psi X).PosSemidef :=
    Matrix.le_iff.mp (nystromMatrixApprox_le hPsi X)
  have htr := hpsd.trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg] at htr
  exact htr

/-- **Exact Nyström recovery under rank preservation**: if `\Psi` is symmetric and
`\mathrm{rank}(Xᵀ \Psi X) = \mathrm{rank}(\Psi)`, then `\Psi⟨X⟩ = \Psi`. -/
theorem nystromMatrixApprox_eq_self_of_rank_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.IsHermitian) (X : Matrix ι κ ℝ)
    (hrank : (Xᵀ * Psi * X).rank = Psi.rank) :
    nystromMatrixApprox Psi X = Psi := by
  have hPsi_symm : Psiᵀ = Psi := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPsi.eq
  have hgen : Matrix.genNystromApprox Psi X X = nystromMatrixApprox Psi X := by
    rw [Matrix.genNystromApprox_def, nystromMatrixApprox_eq]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hPsi_symm,
      Matrix.mul_assoc]
  rw [← hgen]
  exact Matrix.genNystromApprox_eq_self_of_rank_eq Psi X X <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hrank

/-- Leave-one-out submatrix `\Omega_{-j}` obtained by deleting column `j` from
`\Omega : Matrix ι (Fin N) ℝ` (`4eval.tex:86-87`). -/
def leaveOneOutCols {ι : Type*} {N : ℕ} (Ω : Matrix ι (Fin N) ℝ) (j : Fin N) :
    Matrix ι (Fin (N - 1)) ℝ :=
  Ω.submatrix id fun k ↦
    Fin.cast (Nat.sub_add_cancel j.pos)
      ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k)

theorem leaveOneOutCols_def {ι : Type*} {N : ℕ} (Ω : Matrix ι (Fin N) ℝ) (j : Fin N) :
    leaveOneOutCols Ω j = Ω.submatrix id fun k ↦
      Fin.cast (Nat.sub_add_cancel j.pos)
        ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k) := by
  rfl

theorem leaveOneOutCols_apply_eq {ι : Type*} {N : ℕ} (Ω : Matrix ι (Fin N) ℝ) (j : Fin N)
    (i : ι) (k : Fin (N - 1)) :
    ∃ c : Fin N, c ≠ j ∧ leaveOneOutCols Ω j i k = Ω i c := by
  refine ⟨Fin.cast (Nat.sub_add_cancel j.pos)
      ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k), ?_, rfl⟩
  intro h
  have hval : ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k).1 = j.1 :=
    congrArg Fin.val h
  exact Fin.succAbove_ne _ k (Fin.ext hval)

/-- Leave-one-out orthogonalized residual column
`\nu_j := (I - \Omega_{-j} \Omega_{-j}⁺) \omega_j` (`4eval.tex:87`). -/
def xTraceOrthResidual {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Ω : Matrix ι (Fin N) ℝ) (j : Fin N) : ι → ℝ :=
  (1 - leaveOneOutCols Ω j * (leaveOneOutCols Ω j).pinv) *ᵥ fun i ↦ Ω i j

theorem xTraceOrthResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Ω : Matrix ι (Fin N) ℝ) (j : Fin N) :
    xTraceOrthResidual Ω j =
      (1 - leaveOneOutCols Ω j * (leaveOneOutCols Ω j).pinv) *ᵥ fun i ↦ Ω i j := by
  rfl

/-- **Orthogonality of the `XNysTrace` residual (`4eval.tex:87`)**: `\Omega_{-j}ᵀ \nu_j = 0`. -/
theorem xTraceOrthResidual_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Ω : Matrix ι (Fin N) ℝ) (j : Fin N) :
    (leaveOneOutCols Ω j)ᵀ *ᵥ xTraceOrthResidual Ω j = 0 := by
  let A := leaveOneOutCols Ω j
  have hpinv : Aᵀ * (1 - A * A.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    have hls : Aᵀ * A * A.pinv = Aᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_mul_self_mul_pinv A
    rw [hls, sub_self]
  rw [xTraceOrthResidual_def, Matrix.mulVec_mulVec]
  change (Aᵀ * (1 - A * A.pinv)) *ᵥ (fun i ↦ Ω i j) = 0
  rw [hpinv, Matrix.zero_mulVec]

/-- **`XNysTrace` randomized trace estimator (`4eval.tex:82-85`)**:
`\widehat{\tr}_{XN}(\Psi; \Omega) := N⁻¹ ∑_{j=1}^N (\tr(\Psi⟨\Omega_{-j}⟩) + \nu_jᵀ \Psi \nu_j)`
(guarded at `N = 0` via `(0 : ℝ)⁻¹ = 0`). -/
def xNysTraceEst {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Psi : Matrix ι ι ℝ) (Ω : Matrix ι (Fin N) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    ((nystromMatrixApprox Psi (leaveOneOutCols Ω j)).trace +
      xTraceOrthResidual Ω j ⬝ᵥ (Psi *ᵥ xTraceOrthResidual Ω j))

theorem xNysTraceEst_def {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Psi : Matrix ι ι ℝ) (Ω : Matrix ι (Fin N) ℝ) :
    xNysTraceEst Psi Ω =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        ((nystromMatrixApprox Psi (leaveOneOutCols Ω j)).trace +
          xTraceOrthResidual Ω j ⬝ᵥ (Psi *ᵥ xTraceOrthResidual Ω j)) := by
  rfl

@[simp, grind =]
theorem xNysTraceEst_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Psi : Matrix ι ι ℝ) (Ω : Matrix ι (Fin 0) ℝ) :
    xNysTraceEst Psi Ω = 0 := by
  simp [xNysTraceEst_def]

@[simp, grind =]
theorem xNysTraceEst_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Psi : Matrix ι ι ℝ) (Ω : Matrix ι (Fin 1) ℝ) :
    xNysTraceEst Psi Ω = (fun i ↦ Ω i 0) ⬝ᵥ (Psi *ᵥ fun i ↦ Ω i 0) := by
  have hcol : leaveOneOutCols Ω 0 = 0 := by
    ext i k
    exact k.elim0
  have hres : xTraceOrthResidual Ω 0 = fun i ↦ Ω i 0 := by
    rw [xTraceOrthResidual_def, hcol, Matrix.zero_mul, sub_zero, Matrix.one_mulVec]
  simp [xNysTraceEst_def, hcol, hres]

/-- **Nonnegativity of `XNysTrace` on PSD matrices (`4eval.tex:74,82-85`)**:
whenever `\Psi ≥ 0`, `0 ≤ \widehat{\tr}_{XN}(\Psi; \Omega)`. -/
theorem xNysTraceEst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {Psi : Matrix ι ι ℝ} (hPsi : Psi.PosSemidef) (Ω : Matrix ι (Fin N) ℝ) :
    0 ≤ xNysTraceEst Psi Ω := by
  rw [xNysTraceEst_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun j _ ↦ ?_)
  refine add_nonneg (trace_nystromMatrixApprox_nonneg hPsi (leaveOneOutCols Ω j)) ?_
  simpa [star_trivial] using hPsi.dotProduct_mulVec_nonneg (xTraceOrthResidual Ω j)

/-- Nonnegativity of `XNysTrace` applied to the preconditioned EIG target matrix
`\Psi = \log(I + A Aᵀ)`. -/
theorem LinearGaussianAssimilation.xNysTraceEst_wcPrecondPsi_nonneg
    {nT dS ns N : ℕ} (M : LinearGaussianAssimilation nT dS ns)
    (Ω : Matrix (Fin (nT + 1) × Fin dS) (Fin N) ℝ) :
    0 ≤ xNysTraceEst M.wcPrecondPsi Ω :=
  xNysTraceEst_nonneg M.posSemidef_wcPrecondPsi Ω

end NystromAndXNysTrace

end Papers.arxiv_2502_00150
