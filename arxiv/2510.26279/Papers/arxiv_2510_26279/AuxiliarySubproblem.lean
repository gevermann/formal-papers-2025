module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.Fischer
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Closed-Form Auxiliary Matrix Subproblem in ADMM-APG

This module formalizes Section III-C and Appendix A of Fuying Li, Yajun Wang, Zhuxian Lian, and
Wen Chen, *"Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems"*
(`arXiv:2510.26279v1`), establishing the closed-form eigenvalue-quadratic solution for the ADMM
auxiliary matrix $\mathbf{Y}$ and proving its positive definiteness and unique global optimality
over the cone of Hermitian positive-definite matrices.

## Main declarations

* `Papers.arxiv_2510_26279.auxQuadRoot`, `Papers.arxiv_2510_26279.auxQuadRoot_pos`,
  `Papers.arxiv_2510_26279.auxQuadRoot_sq_sub`, `Papers.arxiv_2510_26279.auxQuadRoot_sub_inv` —
  the positive quadratic root $\widetilde{Y}_{ii} = (\lambda_i + \sqrt{\lambda_i^2 + 4\rho^{-1}})/2$
  and its algebraic identities for all $\lambda_i \in \mathbb{R}$ and $\rho > 0$.
* `Papers.arxiv_2510_26279.scalarAuxObj`, `Papers.arxiv_2510_26279.scalarAuxObj_sub_eq`,
  `Papers.arxiv_2510_26279.scalarAuxObj_le`, `Papers.arxiv_2510_26279.scalarAuxObj_eq_iff` —
  exact Bregman-quadratic decomposition and unique scalar minimality.
* `Papers.arxiv_2510_26279.auxClosedForm`, `Papers.arxiv_2510_26279.posDef_auxClosedForm`,
  `Papers.arxiv_2510_26279.auxClosedForm_solves_matrix_eq`,
  `Papers.arxiv_2510_26279.auxClosedForm_isUniqueMinOn_posDef` — closed-form unitary
  eigenbasis solution, stationary equation $\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$,
  and unique global optimality via Hadamard's determinant inequality.
* `Papers.arxiv_2510_26279.auxClosedFormOfHermitian`,
  `Papers.arxiv_2510_26279.posDef_auxClosedFormOfHermitian`,
  `Papers.arxiv_2510_26279.auxClosedFormOfHermitian_solves_matrix_eq`,
  `Papers.arxiv_2510_26279.auxClosedFormOfHermitian_isUniqueMinOn_posDef`,
  `Papers.arxiv_2510_26279.eq_auxClosedFormOfHermitian_of_sub_inv_eq` — spectral-theorem
  specialization for arbitrary Hermitian target matrices and uniqueness of the positive-definite
  solution to $\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$.
* `Papers.arxiv_2510_26279.hasDerivAt_auxObjective_hermitian`,
  `Papers.arxiv_2510_26279.auxObjective_stationary_iff_matrix_eq` — first-order directional
  derivative along Hermitian perturbations at $\mathbf{Y} \succ \mathbf{0}$ and equivalence of
  first-order stationarity with $\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$.
* `Papers.arxiv_2510_26279.auxSubproblemObj`, `Papers.arxiv_2510_26279.auxReducedObj`,
  `Papers.arxiv_2510_26279.auxTargetMatrix`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_auxReducedObj_of_mul_right`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_auxReducedObj`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_norm_sub`,
  `Papers.arxiv_2510_26279.isHermitian_auxTargetMatrix`,
  `Papers.arxiv_2510_26279.auxClosedForm_minimizes_auxReducedObj`,
  `Papers.arxiv_2510_26279.auxClosedForm_minimizes_auxSubproblemObj_of_mul_right`,
  `Papers.arxiv_2510_26279.auxClosedForm_minimizes_auxSubproblemObj`,
  `Papers.arxiv_2510_26279.auxClosedFormOfHermitian_minimizes_auxSubproblemObj_general` —
  equivalence of the $\mathbf{Y}$-subproblem objectives and global optimality of the closed-form
  update.
* `Papers.arxiv_2510_26279.appendixA_sign_and_eigenvalue_witness` — explicit $2 \times 2$
  witness demonstrating negative eigenvalues in $\mathbf{Q}$ and suboptimality of the
  $+ \mathbf{Z}^k$ sign typo.

## Source correspondence

* Section III-C, `\label{eq8}` (`SE.tex`):
  `Papers.arxiv_2510_26279.auxSubproblemObj`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_norm_sub`.
* Section III-C, `\label{eq9}` (`SE.tex`):
  `Papers.arxiv_2510_26279.auxReducedObj`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_auxReducedObj_of_mul_right`,
  `Papers.arxiv_2510_26279.auxSubproblemObj_eq_auxReducedObj`.
* Section III-C, `\label{eq10}` and Appendix A, Eqs. (20)–(25)
  (`SE.tex`):
  `Papers.arxiv_2510_26279.hasDerivAt_auxObjective_hermitian`,
  `Papers.arxiv_2510_26279.auxObjective_stationary_iff_matrix_eq`,
  `Papers.arxiv_2510_26279.auxClosedForm`, `Papers.arxiv_2510_26279.auxClosedFormOfHermitian`,
  `Papers.arxiv_2510_26279.auxClosedForm_solves_matrix_eq`,
  `Papers.arxiv_2510_26279.auxClosedForm_isUniqueMinOn_posDef`,
  `Papers.arxiv_2510_26279.eq_auxClosedFormOfHermitian_of_sub_inv_eq`,
  `Papers.arxiv_2510_26279.auxClosedForm_minimizes_auxReducedObj`,
  `Papers.arxiv_2510_26279.auxClosedFormOfHermitian_minimizes_auxSubproblemObj_general`.

## Source discrepancies

* **Sign typo in Appendix A definition of $\mathbf{Q}$**: In
  `SE.tex` (Appendix A, text following Eq. (20)), the target
  matrix is written as $\mathbf{Q} = \mathbf{I}_{M_r} + C\mathbf{U}\boldsymbol{\Lambda}
  \boldsymbol{\Gamma}\boldsymbol{\Lambda}\mathbf{U}^\mathrm{H} + \mathbf{Z}^k$ with
  $+ \mathbf{Z}^k$ rather than the $- \mathbf{Z}^k$ dictated by Eq. (20)
  ($\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{I}_{M_r} + C\mathbf{U}\boldsymbol{\Lambda}
  \boldsymbol{\Gamma}\boldsymbol{\Lambda}\mathbf{U}^\mathrm{H} - \mathbf{Z}^k$).
  `Papers.arxiv_2510_26279.auxTargetMatrix` uses the true $- \mathbf{Z}^k$ sign, and
  `Papers.arxiv_2510_26279.appendixA_sign_and_eigenvalue_witness` exhibits a $2 \times 2$
  instance where $+ \mathbf{Z}^k$ fails the stationarity equation and yields a strictly larger
  objective value.
* **Eigenvalue positivity assumption in Appendix A**: Appendix A asserts $\lambda_i > 0$ for the
  eigenvalues of $\mathbf{Q}$. Because the ADMM scaled dual variable $\mathbf{Z}^k$ is an arbitrary
  Hermitian matrix, $\mathbf{Q}$ is Hermitian rather than necessarily positive definite and can
  possess nonpositive eigenvalues $\lambda_i \le 0$ (witnessed in
  `Papers.arxiv_2510_26279.appendixA_sign_and_eigenvalue_witness`). Every theorem here relaxes
  $\lambda_i > 0$ to arbitrary real eigenvalues $\lambda_i \in \mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

section DetDerivative

open scoped Matrix Matrix.Norms.Operator ComplexOrder

private lemma hasDerivAt_det_add_smul {Mr : ℕ}
    {Y : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.PosDef)
    (Δ : Matrix (Fin Mr) (Fin Mr) ℂ) :
    HasDerivAt (fun t : ℝ ↦ (Y + (t : ℂ) • Δ).det)
      (Y.det * (Y⁻¹ * Δ).trace) 0 := by
  have hdet_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY.det_pos).1
  have hdet_ne : Y.det ≠ 0 := fun h ↦ by simp [h] at hdet_pos
  have hY_unit : IsUnit Y.det := IsUnit.mk0 Y.det hdet_ne
  have h_line : HasDerivAt (fun t : ℝ ↦ Y + (t : ℂ) • Δ) Δ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) • Δ) ((1 : ℂ) • Δ) 0 := h1.smul_const Δ
    rw [one_smul] at h2
    exact h2.const_add Y
  have h_det := ((Matrix.differentiable_det Y).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 h_line (by simp)
  convert h_det using 1
  · rfl
  · exact (Matrix.fderiv_det_apply hY_unit Δ).symm

end DetDerivative

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

/-! ### Scalar Quadratic Root and Objective -/

section Scalar

/-- Positive root $(\lambda + \sqrt{\lambda^2 + 4\rho^{-1}}) / 2$ of the scalar stationarity
quadratic $y^2 - \lambda y - \rho^{-1} = 0$ for penalty parameter $\rho > 0$ and real eigenvalue
$\lambda \in \mathbb{R}$. -/
def auxQuadRoot (ρ lam : ℝ) : ℝ :=
  (lam + Real.sqrt (lam ^ 2 + 4 * ρ⁻¹)) / 2

/-- Definitional expansion of `auxQuadRoot`. -/
theorem auxQuadRoot_def (ρ lam : ℝ) :
    auxQuadRoot ρ lam = (lam + Real.sqrt (lam ^ 2 + 4 * ρ⁻¹)) / 2 := rfl

/-- For any $\rho > 0$ and any $\lambda \in \mathbb{R}$ (including $\lambda \le 0$), the quadratic
root `auxQuadRoot ρ lam` is strictly positive. -/
theorem auxQuadRoot_pos {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) : 0 < auxQuadRoot ρ lam := by
  rw [auxQuadRoot_def]
  have hlt : lam ^ 2 < lam ^ 2 + 4 * ρ⁻¹ := lt_add_of_pos_right _ (by positivity)
  have hsqrt : |lam| < Real.sqrt (lam ^ 2 + 4 * ρ⁻¹) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam) hlt
  linarith [neg_le_abs lam]

/-- The root `auxQuadRoot ρ lam` satisfies $y^2 - \lambda y - \rho^{-1} = 0$ whenever
$\rho \ge 0$. -/
theorem auxQuadRoot_sq_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (lam : ℝ) :
    auxQuadRoot ρ lam ^ 2 - lam * auxQuadRoot ρ lam - ρ⁻¹ = 0 := by
  rw [auxQuadRoot_def]
  have hsq : Real.sqrt (lam ^ 2 + 4 * ρ⁻¹) ^ 2 = lam ^ 2 + 4 * ρ⁻¹ :=
    Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- For $\rho > 0$ and $\lambda \in \mathbb{R}$, `auxQuadRoot ρ lam` solves the scalar stationarity
equation $y - \rho^{-1} y^{-1} = \lambda$. -/
theorem auxQuadRoot_sub_inv {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    auxQuadRoot ρ lam - ρ⁻¹ * (auxQuadRoot ρ lam)⁻¹ = lam := by
  set y := auxQuadRoot ρ lam
  have hy : y ≠ 0 := (auxQuadRoot_pos hρ lam).ne'
  have hquad : y ^ 2 - lam * y - ρ⁻¹ = 0 := auxQuadRoot_sq_sub hρ.le lam
  have h1 : y - ρ⁻¹ * y⁻¹ = (y ^ 2 - ρ⁻¹) / y := by field_simp
  have h2 : y ^ 2 - ρ⁻¹ = lam * y := by linarith
  rw [h1, h2, mul_div_cancel_right₀ _ hy]

/-- Scalar auxiliary subproblem objective $-\ln y + \frac{\rho}{2}(y - \lambda)^2$ on $y > 0$. -/
def scalarAuxObj (ρ lam y : ℝ) : ℝ :=
  -Real.log y + (ρ / 2) * (y - lam) ^ 2

/-- Definitional expansion of `scalarAuxObj`. -/
theorem scalarAuxObj_def (ρ lam y : ℝ) :
    scalarAuxObj ρ lam y = -Real.log y + (ρ / 2) * (y - lam) ^ 2 := rfl

/-- Exact Bregman-quadratic difference identity around $y^* = \mathrm{auxQuadRoot}(\rho, \lambda)$:
for $\rho > 0$, $\lambda \in \mathbb{R}$, and $y > 0$,
$$
  f(y) - f(y^*) = \bigl(y / y^* - 1 - \ln(y / y^*)\bigr) + \frac{\rho}{2}(y - y^*)^2.
$$ -/
theorem scalarAuxObj_sub_eq {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    let yStar := auxQuadRoot ρ lam
    scalarAuxObj ρ lam y - scalarAuxObj ρ lam yStar =
      (y / yStar - 1 - Real.log (y / yStar)) + (ρ / 2) * (y - yStar) ^ 2 := by
  dsimp only
  set yStar := auxQuadRoot ρ lam
  have hyStar : 0 < yStar := auxQuadRoot_pos hρ lam
  have hstat : yStar - lam = ρ⁻¹ * yStar⁻¹ := by
    linarith [auxQuadRoot_sub_inv hρ lam]
  have hquad : (ρ / 2) * ((y - lam) ^ 2 - (yStar - lam) ^ 2) =
      (y / yStar - 1) + (ρ / 2) * (y - yStar) ^ 2 := by
    have h1 : (y - lam) ^ 2 - (yStar - lam) ^ 2 =
        (y - yStar) ^ 2 + 2 * (y - yStar) * (yStar - lam) := by ring
    rw [h1, hstat]
    have hρne : ρ ≠ 0 := hρ.ne'
    have hyne : yStar ≠ 0 := hyStar.ne'
    field_simp
    ring
  rw [scalarAuxObj_def, scalarAuxObj_def, Real.log_div hy.ne' hyStar.ne']
  linarith

/-- Global scalar optimality: for $\rho > 0$, $\lambda \in \mathbb{R}$, and $y > 0$,
`auxQuadRoot ρ lam` minimizes `scalarAuxObj ρ lam`. -/
theorem scalarAuxObj_le {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarAuxObj ρ lam (auxQuadRoot ρ lam) ≤ scalarAuxObj ρ lam y := by
  have hyStar : 0 < auxQuadRoot ρ lam := auxQuadRoot_pos hρ lam
  have hlog : Real.log (y / auxQuadRoot ρ lam) ≤ y / auxQuadRoot ρ lam - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hyStar)
  have hdiff := scalarAuxObj_sub_eq hρ lam hy
  have hnonneg : 0 ≤ scalarAuxObj ρ lam y - scalarAuxObj ρ lam (auxQuadRoot ρ lam) := by
    rw [hdiff]
    exact add_nonneg (sub_nonneg.mpr hlog) (mul_nonneg (by positivity) (sq_nonneg _))
  linarith

/-- Uniqueness of the scalar minimizer: for $\rho > 0$, $\lambda \in \mathbb{R}$, and $y > 0$,
`scalarAuxObj ρ lam y = scalarAuxObj ρ lam (auxQuadRoot ρ lam)` if and only if
$y = \mathrm{auxQuadRoot}(\rho, \lambda)$. -/
theorem scalarAuxObj_eq_iff {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarAuxObj ρ lam y = scalarAuxObj ρ lam (auxQuadRoot ρ lam) ↔
      y = auxQuadRoot ρ lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hyStar : 0 < auxQuadRoot ρ lam := auxQuadRoot_pos hρ lam
  have hlog : 0 ≤ y / auxQuadRoot ρ lam - 1 - Real.log (y / auxQuadRoot ρ lam) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hy hyStar))
  have hdiff : (y / auxQuadRoot ρ lam - 1 - Real.log (y / auxQuadRoot ρ lam)) +
      (ρ / 2) * (y - auxQuadRoot ρ lam) ^ 2 = 0 := by
    rw [← scalarAuxObj_sub_eq hρ lam hy, heq, sub_self]
  have hsq : (ρ / 2) * (y - auxQuadRoot ρ lam) ^ 2 = 0 := by
    linarith [mul_nonneg (by positivity : 0 ≤ ρ / 2) (sq_nonneg (y - auxQuadRoot ρ lam))]
  have hsq0 : (y - auxQuadRoot ρ lam) ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (by positivity)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end Scalar

/-! ### Closed-Form Matrix Solution in a Fixed Unitary Eigenbasis -/

section UnitaryClosedForm

/-- Closed-form solution $\mathbf{Y} = \mathbf{U}_1 \widetilde{\mathbf{Y}}
\mathbf{U}_1^{\mathrm{H}}$ with diagonal entries
$\widetilde{Y}_{ii} = (\lambda_i + \sqrt{\lambda_i^2 + 4\rho^{-1}}) / 2$. -/
def auxClosedForm {Mr : ℕ} (ρ : ℝ) (U1 : Matrix (Fin Mr) (Fin Mr) ℂ) (lam : Fin Mr → ℝ) :
    Matrix (Fin Mr) (Fin Mr) ℂ :=
  U1 * Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ)) * U1ᴴ

/-- Definitional expansion of `auxClosedForm`. -/
theorem auxClosedForm_def {Mr : ℕ} (ρ : ℝ) (U1 : Matrix (Fin Mr) (Fin Mr) ℂ) (lam : Fin Mr → ℝ) :
    auxClosedForm ρ U1 lam =
      U1 * Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ)) * U1ᴴ := rfl

private lemma isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The matrix `auxClosedForm ρ U1 lam` is always Hermitian. -/
theorem isHermitian_auxClosedForm {Mr : ℕ} (ρ : ℝ) (U1 : Matrix (Fin Mr) (Fin Mr) ℂ)
    (lam : Fin Mr → ℝ) : (auxClosedForm ρ U1 lam).IsHermitian := by
  rw [auxClosedForm_def]
  have hD : (Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ))).IsHermitian :=
    isHermitian_diagonal_ofReal _
  calc (U1 * Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ)) * U1ᴴ)ᴴ
      = U1ᴴᴴ * (Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ)))ᴴ * U1ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U1 * Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ)) * U1ᴴ := by
          rw [Matrix.conjTranspose_conjTranspose, hD.eq]

/-- For $\rho > 0$ and unitary $\mathbf{U}_1 \in \mathrm{U}(M_r)$, `auxClosedForm ρ U1 lam` is
strictly positive definite for every real spectrum $\lambda : \mathrm{Fin}\,M_r \to \mathbb{R}$. -/
theorem posDef_auxClosedForm {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U1 : Matrix (Fin Mr) (Fin Mr) ℂ) (hU1 : U1 ∈ Matrix.unitaryGroup (Fin Mr) ℂ)
    (lam : Fin Mr → ℝ) : (auxClosedForm ρ U1 lam).PosDef := by
  have hU1R : U1 * U1ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU1
  have hU1L : U1ᴴ * U1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU1
  have hU1_unit : IsUnit U1 := ⟨⟨U1, U1ᴴ, hU1R, hU1L⟩, rfl⟩
  have hD : (Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ (RCLike.ofReal_pos (K := ℂ)).mpr (auxQuadRoot_pos hρ (lam i))
  rw [auxClosedForm_def, ← Matrix.star_eq_conjTranspose]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff hU1_unit |>.mpr hD

/-- Stationarity equation: for $\rho > 0$ and unitary $\mathbf{U}_1$,
$\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} =
\mathbf{U}_1 \mathrm{diag}(\lambda) \mathbf{U}_1^{\mathrm{H}}$
for $\mathbf{Y} = \mathrm{auxClosedForm}(\rho, \mathbf{U}_1, \lambda)$. -/
theorem auxClosedForm_solves_matrix_eq {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U1 : Matrix (Fin Mr) (Fin Mr) ℂ) (hU1 : U1 ∈ Matrix.unitaryGroup (Fin Mr) ℂ)
    (lam : Fin Mr → ℝ) :
    let Q := U1 * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * U1ᴴ
    let Y := auxClosedForm ρ U1 lam
    Y - (ρ⁻¹ : ℂ) • Y⁻¹ = Q := by
  dsimp only
  have hU1R : U1 * U1ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU1
  have hU1L : U1ᴴ * U1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU1
  set D : Matrix (Fin Mr) (Fin Mr) ℂ :=
    Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ))
  set Dinv : Matrix (Fin Mr) (Fin Mr) ℂ :=
    Matrix.diagonal (fun i ↦ ((auxQuadRoot ρ (lam i))⁻¹ : ℂ))
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with i
    exact_mod_cast mul_inv_cancel₀ (auxQuadRoot_pos hρ (lam i)).ne'
  have hYinv : (auxClosedForm ρ U1 lam)⁻¹ = U1 * Dinv * U1ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [auxClosedForm_def]
    calc (U1 * D * U1ᴴ) * (U1 * Dinv * U1ᴴ)
        = U1 * (D * (U1ᴴ * U1) * Dinv) * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U1 * (D * Dinv) * U1ᴴ := by rw [hU1L, Matrix.mul_one]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hU1R]
  rw [hYinv, auxClosedForm_def]
  have hsub : U1 * D * U1ᴴ - (ρ⁻¹ : ℂ) • (U1 * Dinv * U1ᴴ) =
      U1 * (D - (ρ⁻¹ : ℂ) • Dinv) * U1ᴴ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul]
  change U1 * D * U1ᴴ - (ρ⁻¹ : ℂ) • (U1 * Dinv * U1ᴴ) = _
  rw [hsub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [D, Dinv, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    exact_mod_cast auxQuadRoot_sub_inv hρ (lam i)
  · simp [D, Dinv, hij]

/-- Global optimality and uniqueness: for $\rho > 0$, unitary $\mathbf{U}_1$, and
$\mathbf{Q} = \mathbf{U}_1 \mathrm{diag}(\lambda) \mathbf{U}_1^{\mathrm{H}}$, the matrix
$\mathbf{Y}^* = \mathrm{auxClosedForm}(\rho, \mathbf{U}_1, \lambda)$ uniquely minimizes
$-\ln \det(\mathbf{Y}) + \frac{\rho}{2}\|\mathbf{Y} - \mathbf{Q}\|_F^2$ over all
positive-definite $\mathbf{Y} \succ \mathbf{0}$. -/
theorem auxClosedForm_isUniqueMinOn_posDef {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U1 : Matrix (Fin Mr) (Fin Mr) ℂ) (hU1 : U1 ∈ Matrix.unitaryGroup (Fin Mr) ℂ)
    (lam : Fin Mr → ℝ) :
    let Q := U1 * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * U1ᴴ
    let YStar := auxClosedForm ρ U1 lam
    ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
      (-Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2 ≤
        -Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2) ∧
      (-Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2 =
        -Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2 ↔ Y = YStar) := by
  dsimp only
  intro Y hY
  have hU1R : U1 * U1ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU1
  have hU1L : U1ᴴ * U1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU1
  have hU1_unit : IsUnit U1 := ⟨⟨U1, U1ᴴ, hU1R, hU1L⟩, rfl⟩
  have hU1H_mem : U1ᴴ ∈ Matrix.unitaryGroup (Fin Mr) ℂ := Unitary.star_mem hU1
  set Dlam : Matrix (Fin Mr) (Fin Mr) ℂ := Matrix.diagonal (fun i ↦ (lam i : ℂ))
  set Dstar : Matrix (Fin Mr) (Fin Mr) ℂ :=
    Matrix.diagonal (fun i ↦ (auxQuadRoot ρ (lam i) : ℂ))
  set Q := U1 * Dlam * U1ᴴ
  set YStar := auxClosedForm ρ U1 lam
  set YHat := U1ᴴ * Y * U1
  have hYHat : YHat.PosDef := by
    simpa only [YHat, Matrix.star_eq_conjTranspose] using
      Matrix.IsUnit.posDef_star_left_conjugate_iff hU1_unit |>.mpr hY
  have hdet_hat : YHat.det = Y.det := by
    calc (U1ᴴ * Y * U1).det = U1ᴴ.det * Y.det * U1.det := by simp [Matrix.det_mul]
      _ = Y.det * (U1ᴴ * U1).det := by rw [Matrix.det_mul]; ring
      _ = Y.det := by rw [hU1L, Matrix.det_one, mul_one]
  have hdet_star : YStar.det = ((∏ i : Fin Mr, auxQuadRoot ρ (lam i) : ℝ) : ℂ) := by
    calc (U1 * Dstar * U1ᴴ).det = U1.det * Dstar.det * U1ᴴ.det := by simp [Matrix.det_mul]
      _ = Dstar.det * (U1 * U1ᴴ).det := by rw [Matrix.det_mul]; ring
      _ = Dstar.det := by rw [hU1R, Matrix.det_one, mul_one]
      _ = ((∏ i : Fin Mr, auxQuadRoot ρ (lam i) : ℝ) : ℂ) := by
            simp [Dstar, Matrix.det_diagonal]
  have hdiag_pos (i : Fin Mr) : 0 < (YHat i i).re := (RCLike.pos_iff.mp hYHat.diag_pos).1
  have hdiag_im (i : Fin Mr) : (YHat i i).im = 0 := (RCLike.pos_iff.mp hYHat.diag_pos).2
  have hdiag_eq (i : Fin Mr) : YHat i i = ((YHat i i).re : ℂ) :=
    Complex.ext rfl (by simp [hdiag_im i])
  have hdet_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY.det_pos).1
  have hHadamard : Y.det.re ≤ ∏ i : Fin Mr, (YHat i i).re := by
    have h := Complex.re_le_re hYHat.posSemidef.det_le_prod_diag_of_fischer
    have hprod : (∏ i : Fin Mr, YHat i i) = ((∏ i : Fin Mr, (YHat i i).re : ℝ) : ℂ) := by
      push_cast
      exact Finset.prod_congr rfl fun i _ ↦ hdiag_eq i
    rwa [hdet_hat, hprod, Complex.ofReal_re] at h
  have hlog_Y : Real.log Y.det.re ≤ ∑ i : Fin Mr, Real.log (YHat i i).re := by
    have h1 := Real.log_le_log hdet_pos hHadamard
    rwa [Real.log_prod fun i _ ↦ (hdiag_pos i).ne'] at h1
  have hlog_star : Real.log YStar.det.re = ∑ i : Fin Mr, Real.log (auxQuadRoot ρ (lam i)) := by
    rw [hdet_star, Complex.ofReal_re, Real.log_prod fun i _ ↦ (auxQuadRoot_pos hρ (lam i)).ne']
  have hconj_Y : Y - Q = U1 * (YHat - Dlam) * U1ᴴ := by
    calc Y - U1 * Dlam * U1ᴴ
        = (U1 * U1ᴴ) * Y * (U1 * U1ᴴ) - U1 * Dlam * U1ᴴ := by
            rw [hU1R, Matrix.one_mul, Matrix.mul_one]
      _ = U1 * (U1ᴴ * Y * U1 - Dlam) * U1ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hconj_star : YStar - Q = U1 * (Dstar - Dlam) * U1ᴴ := by
    change U1 * Dstar * U1ᴴ - U1 * Dlam * U1ᴴ = U1 * (Dstar - Dlam) * U1ᴴ
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hnorm_Y : ‖Y - Q‖ ^ 2 =
      (∑ i : Fin Mr, ((YHat i i).re - lam i) ^ 2) +
        ∑ i : Fin Mr, ∑ j ∈ Finset.univ.erase i, Complex.normSq (YHat i j) := by
    have hunit : ‖Y - Q‖ ^ 2 = ‖YHat - Dlam‖ ^ 2 := by
      rw [hconj_Y]
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.frobenius_norm_sq_conj_unitary U1ᴴ (YHat - Dlam) hU1H_mem
    rw [hunit, Matrix.frobenius_norm_sq_eq_sum_normSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have hentry : (YHat - Dlam) i i = (((YHat i i).re - lam i : ℝ) : ℂ) := by
        rw [Matrix.sub_apply, hdiag_eq i]
        simp [Dlam]
      rw [hentry, Complex.normSq_ofReal, sq]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [Dlam, hne]
  have hnorm_star : ‖YStar - Q‖ ^ 2 = ∑ i : Fin Mr, (auxQuadRoot ρ (lam i) - lam i) ^ 2 := by
    have hunit : ‖YStar - Q‖ ^ 2 = ‖Dstar - Dlam‖ ^ 2 := by
      rw [hconj_star]
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.frobenius_norm_sq_conj_unitary U1ᴴ (Dstar - Dlam) hU1H_mem
    rw [hunit, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hentry : (Dstar - Dlam) i i = ((auxQuadRoot ρ (lam i) - lam i : ℝ) : ℂ) := by
        simp [Dstar, Dlam]
      rw [hentry, Complex.normSq_ofReal, sq]
    · intro j _ hji
      simp [Dstar, Dlam, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  set S_scalar : ℝ := ∑ i : Fin Mr,
    (scalarAuxObj ρ (lam i) (YHat i i).re - scalarAuxObj ρ (lam i) (auxQuadRoot ρ (lam i)))
  set S_had : ℝ := (∑ i : Fin Mr, Real.log (YHat i i).re) - Real.log Y.det.re
  set S_off : ℝ := ∑ i : Fin Mr, ∑ j ∈ Finset.univ.erase i, Complex.normSq (YHat i j)
  have hS_scalar : 0 ≤ S_scalar :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (scalarAuxObj_le hρ (lam i) (hdiag_pos i))
  have hS_had : 0 ≤ S_had := sub_nonneg.mpr hlog_Y
  have hS_off : 0 ≤ S_off :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hdiff : (-Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2) -
      (-Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2) =
      S_scalar + S_had + (ρ / 2) * S_off := by
    simp only [S_scalar, S_had, S_off, scalarAuxObj_def, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hnorm_Y, hnorm_star,
      hlog_star]
    ring
  have hle : -Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2 ≤
      -Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2 := by
    have hnonneg : 0 ≤ S_scalar + S_had + (ρ / 2) * S_off :=
      add_nonneg (add_nonneg hS_scalar hS_had) (mul_nonneg (by positivity) hS_off)
    linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hzero : S_scalar + S_had + (ρ / 2) * S_off = 0 := by linarith
  have hmul_nonneg : 0 ≤ (ρ / 2) * S_off := mul_nonneg (by positivity) hS_off
  have hS_scalar0 : S_scalar = 0 := by linarith
  have hS_off0 : S_off = 0 := by
    have hmul0 : (ρ / 2) * S_off = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  have hdiag_star (i : Fin Mr) : YHat i i = Dstar i i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      sub_nonneg.mpr (scalarAuxObj_le hρ (lam j) (hdiag_pos j)))).mp hS_scalar0 i
      (Finset.mem_univ i)
    have hre := (scalarAuxObj_eq_iff hρ (lam i) (hdiag_pos i)).mp (sub_eq_zero.mp hi)
    rw [hdiag_eq i, hre]
    simp [Dstar]
  have hoff_star (i j : Fin Mr) (hij : i ≠ j) : YHat i j = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg _)).mp hS_off0 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
      Complex.normSq_nonneg _)).mp hi j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    exact Complex.normSq_eq_zero.mp hj
  have hYHat_eq : YHat = Dstar := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag_star i
    · simp [Dstar, hij, hoff_star i j hij]
  calc Y = (U1 * U1ᴴ) * Y * (U1 * U1ᴴ) := by rw [hU1R, Matrix.one_mul, Matrix.mul_one]
    _ = U1 * YHat * U1ᴴ := by simp only [YHat, Matrix.mul_assoc]
    _ = U1 * Dstar * U1ᴴ := by rw [hYHat_eq]
    _ = YStar := rfl

end UnitaryClosedForm

/-! ### Spectral-Theorem Specialization for Arbitrary Hermitian Targets -/

section HermitianClosedForm

/-- Closed-form solution for an arbitrary Hermitian matrix $\mathbf{Q}$ via its spectral
decomposition $\mathbf{Q} = \mathbf{U}_1 \mathrm{diag}(\lambda) \mathbf{U}_1^{\mathrm{H}}$. -/
def auxClosedFormOfHermitian {Mr : ℕ} (ρ : ℝ) {Q : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hQ : Q.IsHermitian) : Matrix (Fin Mr) (Fin Mr) ℂ :=
  auxClosedForm ρ (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ) hQ.eigenvalues

/-- Definitional expansion of `auxClosedFormOfHermitian`. -/
theorem auxClosedFormOfHermitian_def {Mr : ℕ} (ρ : ℝ) {Q : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hQ : Q.IsHermitian) :
    auxClosedFormOfHermitian ρ hQ =
      auxClosedForm ρ (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ) hQ.eigenvalues := rfl

/-- `auxClosedFormOfHermitian ρ hQ` is Hermitian. -/
theorem isHermitian_auxClosedFormOfHermitian {Mr : ℕ} (ρ : ℝ) {Q : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hQ : Q.IsHermitian) : (auxClosedFormOfHermitian ρ hQ).IsHermitian :=
  isHermitian_auxClosedForm ρ _ _

/-- For $\rho > 0$ and any Hermitian matrix $\mathbf{Q}$, `auxClosedFormOfHermitian ρ hQ` is
strictly positive definite. -/
theorem posDef_auxClosedFormOfHermitian {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {Q : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian) :
    (auxClosedFormOfHermitian ρ hQ).PosDef :=
  posDef_auxClosedForm hρ _ hQ.eigenvectorUnitary.2 hQ.eigenvalues

private lemma spectral_eq_mul_diagonal {Mr : ℕ} {Q : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hQ : Q.IsHermitian) :
    Q = (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ) *
      Matrix.diagonal (fun i ↦ (hQ.eigenvalues i : ℂ)) *
      (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)ᴴ := by
  conv_lhs => rw [hQ.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-- For $\rho > 0$ and any Hermitian matrix $\mathbf{Q}$,
$\mathbf{Y} = \mathrm{auxClosedFormOfHermitian}(\rho, h_Q)$ solves
$\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$. -/
theorem auxClosedFormOfHermitian_solves_matrix_eq {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {Q : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian) :
    let Y := auxClosedFormOfHermitian ρ hQ
    Y - (ρ⁻¹ : ℂ) • Y⁻¹ = Q := by
  dsimp only
  rw [auxClosedFormOfHermitian_def]
  have h := auxClosedForm_solves_matrix_eq hρ
    (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
    hQ.eigenvectorUnitary.2 hQ.eigenvalues
  simpa only [← spectral_eq_mul_diagonal hQ] using h

/-- For $\rho > 0$ and any Hermitian matrix $\mathbf{Q}$, `auxClosedFormOfHermitian ρ hQ` is the
unique global minimizer of $-\ln \det(\mathbf{Y}) + \frac{\rho}{2}\|\mathbf{Y} - \mathbf{Q}\|_F^2$
over all positive-definite $\mathbf{Y} \succ \mathbf{0}$. -/
theorem auxClosedFormOfHermitian_isUniqueMinOn_posDef {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {Q : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian) :
    let YStar := auxClosedFormOfHermitian ρ hQ
    ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
      (-Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2 ≤
        -Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2) ∧
      (-Real.log YStar.det.re + (ρ / 2) * ‖YStar - Q‖ ^ 2 =
        -Real.log Y.det.re + (ρ / 2) * ‖Y - Q‖ ^ 2 ↔ Y = YStar) := by
  dsimp only
  rw [auxClosedFormOfHermitian_def]
  have h := auxClosedForm_isUniqueMinOn_posDef hρ
    (hQ.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
    hQ.eigenvectorUnitary.2 hQ.eigenvalues
  simpa only [← spectral_eq_mul_diagonal hQ] using h

private lemma posDef_mul_inv {Mr : ℕ} {A : Matrix (Fin Mr) (Fin Mr) ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 := by
  have hdet_pos : 0 < A.det.re := (RCLike.pos_iff.mp hA.det_pos).1
  have hdet_ne : A.det ≠ 0 := fun h ↦ by simp [h] at hdet_pos
  exact Matrix.mul_nonsing_inv A (IsUnit.mk0 A.det hdet_ne)

private lemma posDef_inv_spectral {Mr : ℕ} {A : Matrix (Fin Mr) (Fin Mr) ℂ} (hA : A.PosDef) :
    let U : Matrix (Fin Mr) (Fin Mr) ℂ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
    A⁻¹ =
      U * Matrix.diagonal (fun i ↦ Complex.ofReal (hA.isHermitian.eigenvalues i)⁻¹) * Uᴴ := by
  dsimp only
  set U : Matrix (Fin Mr) (Fin Mr) ℂ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
  set D : Matrix (Fin Mr) (Fin Mr) ℂ :=
    Matrix.diagonal (fun i ↦ Complex.ofReal (hA.isHermitian.eigenvalues i))
  set Dinv : Matrix (Fin Mr) (Fin Mr) ℂ :=
    Matrix.diagonal (fun i ↦ Complex.ofReal (hA.isHermitian.eigenvalues i)⁻¹)
  have hUR : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hUL : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with i
    exact_mod_cast mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
  have hA_eq : A = U * D * Uᴴ := spectral_eq_mul_diagonal hA.isHermitian
  apply Matrix.inv_eq_right_inv
  calc A * (U * Dinv * Uᴴ)
      = (U * D * Uᴴ) * (U * Dinv * Uᴴ) := by rw [hA_eq]
    _ = U * (D * (Uᴴ * U) * Dinv) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * Dinv) * Uᴴ := by rw [hUL, Matrix.mul_one]
    _ = 1 := by rw [hDDinv, Matrix.mul_one, hUR]

private lemma trace_re_conj_diagonal_mul_conj_diagonal {Mr : ℕ}
    (U V : Matrix (Fin Mr) (Fin Mr) ℂ) (d e : Fin Mr → ℝ) :
    ((U * Matrix.diagonal (fun i ↦ Complex.ofReal (d i)) * Uᴴ) *
      (V * Matrix.diagonal (fun j ↦ Complex.ofReal (e j)) * Vᴴ)).trace.re =
      ∑ i : Fin Mr, ∑ j : Fin Mr, d i * e j * Complex.normSq ((Uᴴ * V) i j) := by
  set D : Matrix (Fin Mr) (Fin Mr) ℂ := Matrix.diagonal (fun i ↦ Complex.ofReal (d i))
  set E : Matrix (Fin Mr) (Fin Mr) ℂ := Matrix.diagonal (fun j ↦ Complex.ofReal (e j))
  set W : Matrix (Fin Mr) (Fin Mr) ℂ := Uᴴ * V
  have hcyc : ((U * D * Uᴴ) * (V * E * Vᴴ)).trace = (Wᴴ * D * W * E).trace := by
    have h1 : (U * D * Uᴴ) * (V * E * Vᴴ) = (U * D * W * E) * Vᴴ := by
      simp only [W, Matrix.mul_assoc]
    have hWH : Wᴴ = Vᴴ * U := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, Matrix.trace_mul_comm, hWH]
    simp only [Matrix.mul_assoc]
  have htr : (Wᴴ * D * W * E).trace =
      ∑ j : Fin Mr, ∑ i : Fin Mr, ((d i * e j * Complex.normSq (W i j) : ℝ) : ℂ) := by
    have htr_def : (Wᴴ * D * W * E).trace = ∑ j : Fin Mr, (Wᴴ * D * W * E) j j := rfl
    rw [htr_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hnorm : star (W i j) * W i j = (Complex.normSq (W i j) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    calc (star (W i j) * Complex.ofReal (d i) * W i j) * Complex.ofReal (e j)
        = Complex.ofReal (d i) * Complex.ofReal (e j) * (star (W i j) * W i j) := by ring
      _ = ((d i * e j * Complex.normSq (W i j) : ℝ) : ℂ) := by
            rw [hnorm]; push_cast; ring
  rw [hcyc, htr, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _

private lemma trace_re_sub_mul_inv_sub_inv_nonpos {Mr : ℕ}
    {A B : Matrix (Fin Mr) (Fin Mr) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ((A - B) * (A⁻¹ - B⁻¹)).trace.re ≤ 0 := by
  set U : Matrix (Fin Mr) (Fin Mr) ℂ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
  set V : Matrix (Fin Mr) (Fin Mr) ℂ :=
    (hB.isHermitian.eigenvectorUnitary : Matrix (Fin Mr) (Fin Mr) ℂ)
  set μ : Fin Mr → ℝ := hA.isHermitian.eigenvalues
  set ν : Fin Mr → ℝ := hB.isHermitian.eigenvalues
  set W : Matrix (Fin Mr) (Fin Mr) ℂ := Uᴴ * V
  have hUR : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hVL : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.2
  have hWL : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Vᴴ * U) * (Uᴴ * V) := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUR, Matrix.mul_one, hVL]
  have hW_normSq : ∑ i : Fin Mr, ∑ j : Fin Mr, Complex.normSq (W i j) = (Mr : ℝ) := by
    rw [← Matrix.frobenius_norm_sq_eq_sum_normSq, norm_sq_eq_re_inner (𝕜 := ℂ) W,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hWL, Matrix.trace_one,
      Fintype.card_fin]
    simp
  have hA_eq : A = U * Matrix.diagonal (fun i ↦ Complex.ofReal (μ i)) * Uᴴ :=
    spectral_eq_mul_diagonal hA.isHermitian
  have hB_eq : B = V * Matrix.diagonal (fun j ↦ Complex.ofReal (ν j)) * Vᴴ :=
    spectral_eq_mul_diagonal hB.isHermitian
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ Complex.ofReal (μ i)⁻¹) * Uᴴ :=
    posDef_inv_spectral hA
  have hBinv_eq : B⁻¹ = V * Matrix.diagonal (fun j ↦ Complex.ofReal (ν j)⁻¹) * Vᴴ :=
    posDef_inv_spectral hB
  have hABinv : (A * B⁻¹).trace.re =
      ∑ i : Fin Mr, ∑ j : Fin Mr, (μ i / ν j) * Complex.normSq (W i j) := by
    have h := trace_re_conj_diagonal_mul_conj_diagonal U V μ (fun j ↦ (ν j)⁻¹)
    rw [← hA_eq, ← hBinv_eq] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]
  have hBAinv : (B * A⁻¹).trace.re =
      ∑ i : Fin Mr, ∑ j : Fin Mr, (ν j / μ i) * Complex.normSq (W i j) := by
    have h := trace_re_conj_diagonal_mul_conj_diagonal V U ν (fun i ↦ (μ i)⁻¹)
    rw [← hB_eq, ← hAinv_eq] at h
    rw [h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : (Vᴴ * U) j i = star (W i j) := by
      rw [← Matrix.conjTranspose_apply]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hconj, Complex.star_def, Complex.normSq_conj, div_eq_mul_inv]
  have hsplit : (A - B) * (A⁻¹ - B⁻¹) = 1 - A * B⁻¹ - B * A⁻¹ + 1 := by
    calc (A - B) * (A⁻¹ - B⁻¹)
        = A * A⁻¹ - A * B⁻¹ - B * A⁻¹ + B * B⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
      _ = 1 - A * B⁻¹ - B * A⁻¹ + 1 := by
            rw [posDef_mul_inv hA, posDef_mul_inv hB]
  have htr_re : ((A - B) * (A⁻¹ - B⁻¹)).trace.re =
      ∑ i : Fin Mr, ∑ j : Fin Mr, (2 - (μ i / ν j + ν j / μ i)) * Complex.normSq (W i j) := by
    rw [hsplit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin]
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
    rw [hABinv, hBAinv]
    have h2 : (Mr : ℝ) - ∑ i : Fin Mr, ∑ j : Fin Mr, (μ i / ν j) * Complex.normSq (W i j) -
        ∑ i : Fin Mr, ∑ j : Fin Mr, (ν j / μ i) * Complex.normSq (W i j) + (Mr : ℝ) =
        2 * (Mr : ℝ) -
          ∑ i : Fin Mr, ∑ j : Fin Mr, (μ i / ν j + ν j / μ i) * Complex.normSq (W i j) := by
      simp only [add_mul, Finset.sum_add_distrib]
      ring
    rw [h2, ← hW_normSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr_re]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hμ : 0 < μ i := hA.eigenvalues_pos i
  have hν : 0 < ν j := hB.eigenvalues_pos j
  have h2le : 2 ≤ μ i / ν j + ν j / μ i := by
    have hsq : 0 ≤ (μ i - ν j) ^ 2 := sq_nonneg _
    have hpos : 0 < μ i * ν j := mul_pos hμ hν
    have hdiff : μ i / ν j + ν j / μ i - 2 = (μ i - ν j) ^ 2 / (μ i * ν j) := by
      field_simp
      ring
    linarith [div_nonneg hsq hpos.le]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2le) (Complex.normSq_nonneg _)

/-- Uniqueness of the positive-definite solution to the stationarity equation: for $\rho > 0$
and any Hermitian matrix $\mathbf{Q}$, any $\mathbf{Y} \succ \mathbf{0}$ satisfying
$\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$ equals `auxClosedFormOfHermitian ρ hQ`. -/
theorem eq_auxClosedFormOfHermitian_of_sub_inv_eq {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {Q Y : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian) (hY : Y.PosDef)
    (hEq : Y - (ρ⁻¹ : ℂ) • Y⁻¹ = Q) : Y = auxClosedFormOfHermitian ρ hQ := by
  set Y₁ := auxClosedFormOfHermitian ρ hQ
  have hY₁ : Y₁.PosDef := posDef_auxClosedFormOfHermitian hρ hQ
  have hEq₁ : Y₁ - (ρ⁻¹ : ℂ) • Y₁⁻¹ = Q := auxClosedFormOfHermitian_solves_matrix_eq hρ hQ
  have hdiff : Y - Y₁ = (ρ⁻¹ : ℂ) • (Y⁻¹ - Y₁⁻¹) := by
    calc Y - Y₁
        = (Y - (ρ⁻¹ : ℂ) • Y⁻¹) - (Y₁ - (ρ⁻¹ : ℂ) • Y₁⁻¹) + (ρ⁻¹ : ℂ) • (Y⁻¹ - Y₁⁻¹) := by
            rw [smul_sub]
            abel
      _ = (ρ⁻¹ : ℂ) • (Y⁻¹ - Y₁⁻¹) := by rw [hEq, hEq₁, sub_self, zero_add]
  have hnorm_sq : ‖Y - Y₁‖ ^ 2 = ρ⁻¹ * ((Y - Y₁) * (Y⁻¹ - Y₁⁻¹)).trace.re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (Y - Y₁),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      (hY.isHermitian.sub hY₁.isHermitian).eq]
    have hmul : (Y - Y₁) * (Y - Y₁) = (ρ⁻¹ : ℂ) • ((Y - Y₁) * (Y⁻¹ - Y₁⁻¹)) := by
      conv_lhs => rhs; rw [hdiff]
      rw [Matrix.mul_smul]
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
    have hcoe : (ρ⁻¹ : ℂ) = Complex.ofReal ρ⁻¹ := (Complex.ofReal_inv ρ).symm
    change ((ρ⁻¹ : ℂ) * ((Y - Y₁) * (Y⁻¹ - Y₁⁻¹)).trace).re = _
    rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hle0 : ‖Y - Y₁‖ ^ 2 ≤ 0 := by
    rw [hnorm_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (trace_re_sub_mul_inv_sub_inv_nonpos hY hY₁)
  have hnorm0 : ‖Y - Y₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end HermitianClosedForm

/-! ### First-Order Stationarity Condition (Appendix A, Eq. (20)) -/

section FirstOrderStationarity

private lemma trace_mul_re_eq_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  refine Complex.ext rfl ?_
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : (star (A * B).trace).im = -(A * B).trace.im := Complex.conj_im _
  rw [hconj] at him
  simp only [Complex.ofReal_im]
  linarith

private lemma frobenius_norm_sq_add_smul {Mr : ℕ}
    {Q Y Δ : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian)
    (hY : Y.PosDef) (hΔ : Δ.IsHermitian) (t : ℝ) :
    ‖Y + (t : ℂ) • Δ - Q‖ ^ 2 =
      ‖Y - Q‖ ^ 2 + 2 * ((Y - Q) * Δ).trace.re * t + ‖Δ‖ ^ 2 * t ^ 2 := by
  have hsplit : Y + (t : ℂ) • Δ - Q = (Y - Q) + (t : ℂ) • Δ := by abel
  rw [hsplit, norm_add_sq (𝕜 := ℂ) (Y - Q) ((t : ℂ) • Δ)]
  have hYQ : (Y - Q).IsHermitian := hY.isHermitian.sub hQ
  have htr : ((Y - Q) * Δ).trace = (((Y - Q) * Δ).trace.re : ℂ) :=
    (trace_mul_re_eq_of_isHermitian hYQ hΔ).symm
  have hinner : RCLike.re (inner ℂ (Y - Q) ((t : ℂ) • Δ)) =
      ((Y - Q) * Δ).trace.re * t := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, hYQ.eq, htr]
    change ((t : ℂ) * (((Y - Q) * Δ).trace.re : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    ring
  have hnorm_smul : ‖(t : ℂ) • Δ‖ ^ 2 = ‖Δ‖ ^ 2 * t ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hinner, hnorm_smul]
  ring

/-- Directional derivative of the auxiliary matrix subproblem objective
$-\ln \det(\mathbf{Y}) + \frac{\rho}{2}\|\mathbf{Y} - \mathbf{Q}\|_F^2$ along any Hermitian
perturbation $\Delta$ at $\mathbf{Y} \succ \mathbf{0}$. -/
theorem hasDerivAt_auxObjective_hermitian {Mr : ℕ} (ρ : ℝ)
    {Q Y Δ : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian)
    (hY : Y.PosDef) (hΔ : Δ.IsHermitian) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.log (Y + (t : ℂ) • Δ).det.re +
        (ρ / 2) * ‖Y + (t : ℂ) • Δ - Q‖ ^ 2)
      (((-Y⁻¹ + (ρ : ℂ) • (Y - Q)) * Δ).trace.re) 0 := by
  have hdet_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY.det_pos).1
  have hdet_im : Y.det.im = 0 := by
    have hconj : star Y.det = Y.det := by
      rw [← Matrix.det_conjTranspose, hY.isHermitian.eq]
    have him : (star Y.det).im = -Y.det.im := Complex.conj_im _
    rw [hconj] at him
    linarith
  have hY_det_re : Y.det = (Y.det.re : ℂ) := Complex.ext rfl (by simp [hdet_im])
  have hYinv_tr : (Y⁻¹ * Δ).trace = (((Y⁻¹ * Δ).trace.re : ℝ) : ℂ) :=
    (trace_mul_re_eq_of_isHermitian hY.inv.isHermitian hΔ).symm
  have hdet_re_deriv :
      HasDerivAt (fun t : ℝ ↦ (Y + (t : ℂ) • Δ).det.re)
        (Y.det.re * (Y⁻¹ * Δ).trace.re) 0 := by
    have h := (Complex.reCLM.hasFDerivAt (x := Y.det)).comp_hasDerivAt_of_eq 0
      (hasDerivAt_det_add_smul hY Δ) (by simp)
    have hval : Complex.reCLM (Y.det * (Y⁻¹ * Δ).trace) = Y.det.re * (Y⁻¹ * Δ).trace.re := by
      rw [hY_det_re, hYinv_tr, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re,
        Complex.ofReal_re, Complex.ofReal_re]
    simpa only [Function.comp_def, Complex.reCLM_apply, hval] using h
  have hlog_deriv :
      HasDerivAt (fun t : ℝ ↦ -Real.log (Y + (t : ℂ) • Δ).det.re)
        (-(Y⁻¹ * Δ).trace.re) 0 := by
    have h0 : (Y + ((0 : ℝ) : ℂ) • Δ).det.re ≠ 0 := by
      simpa using hdet_pos.ne'
    have hlog := hdet_re_deriv.log h0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hlog
    rw [mul_div_cancel_left₀ _ hdet_pos.ne'] at hlog
    exact hlog.neg
  have hquad_deriv :
      HasDerivAt (fun t : ℝ ↦ (ρ / 2) * ‖Y + (t : ℂ) • Δ - Q‖ ^ 2)
        (ρ * ((Y - Q) * Δ).trace.re) 0 := by
    have hfun : (fun t : ℝ ↦ (ρ / 2) * ‖Y + (t : ℂ) • Δ - Q‖ ^ 2) =
        fun t : ℝ ↦ (ρ / 2) *
          (‖Y - Q‖ ^ 2 + 2 * ((Y - Q) * Δ).trace.re * t + ‖Δ‖ ^ 2 * t ^ 2) := by
      funext t
      rw [frobenius_norm_sq_add_smul hQ hY hΔ t]
    rw [hfun]
    have ht1 : HasDerivAt (fun t : ℝ ↦ 2 * ((Y - Q) * Δ).trace.re * t)
        (2 * ((Y - Q) * Δ).trace.re * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (2 * ((Y - Q) * Δ).trace.re)
    have ht2 : HasDerivAt (fun t : ℝ ↦ ‖Δ‖ ^ 2 * t ^ 2)
        (‖Δ‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖Δ‖ ^ 2)
    have hpoly := ((hasDerivAt_const (0 : ℝ) (‖Y - Q‖ ^ 2)).add ht1).add ht2
    have hscaled := hpoly.const_mul (ρ / 2)
    have hval : (ρ / 2) *
        (0 + 2 * ((Y - Q) * Δ).trace.re * 1 + ‖Δ‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) =
        ρ * ((Y - Q) * Δ).trace.re := by
      norm_num
      ring
    rwa [hval] at hscaled
  have hsum := hlog_deriv.add hquad_deriv
  have hderiv_eq : -(Y⁻¹ * Δ).trace.re + ρ * ((Y - Q) * Δ).trace.re =
      (((-Y⁻¹ + (ρ : ℂ) • (Y - Q)) * Δ).trace.re) := by
    have hmat : (-Y⁻¹ + (ρ : ℂ) • (Y - Q)) * Δ =
        -(Y⁻¹ * Δ) + (ρ : ℂ) • ((Y - Q) * Δ) := by
      simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul]
    rw [hmat, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rwa [hderiv_eq] at hsum

/-- First-order stationarity characterization (Appendix A, Eq. (20)): for $\rho > 0$,
Hermitian $\mathbf{Q}$, and $\mathbf{Y} \succ \mathbf{0}$, the directional derivative vanishes
along all Hermitian perturbations $\Delta$ if and only if
$\mathbf{Y} - \rho^{-1}\mathbf{Y}^{-1} = \mathbf{Q}$. -/
theorem auxObjective_stationary_iff_matrix_eq {Mr : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {Q Y : Matrix (Fin Mr) (Fin Mr) ℂ} (hQ : Q.IsHermitian) (hY : Y.PosDef) :
    (∀ Δ : Matrix (Fin Mr) (Fin Mr) ℂ, Δ.IsHermitian →
      ((-Y⁻¹ + (ρ : ℂ) • (Y - Q)) * Δ).trace.re = 0) ↔
      Y - (ρ⁻¹ : ℂ) • Y⁻¹ = Q := by
  set M : Matrix (Fin Mr) (Fin Mr) ℂ := -Y⁻¹ + (ρ : ℂ) • (Y - Q)
  have hM : M.IsHermitian := by
    have hsmul : ((ρ : ℂ) • (Y - Q)).IsHermitian := by
      change ((ρ : ℂ) • (Y - Q))ᴴ = (ρ : ℂ) • (Y - Q)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (hY.isHermitian.sub hQ).eq]
    exact hY.inv.isHermitian.neg.add hsmul
  have hM_zero_iff : M = 0 ↔ Y - (ρ⁻¹ : ℂ) • Y⁻¹ = Q := by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    constructor
    · intro hM0
      have h1 : (ρ : ℂ) • (Y - Q) = Y⁻¹ := (neg_add_eq_zero.mp hM0).symm
      have h2 : Y - Q = (ρ⁻¹ : ℂ) • Y⁻¹ := by
        calc Y - Q = ((ρ⁻¹ : ℂ) * (ρ : ℂ)) • (Y - Q) := by
              rw [inv_mul_cancel₀ hρc, one_smul]
          _ = (ρ⁻¹ : ℂ) • ((ρ : ℂ) • (Y - Q)) := (smul_smul _ _ _).symm
          _ = (ρ⁻¹ : ℂ) • Y⁻¹ := by rw [h1]
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h2).trans (add_comm _ _))
    · intro hEq
      have h2 : Y - Q = (ρ⁻¹ : ℂ) • Y⁻¹ :=
        sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hEq).trans (add_comm _ _))
      have h1 : (ρ : ℂ) • (Y - Q) = Y⁻¹ := by
        rw [h2, smul_smul, mul_inv_cancel₀ hρc, one_smul]
      simp only [M, h1, neg_add_cancel]
  rw [← hM_zero_iff]
  constructor
  · intro hstat
    have htr : (M * M).trace.re = 0 := hstat M hM
    have hnorm2 : ‖M‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) M, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        hM.eq]
      exact htr
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm2)
  · intro hM0 Δ _
    rw [hM0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

end FirstOrderStationarity

/-! ### ADMM Auxiliary Subproblem Objectives and Global Optimality -/

section Subproblem

/-- Augmented Lagrangian objective for the ADMM auxiliary matrix subproblem in terms of the
effective channel $\mathbf{H}$ and precoder $\mathbf{G}$:
$-\ln \det(\mathbf{Y}) + \frac{\rho}{2}
\|\mathbf{Y} - \mathbf{I}_{M_r} - C \mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}} + \mathbf{Z}\|_F^2$. -/
def auxSubproblemObj {Mr Mt Ms : ℕ} (ρ C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) : ℝ :=
  -Real.log Y.det.re + (ρ / 2) * ‖Y - 1 - (C : ℂ) • (H * G * Gᴴ * Hᴴ) + Z‖ ^ 2

/-- Definitional expansion of `auxSubproblemObj`. -/
theorem auxSubproblemObj_def {Mr Mt Ms : ℕ} (ρ C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxSubproblemObj ρ C H G Z Y =
      -Real.log Y.det.re + (ρ / 2) * ‖Y - 1 - (C : ℂ) • (H * G * Gᴴ * Hᴴ) + Z‖ ^ 2 := rfl

/-- Reduced augmented Lagrangian objective after substituting the SVD precoder
$\mathbf{G} = \mathbf{V}\mathbf{A}^{1/2}$:
$-\ln \det(\mathbf{Y}) + \frac{\rho}{2}
\|\mathbf{Y} - \mathbf{I}_{M_r} - C \mathbf{U}\boldsymbol{\Lambda}\mathbf{A}
\boldsymbol{\Lambda}\mathbf{U}^{\mathrm{H}} + \mathbf{Z}\|_F^2$. -/
def auxReducedObj {Mr Ms : ℕ} (ρ C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) : ℝ :=
  -Real.log Y.det.re +
    (ρ / 2) *
      ‖Y - 1 -
        (C : ℂ) •
          (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
            Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) + Z‖ ^ 2

/-- Definitional expansion of `auxReducedObj`. -/
theorem auxReducedObj_def {Mr Ms : ℕ} (ρ C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxReducedObj ρ C U σ p Z Y =
      -Real.log Y.det.re +
        (ρ / 2) *
          ‖Y - 1 -
            (C : ℂ) •
              (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
                Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) + Z‖ ^ 2 := rfl

/-- Hermitian target matrix
$\mathbf{Q} = \mathbf{I}_{M_r} + C \mathbf{U}\boldsymbol{\Lambda}\mathbf{A}
\boldsymbol{\Lambda}\mathbf{U}^{\mathrm{H}} - \mathbf{Z}$. -/
def auxTargetMatrix {Mr Ms : ℕ} (C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ) : Matrix (Fin Mr) (Fin Mr) ℂ :=
  1 +
    (C : ℂ) •
      (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
        Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) - Z

/-- Definitional expansion of `auxTargetMatrix`. -/
theorem auxTargetMatrix_def {Mr Ms : ℕ} (C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxTargetMatrix C U σ p Z =
      1 +
        (C : ℂ) •
          (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
            Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) - Z := rfl

/-- Rank-free right-action reduction: whenever
$\mathbf{H}\mathbf{V} = \mathbf{U}\boldsymbol{\Lambda}$ and
$\mathbf{G} = \mathbf{V}\mathbf{A}^{1/2}$ ($p_j \ge 0$), `auxSubproblemObj` reduces
identically to `auxReducedObj` without requiring $\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}$
or a global SVD factorization of $\mathbf{H}$. -/
theorem auxSubproblemObj_eq_auxReducedObj_of_mul_right {Mr Mt Ms : ℕ} (ρ C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ)
    (hHV : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)))
    (hG : G = V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ)))
    (hp : ∀ j, 0 ≤ p j) :
    auxSubproblemObj ρ C H G Z Y = auxReducedObj ρ C U σ p Z Y := by
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  set Dsq : Matrix (Fin Ms) (Fin Ms) ℂ :=
    Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ))
  set Dp : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (p j : ℂ))
  have hDσH : Dσᴴ = Dσ := (isHermitian_diagonal_ofReal σ).eq
  have hDsqH : Dsqᴴ = Dsq := (isHermitian_diagonal_ofReal (fun j ↦ Real.sqrt (p j))).eq
  have hDsq_mul : Dsq * Dsq = Dp := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with j
    exact_mod_cast Real.mul_self_sqrt (hp j)
  have hHG : H * G = U * Dσ * Dsq := by
    rw [hG, ← Matrix.mul_assoc, hHV]
  have hprod : H * G * Gᴴ * Hᴴ = U * Dσ * Dp * Dσ * Uᴴ := by
    calc H * G * Gᴴ * Hᴴ
        = (H * G) * (H * G)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (U * Dσ * Dsq) * (U * Dσ * Dsq)ᴴ := by rw [hHG]
      _ = U * Dσ * (Dsq * Dsq) * Dσ * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, hDσH, hDsqH, Matrix.mul_assoc]
      _ = U * Dσ * Dp * Dσ * Uᴴ := by rw [hDsq_mul]
  rw [auxSubproblemObj_def, auxReducedObj_def, hprod]

/-- Under the truncated SVD $\mathbf{H} = \mathbf{U}\boldsymbol{\Lambda}\mathbf{V}^{\mathrm{H}}$
with $\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}_{M_s}$ and water-filling precoder
$\mathbf{G} = \mathbf{V}\mathbf{A}^{1/2}$ ($p_j \ge 0$), `auxSubproblemObj` reduces identically
to `auxReducedObj`. -/
theorem auxSubproblemObj_eq_auxReducedObj {Mr Mt Ms : ℕ} (ρ C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hV : Vᴴ * V = 1)
    (hG : G = V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ)))
    (hp : ∀ j, 0 ≤ p j) :
    auxSubproblemObj ρ C H G Z Y = auxReducedObj ρ C U σ p Z Y :=
  auxSubproblemObj_eq_auxReducedObj_of_mul_right ρ C H G U V σ p Z Y
    (by rw [hH, Matrix.mul_assoc, hV, Matrix.mul_one]) hG hp

/-- Whenever the dual variable $\mathbf{Z}$ is Hermitian, `auxTargetMatrix C U σ p Z` is
Hermitian. -/
theorem isHermitian_auxTargetMatrix {Mr Ms : ℕ} (C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ) (hZ : Z.IsHermitian) :
    (auxTargetMatrix C U σ p Z).IsHermitian := by
  rw [auxTargetMatrix_def]
  set M := U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
    Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ
  have hDσ : (Matrix.diagonal (fun j ↦ (σ j : ℂ))).IsHermitian :=
    isHermitian_diagonal_ofReal σ
  have hDp : (Matrix.diagonal (fun j ↦ (p j : ℂ))).IsHermitian :=
    isHermitian_diagonal_ofReal p
  have hM : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDσ.eq, hDp.eq,
      Matrix.mul_assoc]
  have hCM : ((C : ℂ) • M).IsHermitian := by
    change ((C : ℂ) • M)ᴴ = (C : ℂ) • M
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  exact (Matrix.isHermitian_one.add hCM).sub hZ

/-- Rewriting `auxReducedObj` in terms of `auxTargetMatrix`. -/
theorem auxReducedObj_eq_norm_sub {Mr Ms : ℕ} (ρ C : ℝ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxReducedObj ρ C U σ p Z Y =
      -Real.log Y.det.re + (ρ / 2) * ‖Y - auxTargetMatrix C U σ p Z‖ ^ 2 := by
  rw [auxReducedObj_def, auxTargetMatrix_def]
  have hmat : Y - 1 - (C : ℂ) • (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) *
      Matrix.diagonal (fun j ↦ (p j : ℂ)) * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) + Z =
      Y - (1 + (C : ℂ) • (U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) *
      Matrix.diagonal (fun j ↦ (p j : ℂ)) * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ) - Z) := by
    abel
  rw [hmat]

/-- Global optimality of the closed-form solution for the reduced subproblem objective: for
$\rho > 0$ and Hermitian $\mathbf{Z}$,
`auxClosedFormOfHermitian ρ (isHermitian_auxTargetMatrix C U σ p Z hZ)` is strictly positive
definite and is the unique global minimizer of `auxReducedObj ρ C U σ p Z` over all
positive-definite matrices $\mathbf{Y} \succ \mathbf{0}$. -/
theorem auxClosedForm_minimizes_auxReducedObj {Mr Ms : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (σ p : Fin Ms → ℝ)
    {Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hZ : Z.IsHermitian) :
    let hQ := isHermitian_auxTargetMatrix C U σ p Z hZ
    let YStar := auxClosedFormOfHermitian ρ hQ
    YStar.PosDef ∧
      ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
        auxReducedObj ρ C U σ p Z YStar ≤ auxReducedObj ρ C U σ p Z Y ∧
        (auxReducedObj ρ C U σ p Z YStar = auxReducedObj ρ C U σ p Z Y ↔ Y = YStar) := by
  dsimp only
  set hQ := isHermitian_auxTargetMatrix C U σ p Z hZ
  set YStar := auxClosedFormOfHermitian ρ hQ
  refine ⟨posDef_auxClosedFormOfHermitian hρ hQ, fun Y hY ↦ ?_⟩
  simp only [auxReducedObj_eq_norm_sub]
  exact auxClosedFormOfHermitian_isUniqueMinOn_posDef hρ hQ Y hY

/-- Global optimality of the closed-form solution for the full auxiliary subproblem objective
under the rank-free right-action relation $\mathbf{H}\mathbf{V} = \mathbf{U}\boldsymbol{\Lambda}$
and $\mathbf{G} = \mathbf{V}\mathbf{A}^{1/2}$. -/
theorem auxClosedForm_minimizes_auxSubproblemObj_of_mul_right {Mr Mt Ms : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) {Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hZ : Z.IsHermitian)
    (hHV : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)))
    (hG : G = V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ)))
    (hp : ∀ j, 0 ≤ p j) :
    let hQ := isHermitian_auxTargetMatrix C U σ p Z hZ
    let YStar := auxClosedFormOfHermitian ρ hQ
    YStar.PosDef ∧
      ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
        auxSubproblemObj ρ C H G Z YStar ≤ auxSubproblemObj ρ C H G Z Y ∧
        (auxSubproblemObj ρ C H G Z YStar = auxSubproblemObj ρ C H G Z Y ↔ Y = YStar) := by
  dsimp only
  simp only [auxSubproblemObj_eq_auxReducedObj_of_mul_right ρ C H G U V σ p Z _ hHV hG hp]
  exact auxClosedForm_minimizes_auxReducedObj hρ C U σ p hZ

/-- Global optimality of the closed-form solution for the full auxiliary subproblem objective
under the truncated SVD precoder substitution. -/
theorem auxClosedForm_minimizes_auxSubproblemObj {Mr Mt Ms : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ) {Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hZ : Z.IsHermitian)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hV : Vᴴ * V = 1)
    (hG : G = V * Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ)))
    (hp : ∀ j, 0 ≤ p j) :
    let hQ := isHermitian_auxTargetMatrix C U σ p Z hZ
    let YStar := auxClosedFormOfHermitian ρ hQ
    YStar.PosDef ∧
      ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
        auxSubproblemObj ρ C H G Z YStar ≤ auxSubproblemObj ρ C H G Z Y ∧
        (auxSubproblemObj ρ C H G Z YStar = auxSubproblemObj ρ C H G Z Y ↔ Y = YStar) :=
  auxClosedForm_minimizes_auxSubproblemObj_of_mul_right hρ C H G U V σ p hZ
    (by rw [hH, Matrix.mul_assoc, hV, Matrix.mul_one]) hG hp

/-- Rewriting `auxSubproblemObj` in norm-subtraction form
$-\ln \det(\mathbf{Y}) + \frac{\rho}{2}
\|\mathbf{Y} - (\mathbf{I}_{M_r} + C \mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}} - \mathbf{Z})\|_F^2$. -/
theorem auxSubproblemObj_eq_norm_sub {Mr Mt Ms : ℕ} (ρ C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (Z Y : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxSubproblemObj ρ C H G Z Y =
      -Real.log Y.det.re +
        (ρ / 2) * ‖Y - (1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z)‖ ^ 2 := by
  rw [auxSubproblemObj_def]
  have hmat : Y - 1 - (C : ℂ) • (H * G * Gᴴ * Hᴴ) + Z =
      Y - (1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z) := by
    abel
  rw [hmat]

/-- General global optimality of `auxClosedFormOfHermitian` for the full auxiliary subproblem
objective `auxSubproblemObj` for arbitrary Hermitian target
$\mathbf{Q} = \mathbf{I}_{M_r} + C \mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}} - \mathbf{Z}$, without requiring an explicit SVD factorization of
$\mathbf{H}$. -/
theorem auxClosedFormOfHermitian_minimizes_auxSubproblemObj_general {Mr Mt Ms : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hZ : Z.IsHermitian) :
    let Q := 1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z
    ∀ hQ : Q.IsHermitian,
      let YStar := auxClosedFormOfHermitian ρ hQ
      YStar.PosDef ∧
        ∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
          auxSubproblemObj ρ C H G Z YStar ≤ auxSubproblemObj ρ C H G Z Y ∧
          (auxSubproblemObj ρ C H G Z YStar = auxSubproblemObj ρ C H G Z Y ↔ Y = YStar) := by
  dsimp only
  intro hQ
  have hM : (H * G * Gᴴ * Hᴴ).IsHermitian := by
    change (H * G * Gᴴ * Hᴴ)ᴴ = H * G * Gᴴ * Hᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hCM : ((C : ℂ) • (H * G * Gᴴ * Hᴴ)).IsHermitian := by
    change ((C : ℂ) • (H * G * Gᴴ * Hᴴ))ᴴ = (C : ℂ) • (H * G * Gᴴ * Hᴴ)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  have hQ' : (1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z).IsHermitian :=
    (Matrix.isHermitian_one.add hCM).sub hZ
  rw [Subsingleton.elim hQ hQ']
  refine ⟨posDef_auxClosedFormOfHermitian hρ hQ', fun Y hY ↦ ?_⟩
  simp only [auxSubproblemObj_eq_norm_sub]
  exact auxClosedFormOfHermitian_isUniqueMinOn_posDef hρ hQ' Y hY

end Subproblem

/-! ### Explicit $2 \times 2$ Sign and Negative-Eigenvalue Witness -/

section Witness

/-- Explicit $2 \times 2$ witness on $\mathbb{C}^{2 \times 2}$ with $\rho = 1$, $C = 1$,
$\mathbf{U} = \mathbf{I}_2$, $\sigma = (1, 1)$, $p = (1, 1)$, and
$\mathbf{Z} = \mathrm{diag}(3, 0)$:
1. The true target $\mathbf{Q}_- = \mathrm{diag}(-1, 2)$ has negative eigenvalue $-1 < 0$, yet
   `auxClosedForm` produces
   $\mathbf{Y}^* = \mathrm{diag}((-1+\sqrt{5})/2, 1+\sqrt{2}) \succ \mathbf{0}$
   solving $\mathbf{Y}^* - (\mathbf{Y}^*)^{-1} = \mathbf{Q}_-$;
2. The target $\mathbf{Q}_+ = \mathbf{I}_2 + \mathbf{I}_2 + \mathbf{Z} = \mathrm{diag}(5, 2)$ with
   the $+ \mathbf{Z}^k$ sign typo produces
   $\mathbf{Y}_{\mathrm{wrong}} = \mathrm{diag}((5+\sqrt{29})/2, 1+\sqrt{2})$,
   which fails $\mathbf{Y}_{\mathrm{wrong}} - \mathbf{Y}_{\mathrm{wrong}}^{-1} = \mathbf{Q}_-$ and
   yields a strictly larger subproblem objective value. -/
theorem appendixA_sign_and_eigenvalue_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, 0]
    let Q_minus := auxTargetMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z
    let YStar := auxClosedForm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![-1, 2]
    let Q_plus : Matrix (Fin 2) (Fin 2) ℂ := 1 + 1 + Z
    let Y_wrong := auxClosedForm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![5, 2]
    (∀ hQ : Q_minus.IsHermitian,
        ∃ i : Fin 2, hQ.eigenvalues i = -1 ∧ hQ.eigenvalues i < 0) ∧
      Q_minus = Matrix.diagonal ![(-1 : ℂ), 2] ∧
      YStar = Matrix.diagonal ![((-1 + Real.sqrt 5) / 2 : ℂ), ((1 + Real.sqrt 2) : ℂ)] ∧
      YStar.PosDef ∧
      YStar - YStar⁻¹ = Q_minus ∧
      Q_plus = Matrix.diagonal ![(5 : ℂ), 2] ∧
      Y_wrong = Matrix.diagonal ![((5 + Real.sqrt 29) / 2 : ℂ), ((1 + Real.sqrt 2) : ℂ)] ∧
      Y_wrong - Y_wrong⁻¹ = Q_plus ∧
      Y_wrong - Y_wrong⁻¹ ≠ Q_minus ∧
      (∀ hZ : Z.IsHermitian,
        auxClosedFormOfHermitian 1
          (isHermitian_auxTargetMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z hZ) =
          YStar) ∧
      auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z YStar <
        auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z Y_wrong := by
  dsimp only
  set Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, 0]
  set Q_minus := auxTargetMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z
  set YStar := auxClosedForm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![-1, 2]
  set Q_plus : Matrix (Fin 2) (Fin 2) ℂ := 1 + 1 + Z
  set Y_wrong := auxClosedForm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![5, 2]
  have hQ_minus : Q_minus = Matrix.diagonal ![(-1 : ℂ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_minus, auxTargetMatrix_def, Z] <;> norm_num
  have hQ_plus : Q_plus = Matrix.diagonal ![(5 : ℂ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_plus, Z] <;> norm_num
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hYStar_eq : YStar =
      Matrix.diagonal ![((-1 + Real.sqrt 5) / 2 : ℂ), ((1 + Real.sqrt 2) : ℂ)] := by
    dsimp only [YStar]
    rw [auxClosedForm_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1 with i
    fin_cases i
    · simp [auxQuadRoot_def]; norm_num
    · simp only [auxQuadRoot_def]
      norm_num [hsqrt8]
      ring
  have hY_wrong_eq : Y_wrong =
      Matrix.diagonal ![((5 + Real.sqrt 29) / 2 : ℂ), ((1 + Real.sqrt 2) : ℂ)] := by
    dsimp only [Y_wrong]
    rw [auxClosedForm_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1 with i
    fin_cases i
    · simp [auxQuadRoot_def]; norm_num
    · simp only [auxQuadRoot_def]
      norm_num [hsqrt8]
      ring
  have hU1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (1 : Matrix.unitaryGroup (Fin 2) ℂ).2
  have hYStar_pos : YStar.PosDef :=
    posDef_auxClosedForm zero_lt_one 1 hU1 ![-1, 2]
  have hY_wrong_pos : Y_wrong.PosDef :=
    posDef_auxClosedForm zero_lt_one 1 hU1 ![5, 2]
  have hQ_minus_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i ↦ ((![-1, 2] : Fin 2 → ℝ) i : ℂ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Q_minus := by
    rw [hQ_minus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1 with i
    fin_cases i <;> simp
  have hQ_plus_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i ↦ ((![5, 2] : Fin 2 → ℝ) i : ℂ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Q_plus := by
    rw [hQ_plus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1 with i
    fin_cases i <;> simp
  have hYStar_stat : YStar - YStar⁻¹ = Q_minus := by
    have h := auxClosedForm_solves_matrix_eq zero_lt_one 1 hU1 ![-1, 2]
    dsimp only at h
    rw [hQ_minus_diag] at h
    simpa [YStar] using h
  have hY_wrong_stat : Y_wrong - Y_wrong⁻¹ = Q_plus := by
    have h := auxClosedForm_solves_matrix_eq zero_lt_one 1 hU1 ![5, 2]
    dsimp only at h
    rw [hQ_plus_diag] at h
    simpa [Y_wrong] using h
  have hne_stat : Y_wrong - Y_wrong⁻¹ ≠ Q_minus := by
    intro h
    have h00 := congrFun (congrFun (hY_wrong_stat.symm.trans h) 0) 0
    rw [hQ_plus, hQ_minus] at h00
    simp at h00
    norm_num at h00
  have hne_mat : Y_wrong ≠ YStar := by
    intro h
    apply hne_stat
    rw [h, hYStar_stat]
  have heig : ∀ hQ : Q_minus.IsHermitian,
      ∃ i : Fin 2, hQ.eigenvalues i = -1 ∧ hQ.eigenvalues i < 0 := by
    intro hQ
    have hspec : (-1 : ℝ) ∈ spectrum ℝ Q_minus := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
      have hdet : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (-1) - Q_minus).det = 0 := by
        rw [hQ_minus, Matrix.det_fin_two]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hdet]
      exact not_isUnit_zero
    rw [hQ.spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨i, hi⟩ := hspec
    exact ⟨i, hi, by linarith⟩
  have hherm_eq : ∀ hZ : Z.IsHermitian,
      auxClosedFormOfHermitian 1
        (isHermitian_auxTargetMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z hZ) =
        YStar := by
    intro hZ
    obtain ⟨hpos1, hmin1⟩ := auxClosedForm_minimizes_auxReducedObj zero_lt_one 1
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] hZ
    set Y_herm := auxClosedFormOfHermitian 1
      (isHermitian_auxTargetMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z hZ)
    have hmin2 := auxClosedForm_isUniqueMinOn_posDef zero_lt_one 1 hU1 ![-1, 2]
      Y_herm hpos1
    rw [hQ_minus_diag] at hmin2
    have hle1 : auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z Y_herm ≤
        auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z YStar :=
      (hmin1 YStar hYStar_pos).1
    have hle2 : auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z YStar ≤
        auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z Y_herm := by
      simp only [auxReducedObj_eq_norm_sub]
      exact hmin2.1
    exact ((hmin1 YStar hYStar_pos).2.mp (le_antisymm hle1 hle2)).symm
  have hobj_lt :
      auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z YStar <
        auxReducedObj 1 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ![1, 1] Z Y_wrong := by
    have hmin := auxClosedForm_isUniqueMinOn_posDef zero_lt_one 1 hU1 ![-1, 2]
      Y_wrong hY_wrong_pos
    rw [hQ_minus_diag] at hmin
    simp only [auxReducedObj_eq_norm_sub]
    exact lt_of_le_of_ne hmin.1 (mt hmin.2.mp hne_mat)
  exact ⟨heig, hQ_minus, hYStar_eq, hYStar_pos, hYStar_stat, hQ_plus, hY_wrong_eq,
    hY_wrong_stat, hne_stat, hherm_eq, hobj_lt⟩

end Witness

end Papers.arxiv_2510_26279
