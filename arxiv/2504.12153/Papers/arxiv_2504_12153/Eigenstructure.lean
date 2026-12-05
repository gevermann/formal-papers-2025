module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, "Central-Upwind Scheme for
the Phase-Transition Traffic Flow Model", arXiv:2504.12153, https://arxiv.org/abs/2504.12153.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_12153/README.md. -/

public import Papers.arxiv_2504_12153.Model
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenstructure and Characteristic Decomposition of the Phase-Transition Traffic Model

Formalization of the free-flow and congested-flow flux Jacobian eigenvalues, eigenvalue ordering
and speed bounds, Appendix B characteristic eigenvector matrices $R$ and $R^{-1}$, an equilibrium
eigenvector chart valid at $q = q^*$, and midpoint non-degeneracy in $\Omega_c$ from
Chu, Kurganov, Mohammadian, and Zheng (`arXiv:2504.12153`).

## Main declarations

- `freeFlowEigenvalue`, `congestedEig1`, `congestedEig2`, `trace_freeFlowJacobianMatrix`,
  `det_freeFlowJacobianMatrix`, `charpoly_freeFlowJacobianMatrix`,
  `trace_congestedJacobianMatrix`, `det_congestedJacobianMatrix`,
  `charpoly_congestedJacobianMatrix`.
- `congestedEig2_sub_congestedEig1`, `congestedEig1_lt_congestedEig2`,
  `congestedDomain_pos_of_mem`, `congestedEig1_lt_congestedEig2_of_mem`,
  `congestedEig1_le_congestedEig2_le_vcPlus_le_vMax`.
- `charRightMatrix`, `charLeftMatrix`, `congestedJacobianMatrix_mul_charRightMatrix_col0`,
  `congestedJacobianMatrix_mul_charRightMatrix_col1`, `charRightMatrix_mul_charLeftMatrix`,
  `charLeftMatrix_mul_charRightMatrix`,
  `charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix`,
  `charRightMatrix_mul_charLeftMatrix_of_mem`, `charLeftMatrix_mul_charRightMatrix_of_mem`,
  `charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix_of_mem`.
- `charRightMatrixEquil`, `charLeftMatrixEquil`,
  `charRightMatrixEquil_mul_charLeftMatrixEquil`, `charLeftMatrixEquil_mul_charRightMatrixEquil`,
  `congestedJacobianMatrix_mul_charRightMatrixEquil_col0`,
  `congestedJacobianMatrix_mul_charRightMatrixEquil_col1`,
  `charLeftMatrixEquil_mul_congestedJacobianMatrix_mul_charRightMatrixEquil`,
  `charLeftMatrixEquil_mul_congestedJacobianMatrix_mul_charRightMatrixEquil_of_mem`.
- `midpoint_congestedDomain_eig_nondeg`.

## Source correspondence

- `CKMZ_PTM_Revised.tex`:
  Section 3 Jacobian eigenvalues (`freeFlowEigenvalue`, `congestedEig1`, `congestedEig2`,
  `charpoly_freeFlowJacobianMatrix`, `charpoly_congestedJacobianMatrix`, lines 422–445),
  Section 3 eigenvalue and speed-bound inequalities
  (`congestedEig1_le_congestedEig2_le_vcPlus_le_vMax`, line 482), and Appendix B
  local characteristic decomposition (`charRightMatrix`, `charLeftMatrix`,
  `charRightMatrix_mul_charLeftMatrix`, `charLeftMatrix_mul_charRightMatrix`,
  `charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix`,
  `midpoint_congestedDomain_eig_nondeg`).

## Formalization Notes

None.
-/

@[expose] public section

namespace PhaseTransitionTraffic

open Polynomial

private lemma vec2_eq (u : Fin 2 → ℝ) : ![u 0, u 1] = u := by
  ext i; fin_cases i <;> rfl

/-! ### 1. Flux Jacobian Eigenvalues and Characteristic Polynomials -/

/-- Free-flow flux eigenvalue $\lambda^f_1 = \lambda^f_2 = V_{\max}$. -/
def freeFlowEigenvalue (p : TrafficFlowParams) : ℝ := p.vMax

theorem freeFlowEigenvalue_def (p : TrafficFlowParams) : freeFlowEigenvalue p = p.vMax := rfl

/-- First congested-flow eigenvalue
$\lambda^c_1(\rho, q) = (q - q^*)\left(\frac{1}{\rho} - \frac{2}{\rho_{\max}}\right)
- \frac{q^*}{\rho_{\max}}$. -/
noncomputable def congestedEig1 (p : TrafficFlowParams) (ρ q : ℝ) : ℝ :=
  (q - p.qStar) * (1 / ρ - 2 / p.rhoMax) - p.qStar / p.rhoMax

theorem congestedEig1_def (p : TrafficFlowParams) (ρ q : ℝ) :
    congestedEig1 p ρ q = (q - p.qStar) * (1 / ρ - 2 / p.rhoMax) - p.qStar / p.rhoMax := rfl

/-- Second congested-flow eigenvalue $\lambda^c_2(\rho, q) = V_c(\rho, q)$. -/
noncomputable def congestedEig2 (p : TrafficFlowParams) (ρ q : ℝ) : ℝ :=
  congestedSpeed p ρ q

theorem congestedEig2_def (p : TrafficFlowParams) (ρ q : ℝ) :
    congestedEig2 p ρ q = congestedSpeed p ρ q := rfl

/-- Trace of the congested-flow Jacobian equals $\lambda^c_1 + \lambda^c_2$ whenever
$\rho \ne 0$ and $\rho_{\max} \ne 0$. -/
theorem trace_congestedJacobianMatrix (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p u).trace =
      congestedEig1 p (u 0) (u 1) + congestedEig2 p (u 0) (u 1) := by
  rw [Matrix.trace_fin_two, congestedJacobianMatrix_zero_zero, congestedJacobianMatrix_one_one,
    congestedEig1_def, congestedEig2_def, congestedSpeed_def]
  field_simp [hu0, hrm]; ring

/-- Determinant of the congested-flow Jacobian equals $\lambda^c_1 \lambda^c_2$ whenever
$\rho \ne 0$ and $\rho_{\max} \ne 0$. -/
theorem det_congestedJacobianMatrix (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p u).det =
      congestedEig1 p (u 0) (u 1) * congestedEig2 p (u 0) (u 1) := by
  rw [Matrix.det_fin_two, congestedJacobianMatrix_zero_zero, congestedJacobianMatrix_zero_one,
    congestedJacobianMatrix_one_zero, congestedJacobianMatrix_one_one,
    congestedEig1_def, congestedEig2_def, congestedSpeed_def]
  field_simp [hu0, hrm]; ring

/-- Characteristic polynomial of the congested-flow Jacobian factors as
$(X - \lambda^c_1)(X - \lambda^c_2)$ whenever $\rho \ne 0$ and $\rho_{\max} \ne 0$. -/
theorem charpoly_congestedJacobianMatrix (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p u).charpoly =
      (X - C (congestedEig1 p (u 0) (u 1))) * (X - C (congestedEig2 p (u 0) (u 1))) := by
  rw [Matrix.charpoly_fin_two, trace_congestedJacobianMatrix p hu0 hrm,
    det_congestedJacobianMatrix p hu0 hrm, map_add, map_mul]
  ring

/-- Trace of the free-flow Jacobian equals $2 V_{\max}$. -/
theorem trace_freeFlowJacobianMatrix (p : TrafficFlowParams) :
    (freeFlowJacobianMatrix p).trace = freeFlowEigenvalue p + freeFlowEigenvalue p := by
  rw [Matrix.trace_fin_two, freeFlowJacobianMatrix_apply, freeFlowJacobianMatrix_apply,
    freeFlowEigenvalue_def]
  simp

/-- Determinant of the free-flow Jacobian equals $V_{\max}^2$. -/
theorem det_freeFlowJacobianMatrix (p : TrafficFlowParams) :
    (freeFlowJacobianMatrix p).det = freeFlowEigenvalue p * freeFlowEigenvalue p := by
  rw [Matrix.det_fin_two, freeFlowJacobianMatrix_apply, freeFlowJacobianMatrix_apply,
    freeFlowJacobianMatrix_apply, freeFlowJacobianMatrix_apply, freeFlowEigenvalue_def]
  simp

/-- Characteristic polynomial of the free-flow Jacobian equals $(X - V_{\max})^2$. -/
theorem charpoly_freeFlowJacobianMatrix (p : TrafficFlowParams) :
    (freeFlowJacobianMatrix p).charpoly = (X - C (freeFlowEigenvalue p)) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_freeFlowJacobianMatrix, det_freeFlowJacobianMatrix,
    map_add, map_mul]
  ring

/-! ### 2. Eigenvalue Separation and Congested-Domain Speed Inequalities -/

/-- Exact eigenvalue gap $\lambda^c_2(\rho, q) - \lambda^c_1(\rho, q) =
\frac{q \rho + q^* (\rho_{\max} - \rho)}{\rho \rho_{\max}}$ for $\rho \ne 0$ and
$\rho_{\max} \ne 0$. -/
theorem congestedEig2_sub_congestedEig1 (p : TrafficFlowParams) {ρ : ℝ} (q : ℝ)
    (hρ : ρ ≠ 0) (hrm : p.rhoMax ≠ 0) :
    congestedEig2 p ρ q - congestedEig1 p ρ q =
      (q * ρ + p.qStar * (p.rhoMax - ρ)) / (ρ * p.rhoMax) := by
  rw [congestedEig2_def, congestedSpeed_def, congestedEig1_def]
  field_simp [hρ, hrm]; ring

/-- Strict eigenvalue separation $\lambda^c_1(\rho, q) < \lambda^c_2(\rho, q)$ for
$0 < \rho \le \rho_{\max}$, $0 < q$, and $0 < q^*$. -/
theorem congestedEig1_lt_congestedEig2 (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ0 : 0 < ρ) (hρm : ρ ≤ p.rhoMax) (hq : 0 < q) (hqs : 0 < p.qStar) :
    congestedEig1 p ρ q < congestedEig2 p ρ q := by
  have hrm : 0 < p.rhoMax := lt_of_lt_of_le hρ0 hρm
  have hgap := congestedEig2_sub_congestedEig1 p q hρ0.ne' hrm.ne'
  have hnum : 0 < q * ρ + p.qStar * (p.rhoMax - ρ) := by nlinarith
  have hden : 0 < ρ * p.rhoMax := mul_pos hρ0 hrm
  linarith [div_pos hnum hden]

/-- Positivity and non-degeneracy invariants at any state $u \in \Omega_c$ under admissibility. -/
theorem congestedDomain_pos_of_mem (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) :
    0 < u 0 ∧ u 0 ≤ p.rhoMax ∧ 0 < u 1 ∧
      0 < u 1 * u 0 + p.qStar * (p.rhoMax - u 0) := by
  rw [mem_congestedDomain_iff] at hu
  rcases hu with ⟨hρf, hρm, hlow, _, _⟩
  have hρ0 : 0 < u 0 := lt_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)) hρf
  have hq0 : 0 < u 1 := lt_of_lt_of_le (lowerBoundary_pos p ⟨hρ0.le, hρm⟩) hlow
  have hqs : 0 < p.qStar := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  exact ⟨hρ0, hρm, hq0, by nlinarith⟩

/-- Strict eigenvalue separation $\lambda^c_1(u) < \lambda^c_2(u)$ on $\Omega_c$. -/
theorem congestedEig1_lt_congestedEig2_of_mem (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) :
    congestedEig1 p (u 0) (u 1) < congestedEig2 p (u 0) (u 1) := by
  rcases congestedDomain_pos_of_mem p hu with ⟨hρ0, hρm, hq0, _⟩
  exact congestedEig1_lt_congestedEig2 p hρ0 hρm hq0
    (TrafficFlowParams.IsAdmissible.qStar_pos (p := p))

/-- Eigenvalue and speed-bound chain $\lambda^c_1(u) \le \lambda^c_2(u) \le V_{c+} \le V_{\max}$
for any state $u \in \Omega_c$ under admissibility. -/
theorem congestedEig1_le_congestedEig2_le_vcPlus_le_vMax (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) :
    congestedEig1 p (u 0) (u 1) ≤ congestedEig2 p (u 0) (u 1) ∧
      congestedEig2 p (u 0) (u 1) ≤ p.vcPlus ∧ p.vcPlus ≤ p.vMax :=
  ⟨(congestedEig1_lt_congestedEig2_of_mem p hu).le,
    congestedEig2_def p (u 0) (u 1) ▸ congestedSpeed_le_vcPlus p hu,
    TrafficFlowParams.IsAdmissible.vcPlus_le_vMax (p := p)⟩

/-! ### 3. Appendix B Right and Left Characteristic Matrices -/

/-- Appendix B right eigenvector matrix $R(\rho, q)$ for the congested-flow Jacobian. -/
noncomputable def charRightMatrix (p : TrafficFlowParams) (ρ q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then ρ / (q - p.qStar) else ρ * (p.rhoMax - ρ) / (q * p.rhoMax)
    else 1

theorem charRightMatrix_def (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrix p ρ q = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then ρ / (q - p.qStar) else ρ * (p.rhoMax - ρ) / (q * p.rhoMax)
      else 1 := rfl

@[simp, grind =] theorem charRightMatrix_zero_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrix p ρ q 0 0 = ρ / (q - p.qStar) := rfl

@[simp, grind =] theorem charRightMatrix_zero_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrix p ρ q 0 1 = ρ * (p.rhoMax - ρ) / (q * p.rhoMax) := rfl

@[simp, grind =] theorem charRightMatrix_one_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrix p ρ q 1 0 = 1 := rfl

@[simp, grind =] theorem charRightMatrix_one_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrix p ρ q 1 1 = 1 := rfl

/-- Appendix B left eigenvector (inverse) matrix $R^{-1}(\rho, q)$ for the congested-flow
Jacobian. -/
noncomputable def charLeftMatrix (p : TrafficFlowParams) (ρ q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then q * (q - p.qStar) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ)))
      else (q - p.qStar) * (ρ - p.rhoMax) / (q * ρ + p.qStar * (p.rhoMax - ρ))
    else if j = 0 then q * (p.qStar - q) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ)))
      else q * p.rhoMax / (q * ρ + p.qStar * (p.rhoMax - ρ))

theorem charLeftMatrix_def (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrix p ρ q = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then q * (q - p.qStar) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ)))
        else (q - p.qStar) * (ρ - p.rhoMax) / (q * ρ + p.qStar * (p.rhoMax - ρ))
      else if j = 0 then q * (p.qStar - q) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ)))
        else q * p.rhoMax / (q * ρ + p.qStar * (p.rhoMax - ρ)) := rfl

@[simp, grind =] theorem charLeftMatrix_zero_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrix p ρ q 0 0 =
      q * (q - p.qStar) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ))) := rfl

@[simp, grind =] theorem charLeftMatrix_zero_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrix p ρ q 0 1 =
      (q - p.qStar) * (ρ - p.rhoMax) / (q * ρ + p.qStar * (p.rhoMax - ρ)) := rfl

@[simp, grind =] theorem charLeftMatrix_one_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrix p ρ q 1 0 =
      q * (p.qStar - q) * p.rhoMax / (ρ * (q * ρ + p.qStar * (p.rhoMax - ρ))) := rfl

@[simp, grind =] theorem charLeftMatrix_one_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrix p ρ q 1 1 = q * p.rhoMax / (q * ρ + p.qStar * (p.rhoMax - ρ)) := rfl

/-- Column 0 of `charRightMatrix p ρ q` is a right eigenvector of `congestedJacobianMatrix`
with eigenvalue `congestedEig1 p ρ q`. -/
theorem congestedJacobianMatrix_mul_charRightMatrix_col0 (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : q ≠ p.qStar) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p ![ρ, q] * charRightMatrix p ρ q).col 0 =
      congestedEig1 p ρ q • (charRightMatrix p ρ q).col 0 := by
  have hsub : q - p.qStar ≠ 0 := sub_ne_zero.mpr hq
  ext i; fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_zero_zero,
      congestedJacobianMatrix_zero_one, congestedEig1_def]
    field_simp [hρ, hrm, hsub]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_one_zero,
      congestedJacobianMatrix_one_one, congestedEig1_def]
    field_simp [hρ, hrm, hsub]; ring

/-- Column 1 of `charRightMatrix p ρ q` is a right eigenvector of `congestedJacobianMatrix`
with eigenvalue `congestedEig2 p ρ q`. -/
theorem congestedJacobianMatrix_mul_charRightMatrix_col1 (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : q ≠ 0) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p ![ρ, q] * charRightMatrix p ρ q).col 1 =
      congestedEig2 p ρ q • (charRightMatrix p ρ q).col 1 := by
  ext i; fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_zero_zero,
      congestedJacobianMatrix_zero_one, congestedEig2_def, congestedSpeed_def]
    field_simp [hρ, hq, hrm]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_one_zero,
      congestedJacobianMatrix_one_one, congestedEig2_def, congestedSpeed_def]
    field_simp [hρ, hq, hrm]; ring

/-- Right-inverse identity $R(\rho, q) R^{-1}(\rho, q) = I$ under non-degeneracy. -/
theorem charRightMatrix_mul_charLeftMatrix (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : q ≠ 0) (hqStar : q ≠ p.qStar) (hrm : p.rhoMax ≠ 0)
    (hdet : q * ρ + p.qStar * (p.rhoMax - ρ) ≠ 0) :
    charRightMatrix p ρ q * charLeftMatrix p ρ q = 1 := by
  have hsub : q - p.qStar ≠ 0 := sub_ne_zero.mpr hqStar
  have hinv (D : ℝ) (hD : D ≠ 0) (hDeq : D = q * ρ + p.qStar * (p.rhoMax - ρ)) :
      charRightMatrix p ρ q * charLeftMatrix p ρ q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← hDeq] <;>
      field_simp [hρ, hq, hsub, hrm, hD] <;>
      simp only [hDeq] <;> ring
  exact hinv _ hdet rfl

/-- Left-inverse identity $R^{-1}(\rho, q) R(\rho, q) = I$ under non-degeneracy. -/
theorem charLeftMatrix_mul_charRightMatrix (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : q ≠ 0) (hqStar : q ≠ p.qStar) (hrm : p.rhoMax ≠ 0)
    (hdet : q * ρ + p.qStar * (p.rhoMax - ρ) ≠ 0) :
    charLeftMatrix p ρ q * charRightMatrix p ρ q = 1 := by
  have hsub : q - p.qStar ≠ 0 := sub_ne_zero.mpr hqStar
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hρ, hq, hsub, hrm, hdet] <;> ring

/-- Characteristic diagonalization $R^{-1}(\rho, q) A(\rho, q) R(\rho, q) =
\mathrm{diag}(\lambda^c_1(\rho, q), \lambda^c_2(\rho, q))$ under non-degeneracy. -/
theorem charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix (p : TrafficFlowParams)
    {ρ q : ℝ} (hρ : ρ ≠ 0) (hq : q ≠ 0) (hqStar : q ≠ p.qStar) (hrm : p.rhoMax ≠ 0)
    (hdet : q * ρ + p.qStar * (p.rhoMax - ρ) ≠ 0) :
    charLeftMatrix p ρ q * congestedJacobianMatrix p ![ρ, q] * charRightMatrix p ρ q =
      Matrix.diagonal ![congestedEig1 p ρ q, congestedEig2 p ρ q] := by
  have hAR : congestedJacobianMatrix p ![ρ, q] * charRightMatrix p ρ q =
      charRightMatrix p ρ q * Matrix.diagonal ![congestedEig1 p ρ q, congestedEig2 p ρ q] := by
    have hc0 := congestedJacobianMatrix_mul_charRightMatrix_col0 p hρ hqStar hrm
    have hc1 := congestedJacobianMatrix_mul_charRightMatrix_col1 p hρ hq hrm
    ext i j; fin_cases j
    · simpa [Matrix.mul_diagonal, mul_comm] using congr_fun hc0 i
    · simpa [Matrix.mul_diagonal, mul_comm] using congr_fun hc1 i
  rw [Matrix.mul_assoc, hAR, ← Matrix.mul_assoc,
    charLeftMatrix_mul_charRightMatrix p hρ hq hqStar hrm hdet, one_mul]

/-- Right-inverse identity $R(u) R^{-1}(u) = I$ on $\Omega_c \setminus \{q = q^*\}$. -/
theorem charRightMatrix_mul_charLeftMatrix_of_mem (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) (hq : u 1 ≠ p.qStar) :
    charRightMatrix p (u 0) (u 1) * charLeftMatrix p (u 0) (u 1) = 1 := by
  rcases congestedDomain_pos_of_mem p hu with ⟨hρ0, _, hq0, hdet⟩
  exact charRightMatrix_mul_charLeftMatrix p hρ0.ne' hq0.ne' hq
    (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)).ne' hdet.ne'

/-- Left-inverse identity $R^{-1}(u) R(u) = I$ on $\Omega_c \setminus \{q = q^*\}$. -/
theorem charLeftMatrix_mul_charRightMatrix_of_mem (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) (hq : u 1 ≠ p.qStar) :
    charLeftMatrix p (u 0) (u 1) * charRightMatrix p (u 0) (u 1) = 1 := by
  rcases congestedDomain_pos_of_mem p hu with ⟨hρ0, _, hq0, hdet⟩
  exact charLeftMatrix_mul_charRightMatrix p hρ0.ne' hq0.ne' hq
    (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)).ne' hdet.ne'

/-- Characteristic diagonalization $R^{-1}(u) A(u) R(u) =
\mathrm{diag}(\lambda^c_1(u), \lambda^c_2(u))$ on $\Omega_c \setminus \{q = q^*\}$. -/
theorem charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix_of_mem
    (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) (hq : u 1 ≠ p.qStar) :
    charLeftMatrix p (u 0) (u 1) * congestedJacobianMatrix p u *
        charRightMatrix p (u 0) (u 1) =
      Matrix.diagonal ![congestedEig1 p (u 0) (u 1), congestedEig2 p (u 0) (u 1)] := by
  rcases congestedDomain_pos_of_mem p hu with ⟨hρ0, _, hq0, hdet⟩
  rw [← vec2_eq u]
  exact charLeftMatrix_mul_congestedJacobianMatrix_mul_charRightMatrix p
    hρ0.ne' hq0.ne' hq (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)).ne' hdet.ne'

/-! ### 4. Equilibrium Eigenvector Chart ($q = q^*$) -/

/-- Equilibrium-chart right eigenvector matrix with column $0$ equal to $(1, 0)^\top$ and
column $1$ equal to the $\lambda^c_2$-eigenvector of $A(\rho, q)$. -/
noncomputable def charRightMatrixEquil (p : TrafficFlowParams) (ρ q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else ρ * (p.rhoMax - ρ) / (q * p.rhoMax)
    else if j = 0 then 0 else 1

theorem charRightMatrixEquil_def (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1 else ρ * (p.rhoMax - ρ) / (q * p.rhoMax)
      else if j = 0 then 0 else 1 := rfl

@[simp, grind =] theorem charRightMatrixEquil_zero_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q 0 0 = 1 := rfl

@[simp, grind =] theorem charRightMatrixEquil_zero_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q 0 1 = ρ * (p.rhoMax - ρ) / (q * p.rhoMax) := rfl

@[simp, grind =] theorem charRightMatrixEquil_one_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q 1 0 = 0 := rfl

@[simp, grind =] theorem charRightMatrixEquil_one_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q 1 1 = 1 := rfl

/-- Exact inverse of `charRightMatrixEquil p ρ q`, valid for all $\rho, q \in \mathbb{R}$. -/
noncomputable def charLeftMatrixEquil (p : TrafficFlowParams) (ρ q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else -(ρ * (p.rhoMax - ρ) / (q * p.rhoMax))
    else if j = 0 then 0 else 1

theorem charLeftMatrixEquil_def (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1 else -(ρ * (p.rhoMax - ρ) / (q * p.rhoMax))
      else if j = 0 then 0 else 1 := rfl

@[simp, grind =] theorem charLeftMatrixEquil_zero_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q 0 0 = 1 := rfl

@[simp, grind =] theorem charLeftMatrixEquil_zero_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q 0 1 = -(ρ * (p.rhoMax - ρ) / (q * p.rhoMax)) := rfl

@[simp, grind =] theorem charLeftMatrixEquil_one_zero (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q 1 0 = 0 := rfl

@[simp, grind =] theorem charLeftMatrixEquil_one_one (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q 1 1 = 1 := rfl

/-- Unconditional right-inverse identity for the equilibrium chart, valid for all $\rho, q$. -/
theorem charRightMatrixEquil_mul_charLeftMatrixEquil (p : TrafficFlowParams) (ρ q : ℝ) :
    charRightMatrixEquil p ρ q * charLeftMatrixEquil p ρ q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Unconditional left-inverse identity for the equilibrium chart, valid for all $\rho, q$. -/
theorem charLeftMatrixEquil_mul_charRightMatrixEquil (p : TrafficFlowParams) (ρ q : ℝ) :
    charLeftMatrixEquil p ρ q * charRightMatrixEquil p ρ q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- At equilibrium $q = q^*$, column 0 of `charRightMatrixEquil` is a $\lambda^c_1$-eigenvector
of `congestedJacobianMatrix`. -/
theorem congestedJacobianMatrix_mul_charRightMatrixEquil_col0 (p : TrafficFlowParams) (ρ : ℝ) :
    (congestedJacobianMatrix p ![ρ, p.qStar] * charRightMatrixEquil p ρ p.qStar).col 0 =
      congestedEig1 p ρ p.qStar • (charRightMatrixEquil p ρ p.qStar).col 0 := by
  ext i; fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_zero_zero,
      congestedJacobianMatrix_zero_one, congestedEig1_def]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, congestedJacobianMatrix_one_zero,
      congestedJacobianMatrix_one_one]

/-- Column 1 of `charRightMatrixEquil` is a $\lambda^c_2$-eigenvector of
`congestedJacobianMatrix` for all $\rho \ne 0$, $q \ne 0$, and $\rho_{\max} \ne 0$. -/
theorem congestedJacobianMatrix_mul_charRightMatrixEquil_col1 (p : TrafficFlowParams) {ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : q ≠ 0) (hrm : p.rhoMax ≠ 0) :
    (congestedJacobianMatrix p ![ρ, q] * charRightMatrixEquil p ρ q).col 1 =
      congestedEig2 p ρ q • (charRightMatrixEquil p ρ q).col 1 := by
  have hcol : (charRightMatrixEquil p ρ q).col 1 = (charRightMatrix p ρ q).col 1 := by
    ext i; fin_cases i <;> rfl
  have hmul :
      (congestedJacobianMatrix p ![ρ, q] * charRightMatrixEquil p ρ q).col 1 =
        (congestedJacobianMatrix p ![ρ, q] * charRightMatrix p ρ q).col 1 := by
    ext i; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul, hcol]
  exact congestedJacobianMatrix_mul_charRightMatrix_col1 p hρ hq hrm

/-- At equilibrium $q = q^*$, the equilibrium chart diagonalizes `congestedJacobianMatrix`
whenever $\rho \ne 0$, $q^* \ne 0$, and $\rho_{\max} \ne 0$. -/
theorem charLeftMatrixEquil_mul_congestedJacobianMatrix_mul_charRightMatrixEquil
    (p : TrafficFlowParams) {ρ : ℝ} (hρ : ρ ≠ 0) (hqs : p.qStar ≠ 0) (hrm : p.rhoMax ≠ 0) :
    charLeftMatrixEquil p ρ p.qStar * congestedJacobianMatrix p ![ρ, p.qStar] *
        charRightMatrixEquil p ρ p.qStar =
      Matrix.diagonal ![congestedEig1 p ρ p.qStar, congestedEig2 p ρ p.qStar] := by
  have hAR : congestedJacobianMatrix p ![ρ, p.qStar] * charRightMatrixEquil p ρ p.qStar =
      charRightMatrixEquil p ρ p.qStar *
        Matrix.diagonal ![congestedEig1 p ρ p.qStar, congestedEig2 p ρ p.qStar] := by
    have hc0 := congestedJacobianMatrix_mul_charRightMatrixEquil_col0 p ρ
    have hc1 := congestedJacobianMatrix_mul_charRightMatrixEquil_col1 p hρ hqs hrm
    ext i j; fin_cases j
    · simpa [Matrix.mul_diagonal, mul_comm] using congr_fun hc0 i
    · simpa [Matrix.mul_diagonal, mul_comm] using congr_fun hc1 i
  rw [Matrix.mul_assoc, hAR, ← Matrix.mul_assoc,
    charLeftMatrixEquil_mul_charRightMatrixEquil p ρ p.qStar, one_mul]

/-- Equilibrium-chart diagonalization on $\Omega_c$ when $u_1 = q^*$. -/
theorem charLeftMatrixEquil_mul_congestedJacobianMatrix_mul_charRightMatrixEquil_of_mem
    (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ congestedDomain p) (hq : u 1 = p.qStar) :
    charLeftMatrixEquil p (u 0) (u 1) * congestedJacobianMatrix p u *
        charRightMatrixEquil p (u 0) (u 1) =
      Matrix.diagonal ![congestedEig1 p (u 0) (u 1), congestedEig2 p (u 0) (u 1)] := by
  rcases congestedDomain_pos_of_mem p hu with ⟨hρ0, _, _, _⟩
  rw [← vec2_eq u, hq]
  exact charLeftMatrixEquil_mul_congestedJacobianMatrix_mul_charRightMatrixEquil p hρ0.ne'
    (TrafficFlowParams.IsAdmissible.qStar_pos (p := p)).ne'
    (TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)).ne'

/-! ### 5. Midpoint Non-Degeneracy in $\Omega_c$ -/

/-- For any two states $u_L, u_R \in \Omega_c$ under admissibility, their midpoint
$\hat{u} = \frac{1}{2}(u_L + u_R)$ satisfies the congested-density bounds, affine boundary
enclosure $L_2(\hat{\rho}) \le \hat{q} \le L_1(\hat{\rho})$, positivity $0 < \hat{q}$, and
non-degeneracy $0 < \hat{q}\hat{\rho} + q^*(\rho_{\max} - \hat{\rho})$. -/
theorem midpoint_congestedDomain_eig_nondeg (p : TrafficFlowParams) [p.IsAdmissible]
    {uL uR : Fin 2 → ℝ} (huL : uL ∈ congestedDomain p) (huR : uR ∈ congestedDomain p) :
    let uHat : Fin 2 → ℝ := (1 / 2 : ℝ) • (uL + uR)
    p.rhoCrF < uHat 0 ∧ uHat 0 ≤ p.rhoMax ∧ lowerBoundary p (uHat 0) ≤ uHat 1 ∧
      uHat 1 ≤ upperBoundary p (uHat 0) ∧ 0 < uHat 1 ∧
      0 < uHat 1 * uHat 0 + p.qStar * (p.rhoMax - uHat 0) := by
  rw [mem_congestedDomain_iff] at huL huR
  rcases huL with ⟨hLf, hLm, hLlow, hLup, _⟩
  rcases huR with ⟨hRf, hRm, hRlow, hRup, _⟩
  dsimp only
  have h0 : p.rhoCrF < ((1 / 2 : ℝ) • (uL + uR)) 0 := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith
  have hm : ((1 / 2 : ℝ) • (uL + uR)) 0 ≤ p.rhoMax := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith
  have hlow : lowerBoundary p (((1 / 2 : ℝ) • (uL + uR)) 0) ≤ ((1 / 2 : ℝ) • (uL + uR)) 1 := by
    rw [lowerBoundary_def] at hLlow hRlow ⊢
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  have hup : ((1 / 2 : ℝ) • (uL + uR)) 1 ≤ upperBoundary p (((1 / 2 : ℝ) • (uL + uR)) 0) := by
    rw [upperBoundary_def] at hLup hRup ⊢
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  have hρ0 : 0 < ((1 / 2 : ℝ) • (uL + uR)) 0 :=
    lt_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)) h0
  have hq0 : 0 < ((1 / 2 : ℝ) • (uL + uR)) 1 :=
    lt_of_lt_of_le (lowerBoundary_pos p ⟨hρ0.le, hm⟩) hlow
  have hqs : 0 < p.qStar := TrafficFlowParams.IsAdmissible.qStar_pos (p := p)
  exact ⟨h0, hm, hlow, hup, hq0, by nlinarith⟩

end PhaseTransitionTraffic
