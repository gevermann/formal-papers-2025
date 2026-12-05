

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Planar
public import Papers.arxiv_2501_08757.LinearStability
public import Papers.arxiv_2501_08757.NonNormality
public import Papers.arxiv_2501_08757.TransientDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Amplification Envelope Bounds, Kreiss Constant, and Klika Transient Estimates

This module formalizes Subsection 3.3 (`\label{Sec_characterizing}`, Subsection
`The amplification envelope`) and the high-wavenumber amplification asymptote of Subsection 4.1 for
the linearized mode Jacobian `ChemotaxisPDE.modeJacobian`:

- Eigenvector matrix `eigvecMatrix`, condition number `eigvecCond`, and the spectral
  amplification bound `ρ_k(t) ≤ μ(V_k) exp (Re(λ₊) t)` for diagonalizable modes
  (`g_u ≠ 0`, `modeDiscriminant ≠ 0`).
- Mode Kreiss constant `ChemotaxisPDE.kreissConst`, the resolvent-supremum formula
  `\label{kreiss}`, the Laplace lower bound `K(J_k) ≤ sup_{t ≥ 0} ρ_k(t)` for Hurwitz-stable
  modes, and the continuous-time `2 × 2` Kreiss matrix upper bound `ρ_k(t) ≤ 2 e K(J_k)`.
- Real-eigenvalue Klika transient indicator `klikaChiReal` (`\label{eq:chi_real}`), peak time
  `klikaPeakTimeReal`, and peak amplification `klikaChiStarReal` (`\label{eq:max_chi_real}`),
  together with the exact peak maximization `klikaChiReal t ≤ klikaChiStarReal`.
- Exact real orthogonal Schur triangularization of `J_k` (`0 < modeDiscriminant`, `g_u ≠ 0`),
  yielding the rigorous envelope bracket
  `klikaChiReal t ≤ ρ_k(t) ≤ exp (Re(λ₊) t) + klikaChiReal t` for all `t ≥ 0` and
  `klikaChiStarReal ≤ ρ_k(t^*)`.
- High-wavenumber asymptote `klikaChiStarReal k² → e⁻¹ β ℓ(u₀) / D_u` under equal diffusion
  `D_u = D_v > 0` with `g_u > 0` and `β ℓ(u₀) > 0`.
- Complex-eigenvalue oscillatory Klika envelope `klikaChiBarComplex` and its peak time
  `klikaPeakTimeComplex`, establishing exact agreement with `δ⁻¹ ‖exp (t λ₊) - exp (t λ₋)‖`
  and global envelope maximization for `t ≥ 0`.

## Main declarations

- `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecMatrix`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecCond`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecMatrix_det_ne_zero`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecMatrix_mul_diagonal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.one_le_eigvecCond`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope_le_cond_mul_exp`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.kreissConst`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.kreissConst_eq_sSup_re_mul_resolvent_of_hurwitz`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.kreissConst_le_sSup_amplificationEnvelope_of_hurwitz`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst`,
  `ChemotaxisPDE.amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst_of_bddAbove`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.eigGap`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiReal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaPeakTimeReal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiStarReal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaPeakTimeReal_pos`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiReal_peakTimeReal_eq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiReal_le_klikaChiStarReal`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.schurOrthogonalRot`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.schur_conj_modeJacobian_eq_upperTriangularFinTwo`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiReal_sq_add_offdiag`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiReal_le_amplificationEnvelope`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiStarReal_le_amplificationEnvelope_peakTimeReal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.amplificationEnvelope_le_exp_add_klikaChiReal`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_klikaChiStarReal_atTop_of_du_eq_dv`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiBarComplex`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaPeakTimeComplex`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.norm_exp_sub_conj_div_eq_klikaChiBarComplex`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaPeakTimeComplex_pos`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiBarComplex_le_peakTimeComplex`.

## Source correspondence

- `main_arxiv.tex`:
  - Section `\label{Sec_characterizing}`, Subsection `The amplification envelope`:
    `eigvecMatrix`, `eigvecCond`, `amplificationEnvelope_le_cond_mul_exp`;
    `kreissConst`, `kreissConst_le_sSup_amplificationEnvelope_of_hurwitz`,
    `amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst` (`\label{kreiss}`);
    `klikaChiReal`, `klikaPeakTimeReal`, `klikaChiStarReal`,
    `klikaChiReal_le_klikaChiStarReal`, `klikaChiStarReal_le_amplificationEnvelope_peakTimeReal`
    (`\label{eq:chi_real}`, `\label{eq:max_chi_real}`);
    `klikaChiBarComplex`, `klikaPeakTimeComplex`, `klikaChiBarComplex_le_peakTimeComplex`.
  - Section `\label{Sec_patterns}`, Subsection 4.1:
    `tendsto_klikaChiStarReal_atTop_of_du_eq_dv`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Set Complex NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_08757

namespace ChemotaxisPDE

/-! ### 1. Eigenvector Condition Bound and Kreiss Matrix Estimates (`\label{kreiss}`) -/

section ConditionAndKreiss

/-- Matrix `V_k = [v₊(k²), v₋(k²)]` of unit complex eigenvectors of `J_k`. -/
def eigvecMatrix (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => (P.unitEigvecPlus u₀ v₀ k2).ofLp i
    | 1 => (P.unitEigvecMinus u₀ v₀ k2).ofLp i

theorem eigvecMatrix_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigvecMatrix u₀ v₀ k2 =
      Matrix.of fun i j ↦
        match j with
        | 0 => (P.unitEigvecPlus u₀ v₀ k2).ofLp i
        | 1 => (P.unitEigvecMinus u₀ v₀ k2).ofLp i := by rfl

@[simp, grind =]
theorem eigvecMatrix_col_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) (i : Fin 2) :
    P.eigvecMatrix u₀ v₀ k2 i 0 = (P.unitEigvecPlus u₀ v₀ k2).ofLp i := by rfl

@[simp, grind =]
theorem eigvecMatrix_col_one (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) (i : Fin 2) :
    P.eigvecMatrix u₀ v₀ k2 i 1 = (P.unitEigvecMinus u₀ v₀ k2).ofLp i := by rfl

/-- Condition number `μ(V_k) = ‖V_k‖ ‖V_k⁻¹‖` in the Euclidean `ℓ²` operator norm. -/
def eigvecCond (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  ‖P.eigvecMatrix u₀ v₀ k2‖ * ‖(P.eigvecMatrix u₀ v₀ k2)⁻¹‖

theorem eigvecCond_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigvecCond u₀ v₀ k2 =
      ‖P.eigvecMatrix u₀ v₀ k2‖ * ‖(P.eigvecMatrix u₀ v₀ k2)⁻¹‖ := by rfl

theorem eigvecCond_nonneg (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : 0 ≤ P.eigvecCond u₀ v₀ k2 :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Determinant of `V_k` is nonzero whenever `g_u ≠ 0` and `modeDiscriminant ≠ 0`. -/
theorem eigvecMatrix_det_ne_zero {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) (hdisc : P.modeDiscriminant u₀ v₀ k2 ≠ 0) :
    (P.eigvecMatrix u₀ v₀ k2).det ≠ 0 := by
  rw [Matrix.det_fin_two, eigvecMatrix_col_zero, eigvecMatrix_col_one,
    eigvecMatrix_col_zero, eigvecMatrix_col_one, unitEigvecPlus_def, unitEigvecMinus_def]
  set np := ‖P.rawEigvecPlus u₀ v₀ k2‖
  set nm := ‖P.rawEigvecMinus u₀ v₀ k2‖
  set vp := P.rawEigvecPlus u₀ v₀ k2
  set vm := P.rawEigvecMinus u₀ v₀ k2
  have hnp : np ≠ 0 := norm_ne_zero_iff.mpr (P.rawEigvecPlus_ne_zero hgu)
  have hnm : nm ≠ 0 := norm_ne_zero_iff.mpr (P.rawEigvecMinus_ne_zero hgu)
  have hfactor : (((np : ℂ)⁻¹ • vp).ofLp 0 * ((nm : ℂ)⁻¹ • vm).ofLp 1 -
      ((nm : ℂ)⁻¹ • vm).ofLp 0 * ((np : ℂ)⁻¹ • vp).ofLp 1) =
      ((np : ℂ)⁻¹ * (nm : ℂ)⁻¹) * (-(vp.ofLp 1 * vm.ofLp 0) + vp.ofLp 0 * vm.ofLp 1) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet : -(vp.ofLp 1 * vm.ofLp 0) + vp.ofLp 0 * vm.ofLp 1 =
      ((4 * P.reactJacobian u₀ v₀ 1 0 : ℝ) : ℂ) * P.modeEigSqrt u₀ v₀ k2 := by
    dsimp only [vp, vm]
    simp only [rawEigvecPlus_ofLp_zero, rawEigvecPlus_ofLp_one, rawEigvecMinus_ofLp_zero,
      rawEigvecMinus_ofLp_one, modeJacobian_one_zero]
    push_cast
    ring
  rw [hfactor, hdet]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnp))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnm))) (mul_ne_zero ?_ ?_)
  · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hgu)
  · rwa [ne_eq, modeEigSqrt_eq_zero_iff]

theorem isUnit_eigvecMatrix {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) (hdisc : P.modeDiscriminant u₀ v₀ k2 ≠ 0) :
    IsUnit (P.eigvecMatrix u₀ v₀ k2) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (eigvecMatrix_det_ne_zero hgu hdisc))

/-- `1 ≤ μ(V_k)` whenever `V_k` is invertible (`g_u ≠ 0` and `modeDiscriminant ≠ 0`). -/
theorem one_le_eigvecCond {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) (hdisc : P.modeDiscriminant u₀ v₀ k2 ≠ 0) :
    1 ≤ P.eigvecCond u₀ v₀ k2 := by
  have hdet := eigvecMatrix_det_ne_zero hgu hdisc
  have hmul : P.eigvecMatrix u₀ v₀ k2 * (P.eigvecMatrix u₀ v₀ k2)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hnorm1 : (1 : ℝ) = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  rw [hnorm1, ← hmul, eigvecCond_def]
  exact norm_mul_le _ _

/-- Eigenbasis identity `J_k V_k = V_k diag(λ₊, λ₋)`. -/
theorem eigvecMatrix_mul_diagonal (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).toComplex * P.eigvecMatrix u₀ v₀ k2 =
      P.eigvecMatrix u₀ v₀ k2 *
        Matrix.diagonal ![P.eigenvaluePlus u₀ v₀ k2, P.eigenvalueMinus u₀ v₀ k2] := by
  have hp := P.modeJacobian_toEuclideanLin_unitEigvecPlus u₀ v₀ k2
  have hm := P.modeJacobian_toEuclideanLin_unitEigvecMinus u₀ v₀ k2
  ext i j
  fin_cases j
  · have hpi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp i) hp
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul] at hpi
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, mul_comm] using hpi
  · have hmi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp i) hm
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul] at hmi
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, mul_comm] using hmi

/-- Diagonalizable mode condition-number bound:
for `g_u ≠ 0`, `modeDiscriminant ≠ 0`, and `t ≥ 0`,
`ρ_k(t) ≤ μ(V_k) exp (t Re(λ₊(k²)))`. -/
theorem amplificationEnvelope_le_cond_mul_exp {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) (hdisc : P.modeDiscriminant u₀ v₀ k2 ≠ 0)
    (ht : 0 ≤ t) :
    P.amplificationEnvelope u₀ v₀ k2 t ≤
      P.eigvecCond u₀ v₀ k2 * Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) := by
  have hu := isUnit_eigvecMatrix hgu hdisc
  let V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := hu.unit
  let Λ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![P.eigenvaluePlus u₀ v₀ k2, P.eigenvalueMinus u₀ v₀ k2]
  have hconj : (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex =
      (V : Matrix (Fin 2) (Fin 2) ℂ) * ((t : ℂ) • Λ) *
        ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hVmul : (P.modeJacobian u₀ v₀ k2).toComplex * (V : Matrix (Fin 2) (Fin 2) ℂ) =
        (V : Matrix (Fin 2) (Fin 2) ℂ) * Λ := P.eigvecMatrix_mul_diagonal u₀ v₀ k2
    have hJ : (P.modeJacobian u₀ v₀ k2).toComplex =
        (V : Matrix (Fin 2) (Fin 2) ℂ) * Λ *
          ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc (P.modeJacobian u₀ v₀ k2).toComplex
        _ = (P.modeJacobian u₀ v₀ k2).toComplex *
              ((V : Matrix (Fin 2) (Fin 2) ℂ) *
                ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
            simp
        _ = ((P.modeJacobian u₀ v₀ k2).toComplex * (V : Matrix (Fin 2) (Fin 2) ℂ)) *
              ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [Matrix.mul_assoc]
        _ = (V : Matrix (Fin 2) (Fin 2) ℂ) * Λ *
              ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hVmul]
    rw [hJ, Matrix.mul_smul, Matrix.smul_mul]
  have hexp_eq : NormedSpace.exp ((t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex) =
      (V : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • Λ) *
        ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hconj, Matrix.exp_units_conj]
  have hΛ_smul : (t : ℂ) • Λ =
      Matrix.diagonal ![(t : ℂ) * P.eigenvaluePlus u₀ v₀ k2,
        (t : ℂ) * P.eigenvalueMinus u₀ v₀ k2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ]
  have hexp_Λ : ‖NormedSpace.exp ((t : ℂ) • Λ)‖ =
      Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) := by
    rw [hΛ_smul, Matrix.exp_diagonal, Matrix.l2_opNorm_diagonal]
    have hre_le : (P.eigenvalueMinus u₀ v₀ k2).re ≤ (P.eigenvaluePlus u₀ v₀ k2).re := by
      have h1 : (P.eigenvalueMinus u₀ v₀ k2).re ≤ (P.modeJacobian u₀ v₀ k2).spectralAbscissa :=
        Matrix.re_le_spectralAbscissa
          ((P.mem_spectrum_modeJacobian_iff u₀ v₀ k2 _).mpr (Or.inr rfl))
      rwa [P.spectralAbscissa_modeJacobian_eq u₀ v₀ k2] at h1
    have hd0 : ‖NormedSpace.exp ![(t : ℂ) * P.eigenvaluePlus u₀ v₀ k2,
        (t : ℂ) * P.eigenvalueMinus u₀ v₀ k2] 0‖ =
        Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) := by
      rw [Pi.exp_def]
      dsimp only [Matrix.cons_val_zero]
      rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      simp
    have hd1 : ‖NormedSpace.exp ![(t : ℂ) * P.eigenvaluePlus u₀ v₀ k2,
        (t : ℂ) * P.eigenvalueMinus u₀ v₀ k2] 1‖ =
        Real.exp (t * (P.eigenvalueMinus u₀ v₀ k2).re) := by
      rw [Pi.exp_def]
      dsimp only [Matrix.cons_val_one]
      rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      simp
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le, Fin.forall_fin_two]
      exact ⟨hd0.le, hd1.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_le ht))⟩
    · rw [← hd0]
      exact norm_le_pi_norm _ 0
  have hinv_eq : ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (P.eigvecMatrix u₀ v₀ k2)⁻¹ := by
    have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ) *
        ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp
    exact (Matrix.inv_eq_right_inv hV1).symm
  have hsmul_c : ((t • P.modeJacobian u₀ v₀ k2).toComplex) =
      (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex := Matrix.toComplex_smul_real t _
  rw [amplificationEnvelope_def, ← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, hsmul_c,
    hexp_eq]
  calc ‖(V : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • Λ) *
        ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖
    _ ≤ ‖(V : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • Λ)‖ *
        ‖((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
        norm_mul_le _ _
    _ ≤ (‖(V : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖NormedSpace.exp ((t : ℂ) • Λ)‖) *
        ‖(P.eigvecMatrix u₀ v₀ k2)⁻¹‖ := by
        rw [hinv_eq]
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = P.eigvecCond u₀ v₀ k2 * Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) := by
        rw [eigvecCond_def, hexp_Λ]
        change ‖P.eigvecMatrix u₀ v₀ k2‖ * Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) *
          ‖(P.eigvecMatrix u₀ v₀ k2)⁻¹‖ = _
        ring

/-- Kreiss constant `K(J_k)` of the linearized mode Jacobian `J_k`. -/
def kreissConst (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  (P.modeJacobian u₀ v₀ k2).toComplex.kreissConst

theorem kreissConst_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.kreissConst u₀ v₀ k2 = (P.modeJacobian u₀ v₀ k2).toComplex.kreissConst := by rfl

theorem kreissConst_nonneg (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    0 ≤ P.kreissConst u₀ v₀ k2 :=
  Matrix.kreissConst_nonneg _

private lemma hurwitz_spectrum_re_neg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    ∀ μ ∈ spectrum ℂ (P.modeJacobian u₀ v₀ k2).toComplex, μ.re < 0 := fun μ hμ ↦
  Matrix.isHurwitzStable_iff.mp hJ μ
    ((Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero _ μ).mp hμ)

/-- Resolvent formula for the Kreiss constant of Hurwitz-stable modes:
`K(J_k) = sup_{Re z > 0} Re z ‖(z I - J_k)⁻¹‖`. -/
theorem kreissConst_eq_sSup_re_mul_resolvent_of_hurwitz {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    P.kreissConst u₀ v₀ k2 =
      sSup ((fun z : ℂ ↦ z.re * ‖(z • 1 - (P.modeJacobian u₀ v₀ k2).toComplex)⁻¹‖) ''
        {z : ℂ | 0 < z.re}) :=
  Matrix.kreissConst_eq_sSup_re_mul_l2_opNorm_inv _
    (Matrix.bddAbove_pseudospectralAbscissa_div_of_hurwitz _ (hurwitz_spectrum_re_neg hJ))

/-- Laplace Kreiss lower bound: for any Hurwitz-stable mode `J_k`, the amplification
envelope is bounded above on `[0, ∞)` and `K(J_k) ≤ sup_{t ≥ 0} ρ_k(t)`. -/
theorem kreissConst_le_sSup_amplificationEnvelope_of_hurwitz {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    BddAbove ((fun t : ℝ ↦ P.amplificationEnvelope u₀ v₀ k2 t) '' Set.Ici 0) ∧
      P.kreissConst u₀ v₀ k2 ≤
        sSup ((fun t : ℝ ↦ P.amplificationEnvelope u₀ v₀ k2 t) '' Set.Ici 0) := by
  have heq : (fun t : ℝ ↦ ‖NormedSpace.exp ((t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex)‖) =
      fun t : ℝ ↦ P.amplificationEnvelope u₀ v₀ k2 t := by
    ext t
    have hsmul_c : ((t • P.modeJacobian u₀ v₀ k2).toComplex) =
        (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex := Matrix.toComplex_smul_real t _
    rw [amplificationEnvelope_def]
    conv_rhs => rw [← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, hsmul_c]
  simpa only [heq, ← kreissConst_def] using
    Matrix.kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz _ (hurwitz_spectrum_re_neg hJ)

/-- Planar Kreiss matrix upper bound: for any Hurwitz-stable mode `J_k` and `t ≥ 0`,
`ρ_k(t) ≤ 2 e K(J_k)`. -/
theorem amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst {P : ChemotaxisPDE}
    {u₀ v₀ k2 t : ℝ} (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) (ht : 0 ≤ t) :
    P.amplificationEnvelope u₀ v₀ k2 t ≤ 2 * Real.exp 1 * P.kreissConst u₀ v₀ k2 :=
  Matrix.l2_opNorm_exp_real_le_two_mul_exp_one_mul_kreissConst_of_hurwitz _ hJ ht

/-- Bounded-Kreiss-ratio variant of `amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst`,
valid whenever the pseudospectral-abscissa ratio `α_ε(J_k) / ε` is bounded above on `(0, ∞)`. -/
theorem amplificationEnvelope_le_two_mul_exp_one_mul_kreissConst_of_bddAbove {P : ChemotaxisPDE}
    {u₀ v₀ k2 t : ℝ}
    (hbdd : BddAbove ((fun ε : ℝ ↦
      (P.modeJacobian u₀ v₀ k2).toComplex.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    (ht : 0 ≤ t) :
    P.amplificationEnvelope u₀ v₀ k2 t ≤ 2 * Real.exp 1 * P.kreissConst u₀ v₀ k2 := by
  have hsmul_c : ((t • P.modeJacobian u₀ v₀ k2).toComplex) =
      (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex := Matrix.toComplex_smul_real t _
  rw [amplificationEnvelope_def, ← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, hsmul_c,
    kreissConst_def]
  exact Matrix.l2_opNorm_exp_le_two_mul_exp_one_mul_kreissConst _ hbdd ht

end ConditionAndKreiss

/-!
### 2. Klika Real Indicator and Peak Bound (`\label{eq:chi_real}`, `\label{eq:max_chi_real}`)
-/

section KlikaReal

/-- Eigenvalue gap real part `Σ = Re(λ₊(k²) - λ₋(k²))` (`= √Δ_k` when `0 ≤ Δ_k`). -/
def eigGap (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  (P.eigenvaluePlus u₀ v₀ k2 - P.eigenvalueMinus u₀ v₀ k2).re

theorem eigGap_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigGap u₀ v₀ k2 = (P.eigenvaluePlus u₀ v₀ k2 - P.eigenvalueMinus u₀ v₀ k2).re := by rfl

theorem eigGap_eq_sub_re (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigGap u₀ v₀ k2 =
      (P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re := by
  rw [eigGap_def, Complex.sub_re]

theorem eigGap_eq_sqrt_of_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    P.eigGap u₀ v₀ k2 = Real.sqrt (P.modeDiscriminant u₀ v₀ k2) := by
  rw [eigGap_def, eigenvaluePlus_sub_eigenvalueMinus, modeEigSqrt_of_nonneg hdisc,
    Complex.ofReal_re]

/-- Klika's real-eigenvalue transient indicator:
`χ(t) = δ(k²)⁻¹ (e^{Re(λ₊) t} - e^{Re(λ₋) t})`. -/
def klikaChiReal (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) : ℝ :=
  (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
    (Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) -
      Real.exp ((P.eigenvalueMinus u₀ v₀ k2).re * t))

theorem klikaChiReal_def (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) :
    P.klikaChiReal u₀ v₀ k2 t =
      (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
        (Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) -
          Real.exp ((P.eigenvalueMinus u₀ v₀ k2).re * t)) := by rfl

@[simp]
theorem klikaChiReal_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.klikaChiReal u₀ v₀ k2 0 = 0 := by
  simp [klikaChiReal_def]

theorem klikaChiReal_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2) (ht : 0 ≤ t) :
    0 ≤ P.klikaChiReal u₀ v₀ k2 t := by
  have hle : (P.eigenvalueMinus u₀ v₀ k2).re ≤ (P.eigenvaluePlus u₀ v₀ k2).re := by
    rw [eigenvalueMinus_re_of_disc_nonneg hdisc, eigenvaluePlus_re_of_disc_nonneg hdisc]
    linarith [Real.sqrt_nonneg (P.modeDiscriminant u₀ v₀ k2)]
  rw [klikaChiReal_def]
  exact mul_nonneg (inv_nonneg.mpr (eigvecOrthogonality_nonneg P u₀ v₀ k2))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht)))

/-- Klika real peak time `t^* = Σ⁻¹ log (λ₋ / λ₊)`. -/
def klikaPeakTimeReal (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  (P.eigGap u₀ v₀ k2)⁻¹ *
    Real.log ((P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re)

theorem klikaPeakTimeReal_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.klikaPeakTimeReal u₀ v₀ k2 =
      (P.eigGap u₀ v₀ k2)⁻¹ *
        Real.log ((P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re) := by rfl

/-- Klika's real-eigenvalue peak amplification:
`χ^* = δ⁻¹ (λ₋ / λ₊)^{λ₊ / Σ} (1 - λ₊ / λ₋)`. -/
def klikaChiStarReal (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
    ((P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re) ^
      ((P.eigenvaluePlus u₀ v₀ k2).re / P.eigGap u₀ v₀ k2) *
    (1 - (P.eigenvaluePlus u₀ v₀ k2).re / (P.eigenvalueMinus u₀ v₀ k2).re)

theorem klikaChiStarReal_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.klikaChiStarReal u₀ v₀ k2 =
      (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
        ((P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re) ^
          ((P.eigenvaluePlus u₀ v₀ k2).re / P.eigGap u₀ v₀ k2) *
        (1 - (P.eigenvaluePlus u₀ v₀ k2).re / (P.eigenvalueMinus u₀ v₀ k2).re) := by rfl

theorem klikaPeakTimeReal_pos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2)
    (hplus : (P.eigenvaluePlus u₀ v₀ k2).re < 0) :
    0 < P.klikaPeakTimeReal u₀ v₀ k2 := by
  have hlt := P.eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos hdisc
  have hminus : (P.eigenvalueMinus u₀ v₀ k2).re < 0 := hlt.trans hplus
  have hgap : 0 < P.eigGap u₀ v₀ k2 := by
    rw [eigGap_eq_sub_re]
    exact sub_pos.mpr hlt
  have hratio : 1 < (P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re := by
    rw [← neg_div_neg_eq, one_lt_div (neg_pos.mpr hplus)]
    linarith
  rw [klikaPeakTimeReal_def]
  exact mul_pos (inv_pos.mpr hgap) (Real.log_pos hratio)

theorem klikaChiReal_peakTimeReal_eq {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2)
    (hplus : (P.eigenvaluePlus u₀ v₀ k2).re < 0) :
    P.klikaChiReal u₀ v₀ k2 (P.klikaPeakTimeReal u₀ v₀ k2) =
      P.klikaChiStarReal u₀ v₀ k2 := by
  have hlt := P.eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos hdisc
  have hminus : (P.eigenvalueMinus u₀ v₀ k2).re < 0 := hlt.trans hplus
  set lp := (P.eigenvaluePlus u₀ v₀ k2).re
  set lm := (P.eigenvalueMinus u₀ v₀ k2).re
  set gap := P.eigGap u₀ v₀ k2
  set r := lm / lp
  have hgap : gap = lp - lm := eigGap_eq_sub_re P u₀ v₀ k2
  have hgap_pos : 0 < gap := by rw [hgap]; exact sub_pos.mpr hlt
  have hr_pos : 0 < r := div_pos_of_neg_of_neg hminus hplus
  have hexp_p : Real.exp (lp * P.klikaPeakTimeReal u₀ v₀ k2) = r ^ (lp / gap) := by
    rw [klikaPeakTimeReal_def, Real.rpow_def_of_pos hr_pos]
    congr 1
    change lp * (gap⁻¹ * Real.log r) = Real.log r * (lp / gap)
    ring
  have hexp_m : Real.exp (lm * P.klikaPeakTimeReal u₀ v₀ k2) =
      r ^ (lp / gap) * (lp / lm) := by
    have hinv : r⁻¹ = lp / lm := by dsimp only [r]; rw [inv_div]
    calc Real.exp (lm * P.klikaPeakTimeReal u₀ v₀ k2)
      _ = r ^ (lm / gap) := by
          rw [klikaPeakTimeReal_def, Real.rpow_def_of_pos hr_pos]
          congr 1
          change lm * (gap⁻¹ * Real.log r) = Real.log r * (lm / gap)
          ring
      _ = r ^ (lp / gap - 1) := by
          congr 1
          rw [hgap]
          field_simp [hgap_pos.ne']
          ring
      _ = r ^ (lp / gap) / r ^ (1 : ℝ) := Real.rpow_sub hr_pos (lp / gap) 1
      _ = r ^ (lp / gap) * (lp / lm) := by
          rw [Real.rpow_one, div_eq_mul_inv, hinv]
  rw [klikaChiReal_def, klikaChiStarReal_def]
  change (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
      (Real.exp (lp * P.klikaPeakTimeReal u₀ v₀ k2) -
        Real.exp (lm * P.klikaPeakTimeReal u₀ v₀ k2)) =
    (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * r ^ (lp / gap) * (1 - lp / lm)
  rw [hexp_p, hexp_m]
  ring

/-- Global optimality of `klikaPeakTimeReal`: when `0 < modeDiscriminant` and `Re(λ₊) < 0`
(so `λ₋ < λ₊ < 0`), `χ(t) ≤ χ^*` for every `t : ℝ`. -/
theorem klikaChiReal_le_klikaChiStarReal {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2)
    (hplus : (P.eigenvaluePlus u₀ v₀ k2).re < 0) (t : ℝ) :
    P.klikaChiReal u₀ v₀ k2 t ≤ P.klikaChiStarReal u₀ v₀ k2 := by
  have hlt := P.eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos hdisc
  have hminus : (P.eigenvalueMinus u₀ v₀ k2).re < 0 := hlt.trans hplus
  set lp := (P.eigenvaluePlus u₀ v₀ k2).re
  set lm := (P.eigenvalueMinus u₀ v₀ k2).re
  set gap := P.eigGap u₀ v₀ k2
  set ts := P.klikaPeakTimeReal u₀ v₀ k2
  have hgap : gap = lp - lm := eigGap_eq_sub_re P u₀ v₀ k2
  have hgap_pos : 0 < gap := by rw [hgap]; exact sub_pos.mpr hlt
  let g : ℝ → ℝ := fun s ↦ Real.exp (lp * s) - Real.exp (lm * s)
  have hg_diff : ∀ s : ℝ, HasDerivAt g (lp * Real.exp (lp * s) - lm * Real.exp (lm * s)) s :=
    fun s ↦ by
    have h1 := ((hasDerivAt_id s).const_mul lp).exp
    have h2 := ((hasDerivAt_id s).const_mul lm).exp
    exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)
  have hts_eq : Real.exp (gap * ts) = lm / lp := by
    have hr : 0 < lm / lp := div_pos_of_neg_of_neg hminus hplus
    rw [show gap * ts = Real.log (lm / lp) from by
      dsimp only [ts]; rw [klikaPeakTimeReal_def]
      change gap * (gap⁻¹ * Real.log (lm / lp)) = Real.log (lm / lp)
      exact mul_inv_cancel_left₀ hgap_pos.ne' _]
    exact Real.exp_log hr
  have hderiv_sign : ∀ s : ℝ,
      (s ≤ ts → 0 ≤ lp * Real.exp (lp * s) - lm * Real.exp (lm * s)) ∧
        (ts ≤ s → lp * Real.exp (lp * s) - lm * Real.exp (lm * s) ≤ 0) := fun s ↦ by
    have hid : lp * Real.exp (lp * s) - lm * Real.exp (lm * s) =
        Real.exp (lm * s) * (-lp) * (Real.exp (gap * ts) - Real.exp (gap * s)) := by
      rw [hts_eq, mul_sub]
      have hl : Real.exp (lm * s) * (-lp) * (lm / lp) = -lm * Real.exp (lm * s) := by
        field_simp [hplus.ne]
      have hp : Real.exp (lm * s) * (-lp) * Real.exp (gap * s) = -lp * Real.exp (lp * s) := by
        rw [mul_assoc, mul_comm (-lp), ← mul_assoc, ← Real.exp_add]
        have he : lm * s + gap * s = lp * s := by rw [hgap]; ring
        rw [he]
        ring
      linarith
    have hpos_pref : 0 < Real.exp (lm * s) * (-lp) := mul_pos (Real.exp_pos _) (neg_pos.mpr hplus)
    rw [hid]
    refine ⟨fun hs ↦ mul_nonneg hpos_pref.le ?_, fun hs ↦ mul_nonpos_of_nonneg_of_nonpos
      hpos_pref.le ?_⟩
    · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hgap_pos.le))
    · exact sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hgap_pos.le))
  have hg_mono : MonotoneOn g (Set.Iic ts) :=
    monotoneOn_of_deriv_nonneg (convex_Iic ts)
      (fun s _ ↦ (hg_diff s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_diff s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Iic] at hs
        rw [(hg_diff s).deriv]
        exact (hderiv_sign s).1 hs.le
  have hg_anti : AntitoneOn g (Set.Ici ts) :=
    antitoneOn_of_deriv_nonpos (convex_Ici ts)
      (fun s _ ↦ (hg_diff s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_diff s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hg_diff s).deriv]
        exact (hderiv_sign s).2 hs.le
  have hg_le : g t ≤ g ts := by
    rcases le_total t ts with ht_le | ts_le
    · exact hg_mono ht_le le_rfl ht_le
    · exact hg_anti le_rfl ts_le ts_le
  rw [← P.klikaChiReal_peakTimeReal_eq hdisc hplus, klikaChiReal_def, klikaChiReal_def]
  exact mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr (P.eigvecOrthogonality_nonneg u₀ v₀ k2))

end KlikaReal

/-! ### 3. Real Schur Bridge and Two-Sided Amplification Envelope Bounds -/

section SchurBridge

/-- Real orthogonal Schur matrix `Q` built from the real unit eigenvector corresponding to
`λ₊(k²)` when `0 ≤ modeDiscriminant`. -/
def schurOrthogonalRot (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J := P.modeJacobian u₀ v₀ k2
  let s := Real.sqrt (P.modeDiscriminant u₀ v₀ k2)
  let u := (J 0 0 - J 1 1) + s
  let w := 2 * J 1 0
  let r := Real.sqrt (u ^ 2 + w ^ 2)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u / r
    | 0, 1 => -(w / r)
    | 1, 0 => w / r
    | 1, 1 => u / r

theorem schurOrthogonalRot_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.schurOrthogonalRot u₀ v₀ k2 =
      let J := P.modeJacobian u₀ v₀ k2
      let s := Real.sqrt (P.modeDiscriminant u₀ v₀ k2)
      let u := (J 0 0 - J 1 1) + s
      let w := 2 * J 1 0
      let r := Real.sqrt (u ^ 2 + w ^ 2)
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => u / r
        | 0, 1 => -(w / r)
        | 1, 0 => w / r
        | 1, 1 => u / r := by rfl

private lemma schurOrthogonalRot_mul_transpose (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ)
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    P.schurOrthogonalRot u₀ v₀ k2 * (P.schurOrthogonalRot u₀ v₀ k2)ᵀ = 1 ∧
      (P.schurOrthogonalRot u₀ v₀ k2)ᵀ * P.schurOrthogonalRot u₀ v₀ k2 = 1 := by
  set J := P.modeJacobian u₀ v₀ k2
  set s := Real.sqrt (P.modeDiscriminant u₀ v₀ k2)
  set u := (J 0 0 - J 1 1) + s
  set w := 2 * J 1 0
  set r := Real.sqrt (u ^ 2 + w ^ 2)
  have hw_ne : w ≠ 0 := by
    dsimp only [w, J]
    rw [modeJacobian_one_zero]
    exact mul_ne_zero (by norm_num) hgu
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hunit : (u / r) ^ 2 + (w / r) ^ 2 = 1 := by
    have hr_sq : r ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hQ00 : P.schurOrthogonalRot u₀ v₀ k2 0 0 = u / r := rfl
  have hQ01 : P.schurOrthogonalRot u₀ v₀ k2 0 1 = -(w / r) := rfl
  have hQ10 : P.schurOrthogonalRot u₀ v₀ k2 1 0 = w / r := rfl
  have hQ11 : P.schurOrthogonalRot u₀ v₀ k2 1 1 = u / r := rfl
  refine ⟨?_, ?_⟩
  · refine Matrix.ext (Fin.forall_fin_two.mpr ?_)
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      hQ00, hQ01, hQ10, hQ11, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨⟨by linear_combination hunit, by ring⟩, ⟨by ring, by linear_combination hunit⟩⟩
  · refine Matrix.ext (Fin.forall_fin_two.mpr ?_)
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      hQ00, hQ01, hQ10, hQ11, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨⟨by linear_combination hunit, by ring⟩, ⟨by ring, by linear_combination hunit⟩⟩

/-- Orthogonal Schur triangularization of `J_k` when `0 ≤ modeDiscriminant` and `g_u ≠ 0`:
`Qᵀ J_k Q = [[λ₊.re, J_k 0 1 - J_k 1 0], [0, λ₋.re]]`. -/
theorem schur_conj_modeJacobian_eq_upperTriangularFinTwo {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2) (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    (P.schurOrthogonalRot u₀ v₀ k2)ᵀ * P.modeJacobian u₀ v₀ k2 *
        P.schurOrthogonalRot u₀ v₀ k2 =
      Matrix.upperTriangularFinTwo (P.eigenvaluePlus u₀ v₀ k2).re
        (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0)
        (P.eigenvalueMinus u₀ v₀ k2).re := by
  set J := P.modeJacobian u₀ v₀ k2
  set a := J 0 0
  set b := J 0 1
  set c := J 1 0
  set d := J 1 1
  set s := Real.sqrt (P.modeDiscriminant u₀ v₀ k2)
  set u := (a - d) + s
  set w := 2 * c
  set r := Real.sqrt (u ^ 2 + w ^ 2)
  have hc_ne : c ≠ 0 := by dsimp only [c, J]; rwa [modeJacobian_one_zero]
  have hw_ne : w ≠ 0 := mul_ne_zero (by norm_num) hc_ne
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * c * b := by
    have h2 : s ^ 2 = P.modeDiscriminant u₀ v₀ k2 := Real.sq_sqrt hdisc
    rw [h2, modeDiscriminant_eq]
    dsimp only [a, b, c, d, J]
    rw [modeJacobian_zero_zero, modeJacobian_zero_one, modeJacobian_one_zero,
      modeJacobian_one_one]
    ring
  have hr_sq : r ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hunit : (u / r) ^ 2 + (w / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hJu0 : a * u + b * w = ((a + d + s) / 2) * u := by
    dsimp only [u, w]
    linear_combination -(1 / 2 : ℝ) * hs_sq
  have hJu1 : c * u + d * w = ((a + d + s) / 2) * w := by
    dsimp only [u, w]
    ring
  have h10 : -w * (a * u + b * w) + u * (c * u + d * w) = 0 := by
    rw [hJu0, hJu1]; ring
  have hlp : (P.eigenvaluePlus u₀ v₀ k2).re = (a + d + s) / 2 := by
    rw [eigenvaluePlus_re_of_disc_nonneg hdisc, Matrix.trace_fin_two]
  have hlm : (P.eigenvalueMinus u₀ v₀ k2).re = (a + d - s) / 2 := by
    rw [eigenvalueMinus_re_of_disc_nonneg hdisc, Matrix.trace_fin_two]
  have hQ00 : P.schurOrthogonalRot u₀ v₀ k2 0 0 = u / r := rfl
  have hQ01 : P.schurOrthogonalRot u₀ v₀ k2 0 1 = -(w / r) := rfl
  have hQ10 : P.schurOrthogonalRot u₀ v₀ k2 1 0 = w / r := rfl
  have hQ11 : P.schurOrthogonalRot u₀ v₀ k2 1 1 = u / r := rfl
  have h00_eq : (u / r * a + w / r * c) * (u / r) + (u / r * b + w / r * d) * (w / r) =
      (a + d + s) / 2 := by
    calc (u / r * a + w / r * c) * (u / r) + (u / r * b + w / r * d) * (w / r)
      _ = u / r ^ 2 * (a * u + b * w) + w / r ^ 2 * (c * u + d * w) := by ring
      _ = ((u / r) ^ 2 + (w / r) ^ 2) * ((a + d + s) / 2) := by rw [hJu0, hJu1]; ring
      _ = (a + d + s) / 2 := by rw [hunit, one_mul]
  refine Matrix.ext (Fin.forall_fin_two.mpr ?_)
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    hQ00, hQ01, hQ10, hQ11, Matrix.upperTriangularFinTwo_zero_zero,
    Matrix.upperTriangularFinTwo_zero_one, Matrix.upperTriangularFinTwo_one_zero,
    Matrix.upperTriangularFinTwo_one_one, hlp, hlm]
  refine ⟨⟨h00_eq, ?_⟩, ⟨?_, ?_⟩⟩
  · change (u / r * a + w / r * c) * -(w / r) + (u / r * b + w / r * d) * (u / r) = b - c
    have h0 : (-w * u * a - w * w * c + u * u * b + u * w * d) = (u ^ 2 + w ^ 2) * (b - c) := by
      linear_combination h10
    calc (u / r * a + w / r * c) * (-(w / r)) + (u / r * b + w / r * d) * (u / r)
      _ = (-w * u * a - w * w * c + u * u * b + u * w * d) / r ^ 2 := by ring
      _ = (u ^ 2 + w ^ 2) * (b - c) / r ^ 2 := by rw [h0]
      _ = ((u / r) ^ 2 + (w / r) ^ 2) * (b - c) := by ring
      _ = b - c := by rw [hunit, one_mul]
  · change (-(w / r) * a + u / r * c) * (u / r) + (-(w / r) * b + u / r * d) * (w / r) = 0
    calc (-(w / r) * a + u / r * c) * (u / r) + (-(w / r) * b + u / r * d) * (w / r)
      _ = (-w * (a * u + b * w) + u * (c * u + d * w)) / r ^ 2 := by ring
      _ = 0 := by rw [h10, zero_div]
  · change (-(w / r) * a + u / r * c) * -(w / r) + (-(w / r) * b + u / r * d) * (u / r) =
        (a + d - s) / 2
    have htr : (u / r * a + w / r * c) * (u / r) + (u / r * b + w / r * d) * (w / r) +
        ((-(w / r) * a + u / r * c) * (-(w / r)) + (-(w / r) * b + u / r * d) * (u / r)) =
        ((u / r) ^ 2 + (w / r) ^ 2) * (a + d) := by ring
    change (u / r * a + w / r * c) * (u / r) + (u / r * b + w / r * d) * (w / r) =
        (a + d + s) / 2 at h00_eq
    rw [h00_eq, hunit, one_mul] at htr
    linarith

private lemma amplificationEnvelope_eq_l2_opNorm_exp_schur {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2) (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    let a := Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re)
    let b := Real.exp (t * (P.eigenvalueMinus u₀ v₀ k2).re)
    let m := (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0) * (a - b) /
      ((P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re)
    P.amplificationEnvelope u₀ v₀ k2 t = ‖Matrix.upperTriangularFinTwo a m b‖ := by
  intro a b m
  set Q := P.schurOrthogonalRot u₀ v₀ k2
  obtain ⟨hQQ, hQQ'⟩ := P.schurOrthogonalRot_mul_transpose u₀ v₀ k2 hgu
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨Q.toComplex, Qᵀ.toComplex, by rw [← Matrix.toComplex_mul, hQQ, Matrix.toComplex_one],
      by rw [← Matrix.toComplex_mul, hQQ', Matrix.toComplex_one]⟩
  let Uc : unitaryGroup (Fin 2) ℂ :=
    ⟨Q.toComplex, by
      rw [Matrix.mem_unitaryGroup_iff']
      rw [star_eq_conjTranspose, ← Matrix.toComplex_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toComplex_mul, hQQ',
        Matrix.toComplex_one]⟩
  have hQ_conj : (P.modeJacobian u₀ v₀ k2).toComplex =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *
        (Matrix.upperTriangularFinTwo (P.eigenvaluePlus u₀ v₀ k2).re
          (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0)
          (P.eigenvalueMinus u₀ v₀ k2).re).toComplex *
        ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hJc := P.schur_conj_modeJacobian_eq_upperTriangularFinTwo hdisc.le hgu
    have hr : P.modeJacobian u₀ v₀ k2 = Q * (Qᵀ * P.modeJacobian u₀ v₀ k2 * Q) * Qᵀ := by
      calc P.modeJacobian u₀ v₀ k2
        _ = (Q * Qᵀ) * P.modeJacobian u₀ v₀ k2 * (Q * Qᵀ) := by
            rw [hQQ, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * P.modeJacobian u₀ v₀ k2 * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
    rw [hJc] at hr
    have hc := congrArg Matrix.toComplex hr
    rw [Matrix.toComplex_mul, Matrix.toComplex_mul] at hc
    exact hc
  have hsmul : (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((t : ℂ) • (Matrix.upperTriangularFinTwo (P.eigenvaluePlus u₀ v₀ k2).re
          (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0)
          (P.eigenvalueMinus u₀ v₀ k2).re).toComplex) *
        ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    conv_lhs => rw [hQ_conj]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hexp_tri :
      NormedSpace.exp ((t : ℂ) • (Matrix.upperTriangularFinTwo (P.eigenvaluePlus u₀ v₀ k2).re
        (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0)
        (P.eigenvalueMinus u₀ v₀ k2).re).toComplex) =
      (Matrix.upperTriangularFinTwo a m b).toComplex := by
    have hne : ((P.eigenvaluePlus u₀ v₀ k2).re : ℂ) ≠ ((P.eigenvalueMinus u₀ v₀ k2).re : ℂ) :=
      Complex.ofReal_injective.ne
        (P.eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos hdisc).ne'
    have htri_eq : (Matrix.upperTriangularFinTwo (P.eigenvaluePlus u₀ v₀ k2).re
        (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0)
        (P.eigenvalueMinus u₀ v₀ k2).re).toComplex =
        Matrix.upperTriangularFinTwo ((P.eigenvaluePlus u₀ v₀ k2).re : ℂ)
          ((P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ)
          ((P.eigenvalueMinus u₀ v₀ k2).re : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [htri_eq, Matrix.exp_smul_upperTriangularFinTwo_of_ne _ _ _ hne]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, m, Complex.ofReal_exp]
  have hU_inv : ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Uc : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    change Qᵀ.toComplex = Q.toComplexᴴ
    ext i j; simp
  have hsmul_c : ((t • P.modeJacobian u₀ v₀ k2).toComplex) =
      (t : ℂ) • (P.modeJacobian u₀ v₀ k2).toComplex := Matrix.toComplex_smul_real t _
  rw [amplificationEnvelope_def, ← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, hsmul_c,
    hsmul, Matrix.exp_units_conj, hexp_tri, hU_inv]
  change ‖(Uc : Matrix (Fin 2) (Fin 2) ℂ) * (Matrix.upperTriangularFinTwo a m b).toComplex *
      ((star Uc : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ =
    ‖Matrix.upperTriangularFinTwo a m b‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_toComplex]

/-- Squared Klika indicator identity (`0 < modeDiscriminant`, `g_u ≠ 0`):
`klikaChiReal(t)² = (e^{λ₊ t} - e^{λ₋ t})² + m(t)²`. -/
theorem klikaChiReal_sq_add_offdiag {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2) (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) (t : ℝ) :
    let a := Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re)
    let b := Real.exp (t * (P.eigenvalueMinus u₀ v₀ k2).re)
    let m := (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0) * (a - b) /
      ((P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re)
    P.klikaChiReal u₀ v₀ k2 t ^ 2 = (a - b) ^ 2 + m ^ 2 := by
  intro a b m
  have hdelta := P.eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg hdisc.le hgu
  rw [klikaChiReal_def, hdelta, nonNormalityFormula_def]
  set jb := P.modeJacobian u₀ v₀ k2 0 1
  set jc := P.modeJacobian u₀ v₀ k2 1 0
  have hden_eq : (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
      k2 * (P.Dv - P.Du)) ^ 2 +
      (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀)) ^ 2 =
      P.modeDiscriminant u₀ v₀ k2 + (jb - jc) ^ 2 := by
    rw [modeDiscriminant_eq]
    dsimp only [jb, jc]
    rw [modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  have hgap_sq : ((P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re) ^ 2 =
      P.modeDiscriminant u₀ v₀ k2 := by
    rw [← eigGap_eq_sub_re, eigGap_eq_sqrt_of_disc_nonneg hdisc.le, Real.sq_sqrt hdisc.le]
  have hinv_sq : (Real.sqrt (|P.modeDiscriminant u₀ v₀ k2| /
      (P.modeDiscriminant u₀ v₀ k2 + (jb - jc) ^ 2)))⁻¹ ^ 2 =
      1 + (jb - jc) ^ 2 / P.modeDiscriminant u₀ v₀ k2 := by
    rw [abs_of_pos hdisc, inv_pow, Real.sq_sqrt (div_nonneg hdisc.le (by positivity)),
      inv_div, add_div, div_self hdisc.ne']
  rw [hden_eq, mul_pow, hinv_sq]
  have hm_sq : m ^ 2 = (jb - jc) ^ 2 / P.modeDiscriminant u₀ v₀ k2 * (a - b) ^ 2 := by
    dsimp only [m]
    rw [div_pow, mul_pow, hgap_sq]
    ring
  have hcomm : Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) = a ∧
      Real.exp ((P.eigenvalueMinus u₀ v₀ k2).re * t) = b :=
    ⟨by rw [mul_comm], by rw [mul_comm]⟩
  rw [hcomm.1, hcomm.2, hm_sq]
  ring

private lemma real_symm_quad_max_attain (p q k : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 ∧
      (p * x.ofLp 0 + k * x.ofLp 1) * x.ofLp 0 + (k * x.ofLp 0 + q * x.ofLp 1) * x.ofLp 1 =
        ((p + q) + Real.sqrt ((p - q) ^ 2 + (2 * k) ^ 2)) / 2 := by
  set R := Real.sqrt ((p - q) ^ 2 + (2 * k) ^ 2)
  have hR_sq : R ^ 2 = (p - q) ^ 2 + (2 * k) ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hR0 : R = 0
  · have hpq : p = q := by
      have h1 : (p - q) ^ 2 + (2 * k) ^ 2 = 0 := by nlinarith only [hR_sq, hR0]
      nlinarith only [h1, sq_nonneg (p - q), sq_nonneg (2 * k)]
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    simp [hpq, hR0]
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hbad : |p - q| ≤ R :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hR_sq, sq_nonneg (2 * k)]) hR_pos.le)
    have hp0 : 0 ≤ (1 + (p - q) / R) / 2 := by
      have : -1 ≤ (p - q) / R := (le_div_iff₀ hR_pos).mpr (by linarith only [abs_le.mp hbad])
      linarith only [this]
    have hq0 : 0 ≤ (1 - (p - q) / R) / 2 := by
      have : (p - q) / R ≤ 1 := (div_le_iff₀ hR_pos).mpr (by linarith only [abs_le.mp hbad])
      linarith only [this]
    set x0 := Real.sqrt ((1 + (p - q) / R) / 2)
    set sgn := if 0 ≤ k then (1 : ℝ) else -1
    set x1 := sgn * Real.sqrt ((1 - (p - q) / R) / 2)
    let x : EuclideanSpace ℝ (Fin 2) := !₂[x0, x1]
    have hx0_sq : x0 ^ 2 = (1 + (p - q) / R) / 2 := Real.sq_sqrt hp0
    have hx1_sq : x1 ^ 2 = (1 - (p - q) / R) / 2 := by
      have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 ≤ k <;> simp [sgn, h]
      rw [show x1 ^ 2 = sgn ^ 2 * (Real.sqrt ((1 - (p - q) / R) / 2)) ^ 2 by dsimp [x1]; ring,
        hsgn_sq, one_mul, Real.sq_sqrt hq0]
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖x0‖ ^ 2 + ‖x1‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs]
        linarith only [hx0_sq, hx1_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
    have hx_prod : 2 * x0 * x1 = (2 * k) / R := by
      have hsq_p : (2 * x0 * x1) ^ 2 = ((2 * k) / R) ^ 2 := by
        calc (2 * x0 * x1) ^ 2
          _ = 4 * x0 ^ 2 * x1 ^ 2 := by ring
          _ = 1 - ((p - q) / R) ^ 2 := by rw [hx0_sq, hx1_sq]; ring
          _ = (R ^ 2 - (p - q) ^ 2) / R ^ 2 := by field_simp [hR_pos.ne']
          _ = ((2 * k) ^ 2) / R ^ 2 := by rw [hR_sq]; ring
          _ = ((2 * k) / R) ^ 2 := by rw [div_pow]
      by_cases hk : 0 ≤ k
      · have h1 : 0 ≤ 2 * x0 * x1 := by
          have hs : sgn = 1 := by simp [sgn, hk]
          dsimp only [x1]; rw [hs, one_mul]; positivity
        exact (sq_eq_sq₀ h1 (div_nonneg (by linarith) hR_pos.le)).mp hsq_p
      · have hk' : k < 0 := lt_of_not_ge hk
        have h1 : 0 ≤ -(2 * x0 * x1) := by
          have hs : sgn = -1 := by simp [sgn, hk]
          dsimp only [x1]; rw [hs]
          have : -(2 * x0 * (-1 * Real.sqrt ((1 - (p - q) / R) / 2))) =
              2 * x0 * Real.sqrt ((1 - (p - q) / R) / 2) := by ring
          rw [this]; positivity
        have h2 : 0 ≤ -((2 * k) / R) := by rw [← neg_div]; exact div_nonneg (by linarith) hR_pos.le
        have heq := (sq_eq_sq₀ h1 h2).mp (by rw [neg_sq, neg_sq]; exact hsq_p)
        linarith only [heq]
    refine ⟨x, hx_norm, ?_⟩
    change (p * x0 + k * x1) * x0 + (k * x0 + q * x1) * x1 = ((p + q) + R) / 2
    have hsum : (p * x0 + k * x1) * x0 + (k * x0 + q * x1) * x1 =
        (p + q) / 2 * (x0 ^ 2 + x1 ^ 2) + (p - q) / 2 * (x0 ^ 2 - x1 ^ 2) +
          k * (2 * x0 * x1) := by ring
    rw [hsum, show x0 ^ 2 + x1 ^ 2 = 1 by linarith only [hx0_sq, hx1_sq],
      show x0 ^ 2 - x1 ^ 2 = (p - q) / R by linarith only [hx0_sq, hx1_sq], hx_prod]
    calc (p + q) / 2 * 1 + (p - q) / 2 * ((p - q) / R) + k * (2 * k / R)
      _ = (p + q) / 2 + ((p - q) ^ 2 + (2 * k) ^ 2) / (2 * R) := by ring
      _ = (p + q) / 2 + R ^ 2 / (2 * R) := by rw [hR_sq]
      _ = ((p + q) + R) / 2 := by field_simp [hR_pos.ne']

private lemma upperTriangularFinTwo_lower_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℝ) :
    Real.sqrt ((a - b) ^ 2 + m ^ 2) ≤ ‖Matrix.upperTriangularFinTwo a m b‖ := by
  set U := Matrix.upperTriangularFinTwo a m b
  obtain ⟨x, hx1, hquad⟩ := real_symm_quad_max_attain (a ^ 2) (b ^ 2 + m ^ 2) (a * m)
  have hnorm_x : ‖U.toEuclideanLin x‖ ^ 2 =
      ((a ^ 2 + (b ^ 2 + m ^ 2)) + Real.sqrt ((a ^ 2 - (b ^ 2 + m ^ 2)) ^ 2 +
        (2 * (a * m)) ^ 2)) / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, U,
      Matrix.upperTriangularFinTwo_zero_zero, Matrix.upperTriangularFinTwo_zero_one,
      Matrix.upperTriangularFinTwo_one_zero, Matrix.upperTriangularFinTwo_one_one]
    change (a * x.ofLp 0 + m * x.ofLp 1) ^ 2 + (0 * x.ofLp 0 + b * x.ofLp 1) ^ 2 = _
    rw [← hquad]
    ring
  have hnorm_U : ‖U.toEuclideanLin x‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    have h1 : ‖U.toEuclideanLin x‖ ≤ ‖U‖ := by
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) U).le_opNorm x
      rw [Matrix.l2_opNorm_toEuclideanCLM, hx1, mul_one] at hle
      exact hle
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  set R := Real.sqrt ((a ^ 2 - (b ^ 2 + m ^ 2)) ^ 2 + (2 * (a * m)) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (a ^ 2 + b ^ 2 + m ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have halg : (a - b) ^ 2 + m ^ 2 ≤ ((a ^ 2 + (b ^ 2 + m ^ 2)) + R) / 2 := by
    set L := a ^ 2 - 4 * a * b + b ^ 2 + m ^ 2
    suffices h : L ≤ R by dsimp only [L] at h; linarith
    rcases le_or_gt L 0 with hle | hpos
    · exact hle.trans hR_nn
    · have hid : R ^ 2 - L ^ 2 = 4 * a * b * (2 * L + 3 * a * b) := by
        rw [hR_sq]; dsimp only [L]; ring
      have hdiff_nn : 0 ≤ R ^ 2 - L ^ 2 := by
        rw [hid]
        exact mul_nonneg (by positivity) (by nlinarith [mul_nonneg ha hb])
      exact le_of_sq_le_sq (by linarith) hR_nn
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp <| by
    rw [Real.sq_sqrt (by positivity)]
    exact halg.trans (hnorm_x ▸ hnorm_U)

/-- **Pointwise Klika lower bound**:
whenever `0 < modeDiscriminant`, `g_u ≠ 0`, and `t ≥ 0`, `χ(t) ≤ ρ_k(t)`. -/
theorem klikaChiReal_le_amplificationEnvelope {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2) (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0)
    (ht : 0 ≤ t) :
    P.klikaChiReal u₀ v₀ k2 t ≤ P.amplificationEnvelope u₀ v₀ k2 t := by
  set a := Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re)
  set b := Real.exp (t * (P.eigenvalueMinus u₀ v₀ k2).re)
  set m := (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0) * (a - b) /
    ((P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re)
  have hamp := P.amplificationEnvelope_eq_l2_opNorm_exp_schur hdisc hgu (t := t)
  have hsq := P.klikaChiReal_sq_add_offdiag hdisc hgu t
  have hnn : 0 ≤ P.klikaChiReal u₀ v₀ k2 t := klikaChiReal_nonneg hdisc.le ht
  have heq : P.klikaChiReal u₀ v₀ k2 t = Real.sqrt ((a - b) ^ 2 + m ^ 2) := by
    rw [← hsq, Real.sqrt_sq hnn]
  rw [heq, hamp]
  exact upperTriangularFinTwo_lower_bound (Real.exp_pos _).le (Real.exp_pos _).le m

/-- **Klika peak amplification lower bound**:
when `0 < modeDiscriminant`, `Re(λ₊) < 0`, and `g_u ≠ 0`,
`χ^* ≤ ρ_k(t^*)`. -/
theorem klikaChiStarReal_le_amplificationEnvelope_peakTimeReal {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2)
    (hplus : (P.eigenvaluePlus u₀ v₀ k2).re < 0)
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    P.klikaChiStarReal u₀ v₀ k2 ≤
      P.amplificationEnvelope u₀ v₀ k2 (P.klikaPeakTimeReal u₀ v₀ k2) := by
  rw [← P.klikaChiReal_peakTimeReal_eq hdisc hplus]
  exact klikaChiReal_le_amplificationEnvelope hdisc hgu (P.klikaPeakTimeReal_pos hdisc hplus).le

/-- **Pointwise Klika upper bound**:
whenever `0 < modeDiscriminant`, `g_u ≠ 0`, and `t ≥ 0`,
`ρ_k(t) ≤ exp (t Re(λ₊(k²))) + χ(t)`. -/
theorem amplificationEnvelope_le_exp_add_klikaChiReal {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hdisc : 0 < P.modeDiscriminant u₀ v₀ k2) (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0)
    (ht : 0 ≤ t) :
    P.amplificationEnvelope u₀ v₀ k2 t ≤
      Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re) + P.klikaChiReal u₀ v₀ k2 t := by
  set a := Real.exp (t * (P.eigenvaluePlus u₀ v₀ k2).re)
  set b := Real.exp (t * (P.eigenvalueMinus u₀ v₀ k2).re)
  set m := (P.modeJacobian u₀ v₀ k2 0 1 - P.modeJacobian u₀ v₀ k2 1 0) * (a - b) /
    ((P.eigenvaluePlus u₀ v₀ k2).re - (P.eigenvalueMinus u₀ v₀ k2).re)
  have hamp := P.amplificationEnvelope_eq_l2_opNorm_exp_schur hdisc hgu (t := t)
  have htri : ‖Matrix.upperTriangularFinTwo a m b‖ ≤ max a b + |m| := by
    have hle := Matrix.l2_opNorm_upperTriangularFinTwo_le (a : ℂ) (m : ℂ) (b : ℂ)
    have hc : (Matrix.upperTriangularFinTwo a m b).toComplex =
        Matrix.upperTriangularFinTwo (a : ℂ) (m : ℂ) (b : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [← Matrix.l2_opNorm_toComplex, hc]
    have ha_n : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb_n : ‖(b : ℂ)‖ = b := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hm_n : ‖(m : ℂ)‖ = |m| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rwa [ha_n, hb_n, hm_n] at hle
  have hba : b ≤ a := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (P.eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos hdisc).le ht)
  have hm_le : |m| ≤ P.klikaChiReal u₀ v₀ k2 t := by
    have hnn : 0 ≤ P.klikaChiReal u₀ v₀ k2 t := klikaChiReal_nonneg hdisc.le ht
    have hsq := P.klikaChiReal_sq_add_offdiag hdisc hgu t
    have hmsq : |m| ^ 2 ≤ P.klikaChiReal u₀ v₀ k2 t ^ 2 := by
      rw [hsq, sq_abs]; nlinarith [sq_nonneg (a - b)]
    exact (sq_le_sq₀ (abs_nonneg m) hnn).mp hmsq
  rw [hamp]
  calc ‖Matrix.upperTriangularFinTwo a m b‖
    _ ≤ max a b + |m| := htri
    _ = a + |m| := by rw [max_eq_left hba]
    _ ≤ a + P.klikaChiReal u₀ v₀ k2 t := add_le_add le_rfl hm_le

end SchurBridge

/-! ### 4. High-Wavenumber Asymptote of `χ^*` (`line 663, 718`) -/

section HighWavenumberAsymptote

private lemma tendsto_log_one_add_div_nhdsGT :
    Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) + y) 1 0 := (hasDerivAt_id 0).const_add 1
    have h2 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    simpa using (h1.log h2)
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy)
  refine hs.congr fun y ↦ ?_
  simp [slope_def_field]

/-- **High-wavenumber asymptote of `χ^*`**: under equal diffusion
`D_u = D_v > 0` with `g_u > 0` and positive chemotactic drift `β ℓ(u₀) > 0`,
`klikaChiStarReal k² → e⁻¹ (β ℓ(u₀) / D_u)` as `k² → +∞`. -/
theorem tendsto_klikaChiStarReal_atTop_of_du_eq_dv {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hdiff_eq : P.Du = P.Dv)
    (hgu : 0 < P.reactJacobian u₀ v₀ 1 0) (hchemo : 0 < P.beta * P.ell u₀) :
    Tendsto (fun k2 : ℝ ↦ P.klikaChiStarReal u₀ v₀ k2) atTop
      (𝓝 (Real.exp (-1) * (P.beta * P.ell u₀ / P.Du))) := by
  obtain ⟨hDu, _⟩ := (hasPosDiff_iff).mp hdiff
  set c := P.reactJacobian u₀ v₀ 1 0
  set fv := P.reactJacobian u₀ v₀ 0 1
  set ud := P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1
  set T₀ := P.reactJacobian u₀ v₀ 0 0 + P.reactJacobian u₀ v₀ 1 1
  set βl := P.beta * P.ell u₀
  have hcβ : 0 < 4 * c * βl := by positivity
  have hdisc_atTop : Tendsto (fun k2 : ℝ ↦ P.modeDiscriminant u₀ v₀ k2) atTop atTop := by
    have heq : (fun k2 : ℝ ↦ P.modeDiscriminant u₀ v₀ k2) =
        fun k2 ↦ (4 * c * βl) * k2 + (ud ^ 2 + 4 * c * fv) := by
      ext k2; rw [modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
      dsimp only [ud, c, fv, βl]; ring
    rw [heq]
    exact (tendsto_id.const_mul_atTop hcβ).atTop_add tendsto_const_nhds
  have hev_disc : ∀ᶠ k2 : ℝ in atTop, 0 < P.modeDiscriminant u₀ v₀ k2 :=
    hdisc_atTop.eventually_gt_atTop 0
  have hsqrt_div : Tendsto (fun k2 : ℝ ↦ Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2)
      atTop (𝓝 0) := by
    have hev : (fun k2 : ℝ ↦ Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2) =ᶠ[atTop]
        fun k2 ↦ Real.sqrt ((4 * c * βl) / k2 + (ud ^ 2 + 4 * c * fv) / k2 ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_disc] with k2 hk2 hdk
      conv_lhs => rhs; rw [← Real.sqrt_sq hk2.le]
      rw [← Real.sqrt_div hdk.le, modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
      congr 1
      dsimp only [ud, c, fv, βl]
      field_simp [hk2.ne']
      ring
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun k2 : ℝ ↦ (4 * c * βl) / k2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun k2 : ℝ ↦ (ud ^ 2 + 4 * c * fv) / k2 ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have h3 : Tendsto (fun k2 : ℝ ↦ (4 * c * βl) / k2 + (ud ^ 2 + 4 * c * fv) / k2 ^ 2)
        atTop (𝓝 0) := by simpa using h1.add h2
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h3
  have htr_div : Tendsto (fun k2 : ℝ ↦ (P.modeJacobian u₀ v₀ k2).trace / k2)
      atTop (𝓝 (-2 * P.Du)) := by
    have hev : (fun k2 : ℝ ↦ (P.modeJacobian u₀ v₀ k2).trace / k2) =ᶠ[atTop]
        fun k2 ↦ T₀ / k2 - 2 * P.Du := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k2 hk2
      rw [modeJacobian_trace, ← hdiff_eq]
      dsimp only [T₀]
      field_simp [hk2.ne']
      ring
    refine Tendsto.congr' hev.symm ?_
    have hq : Tendsto (fun k2 : ℝ ↦ T₀ / k2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hq.sub_const (2 * P.Du)
  have hmlp_div : Tendsto (fun k2 : ℝ ↦ -(P.eigenvaluePlus u₀ v₀ k2).re / k2)
      atTop (𝓝 P.Du) := by
    have hev : (fun k2 : ℝ ↦ -(P.eigenvaluePlus u₀ v₀ k2).re / k2) =ᶠ[atTop]
        fun k2 ↦ -((P.modeJacobian u₀ v₀ k2).trace / k2 +
          Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2) / 2 := by
      filter_upwards [hev_disc] with k2 hdk
      rw [eigenvaluePlus_re_of_disc_nonneg hdk.le]
      ring
    refine Tendsto.congr' hev.symm ?_
    simpa [show -((-2 * P.Du + 0) / 2) = P.Du by ring] using
      ((htr_div.add hsqrt_div).neg).div_const 2
  have hmlm_div : Tendsto (fun k2 : ℝ ↦ -(P.eigenvalueMinus u₀ v₀ k2).re / k2)
      atTop (𝓝 P.Du) := by
    have hev : (fun k2 : ℝ ↦ -(P.eigenvalueMinus u₀ v₀ k2).re / k2) =ᶠ[atTop]
        fun k2 ↦ -((P.modeJacobian u₀ v₀ k2).trace / k2 -
          Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2) / 2 := by
      filter_upwards [hev_disc] with k2 hdk
      rw [eigenvalueMinus_re_of_disc_nonneg hdk.le]
      ring
    refine Tendsto.congr' hev.symm ?_
    simpa [show -((-2 * P.Du - 0) / 2) = P.Du by ring] using
      ((htr_div.sub hsqrt_div).neg).div_const 2
  have hev_mlp : ∀ᶠ k2 : ℝ in atTop, 0 < -(P.eigenvaluePlus u₀ v₀ k2).re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
        hmlp_div.eventually (Ioi_mem_nhds (by linarith : P.Du / 2 < P.Du))] with k2 hk2 hm
    have hm0 : 0 < -(P.eigenvaluePlus u₀ v₀ k2).re / k2 := (half_pos hDu).trans hm
    have := mul_pos hm0 hk2
    rwa [div_mul_cancel₀ _ hk2.ne'] at this
  have hev_mlm : ∀ᶠ k2 : ℝ in atTop, 0 < -(P.eigenvalueMinus u₀ v₀ k2).re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
        hmlm_div.eventually (Ioi_mem_nhds (by linarith : P.Du / 2 < P.Du))] with k2 hk2 hm
    have hm0 : 0 < -(P.eigenvalueMinus u₀ v₀ k2).re / k2 := (half_pos hDu).trans hm
    have := mul_pos hm0 hk2
    rwa [div_mul_cancel₀ _ hk2.ne'] at this
  set y : ℝ → ℝ := fun k2 ↦ P.eigGap u₀ v₀ k2 / -(P.eigenvaluePlus u₀ v₀ k2).re
  have hy_lim : Tendsto y atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hev : y =ᶠ[atTop] fun k2 ↦ (Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2) /
          (-(P.eigenvaluePlus u₀ v₀ k2).re / k2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hev_disc] with k2 hk2 hdk
        dsimp only [y]
        rw [eigGap_eq_sqrt_of_disc_nonneg hdk.le]
        field_simp [hk2.ne']
      refine Tendsto.congr' hev.symm ?_
      have hd : Tendsto (fun k2 : ℝ ↦ (Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / k2) /
          (-(P.eigenvaluePlus u₀ v₀ k2).re / k2)) atTop (𝓝 (0 / P.Du)) :=
        hsqrt_div.div hmlp_div hDu.ne'
      simpa [zero_div] using hd
    · filter_upwards [hev_disc, hev_mlp] with k2 hdk hlp
      dsimp only [y]
      rw [eigGap_eq_sqrt_of_disc_nonneg hdk.le]
      exact div_pos (Real.sqrt_pos.mpr hdk) hlp
  have hpow_lim : Tendsto (fun k2 : ℝ ↦
      ((P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re) ^
        ((P.eigenvaluePlus u₀ v₀ k2).re / P.eigGap u₀ v₀ k2))
      atTop (𝓝 (Real.exp (-1))) := by
    have hcomp : Tendsto (fun k2 : ℝ ↦ Real.exp (-(Real.log (1 + y k2) / y k2)))
        atTop (𝓝 (Real.exp (-1))) :=
      ((Real.continuous_exp.tendsto (-1)).comp tendsto_log_one_add_div_nhdsGT.neg).comp hy_lim
    refine hcomp.congr' ?_
    filter_upwards [hev_disc, hev_mlp] with k2 hdk hlp
    have hgap_pos : 0 < P.eigGap u₀ v₀ k2 := by
      rw [eigGap_eq_sqrt_of_disc_nonneg hdk.le]; exact Real.sqrt_pos.mpr hdk
    have hlp_ne : (P.eigenvaluePlus u₀ v₀ k2).re ≠ 0 := by linarith
    have hy_pos : 0 < y k2 := div_pos hgap_pos hlp
    have hr_eq : 1 + y k2 = (P.eigenvalueMinus u₀ v₀ k2).re / (P.eigenvaluePlus u₀ v₀ k2).re := by
      dsimp only [y]
      rw [eigGap_eq_sub_re]
      field_simp [hlp_ne]
      ring
    have hexp_eq : -(y k2)⁻¹ = (P.eigenvaluePlus u₀ v₀ k2).re / P.eigGap u₀ v₀ k2 := by
      dsimp only [y]; rw [inv_div]; ring
    rw [← hr_eq, Real.rpow_def_of_pos (by linarith only [hy_pos] : 0 < 1 + y k2), ← hexp_eq]
    congr 1
    ring
  have hden_lim : Tendsto (fun k2 : ℝ ↦
      (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
        (1 - (P.eigenvaluePlus u₀ v₀ k2).re / (P.eigenvalueMinus u₀ v₀ k2).re))
      atTop (𝓝 (βl / P.Du)) := by
    have hnum : Tendsto (fun k2 : ℝ ↦
        Real.sqrt (ud ^ 2 + (c + fv + k2 * βl) ^ 2) / k2) atTop (𝓝 βl) := by
      have hev : (fun k2 : ℝ ↦ Real.sqrt (ud ^ 2 + (c + fv + k2 * βl) ^ 2) / k2) =ᶠ[atTop]
          fun k2 ↦ Real.sqrt (ud ^ 2 / k2 ^ 2 + ((c + fv) / k2 + βl) ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with k2 hk2
        conv_lhs => rhs; rw [← Real.sqrt_sq hk2.le]
        rw [← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [hk2.ne']
      refine Tendsto.congr' hev.symm ?_
      have h1 : Tendsto (fun k2 : ℝ ↦ ud ^ 2 / k2 ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      have h2 : Tendsto (fun k2 : ℝ ↦ ((c + fv) / k2 + βl) ^ 2) atTop (𝓝 (βl ^ 2)) := by
        have hlin : Tendsto (fun k2 : ℝ ↦ (c + fv) / k2 + βl) atTop (𝓝 βl) := by
          have hd : Tendsto (fun k2 : ℝ ↦ (c + fv) / k2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using hd.add_const βl
        exact hlin.pow 2
      have hsum : Tendsto (fun k2 : ℝ ↦ ud ^ 2 / k2 ^ 2 + ((c + fv) / k2 + βl) ^ 2)
          atTop (𝓝 (βl ^ 2)) := by simpa using h1.add h2
      simpa [Function.comp_def, Real.sqrt_sq hchemo.le] using
        (Real.continuous_sqrt.tendsto (βl ^ 2)).comp hsum
    have hq : Tendsto (fun k2 : ℝ ↦ (Real.sqrt (ud ^ 2 + (c + fv + k2 * βl) ^ 2) / k2) /
        (-(P.eigenvalueMinus u₀ v₀ k2).re / k2)) atTop (𝓝 (βl / P.Du)) :=
      hnum.div hmlm_div hDu.ne'
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_disc, hev_mlm] with k2 hk2 hdk hlm
    have hlm_ne : (P.eigenvalueMinus u₀ v₀ k2).re ≠ 0 := by linarith
    have hgap : P.eigGap u₀ v₀ k2 = Real.sqrt (P.modeDiscriminant u₀ v₀ k2) :=
      eigGap_eq_sqrt_of_disc_nonneg hdk.le
    have hfac : 1 - (P.eigenvaluePlus u₀ v₀ k2).re / (P.eigenvalueMinus u₀ v₀ k2).re =
        Real.sqrt (P.modeDiscriminant u₀ v₀ k2) / -(P.eigenvalueMinus u₀ v₀ k2).re := by
      rw [← hgap, eigGap_eq_sub_re]
      field_simp [hlm_ne]
      ring
    have hδ : (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ =
        Real.sqrt (ud ^ 2 + (c + fv + k2 * βl) ^ 2) / Real.sqrt (P.modeDiscriminant u₀ v₀ k2) := by
      rw [P.eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg hdk.le hgu.ne',
        nonNormalityFormula_def, abs_of_pos hdk, hdiff_eq,
        Real.sqrt_div hdk.le, inv_div]
      congr 2
      dsimp only [ud, c, fv, βl]
      ring
    have hs_pos : 0 < Real.sqrt (P.modeDiscriminant u₀ v₀ k2) := Real.sqrt_pos.mpr hdk
    rw [hδ, hfac]
    field_simp [hk2.ne', hlm_ne, hs_pos.ne']
  have hprod := hpow_lim.mul hden_lim
  refine hprod.congr' ?_
  filter_upwards with k2
  rw [klikaChiStarReal_def]
  ring

end HighWavenumberAsymptote

/-! ### 5. Complex-Eigenvalue Oscillatory Klika Envelope (`line 526–533`) -/

section KlikaComplex

/-- Klika oscillatory amplitude envelope
`\overline{χ}(t) = 2 δ⁻¹ e^{Re λ t} |sin (Im λ t)|`. -/
def klikaChiBarComplex (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) : ℝ :=
  2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) *
    |Real.sin ((P.eigenvaluePlus u₀ v₀ k2).im * t)|

theorem klikaChiBarComplex_def (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) :
    P.klikaChiBarComplex u₀ v₀ k2 t =
      2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) *
        |Real.sin ((P.eigenvaluePlus u₀ v₀ k2).im * t)| := by rfl

@[simp]
theorem klikaChiBarComplex_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.klikaChiBarComplex u₀ v₀ k2 0 = 0 := by
  simp [klikaChiBarComplex_def]

/-- Klika complex-eigenvalue peak time `t^* = (Im λ)⁻¹ arctan (-Im λ / Re λ)`. -/
def klikaPeakTimeComplex (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  ((P.eigenvaluePlus u₀ v₀ k2).im)⁻¹ *
    Real.arctan (-((P.eigenvaluePlus u₀ v₀ k2).im) / (P.eigenvaluePlus u₀ v₀ k2).re)

theorem klikaPeakTimeComplex_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.klikaPeakTimeComplex u₀ v₀ k2 =
      ((P.eigenvaluePlus u₀ v₀ k2).im)⁻¹ *
        Real.arctan (-((P.eigenvaluePlus u₀ v₀ k2).im) / (P.eigenvaluePlus u₀ v₀ k2).re) := by rfl

/-- Exact complex difference norm identity when `modeDiscriminant < 0`:
`‖δ⁻¹ (e^{t λ₊} - e^{t λ₋})‖ = \overline{χ}(t)`. -/
theorem norm_exp_sub_conj_div_eq_klikaChiBarComplex {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : P.modeDiscriminant u₀ v₀ k2 < 0) (t : ℝ) :
    ‖((P.eigvecOrthogonality u₀ v₀ k2 : ℝ) : ℂ)⁻¹ *
        (Complex.exp ((t : ℂ) * P.eigenvaluePlus u₀ v₀ k2) -
          Complex.exp ((t : ℂ) * P.eigenvalueMinus u₀ v₀ k2))‖ =
      P.klikaChiBarComplex u₀ v₀ k2 t := by
  have hm : P.eigenvalueMinus u₀ v₀ k2 = starRingEnd ℂ (P.eigenvaluePlus u₀ v₀ k2) :=
    P.eigenvalueMinus_eq_star_of_disc_nonpos hdisc.le
  set α := (P.eigenvaluePlus u₀ v₀ k2).re
  set ω := (P.eigenvaluePlus u₀ v₀ k2).im
  have hlp : (t : ℂ) * P.eigenvaluePlus u₀ v₀ k2 = ((t * α : ℝ) : ℂ) + ((t * ω : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [α, ω]
  have hlm : (t : ℂ) * P.eigenvalueMinus u₀ v₀ k2 =
      ((t * α : ℝ) : ℂ) + ((-(t * ω) : ℝ) : ℂ) * I := by
    rw [hm]; apply Complex.ext <;> simp [α, ω]
  have hdiff : Complex.exp ((t : ℂ) * P.eigenvaluePlus u₀ v₀ k2) -
      Complex.exp ((t : ℂ) * P.eigenvalueMinus u₀ v₀ k2) =
      ((Real.exp (α * t) : ℝ) : ℂ) * ((2 * Real.sin (ω * t) : ℝ) : ℂ) * I := by
    rw [hlp, hlm, Complex.exp_add, Complex.exp_add, Complex.exp_ofReal_mul_I,
      Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    apply Complex.ext <;>
      simp [mul_comm α t, mul_comm ω t, Real.cos_neg, Real.sin_neg] <;> ring
  rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_inv,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (P.eigvecOrthogonality_nonneg u₀ v₀ k2),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num, klikaChiBarComplex_def]
  change (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * (Real.exp (α * t) * (2 * |Real.sin (ω * t)|)) = _
  ring

theorem klikaPeakTimeComplex_pos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hre : (P.eigenvaluePlus u₀ v₀ k2).re < 0)
    (him : 0 < (P.eigenvaluePlus u₀ v₀ k2).im) :
    0 < P.klikaPeakTimeComplex u₀ v₀ k2 := by
  have hr : 0 < -((P.eigenvaluePlus u₀ v₀ k2).im) / (P.eigenvaluePlus u₀ v₀ k2).re := by
    rw [neg_div, neg_pos]
    exact div_neg_of_pos_of_neg him hre
  rw [klikaPeakTimeComplex_def]
  exact mul_pos (inv_pos.mpr him) (Real.arctan_pos.mpr hr)

/-- Global envelope optimality in the oscillatory regime: when
`Re(λ₊) < 0` and `0 < Im(λ₊)`, `\overline{χ}(t) ≤ \overline{χ}(t^*)` for all `t ≥ 0`. -/
theorem klikaChiBarComplex_le_peakTimeComplex {P : ChemotaxisPDE} {u₀ v₀ k2 t : ℝ}
    (hre : (P.eigenvaluePlus u₀ v₀ k2).re < 0)
    (him : 0 < (P.eigenvaluePlus u₀ v₀ k2).im) (ht : 0 ≤ t) :
    P.klikaChiBarComplex u₀ v₀ k2 t ≤
      P.klikaChiBarComplex u₀ v₀ k2 (P.klikaPeakTimeComplex u₀ v₀ k2) := by
  set α := (P.eigenvaluePlus u₀ v₀ k2).re
  set ω := (P.eigenvaluePlus u₀ v₀ k2).im
  set c := α / ω
  set θ := Real.arctan (-ω / α)
  have hc : c < 0 := div_neg_of_neg_of_pos hre him
  have hθ_pos : 0 < θ :=
    Real.arctan_pos.mpr (by rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg him hre)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ_pi : θ ≤ Real.pi := hθ_lt.le.trans (by linarith [Real.pi_pos])
  let f : ℝ → ℝ := fun u ↦ Real.exp (c * u) * Real.sin u
  have hf_deriv : ∀ u : ℝ,
      HasDerivAt f (Real.exp (c * u) * (c * Real.sin u + Real.cos u)) u := fun u ↦ by
    have h1 := ((hasDerivAt_id u).const_mul c).exp
    have h2 := Real.hasDerivAt_sin u
    exact (h1.mul h2).congr_deriv (by dsimp only [id]; ring)
  have hf_inc : MonotoneOn f (Set.Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hf_deriv u).deriv]
    have hu_lt : u < Real.pi / 2 := hu.2.trans hθ_lt
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu_lt⟩
    have htan : Real.tan u ≤ -ω / α := by
      rw [← Real.tan_arctan (-ω / α)]
      exact (Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos, hu.1], hu_lt⟩ ⟨by linarith [Real.pi_pos], hθ_lt⟩ hu.2.le)
    have hcos_eq : c * Real.sin u + Real.cos u = Real.cos u * (1 + c * Real.tan u) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos.ne']
      ring
    have h1ct : 0 ≤ 1 + c * Real.tan u := by
      have hm := mul_le_mul_of_nonpos_left htan hc.le
      have hc_id : c * (-ω / α) = -1 := by dsimp only [c]; field_simp [him.ne', hre.ne]
      linarith
    rw [hcos_eq]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hcos.le h1ct)
  have hf_dec : AntitoneOn f (Set.Icc θ Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc θ Real.pi)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hf_deriv u).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    by_cases hu_half : u < Real.pi / 2
    · have hu_gt : -(Real.pi / 2) < u := by linarith [Real.pi_pos, hθ_pos, hu.1]
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu_gt, hu_half⟩
      have htan : -ω / α ≤ Real.tan u := by
        rw [← Real.tan_arctan (-ω / α)]
        exact (Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], hθ_lt⟩ ⟨hu_gt, hu_half⟩ hu.1.le)
      have hcos_eq : c * Real.sin u + Real.cos u = Real.cos u * (1 + c * Real.tan u) := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos.ne']
        ring
      have h1ct : 1 + c * Real.tan u ≤ 0 := by
        have hm := mul_le_mul_of_nonpos_left htan hc.le
        have hc_id : c * (-ω / α) = -1 := by dsimp only [c]; field_simp [him.ne', hre.ne]
        linarith
      rw [hcos_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hcos.le h1ct
    · have hcos : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hu_half)
        (hu.2.le.trans (by linarith [Real.pi_pos]))
      have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (hθ_pos.le.trans hu.1.le)
        hu.2.le
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hc.le hsin) hcos
  have hf_bound_Icc : ∀ v : ℝ, 0 ≤ v → v ≤ Real.pi → f v ≤ f θ := fun v hv0 hvpi ↦ by
    rcases le_total v θ with hv_le | θ_le
    · exact hf_inc ⟨hv0, hv_le⟩ ⟨hθ_pos.le, le_rfl⟩ hv_le
    · exact hf_dec ⟨le_rfl, hθ_pi⟩ ⟨θ_le, hvpi⟩ θ_le
  set u := ω * t
  have hu_nn : 0 ≤ u := mul_nonneg him.le ht
  set n : ℤ := Int.floor (u / Real.pi)
  have hn_nn : 0 ≤ n := Int.floor_nonneg.mpr (div_nonneg hu_nn Real.pi_pos.le)
  set v : ℝ := u - (n : ℝ) * Real.pi
  have hv0 : 0 ≤ v := by
    have hfl : (n : ℝ) ≤ u / Real.pi := Int.floor_le _
    have hm := (le_div_iff₀ Real.pi_pos).mp hfl
    linarith
  have hvpi : v ≤ Real.pi := by
    have hlt := Int.lt_floor_add_one (u / Real.pi)
    have hm := (div_lt_iff₀ Real.pi_pos).mp hlt
    linarith
  have hsin_eq : |Real.sin u| = Real.sin v := by
    have hper : Real.sin u = (-1) ^ n.natAbs * Real.sin v := by
      have hu_eq : u = v + (n.natAbs : ℝ) * Real.pi := by
        have hnat : (n.natAbs : ℝ) = (n : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn_nn]
        rw [hnat]
        ring
      rw [hu_eq, Real.sin_add_nat_mul_pi]
    rw [hper, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi)]
  have hexp_le : Real.exp (c * u) ≤ Real.exp (c * v) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hc.le)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nn
    nlinarith [Real.pi_pos]
  have hmain : Real.exp (c * u) * |Real.sin u| ≤ Real.exp (c * θ) * |Real.sin θ| := by
    rw [hsin_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ_pi)]
    calc Real.exp (c * u) * Real.sin v
      _ ≤ Real.exp (c * v) * Real.sin v :=
          mul_le_mul_of_nonneg_right hexp_le (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvpi)
      _ ≤ Real.exp (c * θ) * Real.sin θ := hf_bound_Icc v hv0 hvpi
  have hprod_nn : 0 ≤ 2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.mpr (P.eigvecOrthogonality_nonneg u₀ v₀ k2))
  have hm := mul_le_mul_of_nonneg_left hmain hprod_nn
  have heq_t : c * u = α * t := by dsimp only [c, u]; field_simp [him.ne']
  have heq_ts1 : c * θ = α * P.klikaPeakTimeComplex u₀ v₀ k2 := by
    rw [klikaPeakTimeComplex_def]
    dsimp only [c, θ, α, ω]
    field_simp [him.ne']
  have heq_ts2 : θ = ω * P.klikaPeakTimeComplex u₀ v₀ k2 := by
    rw [klikaPeakTimeComplex_def]
    exact (mul_inv_cancel_left₀ him.ne' θ).symm
  rw [klikaChiBarComplex_def, klikaChiBarComplex_def]
  change 2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp (α * t) * |Real.sin (ω * t)| ≤
    2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp (α * P.klikaPeakTimeComplex u₀ v₀ k2) *
      |Real.sin (ω * P.klikaPeakTimeComplex u₀ v₀ k2)|
  linarith [show 2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * (Real.exp (c * u) * |Real.sin u|) =
      2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp (α * t) * |Real.sin (ω * t)| by
      rw [heq_t]; dsimp only [u]; ring,
    show 2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * (Real.exp (c * θ) * |Real.sin θ|) =
      2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * Real.exp (α * P.klikaPeakTimeComplex u₀ v₀ k2) *
        |Real.sin (ω * P.klikaPeakTimeComplex u₀ v₀ k2)| by
      rw [heq_ts1, ← heq_ts2]; ring]

end KlikaComplex

end ChemotaxisPDE

end Papers.arxiv_2501_08757

end
