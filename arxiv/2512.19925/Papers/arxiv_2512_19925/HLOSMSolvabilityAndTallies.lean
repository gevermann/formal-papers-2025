module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_19925.DiscretizationHLOSM
public import Papers.arxiv_2512_19925.WeightWindows

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur-Complement Solvability, Tallies, and Update Schedules for the HLOSM System

Formalization of the tridiagonal Schur-complement solvability and positivity theory, space-time
Monte Carlo tallies (`\eqref{phi-mc}`, `\eqref{ct-mc}`, `fig:tally_locations`), edge-current
linear interpolation, and weight-window update schedules (`\eqref{Hpn}`) from Section 3 of Shaw
and Anistratov (`arXiv:2512.19925v2`).

## Main declarations

* `hlosmEdgeDiagCoeff`, `hlosmHalfDiffCoeff`, `hlosmEdgeShift`, `hlosmPhi0`, `hlosmPhiLast`,
  `hlosmReducedMatrix`, `hlosmReducedRhs`: Schur-complement elimination of cell-edge currents
  `J_i^n` and boundary scalar fluxes `\phi_0^n, \phi_{I+1}^n` into a symmetric tridiagonal linear
  system on interior cell scalar fluxes `(\phi_1^n, \dots, \phi_I^n)`.
* `hlosmReducedMatrix_isSymm`, `hlosmReducedMatrix_isTridiagonal`, `hlosmReducedMatrix_isZMatrix`,
  `hlosmReducedMatrix_isStrictlyRowDiagDominant`, `hlosmReducedMatrix_posDef`,
  `hlosmReducedMatrix_isNonsingularMMatrix`, `hlosmReducedMatrix_isMMatrix`,
  `hlosmReducedMatrix_isBlockIrreducible`, `hlosmReducedMatrix_inv_nonneg`,
  `hlosmReducedMatrix_inv_pos`, `hlosmReducedMatrix_nonneg_of_mulVec_nonneg`,
  `hlosmReducedMatrix_pos_of_mulVec_pos`: symmetric positive-definiteness, strict diagonal
  dominance, block irreducibility, and $M$-matrix inverse-positivity.
* `isDiscreteHLOSMSol_iff_reducedSystem`, `hlosm_unique_solution`,
  `semiImplicitHLOSM_unique_solution`, `hlosm_wwCenter_valid`, `semiImplicitHLOSM_wwCenter_valid`,
  `hlosm_two_cell_witness`, `hlosm_two_cell_cn_witness`: unique solvability of the fully implicit
  and semi-implicit HLOSM systems, strict flux positivity, valid weight-window centers, and
  2-cell Backward-Euler and Crank–Nicolson non-vacuity witnesses.
* `trackLengthTally`, `censusCrossingTally`, `edgeCrossingTally`, `edgeCurrentInterp`,
  `wwUpdateHistories`, `uniformUpdateFrac`: space-time Monte Carlo tallies, spatial edge
  interpolation, and weight-window update schedules.

## Source correspondence

* Section 3 (`\label{sec:hybrid-ww-method}`, lines 302–370): `\eqref{phi-mc}`, `\eqref{ct-mc}`,
  `fig:tally_locations`, edge-current linear interpolation, and solvability of `\eqref{losm-disc}`
  for defining weight-window centers `\eqref{ww-center}`.
* Section 3 (`\label{sec:hybrid-ww-method}`, lines 373–402): unique solvability of the
  semi-implicit HLOSM system `\eqref{losm-disc-semi}` and update schedule `\eqref{Hpn}`.

## Formalization Notes

None (uses the repaired discrete HLOSM equations from `DiscretizationHLOSM`).
-/

public section

namespace Papers.arxiv_2512_19925

open MeasureTheory Set Filter
open NumericalAnalysis.FiniteVolume
open scoped Topology Interval BigOperators Matrix

/-! ### 1. Schur-Complement Elimination and Tridiagonal SPD / M-Matrix Solvability -/

section DiscreteSolvability

noncomputable section

section Coefficients

variable {I : ℕ} [NeZero I]

/-- Half-cell edge diagonal coefficient `(1/(v Δt) + θ \hat{Σ}_{t,i}^n) Δ\hat{x}_i` multiplying
`J_i^n` in the discrete first-moment equation. -/
def hlosmEdgeDiagCoeff (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  (1 / (P.v * P.dt) + P.θ * halfCellSigmaT P.mesh P.sigmaTCurr i) * P.mesh.halfCellWidth i

theorem hlosmEdgeDiagCoeff_def (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    hlosmEdgeDiagCoeff P i =
      (1 / (P.v * P.dt) + P.θ * halfCellSigmaT P.mesh P.sigmaTCurr i) *
        P.mesh.halfCellWidth i := by rfl

theorem hlosmEdgeDiagCoeff_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (i : Fin (I + 1)) : 0 < hlosmEdgeDiagCoeff P i := by
  rw [DiscreteHLOSMParams.isAdmissible_def] at hP
  obtain ⟨hv, hdt, hθ, hσt, _⟩ := hP
  rw [hlosmEdgeDiagCoeff_def]
  refine mul_pos ?_ (P.mesh.halfCellWidth_pos i)
  have h1 : 0 < 1 / (P.v * P.dt) := div_pos one_pos (mul_pos hv hdt)
  have h2 : 0 ≤ P.θ * halfCellSigmaT P.mesh P.sigmaTCurr i :=
    mul_nonneg hθ.le (halfCellSigmaT_nonneg P.mesh hσt i)
  linarith

/-- Effective half-cell diffusion coefficient `\hat{D}_i = θ / (3 d_e(i))` for eliminating `J_i^n`.
-/
def hlosmHalfDiffCoeff (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  P.θ / (3 * hlosmEdgeDiagCoeff P i)

theorem hlosmHalfDiffCoeff_def (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    hlosmHalfDiffCoeff P i = P.θ / (3 * hlosmEdgeDiagCoeff P i) := by rfl

theorem hlosmHalfDiffCoeff_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (i : Fin (I + 1)) : 0 < hlosmHalfDiffCoeff P i := by
  have hθ := ((DiscreteHLOSMParams.isAdmissible_def P).mp hP).2.2.1
  rw [hlosmHalfDiffCoeff_def]
  exact div_pos hθ (mul_pos (by norm_num) (hlosmEdgeDiagCoeff_pos hP i))

/-- Explicit right-hand side `r_i` of the first-moment equation after moving `J_i^{n-1}` to RHS. -/
def hlosmMomentRhs (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  (1 / (P.v * P.dt)) * P.jPrev i * P.mesh.halfCellWidth i +
    P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) +
    (P.θ - 1) * ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
      halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
      P.fPrev i.succ + P.fPrev i.castSucc)

theorem hlosmMomentRhs_def (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    hlosmMomentRhs P i =
      (1 / (P.v * P.dt)) * P.jPrev i * P.mesh.halfCellWidth i +
        P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) +
        (P.θ - 1) * ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
          halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
          P.fPrev i.succ + P.fPrev i.castSucc) := by rfl

/-- Affine shift `s_i = r_i / d_e(i)` in `J_i^n = -\hat{D}_i(\phi_{i+1}^n - \phi_i^n) + s_i`. -/
def hlosmEdgeShift (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  hlosmMomentRhs P i / hlosmEdgeDiagCoeff P i

theorem hlosmEdgeShift_def (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    hlosmEdgeShift P i = hlosmMomentRhs P i / hlosmEdgeDiagCoeff P i := by rfl

/-- Exact equivalence between the discrete first-moment equation at node `i` and the eliminated
current formula `J_i^n = -\hat{D}_i (\phi_{i+1}^n - \phi_i^n) + s_i`. -/
theorem hlosm_moment_eq_iff_current_eq {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (i : Fin (I + 1)) (φLeft φRight jVal : ℝ) :
    (1 / (P.v * P.dt)) * (jVal - P.jPrev i) * P.mesh.halfCellWidth i +
        P.θ * ((1 / 3) * (φRight - φLeft) +
          halfCellSigmaT P.mesh P.sigmaTCurr i * P.mesh.halfCellWidth i * jVal) =
      P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) + (P.θ - 1) *
        ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
          halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
          P.fPrev i.succ + P.fPrev i.castSucc) ↔
      jVal = -hlosmHalfDiffCoeff P i * (φRight - φLeft) + hlosmEdgeShift P i := by
  have hpos := hlosmEdgeDiagCoeff_pos hP i
  rw [hlosmHalfDiffCoeff_def, hlosmEdgeShift_def]
  change _ ↔ _
  have hdiag : (1 / (P.v * P.dt)) * jVal * P.mesh.halfCellWidth i +
      P.θ * (halfCellSigmaT P.mesh P.sigmaTCurr i * P.mesh.halfCellWidth i * jVal) =
      hlosmEdgeDiagCoeff P i * jVal := by rw [hlosmEdgeDiagCoeff_def]; ring
  constructor <;> intro h
  · have hlin : hlosmEdgeDiagCoeff P i * jVal =
        -(P.θ / 3) * (φRight - φLeft) + hlosmMomentRhs P i := by
      rw [← hdiag, hlosmMomentRhs_def]; linarith
    field_simp [hpos.ne']; linarith
  · have hlin : hlosmEdgeDiagCoeff P i * jVal =
        -(P.θ / 3) * (φRight - φLeft) + hlosmMomentRhs P i := by
      have h' : hlosmEdgeDiagCoeff P i * jVal =
          hlosmEdgeDiagCoeff P i * (-(P.θ / (3 * hlosmEdgeDiagCoeff P i)) * (φRight - φLeft) +
            hlosmMomentRhs P i / hlosmEdgeDiagCoeff P i) := by rw [h]
      rw [h']; field_simp [hpos.ne']
    rw [← hdiag, hlosmMomentRhs_def] at hlin; linarith

/-- Denominator `1 + 2\hat{D}_0` appearing in left boundary flux elimination. -/
def hlosmLeftDenom (P : DiscreteHLOSMParams I) : ℝ := 1 + 2 * hlosmHalfDiffCoeff P 0

theorem hlosmLeftDenom_def (P : DiscreteHLOSMParams I) :
    hlosmLeftDenom P = 1 + 2 * hlosmHalfDiffCoeff P 0 := by rfl

/-- Denominator `1 + 2\hat{D}_I` appearing in right boundary flux elimination. -/
def hlosmRightDenom (P : DiscreteHLOSMParams I) : ℝ :=
  1 + 2 * hlosmHalfDiffCoeff P (Fin.last I)

theorem hlosmRightDenom_def (P : DiscreteHLOSMParams I) :
    hlosmRightDenom P = 1 + 2 * hlosmHalfDiffCoeff P (Fin.last I) := by rfl

theorem hlosmLeftDenom_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    0 < hlosmLeftDenom P := by rw [hlosmLeftDenom_def]; linarith [hlosmHalfDiffCoeff_pos hP 0]

theorem hlosmRightDenom_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    0 < hlosmRightDenom P := by
  rw [hlosmRightDenom_def]; linarith [hlosmHalfDiffCoeff_pos hP (Fin.last I)]

/-- Eliminated left boundary flux `\phi_0^n` expressed linearly in terms of `\phi_1^n`. -/
def hlosmPhi0 (P : DiscreteHLOSMParams I) (u0 : ℝ) : ℝ :=
  (2 * hlosmHalfDiffCoeff P 0 * u0 + 2 * (2 * P.jLCurr + P.pLCurr - hlosmEdgeShift P 0)) /
    hlosmLeftDenom P

theorem hlosmPhi0_def (P : DiscreteHLOSMParams I) (u0 : ℝ) :
    hlosmPhi0 P u0 =
      (2 * hlosmHalfDiffCoeff P 0 * u0 + 2 * (2 * P.jLCurr + P.pLCurr - hlosmEdgeShift P 0)) /
        hlosmLeftDenom P := by rfl

/-- Eliminated right boundary flux `\phi_{I+1}^n` expressed linearly in terms of `\phi_I^n`. -/
def hlosmPhiLast (P : DiscreteHLOSMParams I) (uLast : ℝ) : ℝ :=
  (2 * hlosmHalfDiffCoeff P (Fin.last I) * uLast +
      2 * (hlosmEdgeShift P (Fin.last I) - 2 * P.jRCurr + P.pRCurr)) /
    hlosmRightDenom P

theorem hlosmPhiLast_def (P : DiscreteHLOSMParams I) (uLast : ℝ) :
    hlosmPhiLast P uLast =
      (2 * hlosmHalfDiffCoeff P (Fin.last I) * uLast +
          2 * (hlosmEdgeShift P (Fin.last I) - 2 * P.jRCurr + P.pRCurr)) /
        hlosmRightDenom P := by rfl

/-- Constant offset in eliminated left boundary current `J_0^n`. -/
def hlosmLeftCurrentConst (P : DiscreteHLOSMParams I) : ℝ :=
  (2 * hlosmHalfDiffCoeff P 0 * (2 * P.jLCurr + P.pLCurr) + hlosmEdgeShift P 0) /
    hlosmLeftDenom P

theorem hlosmLeftCurrentConst_def (P : DiscreteHLOSMParams I) :
    hlosmLeftCurrentConst P =
      (2 * hlosmHalfDiffCoeff P 0 * (2 * P.jLCurr + P.pLCurr) + hlosmEdgeShift P 0) /
        hlosmLeftDenom P := by rfl

/-- Constant offset in eliminated right boundary current `J_I^n`. -/
def hlosmRightCurrentConst (P : DiscreteHLOSMParams I) : ℝ :=
  (2 * hlosmHalfDiffCoeff P (Fin.last I) * (2 * P.jRCurr - P.pRCurr) +
      hlosmEdgeShift P (Fin.last I)) /
    hlosmRightDenom P

theorem hlosmRightCurrentConst_def (P : DiscreteHLOSMParams I) :
    hlosmRightCurrentConst P =
      (2 * hlosmHalfDiffCoeff P (Fin.last I) * (2 * P.jRCurr - P.pRCurr) +
          hlosmEdgeShift P (Fin.last I)) /
        hlosmRightDenom P := by rfl

/-- Left Robin boundary diagonal contribution `b_L = \theta \hat{D}_0 / (1 + 2\hat{D}_0) > 0`. -/
def hlosmLeftRobinCoeff (P : DiscreteHLOSMParams I) : ℝ :=
  P.θ * hlosmHalfDiffCoeff P 0 / hlosmLeftDenom P

theorem hlosmLeftRobinCoeff_def (P : DiscreteHLOSMParams I) :
    hlosmLeftRobinCoeff P = P.θ * hlosmHalfDiffCoeff P 0 / hlosmLeftDenom P := by rfl

/-- Right Robin boundary diagonal contribution `b_R = \theta \hat{D}_I / (1 + 2\hat{D}_I) > 0`. -/
def hlosmRightRobinCoeff (P : DiscreteHLOSMParams I) : ℝ :=
  P.θ * hlosmHalfDiffCoeff P (Fin.last I) / hlosmRightDenom P

theorem hlosmRightRobinCoeff_def (P : DiscreteHLOSMParams I) :
    hlosmRightRobinCoeff P =
      P.θ * hlosmHalfDiffCoeff P (Fin.last I) / hlosmRightDenom P := by rfl

theorem hlosmLeftRobinCoeff_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    0 < hlosmLeftRobinCoeff P := by
  have hθ := ((DiscreteHLOSMParams.isAdmissible_def P).mp hP).2.2.1
  rw [hlosmLeftRobinCoeff_def]
  exact div_pos (mul_pos hθ (hlosmHalfDiffCoeff_pos hP 0)) (hlosmLeftDenom_pos hP)

theorem hlosmRightRobinCoeff_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    0 < hlosmRightRobinCoeff P := by
  have hθ := ((DiscreteHLOSMParams.isAdmissible_def P).mp hP).2.2.1
  rw [hlosmRightRobinCoeff_def]
  exact div_pos (mul_pos hθ (hlosmHalfDiffCoeff_pos hP (Fin.last I))) (hlosmRightDenom_pos hP)

/-- Exact equivalence eliminating `(φ₀, J₀)` at the left boundary in terms of cell flux `u₀`. -/
theorem hlosm_left_bc_elim {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (φ0 u0 J0 : ℝ) :
    (J0 = -(1 / 2) * φ0 + 2 * P.jLCurr + P.pLCurr ∧
        J0 = -hlosmHalfDiffCoeff P 0 * (u0 - φ0) + hlosmEdgeShift P 0) ↔
      (φ0 = hlosmPhi0 P u0 ∧
        J0 = -(hlosmHalfDiffCoeff P 0 / hlosmLeftDenom P) * u0 + hlosmLeftCurrentConst P) := by
  have hd : hlosmLeftDenom P ≠ 0 := (hlosmLeftDenom_pos hP).ne'
  rw [hlosmPhi0_def, hlosmLeftCurrentConst_def]
  have hdef := hlosmLeftDenom_def P
  constructor
  · rintro ⟨h1, h2⟩
    have hφ : hlosmLeftDenom P * φ0 =
        2 * hlosmHalfDiffCoeff P 0 * u0 + 2 * (2 * P.jLCurr + P.pLCurr - hlosmEdgeShift P 0) := by
      rw [hdef]; linarith
    have hφ' : φ0 = (2 * hlosmHalfDiffCoeff P 0 * u0 +
        2 * (2 * P.jLCurr + P.pLCurr - hlosmEdgeShift P 0)) / hlosmLeftDenom P := by
      field_simp [hd]; linarith
    refine ⟨hφ', ?_⟩
    rw [h1, hφ']; field_simp [hd]; rw [hdef]; ring
  · rintro ⟨hφ, hJ⟩
    exact ⟨by rw [hφ, hJ]; field_simp [hd]; rw [hdef]; ring,
      by rw [hφ, hJ]; field_simp [hd]; rw [hdef]; ring⟩

/-- Exact equivalence eliminating `(φ_{I+1}, J_I)` at the right boundary in terms of `u_{I-1}`.
-/
theorem hlosm_right_bc_elim {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (φL uLast JI : ℝ) :
    (JI = (1 / 2) * φL + 2 * P.jRCurr - P.pRCurr ∧
        JI = -hlosmHalfDiffCoeff P (Fin.last I) * (φL - uLast) + hlosmEdgeShift P (Fin.last I)) ↔
      (φL = hlosmPhiLast P uLast ∧
        JI = (hlosmHalfDiffCoeff P (Fin.last I) / hlosmRightDenom P) * uLast +
          hlosmRightCurrentConst P) := by
  have hd : hlosmRightDenom P ≠ 0 := (hlosmRightDenom_pos hP).ne'
  rw [hlosmPhiLast_def, hlosmRightCurrentConst_def]
  have hdef := hlosmRightDenom_def P
  constructor
  · rintro ⟨h1, h2⟩
    have hφ : hlosmRightDenom P * φL = 2 * hlosmHalfDiffCoeff P (Fin.last I) * uLast +
        2 * (hlosmEdgeShift P (Fin.last I) - 2 * P.jRCurr + P.pRCurr) := by
      rw [hdef]; linarith
    have hφ' : φL = (2 * hlosmHalfDiffCoeff P (Fin.last I) * uLast +
        2 * (hlosmEdgeShift P (Fin.last I) - 2 * P.jRCurr + P.pRCurr)) / hlosmRightDenom P := by
      field_simp [hd]; linarith
    refine ⟨hφ', ?_⟩
    rw [h1, hφ']; field_simp [hd]; rw [hdef]; ring
  · rintro ⟨hφ, hJ⟩
    exact ⟨by rw [hφ, hJ]; field_simp [hd]; rw [hdef]; ring,
      by rw [hφ, hJ]; field_simp [hd]; rw [hdef]; ring⟩

/-- Cell diagonal reaction coefficient `(1/(v Δt) + θ(Σ_t - Σ_s - ν_f Σ_f)) Δx_k > 0`. -/
def hlosmDiagReaction (P : DiscreteHLOSMParams I) (k : Fin I) : ℝ :=
  (1 / (P.v * P.dt) +
    P.θ * (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k)) * P.mesh.cellWidth k

theorem hlosmDiagReaction_def (P : DiscreteHLOSMParams I) (k : Fin I) :
    hlosmDiagReaction P k =
      (1 / (P.v * P.dt) +
        P.θ * (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k)) *
          P.mesh.cellWidth k := by rfl

theorem hlosmDiagReaction_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) (k : Fin I) :
    0 < hlosmDiagReaction P k := by
  have hk := ((DiscreteHLOSMParams.isAdmissible_def P).mp hP).2.2.2.2 k
  rw [hlosmDiagReaction_def]
  exact mul_pos hk (P.mesh.cellWidth_pos k)

/-- Edge coupling coefficient `a_i = θ \hat{D}_i > 0` for `i : Fin (I + 1)`. -/
def hlosmEdgeCoupling (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  P.θ * hlosmHalfDiffCoeff P i

theorem hlosmEdgeCoupling_def (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    hlosmEdgeCoupling P i = P.θ * hlosmHalfDiffCoeff P i := by rfl

theorem hlosmEdgeCoupling_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (i : Fin (I + 1)) : 0 < hlosmEdgeCoupling P i := by
  have hθ := ((DiscreteHLOSMParams.isAdmissible_def P).mp hP).2.2.1
  rw [hlosmEdgeCoupling_def]
  exact mul_pos hθ (hlosmHalfDiffCoeff_pos hP i)

/-- Cell balance right-hand side prior to eliminating edge currents. -/
def hlosmBalanceRhs (P : DiscreteHLOSMParams I) (k : Fin I) : ℝ :=
  (1 / (P.v * P.dt)) * P.phiPrev (cellExtIdx k) * P.mesh.cellWidth k + P.θ * P.qCurr k +
    (P.θ - 1) * ((P.jPrev k.succ - P.jPrev k.castSucc) +
      (P.sigmaTPrev k - P.sigmaSPrev k - P.nuFPrev k * P.sigmaFPrev k) * P.mesh.cellWidth k *
        P.phiPrev (cellExtIdx k) - P.qPrev k)

theorem hlosmBalanceRhs_def (P : DiscreteHLOSMParams I) (k : Fin I) :
    hlosmBalanceRhs P k =
      (1 / (P.v * P.dt)) * P.phiPrev (cellExtIdx k) * P.mesh.cellWidth k + P.θ * P.qCurr k +
        (P.θ - 1) * ((P.jPrev k.succ - P.jPrev k.castSucc) +
          (P.sigmaTPrev k - P.sigmaSPrev k - P.nuFPrev k * P.sigmaFPrev k) * P.mesh.cellWidth k *
            P.phiPrev (cellExtIdx k) - P.qPrev k) := by rfl

/-- Symmetric tridiagonal Schur-complement matrix `A` on cell-average scalar fluxes
`u = (\phi_1^n, \dots, \phi_I^n) \in ℝ^I`. -/
def hlosmReducedMatrix (P : DiscreteHLOSMParams I) : Matrix (Fin I) (Fin I) ℝ := fun k j ↦
  (if k = j then hlosmDiagReaction P k +
      (if k.1 = 0 then hlosmLeftRobinCoeff P else hlosmEdgeCoupling P k.castSucc) +
      (if k.1 + 1 = I then hlosmRightRobinCoeff P else hlosmEdgeCoupling P k.succ) else 0) -
    (if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0) -
    (if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0)

theorem hlosmReducedMatrix_def (P : DiscreteHLOSMParams I) :
    hlosmReducedMatrix P = fun k j ↦
      (if k = j then hlosmDiagReaction P k +
          (if k.1 = 0 then hlosmLeftRobinCoeff P else hlosmEdgeCoupling P k.castSucc) +
          (if k.1 + 1 = I then hlosmRightRobinCoeff P else hlosmEdgeCoupling P k.succ) else 0) -
        (if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0) -
        (if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0) := by rfl

theorem hlosmReducedMatrix_apply (P : DiscreteHLOSMParams I) (k j : Fin I) :
    hlosmReducedMatrix P k j =
      (if k = j then hlosmDiagReaction P k +
          (if k.1 = 0 then hlosmLeftRobinCoeff P else hlosmEdgeCoupling P k.castSucc) +
          (if k.1 + 1 = I then hlosmRightRobinCoeff P else hlosmEdgeCoupling P k.succ) else 0) -
        (if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0) -
        (if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0) := by rfl

/-- Reduced right-hand side vector `b \in ℝ^I` for `hlosmReducedMatrix P *ᵥ u = b`. -/
def hlosmReducedRhs (P : DiscreteHLOSMParams I) (k : Fin I) : ℝ :=
  hlosmBalanceRhs P k +
    P.θ * (if k.1 = 0 then hlosmLeftCurrentConst P else hlosmEdgeShift P k.castSucc) -
    P.θ * (if k.1 + 1 = I then hlosmRightCurrentConst P else hlosmEdgeShift P k.succ)

theorem hlosmReducedRhs_def (P : DiscreteHLOSMParams I) (k : Fin I) :
    hlosmReducedRhs P k =
      hlosmBalanceRhs P k +
        P.θ * (if k.1 = 0 then hlosmLeftCurrentConst P else hlosmEdgeShift P k.castSucc) -
        P.θ * (if k.1 + 1 = I then hlosmRightCurrentConst P else hlosmEdgeShift P k.succ) := by rfl

end Coefficients

section MatrixProperties

variable {I : ℕ} [NeZero I]

/-- The reduced HLOSM matrix is symmetric (`Aᵀ = A`). -/
theorem hlosmReducedMatrix_isSymm (P : DiscreteHLOSMParams I) :
    (hlosmReducedMatrix P).IsSymm := by
  ext k j
  simp only [Matrix.transpose_apply, hlosmReducedMatrix_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := Ne.symm hkj
    simp only [hkj, ↓reduceIte, hjk]
    by_cases h1 : k.1 + 1 = j.1
    · have h2 : ¬ j.1 + 1 = k.1 := by omega
      have hsucc : k.succ = j.castSucc := by ext; simpa using h1
      simp [h1, h2, hsucc]
    · by_cases h2 : j.1 + 1 = k.1
      · have hsucc : j.succ = k.castSucc := by ext; simpa using h2
        simp [h1, h2, hsucc]
      · simp [h1, h2]

/-- The reduced HLOSM matrix is strictly tridiagonal (`A k j = 0` whenever `|k - j| > 1`). -/
theorem hlosmReducedMatrix_tridiag (P : DiscreteHLOSMParams I) {k j : Fin I}
    (hkj : k.1 + 1 < j.1 ∨ j.1 + 1 < k.1) : hlosmReducedMatrix P k j = 0 := by
  have h1 : k ≠ j := fun h ↦ by subst h; omega
  have h2 : ¬ k.1 + 1 = j.1 := by omega
  have h3 : ¬ j.1 + 1 = k.1 := by omega
  simp [hlosmReducedMatrix_apply, h1, h2, h3]

/-- Canonical `Matrix.IsTridiagonal` predicate for `hlosmReducedMatrix P`. -/
theorem hlosmReducedMatrix_isTridiagonal (P : DiscreteHLOSMParams I) :
    (hlosmReducedMatrix P).IsTridiagonal :=
  Matrix.isTridiagonal_iff.mpr fun _ _ h ↦ hlosmReducedMatrix_tridiag P h

/-- Every off-diagonal entry of the reduced HLOSM matrix is nonpositive (`Z`-matrix property). -/
theorem hlosmReducedMatrix_offDiag_nonpos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    {k j : Fin I} (hkj : k ≠ j) : hlosmReducedMatrix P k j ≤ 0 := by
  simp only [hlosmReducedMatrix_apply, hkj, ↓reduceIte, zero_sub]
  have ha1 : 0 ≤ if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0 := by
    split_ifs; exacts [(hlosmEdgeCoupling_pos hP _).le, le_rfl]
  have ha2 : 0 ≤ if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0 := by
    split_ifs; exacts [(hlosmEdgeCoupling_pos hP _).le, le_rfl]
  linarith

/-- Canonical `Matrix.IsZMatrix` predicate for `hlosmReducedMatrix P` under `P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isZMatrix {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    (hlosmReducedMatrix P).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun _ _ h ↦ hlosmReducedMatrix_offDiag_nonpos hP h

/-- Row-wise action of `(hlosmReducedMatrix P) *ᵥ u`. -/
theorem hlosmReducedMatrix_mulVec_row (P : DiscreteHLOSMParams I) (u : Fin I → ℝ) (k : Fin I) :
    ((hlosmReducedMatrix P) *ᵥ u) k =
      hlosmDiagReaction P k * u k +
        (if k.1 = 0 then hlosmLeftRobinCoeff P * u k
          else hlosmEdgeCoupling P k.castSucc * (u k - u ⟨k.1 - 1, by omega⟩)) +
        (if hI : k.1 + 1 = I then hlosmRightRobinCoeff P * u k
          else hlosmEdgeCoupling P k.succ * (u k - u ⟨k.1 + 1, by omega⟩)) := by
  simp only [Matrix.mulVec, dotProduct, hlosmReducedMatrix_apply, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hR : (∑ j : Fin I, if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ * u j else 0) =
      if hI : k.1 + 1 = I then 0 else hlosmEdgeCoupling P k.succ * u ⟨k.1 + 1, by omega⟩ := by
    split_ifs with hI
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ by omega
    · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
      · simp
      · intro j _ hj; exact ite_eq_right fun heq ↦ absurd (Fin.ext heq.symm) hj
      · intro h; exact absurd (Finset.mem_univ _) h
  have hL : (∑ j : Fin I, if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc * u j else 0) =
      if h0 : k.1 = 0 then 0 else hlosmEdgeCoupling P k.castSucc * u ⟨k.1 - 1, by omega⟩ := by
    split_ifs with h0
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ by omega
    · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · exact ite_eq_left_iff.mpr fun hne ↦ absurd (by simp; omega) hne
      · intro j _ hj; exact ite_eq_right fun heq ↦ absurd (Fin.ext (by simp; omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR, hL]
  by_cases h0 : k.1 = 0 <;> by_cases hI : k.1 + 1 = I <;>
    simp only [h0, hI, ↓reduceIte, ↓reduceDIte] <;> (try split_ifs) <;> ring

/-- Strict row diagonal dominance of `hlosmReducedMatrix P` under `P.IsAdmissible`. -/
theorem hlosmReducedMatrix_strictDiagDom {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (k : Fin I) :
    ∑ j ∈ Finset.univ.erase k, |hlosmReducedMatrix P k j| < hlosmReducedMatrix P k k := by
  have hsum : ∑ j ∈ Finset.univ.erase k, |hlosmReducedMatrix P k j| =
      (if k.1 = 0 then 0 else hlosmEdgeCoupling P k.castSucc) +
        (if k.1 + 1 = I then 0 else hlosmEdgeCoupling P k.succ) := by
    have hterm : ∀ j ∈ Finset.univ.erase k, |hlosmReducedMatrix P k j| =
        (if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0) +
          (if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0) := by
      intro j hj
      have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [abs_of_nonpos (hlosmReducedMatrix_offDiag_nonpos hP hkj)]
      simp only [hlosmReducedMatrix_apply, hkj, ↓reduceIte, zero_sub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.univ.erase k, if k.1 + 1 = j.1 then hlosmEdgeCoupling P k.succ else 0) =
        if k.1 + 1 = I then 0 else hlosmEdgeCoupling P k.succ := by
      split_ifs with hI
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun _ ↦ by omega
      · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
        · simp
        · intro j _ hj; exact ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hj
        · intro hm; exfalso; apply hm
          exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this,
            Finset.mem_univ _⟩
    have h2 : (∑ j ∈ Finset.univ.erase k,
          if j.1 + 1 = k.1 then hlosmEdgeCoupling P k.castSucc else 0) =
        if k.1 = 0 then 0 else hlosmEdgeCoupling P k.castSucc := by
      split_ifs with h0
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun _ ↦ by omega
      · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · exact ite_eq_left_iff.mpr fun hne ↦ absurd (by simp; omega) hne
        · intro j _ hj; exact ite_eq_right fun h ↦ absurd (Fin.ext (by simp; omega)) hj
        · intro hm; exfalso; apply hm
          exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
            Finset.mem_univ _⟩
    rw [h1, h2, add_comm]
  rw [hsum]
  simp only [hlosmReducedMatrix_apply, ↓reduceIte]
  have h1 : ¬ k.1 + 1 = k.1 := by omega
  simp only [h1, ↓reduceIte, sub_zero]
  have hd := hlosmDiagReaction_pos hP k
  have hbL := hlosmLeftRobinCoeff_pos hP
  have hbR := hlosmRightRobinCoeff_pos hP
  by_cases h0 : k.1 = 0 <;> by_cases hI : k.1 + 1 = I <;> simp_all <;> linarith

/-- Canonical `Matrix.IsStrictlyRowDiagDominant` predicate for `hlosmReducedMatrix P` under
`P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isStrictlyRowDiagDominant {P : DiscreteHLOSMParams I}
    (hP : P.IsAdmissible) : (hlosmReducedMatrix P).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro k
  rw [Matrix.offDiagRowSum_def]
  have hk := hlosmReducedMatrix_strictDiagDom hP k
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, |hlosmReducedMatrix P k j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdiag : 0 ≤ hlosmReducedMatrix P k k := hnn.trans hk.le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hdiag] using hk

/-- Exact sum-of-squares energy identity for `u ⬝ᵥ (hlosmReducedMatrix P *ᵥ u)`. -/
theorem hlosmReducedMatrix_dotProduct_mulVec (P : DiscreteHLOSMParams I) (u : Fin I → ℝ) :
    u ⬝ᵥ ((hlosmReducedMatrix P) *ᵥ u) =
      (∑ k : Fin I, hlosmDiagReaction P k * u k ^ 2) +
        hlosmLeftRobinCoeff P * u 0 ^ 2 +
        hlosmRightRobinCoeff P * u ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ ^ 2 +
        ∑ e : Fin (I - 1), hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1, by omega⟩ - u ⟨e.1 + 1, by omega⟩) ^ 2 := by
  cases I with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    simp only [dotProduct, hlosmReducedMatrix_mulVec_row, mul_add, Finset.sum_add_distrib]
    have hL : (∑ k : Fin (n + 1), u k * if k.1 = 0 then hlosmLeftRobinCoeff P * u k
        else hlosmEdgeCoupling P k.castSucc * (u k - u ⟨k.1 - 1, by omega⟩)) =
        hlosmLeftRobinCoeff P * u 0 ^ 2 + ∑ e : Fin n, hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1 + 1, by omega⟩ - u ⟨e.1, by omega⟩) * u ⟨e.1 + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, ↓reduceIte]; ring
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hpos : (e.succ : Fin (n + 1)).1 ≠ 0 := by simp
        rw [ite_eq_right hpos]
        have hc : (e.succ : Fin (n + 1)).castSucc = (⟨e.1 + 1, by omega⟩ : Fin (n + 2)) := by
          ext; simp
        have hpred : (⟨(e.succ : Fin (n + 1)).1 - 1, by omega⟩ : Fin (n + 1)) =
            ⟨e.1, by omega⟩ := by ext; simp
        have hself : (e.succ : Fin (n + 1)) = ⟨e.1 + 1, by omega⟩ := by ext; simp
        rw [hc, hpred, hself]; ring
    have hR : (∑ k : Fin (n + 1), u k * if hI : k.1 + 1 = n + 1 then hlosmRightRobinCoeff P * u k
        else hlosmEdgeCoupling P k.succ * (u k - u ⟨k.1 + 1, by omega⟩)) =
        (∑ e : Fin n, hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1, by omega⟩ - u ⟨e.1 + 1, by omega⟩) * u ⟨e.1, by omega⟩) +
          hlosmRightRobinCoeff P * u ⟨n, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hlt : (e.castSucc : Fin (n + 1)).1 + 1 ≠ n + 1 := by simp; omega
        rw [dite_eq_right hlt]
        have hs : (e.castSucc : Fin (n + 1)).succ = (⟨e.1 + 1, by omega⟩ : Fin (n + 2)) := by
          ext; simp
        have hnext : (⟨(e.castSucc : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 1)) =
            ⟨e.1 + 1, by omega⟩ := by ext; simp
        have hself : (e.castSucc : Fin (n + 1)) = ⟨e.1, by omega⟩ := by ext; simp
        rw [hs, hnext, hself]; ring
      · simp only [Fin.val_last, ↓reduceDIte]
        have hl : (Fin.last n : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; simp
        rw [hl]; ring
    have hD : (∑ k : Fin (n + 1), u k * (hlosmDiagReaction P k * u k)) =
        ∑ k : Fin (n + 1), hlosmDiagReaction P k * u k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hD, hL, hR]
    have hn_eq : (⟨n + 1 - 1, Nat.sub_lt (NeZero.pos (n + 1)) one_pos⟩ : Fin (n + 1)) =
        ⟨n, by omega⟩ := by ext; simp
    have hsq : (∑ e : Fin n, hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1 + 1, by omega⟩ - u ⟨e.1, by omega⟩) * u ⟨e.1 + 1, by omega⟩) +
        (∑ e : Fin n, hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1, by omega⟩ - u ⟨e.1 + 1, by omega⟩) * u ⟨e.1, by omega⟩) =
        ∑ e : Fin (n + 1 - 1), hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
          (u ⟨e.1, by omega⟩ - u ⟨e.1 + 1, by omega⟩) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hn_eq]; linarith

/-- The reduced HLOSM matrix is symmetric positive definite (`PosDef`) whenever `P.IsAdmissible`.
-/
theorem hlosmReducedMatrix_posDef {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    (hlosmReducedMatrix P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hlosmReducedMatrix_isSymm P) fun u hu ↦ ?_
  simp only [star_trivial]
  rw [hlosmReducedMatrix_dotProduct_mulVec]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  have hk_pos : 0 < hlosmDiagReaction P k * u k ^ 2 :=
    mul_pos (hlosmDiagReaction_pos hP k) (sq_pos_of_ne_zero hk)
  have hsum_pos : 0 < ∑ j : Fin I, hlosmDiagReaction P j * u j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hlosmDiagReaction_pos hP j).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, hk_pos⟩
  have hL : 0 ≤ hlosmLeftRobinCoeff P * u 0 ^ 2 :=
    mul_nonneg (hlosmLeftRobinCoeff_pos hP).le (sq_nonneg _)
  have hR : 0 ≤ hlosmRightRobinCoeff P * u ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩ ^ 2 :=
    mul_nonneg (hlosmRightRobinCoeff_pos hP).le (sq_nonneg _)
  have hE : 0 ≤ ∑ e : Fin (I - 1), hlosmEdgeCoupling P ⟨e.1 + 1, by omega⟩ *
      (u ⟨e.1, by omega⟩ - u ⟨e.1 + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (hlosmEdgeCoupling_pos hP _).le (sq_nonneg _)
  linarith

/-- The determinant of `hlosmReducedMatrix P` is strictly positive and a unit whenever
`P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isUnit_det {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    IsUnit (hlosmReducedMatrix P).det :=
  (hlosmReducedMatrix_posDef hP).det_pos.ne'.isUnit

/-- The reduced HLOSM matrix is a nonsingular $M$-matrix whenever `P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isNonsingularMMatrix {P : DiscreteHLOSMParams I}
    (hP : P.IsAdmissible) : (hlosmReducedMatrix P).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hlosmReducedMatrix_isZMatrix hP,
      Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
        (hlosmReducedMatrix_isStrictlyRowDiagDominant hP)
        (fun i ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans_lt
          (hlosmReducedMatrix_strictDiagDom hP i))⟩

/-- The reduced HLOSM matrix is an $M$-matrix whenever `P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isMMatrix {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    (hlosmReducedMatrix P).IsMMatrix :=
  (hlosmReducedMatrix_isNonsingularMMatrix hP).isMMatrix

/-- The reduced HLOSM matrix is block irreducible (connected tridiagonal coupling) whenever
`P.IsAdmissible`. -/
theorem hlosmReducedMatrix_isBlockIrreducible {P : DiscreteHLOSMParams I}
    (hP : P.IsAdmissible) : (hlosmReducedMatrix P).IsBlockIrreducible := by
  refine Matrix.isBlockIrreducible_iff.mpr ⟨Fin.pos_iff_nonempty.mp (NeZero.pos I), ?_⟩
  rintro ⟨s, hs_ne, hs_nu, hzero⟩
  by_cases h0 : (0 : Fin I) ∈ s
  · have hdiff : (Finset.univ \ s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hs_nu
      ext x
      have hx : x ∉ Finset.univ \ s := hemp ▸ Finset.notMem_empty x
      simpa using hx
    let m : Fin I := (Finset.univ \ s).min' hdiff
    have hm_diff : m ∈ Finset.univ \ s := Finset.min'_mem _ hdiff
    have hm_not : m ∉ s := (Finset.mem_sdiff.mp hm_diff).2
    have hm_pos : 0 < m.1 :=
      Nat.pos_of_ne_zero fun h ↦ hm_not ((Fin.ext (by simp [h]) : m = 0) ▸ h0)
    have hm_lt : m.1 < I := m.isLt
    let m' : Fin I := ⟨m.1 - 1, by omega⟩
    have hm'_lt : m' < m := Fin.lt_def.mpr (Nat.sub_lt hm_pos zero_lt_one)
    have hm'_in : m' ∈ s := by
      by_contra hnot
      exact absurd (Finset.min'_le _ m' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
        (not_le_of_gt hm'_lt)
    have hentry := hzero m hm_not m' hm'_in
    have hne : m ≠ m' := Fin.ne_of_val_ne (by simp [m']; omega)
    have h1 : ¬ m.1 + 1 = m'.1 := by simp [m']; omega
    have h2 : m'.1 + 1 = m.1 := by simp [m']; omega
    simp only [hlosmReducedMatrix_apply, hne, ↓reduceIte, h1, h2, sub_zero, zero_sub] at hentry
    exact (hlosmEdgeCoupling_pos hP m.castSucc).ne' (neg_eq_zero.mp hentry)
  · let m : Fin I := s.min' hs_ne
    have hm_in : m ∈ s := Finset.min'_mem s hs_ne
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero fun h ↦ h0 ((Fin.ext (by simp [h]) : m = 0) ▸ hm_in)
    have hm_lt : m.1 < I := m.isLt
    let m' : Fin I := ⟨m.1 - 1, by omega⟩
    have hm'_lt : m' < m := Fin.lt_def.mpr (Nat.sub_lt hm_pos zero_lt_one)
    have hm'_not : m' ∉ s := fun hin ↦
      absurd (Finset.min'_le s m' hin) (not_le_of_gt hm'_lt)
    have hentry := hzero m' hm'_not m hm_in
    have hne : m' ≠ m := Fin.ne_of_val_ne (by simp [m']; omega)
    have h1 : m'.1 + 1 = m.1 := by simp [m']; omega
    have h2 : ¬ m.1 + 1 = m'.1 := by simp [m']; omega
    simp only [hlosmReducedMatrix_apply, hne, ↓reduceIte, h1, h2, sub_zero, zero_sub] at hentry
    exact (hlosmEdgeCoupling_pos hP m'.succ).ne' (neg_eq_zero.mp hentry)

/-- Inverse-positivity ($M$-matrix monotonicity): if `(hlosmReducedMatrix P) *ᵥ u ≥ 0`, then
`u ≥ 0` componentwise. -/
theorem hlosmReducedMatrix_nonneg_of_mulVec_nonneg {P : DiscreteHLOSMParams I}
    (hP : P.IsAdmissible) {u : Fin I → ℝ}
    (hu : ∀ k, 0 ≤ ((hlosmReducedMatrix P) *ᵥ u) k) : ∀ k, 0 ≤ u k := by
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  by_contra hneg
  push Not at hneg
  obtain ⟨k₁, hk₁⟩ := hneg
  have huk₀ : u k₀ < 0 := lt_of_le_of_lt (hk₀_min k₁ (Finset.mem_univ k₁)) hk₁
  have hrow := hlosmReducedMatrix_mulVec_row P u k₀
  have h1 : hlosmDiagReaction P k₀ * u k₀ < 0 :=
    mul_neg_of_pos_of_neg (hlosmDiagReaction_pos hP k₀) huk₀
  have h2 : (if k₀.1 = 0 then hlosmLeftRobinCoeff P * u k₀
      else hlosmEdgeCoupling P k₀.castSucc * (u k₀ - u ⟨k₀.1 - 1, by omega⟩)) ≤ 0 := by
    split_ifs
    · exact (mul_neg_of_pos_of_neg (hlosmLeftRobinCoeff_pos hP) huk₀).le
    · exact mul_nonpos_of_nonneg_of_nonpos (hlosmEdgeCoupling_pos hP _).le
        (sub_nonpos.mpr (hk₀_min _ (Finset.mem_univ _)))
  have h3 : (if hI : k₀.1 + 1 = I then hlosmRightRobinCoeff P * u k₀
      else hlosmEdgeCoupling P k₀.succ * (u k₀ - u ⟨k₀.1 + 1, by omega⟩)) ≤ 0 := by
    split_ifs
    · exact (mul_neg_of_pos_of_neg (hlosmRightRobinCoeff_pos hP) huk₀).le
    · exact mul_nonpos_of_nonneg_of_nonpos (hlosmEdgeCoupling_pos hP _).le
        (sub_nonpos.mpr (hk₀_min _ (Finset.mem_univ _)))
  linarith [hu k₀]

/-- Strict inverse-positivity by tridiagonal irreducibility: if `A *ᵥ u ≥ 0` and `(A *ᵥ u) k₁ > 0`
for at least one cell `k₁`, then `u k > 0` in every cell `k : Fin I`. -/
theorem hlosmReducedMatrix_pos_of_mulVec_pos {P : DiscreteHLOSMParams I}
    (hP : P.IsAdmissible) {u : Fin I → ℝ}
    (hu_nonneg : ∀ k, 0 ≤ ((hlosmReducedMatrix P) *ᵥ u) k)
    (hu_pos : ∃ k₁, 0 < ((hlosmReducedMatrix P) *ᵥ u) k₁) : ∀ k, 0 < u k := by
  have hunn : ∀ k, 0 ≤ u k := hlosmReducedMatrix_nonneg_of_mulVec_nonneg hP hu_nonneg
  obtain ⟨k₁, hk₁⟩ := hu_pos
  have hk₁_pos : 0 < u k₁ := by
    by_contra hle
    have h0 : u k₁ = 0 := le_antisymm (not_lt.mp hle) (hunn k₁)
    have hrow := hlosmReducedMatrix_mulVec_row P u k₁
    rw [h0, mul_zero, zero_add] at hrow
    have hL : (if k₁.1 = 0 then hlosmLeftRobinCoeff P * u k₁
        else hlosmEdgeCoupling P k₁.castSucc * (u k₁ - u ⟨k₁.1 - 1, by omega⟩)) ≤ 0 := by
      split_ifs
      · rw [h0, mul_zero]
      · rw [h0, zero_sub]; exact mul_nonpos_of_nonneg_of_nonpos
          (hlosmEdgeCoupling_pos hP _).le (neg_nonpos.mpr (hunn _))
    have hR : (if hI' : k₁.1 + 1 = I then hlosmRightRobinCoeff P * u k₁
        else hlosmEdgeCoupling P k₁.succ * (u k₁ - u ⟨k₁.1 + 1, by omega⟩)) ≤ 0 := by
      split_ifs
      · rw [h0, mul_zero]
      · rw [h0, zero_sub]; exact mul_nonpos_of_nonneg_of_nonpos
          (hlosmEdgeCoupling_pos hP _).le (neg_nonpos.mpr (hunn _))
    rw [h0] at hL hR
    linarith
  have hstepR : ∀ n (hn : n + 1 < I), 0 < u ⟨n, by omega⟩ → 0 < u ⟨n + 1, hn⟩ := by
    intro n hn hprev
    by_contra hle
    have h0 : u ⟨n + 1, hn⟩ = 0 := le_antisymm (not_lt.mp hle) (hunn _)
    have hrow := hlosmReducedMatrix_mulVec_row P u ⟨n + 1, hn⟩
    have hL0 : (⟨n + 1, hn⟩ : Fin I).1 ≠ 0 := by simp
    rw [ite_eq_right hL0, h0, mul_zero, zero_add, zero_sub] at hrow
    have hRle : (if hI : (⟨n + 1, hn⟩ : Fin I).1 + 1 = I then hlosmRightRobinCoeff P * 0
        else hlosmEdgeCoupling P (⟨n + 1, hn⟩ : Fin I).succ *
          (0 - u ⟨(⟨n + 1, hn⟩ : Fin I).1 + 1, by omega⟩)) ≤ 0 := by
      split_ifs
      · simp
      · rw [zero_sub]; exact mul_nonpos_of_nonneg_of_nonpos
          (hlosmEdgeCoupling_pos hP _).le (neg_nonpos.mpr (hunn _))
    have hneg : hlosmEdgeCoupling P (⟨n + 1, hn⟩ : Fin I).castSucc *
        (-(u ⟨(⟨n + 1, hn⟩ : Fin I).1 - 1, by omega⟩)) < 0 := by
      refine mul_neg_of_pos_of_neg (hlosmEdgeCoupling_pos hP _) (neg_lt_zero.mpr ?_)
      simpa using hprev
    linarith [hu_nonneg ⟨n + 1, hn⟩]
  have hstepL : ∀ n (hn : n + 1 < I), 0 < u ⟨n + 1, hn⟩ → 0 < u ⟨n, by omega⟩ := by
    intro n hn hnext
    by_contra hle
    have h0 : u ⟨n, by omega⟩ = 0 := le_antisymm (not_lt.mp hle) (hunn _)
    have hrow := hlosmReducedMatrix_mulVec_row P u ⟨n, by omega⟩
    have hI0 : (⟨n, by omega⟩ : Fin I).1 + 1 ≠ I := by simp; omega
    rw [dite_eq_right hI0, h0, mul_zero, zero_add, zero_sub] at hrow
    have hLle : (if (⟨n, by omega⟩ : Fin I).1 = 0 then hlosmLeftRobinCoeff P * 0
        else hlosmEdgeCoupling P (⟨n, by omega⟩ : Fin I).castSucc *
          (-(u ⟨(⟨n, by omega⟩ : Fin I).1 - 1, by omega⟩))) ≤ 0 := by
      split_ifs
      · simp
      · exact mul_nonpos_of_nonneg_of_nonpos
          (hlosmEdgeCoupling_pos hP _).le (neg_nonpos.mpr (hunn _))
    have hneg : hlosmEdgeCoupling P (⟨n, by omega⟩ : Fin I).succ *
        (-(u ⟨(⟨n, by omega⟩ : Fin I).1 + 1, by omega⟩)) < 0 := by
      refine mul_neg_of_pos_of_neg (hlosmEdgeCoupling_pos hP _) (neg_lt_zero.mpr ?_)
      simpa using hnext
    linarith [hu_nonneg ⟨n, by omega⟩]
  have hup : ∀ d (hd : k₁.1 + d < I), 0 < u ⟨k₁.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; simpa using hk₁_pos
    | succ d ih => intro hd; exact hstepR (k₁.1 + d) hd (ih (by omega))
  have hdn : ∀ d (hd : d ≤ k₁.1), 0 < u ⟨k₁.1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hk₁_pos
    | succ d ih =>
      intro hd
      have hpos := hstepL (k₁.1 - (d + 1)) (by omega)
        (by simpa [show k₁.1 - (d + 1) + 1 = k₁.1 - d by omega] using ih (by omega))
      exact hpos
  intro k
  by_cases hle : k₁.1 ≤ k.1
  · have h := hup (k.1 - k₁.1) (by omega)
    simpa [show k₁.1 + (k.1 - k₁.1) = k.1 by omega] using h
  · have h := hdn (k₁.1 - k.1) (by omega)
    simpa [show k₁.1 - (k₁.1 - k.1) = k.1 by omega] using h

/-- Entrywise strict positivity of `(hlosmReducedMatrix P)⁻¹` by $M$-matrix irreducibility. -/
theorem hlosmReducedMatrix_inv_pos {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (k j : Fin I) : 0 < (hlosmReducedMatrix P)⁻¹ k j := by
  let A := hlosmReducedMatrix P
  let u : Fin I → ℝ := fun r ↦ A⁻¹ r j
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (hlosmReducedMatrix_isUnit_det hP)
  have hcol : ∀ i : Fin I, (A *ᵥ u) i = if i = j then 1 else 0 := fun i ↦ by
    have h1 : (A *ᵥ u) i = (A * A⁻¹) i j := rfl
    rw [h1, hmul, Matrix.one_apply]
  exact hlosmReducedMatrix_pos_of_mulVec_pos hP
    (fun i ↦ by rw [hcol i]; split_ifs <;> norm_num)
    ⟨j, by rw [hcol j]; simp⟩ k

/-- Entrywise nonnegativity of `(hlosmReducedMatrix P)⁻¹` under `P.IsAdmissible`. -/
theorem hlosmReducedMatrix_inv_nonneg {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (k j : Fin I) : 0 ≤ (hlosmReducedMatrix P)⁻¹ k j :=
  (hlosmReducedMatrix_inv_pos hP k j).le

end MatrixProperties

section Solvability

variable {I : ℕ} [NeZero I]

/-- Exact equivalence between the full discrete HLOSM system (`IsDiscreteHLOSMSol`) and the
reduced tridiagonal linear system `hlosmReducedMatrix P *ᵥ u = hlosmReducedRhs P` together with
explicit back-substitution formulas for `\phi_0^n, \phi_{I+1}^n` and `J_i^n`. -/
theorem isDiscreteHLOSMSol_iff_reducedSystem {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (φ : Fin (I + 2) → ℝ) (J : Fin (I + 1) → ℝ) :
    IsDiscreteHLOSMSol P φ J ↔
      ((hlosmReducedMatrix P) *ᵥ (fun k ↦ φ (cellExtIdx k)) = hlosmReducedRhs P ∧
        φ 0 = hlosmPhi0 P (φ (cellExtIdx 0)) ∧
        φ (Fin.last (I + 1)) =
          hlosmPhiLast P (φ (cellExtIdx ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩)) ∧
        ∀ i : Fin (I + 1), J i = -hlosmHalfDiffCoeff P i * (φ i.succ - φ i.castSucc) +
          hlosmEdgeShift P i) := by
  let u : Fin I → ℝ := fun k ↦ φ (cellExtIdx k)
  let kLast : Fin I := ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩
  have h0succ : (0 : Fin (I + 1)).succ = cellExtIdx (0 : Fin I) := by ext; simp
  have h0cs : (0 : Fin (I + 1)).castSucc = 0 := by ext; simp
  have hLcs : (Fin.last I : Fin (I + 1)).castSucc = cellExtIdx kLast := by
    have hI : 0 < I := NeZero.pos I
    ext; simp [kLast]; omega
  have hLsucc : (Fin.last I : Fin (I + 1)).succ = Fin.last (I + 1) := by ext; simp
  constructor
  · intro hsol
    have hm : ∀ i : Fin (I + 1), J i = -hlosmHalfDiffCoeff P i * (φ i.succ - φ i.castSucc) +
        hlosmEdgeShift P i := fun i ↦
      (hlosm_moment_eq_iff_current_eq hP i (φ i.castSucc) (φ i.succ) (J i)).mp (hsol.moment i)
    have hm0 := hm 0
    rw [h0succ, h0cs] at hm0
    obtain ⟨hφ0, hJ0⟩ := (hlosm_left_bc_elim hP (φ 0) (u 0) (J 0)).mp ⟨hsol.bc_left, hm0⟩
    have hmL := hm (Fin.last I)
    rw [hLcs, hLsucc] at hmL
    obtain ⟨hφL, hJL⟩ := (hlosm_right_bc_elim hP (φ (Fin.last (I + 1))) (u kLast)
      (J (Fin.last I))).mp ⟨hsol.bc_right, hmL⟩
    refine ⟨funext fun k ↦ ?_, hφ0, hφL, hm⟩
    rw [hlosmReducedMatrix_mulVec_row, hlosmReducedRhs_def]
    have hbal := hsol.balance k
    have hk_eq : (1 / (P.v * P.dt)) * (φ (cellExtIdx k) - P.phiPrev (cellExtIdx k)) *
        P.mesh.cellWidth k + P.θ * ((J k.succ - J k.castSucc) +
        (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k) *
          P.mesh.cellWidth k * φ (cellExtIdx k)) =
        hlosmDiagReaction P k * u k + P.θ * (J k.succ - J k.castSucc) +
          (-(1 / (P.v * P.dt)) * P.phiPrev (cellExtIdx k) * P.mesh.cellWidth k) := by
      rw [hlosmDiagReaction_def]; dsimp only [u]; ring
    have hbal' : hlosmDiagReaction P k * u k + P.θ * J k.succ - P.θ * J k.castSucc =
        hlosmBalanceRhs P k := by
      rw [hlosmBalanceRhs_def]; linarith
    have hJleft : -P.θ * J k.castSucc =
        (if k.1 = 0 then hlosmLeftRobinCoeff P * u k
          else hlosmEdgeCoupling P k.castSucc * (u k - u ⟨k.1 - 1, by omega⟩)) -
        P.θ * (if k.1 = 0 then hlosmLeftCurrentConst P else hlosmEdgeShift P k.castSucc) := by
      split_ifs with h0
      · have hk0 : k = 0 := Fin.ext h0
        rw [hk0, Fin.castSucc_zero, hJ0, hlosmLeftRobinCoeff_def]; ring
      · have hmk := hm k.castSucc
        have hcs : k.castSucc.castSucc = cellExtIdx ⟨k.1 - 1, by omega⟩ := by
          ext; simp; omega
        have hsu : k.castSucc.succ = cellExtIdx k := cellExtIdx_castSucc k
        rw [hcs, hsu] at hmk
        rw [hmk, hlosmEdgeCoupling_def]; dsimp only [u]; ring
    have hJright : P.θ * J k.succ =
        (if hI : k.1 + 1 = I then hlosmRightRobinCoeff P * u k
          else hlosmEdgeCoupling P k.succ * (u k - u ⟨k.1 + 1, by omega⟩)) +
        P.θ * (if k.1 + 1 = I then hlosmRightCurrentConst P else hlosmEdgeShift P k.succ) := by
      split_ifs with hI
      · have hks : k.succ = Fin.last I := by ext; simp; omega
        have hkL : k = kLast := by ext; simp [kLast]; omega
        rw [hks, hkL, hJL, hlosmRightRobinCoeff_def]; ring
      · have hlt : k.1 + 1 < I := Nat.lt_of_le_of_ne k.isLt hI
        have hmk := hm k.succ
        have hcs : k.succ.castSucc = cellExtIdx k := cellExtIdx_succ_castSucc k
        have hsu : k.succ.succ = cellExtIdx ⟨k.1 + 1, hlt⟩ := by ext; simp
        rw [hcs, hsu] at hmk
        rw [hmk, hlosmEdgeCoupling_def]; dsimp only [u]; ring
    dsimp only [u] at hbal' hJleft hJright
    linarith
  · rintro ⟨hmat, hφ0, hφL, hm⟩
    have hm0 := hm 0
    rw [h0succ, h0cs] at hm0
    have hJ0 : J 0 = -(hlosmHalfDiffCoeff P 0 / hlosmLeftDenom P) * u 0 +
        hlosmLeftCurrentConst P := by
      rw [hm0, hφ0, hlosmPhi0_def, hlosmLeftCurrentConst_def]
      have hd := (hlosmLeftDenom_pos hP).ne'
      have hdef := hlosmLeftDenom_def P
      field_simp [hd]; rw [hdef]; ring
    have hbcL : J 0 = -(1 / 2) * φ 0 + 2 * P.jLCurr + P.pLCurr :=
      ((hlosm_left_bc_elim hP (φ 0) (u 0) (J 0)).mpr ⟨hφ0, hJ0⟩).1
    have hmL := hm (Fin.last I)
    rw [hLcs, hLsucc] at hmL
    have hJL : J (Fin.last I) = (hlosmHalfDiffCoeff P (Fin.last I) / hlosmRightDenom P) *
        u kLast + hlosmRightCurrentConst P := by
      rw [hmL, hφL, hlosmPhiLast_def, hlosmRightCurrentConst_def]
      have hd := (hlosmRightDenom_pos hP).ne'
      have hdef := hlosmRightDenom_def P
      field_simp [hd]; rw [hdef]; ring
    have hbcR : J (Fin.last I) = (1 / 2) * φ (Fin.last (I + 1)) + 2 * P.jRCurr - P.pRCurr :=
      ((hlosm_right_bc_elim hP (φ (Fin.last (I + 1))) (u kLast) (J (Fin.last I))).mpr
        ⟨hφL, hJL⟩).1
    refine ⟨fun k ↦ ?_, fun i ↦ (hlosm_moment_eq_iff_current_eq hP i _ _ _).mpr (hm i),
      hbcL, hbcR⟩
    have hrow := congrFun hmat k
    rw [hlosmReducedMatrix_mulVec_row, hlosmReducedRhs_def] at hrow
    have hJleft : -P.θ * J k.castSucc =
        (if k.1 = 0 then hlosmLeftRobinCoeff P * u k
          else hlosmEdgeCoupling P k.castSucc * (u k - u ⟨k.1 - 1, by omega⟩)) -
        P.θ * (if k.1 = 0 then hlosmLeftCurrentConst P else hlosmEdgeShift P k.castSucc) := by
      split_ifs with h0
      · have hk0 : k = 0 := Fin.ext h0
        rw [hk0, Fin.castSucc_zero, hJ0, hlosmLeftRobinCoeff_def]; ring
      · have hmk := hm k.castSucc
        have hcs : k.castSucc.castSucc = cellExtIdx ⟨k.1 - 1, by omega⟩ := by
          ext; simp; omega
        have hsu : k.castSucc.succ = cellExtIdx k := cellExtIdx_castSucc k
        rw [hcs, hsu] at hmk
        rw [hmk, hlosmEdgeCoupling_def]; dsimp only [u]; ring
    have hJright : P.θ * J k.succ =
        (if hI : k.1 + 1 = I then hlosmRightRobinCoeff P * u k
          else hlosmEdgeCoupling P k.succ * (u k - u ⟨k.1 + 1, by omega⟩)) +
        P.θ * (if k.1 + 1 = I then hlosmRightCurrentConst P else hlosmEdgeShift P k.succ) := by
      split_ifs with hI
      · have hks : k.succ = Fin.last I := by ext; simp; omega
        have hkL : k = kLast := by ext; simp [kLast]; omega
        rw [hks, hkL, hJL, hlosmRightRobinCoeff_def]; ring
      · have hlt : k.1 + 1 < I := Nat.lt_of_le_of_ne k.isLt hI
        have hmk := hm k.succ
        have hcs : k.succ.castSucc = cellExtIdx k := cellExtIdx_succ_castSucc k
        have hsu : k.succ.succ = cellExtIdx ⟨k.1 + 1, hlt⟩ := by ext; simp
        rw [hcs, hsu] at hmk
        rw [hmk, hlosmEdgeCoupling_def]; dsimp only [u]; ring
    rw [hlosmDiagReaction_def, hlosmBalanceRhs_def] at hrow
    dsimp only [u] at hrow hJleft hJright
    linarith

/-- Unique solvability of the repaired fully implicit discrete HLOSM system for any admissible
parameter bundle (`P.IsAdmissible`). -/
theorem hlosm_unique_solution {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible) :
    ∃! sol : (Fin (I + 2) → ℝ) × (Fin (I + 1) → ℝ), IsDiscreteHLOSMSol P sol.1 sol.2 := by
  let A := hlosmReducedMatrix P
  let b := hlosmReducedRhs P
  let u : Fin I → ℝ := A⁻¹ *ᵥ b
  have hunit : IsUnit A.det := hlosmReducedMatrix_isUnit_det hP
  have hu_eq : A *ᵥ u = b := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  let kLast : Fin I := ⟨I - 1, Nat.sub_lt (NeZero.pos I) one_pos⟩
  let φ : Fin (I + 2) → ℝ := fun j ↦
    if h0 : j.1 = 0 then hlosmPhi0 P (u 0)
    else if hI : j.1 = I + 1 then hlosmPhiLast P (u kLast)
    else u ⟨j.1 - 1, by omega⟩
  let J : Fin (I + 1) → ℝ := fun i ↦
    -hlosmHalfDiffCoeff P i * (φ i.succ - φ i.castSucc) + hlosmEdgeShift P i
  have hφ_cell : ∀ k : Fin I, φ (cellExtIdx k) = u k := fun k ↦ by
    have hk0 : (cellExtIdx k).1 ≠ 0 := by simp
    have hkI : (cellExtIdx k).1 ≠ I + 1 := by simp; omega
    dsimp only [φ]; simp only [hk0, ↓reduceDIte, hkI]; rfl
  have hφ0 : φ 0 = hlosmPhi0 P (φ (cellExtIdx 0)) := by
    rw [hφ_cell]; simp [φ]
  have hφL : φ (Fin.last (I + 1)) = hlosmPhiLast P (φ (cellExtIdx kLast)) := by
    rw [hφ_cell]; simp [φ]
  have hmat : A *ᵥ (fun k ↦ φ (cellExtIdx k)) = b := by
    have hfun : (fun k ↦ φ (cellExtIdx k)) = u := funext hφ_cell
    rw [hfun]; exact hu_eq
  refine ⟨⟨φ, J⟩, (isDiscreteHLOSMSol_iff_reducedSystem hP φ J).mpr ⟨hmat, hφ0, hφL, fun _ ↦ rfl⟩,
    ?_⟩
  rintro ⟨φ', J'⟩ hsol'
  obtain ⟨hmat', hφ0', hφL', hm'⟩ := (isDiscreteHLOSMSol_iff_reducedSystem hP φ' J').mp hsol'
  have hu' : (fun k ↦ φ' (cellExtIdx k)) = u := by
    calc (fun k ↦ φ' (cellExtIdx k)) = (A⁻¹ * A) *ᵥ (fun k ↦ φ' (cellExtIdx k)) := by
          rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ (fun k ↦ φ' (cellExtIdx k))) := by rw [Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ b := by rw [hmat']
  have hφ_eq : φ' = φ := funext fun j ↦ by
    by_cases h0 : j.1 = 0
    · have hj0 : j = 0 := Fin.ext h0
      rw [hj0, hφ0', hφ0, congrFun hu' 0, hφ_cell 0]
    · by_cases hI : j.1 = I + 1
      · have hjI : j = Fin.last (I + 1) := Fin.ext (by simp [hI])
        rw [hjI, hφL', hφL, congrFun hu' kLast, hφ_cell kLast]
      · have hj_cell : j = cellExtIdx ⟨j.1 - 1, by omega⟩ := by ext; simp; omega
        rw [hj_cell, hφ_cell, congrFun hu' ⟨j.1 - 1, by omega⟩]
  have hJ_eq : J' = J := funext fun i ↦ by rw [hm' i, hφ_eq]
  exact Prod.ext hφ_eq hJ_eq

/-- Unique solvability of the repaired semi-implicit discrete HLOSM system. -/
theorem semiImplicitHLOSM_unique_solution {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (pLPrev pRPrev : ℝ) :
    ∃! sol : (Fin (I + 2) → ℝ) × (Fin (I + 1) → ℝ),
      IsSemiImplicitHLOSMSol P pLPrev pRPrev sol.1 sol.2 := by
  simp only [isSemiImplicitHLOSMSol_iff_toSemiImplicit]
  exact hlosm_unique_solution (P.toSemiImplicit_isAdmissible hP)

/-- Under admissible parameters and nonnegative reduced RHS (with at least one strictly positive
entry), the unique discrete HLOSM solution has strictly positive cell fluxes everywhere and yields
strictly positive weight-window centers inside `[εMin, 1]`. -/
theorem hlosm_wwCenter_valid {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    {φ : Fin (I + 2) → ℝ} {J : Fin (I + 1) → ℝ} (hsol : IsDiscreteHLOSMSol P φ J)
    (hrhs_nonneg : ∀ k, 0 ≤ hlosmReducedRhs P k) (hrhs_pos : ∃ k, 0 < hlosmReducedRhs P k)
    {εMin ρ : ℝ} (hε0 : 0 < εMin) (hε1 : εMin ≤ 1) (hρ : 1 < ρ) :
    let u : Fin I → ℝ := fun k ↦ φ (cellExtIdx k)
    (∀ k, 0 < u k) ∧ 0 < wwMaxFlux u ∧
      (∀ k, wwCenter u εMin k ∈ Set.Icc εMin 1) ∧
      (∀ k, 0 < wwCenter u εMin k) ∧
      (∀ k, wwFloor (wwCenter u εMin k) ρ < wwCeiling (wwCenter u εMin k) ρ) := by
  intro u
  have hmat := ((isDiscreteHLOSMSol_iff_reducedSystem hP φ J).mp hsol).1
  have hu_pos : ∀ k, 0 < u k := hlosmReducedMatrix_pos_of_mulVec_pos hP
    (fun k ↦ by rw [congrFun hmat k]; exact hrhs_nonneg k)
    (by obtain ⟨k₁, hk₁⟩ := hrhs_pos; exact ⟨k₁, by rw [congrFun hmat k₁]; exact hk₁⟩)
  have hmax : 0 < wwMaxFlux u := wwMaxFlux_pos ⟨0, hu_pos 0⟩
  have hunn : ∀ k, 0 ≤ u k := fun k ↦ (hu_pos k).le
  refine ⟨hu_pos, hmax, fun k ↦ wwCenter_mem_Icc hunn hmax hε1 k,
    fun k ↦ wwCenter_pos hunn hmax hε0 hε1 k,
    fun k ↦ wwFloor_lt_wwCeiling (wwCenter_pos hunn hmax hε0 hε1 k) hρ⟩

/-- Semi-implicit analogue of `hlosm_wwCenter_valid`: under admissible parameters and nonnegative
semi-implicit reduced RHS (with at least one strictly positive entry), any solution of
`IsSemiImplicitHLOSMSol` yields strictly positive cell fluxes and valid weight-window centers. -/
theorem semiImplicitHLOSM_wwCenter_valid {P : DiscreteHLOSMParams I} (hP : P.IsAdmissible)
    (pLPrev pRPrev : ℝ) {φ : Fin (I + 2) → ℝ} {J : Fin (I + 1) → ℝ}
    (hsol : IsSemiImplicitHLOSMSol P pLPrev pRPrev φ J)
    (hrhs_nonneg : ∀ k, 0 ≤ hlosmReducedRhs (P.toSemiImplicit pLPrev pRPrev) k)
    (hrhs_pos : ∃ k, 0 < hlosmReducedRhs (P.toSemiImplicit pLPrev pRPrev) k)
    {εMin ρ : ℝ} (hε0 : 0 < εMin) (hε1 : εMin ≤ 1) (hρ : 1 < ρ) :
    let u : Fin I → ℝ := fun k ↦ φ (cellExtIdx k)
    (∀ k, 0 < u k) ∧ 0 < wwMaxFlux u ∧
      (∀ k, wwCenter u εMin k ∈ Set.Icc εMin 1) ∧
      (∀ k, 0 < wwCenter u εMin k) ∧
      (∀ k, wwFloor (wwCenter u εMin k) ρ < wwCeiling (wwCenter u εMin k) ρ) :=
  hlosm_wwCenter_valid (P.toSemiImplicit_isAdmissible hP)
    ((isSemiImplicitHLOSMSol_iff_toSemiImplicit P pLPrev pRPrev φ J).mp hsol)
    hrhs_nonneg hrhs_pos hε0 hε1 hρ

/-- Explicit 2-cell heterogeneous nonuniform Backward-Euler (`θ = 1`) witness verifying joint
satisfiability of `IsAdmissible`, unique solvability (`hlosm_unique_solution`), strict flux
positivity, and valid weight-window centers (`hlosm_wwCenter_valid`). -/
theorem hlosm_two_cell_witness :
    let m : SpatialMesh 2 :=
      { x := ![0, 1, 3]
        strictMono_x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
    let P : DiscreteHLOSMParams 2 :=
      { mesh := m, v := 1, dt := 1, θ := 1,
        sigmaTPrev := ![1, 2], sigmaTCurr := ![1, 2],
        sigmaSPrev := ![1 / 2, 1], sigmaSCurr := ![1 / 2, 1],
        sigmaFPrev := ![0, 0], sigmaFCurr := ![0, 0],
        nuFPrev := ![0, 0], nuFCurr := ![0, 0],
        qPrev := ![1, 2], qCurr := ![1, 2],
        phiPrev := fun _ ↦ 0, jPrev := fun _ ↦ 0,
        fPrev := fun _ ↦ 0, fCurr := fun _ ↦ 0,
        jLPrev := 0, jLCurr := 0, jRPrev := 0, jRCurr := 0,
        pLCurr := 0, pRCurr := 0 }
    P.IsAdmissible ∧
      (∃! sol : (Fin 4 → ℝ) × (Fin 3 → ℝ), IsDiscreteHLOSMSol P sol.1 sol.2) ∧
      (∀ φ J, IsDiscreteHLOSMSol P φ J →
        (∀ k : Fin 2, 0 < φ (cellExtIdx k)) ∧
        (∀ k : Fin 2, wwCenter (fun j ↦ φ (cellExtIdx j)) (1 / 100) k ∈ Set.Icc (1 / 100) 1)) := by
  intro m P
  have hadm : P.IsAdmissible := by
    refine P.isAdmissible_of_nonneg_removal (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [P])
      (fun k ↦ by fin_cases k <;> norm_num [P])
  have hrhs_eq : ∀ k : Fin 2, hlosmReducedRhs P k = P.qCurr k := fun k ↦ by
    simp only [hlosmReducedRhs_def, hlosmBalanceRhs_def, hlosmLeftCurrentConst_def,
      hlosmRightCurrentConst_def, hlosmEdgeShift_def, hlosmMomentRhs_def, P]
    split_ifs <;> norm_num
  have hrhs_pos : ∀ k : Fin 2, 0 < hlosmReducedRhs P k := fun k ↦ by
    rw [hrhs_eq k]; fin_cases k <;> norm_num [P]
  refine ⟨hadm, hlosm_unique_solution hadm, fun φ J hsol ↦ ?_⟩
  have hw := hlosm_wwCenter_valid hadm hsol (fun k ↦ (hrhs_pos k).le) ⟨0, hrhs_pos 0⟩
    (εMin := 1 / 100) (ρ := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hw.1, hw.2.2.1⟩

/-- Explicit 2-cell heterogeneous nonuniform Crank–Nicolson (`θ = 1 / 2`) witness verifying joint
satisfiability of `IsAdmissible`, unique solvability (`hlosm_unique_solution`), strict flux
positivity, and valid weight-window centers (`hlosm_wwCenter_valid`). -/
theorem hlosm_two_cell_cn_witness :
    let m : SpatialMesh 2 :=
      { x := ![0, 1, 3]
        strictMono_x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
    let P : DiscreteHLOSMParams 2 :=
      { mesh := m, v := 1, dt := 1, θ := 1 / 2,
        sigmaTPrev := ![1, 2], sigmaTCurr := ![1, 2],
        sigmaSPrev := ![1 / 2, 1], sigmaSCurr := ![1 / 2, 1],
        sigmaFPrev := ![0, 0], sigmaFCurr := ![0, 0],
        nuFPrev := ![0, 0], nuFCurr := ![0, 0],
        qPrev := ![1, 2], qCurr := ![1, 2],
        phiPrev := fun _ ↦ 0, jPrev := fun _ ↦ 0,
        fPrev := fun _ ↦ 0, fCurr := fun _ ↦ 0,
        jLPrev := 0, jLCurr := 0, jRPrev := 0, jRCurr := 0,
        pLCurr := 0, pRCurr := 0 }
    P.θ = 1 / 2 ∧ P.IsAdmissible ∧
      (∃! sol : (Fin 4 → ℝ) × (Fin 3 → ℝ), IsDiscreteHLOSMSol P sol.1 sol.2) ∧
      (∀ φ J, IsDiscreteHLOSMSol P φ J →
        (∀ k : Fin 2, 0 < φ (cellExtIdx k)) ∧
        (∀ k : Fin 2, wwCenter (fun j ↦ φ (cellExtIdx j)) (1 / 100) k ∈ Set.Icc (1 / 100) 1)) := by
  intro m P
  have hadm : P.IsAdmissible := by
    refine P.isAdmissible_of_nonneg_removal (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [P])
      (fun k ↦ by fin_cases k <;> norm_num [P])
  have hrhs_eq : ∀ k : Fin 2, hlosmReducedRhs P k = P.qCurr k := fun k ↦ by
    simp only [hlosmReducedRhs_def, hlosmBalanceRhs_def, hlosmLeftCurrentConst_def,
      hlosmRightCurrentConst_def, hlosmEdgeShift_def, hlosmMomentRhs_def, P]
    split_ifs <;> norm_num <;> ring
  have hrhs_pos : ∀ k : Fin 2, 0 < hlosmReducedRhs P k := fun k ↦ by
    rw [hrhs_eq k]; fin_cases k <;> norm_num [P]
  refine ⟨rfl, hadm, hlosm_unique_solution hadm, fun φ J hsol ↦ ?_⟩
  have hw := hlosm_wwCenter_valid hadm hsol (fun k ↦ (hrhs_pos k).le) ⟨0, hrhs_pos 0⟩
    (εMin := 1 / 100) (ρ := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hw.1, hw.2.2.1⟩

end Solvability

end

end DiscreteSolvability

/-! ### 2. Space-Time Monte Carlo Tallies, Edge Interpolation, and Update Schedules -/

section TalliesAndUpdates

noncomputable section

/-- Track-length Monte Carlo cell-time-averaged flux tally (`\eqref{phi-mc}`) over time interval
`[t₀, t₁]` and spatial cell `[x₀, x₁]`. -/
def trackLengthTally (t₀ t₁ x₀ x₁ : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / ((t₁ - t₀) * (x₁ - x₀))) * ∫ t in t₀..t₁, ∫ x in x₀..x₁, φ x t

theorem trackLengthTally_def (t₀ t₁ x₀ x₁ : ℝ) (φ : ℝ → ℝ → ℝ) :
    trackLengthTally t₀ t₁ x₀ x₁ φ =
      (1 / ((t₁ - t₀) * (x₁ - x₀))) * ∫ t in t₀..t₁, ∫ x in x₀..x₁, φ x t := by rfl

/-- Census (time-crossing) Monte Carlo cell-averaged flux tally (`\eqref{ct-mc}`) at time `t`
over spatial cell `[x₀, x₁]`. -/
def censusCrossingTally (t x₀ x₁ : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  cellAvg x₀ x₁ (fun x ↦ φ x t)

theorem censusCrossingTally_def (t x₀ x₁ : ℝ) (φ : ℝ → ℝ → ℝ) :
    censusCrossingTally t x₀ x₁ φ = cellAvg x₀ x₁ (fun x ↦ φ x t) := by rfl

/-- Equivalent formulation of `trackLengthTally` as the time average of `censusCrossingTally`. -/
theorem trackLengthTally_eq_timeAvg_censusCrossing (t₀ t₁ x₀ x₁ : ℝ) (φ : ℝ → ℝ → ℝ) :
    trackLengthTally t₀ t₁ x₀ x₁ φ =
      (1 / (t₁ - t₀)) * ∫ t in t₀..t₁, censusCrossingTally t x₀ x₁ φ := by
  simp only [trackLengthTally_def, censusCrossingTally_def, cellAvg_def,
    intervalIntegral.integral_const_mul, one_div, mul_inv]
  ring

/-- On a steady-state scalar flux `\phi(x, t) = \phi_0(x)`, the track-length tally over
`[t₀, t₁]` equals the census crossing tally and the spatial cell average. -/
theorem trackLengthTally_steady {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ ≠ t₁) (φ₀ : ℝ → ℝ) :
    trackLengthTally t₀ t₁ x₀ x₁ (fun x _ ↦ φ₀ x) =
      censusCrossingTally t₀ x₀ x₁ (fun x _ ↦ φ₀ x) := by
  rw [trackLengthTally_eq_timeAvg_censusCrossing]
  simp only [censusCrossingTally_def, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr ht.symm]

/-- Edge-crossing Monte Carlo time-averaged current tally over time interval `[t₀, t₁]` at spatial
cell edge `x` (completing the three tally regions of Figure `fig:tally_locations`). -/
def edgeCrossingTally (t₀ t₁ x : ℝ) (J : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (t₁ - t₀)) * ∫ t in t₀..t₁, J x t

theorem edgeCrossingTally_def (t₀ t₁ x : ℝ) (J : ℝ → ℝ → ℝ) :
    edgeCrossingTally t₀ t₁ x J = (1 / (t₁ - t₀)) * ∫ t in t₀..t₁, J x t := by rfl

/-- On a steady-state current `J(x, t) = J₀(x)`, the edge-crossing tally over `[t₀, t₁]`
(`t₀ ≠ t₁`) equals `J₀(x)`. -/
theorem edgeCrossingTally_steady {t₀ t₁ x : ℝ} (ht : t₀ ≠ t₁) (J₀ : ℝ → ℝ) :
    edgeCrossingTally t₀ t₁ x (fun y _ ↦ J₀ y) = J₀ x := by
  rw [edgeCrossingTally_def, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [sub_ne_zero.mpr ht.symm]

/-- Spatial linear interpolation of cell-average currents to interior cell edge `i` (`0 < i < I`)
from adjacent cell-midpoint averages. -/
def edgeCurrentInterp {I : ℕ} [NeZero I] (m : SpatialMesh I) (Jbar : Fin I → ℝ)
    (i : Fin (I + 1)) (h0 : 0 < i.1) (hI : i.1 < I) : ℝ :=
  let kL : Fin I := ⟨i.1 - 1, by omega⟩
  let kR : Fin I := ⟨i.1, hI⟩
  Jbar kL + (Jbar kR - Jbar kL) * ((m.x i - m.cellMid kL) / (m.cellMid kR - m.cellMid kL))

theorem edgeCurrentInterp_def {I : ℕ} [NeZero I] (m : SpatialMesh I) (Jbar : Fin I → ℝ)
    (i : Fin (I + 1)) (h0 : 0 < i.1) (hI : i.1 < I) :
    let kL : Fin I := ⟨i.1 - 1, by omega⟩
    let kR : Fin I := ⟨i.1, hI⟩
    edgeCurrentInterp m Jbar i h0 hI =
      Jbar kL + (Jbar kR - Jbar kL) * ((m.x i - m.cellMid kL) / (m.cellMid kR - m.cellMid kL)) :=
  by rfl

/-- Equivalent cell-width-weighted average form of `edgeCurrentInterp`. -/
theorem edgeCurrentInterp_eq_weightedAvg {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (Jbar : Fin I → ℝ) (i : Fin (I + 1)) (h0 : 0 < i.1) (hI : i.1 < I) :
    let kL : Fin I := ⟨i.1 - 1, by omega⟩
    let kR : Fin I := ⟨i.1, hI⟩
    edgeCurrentInterp m Jbar i h0 hI =
      (m.cellWidth kR * Jbar kL + m.cellWidth kL * Jbar kR) /
        (m.cellWidth kL + m.cellWidth kR) := by
  intro kL kR
  have hmid : m.cellMid kR - m.cellMid kL = (m.cellWidth kL + m.cellWidth kR) / 2 := by
    have hkL : m.x kL.succ = m.x i := congrArg m.x (Fin.ext (by simp [kL]; omega))
    have hkR : m.x kR.castSucc = m.x i := congrArg m.x (Fin.ext rfl)
    rw [IntervalMesh1D.cellMid_def, IntervalMesh1D.cellMid_def, IntervalMesh1D.cellWidth_def,
      IntervalMesh1D.cellWidth_def, hkL, hkR]; ring
  have hdx : m.x i - m.cellMid kL = m.cellWidth kL / 2 := by
    have hkL : m.x kL.succ = m.x i := congrArg m.x (Fin.ext (by simp [kL]; omega))
    rw [IntervalMesh1D.cellMid_def, IntervalMesh1D.cellWidth_def, hkL]; ring
  have hpos : 0 < m.cellWidth kL + m.cellWidth kR :=
    add_pos (m.cellWidth_pos kL) (m.cellWidth_pos kR)
  have hmid_ne : m.cellMid kR - m.cellMid kL ≠ 0 := by rw [hmid]; linarith
  rw [edgeCurrentInterp_def, hdx, hmid]
  field_simp [hpos.ne']; ring

/-- On a uniform mesh, `edgeCurrentInterp` reduces to the arithmetic average `(J_L + J_R) / 2`. -/
theorem edgeCurrentInterp_uniform {a b : ℝ} (hab : a < b) {I : ℕ} [NeZero I]
    (Jbar : Fin I → ℝ) (i : Fin (I + 1)) (h0 : 0 < i.1) (hI : i.1 < I) :
    edgeCurrentInterp (IntervalMesh1D.uniform a b hab I) Jbar i h0 hI =
      (Jbar ⟨i.1 - 1, by omega⟩ + Jbar ⟨i.1, hI⟩) / 2 := by
  rw [edgeCurrentInterp_eq_weightedAvg]
  simp only [IntervalMesh1D.uniform_cellWidth]
  have hne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hne, hba]; ring

/-- Spatial linear interpolation of cell-average currents recovers any affine current `a x + b`
at interior cell edges `x_i` identically. -/
theorem edgeCurrentInterp_affine_exact {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (a b : ℝ) (i : Fin (I + 1)) (h0 : 0 < i.1) (hI : i.1 < I) :
    edgeCurrentInterp m (fun k ↦ cellAvg (m.x k.castSucc) (m.x k.succ) (fun x ↦ a * x + b))
      i h0 hI = a * m.x i + b := by
  let kL : Fin I := ⟨i.1 - 1, by omega⟩
  let kR : Fin I := ⟨i.1, hI⟩
  have hneL : m.x kL.castSucc ≠ m.x kL.succ :=
    (m.strictMono_x (Fin.castSucc_lt_succ (i := kL))).ne
  have hneR : m.x kR.castSucc ≠ m.x kR.succ :=
    (m.strictMono_x (Fin.castSucc_lt_succ (i := kR))).ne
  have hmL : cellAvg (m.x kL.castSucc) (m.x kL.succ) (fun x ↦ a * x + b) =
      a * m.cellMid kL + b := by
    rw [cellAvg_affine hneL, IntervalMesh1D.cellMid_def]
  have hmR : cellAvg (m.x kR.castSucc) (m.x kR.succ) (fun x ↦ a * x + b) =
      a * m.cellMid kR + b := by
    rw [cellAvg_affine hneR, IntervalMesh1D.cellMid_def]
  have hlt : kL < kR := Fin.lt_def.mpr (by dsimp [kL, kR]; omega)
  have hneMid : m.cellMid kR - m.cellMid kL ≠ 0 :=
    sub_ne_zero.mpr (m.cellMid_strictMono hlt).ne'
  rw [edgeCurrentInterp_def, hmL, hmR]
  dsimp only [kL, kR] at hneMid ⊢
  field_simp [hneMid]; ring

/-- History threshold `H_p^n = f_p H^n` (`\eqref{Hpn}`) at which the `p`-th weight-window update is
triggered. -/
def wwUpdateHistories (f : ℝ) (H : ℕ) : ℝ := f * (H : ℝ)

theorem wwUpdateHistories_def (f : ℝ) (H : ℕ) : wwUpdateHistories f H = f * (H : ℝ) := by rfl

/-- Uniform update fraction schedule `f_p = (p + 1) / (u + 1) ∈ (0, 1)` for `u` updates within a
time step (`p : Fin u`). -/
def uniformUpdateFrac (u : ℕ) (p : Fin u) : ℝ := ((p.1 : ℝ) + 1) / ((u : ℝ) + 1)

theorem uniformUpdateFrac_def (u : ℕ) (p : Fin u) :
    uniformUpdateFrac u p = ((p.1 : ℝ) + 1) / ((u : ℝ) + 1) := by rfl

theorem uniformUpdateFrac_mem_Ioo (u : ℕ) (p : Fin u) :
    uniformUpdateFrac u p ∈ Set.Ioo 0 1 := by
  rw [uniformUpdateFrac_def, Set.mem_Ioo]
  have hpos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  have hlt : (p.1 : ℝ) + 1 < (u : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ p.isLt
  exact ⟨div_pos (by positivity) hpos, (div_lt_one hpos).mpr hlt⟩

theorem uniformUpdateFrac_strictMono (u : ℕ) : StrictMono (uniformUpdateFrac u) := fun p q hpq ↦ by
  rw [uniformUpdateFrac_def, uniformUpdateFrac_def]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hpq) (by positivity)

theorem wwUpdateHistories_strictMono {u : ℕ} {f : Fin u → ℝ} (hf : StrictMono f)
    {H : ℕ} (hH : 0 < H) : StrictMono (fun p ↦ wwUpdateHistories (f p) H) := fun _ _ hpq ↦
  mul_lt_mul_of_pos_right (hf hpq) (Nat.cast_pos.mpr hH)

theorem wwUpdateHistories_mem_Ioo {f : ℝ} (hf : f ∈ Set.Ioo 0 1) {H : ℕ} (hH : 0 < H) :
    wwUpdateHistories f H ∈ Set.Ioo 0 (H : ℝ) := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  rw [wwUpdateHistories_def, Set.mem_Ioo]
  exact ⟨mul_pos hf.1 hHr, (mul_lt_iff_lt_one_left hHr).mpr hf.2⟩

end

end TalliesAndUpdates

end Papers.arxiv_2512_19925
