module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2510_11291.Defs

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Subthreshold Linearisation, Delay-Aware Spectral Margin, and DU Step-Size Calibration

Formalization of the local linearisation, modal decoupling, zero-delay Routh–Hurwitz stability
threshold and Hurwitz exponential decay, delay-aware characteristic determinant and exponential
delay envelope, Perron–Frobenius spectral margin and Euclidean operator-norm non-normal surrogate,
scheduler effective delay and effective margin, sub-Gaussian tail exponent proxy, Kuramoto-type
phase synchrony early-warning signal, and DU step-size and gain calibration for Network-Optimised
Spiking Neural Network (NOS) scheduling under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_11291.localJacobian`, `Papers.arxiv_2510_11291.inputProjMatrix`,
  `Papers.arxiv_2510_11291.closedLoopZeroDelayMatrix`,
  `Papers.arxiv_2510_11291.charQuadraticZeroDelay`,
  `Papers.arxiv_2510_11291.trace_neg_and_det_pos_iff_lt_kStarZero`,
  `Papers.arxiv_2510_11291.hurwitz_charQuadraticZeroDelay_iff`,
  `Papers.arxiv_2510_11291.isHurwitzStable_closedLoopZeroDelayMatrix_iff`,
  `Papers.arxiv_2510_11291.exists_exp_decay_closedLoopZeroDelay`,
  `Papers.arxiv_2510_11291.coupledDelayedLinearised_of_modalSubsystem`,
  `Papers.arxiv_2510_11291.modalSubsystem_of_coupledDelayedLinearised`,
  `Papers.arxiv_2510_11291.modalDecoupling_iff`,
  `Papers.arxiv_2510_11291.modalSubsystem_rhs_zero_delay`,
  `Papers.arxiv_2510_11291.modalDecoupling_zero_delay_iff`.
* `Papers.arxiv_2510_11291.delayCharMatrix`, `Papers.arxiv_2510_11291.delayCharDet`,
  `Papers.arxiv_2510_11291.delayBoundaryReal`, `Papers.arxiv_2510_11291.delayBoundaryImag`,
  `Papers.arxiv_2510_11291.omegaZero`,
  `Papers.arxiv_2510_11291.delayCharDet_zero_delay_kStarZero_omegaZero`,
  `Papers.arxiv_2510_11291.kStarPade`,
  `Papers.arxiv_2510_11291.deriv_kStarEnvelope_zero_eq_deriv_kStarPade_zero`,
  `Papers.arxiv_2510_11291.kStarEnvelope_le_kStarPade`.
* `Papers.arxiv_2510_11291.exists_perron_eigenpair_of_nonneg`,
  `Papers.arxiv_2510_11291.spectralMargin_le_modalMargin`,
  `Papers.arxiv_2510_11291.realSpectralRadius_le_toEuclideanCLM_norm`,
  `Papers.arxiv_2510_11291.spectralMargin_opNorm_le_spectralMargin`,
  `Papers.arxiv_2510_11291.spectralMargin_pos_of_opNorm_lt`.
* `Papers.arxiv_2510_11291.obsDelay`,
  `Papers.arxiv_2510_11291.effectiveDelay`, `Papers.arxiv_2510_11291.effectiveMargin`,
  `Papers.arxiv_2510_11291.meanAllocProxy`, `Papers.arxiv_2510_11291.tailExponentProxy`,
  `Papers.arxiv_2510_11291.delayTailProxy`, `Papers.arxiv_2510_11291.backlogTailProxy`.
* `Papers.arxiv_2510_11291.kuramotoOrderParam`, `Papers.arxiv_2510_11291.closedLoopOpNorm`,
  `Papers.arxiv_2510_11291.duStepBound`, `Papers.arxiv_2510_11291.IsAdmissibleDUSlotStep`,
  `Papers.arxiv_2510_11291.IsAdmissibleDUSlotStep.explicitEuler_opNorm_bound`,
  `Papers.arxiv_2510_11291.calibratedGain`,
  `Papers.arxiv_2510_11291.spectralMargin_calibratedGain`.

## Source correspondence

All labels below refer to `References.tex` (`arXiv:2510.11291v2`):
* `\label{sec:stability}`, `\label{eq:sch_kstar_nodelay}` (Section IV-A,
  lines 353–388): `localJacobian`, `inputProjMatrix`, `closedLoopZeroDelayMatrix`,
  `trace_closedLoopZeroDelayMatrix`, `det_closedLoopZeroDelayMatrix`,
  `trace_neg_and_det_pos_iff_lt_kStarZero`, `charQuadraticZeroDelay`,
  `det_sub_closedLoopZeroDelayMatrix`, `hurwitz_charQuadraticZeroDelay_iff`,
  `isHurwitzStable_closedLoopZeroDelayMatrix_iff`, `exists_exp_decay_closedLoopZeroDelay`,
  `coupledDelayedLinearised_of_modalSubsystem`, `modalSubsystem_of_coupledDelayedLinearised`,
  `modalDecoupling_iff`, `modalSubsystem_rhs_zero_delay`, `modalDecoupling_zero_delay_iff`.
* `\label{eq:delayCE}`, `\label{eq:perron_margin}` (Section IV-B, lines 390–405):
  `delayCharMatrix`, `delayCharDet`, `delayCharDet_eq`, `delayBoundaryReal`, `delayBoundaryImag`,
  `re_delayCharDet_mul_I`, `im_delayCharDet_mul_I`, `delayCharDet_imagAxis_eq_zero_iff`,
  `perronFeedbackGain_nonneg`, `exists_perron_eigenpair_of_nonneg`,
  `abs_eigenvalue_le_realSpectralRadius_of_nonneg`, `modalFeedbackGain_le_perronFeedbackGain`,
  `spectralMargin_le_modalMargin`.
* `\label{cor:envelope}`, `\label{eq:kstar_envelope}` (Section IV-B,
  Corollary 1, lines 407–428): `omegaZero`, `omegaZero_sq_of_le`,
  `delayCharDet_zero_delay_kStarZero_omegaZero`, `kStarPade`, `hasDerivAt_kStarPade_zero`,
  `hasDerivAt_kStarEnvelope_zero`, `deriv_kStarEnvelope_zero_eq_deriv_kStarPade_zero`,
  `strictAntiOn_kStarEnvelope`, `kStarEnvelope_le_kStarPade`.
* `\label{def:delta_eff}` (Section IV-B, Definition 1, lines 430–444): `obsDelay`,
  `effectiveDelay`, `effectiveMargin`, `effectiveMargin_BP_le_PF`.
* `\label{cor:tails}` (Section IV-B, Corollary 2, lines 446–461): `meanAllocProxy`,
  `tailExponentProxy`, `delayTailProxy`, `backlogTailProxy`, `tailExponentProxy_pos`,
  `strictAntiOn_delayTailProxy`, `strictAntiOn_backlogTailProxy`.
* Remark 1 (Section IV-B, lines 463–465): `realSpectralRadius_le_toEuclideanCLM_norm`,
  `spectralMargin_opNorm_le_spectralMargin`, `spectralMargin_pos_of_opNorm_lt`.
* `\label{eq:sch_R}` (Section IV-C, lines 467–474): `kuramotoOrderParam`,
  `kuramotoOrderParam_nonneg`, `kuramotoOrderParam_le_one`, `kuramotoOrderParam_const`.
* `\label{eq:stepbound}`, `\label{tab:init}` (Section III-C &
  Section IV-E, lines 330–345 & 501–551): `closedLoopOpNorm`, `duStepBound`, `duStepBound_pos`,
  `IsAdmissibleDUSlotStep`, `exists_isAdmissibleDUSlotStep`,
  `IsAdmissibleDUSlotStep.mul_lipConst_lt_one`, `IsAdmissibleDUSlotStep.mul_opNorm_lt_two`,
  `IsAdmissibleDUSlotStep.explicitEuler_opNorm_bound`, `calibratedGain`,
  `spectralMargin_calibratedGain`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix Topology
open scoped Matrix

namespace Papers.arxiv_2510_11291

/-! ### Section 1: Local Linearisation and Zero-Delay Routh–Hurwitz Threshold -/

/-- Local subthreshold $2 \times 2$ Jacobian matrix
$J_{\mathrm{loc}} = \begin{bmatrix} \bar{d} & -1 \\ a b & -a \end{bmatrix}$ of the $(v, u)$
membrane-recovery dynamics around an equilibrium $(v^*, u^*)$. -/
@[expose] def localJacobian (dBar a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then dBar else -1) else (if j = 0 then a * b else -a)

/-- Definitional equation for `localJacobian`. -/
lemma localJacobian_def (dBar a b : ℝ) :
    localJacobian dBar a b = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then dBar else -1) else (if j = 0 then a * b else -a) := rfl

/-- Entry $(0, 0)$ of `localJacobian` is $\bar{d}$. -/
@[simp, grind =] lemma localJacobian_zero_zero (dBar a b : ℝ) :
    localJacobian dBar a b 0 0 = dBar := rfl

/-- Entry $(0, 1)$ of `localJacobian` is $-1$. -/
@[simp, grind =] lemma localJacobian_zero_one (dBar a b : ℝ) :
    localJacobian dBar a b 0 1 = -1 := rfl

/-- Entry $(1, 0)$ of `localJacobian` is $a b$. -/
@[simp, grind =] lemma localJacobian_one_zero (dBar a b : ℝ) :
    localJacobian dBar a b 1 0 = a * b := rfl

/-- Entry $(1, 1)$ of `localJacobian` is $-a$. -/
@[simp, grind =] lemma localJacobian_one_one (dBar a b : ℝ) :
    localJacobian dBar a b 1 1 = -a := rfl

/-- Trace of the local Jacobian matrix: $\mathrm{tr}(J_{\mathrm{loc}}) = \bar{d} - a$. -/
@[simp, grind =] theorem trace_localJacobian (dBar a b : ℝ) :
    (localJacobian dBar a b).trace = dBar - a := by
  rw [Matrix.trace_fin_two, localJacobian_zero_zero, localJacobian_one_one, sub_eq_add_neg]

/-- Determinant of the local Jacobian matrix:
$\det(J_{\mathrm{loc}}) = a (b - \bar{d})$. -/
@[simp, grind =] theorem det_localJacobian (dBar a b : ℝ) :
    (localJacobian dBar a b).det = a * (b - dBar) := by
  rw [Matrix.det_fin_two, localJacobian_zero_zero, localJacobian_zero_one,
    localJacobian_one_zero, localJacobian_one_one]
  ring

/-- Input projection matrix $E = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ coupling the delayed
spike feedback into the membrane potential channel $v$. -/
@[expose] def inputProjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional equation for `inputProjMatrix`. -/
lemma inputProjMatrix_def :
    inputProjMatrix = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Entry $(0, 0)$ of `inputProjMatrix` is $1$. -/
@[simp, grind =] lemma inputProjMatrix_zero_zero : inputProjMatrix 0 0 = 1 := rfl

/-- Entry $(0, 1)$ of `inputProjMatrix` is $0$. -/
@[simp, grind =] lemma inputProjMatrix_zero_one : inputProjMatrix 0 1 = 0 := rfl

/-- Entry $(1, 0)$ of `inputProjMatrix` is $0$. -/
@[simp, grind =] lemma inputProjMatrix_one_zero : inputProjMatrix 1 0 = 0 := rfl

/-- Entry $(1, 1)$ of `inputProjMatrix` is $0$. -/
@[simp, grind =] lemma inputProjMatrix_one_one : inputProjMatrix 1 1 = 0 := rfl

/-- Trace of `inputProjMatrix` is $1$. -/
@[simp, grind =] theorem trace_inputProjMatrix : inputProjMatrix.trace = 1 := by
  rw [Matrix.trace_fin_two, inputProjMatrix_zero_zero, inputProjMatrix_one_one, add_zero]

/-- Determinant of `inputProjMatrix` is $0$. -/
@[simp, grind =] theorem det_inputProjMatrix : inputProjMatrix.det = 0 := by
  rw [Matrix.det_fin_two, inputProjMatrix_zero_zero, inputProjMatrix_zero_one,
    inputProjMatrix_one_zero, inputProjMatrix_one_one]
  ring

/-- Idempotence $E^2 = E$ of the input projection matrix `inputProjMatrix`. -/
@[simp, grind =] theorem inputProjMatrix_mul_self :
    inputProjMatrix * inputProjMatrix = inputProjMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, inputProjMatrix]

/-- Zero-delay closed-loop modal state matrix $A_0 = J_{\mathrm{loc}} + k E$. -/
@[expose] def closedLoopZeroDelayMatrix (dBar a b k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  localJacobian dBar a b + k • inputProjMatrix

/-- Definitional equation for `closedLoopZeroDelayMatrix`. -/
lemma closedLoopZeroDelayMatrix_def (dBar a b k : ℝ) :
    closedLoopZeroDelayMatrix dBar a b k = localJacobian dBar a b + k • inputProjMatrix := rfl

/-- At zero feedback gain $k = 0$, `closedLoopZeroDelayMatrix` reduces to `localJacobian`. -/
@[simp, grind =] lemma closedLoopZeroDelayMatrix_zero (dBar a b : ℝ) :
    closedLoopZeroDelayMatrix dBar a b 0 = localJacobian dBar a b := by
  rw [closedLoopZeroDelayMatrix_def, zero_smul, add_zero]

/-- Entry $(0, 0)$ of `closedLoopZeroDelayMatrix` is $\bar{d} + k$. -/
@[simp, grind =] lemma closedLoopZeroDelayMatrix_zero_zero (dBar a b k : ℝ) :
    closedLoopZeroDelayMatrix dBar a b k 0 0 = dBar + k := by
  simp [closedLoopZeroDelayMatrix_def]

/-- Entry $(0, 1)$ of `closedLoopZeroDelayMatrix` is $-1$. -/
@[simp, grind =] lemma closedLoopZeroDelayMatrix_zero_one (dBar a b k : ℝ) :
    closedLoopZeroDelayMatrix dBar a b k 0 1 = -1 := by
  simp [closedLoopZeroDelayMatrix_def]

/-- Entry $(1, 0)$ of `closedLoopZeroDelayMatrix` is $a b$. -/
@[simp, grind =] lemma closedLoopZeroDelayMatrix_one_zero (dBar a b k : ℝ) :
    closedLoopZeroDelayMatrix dBar a b k 1 0 = a * b := by
  simp [closedLoopZeroDelayMatrix_def]

/-- Entry $(1, 1)$ of `closedLoopZeroDelayMatrix` is $-a$. -/
@[simp, grind =] lemma closedLoopZeroDelayMatrix_one_one (dBar a b k : ℝ) :
    closedLoopZeroDelayMatrix dBar a b k 1 1 = -a := by
  simp [closedLoopZeroDelayMatrix_def]

/-- Trace of the zero-delay closed-loop matrix:
$\mathrm{tr}(A_0) = \bar{d} - a + k$. -/
@[simp, grind =] theorem trace_closedLoopZeroDelayMatrix (dBar a b k : ℝ) :
    (closedLoopZeroDelayMatrix dBar a b k).trace = dBar - a + k := by
  rw [Matrix.trace_fin_two, closedLoopZeroDelayMatrix_zero_zero,
    closedLoopZeroDelayMatrix_one_one]
  ring

/-- The trace of $A_0$ is strictly negative if and only if $k < a - \bar{d}$. -/
theorem trace_closedLoopZeroDelayMatrix_neg_iff (dBar a b k : ℝ) :
    (closedLoopZeroDelayMatrix dBar a b k).trace < 0 ↔ k < a - dBar := by
  rw [trace_closedLoopZeroDelayMatrix]
  constructor <;> intro h <;> linarith

/-- Determinant of the zero-delay closed-loop matrix:
$\det(A_0) = a (b - \bar{d} - k)$. -/
@[simp, grind =] theorem det_closedLoopZeroDelayMatrix (dBar a b k : ℝ) :
    (closedLoopZeroDelayMatrix dBar a b k).det = a * (b - dBar - k) := by
  rw [Matrix.det_fin_two, closedLoopZeroDelayMatrix_zero_zero,
    closedLoopZeroDelayMatrix_zero_one, closedLoopZeroDelayMatrix_one_zero,
    closedLoopZeroDelayMatrix_one_one]
  ring

/-- For recovery rate $a > 0$, the determinant of $A_0$ is strictly positive if and only if
$k < b - \bar{d}$. -/
theorem det_closedLoopZeroDelayMatrix_pos_iff {a : ℝ} (ha : 0 < a) (dBar b k : ℝ) :
    0 < (closedLoopZeroDelayMatrix dBar a b k).det ↔ k < b - dBar := by
  rw [det_closedLoopZeroDelayMatrix, mul_pos_iff_of_pos_left ha, sub_pos]

/-- **Zero-delay Routh–Hurwitz Trace–Determinant Criterion**: for $a > 0$, the closed-loop matrix
$A_0 = J_{\mathrm{loc}} + k E$ has strictly negative trace and strictly positive determinant if and
only if $k < k_\star(0, \bar{d}, a, b)$. -/
theorem trace_neg_and_det_pos_iff_lt_kStarZero {a : ℝ} (ha : 0 < a) (dBar b k : ℝ) :
    ((closedLoopZeroDelayMatrix dBar a b k).trace < 0 ∧
      0 < (closedLoopZeroDelayMatrix dBar a b k).det) ↔ k < kStarZero dBar a b := by
  rw [trace_closedLoopZeroDelayMatrix_neg_iff, det_closedLoopZeroDelayMatrix_pos_iff ha,
    lt_kStarZero_iff]

/-- Characteristic quadratic polynomial
$p_0(s) = s^2 - \mathrm{tr}(A_0)\,s + \det(A_0)$ of the zero-delay closed-loop matrix $A_0$ over
$\mathbb{C}$. -/
@[expose] def charQuadraticZeroDelay (dBar a b k : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 - ((closedLoopZeroDelayMatrix dBar a b k).trace : ℂ) * s +
    ((closedLoopZeroDelayMatrix dBar a b k).det : ℂ)

/-- Definitional equation for `charQuadraticZeroDelay`. -/
lemma charQuadraticZeroDelay_def (dBar a b k : ℝ) (s : ℂ) :
    charQuadraticZeroDelay dBar a b k s =
      s ^ 2 - ((closedLoopZeroDelayMatrix dBar a b k).trace : ℂ) * s +
        ((closedLoopZeroDelayMatrix dBar a b k).det : ℂ) := rfl

/-- The complex characteristic determinant $\det(s I_2 - A_0)$ equals `charQuadraticZeroDelay`. -/
theorem det_sub_closedLoopZeroDelayMatrix (dBar a b k : ℝ) (s : ℂ) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (closedLoopZeroDelayMatrix dBar a b k).map Complex.ofRealHom).det =
      charQuadraticZeroDelay dBar a b k s := by
  rw [Matrix.det_fin_two, charQuadraticZeroDelay_def, trace_closedLoopZeroDelayMatrix,
    det_closedLoopZeroDelayMatrix]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    smul_eq_mul, mul_one, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    closedLoopZeroDelayMatrix_zero_zero, closedLoopZeroDelayMatrix_zero_one,
    closedLoopZeroDelayMatrix_one_zero, closedLoopZeroDelayMatrix_one_one,
    (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  push_cast
  ring

private lemma isHurwitzStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitzStable ↔ M.trace < 0 ∧ 0 < M.det := by
  rw [Matrix.isHurwitzStable_iff, ← ODE.forall_re_neg_of_charpoly_finTwo_iff M]
  refine forall_congr' fun μ ↦ ?_
  have hchar : Polynomial.aeval μ M.charpoly = (M.map Complex.ofReal).charpoly.eval μ := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Complex.coe_algebraMap]
  rw [hchar]

/-- **Hurwitz Stability Equivalence for Zero-Delay Closed-Loop Matrix**: for recovery rate $a > 0$,
the zero-delay closed-loop matrix $A_0 = J_{\mathrm{loc}} + k E$ is Hurwitz stable (every complex
root of its characteristic polynomial lies in the open left half-plane) if and only if
$k < k_\star(0, \bar{d}, a, b)$. -/
theorem isHurwitzStable_closedLoopZeroDelayMatrix_iff {a : ℝ} (ha : 0 < a) (dBar b k : ℝ) :
    (closedLoopZeroDelayMatrix dBar a b k).IsHurwitzStable ↔ k < kStarZero dBar a b := by
  rw [isHurwitzStable_fin_two_iff, trace_neg_and_det_pos_iff_lt_kStarZero ha]

/-- **Zero-delay Routh–Hurwitz Root-Location Theorem**: for recovery rate $a > 0$, every complex
eigenvalue root $s \in \mathbb{C}$ of the zero-delay closed-loop characteristic polynomial
`charQuadraticZeroDelay` satisfies $\mathrm{Re}(s) < 0$ if and only if
$k < k_\star(0, \bar{d}, a, b)$. -/
theorem hurwitz_charQuadraticZeroDelay_iff {a : ℝ} (ha : 0 < a) (dBar b k : ℝ) :
    (∀ s : ℂ, charQuadraticZeroDelay dBar a b k s = 0 → s.re < 0) ↔
      k < kStarZero dBar a b := by
  rw [← isHurwitzStable_closedLoopZeroDelayMatrix_iff ha dBar b k, Matrix.isHurwitzStable_iff]
  refine forall_congr' fun s ↦ ?_
  have hchar : Polynomial.aeval s (closedLoopZeroDelayMatrix dBar a b k).charpoly =
      charQuadraticZeroDelay dBar a b k s := by
    rw [Matrix.charpoly_fin_two, charQuadraticZeroDelay_def]
    simp
  rw [hchar]

/-- **Exponential Decay of Zero-Delay Linearised Trajectories**: for recovery rate $a > 0$ and
feedback gain $k < k_\star(0, \bar{d}, a, b)$, every linearised trajectory $\dot{e}(t) = A_0 e(t)$
decays exponentially at a uniform rate $\alpha > 0$ with constant $K > 0$. -/
theorem exists_exp_decay_closedLoopZeroDelay {a : ℝ} (ha : 0 < a) {dBar b k : ℝ}
    (hk : k < kStarZero dBar a b) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ → Fin 2 → ℝ,
      (∀ s, HasDerivAt e (closedLoopZeroDelayMatrix dBar a b k *ᵥ e s) s) →
      ‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖ :=
  ((isHurwitzStable_closedLoopZeroDelayMatrix_iff ha dBar b k).mpr hk).exists_exp_decay

/-- For recovery rate $a > 0$ and feedback gain $k < k_\star(0, \bar{d}, a, b)$, every linearised
trajectory $\dot{e}(t) = A_0 e(t)$ converges to $0$ as $t \to \infty$. -/
theorem tendsto_atTop_zero_closedLoopZeroDelay {a : ℝ} (ha : 0 < a) {dBar b k : ℝ}
    (hk : k < kStarZero dBar a b) {e : ℝ → Fin 2 → ℝ}
    (he : ∀ s, HasDerivAt e (closedLoopZeroDelayMatrix dBar a b k *ᵥ e s) s) :
    Tendsto e atTop (𝓝 0) :=
  ((isHurwitzStable_closedLoopZeroDelayMatrix_iff ha dBar b k).mpr hk).tendsto_atTop_zero he

private lemma modalSubsystem_rhs_zero (dBar a b k : ℝ) (x y : Fin 2 → ℝ) :
    (localJacobian dBar a b *ᵥ x + k • (inputProjMatrix *ᵥ y)) 0 =
      dBar * x 0 - x 1 + k * y 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, localJacobian_zero_zero, localJacobian_zero_one,
    inputProjMatrix_zero_zero, inputProjMatrix_zero_one]
  ring

private lemma modalSubsystem_rhs_one (dBar a b k : ℝ) (x y : Fin 2 → ℝ) :
    (localJacobian dBar a b *ᵥ x + k • (inputProjMatrix *ᵥ y)) 1 =
      a * (b * x 0 - x 1) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, localJacobian_one_zero, localJacobian_one_one,
    inputProjMatrix_one_zero, inputProjMatrix_one_one]
  ring

private lemma sum_mul_eigenvec {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ} {lam : ℝ}
    (hWw : W *ᵥ w = lam • w) (c : ℝ) (i : Fin N) :
    ∑ j : Fin N, W i j * (c * w j) = (c * lam) * w i := by
  have hi : (∑ j : Fin N, W i j * w j) = lam * w i := by
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congr_fun hWw i
  calc ∑ j : Fin N, W i j * (c * w j)
      = c * ∑ j : Fin N, W i j * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * (lam * w i) := by rw [hi]
    _ = (c * lam) * w i := by ring

/-- **Modal Decoupling (Subsystem to Coupled Delayed System)**: given an eigenpair
$W w = \lambda w$ and any solution $z(t) \in \mathbb{R}^2$ of the $2 \times 2$ delayed modal
subsystem $\dot{z}(t) = J_{\mathrm{loc}} z(t) + g H \lambda E z(t - \Delta)$, the lifted
$N$-bearer trajectories $v_i(s) = z_0(s) w_i$ and $u_i(s) = z_1(s) w_i$ satisfy the coupled
$N$-bearer delayed linearised equations. -/
theorem coupledDelayedLinearised_of_modalSubsystem {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} {lam dBar a b g H Δ t : ℝ} (hWw : W *ᵥ w = lam • w)
    {z : ℝ → Fin 2 → ℝ}
    (hz : HasDerivAt z
      (localJacobian dBar a b *ᵥ z t + (g * H * lam) • (inputProjMatrix *ᵥ z (t - Δ))) t) :
    let v : ℝ → Fin N → ℝ := fun s i ↦ z s 0 * w i
    let u : ℝ → Fin N → ℝ := fun s i ↦ z s 1 * w i
    (∀ i, HasDerivAt (fun s ↦ v s i)
      (dBar * v t i - u t i + g * H * ∑ j, W i j * v (t - Δ) j) t) ∧
    (∀ i, HasDerivAt (fun s ↦ u s i) (a * (b * v t i - u t i)) t) := by
  intro v u
  have hz0 : HasDerivAt (fun s ↦ z s 0)
      (dBar * z t 0 - z t 1 + g * H * lam * z (t - Δ) 0) t := by
    have h0 := hasDerivAt_pi.mp hz 0
    rw [modalSubsystem_rhs_zero] at h0
    exact h0
  have hz1 : HasDerivAt (fun s ↦ z s 1) (a * (b * z t 0 - z t 1)) t := by
    have h1 := hasDerivAt_pi.mp hz 1
    rw [modalSubsystem_rhs_one] at h1
    exact h1
  refine ⟨fun i ↦ (hz0.mul_const (w i)).congr_deriv ?_,
      fun i ↦ (hz1.mul_const (w i)).congr_deriv ?_⟩
  · dsimp only [v, u]
    rw [sum_mul_eigenvec hWw]
    ring
  · dsimp only [v, u]
    ring

/-- **Modal Decoupling (Coupled Delayed System to Subsystem)**: for a nonzero eigenvector
$W w = \lambda w$ ($\exists i_0, w_{i_0} \ne 0$), if $v_i(s) = z_0(s) w_i$ and
$u_i(s) = z_1(s) w_i$ solve the coupled $N$-bearer delayed linearised system at $t$, then
$z(t) \in \mathbb{R}^2$ solves the reduced $2 \times 2$ delayed modal subsystem with gain
$k_\ell = g H \lambda$. -/
theorem modalSubsystem_of_coupledDelayedLinearised {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} {lam dBar a b g H Δ t : ℝ} (hWw : W *ᵥ w = lam • w)
    (hw : ∃ i₀, w i₀ ≠ 0) {z : ℝ → Fin 2 → ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ z s 0 * w i)
      (dBar * (z t 0 * w i) - z t 1 * w i + g * H * ∑ j, W i j * (z (t - Δ) 0 * w j)) t)
    (hu : ∀ i, HasDerivAt (fun s ↦ z s 1 * w i)
      (a * (b * (z t 0 * w i) - z t 1 * w i)) t) :
    HasDerivAt z
      (localJacobian dBar a b *ᵥ z t + (g * H * lam) • (inputProjMatrix *ᵥ z (t - Δ))) t := by
  obtain ⟨i₀, hw0⟩ := hw
  have hz0 : HasDerivAt (fun s ↦ z s 0)
      (dBar * z t 0 - z t 1 + g * H * lam * z (t - Δ) 0) t := by
    have hdiv := (hv i₀).div_const (w i₀)
    have hfn : (fun s ↦ z s 0 * w i₀ / w i₀) = fun s ↦ z s 0 :=
      funext fun s ↦ mul_div_cancel_right₀ (z s 0) hw0
    rw [hfn] at hdiv
    refine hdiv.congr_deriv ?_
    rw [sum_mul_eigenvec hWw]
    field_simp [hw0]
  have hz1 : HasDerivAt (fun s ↦ z s 1) (a * (b * z t 0 - z t 1)) t := by
    have hdiv := (hu i₀).div_const (w i₀)
    have hfn : (fun s ↦ z s 1 * w i₀ / w i₀) = fun s ↦ z s 1 :=
      funext fun s ↦ mul_div_cancel_right₀ (z s 1) hw0
    rw [hfn] at hdiv
    refine hdiv.congr_deriv ?_
    field_simp [hw0]
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  match k with
  | 0 => exact hz0.congr_deriv (modalSubsystem_rhs_zero dBar a b (g * H * lam) (z t) (z (t -
    Δ))).symm
  | 1 => exact hz1.congr_deriv (modalSubsystem_rhs_one dBar a b (g * H * lam) (z t) (z (t -
    Δ))).symm

/-- **Bidirectional Modal Decoupling Equivalence**: for a nonzero eigenpair $W w = \lambda w$
($\exists i_0, w_{i_0} \ne 0$), the coupled $N$-bearer delayed linearised system along the modal
ansatz $v_i(s) = z_0(s) w_i$, $u_i(s) = z_1(s) w_i$ holds if and only if $z$ satisfies the
$2 \times 2$ delayed modal subsystem $\dot{z}(t) = J_{\mathrm{loc}} z(t) +
g H \lambda E z(t - \Delta)$. -/
theorem modalDecoupling_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ}
    {lam dBar a b g H Δ t : ℝ} (hWw : W *ᵥ w = lam • w) (hw : ∃ i₀, w i₀ ≠ 0)
    (z : ℝ → Fin 2 → ℝ) :
    let v : ℝ → Fin N → ℝ := fun s i ↦ z s 0 * w i
    let u : ℝ → Fin N → ℝ := fun s i ↦ z s 1 * w i
    ((∀ i, HasDerivAt (fun s ↦ v s i)
        (dBar * v t i - u t i + g * H * ∑ j, W i j * v (t - Δ) j) t) ∧
      (∀ i, HasDerivAt (fun s ↦ u s i) (a * (b * v t i - u t i)) t)) ↔
      HasDerivAt z
        (localJacobian dBar a b *ᵥ z t + (g * H * lam) • (inputProjMatrix *ᵥ z (t - Δ))) t :=
  ⟨fun ⟨hv, hu⟩ ↦ modalSubsystem_of_coupledDelayedLinearised hWw hw hv hu,
    coupledDelayedLinearised_of_modalSubsystem hWw⟩

/-- At zero delay $\Delta = 0$, the modal subsystem right-hand side collapses to multiplication by
`closedLoopZeroDelayMatrix dBar a b k`. -/
theorem modalSubsystem_rhs_zero_delay (dBar a b k : ℝ) (x : Fin 2 → ℝ) :
    localJacobian dBar a b *ᵥ x + k • (inputProjMatrix *ᵥ x) =
      closedLoopZeroDelayMatrix dBar a b k *ᵥ x := by
  rw [closedLoopZeroDelayMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- **Zero-Delay Modal Collapse**: at $\Delta = 0$ and for a nonzero eigenpair $W w = \lambda w$,
the coupled $N$-bearer zero-delay linearised system along $v_i(s) = z_0(s) w_i$,
$u_i(s) = z_1(s) w_i$ is equivalent to the autonomous $2 \times 2$ ODE
$\dot{z}(t) = A_0(g H \lambda)\, z(t)$ with $A_0 = \mathrm{closedLoopZeroDelayMatrix}$. -/
theorem modalDecoupling_zero_delay_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ}
    {lam dBar a b g H t : ℝ} (hWw : W *ᵥ w = lam • w) (hw : ∃ i₀, w i₀ ≠ 0)
    (z : ℝ → Fin 2 → ℝ) :
    let v : ℝ → Fin N → ℝ := fun s i ↦ z s 0 * w i
    let u : ℝ → Fin N → ℝ := fun s i ↦ z s 1 * w i
    ((∀ i, HasDerivAt (fun s ↦ v s i)
        (dBar * v t i - u t i + g * H * ∑ j, W i j * v t j) t) ∧
      (∀ i, HasDerivAt (fun s ↦ u s i) (a * (b * v t i - u t i)) t)) ↔
      HasDerivAt z (closedLoopZeroDelayMatrix dBar a b (g * H * lam) *ᵥ z t) t := by
  have h := modalDecoupling_iff hWw hw z (dBar := dBar) (a := a) (b := b)
    (g := g) (H := H) (Δ := 0) (t := t)
  rw [sub_zero, modalSubsystem_rhs_zero_delay] at h
  exact h

/-! ### Section 2: Delay-Aware Characteristic Equation, Envelope, and Spectral Margin -/

/-- Complex delay-characteristic matrix
$M(s, \Delta) = s I_2 - J_{\mathrm{loc}} - k e^{-s \Delta} E$ for a feedback loop with input delay
$\Delta$ on the membrane potential channel. -/
@[expose] noncomputable def delayCharMatrix (dBar a b k Δ : ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (localJacobian dBar a b).map Complex.ofRealHom -
    ((k : ℂ) * Complex.exp (-s * (Δ : ℂ))) • (inputProjMatrix.map Complex.ofRealHom)

/-- Definitional equation for `delayCharMatrix`. -/
lemma delayCharMatrix_def (dBar a b k Δ : ℝ) (s : ℂ) :
    delayCharMatrix dBar a b k Δ s =
      s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (localJacobian dBar a b).map Complex.ofRealHom -
        ((k : ℂ) * Complex.exp (-s * (Δ : ℂ))) • (inputProjMatrix.map Complex.ofRealHom) := rfl

/-- At zero delay $\Delta = 0$, `delayCharMatrix` coincides with $s I_2 - A_0$. -/
@[simp, grind =] theorem delayCharMatrix_zero_delay (dBar a b k : ℝ) (s : ℂ) :
    delayCharMatrix dBar a b k 0 s =
      s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (closedLoopZeroDelayMatrix dBar a b k).map Complex.ofRealHom := by
  ext i j
  simp [delayCharMatrix_def, closedLoopZeroDelayMatrix_def, sub_sub]

/-- Delay-characteristic quasipolynomial
$\det(s I_2 - J_{\mathrm{loc}} - k e^{-s \Delta} E)$. -/
@[expose] noncomputable def delayCharDet (dBar a b k Δ : ℝ) (s : ℂ) : ℂ :=
  (delayCharMatrix dBar a b k Δ s).det

/-- Definitional equation for `delayCharDet`. -/
lemma delayCharDet_def (dBar a b k Δ : ℝ) (s : ℂ) :
    delayCharDet dBar a b k Δ s = (delayCharMatrix dBar a b k Δ s).det := rfl

/-- At zero delay $\Delta = 0$, `delayCharDet` reduces to `charQuadraticZeroDelay`. -/
@[simp, grind =] theorem delayCharDet_zero_delay (dBar a b k : ℝ) (s : ℂ) :
    delayCharDet dBar a b k 0 s = charQuadraticZeroDelay dBar a b k s := by
  rw [delayCharDet_def, delayCharMatrix_zero_delay, det_sub_closedLoopZeroDelayMatrix]

/-- Explicit closed-form expansion of the delay-characteristic determinant:
$\det(s I_2 - J_{\mathrm{loc}} - k e^{-s \Delta} E) =
(s - \bar{d} - k e^{-s \Delta})(s + a) + a b$. -/
theorem delayCharDet_eq (dBar a b k Δ : ℝ) (s : ℂ) :
    delayCharDet dBar a b k Δ s =
      (s - (dBar : ℂ) - (k : ℂ) * Complex.exp (-s * (Δ : ℂ))) * (s + (a : ℂ)) +
        ((a * b : ℝ) : ℂ) := by
  rw [delayCharDet_def, delayCharMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    smul_eq_mul, mul_one, Matrix.map_apply, Complex.ofRealHom_eq_coe, localJacobian_zero_zero,
    localJacobian_zero_one, localJacobian_one_zero, localJacobian_one_one,
    inputProjMatrix_zero_zero, inputProjMatrix_zero_one, inputProjMatrix_one_zero,
    inputProjMatrix_one_one, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
    mul_zero, Complex.ofReal_zero, sub_zero, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Real part of the imaginary-axis boundary condition $\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}}
- k e^{-\mathrm{i}\omega \Delta} E)$:
$a (b - \bar{d}) - \omega^2 - k (a \cos(\omega \Delta) + \omega \sin(\omega \Delta))$. -/
@[expose] noncomputable def delayBoundaryReal (dBar a b k Δ ω : ℝ) : ℝ :=
  a * (b - dBar) - ω ^ 2 - k * (a * Real.cos (ω * Δ) + ω * Real.sin (ω * Δ))

/-- Definitional equation for `delayBoundaryReal`. -/
lemma delayBoundaryReal_def (dBar a b k Δ ω : ℝ) :
    delayBoundaryReal dBar a b k Δ ω =
      a * (b - dBar) - ω ^ 2 - k * (a * Real.cos (ω * Δ) + ω * Real.sin (ω * Δ)) := rfl

/-- Imaginary part of the imaginary-axis boundary condition
$\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}} - k e^{-\mathrm{i}\omega \Delta} E)$:
$\omega (a - \bar{d}) - k (\omega \cos(\omega \Delta) - a \sin(\omega \Delta))$. -/
@[expose] noncomputable def delayBoundaryImag (dBar a k Δ ω : ℝ) : ℝ :=
  ω * (a - dBar) - k * (ω * Real.cos (ω * Δ) - a * Real.sin (ω * Δ))

/-- Definitional equation for `delayBoundaryImag`. -/
lemma delayBoundaryImag_def (dBar a k Δ ω : ℝ) :
    delayBoundaryImag dBar a k Δ ω =
      ω * (a - dBar) - k * (ω * Real.cos (ω * Δ) - a * Real.sin (ω * Δ)) := rfl

/-- Evaluation of the real part of `delayCharDet` along the imaginary axis
$s = \mathrm{i}\omega$. -/
theorem re_delayCharDet_mul_I (dBar a b k Δ ω : ℝ) :
    (delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I)).re =
      delayBoundaryReal dBar a b k Δ ω := by
  rw [delayCharDet_eq, delayBoundaryReal_def]
  have hexp : -(↑ω * Complex.I) * (↑Δ : ℂ) = ((-(ω * Δ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Evaluation of the imaginary part of `delayCharDet` along the imaginary axis
$s = \mathrm{i}\omega$. -/
theorem im_delayCharDet_mul_I (dBar a b k Δ ω : ℝ) :
    (delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I)).im =
      delayBoundaryImag dBar a k Δ ω := by
  rw [delayCharDet_eq, delayBoundaryImag_def]
  have hexp : -(↑ω * Complex.I) * (↑Δ : ℂ) = ((-(ω * Δ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, Real.sin_neg]
  ring

/-- The imaginary-axis characteristic equation $\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}}
- k e^{-\mathrm{i}\omega \Delta} E) = 0$ holds if and only if both real boundary equations
`delayBoundaryReal` and `delayBoundaryImag` vanish simultaneously. -/
theorem delayCharDet_imagAxis_eq_zero_iff (dBar a b k Δ ω : ℝ) :
    delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I) = 0 ↔
      delayBoundaryReal dBar a b k Δ ω = 0 ∧ delayBoundaryImag dBar a k Δ ω = 0 := by
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, re_delayCharDet_mul_I,
    im_delayCharDet_mul_I]

/-- Zero-delay crossing frequency $\omega_0 = \sqrt{a (b - a)}$ for $a \le b$ and $0$ for
$b < a$. -/
@[expose] noncomputable def omegaZero (a b : ℝ) : ℝ :=
  if a ≤ b then Real.sqrt (a * (b - a)) else 0

/-- Definitional equation for `omegaZero`. -/
lemma omegaZero_def (a b : ℝ) :
    omegaZero a b = if a ≤ b then Real.sqrt (a * (b - a)) else 0 := rfl

/-- `omegaZero` is always non-negative. -/
theorem omegaZero_nonneg (a b : ℝ) : 0 ≤ omegaZero a b := by
  rw [omegaZero_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- In the oscillatory regime $a \le b$, `omegaZero` equals $\sqrt{a (b - a)}$. -/
theorem omegaZero_of_le {a b : ℝ} (hab : a ≤ b) :
    omegaZero a b = Real.sqrt (a * (b - a)) := by
  rw [omegaZero_def]
  split_ifs
  rfl

/-- In the non-oscillatory regime $b < a$, `omegaZero` vanishes. -/
theorem omegaZero_eq_zero_of_lt {a b : ℝ} (hba : b < a) :
    omegaZero a b = 0 := by
  rw [omegaZero_def]
  split_ifs with h
  · exact False.elim ((not_le.mpr hba) h)
  · rfl

/-- At $a = b$, the zero-delay crossing frequency `omegaZero` is zero. -/
@[simp, grind =] theorem omegaZero_self (a : ℝ) : omegaZero a a = 0 := by
  rw [omegaZero_of_le le_rfl, sub_self, mul_zero, Real.sqrt_zero]

/-- For $0 \le a \le b$, the square of `omegaZero` equals $a (b - a)$. -/
theorem omegaZero_sq_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (omegaZero a b) ^ 2 = a * (b - a) := by
  rw [omegaZero_of_le hab, Real.sq_sqrt (mul_nonneg ha (sub_nonneg.mpr hab))]

/-- For $0 < a < b$, the zero-delay crossing frequency `omegaZero` is strictly positive. -/
theorem omegaZero_pos_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < omegaZero a b := by
  rw [omegaZero_of_le hab.le]
  exact Real.sqrt_pos.mpr (mul_pos ha (sub_pos.mpr hab))

/-- At zero delay $\Delta = 0$, the critical gain $k = k_\star(0, \bar{d}, a, b)$ and frequency
$\omega = \omega_0(a, b)$ satisfy the real boundary equation `delayBoundaryReal = 0`. -/
theorem delayBoundaryReal_zero_delay_kStarZero_omegaZero {a : ℝ} (ha : 0 ≤ a) (dBar b : ℝ) :
    delayBoundaryReal dBar a b (kStarZero dBar a b) 0 (omegaZero a b) = 0 := by
  rw [delayBoundaryReal_def, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  by_cases hab : a ≤ b
  · rw [kStarZero_eq_sub_left_of_le hab, omegaZero_sq_of_le ha hab]
    ring
  · have hba : b < a := not_le.mp hab
    rw [kStarZero_eq_sub_right_of_le hba.le, omegaZero_eq_zero_of_lt hba]
    ring

/-- At zero delay $\Delta = 0$, the critical gain $k = k_\star(0, \bar{d}, a, b)$ and frequency
$\omega = \omega_0(a, b)$ satisfy the imaginary boundary equation `delayBoundaryImag = 0`. -/
theorem delayBoundaryImag_zero_delay_kStarZero_omegaZero (dBar a b : ℝ) :
    delayBoundaryImag dBar a (kStarZero dBar a b) 0 (omegaZero a b) = 0 := by
  rw [delayBoundaryImag_def, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
  by_cases hab : a ≤ b
  · rw [kStarZero_eq_sub_left_of_le hab]
    ring
  · have hba : b < a := not_le.mp hab
    rw [omegaZero_eq_zero_of_lt hba]
    ring

/-- **Zero-Delay Critical Crossing Identity**: for any $a \ge 0$ and $\bar{d}, b \in \mathbb{R}$,
the zero-delay critical pair $(k_\star(0), \omega_0)$ is an exact imaginary-axis root of the delay
characteristic equation at $\Delta = 0$. -/
theorem delayCharDet_zero_delay_kStarZero_omegaZero {a : ℝ} (ha : 0 ≤ a) (dBar b : ℝ) :
    delayCharDet dBar a b (kStarZero dBar a b) 0 ((omegaZero a b : ℂ) * Complex.I) = 0 := by
  rw [delayCharDet_imagAxis_eq_zero_iff]
  exact ⟨delayBoundaryReal_zero_delay_kStarZero_omegaZero ha dBar b,
    delayBoundaryImag_zero_delay_kStarZero_omegaZero dBar a b⟩

/-- First-order Padé delay-threshold approximation
$k_{\star,\mathrm{Pade}}(\Delta) = \frac{k_0}{1 + (\Delta / 2)\,\omega_0}$. -/
@[expose] noncomputable def kStarPade (k0 ω0 Δ : ℝ) : ℝ :=
  k0 / (1 + (Δ / 2) * ω0)

/-- Definitional equation for `kStarPade`. -/
lemma kStarPade_def (k0 ω0 Δ : ℝ) :
    kStarPade k0 ω0 Δ = k0 / (1 + (Δ / 2) * ω0) := rfl

/-- At zero delay $\Delta = 0$, `kStarPade` recovers $k_0$. -/
@[simp, grind =] theorem kStarPade_zero (k0 ω0 : ℝ) : kStarPade k0 ω0 0 = k0 := by
  simp [kStarPade_def]

/-- Positivity of `kStarPade` for $k_0 > 0$, $\omega_0 \ge 0$, and $\Delta \ge 0$. -/
theorem kStarPade_pos {k0 ω0 Δ : ℝ} (hk0 : 0 < k0) (hω0 : 0 ≤ ω0) (hΔ : 0 ≤ Δ) :
    0 < kStarPade k0 ω0 Δ := by
  rw [kStarPade_def]
  exact div_pos hk0 (by positivity)

/-- `kStarPade` is bounded above by $k_0$ for $k_0 \ge 0$, $\omega_0 \ge 0$, and $\Delta \ge 0$. -/
theorem kStarPade_le_self {k0 ω0 Δ : ℝ} (hk0 : 0 ≤ k0) (hω0 : 0 ≤ ω0) (hΔ : 0 ≤ Δ) :
    kStarPade k0 ω0 Δ ≤ k0 := by
  rw [kStarPade_def]
  have hprod : 0 ≤ (Δ / 2) * ω0 := by positivity
  exact div_le_self hk0 (by linarith)

/-- For $k_0 \ge 0$, $\tau_{\mathrm{ctrl}} > 0$, and $\Delta \ge 0$, the delay envelope satisfies
$k_\star(\Delta) \le k_0$. -/
theorem kStarEnvelope_le_self {k0 τCtrl Δ : ℝ} (hk0 : 0 ≤ k0) (hτ : 0 < τCtrl) (hΔ : 0 ≤ Δ) :
    kStarEnvelope k0 τCtrl Δ ≤ k0 := by
  rw [kStarEnvelope_def]
  have hexp : Real.exp (-Δ / τCtrl) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) hτ.le
  exact mul_le_of_le_one_right hk0 hexp

/-- For $k_0 > 0$, $\tau_{\mathrm{ctrl}} > 0$, and $\Delta \ge 0$, the delay envelope satisfies
$k_\star(\Delta) = k_0$ if and only if $\Delta = 0$. -/
theorem kStarEnvelope_eq_self_iff {k0 τCtrl Δ : ℝ} (hk0 : 0 < k0) (hτ : 0 < τCtrl)
    (hΔ : 0 ≤ Δ) : kStarEnvelope k0 τCtrl Δ = k0 ↔ Δ = 0 := by
  rw [kStarEnvelope_def]
  constructor
  · intro h
    have hexp : Real.exp (-Δ / τCtrl) = 1 :=
      mul_left_cancel₀ hk0.ne' (by linarith)
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hexp
    rcases hexp with hneg | hτ0
    · exact neg_eq_zero.mp hneg
    · exact False.elim (hτ.ne' hτ0)
  · rintro rfl
    simp

/-- For $k_0 > 0$, $\tau_{\mathrm{ctrl}} > 0$, and strictly positive delay $\Delta > 0$, the delay
envelope is strictly smaller than the zero-delay threshold $k_0$. -/
theorem kStarEnvelope_lt_self {k0 τCtrl Δ : ℝ} (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ : 0 < Δ) :
    kStarEnvelope k0 τCtrl Δ < k0 :=
  (kStarEnvelope_le_self hk0.le hτ hΔ.le).lt_of_ne
    ((kStarEnvelope_eq_self_iff hk0 hτ hΔ.le).not.mpr hΔ.ne')

/-- The calibrated delay envelope $\Delta \mapsto k_\star(\Delta)$ is strictly antitone on
$[0, \infty)$ whenever $k_0 > 0$ and $\tau_{\mathrm{ctrl}} > 0$. -/
theorem strictAntiOn_kStarEnvelope {k0 τCtrl : ℝ} (hk0 : 0 < k0) (hτ : 0 < τCtrl) :
    StrictAntiOn (kStarEnvelope k0 τCtrl) (Set.Ici 0) := by
  intro Δ₁ _ Δ₂ _ hlt
  rw [kStarEnvelope_def, kStarEnvelope_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hk0
  exact div_lt_div_of_pos_right (neg_lt_neg hlt) hτ

/-- The first-order Padé approximation `kStarPade k0 ω0` has derivative $-k_0 \omega_0 / 2$ at
$\Delta = 0$. -/
theorem hasDerivAt_kStarPade_zero (k0 ω0 : ℝ) :
    HasDerivAt (kStarPade k0 ω0) (-k0 * ω0 / 2) 0 := by
  unfold kStarPade
  have hdenom : HasDerivAt (fun Δ : ℝ ↦ 1 + (Δ / 2) * ω0) (0 + (1 / 2) * ω0) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const ω0)
  have hdiv := (hasDerivAt_const (0 : ℝ) k0).div hdenom (by ring_nf; exact one_ne_zero)
  convert hdiv using 1
  ring

/-- With the calibrated time constant $\tau_{\mathrm{ctrl}} = 2 / \omega_0$ ($\omega_0 \ne 0$), the
exponential delay envelope `kStarEnvelope k0 (2 / ω0)` has derivative $-k_0 \omega_0 / 2$ at
$\Delta = 0$. -/
theorem hasDerivAt_kStarEnvelope_zero (k0 : ℝ) {ω0 : ℝ} (hω0 : ω0 ≠ 0) :
    HasDerivAt (kStarEnvelope k0 (2 / ω0)) (-k0 * ω0 / 2) 0 := by
  have hfn : kStarEnvelope k0 (2 / ω0) = fun Δ : ℝ ↦ k0 * Real.exp (-Δ / (2 / ω0)) :=
    funext fun Δ ↦ kStarEnvelope_def k0 (2 / ω0) Δ
  rw [hfn]
  have hlin : HasDerivAt (fun Δ : ℝ ↦ -Δ / (2 / ω0)) (-1 / (2 / ω0)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg).div_const (2 / ω0)
  have hexp := (hlin.exp).const_mul k0
  convert hexp using 1
  simp only [neg_zero, zero_div, Real.exp_zero]
  field_simp [hω0]

/-- **Padé-Matched Slope Calibration**: fitting $\tau_{\mathrm{ctrl}} = 2 / \omega_0$ matches the
slope at $\Delta = 0$ of the exponential delay envelope `kStarEnvelope` to that of the first-order
Padé approximation `kStarPade`. -/
theorem deriv_kStarEnvelope_zero_eq_deriv_kStarPade_zero (k0 : ℝ) {ω0 : ℝ} (hω0 : ω0 ≠ 0) :
    deriv (kStarEnvelope k0 (2 / ω0)) 0 = deriv (kStarPade k0 ω0) 0 := by
  rw [(hasDerivAt_kStarEnvelope_zero k0 hω0).deriv, (hasDerivAt_kStarPade_zero k0 ω0).deriv]

/-- For $k_0 \ge 0$, $\omega_0 > 0$, and $\Delta \ge 0$, the calibrated exponential envelope with
$\tau_{\mathrm{ctrl}} = 2 / \omega_0$ is a conservative lower envelope for the first-order Padé
approximation: $k_\star(\Delta) \le k_{\star,\mathrm{Pade}}(\Delta)$. -/
theorem kStarEnvelope_le_kStarPade {k0 ω0 Δ : ℝ} (hk0 : 0 ≤ k0) (hω0 : 0 < ω0) (hΔ : 0 ≤ Δ) :
    kStarEnvelope k0 (2 / ω0) Δ ≤ kStarPade k0 ω0 Δ := by
  rw [kStarEnvelope_def, kStarPade_def]
  have hpos : 0 < 1 + (Δ / 2) * ω0 := by positivity
  have hexp_eq : Real.exp (-Δ / (2 / ω0)) = (Real.exp ((Δ / 2) * ω0))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    field_simp [hω0.ne']
  rw [hexp_eq, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hk0
  have hle : 1 + (Δ / 2) * ω0 ≤ Real.exp ((Δ / 2) * ω0) := by
    linarith [Real.add_one_le_exp ((Δ / 2) * ω0)]
  exact inv_anti₀ hpos hle

/-- Non-negativity of `perronFeedbackGain` for $g \ge 0$ and $H \ge 0$. -/
theorem perronFeedbackGain_nonneg {N : ℕ} {g H : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H)
    (W : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ perronFeedbackGain g H W := by
  rw [perronFeedbackGain_def]
  exact mul_nonneg (mul_nonneg hg hH) W.realSpectralRadius_nonneg

/-- **Perron–Frobenius Eigenpair Existence for Interference Matrices**: every entrywise
non-negative $N \times N$ interference matrix $W$ ($N \ge 1$) admits a nonzero entrywise
non-negative eigenvector $v \in \mathbb{R}^N$ with eigenvalue equal to its spectral radius
$\rho(W) = W.\mathrm{realSpectralRadius}$. -/
theorem exists_perron_eigenpair_of_nonneg {N : ℕ} [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) :
    ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ W *ᵥ v = W.realSpectralRadius • v := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hWv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hW
  have hr_eq : W.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (W.map Complex.ofReal)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  exact ⟨v, hv0, hv_ne, hr_eq ▸ hWv⟩

/-- For any entrywise non-negative interference matrix $W$ and any real eigenpair $(\lambda, v)$
with $v \ne 0$ and $W v = \lambda v$, the eigenvalue satisfies $|\lambda| \le \rho(W)$. -/
theorem abs_eigenvalue_le_realSpectralRadius_of_nonneg {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {lam : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0) (hWv : W *ᵥ v = lam • v) :
    |lam| ≤ W.realSpectralRadius := by
  let y : Fin N → ℝ := fun i ↦ |v i|
  have hy : 0 ≤ y := fun i ↦ abs_nonneg (v i)
  have hy0 : y ≠ 0 := by
    intro h
    apply hv
    ext i
    exact abs_eq_zero.mp (congr_fun h i)
  have hle : |lam| • y ≤ W *ᵥ y := fun i ↦ by
    calc (|lam| • y) i = |lam| * |v i| := rfl
      _ = |lam * v i| := (abs_mul lam (v i)).symm
      _ = |(W *ᵥ v) i| := by rw [hWv, Pi.smul_apply, smul_eq_mul]
      _ = |∑ j : Fin N, W i j * v j| := rfl
      _ ≤ ∑ j : Fin N, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, W i j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hW i j)]
      _ = (W *ᵥ y) i := rfl
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hW hy hy0 hle
  have hρ : spectralRadius ℂ (W.map (↑) : Matrix (Fin N) (Fin N) ℂ) =
      ENNReal.ofReal W.realSpectralRadius := W.ofReal_realSpectralRadius_eq.symm
  rw [hρ, ENNReal.ofReal_le_ofReal_iff W.realSpectralRadius_nonneg] at hspec
  exact hspec

/-- For an entrywise non-negative interference matrix $W$, any real modal eigenvalue $\lambda$
($W v = \lambda v$, $v \ne 0$), and non-negative gains $g, H \ge 0$, the modal feedback gain
$k_\ell = g H \lambda$ is bounded above by the Perron-mode feedback gain $g H \rho(W)$. -/
theorem modalFeedbackGain_le_perronFeedbackGain {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {g H lam : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H) {v : Fin N → ℝ}
    (hv : v ≠ 0) (hWv : W *ᵥ v = lam • v) :
    g * H * lam ≤ perronFeedbackGain g H W := by
  rw [perronFeedbackGain_def]
  have hlam : lam ≤ W.realSpectralRadius :=
    (le_abs_self lam).trans (abs_eigenvalue_le_realSpectralRadius_of_nonneg hW hv hWv)
  exact mul_le_mul_of_nonneg_left hlam (mul_nonneg hg hH)

/-- **Perron-Mode Spectral Margin Domination**: for an entrywise non-negative interference matrix
$W$ and non-negative gains $g, H \ge 0$, the Perron-mode spectral margin
$\delta = k_\star - g H \rho(W)$ is a uniform lower bound on the modal stability margin
$k_\star - g H \lambda$ of every real eigenmode $(\lambda, v)$ of $W$. -/
theorem spectralMargin_le_modalMargin {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {kStar g H lam : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H) {v : Fin N → ℝ}
    (hv : v ≠ 0) (hWv : W *ᵥ v = lam • v) :
    spectralMargin kStar g H W ≤ kStar - g * H * lam := by
  rw [spectralMargin_def]
  exact sub_le_sub_left (modalFeedbackGain_le_perronFeedbackGain hW hg hH hv hWv) kStar

private lemma toEuclideanCLM_map_ofReal_norm_le {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ := by
  let TR := Matrix.toEuclideanCLM (𝕜 := ℝ) W
  let TC := Matrix.toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom)
  refine ContinuousLinearMap.opNorm_le_bound TC (norm_nonneg TR) fun z ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    change (z.ofLp j).re * (z.ofLp j).re + (z.ofLp j).im * (z.ofLp j).im =
      (z.ofLp j).re ^ 2 + (z.ofLp j).im ^ 2
    ring
  have hTC_sq : ‖TC z‖ ^ 2 = ‖TR x‖ ^ 2 + ‖TR y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ((TC z).ofLp i).re = (TR x).ofLp i := by
      change (((W.map Complex.ofRealHom) *ᵥ z.ofLp) i).re = (W *ᵥ x.ofLp) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    have him : ((TC z).ofLp i).im = (TR y).ofLp i := by
      change (((W.map Complex.ofRealHom) *ᵥ z.ofLp) i).im = (W *ᵥ y.ofLp) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rfl
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    ring
  have hx_bd : ‖TR x‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm x) 2
  have hy_bd : ‖TR y‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm y) 2
  rw [hTC_sq, hz_sq]
  linarith

/-- **Euclidean Operator-Norm Bound on Spectral Radius (Remark 1)**: for any real interference
matrix $W \in \mathbb{R}^{N \times N}$, the spectral radius is bounded above by the Euclidean
($\ell^2$) operator norm:
$\rho(W) \le \|W\|_2 = \|\mathrm{toEuclideanCLM}_\mathbb{R}(W)\|$. -/
theorem realSpectralRadius_le_toEuclideanCLM_norm {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    W.realSpectralRadius ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ := by
  let WC : Matrix (Fin N) (Fin N) ℂ := W.map Complex.ofRealHom
  let TC := Matrix.toEuclideanCLM (𝕜 := ℂ) WC
  have hspec : spectralRadius ℂ WC = spectralRadius ℂ TC := by
    classical
    have hsp : spectrum ℂ TC = spectrum ℂ WC :=
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv WC
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hsp]
  have hle : spectralRadius ℂ WC ≤ (‖TC‖₊ : ENNReal) := by
    rw [hspec, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hnorm : ‖μ‖ ≤ ‖TC‖ * ‖(1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))‖ :=
      spectrum.norm_le_norm_mul_of_mem hμ
    have hone : ‖(1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hnn : ‖μ‖ ≤ ‖TC‖ := hnorm.trans (mul_le_of_le_one_right (norm_nonneg TC) hone)
    exact_mod_cast hnn
  have htoReal : (spectralRadius ℂ WC).toReal ≤ ((‖TC‖₊ : NNReal) : ENNReal).toReal :=
    ENNReal.toReal_mono ENNReal.coe_ne_top hle
  rw [← Matrix.realSpectralRadius_def, ENNReal.coe_toReal, coe_nnNorm] at htoReal
  exact htoReal.trans (toEuclideanCLM_map_ofReal_norm_le W)

/-- **Non-Normal Operator-Norm Surrogate Margin Bound (Remark 1)**: for non-negative gains
$g, H \ge 0$, replacing the spectral radius $\rho(W)$ by the Euclidean operator norm
$\|\mathrm{toEuclideanCLM}_\mathbb{R}(W)\| = \|W\|_2$ yields a conservative lower bound on the
global Perron-mode spectral margin:
$k_\star - g H \|W\|_2 \le \mathrm{spectralMargin}(k_\star, g, H, W)$. -/
theorem spectralMargin_opNorm_le_spectralMargin {N : ℕ} {kStar g H : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ H) (W : Matrix (Fin N) (Fin N) ℝ) :
    kStar - g * H * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ≤ spectralMargin kStar g H W := by
  rw [spectralMargin_def, perronFeedbackGain_def]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (realSpectralRadius_le_toEuclideanCLM_norm W) (mul_nonneg hg hH))
    kStar

/-- **Positivity Under Non-Normal Operator-Norm Surrogate (Remark 1)**: if $g, H \ge 0$ and the
operator-norm surrogate margin is strictly positive ($g H \|W\|_2 < k_\star$), then the true
Perron-mode spectral margin is strictly positive:
$0 < \mathrm{spectralMargin}(k_\star, g, H, W)$. -/
theorem spectralMargin_pos_of_opNorm_lt {N : ℕ} {kStar g H : ℝ}
    (hg : 0 ≤ g) (hH : 0 ≤ H) {W : Matrix (Fin N) (Fin N) ℝ}
    (hlt : g * H * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ < kStar) :
    0 < spectralMargin kStar g H W :=
  lt_of_lt_of_le (sub_pos.mpr hlt) (spectralMargin_opNorm_le_spectralMargin hg hH W)

/-! ### Section 3: Effective Delay, Scheduler Headroom, and Sub-Gaussian Tail Proxies -/

/-- Observation delay $\Delta_{\mathrm{obs}}^{(s)}$: zero for `NOS` and `PF`, and
$\phi_{\mathrm{obs}} \Delta_{\mathrm{sig}}$ for `BP`. -/
@[expose] def obsDelay (s : SchedulerKind) (φObs Δsig : ℝ) : ℝ :=
  match s with
  | .BP => φObs * Δsig
  | _ => 0

/-- Definitional equation for `obsDelay`. -/
lemma obsDelay_def (s : SchedulerKind) (φObs Δsig : ℝ) :
    obsDelay s φObs Δsig = match s with | .BP => φObs * Δsig | _ => 0 := rfl

/-- `NOS` carries zero observation lag. -/
@[simp, grind =] lemma obsDelay_NOS (φObs Δsig : ℝ) : obsDelay .NOS φObs Δsig = 0 := rfl

/-- `PF` carries zero observation lag. -/
@[simp, grind =] lemma obsDelay_PF (φObs Δsig : ℝ) : obsDelay .PF φObs Δsig = 0 := rfl

/-- `BP` carries observation lag $\phi_{\mathrm{obs}} \Delta_{\mathrm{sig}}$. -/
@[simp, grind =] lemma obsDelay_BP (φObs Δsig : ℝ) :
    obsDelay .BP φObs Δsig = φObs * Δsig := rfl

/-- Effective control-loop delay
$\Delta_{\mathrm{eff}}^{(s)} = \Delta_{\mathrm{sig}} + \Delta_{\mathrm{obs}}^{(s)} +
\Delta_{\mathrm{DU}}^{(s)}$. -/
@[expose] def effectiveDelay (s : SchedulerKind) (Δsig φObs Δdu : ℝ) : ℝ :=
  Δsig + obsDelay s φObs Δsig + Δdu

/-- Definitional equation for `effectiveDelay`. -/
lemma effectiveDelay_def (s : SchedulerKind) (Δsig φObs Δdu : ℝ) :
    effectiveDelay s Δsig φObs Δdu = Δsig + obsDelay s φObs Δsig + Δdu := rfl

/-- Effective delay for `NOS` is $\Delta_{\mathrm{sig}} + \Delta_{\mathrm{DU}}$. -/
@[simp, grind =] lemma effectiveDelay_NOS (Δsig φObs Δdu : ℝ) :
    effectiveDelay .NOS Δsig φObs Δdu = Δsig + Δdu := by
  simp [effectiveDelay_def]

/-- Effective delay for `PF` is $\Delta_{\mathrm{sig}} + \Delta_{\mathrm{DU}}$. -/
@[simp, grind =] lemma effectiveDelay_PF (Δsig φObs Δdu : ℝ) :
    effectiveDelay .PF Δsig φObs Δdu = Δsig + Δdu := by
  simp [effectiveDelay_def]

/-- Effective delay for `BP` is
$\Delta_{\mathrm{sig}} + \phi_{\mathrm{obs}} \Delta_{\mathrm{sig}} + \Delta_{\mathrm{DU}}$. -/
@[simp, grind =] lemma effectiveDelay_BP (Δsig φObs Δdu : ℝ) :
    effectiveDelay .BP Δsig φObs Δdu = Δsig + φObs * Δsig + Δdu := by
  simp [effectiveDelay_def]

/-- When $\Delta_{\mathrm{sig}} \ge 0$, $\phi_{\mathrm{obs}} \ge 0$, and
$\Delta_{\mathrm{DU}}^{(\mathrm{NOS})} \le \Delta_{\mathrm{DU}}^{(\mathrm{BP})}$, the effective
delay of `NOS` is at most that of `BP`. -/
theorem effectiveDelay_NOS_le_BP {Δsig φObs ΔduNOS ΔduBP : ℝ} (hΔ : 0 ≤ Δsig) (hφ : 0 ≤ φObs)
    (hdu : ΔduNOS ≤ ΔduBP) :
    effectiveDelay .NOS Δsig φObs ΔduNOS ≤ effectiveDelay .BP Δsig φObs ΔduBP := by
  simp only [effectiveDelay_NOS, effectiveDelay_BP]
  linarith [mul_nonneg hφ hΔ]

/-- Effective margin (or timing-induced headroom proxy for `PF` and `BP`)
$\delta^{(s)} = k_\star(\Delta_{\mathrm{eff}}^{(s)}) -
\mathbf{1}_{\{s = \mathrm{NOS}\}}\,g H \rho(W)$. -/
@[expose] noncomputable def effectiveMargin {N : ℕ} (s : SchedulerKind)
    (k0 τCtrl Δsig φObs Δdu g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  kStarEnvelope k0 τCtrl (effectiveDelay s Δsig φObs Δdu) -
    if s = .NOS then perronFeedbackGain g H W else 0

/-- Definitional equation for `effectiveMargin`. -/
lemma effectiveMargin_def {N : ℕ} (s : SchedulerKind)
    (k0 τCtrl Δsig φObs Δdu g H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin s k0 τCtrl Δsig φObs Δdu g H W =
      kStarEnvelope k0 τCtrl (effectiveDelay s Δsig φObs Δdu) -
        if s = .NOS then perronFeedbackGain g H W else 0 := rfl

/-- For `NOS`, `effectiveMargin` equals the closed-loop spectral margin at
$\Delta_{\mathrm{eff}}^{(\mathrm{NOS})} = \Delta_{\mathrm{sig}} + \Delta_{\mathrm{DU}}$. -/
@[simp, grind =] theorem effectiveMargin_NOS {N : ℕ} (k0 τCtrl Δsig φObs Δdu g H : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin .NOS k0 τCtrl Δsig φObs Δdu g H W =
      spectralMargin (kStarEnvelope k0 τCtrl (Δsig + Δdu)) g H W := by
  simp [effectiveMargin_def, spectralMargin_def]

/-- For `PF`, `effectiveMargin` equals the timing headroom
$k_\star(\Delta_{\mathrm{sig}} + \Delta_{\mathrm{DU}})$. -/
@[simp, grind =] theorem effectiveMargin_PF {N : ℕ} (k0 τCtrl Δsig φObs Δdu g H : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin .PF k0 τCtrl Δsig φObs Δdu g H W =
      kStarEnvelope k0 τCtrl (Δsig + Δdu) := by
  simp [effectiveMargin_def]

/-- For `BP`, `effectiveMargin` equals the timing headroom
$k_\star(\Delta_{\mathrm{sig}} + \phi_{\mathrm{obs}} \Delta_{\mathrm{sig}} +
\Delta_{\mathrm{DU}})$. -/
@[simp, grind =] theorem effectiveMargin_BP {N : ℕ} (k0 τCtrl Δsig φObs Δdu g H : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin .BP k0 τCtrl Δsig φObs Δdu g H W =
      kStarEnvelope k0 τCtrl (Δsig + φObs * Δsig + Δdu) := by
  simp [effectiveMargin_def]

/-- Because `BP` incurs both the observation delay penalty
$\phi_{\mathrm{obs}} \Delta_{\mathrm{sig}}$ and higher DU compute spillover
$\Delta_{\mathrm{DU}}^{(\mathrm{BP})} \ge \Delta_{\mathrm{DU}}^{(\mathrm{PF})}$, its effective
margin is bounded above by that of `PF`. -/
theorem effectiveMargin_BP_le_PF {N : ℕ} {k0 τCtrl Δsig φObs ΔduPF ΔduBP g H : ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ : 0 ≤ Δsig) (hφ : 0 ≤ φObs) (hduPF : 0 ≤ ΔduPF)
    (hdu : ΔduPF ≤ ΔduBP) (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin .BP k0 τCtrl Δsig φObs ΔduBP g H W ≤
      effectiveMargin .PF k0 τCtrl Δsig φObs ΔduPF g H W := by
  rw [effectiveMargin_BP, effectiveMargin_PF]
  have hle : Δsig + ΔduPF ≤ Δsig + φObs * Δsig + ΔduBP := by
    linarith [mul_nonneg hφ hΔ]
  exact (strictAntiOn_kStarEnvelope hk0 hτ).antitoneOn
    (by change 0 ≤ Δsig + ΔduPF; linarith)
    (by change 0 ≤ Δsig + φObs * Δsig + ΔduBP; linarith) hle

/-- Normalised mean PRB allocation proxy
$\bar{x}^{(s)} = \min(1, \mathrm{AUC}^{(s)} / (\gamma_{\mathrm{eff}}^{(s)} + \varepsilon))$. -/
@[expose] noncomputable def meanAllocProxy (auc γEff ε : ℝ) : ℝ :=
  min 1 (auc / (γEff + ε))

/-- Definitional equation for `meanAllocProxy`. -/
lemma meanAllocProxy_def (auc γEff ε : ℝ) :
    meanAllocProxy auc γEff ε = min 1 (auc / (γEff + ε)) := rfl

/-- `meanAllocProxy` never exceeds $1$. -/
theorem meanAllocProxy_le_one (auc γEff ε : ℝ) : meanAllocProxy auc γEff ε ≤ 1 :=
  min_le_left _ _

/-- `meanAllocProxy` is strictly positive whenever $\mathrm{AUC} > 0$ and
$\gamma_{\mathrm{eff}} + \varepsilon > 0$. -/
theorem meanAllocProxy_pos {auc γEff ε : ℝ} (hauc : 0 < auc) (hγ : 0 < γEff + ε) :
    0 < meanAllocProxy auc γEff ε := by
  rw [meanAllocProxy_def, lt_min_iff]
  exact ⟨ zero_lt_one, div_pos hauc hγ ⟩

/-- Sub-Gaussian tail exponent proxy
$\theta^{(s)} = \kappa_\theta \delta^{(s)} (\mu_{\min} \bar{x}^{(s)})^2$. -/
@[expose] noncomputable def tailExponentProxy (κθ δ μMin xBar : ℝ) : ℝ :=
  κθ * δ * (μMin * xBar) ^ 2

/-- Definitional equation for `tailExponentProxy`. -/
lemma tailExponentProxy_def (κθ δ μMin xBar : ℝ) :
    tailExponentProxy κθ δ μMin xBar = κθ * δ * (μMin * xBar) ^ 2 := rfl

/-- When $\kappa_\theta > 0$, the margin $\delta > 0$, the service floor $\mu_{\min} > 0$, and the
mean allocation $\bar{x} > 0$, the sub-Gaussian tail exponent proxy $\theta^{(s)}$ is strictly
positive. -/
theorem tailExponentProxy_pos {κθ δ μMin xBar : ℝ} (hκ : 0 < κθ) (hδ : 0 < δ)
    (hμ : 0 < μMin) (hx : 0 < xBar) :
    0 < tailExponentProxy κθ δ μMin xBar := by
  rw [tailExponentProxy_def]
  exact mul_pos (mul_pos hκ hδ) (sq_pos_of_pos (mul_pos hμ hx))

/-- For fixed $\kappa_\theta > 0$, $\mu_{\min} \ne 0$, and $\bar{x} \ne 0$, the tail exponent proxy
is strictly monotone in the spectral margin $\delta$. -/
theorem tailExponentProxy_strictMono {κθ μMin xBar : ℝ} (hκ : 0 < κθ) (hμ : μMin ≠ 0)
    (hx : xBar ≠ 0) :
    StrictMono fun δ : ℝ ↦ tailExponentProxy κθ δ μMin xBar := by
  intro δ₁ δ₂ hlt
  dsimp [tailExponentProxy]
  have hsq : 0 < (μMin * xBar) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hμ hx)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hκ) hsq

/-- Sub-Gaussian delay CCDF proxy $\exp(-\theta \tau^2)$. -/
@[expose] noncomputable def delayTailProxy (θ τ : ℝ) : ℝ :=
  Real.exp (-θ * τ ^ 2)

/-- Definitional equation for `delayTailProxy`. -/
lemma delayTailProxy_def (θ τ : ℝ) : delayTailProxy θ τ = Real.exp (-θ * τ ^ 2) := rfl

/-- At threshold $\tau = 0$, `delayTailProxy` equals $1$. -/
@[simp, grind =] theorem delayTailProxy_zero (θ : ℝ) : delayTailProxy θ 0 = 1 := by
  simp [delayTailProxy_def]

/-- `delayTailProxy` is always strictly positive. -/
theorem delayTailProxy_pos (θ τ : ℝ) : 0 < delayTailProxy θ τ :=
  Real.exp_pos _

/-- For $\theta \ge 0$, `delayTailProxy` is bounded above by $1$. -/
theorem delayTailProxy_le_one {θ : ℝ} (hθ : 0 ≤ θ) (τ : ℝ) : delayTailProxy θ τ ≤ 1 := by
  rw [delayTailProxy_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ τ ^ 2 := sq_nonneg τ
  linarith [mul_nonneg hθ hsq]

/-- For $\theta > 0$, `delayTailProxy` is strictly decreasing in the delay threshold $\tau$ on
$[0, \infty)$. -/
theorem strictAntiOn_delayTailProxy {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (delayTailProxy θ) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ _ hlt
  rw [delayTailProxy_def, delayTailProxy_def, Real.exp_lt_exp]
  have hsq : τ₁ ^ 2 < τ₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hτ₁, abs_of_nonneg (hτ₁.trans hlt.le)]
    exact hlt)
  linarith [mul_lt_mul_of_pos_left hsq hθ]

/-- Sub-Gaussian queue-backlog CCDF proxy $\exp(-\theta x^2 / \varsigma^2)$. -/
@[expose] noncomputable def backlogTailProxy (θ ς x : ℝ) : ℝ :=
  Real.exp (-θ * x ^ 2 / ς ^ 2)

/-- Definitional equation for `backlogTailProxy`. -/
lemma backlogTailProxy_def (θ ς x : ℝ) :
    backlogTailProxy θ ς x = Real.exp (-θ * x ^ 2 / ς ^ 2) := rfl

/-- At backlog threshold $x = 0$, `backlogTailProxy` equals $1$. -/
@[simp, grind =] theorem backlogTailProxy_zero (θ ς : ℝ) : backlogTailProxy θ ς 0 = 1 := by
  simp [backlogTailProxy_def]

/-- `backlogTailProxy` is always strictly positive. -/
theorem backlogTailProxy_pos (θ ς x : ℝ) : 0 < backlogTailProxy θ ς x :=
  Real.exp_pos _

/-- For $\theta \ge 0$, `backlogTailProxy` is bounded above by $1$. -/
theorem backlogTailProxy_le_one {θ : ℝ} (hθ : 0 ≤ θ) (ς x : ℝ) :
    backlogTailProxy θ ς x ≤ 1 := by
  rw [backlogTailProxy_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [mul_nonneg hθ (sq_nonneg x)]) (sq_nonneg ς)

/-- For $\theta > 0$ and scale $\varsigma \ne 0$, `backlogTailProxy` is strictly decreasing in the
backlog threshold $x$ on $[0, \infty)$. -/
theorem strictAntiOn_backlogTailProxy {θ ς : ℝ} (hθ : 0 < θ) (hς : ς ≠ 0) :
    StrictAntiOn (backlogTailProxy θ ς) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ _ hlt
  rw [backlogTailProxy_def, backlogTailProxy_def, Real.exp_lt_exp]
  have hsq : x₁ ^ 2 < x₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hx₁, abs_of_nonneg (hx₁.trans hlt.le)]
    exact hlt)
  have hnum : -θ * x₂ ^ 2 < -θ * x₁ ^ 2 := by linarith [mul_lt_mul_of_pos_left hsq hθ]
  exact div_lt_div_of_pos_right hnum (sq_pos_of_ne_zero hς)

/-! ### Section 4: Early-Warning Synchrony Signal, DU Slotting Bound, and Gain Calibration -/

/-- Kuramoto-type phase order parameter
$R = \frac{1}{N} \left|\sum_{i=1}^N e^{\mathrm{i} \phi_i}\right|$ measuring cross-cell spike-train
phase synchrony as an overload early-warning signal. -/
@[expose] noncomputable def kuramotoOrderParam {N : ℕ} (φ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ i : Fin N, Complex.exp ((φ i : ℂ) * Complex.I)‖

/-- Definitional equation for `kuramotoOrderParam`. -/
lemma kuramotoOrderParam_def {N : ℕ} (φ : Fin N → ℝ) :
    kuramotoOrderParam φ =
      (1 / (N : ℝ)) * ‖∑ i : Fin N, Complex.exp ((φ i : ℂ) * Complex.I)‖ := rfl

/-- `kuramotoOrderParam` is always non-negative. -/
theorem kuramotoOrderParam_nonneg {N : ℕ} (φ : Fin N → ℝ) :
    0 ≤ kuramotoOrderParam φ := by
  rw [kuramotoOrderParam_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _)

/-- `kuramotoOrderParam` is bounded above by $1$ for any phase vector $\phi \in \mathbb{R}^N$. -/
theorem kuramotoOrderParam_le_one {N : ℕ} (φ : Fin N → ℝ) :
    kuramotoOrderParam φ ≤ 1 := by
  rw [kuramotoOrderParam_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ‖∑ i : Fin N, Complex.exp ((φ i : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
      calc ‖∑ i : Fin N, Complex.exp ((φ i : ℂ) * Complex.I)‖
          ≤ ∑ i : Fin N, ‖Complex.exp ((φ i : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ _i : Fin N, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ Complex.norm_exp_ofReal_mul_I (φ i)
        _ = (N : ℝ) := by simp
    rw [one_div, inv_mul_le_iff₀ hNpos, mul_one]
    exact hsum

/-- Under complete phase locking ($\phi_i = \phi_0$ for all $i \in \{1, \dots, N\}$ with $N \ge 1$),
`kuramotoOrderParam` attains its maximum value $1$. -/
@[simp] theorem kuramotoOrderParam_const {N : ℕ} [NeZero N] (φ₀ : ℝ) :
    kuramotoOrderParam (fun _ : Fin N ↦ φ₀) = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [kuramotoOrderParam_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact one_div_mul_cancel hN

/-- Spectral ($\ell^2$) operator norm $\|J_{\mathrm{loc}} + k E\|_2$ of the zero-delay closed-loop
matrix acting on $\mathbb{R}^2$ equipped with the Euclidean norm. -/
@[expose] noncomputable def closedLoopOpNorm (dBar a b k : ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopZeroDelayMatrix dBar a b k)‖

/-- Definitional equation for `closedLoopOpNorm`. -/
lemma closedLoopOpNorm_def (dBar a b k : ℝ) :
    closedLoopOpNorm dBar a b k =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopZeroDelayMatrix dBar a b k)‖ := rfl

/-- `closedLoopOpNorm` is always non-negative. -/
theorem closedLoopOpNorm_nonneg (dBar a b k : ℝ) : 0 ≤ closedLoopOpNorm dBar a b k :=
  norm_nonneg _

/-- Explicit Euler DU slotting step-size stability upper bound
$h_{\max} = \min\!\left(\frac{1}{L},
\frac{2}{\|J_{\mathrm{loc}} + k E\|_2 + \varepsilon}\right)$, where $L$ is the global local-drift
Lipschitz constant `driftLipConst` and $\|J_{\mathrm{loc}} + k E\|_2$ is the Euclidean operator
norm `closedLoopOpNorm`. -/
@[expose] noncomputable def duStepBound (α κ β χ dBar a b k ε : ℝ) : ℝ :=
  min (1 / driftLipConst α κ β χ a b) (2 / (closedLoopOpNorm dBar a b k + ε))

/-- Definitional equation for `duStepBound`. -/
lemma duStepBound_def (α κ β χ dBar a b k ε : ℝ) :
    duStepBound α κ β χ dBar a b k ε =
      min (1 / driftLipConst α κ β χ a b) (2 / (closedLoopOpNorm dBar a b k + ε)) := rfl

private lemma driftLipConst_pos_of_nonneg {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ)
    (β χ a b : ℝ) : 0 < driftLipConst α κ β χ a b := by
  rw [driftLipConst_apply, lSat_apply]
  have h1 : 0 ≤ (3 * Real.sqrt 3 / 8) * (α / Real.sqrt κ) := by positivity
  have h2 : 0 ≤ |β - χ| := abs_nonneg _
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- Positivity of `duStepBound` for $\alpha \ge 0$, $\kappa > 0$, and safeguard
$\varepsilon > 0$. -/
theorem duStepBound_pos {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (β χ dBar a b k : ℝ) {ε : ℝ}
    (hε : 0 < ε) : 0 < duStepBound α κ β χ dBar a b k ε := by
  rw [duStepBound_def, lt_min_iff]
  have hL : 0 < driftLipConst α κ β χ a b := driftLipConst_pos_of_nonneg hα hκ β χ a b
  have hop : 0 ≤ closedLoopOpNorm dBar a b k := closedLoopOpNorm_nonneg dBar a b k
  exact ⟨one_div_pos.mpr hL, div_pos zero_lt_two (by linarith)⟩

/-- Admissibility predicate for an explicit-Euler DU slot length $h > 0$: requires both the
Lipschitz/operator-norm stability bound $h < \mathrm{duStepBound}$ and the oscillatory sampling
condition $h\,\omega_0 \le 1$ whenever the zero-delay crossing frequency $\omega_0 > 0$. -/
@[expose] def IsAdmissibleDUSlotStep (α κ β χ dBar a b k ε h : ℝ) : Prop :=
  0 < h ∧ h < duStepBound α κ β χ dBar a b k ε ∧ (0 < omegaZero a b → h * omegaZero a b ≤ 1)

/-- Definitional equation for `IsAdmissibleDUSlotStep`. -/
lemma isAdmissibleDUSlotStep_def (α κ β χ dBar a b k ε h : ℝ) :
    IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h =
      (0 < h ∧ h < duStepBound α κ β χ dBar a b k ε ∧
        (0 < omegaZero a b → h * omegaZero a b ≤ 1)) := rfl

/-- Unfolding equivalence for `IsAdmissibleDUSlotStep`. -/
@[simp, grind =] lemma isAdmissibleDUSlotStep_iff (α κ β χ dBar a b k ε h : ℝ) :
    IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h ↔
      0 < h ∧ h < duStepBound α κ β χ dBar a b k ε ∧
        (0 < omegaZero a b → h * omegaZero a b ≤ 1) := Iff.rfl

/-- Every valid parameter regime ($\alpha \ge 0$, $\kappa > 0$, $\varepsilon > 0$) admits a
strictly positive admissible DU slot length $h$. -/
theorem exists_isAdmissibleDUSlotStep {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ)
    (β χ dBar a b k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h := by
  have hb : 0 < duStepBound α κ β χ dBar a b k ε := duStepBound_pos hα hκ β χ dBar a b k hε
  by_cases hω : 0 < omegaZero a b
  · refine ⟨min (duStepBound α κ β χ dBar a b k ε / 2) (1 / omegaZero a b), ?_, ?_, ?_⟩
    · exact lt_min (half_pos hb) (one_div_pos.mpr hω)
    · exact (min_le_left _ _).trans_lt (half_lt_self hb)
    · intro _
      calc min (duStepBound α κ β χ dBar a b k ε / 2) (1 / omegaZero a b) * omegaZero a b
          ≤ (1 / omegaZero a b) * omegaZero a b :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hω.le
        _ = 1 := one_div_mul_cancel hω.ne'
  · refine ⟨duStepBound α κ β χ dBar a b k ε / 2, half_pos hb, half_lt_self hb, ?_⟩
    intro hω'
    exact False.elim (hω hω')

/-- Any admissible DU slot length satisfies the nonlinear Lipschitz step condition $h L < 1$. -/
theorem IsAdmissibleDUSlotStep.mul_lipConst_lt_one {α κ β χ dBar a b k ε h : ℝ}
    (hα : 0 ≤ α) (hκ : 0 < κ) (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) :
    h * driftLipConst α κ β χ a b < 1 := by
  have hL : 0 < driftLipConst α κ β χ a b := driftLipConst_pos_of_nonneg hα hκ β χ a b
  have hlt : h < 1 / driftLipConst α κ β χ a b := (lt_min_iff.mp hh.2.1).1
  exact (lt_div_iff₀ hL).mp hlt

/-- Any admissible DU slot length satisfies the safeguarded linear forward-Euler condition
$h (\|J_{\mathrm{loc}} + k E\|_2 + \varepsilon) < 2$. -/
theorem IsAdmissibleDUSlotStep.mul_opNorm_add_lt_two {α κ β χ dBar a b k ε h : ℝ}
    (hε : 0 < ε) (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) :
    h * (closedLoopOpNorm dBar a b k + ε) < 2 := by
  have hop : 0 ≤ closedLoopOpNorm dBar a b k := closedLoopOpNorm_nonneg dBar a b k
  have hlt : h < 2 / (closedLoopOpNorm dBar a b k + ε) := (lt_min_iff.mp hh.2.1).2
  exact (lt_div_iff₀ (by linarith)).mp hlt

/-- Any admissible DU slot length satisfies the linear forward-Euler operator-norm condition
$h \|J_{\mathrm{loc}} + k E\|_2 < 2$. -/
theorem IsAdmissibleDUSlotStep.mul_opNorm_lt_two {α κ β χ dBar a b k ε h : ℝ}
    (hε : 0 < ε) (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) :
    h * closedLoopOpNorm dBar a b k < 2 := by
  have h2 := hh.mul_opNorm_add_lt_two hε
  have hεh : 0 < h * ε := mul_pos hh.1 hε
  linarith

/-- Any admissible DU slot length satisfies the oscillatory sampling bound $h\,\omega_0 \le 1$
whenever $\omega_0 > 0$. -/
theorem IsAdmissibleDUSlotStep.mul_omegaZero_le_one {α κ β χ dBar a b k ε h : ℝ}
    (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) (hω : 0 < omegaZero a b) :
    h * omegaZero a b ≤ 1 :=
  hh.2.2 hω

/-- For any admissible DU slot length $h$, the explicit-Euler linear increment
$h (J_{\mathrm{loc}} + k E)$ has Euclidean operator norm strictly less than $2$. -/
theorem IsAdmissibleDUSlotStep.explicitEuler_increment_opNorm_lt_two
    {α κ β χ dBar a b k ε h : ℝ} (hε : 0 < ε)
    (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (h • closedLoopZeroDelayMatrix dBar a b k)‖ < 2 := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1, ← closedLoopOpNorm_def]
  exact hh.mul_opNorm_lt_two hε

/-- **Explicit-Euler DU Linear Update Operator-Norm Bound**: for any admissible DU slot length $h$,
the explicit-Euler linear update matrix $I_2 + h (J_{\mathrm{loc}} + k E)$ satisfies
$\|I_2 + h(J_{\mathrm{loc}} + k E)\|_2 \le 1 + h \|J_{\mathrm{loc}} + k E\|_2 < 3$. -/
theorem IsAdmissibleDUSlotStep.explicitEuler_opNorm_bound {α κ β χ dBar a b k ε h : ℝ}
    (hε : 0 < ε) (hh : IsAdmissibleDUSlotStep α κ β χ dBar a b k ε h) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h • closedLoopZeroDelayMatrix dBar a b k)‖ ≤
      1 + h * closedLoopOpNorm dBar a b k ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h • closedLoopZeroDelayMatrix dBar a b k)‖ < 3 := by
  have hle :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h • closedLoopZeroDelayMatrix dBar a b k)‖ ≤
        1 + h * closedLoopOpNorm dBar a b k := by
    rw [map_add, map_one, map_smul]
    calc ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
            h • Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopZeroDelayMatrix dBar a b k)‖
        ≤ ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ +
            ‖h • Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopZeroDelayMatrix dBar a b k)‖ :=
          norm_add_le _ _
      _ = 1 + h * closedLoopOpNorm dBar a b k := by
          rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1,
            closedLoopOpNorm_def]
  exact ⟨hle, lt_of_le_of_lt hle (by linarith [hh.mul_opNorm_lt_two hε])⟩

/-- DU deployment coupling gain calibration
$g = \frac{k_\star - \delta}{H \rho(W)}$ achieving a prescribed target policy headroom $\delta$. -/
@[expose] noncomputable def calibratedGain {N : ℕ} (kStar δ H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
  : ℝ :=
  (kStar - δ) / (H * W.realSpectralRadius)

/-- Definitional equation for `calibratedGain`. -/
lemma calibratedGain_def {N : ℕ} (kStar δ H : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    calibratedGain kStar δ H W = (kStar - δ) / (H * W.realSpectralRadius) := rfl

/-- Evaluating `perronFeedbackGain` at `calibratedGain` yields $k_\star - \delta$ whenever
$H \ne 0$ and $\rho(W) \ne 0$. -/
@[simp, grind =] theorem perronFeedbackGain_calibratedGain {N : ℕ} (kStar δ : ℝ) {H : ℝ}
    (hH : H ≠ 0) {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.realSpectralRadius ≠ 0) :
    perronFeedbackGain (calibratedGain kStar δ H W) H W = kStar - δ := by
  rw [perronFeedbackGain_def, calibratedGain_def]
  field_simp [hH, hW]

/-- **Table I Gain Calibration Exactness**: setting
$g = \mathrm{calibratedGain}(k_\star, \delta, H, W)$ realises the exact target spectral margin
$\mathrm{spectralMargin}(k_\star, g, H, W) = \delta$ whenever $H \ne 0$ and $\rho(W) \ne 0$. -/
@[simp, grind =] theorem spectralMargin_calibratedGain {N : ℕ} (kStar δ : ℝ) {H : ℝ}
    (hH : H ≠ 0) {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.realSpectralRadius ≠ 0) :
    spectralMargin kStar (calibratedGain kStar δ H W) H W = δ := by
  rw [spectralMargin_def, perronFeedbackGain_calibratedGain kStar δ hH hW, sub_sub_cancel]

/-- When the target policy headroom satisfies $\delta < k_\star$ and $H > 0$, $\rho(W) > 0$, the
calibrated coupling gain `calibratedGain` is strictly positive. -/
theorem calibratedGain_pos {N : ℕ} {kStar δ H : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hδ : δ < kStar) (hH : 0 < H) (hW : 0 < W.realSpectralRadius) :
    0 < calibratedGain kStar δ H W := by
  rw [calibratedGain_def]
  exact div_pos (sub_pos.mpr hδ) (mul_pos hH hW)

end Papers.arxiv_2510_11291
