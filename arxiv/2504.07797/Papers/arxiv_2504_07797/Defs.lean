module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtremumDemodulation
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions and Problem Formulation for Event-Triggered Source Seeking Control

Core definitions, system matrices, demodulation operators, triggering functionals, and structural
assumptions for event-triggered source seeking control (ET-SSC) of a nonholonomic unicycle.

## Main declarations

- Kinematics & objective: `signalField`, `signalField_self`, `signalField_le`,
  `signalField_eq_iff`, `unicycleLinearVel`, `unicycleAngularVel`, `unicycleRhs`.
- Dither, demodulation & linearization: `ditherVector`, `demodulationVector`,
  `linearizedSignalField`, `gradientEstimate`, `periodicGainMatrix`, `zeroStateDemodDisturbance`.
- Averaged matrices & dynamics: `avgStateMatrix`, `avgInputMatrix`, `avgDisturbance`,
  `avgGradientDynamicsRhs`, `avgZeroStateDemodDisturbance`, `demodulatedClosedLoopRhs`.
- Event-triggering & admissibility: `triggerError`, `eventTriggeredControl`, `triggerFunctional`,
  `IsStaticTriggerNext`, `StaticTriggerSchedule`, `minEigenvalue`, `maxEigenvalue`,
  `IsAdmissibleGain`.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Section 2 (`L63`–`L729`):
  - Eqs. (1)–(3) (`L68`–`L72`): `unicycleRhs`.
  - Eq. (4), Assumption 1 (`L79`, `L84`–`L86`): `signalField`,
    `signalField_self`, `signalField_le`, `signalField_eq_iff`.
  - Eqs. (5)–(6) (`L94`–`L98`): `unicycleLinearVel`, `unicycleAngularVel`.
  - Assumption 2, Eq. (7) (`L118`–`L124`): probing frequency relation
    `ω₁ = ω₂ = 2 * ω₃` with `0 < ω₃`.
  - Eq. (26) (`L178`): `ditherVector`.
  - Eq. (38) (`L370`–`L373`): `linearizedSignalField`.
  - Eqs. (39)–(42) (`L376`–`L391`): `demodulationVector`,
    `gradientEstimate`, `periodicGainMatrix`, `zeroStateDemodDisturbance`.
  - Eqs. (30), (32), (34) (`L267`–`L280`):
    `avgStateMatrix`, `avgInputMatrix`, `avgDisturbance`.
  - Assumption 3, Eq. (49) (`L533`–`L555`): `IsAdmissibleGain`.
  - Eqs. (50), (51), (77) (`L561`–`L571`, `L690`, `L722`): `triggerError`, `eventTriggeredControl`.
  - Eq. (56), Definition 1 (`L595`–`L615`) and
    Eq. (75), Definition 2 (`L702`–`L726`):
    `triggerFunctional`, `IsStaticTriggerNext`, `StaticTriggerSchedule`.
  - Eq. (74) (`L694`): `avgGradientDynamicsRhs`.
  - Eqs. (53)–(54) (`L579`–`L580`) with
    Eqs. (29)–(33) (`L266`–`L281`) and Eq. (52) (`L570`):
    `demodulatedClosedLoopRhs` parameterized by arbitrary time-varying perturbations
    `(ΔA, ΔB, ΔOsc)` (explicit formulas in `L292`–`L353` are commented out in compiled
    `ROK_CDC2025_v1.tex`).

## Formalization Notes

- `IsAdmissibleGain` uses `2 * max ‖P * (B * K)‖ ‖P‖ / λ_min(Q) < α` in place of
  `2 * ‖P * (A - B * K)‖ / λ_min(Q) < α` (`eq:alpha`, `L550`) because differentiating
  `gᵀ P g` along `eq:dhatG_ETSSC_v_5` (`L694`) produces `-2 gᵀ P B K e + 2 gᵀ P Δ̄`; see
  `README.md#formalization-notes`.
- `avgZeroStateDemodDisturbance` records `[0, a₃² / (8 a₂), 0]ᵀ`, the nonzero period average
  of `zeroStateDemodDisturbance` (`README.md#formalization-notes` §2).
-/

public section

open Filter Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

/-- Quadratic scalar signal field `Q(x, y, θ)` (`eq:Q_ETSSC_v1`) with unique maximum `QStar` at
`qStar = (xStar, yStar, thetaStar)`. -/
@[expose] def signalField (qStar : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  QStar - (1 / 2 : ℝ) * (q 0 - qStar 0) ^ 2 - (1 / 2 : ℝ) * (q 1 - qStar 1) ^ 2 -
    (1 / 2 : ℝ) * (q 2 - qStar 2) ^ 2

lemma signalField_def (qStar : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ) :
    signalField qStar QStar = fun q ↦
      QStar - (1 / 2 : ℝ) * (q 0 - qStar 0) ^ 2 - (1 / 2 : ℝ) * (q 1 - qStar 1) ^ 2 -
        (1 / 2 : ℝ) * (q 2 - qStar 2) ^ 2 := rfl

@[simp]
lemma signalField_apply (qStar : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    signalField qStar QStar q =
      QStar - (1 / 2 : ℝ) * (q 0 - qStar 0) ^ 2 - (1 / 2 : ℝ) * (q 1 - qStar 1) ^ 2 -
        (1 / 2 : ℝ) * (q 2 - qStar 2) ^ 2 := rfl

lemma signalField_self (qStar : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ) :
    signalField qStar QStar qStar = QStar := by
  simp [signalField_apply]

lemma signalField_le (qStar q : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ) :
    signalField qStar QStar q ≤ QStar := by
  rw [signalField_apply]
  nlinarith [sq_nonneg (q 0 - qStar 0), sq_nonneg (q 1 - qStar 1), sq_nonneg (q 2 - qStar 2)]

lemma signalField_eq_iff (qStar q : EuclideanSpace ℝ (Fin 3)) (QStar : ℝ) :
    signalField qStar QStar q = QStar ↔ q = qStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ signalField_self qStar QStar⟩
  rw [signalField_apply] at h
  have h0 : (q 0 - qStar 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (q 0 - qStar 0), sq_nonneg (q 1 - qStar 1), sq_nonneg (q 2 - qStar 2)]
  have h1 : (q 1 - qStar 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (q 0 - qStar 0), sq_nonneg (q 1 - qStar 1), sq_nonneg (q 2 - qStar 2)]
  have h2 : (q 2 - qStar 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (q 0 - qStar 0), sq_nonneg (q 1 - qStar 1), sq_nonneg (q 2 - qStar 2)]
  ext i
  fin_cases i
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- Linear velocity tuning law `v(t)` (`eq:vt_ETSSC_v1`). -/
@[expose] def unicycleLinearVel (a₁ a₂ ω₁ ω₂ θ u₁ t : ℝ) : ℝ :=
  Real.cos θ * (a₁ * ω₁ * Real.cos (ω₁ * t) + u₁) +
    Real.sin θ * (a₂ * ω₂ * Real.sin (ω₂ * t) + u₁)

lemma unicycleLinearVel_def (a₁ a₂ ω₁ ω₂ : ℝ) :
    unicycleLinearVel a₁ a₂ ω₁ ω₂ = fun θ u₁ t ↦
      Real.cos θ * (a₁ * ω₁ * Real.cos (ω₁ * t) + u₁) +
        Real.sin θ * (a₂ * ω₂ * Real.sin (ω₂ * t) + u₁) := rfl

@[simp]
lemma unicycleLinearVel_apply (a₁ a₂ ω₁ ω₂ θ u₁ t : ℝ) :
    unicycleLinearVel a₁ a₂ ω₁ ω₂ θ u₁ t =
      Real.cos θ * (a₁ * ω₁ * Real.cos (ω₁ * t) + u₁) +
        Real.sin θ * (a₂ * ω₂ * Real.sin (ω₂ * t) + u₁) := rfl

/-- Angular velocity tuning law `ω(t)` (`eq:wt_ETSSC_v1`). -/
@[expose] def unicycleAngularVel (a₃ ω₃ u₂ t : ℝ) : ℝ :=
  (a₃ * ω₃ / 2) * Real.cos (ω₃ * t) + u₂

lemma unicycleAngularVel_def (a₃ ω₃ : ℝ) :
    unicycleAngularVel a₃ ω₃ = fun u₂ t ↦ (a₃ * ω₃ / 2) * Real.cos (ω₃ * t) + u₂ := rfl

@[simp]
lemma unicycleAngularVel_apply (a₃ ω₃ u₂ t : ℝ) :
    unicycleAngularVel a₃ ω₃ u₂ t = (a₃ * ω₃ / 2) * Real.cos (ω₃ * t) + u₂ := rfl

/-- Nonholonomic unicycle kinematics right-hand side (`eq:dotX_ETSSC_v1`–`eq:dotTheta_ETSSC_v1`). -/
@[expose] def unicycleRhs (v ω θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v * Real.cos θ, v * Real.sin θ, ω]

lemma unicycleRhs_def (v ω θ : ℝ) :
    unicycleRhs v ω θ = WithLp.toLp 2 ![v * Real.cos θ, v * Real.sin θ, ω] := rfl

@[simp]
lemma unicycleRhs_apply_zero (v ω θ : ℝ) : unicycleRhs v ω θ 0 = v * Real.cos θ := rfl

@[simp]
lemma unicycleRhs_apply_one (v ω θ : ℝ) : unicycleRhs v ω θ 1 = v * Real.sin θ := rfl

@[simp]
lemma unicycleRhs_apply_two (v ω θ : ℝ) : unicycleRhs v ω θ 2 = ω := rfl

/-- Periodic dither vector `S(t)` (`eq:S_v1`). -/
@[expose] def ditherVector (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(a₁ / 2) * Real.sin (ω₁ * t), -(a₂ / 2) * Real.cos (ω₂ * t),
      (a₃ / 2) * Real.sin (ω₃ * t)]

lemma ditherVector_def (a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ) :
    ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ = fun t ↦
      WithLp.toLp 2
        ![(a₁ / 2) * Real.sin (ω₁ * t), -(a₂ / 2) * Real.cos (ω₂ * t),
          (a₃ / 2) * Real.sin (ω₃ * t)] := rfl

@[simp]
lemma ditherVector_apply_zero (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 0 = (a₁ / 2) * Real.sin (ω₁ * t) := rfl

@[simp]
lemma ditherVector_apply_one (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 1 = -(a₂ / 2) * Real.cos (ω₂ * t) := rfl

@[simp]
lemma ditherVector_apply_two (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 2 = (a₃ / 2) * Real.sin (ω₃ * t) := rfl

/-- Demodulation vector `M(t)` (`eq:M_ETSSC_v1`). -/
@[expose] def demodulationVector (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-(4 / a₁) * Real.sin (ω₁ * t), (4 / a₂) * Real.cos (ω₂ * t),
      -(4 / a₃) * Real.sin (ω₃ * t)]

lemma demodulationVector_def (a₁ a₂ a₃ ω₁ ω₂ ω₃ : ℝ) :
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ = fun t ↦
      WithLp.toLp 2
        ![-(4 / a₁) * Real.sin (ω₁ * t), (4 / a₂) * Real.cos (ω₂ * t),
          -(4 / a₃) * Real.sin (ω₃ * t)] := rfl

@[simp]
lemma demodulationVector_apply_zero (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 0 = -(4 / a₁) * Real.sin (ω₁ * t) := rfl

@[simp]
lemma demodulationVector_apply_one (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 1 = (4 / a₂) * Real.cos (ω₂ * t) := rfl

@[simp]
lemma demodulationVector_apply_two (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t 2 = -(4 / a₃) * Real.sin (ω₃ * t) := rfl

/-- Linearized quadratic map `Q(t, q̃)` (`eq:Q_ETSSC_v3`) obtained after dropping quadratic
estimation-error terms. -/
@[expose] def linearizedSignalField (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ)
    (qTilde : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16 +
    (a₁ ^ 2 / 16) * Real.cos (2 * ω₁ * t) -
    (a₂ ^ 2 / 16) * Real.cos (2 * ω₂ * t) +
    (a₃ ^ 2 / 16) * Real.cos (2 * ω₃ * t) -
    (a₁ / 2) * Real.sin (ω₁ * t) * qTilde 0 +
    (a₂ / 2) * Real.cos (ω₂ * t) * qTilde 1 -
    (a₃ / 2) * Real.sin (ω₃ * t) * qTilde 2

lemma linearizedSignalField_def (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t = fun qTilde ↦
      QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16 +
        (a₁ ^ 2 / 16) * Real.cos (2 * ω₁ * t) -
        (a₂ ^ 2 / 16) * Real.cos (2 * ω₂ * t) +
        (a₃ ^ 2 / 16) * Real.cos (2 * ω₃ * t) -
        (a₁ / 2) * Real.sin (ω₁ * t) * qTilde 0 +
        (a₂ / 2) * Real.cos (ω₂ * t) * qTilde 1 -
        (a₃ / 2) * Real.sin (ω₃ * t) * qTilde 2 := rfl

@[simp]
lemma linearizedSignalField_apply (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ)
    (qTilde : EuclideanSpace ℝ (Fin 3)) :
    linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde =
      QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16 +
        (a₁ ^ 2 / 16) * Real.cos (2 * ω₁ * t) -
        (a₂ ^ 2 / 16) * Real.cos (2 * ω₂ * t) +
        (a₃ ^ 2 / 16) * Real.cos (2 * ω₃ * t) -
        (a₁ / 2) * Real.sin (ω₁ * t) * qTilde 0 +
        (a₂ / 2) * Real.cos (ω₂ * t) * qTilde 1 -
        (a₃ / 2) * Real.sin (ω₃ * t) * qTilde 2 := rfl

/-- Demodulated gradient estimate `Ĝ(t) = M(t) Q(t, q̃)` (`eq:hatG_ETSSC_v1`). -/
@[expose] def gradientEstimate (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ)
    (qTilde : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde •
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t

lemma gradientEstimate_def (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t = fun qTilde ↦
      linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde •
        demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t := rfl

@[simp]
lemma gradientEstimate_apply (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ)
    (qTilde : EuclideanSpace ℝ (Fin 3)) :
    gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde =
      linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t qTilde •
        demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t := rfl

/-- Periodic time-varying gain matrix `ℋ(t)` (`eq:calligraH`) in `Ĝ(t) = ℋ(t) q̃ + Δ̂(t)`. -/
@[expose] def periodicGainMatrix (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * Real.sin (ω₁ * t) ^ 2
    | 0, 1 => -(2 * a₂ / a₁) * Real.sin (ω₁ * t) * Real.cos (ω₂ * t)
    | 0, 2 => (2 * a₃ / a₁) * Real.sin (ω₁ * t) * Real.sin (ω₃ * t)
    | 1, 0 => -(2 * a₁ / a₂) * Real.cos (ω₂ * t) * Real.sin (ω₁ * t)
    | 1, 1 => 2 * Real.cos (ω₂ * t) ^ 2
    | 1, 2 => -(2 * a₃ / a₂) * Real.cos (ω₂ * t) * Real.sin (ω₃ * t)
    | 2, 0 => (2 * a₁ / a₃) * Real.sin (ω₃ * t) * Real.sin (ω₁ * t)
    | 2, 1 => -(2 * a₂ / a₃) * Real.sin (ω₃ * t) * Real.cos (ω₂ * t)
    | 2, 2 => 2 * Real.sin (ω₃ * t) ^ 2

@[simp]
lemma periodicGainMatrix_apply (a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) (i j : Fin 3) :
    periodicGainMatrix a₁ a₂ a₃ ω₁ ω₂ ω₃ t i j =
      match i, j with
      | 0, 0 => 2 * Real.sin (ω₁ * t) ^ 2
      | 0, 1 => -(2 * a₂ / a₁) * Real.sin (ω₁ * t) * Real.cos (ω₂ * t)
      | 0, 2 => (2 * a₃ / a₁) * Real.sin (ω₁ * t) * Real.sin (ω₃ * t)
      | 1, 0 => -(2 * a₁ / a₂) * Real.cos (ω₂ * t) * Real.sin (ω₁ * t)
      | 1, 1 => 2 * Real.cos (ω₂ * t) ^ 2
      | 1, 2 => -(2 * a₃ / a₂) * Real.cos (ω₂ * t) * Real.sin (ω₃ * t)
      | 2, 0 => (2 * a₁ / a₃) * Real.sin (ω₃ * t) * Real.sin (ω₁ * t)
      | 2, 1 => -(2 * a₂ / a₃) * Real.sin (ω₃ * t) * Real.cos (ω₂ * t)
      | 2, 2 => 2 * Real.sin (ω₃ * t) ^ 2 := rfl

/-- Zero-state demodulation disturbance `Δ̂(t) = M(t) Q(t, 0)` (`eq:hatG_ETSSC_v2`). -/
@[expose] def zeroStateDemodDisturbance (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t 0 •
    demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t

lemma zeroStateDemodDisturbance_def (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t =
      linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t 0 •
        demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t := rfl

@[simp]
lemma zeroStateDemodDisturbance_apply (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t : ℝ) :
    zeroStateDemodDisturbance QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t =
      linearizedSignalField QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ t 0 •
        demodulationVector a₁ a₂ a₃ ω₁ ω₂ ω₃ t := rfl

/-- Averaged system matrix `A` (`eq:A_ETSSC_v2`) involving the second Bessel function `J₂(a₃)`. -/
@[expose] def avgStateMatrix (a₁ a₃ ω₃ thetaStar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 =>
      (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar + Real.pi / 4) *
        Real.besselJ 2 a₃
    | 1, 2 =>
      (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
        Real.besselJ 2 a₃
    | _, _ => 0

@[simp]
lemma avgStateMatrix_apply (a₁ a₃ ω₃ thetaStar : ℝ) (i j : Fin 3) :
    avgStateMatrix a₁ a₃ ω₃ thetaStar i j =
      match i, j with
      | 0, 2 =>
        (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar + Real.pi / 4) *
          Real.besselJ 2 a₃
      | 1, 2 =>
        (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
          Real.besselJ 2 a₃
      | _, _ => 0 := rfl

/-- Averaged input matrix `B` (`eq:B_ETSSC_v2`) involving the zeroth Bessel function `J₀(a₃)`. -/
@[expose] def avgInputMatrix (a₃ thetaStar : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
      1 / 2 + (Real.sqrt 2 / 2) * Real.cos (2 * thetaStar - Real.pi / 4) * Real.besselJ 0 a₃
    | 1, 0 =>
      1 / 2 - (Real.sqrt 2 / 2) * Real.cos (2 * thetaStar + Real.pi / 4) * Real.besselJ 0 a₃
    | 2, 1 => 1
    | _, _ => 0

@[simp]
lemma avgInputMatrix_apply (a₃ thetaStar : ℝ) (i : Fin 3) (j : Fin 2) :
    avgInputMatrix a₃ thetaStar i j =
      match i, j with
      | 0, 0 =>
        1 / 2 + (Real.sqrt 2 / 2) * Real.cos (2 * thetaStar - Real.pi / 4) * Real.besselJ 0 a₃
      | 1, 0 =>
        1 / 2 - (Real.sqrt 2 / 2) * Real.cos (2 * thetaStar + Real.pi / 4) * Real.besselJ 0 a₃
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- Constant average disturbance vector `Δ̄` (`eq:barDelta`). -/
@[expose] def avgDisturbance (a₁ a₃ ω₃ thetaStar : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) * Real.besselJ 2 a₃,
      -((Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) * Real.besselJ 2 a₃),
      0]

lemma avgDisturbance_def (a₁ a₃ ω₃ thetaStar : ℝ) :
    avgDisturbance a₁ a₃ ω₃ thetaStar =
      WithLp.toLp 2
        ![(Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
            Real.besselJ 2 a₃,
          -((Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
            Real.besselJ 2 a₃),
          0] := rfl

@[simp]
lemma avgDisturbance_apply_zero (a₁ a₃ ω₃ thetaStar : ℝ) :
    avgDisturbance a₁ a₃ ω₃ thetaStar 0 =
      (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
        Real.besselJ 2 a₃ := rfl

@[simp]
lemma avgDisturbance_apply_one (a₁ a₃ ω₃ thetaStar : ℝ) :
    avgDisturbance a₁ a₃ ω₃ thetaStar 1 =
      -((Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
        Real.besselJ 2 a₃) := rfl

@[simp]
lemma avgDisturbance_apply_two (a₁ a₃ ω₃ thetaStar : ℝ) :
    avgDisturbance a₁ a₃ ω₃ thetaStar 2 = 0 := rfl

/-- Static event-triggering functional `Ξ(Ĝ, e)` (`eq:Xi_event_1` and `eq:Xi_event_2`). -/
@[expose] def triggerFunctional (σ α a₁ a₃ ω₃ : ℝ)
    (gHat err : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ * ‖gHat‖ - α * (‖err‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)

lemma triggerFunctional_def (σ α a₁ a₃ ω₃ : ℝ) :
    triggerFunctional σ α a₁ a₃ ω₃ = fun gHat err ↦
      σ * ‖gHat‖ - α * (‖err‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) := rfl

@[simp]
lemma triggerFunctional_apply (σ α a₁ a₃ ω₃ : ℝ)
    (gHat err : EuclideanSpace ℝ (Fin 3)) :
    triggerFunctional σ α a₁ a₃ ω₃ gHat err =
      σ * ‖gHat‖ - α * (‖err‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) := rfl

/-- Closed-loop average gradient-estimate right-hand side in rescaled time `t̄ = ω₃ t`
(`eq:dhatG_ETSSC_v_5`). -/
@[expose] def avgGradientDynamicsRhs (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gAv eAv : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / ω₃) •
    (Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)
        gAv -
      Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K) eAv +
      avgDisturbance a₁ a₃ ω₃ thetaStar)

lemma avgGradientDynamicsRhs_def (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ) :
    avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K = fun gAv eAv ↦
      (1 / ω₃) •
        (Matrix.toEuclideanLin
            (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) gAv -
          Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K) eAv +
          avgDisturbance a₁ a₃ ω₃ thetaStar) := rfl

@[simp]
lemma avgGradientDynamicsRhs_apply (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gAv eAv : EuclideanSpace ℝ (Fin 3)) :
    avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K gAv eAv =
      (1 / ω₃) •
        (Matrix.toEuclideanLin
            (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) gAv -
          Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K) eAv +
          avgDisturbance a₁ a₃ ω₃ thetaStar) := rfl

/-- Inter-event gradient-estimate error `e(s) = Ĝ(t_k) - Ĝ(s)` (`eq:e_event` and
`eq:Eav_event_1`). -/
@[expose] def triggerError (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  gHat (t k) - gHat s

lemma triggerError_def (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) :
    triggerError gHat t k = fun s ↦ gHat (t k) - gHat s := rfl

@[simp]
lemma triggerError_apply (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    triggerError gHat t k s = gHat (t k) - gHat s := rfl

lemma triggerError_at_start (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) :
    triggerError gHat t k (t k) = 0 := by
  simp [triggerError_apply]

/-- Zero-order-hold event-triggered control input `u_k = -K Ĝ(t_k)` (`eq:U_event` and
`eq:U_MD4`). -/
@[expose] def eventTriggeredControl (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  -(Matrix.toEuclideanLin K (gHat (t k)))

lemma eventTriggeredControl_def (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) :
    eventTriggeredControl K gHat t k = -(Matrix.toEuclideanLin K (gHat (t k))) := rfl

@[simp]
lemma eventTriggeredControl_apply (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) :
    eventTriggeredControl K gHat t k = -(Matrix.toEuclideanLin K (gHat (t k))) := rfl

/-- Emulation decomposition `u_k = -K Ĝ(s) - K e(s)` (`eq:U_event2`). -/
lemma eventTriggeredControl_eq_sub_triggerError (K : Matrix (Fin 2) (Fin 3) ℝ)
    (gHat : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    eventTriggeredControl K gHat t k =
      -(Matrix.toEuclideanLin K (gHat s)) - Matrix.toEuclideanLin K (triggerError gHat t k s) := by
  simp only [eventTriggeredControl_apply, triggerError_apply, map_sub]
  abel

/-- Next-event relation (`eq:tk+1_event` and `eq:tk+1_event_av`) covering both the finite-trigger
branch (when no future instant satisfies `Ξ(s) < 0`) and the infimum-trigger branch. -/
@[expose] def IsStaticTriggerNext (Ξ : ℝ → ℝ) (tk tk1 : ℝ) : Prop :=
  ({s : ℝ | tk < s ∧ Ξ s < 0} = ∅) ∨
    ({s : ℝ | tk < s ∧ Ξ s < 0}.Nonempty ∧ tk1 = sInf {s : ℝ | tk < s ∧ Ξ s < 0})

lemma isStaticTriggerNext_def (Ξ : ℝ → ℝ) (tk tk1 : ℝ) :
    IsStaticTriggerNext Ξ tk tk1 =
      (({s : ℝ | tk < s ∧ Ξ s < 0} = ∅) ∨
        ({s : ℝ | tk < s ∧ Ξ s < 0}.Nonempty ∧ tk1 = sInf {s : ℝ | tk < s ∧ Ξ s < 0})) := rfl

/-- Infinite increasing triggering schedule `(t_k)_{k ∈ ℕ}` with `t_0 = 0`, `t_k → +∞`, and
interval-wise pre-reset triggering functional `Ξ k : ℝ → ℝ` satisfying `Ξ k s ≥ 0` on
`[t_k, t_{k+1})` and `t_{k+1} = inf {s > t_k | Ξ k s < 0}` (`Definition 1` / `Definition 2`). -/
@[ext]
structure StaticTriggerSchedule (Ξ : ℕ → ℝ → ℝ) : Type where
  /-- Sequence of event-triggering instants. -/
  t : ℕ → ℝ
  /-- Initial triggering instant `t₀ = 0`. -/
  t_zero : t 0 = 0
  /-- Strict monotonicity of triggering instants. -/
  strictMono : StrictMono t
  /-- Unboundedness of triggering instants (`t_k → +∞`). -/
  tendsto_atTop : Tendsto t atTop atTop
  /-- Nonnegativity of `Ξ k` on the inter-event interval `[t_k, t_{k+1})`. -/
  nonneg_on_interval : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), 0 ≤ Ξ k s
  /-- Next-event characterization `t_{k+1} = inf {s > t_k | Ξ k s < 0}`. -/
  next_event_eq : ∀ k : ℕ, t (k + 1) = sInf {s : ℝ | t k < s ∧ Ξ k s < 0}

/-- Minimum real eigenvalue of a real symmetric `3 × 3` matrix `M`. -/
@[expose] def minEigenvalue {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues hM)

lemma minEigenvalue_def {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    minEigenvalue hM = Finset.univ.inf' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues hM) :=
  rfl

/-- Maximum real eigenvalue of a real symmetric `3 × 3` matrix `M`. -/
@[expose] def maxEigenvalue {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues hM)

lemma maxEigenvalue_def {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    maxEigenvalue hM = Finset.univ.sup' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues hM) :=
  rfl

/-- Hurwitz and Lyapunov equation admissibility (`Assumption 3`, `eq:LyapEq`–`eq:alpha`, with the
sharp perturbation bound `2 max(‖P B K‖, ‖P‖) / λ_min(Q) < α`): `A - BK` is Hurwitz, `(P, Q)` are
symmetric positive-definite matrices solving `(A - BK)ᵀ P + P (A - BK) = -Q`, and `α` dominates
the perturbation gains from `e_av` and `Δ̄`. -/
@[expose] def IsAdmissibleGain (a₁ a₃ ω₃ thetaStar α : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (P Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let BK := avgInputMatrix a₃ thetaStar * K
  let Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - BK
  Acl.IsHurwitzStable ∧
    ∃ (hQsym : Q.IsSymm) (_ : Q.PosDef) (_ : P.IsSymm) (_ : P.PosDef),
      Aclᵀ * P + P * Acl = -Q ∧
        2 * max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))‖
              ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
          minEigenvalue hQsym < α

lemma isAdmissibleGain_def (a₁ a₃ ω₃ thetaStar α : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q =
      (let BK := avgInputMatrix a₃ thetaStar * K
      let Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - BK
      Acl.IsHurwitzStable ∧
        ∃ (hQsym : Q.IsSymm) (_ : Q.PosDef) (_ : P.IsSymm) (_ : P.PosDef),
          Aclᵀ * P + P * Acl = -Q ∧
            2 * max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))‖
                  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
              minEigenvalue hQsym < α) := rfl

/-- Exact period average `[0, a₃² / (8 a₂), 0]ᵀ` of `zeroStateDemodDisturbance` over
`[0, 2π / ω₃]` under `ω₁ = ω₂ = 2 ω₃` (`README.md#formalization-notes` §2). -/
@[expose] def avgZeroStateDemodDisturbance (a₂ a₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, a₃ ^ 2 / (8 * a₂), 0]

lemma avgZeroStateDemodDisturbance_def (a₂ a₃ : ℝ) :
    avgZeroStateDemodDisturbance a₂ a₃ = WithLp.toLp 2 ![0, a₃ ^ 2 / (8 * a₂), 0] := rfl

@[simp]
lemma avgZeroStateDemodDisturbance_apply_zero (a₂ a₃ : ℝ) :
    avgZeroStateDemodDisturbance a₂ a₃ 0 = 0 := rfl

@[simp]
lemma avgZeroStateDemodDisturbance_apply_one (a₂ a₃ : ℝ) :
    avgZeroStateDemodDisturbance a₂ a₃ 1 = a₃ ^ 2 / (8 * a₂) := rfl

@[simp]
lemma avgZeroStateDemodDisturbance_apply_two (a₂ a₃ : ℝ) :
    avgZeroStateDemodDisturbance a₂ a₃ 2 = 0 := rfl

/-- Non-averaged demodulated closed-loop estimation-error dynamics right-hand side in physical
time `s` (`eq:dotq_ETSSC_v2`–`eq:tildeDelta_ETSSC_v1`, `L579`–`L580`), driving
`A(s) = A + ΔA(s)`, `B(s) = B + ΔB(s)`, `Δ(s) = Δ̄ + ΔOsc(s)` (`eq:A_ETSSC_v1`–`eq:Delta_ETSSC_v1`,
`L266`–`L281`) with the event-triggered control law `u = -K Ĝ(s, q̃) - K e`
(`eq:U_event2`, `L570`). -/
@[expose] def demodulatedClosedLoopRhs (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar : ℝ)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Matrix (Fin 2) (Fin 3) ℝ) (qTilde e : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar + ΔA s) qTilde +
    Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar + ΔB s)
      (-(Matrix.toEuclideanLin K (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s qTilde)) -
        Matrix.toEuclideanLin K e) +
    (avgDisturbance a₁ a₃ ω₃ thetaStar + ΔOsc s)

lemma demodulatedClosedLoopRhs_def (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar : ℝ)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3)) (K : Matrix (Fin 2) (Fin 3) ℝ) :
    demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar ΔA ΔB ΔOsc K = fun qTilde e s ↦
      Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar + ΔA s) qTilde +
        Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar + ΔB s)
          (-(Matrix.toEuclideanLin K (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s qTilde)) -
            Matrix.toEuclideanLin K e) +
        (avgDisturbance a₁ a₃ ω₃ thetaStar + ΔOsc s) := rfl

@[simp]
lemma demodulatedClosedLoopRhs_apply (QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar : ℝ)
    (ΔA : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΔB : ℝ → Matrix (Fin 3) (Fin 2) ℝ)
    (ΔOsc : ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Matrix (Fin 2) (Fin 3) ℝ) (qTilde e : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar ΔA ΔB ΔOsc K qTilde e s =
      Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar + ΔA s) qTilde +
        Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar + ΔB s)
          (-(Matrix.toEuclideanLin K (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s qTilde)) -
            Matrix.toEuclideanLin K e) +
        (avgDisturbance a₁ a₃ ω₃ thetaStar + ΔOsc s) := rfl

end

end Papers.arxiv_2504_07797
