module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Savin, Elena Ambrosovskaya, Dmitry
   Romaev, Anton Proskurnikov, "Assessing Linear Control Strategies for Zero-Speed Fin Roll
   Damping", arXiv:2507.05867 (v1), https://arxiv.org/abs/2507.05867v1, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.729. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Parameter Structures and Experimental Constants

This module collects the parameter structures and numerical constants from Section 4 of Savin,
Ambrosovskaya, Romaev, and Proskurnikov, *Assessing Linear Control Strategies for Zero-Speed Fin
Roll Damping* (`arXiv:2507.05867v1`): vessel and fin stabilizer principal particulars (Table 1),
benchmark and least-squares identified roll-model parameters (Table 2), the 8-stage calibration
maneuver schedule (Table 3), and the tuned experimental controller gains (Section 4.3).

## Main declarations

* `Papers.arxiv_2507_05867.ShipParticulars`, `Papers.arxiv_2507_05867.navisShipParticulars`:
  vessel and fin-stabilizer particulars (Table 1).
* `Papers.arxiv_2507_05867.RollModelParams`, `Papers.arxiv_2507_05867.identifiedRollParams`,
  `Papers.arxiv_2507_05867.modelRollParams`: identified and benchmark roll parameters (Table 2).
* `Papers.arxiv_2507_05867.CalibrationStage`, `Papers.arxiv_2507_05867.calibrationStages`,
  `Papers.arxiv_2507_05867.totalCalibrationDuration`: 8-stage calibration maneuver schedule
  (Table 3).
* `Papers.arxiv_2507_05867.tunedKp`, `Papers.arxiv_2507_05867.tunedKd`,
  `Papers.arxiv_2507_05867.tunedC`: tuned experimental controller gains $(2.3, 15.1, 0.14)$
  (Section 4.3).
-/

public section

namespace Papers.arxiv_2507_05867

open scoped BigOperators

/-! ## Table 1: Principal Vessel and Fin-Stabilizer Particulars -/

/-- Principal vessel and fin-stabilizer characteristics (Section 4.1, Table 1). -/
structure ShipParticulars where
  /-- Ship length $L$ (m). -/
  L : ℝ
  /-- Ship breadth/beam $B$ (m; printed as "Ship length $B$" in Table 1). -/
  B : ℝ
  /-- Ship maximum speed $V_{\max}$ (knots). -/
  V_max_knt : ℝ
  /-- Single fin area $S_f$ ($\text{m}^2$). -/
  S_f : ℝ
  /-- Fin maximal angular rate $\omega_{f,\max}$ (deg/s). -/
  ω_fmax_deg : ℝ
  /-- Fin maximal deflection angle $\delta_{f,\max}$ (deg). -/
  δ_fmax_deg : ℝ
  /-- Actuator time constant $T_\delta$ (s). -/
  T_δ : ℝ
  /-- Transverse metacentric height $h_\theta$ (m). -/
  h_θ : ℝ
  /-- Natural roll period at zero speed $T_0 = 2\pi / \omega_0$ (s). -/
  T₀ : ℝ

/-- Maximal fin angular rate converted to radians per second. -/
noncomputable def ShipParticulars.finMaxRateRad (p : ShipParticulars) : ℝ :=
  p.ω_fmax_deg * (Real.pi / 180)

theorem ShipParticulars.finMaxRateRad_def (p : ShipParticulars) :
    p.finMaxRateRad = p.ω_fmax_deg * (Real.pi / 180) := by rfl

/-- Maximal fin deflection angle converted to radians. -/
noncomputable def ShipParticulars.finMaxAngleRad (p : ShipParticulars) : ℝ :=
  p.δ_fmax_deg * (Real.pi / 180)

theorem ShipParticulars.finMaxAngleRad_def (p : ShipParticulars) :
    p.finMaxAngleRad = p.δ_fmax_deg * (Real.pi / 180) := by rfl

/-- Zero-speed natural roll frequency $\omega_0 = 2\pi / T_0$ (rad/s). -/
noncomputable def ShipParticulars.zeroSpeedNaturalFreq (p : ShipParticulars) : ℝ :=
  2 * Real.pi / p.T₀

theorem ShipParticulars.zeroSpeedNaturalFreq_def (p : ShipParticulars) :
    p.zeroSpeedNaturalFreq = 2 * Real.pi / p.T₀ := by rfl

/-- Principal particulars of the Navis JSC testbench vessel (Table 1). -/
@[expose] def navisShipParticulars : ShipParticulars where
  L := 49.9
  B := 9.85
  V_max_knt := 16
  S_f := 3
  ω_fmax_deg := 35
  δ_fmax_deg := 60
  T_δ := 0.14
  h_θ := 0.522
  T₀ := 11

/-- All physical dimensions and time constants of `navisShipParticulars` are strictly positive. -/
theorem navisShipParticulars_pos :
    0 < navisShipParticulars.L ∧
      0 < navisShipParticulars.B ∧
      0 < navisShipParticulars.V_max_knt ∧
      0 < navisShipParticulars.S_f ∧
      0 < navisShipParticulars.ω_fmax_deg ∧
      0 < navisShipParticulars.δ_fmax_deg ∧
      0 < navisShipParticulars.T_δ ∧
      0 < navisShipParticulars.h_θ ∧
      0 < navisShipParticulars.T₀ := by
  simp [navisShipParticulars]; norm_num

/-- The maximal fin angular rate of `navisShipParticulars` in rad/s is strictly positive. -/
theorem navisShipParticulars_finMaxRateRad_pos :
    0 < navisShipParticulars.finMaxRateRad := by
  rw [ShipParticulars.finMaxRateRad_def]
  simp only [navisShipParticulars]
  have := Real.pi_pos
  positivity

/-! ## Table 2: Roll-Model Parameters -/

/-- Roll-model parameter triple $(\omega_0, \nu_\theta, k_{02})$ (Section 4.2, Table 2; note that
Table 2 prints the third column header as $k_{01}$ for the zero-speed fin efficiency $k_{02}$). -/
structure RollModelParams where
  /-- Natural roll frequency $\omega_0$ (rad/s). -/
  ω₀ : ℝ
  /-- Dimensionless roll damping coefficient $\nu_\theta$. -/
  ν_θ : ℝ
  /-- Zero-speed fin efficiency coefficient $k_{02}$ ($\text{rad}^{-1}$). -/
  k₀₂ : ℝ

/-- Linear roll damping decay rate $n_\theta = \nu_\theta \omega_0$ associated with
`RollModelParams`. -/
def RollModelParams.dampingRate (p : RollModelParams) : ℝ := p.ν_θ * p.ω₀

theorem RollModelParams.dampingRate_def (p : RollModelParams) :
    p.dampingRate = p.ν_θ * p.ω₀ := by rfl

/-- Natural roll frequency squared $\omega_0^2$ associated with `RollModelParams`. -/
def RollModelParams.freqSq (p : RollModelParams) : ℝ := p.ω₀ ^ 2

theorem RollModelParams.freqSq_def (p : RollModelParams) :
    p.freqSq = p.ω₀ ^ 2 := by rfl

/-- Least-squares identified roll parameters from the calibration maneuver (Table 2). -/
@[expose] def identifiedRollParams : RollModelParams where
  ω₀ := 0.729
  ν_θ := 0.060
  k₀₂ := 0.1188

/-- True benchmark digital-twin model parameters (Table 2). -/
@[expose] def modelRollParams : RollModelParams where
  ω₀ := 0.698
  ν_θ := 0.073
  k₀₂ := 0.1078

/-- All three least-squares identified roll parameters in Table 2 are strictly positive. -/
theorem identifiedRollParams_pos :
    0 < identifiedRollParams.ω₀ ∧
      0 < identifiedRollParams.ν_θ ∧
      0 < identifiedRollParams.k₀₂ := by
  simp [identifiedRollParams]; norm_num

/-- All three benchmark digital-twin roll parameters in Table 2 are strictly positive. -/
theorem modelRollParams_pos :
    0 < modelRollParams.ω₀ ∧
      0 < modelRollParams.ν_θ ∧
      0 < modelRollParams.k₀₂ := by
  simp [modelRollParams]; norm_num

/-! ## Table 3: Multi-Stage Calibration Maneuver Schedule -/

/-- Specification of one stage of the multi-stage harmonic calibration maneuver (Table 3). -/
structure CalibrationStage where
  /-- Harmonic fin command amplitude $a_i$ (deg). -/
  amplitude_deg : ℝ
  /-- Harmonic period $T_i = 2\pi / \omega_i$ (s), or $0$ during a zero-command rest stage. -/
  period_s : ℝ
  /-- Stage duration (s). -/
  duration_s : ℝ

/-- The 8-stage calibration maneuver schedule (Table 3): three harmonic stages at $a = 10^\circ$
with periods $10, 8, 5\text{ s}$ (duration $5 T_i$ each), a $30\text{ s}$ zero-input rest stage,
three harmonic stages at $a = 20^\circ$ with periods $10, 8, 5\text{ s}$ (duration $5 T_i$ each),
and a final $30\text{ s}$ rest stage. -/
@[expose] def calibrationStages : Fin 8 → CalibrationStage
  | 0 => { amplitude_deg := 10, period_s := 10, duration_s := 5 * 10 }
  | 1 => { amplitude_deg := 10, period_s := 8,  duration_s := 5 * 8 }
  | 2 => { amplitude_deg := 10, period_s := 5,  duration_s := 5 * 5 }
  | 3 => { amplitude_deg := 0,  period_s := 0,  duration_s := 30 }
  | 4 => { amplitude_deg := 20, period_s := 10, duration_s := 5 * 10 }
  | 5 => { amplitude_deg := 20, period_s := 8,  duration_s := 5 * 8 }
  | 6 => { amplitude_deg := 20, period_s := 5,  duration_s := 5 * 5 }
  | 7 => { amplitude_deg := 0,  period_s := 0,  duration_s := 30 }

/-- Total duration of the 8-stage calibration maneuver. -/
def totalCalibrationDuration : ℝ := ∑ i : Fin 8, (calibrationStages i).duration_s

theorem totalCalibrationDuration_def :
    totalCalibrationDuration = ∑ i : Fin 8, (calibrationStages i).duration_s := by rfl

/-- The 8-stage calibration maneuver has a total duration of $290$ seconds. -/
theorem totalCalibrationDuration_eq : totalCalibrationDuration = 290 := by
  rw [totalCalibrationDuration_def]
  simp [Fin.sum_univ_eight, calibrationStages]
  norm_num

/-- Every stage of the calibration maneuver has non-negative amplitude, period, and positive
duration, and its period satisfies $T_i \le 10 = \frac{10}{11} T_0$. -/
theorem calibrationStages_bounds (i : Fin 8) :
    0 ≤ (calibrationStages i).amplitude_deg ∧
      0 ≤ (calibrationStages i).period_s ∧
      (calibrationStages i).period_s ≤ (10 / 11) * navisShipParticulars.T₀ ∧
      0 < (calibrationStages i).duration_s := by
  fin_cases i <;>
    simp [calibrationStages, navisShipParticulars] <;>
    norm_num

/-! ## Section 4.3: Experimental Tuned Controller Gains -/

/-- Experimental proportional roll gain $k_p = 2.3$ tuned for the Navis JSC zero-speed fin roll
stabilizer. -/
def tunedKp : ℝ := 2.3

theorem tunedKp_def : tunedKp = 2.3 := by rfl

/-- Experimental derivative roll gain $k_d = 15.1$ tuned for the Navis JSC zero-speed fin roll
stabilizer. -/
def tunedKd : ℝ := 15.1

theorem tunedKd_def : tunedKd = 15.1 := by rfl

/-- Experimental fin-angle damping coefficient $c = 0.14$ tuned for the Navis JSC zero-speed fin
roll stabilizer. -/
def tunedC : ℝ := 0.14

theorem tunedC_def : tunedC = 0.14 := by rfl

end Papers.arxiv_2507_05867
