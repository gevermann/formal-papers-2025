module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Storage System Definitions and Price Regimes

This module formalizes the continuous-dispatch energy storage device parameters, standing
admissibility assumptions, charge and discharge speeds and durations, leakage-recoverability
assumption, discrete-time dispatch schedules, state-transition and box-bound constraints,
simultaneous charge and discharge predicates, and price-regime subsets from Section 2 of
Eléa Prat, Richard Martin Lusby, and Pierre Pinson (`arXiv:2508.12999v1`).

## Main declarations

- **Storage device and characteristics**:
  `Papers.arxiv_2508_12999.StorageDevice`,
  `Papers.arxiv_2508_12999.StorageDevice.IsAdmissible`,
  `Papers.arxiv_2508_12999.EnergyStorage`,
  `Papers.arxiv_2508_12999.EnergyStorage.roundTripEff`,
  `Papers.arxiv_2508_12999.EnergyStorage.maxNetChargeStep`,
  `Papers.arxiv_2508_12999.EnergyStorage.maxNetDischargeStep`,
  `Papers.arxiv_2508_12999.EnergyStorage.chargeSpeed`,
  `Papers.arxiv_2508_12999.EnergyStorage.chargeDuration`,
  `Papers.arxiv_2508_12999.EnergyStorage.dischargeSpeed`,
  `Papers.arxiv_2508_12999.EnergyStorage.dischargeDuration`, and
  `Papers.arxiv_2508_12999.EnergyStorage.IsLeakageRecoverable`.
- **Schedules, dual multipliers, dynamics, and feasibility**:
  `Papers.arxiv_2508_12999.EnergyStorage.StorageSchedule`,
  `Papers.arxiv_2508_12999.EnergyStorage.DualMultipliers`,
  `Papers.arxiv_2508_12999.EnergyStorage.prevState`,
  `Papers.arxiv_2508_12999.EnergyStorage.stateAt`,
  `Papers.arxiv_2508_12999.EnergyStorage.HasStorageDynamics`,
  `Papers.arxiv_2508_12999.EnergyStorage.HasStorageBounds`, and
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible`.
- **Simultaneous charge/discharge and price-regime subsets**:
  `Papers.arxiv_2508_12999.EnergyStorage.HasSimultaneousCDAt`,
  `Papers.arxiv_2508_12999.EnergyStorage.HasSimultaneousCD`,
  `Papers.arxiv_2508_12999.EnergyStorage.negPriceSet`,
  `Papers.arxiv_2508_12999.EnergyStorage.nonnegPriceSet`,
  `Papers.arxiv_2508_12999.EnergyStorage.zeroPriceSet`,
  `Papers.arxiv_2508_12999.EnergyStorage.posPriceSet`, and
  `Papers.arxiv_2508_12999.EnergyStorage.IsLossyAndNegPrice`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Section 2: Equations `\eqref{eq:update}`–`\eqref{eq:bounds_pd}`,
Assumption `\label{ass3}`, Definitions 1–2, Subsection 2.4, and Assumption `\label{ass}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2508_12999

/-! ### Storage device parameters and admissible energy storage type -/

/-- Physical parameters `(Δt, S̲, S̄, S^{init}, η^C, η^D, ρ, P̄^C, P̄^D)` of a continuous-dispatch
energy storage device. -/
@[ext]
structure StorageDevice where
  /-- Duration `Δt` of each discrete scheduling period. -/
  dt : ℝ
  /-- Lower bound `S̲` on the storage state of energy. -/
  sMin : ℝ
  /-- Upper bound `S̄` on the storage state of energy. -/
  sMax : ℝ
  /-- Initial storage state of energy `S^{init}` entering the first period. -/
  sInit : ℝ
  /-- Charging efficiency `η^C`. -/
  etaC : ℝ
  /-- Discharging efficiency `η^D`. -/
  etaD : ℝ
  /-- Per-period self-discharge retention factor `ρ`. -/
  rho : ℝ
  /-- Maximum charging power `P̄^C`. -/
  pCMax : ℝ
  /-- Maximum discharging power `P̄^D`. -/
  pDMax : ℝ

namespace StorageDevice

/-- Admissibility conditions for a storage device over a finite scheduling horizon of `T` periods:
`0 < T`, `0 < Δt`, `0 ≤ S̲ < S̄`, `S̲ ≤ S^{init} ≤ S̄`, `η^C, η^D, ρ ∈ (0, 1]`, and
`P̄^C, P̄^D > 0`. -/
def IsAdmissible (T : ℕ) (p : StorageDevice) : Prop :=
  0 < T ∧
  0 < p.dt ∧
  0 ≤ p.sMin ∧
  p.sMin < p.sMax ∧
  p.sMin ≤ p.sInit ∧
  p.sInit ≤ p.sMax ∧
  0 < p.etaC ∧
  p.etaC ≤ 1 ∧
  0 < p.etaD ∧
  p.etaD ≤ 1 ∧
  0 < p.rho ∧
  p.rho ≤ 1 ∧
  0 < p.pCMax ∧
  0 < p.pDMax

lemma isAdmissible_def (T : ℕ) (p : StorageDevice) :
    p.IsAdmissible T ↔
      0 < T ∧ 0 < p.dt ∧ 0 ≤ p.sMin ∧ p.sMin < p.sMax ∧ p.sMin ≤ p.sInit ∧ p.sInit ≤ p.sMax ∧
        0 < p.etaC ∧ p.etaC ≤ 1 ∧ 0 < p.etaD ∧ p.etaD ≤ 1 ∧ 0 < p.rho ∧ p.rho ≤ 1 ∧
        0 < p.pCMax ∧ 0 < p.pDMax := by rfl

@[simp, grind =] lemma isAdmissible_iff (T : ℕ) (p : StorageDevice) :
    p.IsAdmissible T ↔
      0 < T ∧ 0 < p.dt ∧ 0 ≤ p.sMin ∧ p.sMin < p.sMax ∧ p.sMin ≤ p.sInit ∧ p.sInit ≤ p.sMax ∧
        0 < p.etaC ∧ p.etaC ≤ 1 ∧ 0 < p.etaD ∧ p.etaD ≤ 1 ∧ 0 < p.rho ∧ p.rho ≤ 1 ∧
        0 < p.pCMax ∧ 0 < p.pDMax := by rfl

end StorageDevice

/- Defined as a `Subtype` so `StorageDevice` carries pure data fields without `Prop` fields. -/
/-- An admissible continuous-dispatch energy storage device over a horizon of `T` time periods. -/
@[expose]
def EnergyStorage (T : ℕ) : Type :=
  { p : StorageDevice // p.IsAdmissible T }

namespace EnergyStorage

section Core

variable {T : ℕ}

lemma energyStorage_def : EnergyStorage T = { p : StorageDevice // p.IsAdmissible T } := by rfl

/-- Construct an `EnergyStorage T` from a `StorageDevice` and a proof of admissibility. -/
def mk (p : StorageDevice) (hp : p.IsAdmissible T) : EnergyStorage T := ⟨p, hp⟩

/-- Underlying unconstrained parameter record of `S : EnergyStorage T`. -/
def toDevice (S : EnergyStorage T) : StorageDevice := S.1

lemma toDevice_def (S : EnergyStorage T) : S.toDevice = S.1 := by rfl

@[simp, grind =] lemma toDevice_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).toDevice = p := by rfl

/-- Two admissible storage devices over `T` periods are equal iff their parameter records agree. -/
@[ext]
theorem ext {S₁ S₂ : EnergyStorage T} (h : S₁.toDevice = S₂.toDevice) : S₁ = S₂ := by
  exact Subtype.ext h

/-- The scheduling horizon `T` of any `EnergyStorage T` is strictly positive. -/
theorem horizon_pos (S : EnergyStorage T) : 0 < T := by exact S.2.1

variable (S : EnergyStorage T)

/-- Period duration `Δt`. -/
def dt : ℝ := S.1.dt
/-- Minimum state of energy `S̲`. -/
def sMin : ℝ := S.1.sMin
/-- Maximum state of energy `S̄`. -/
def sMax : ℝ := S.1.sMax
/-- Initial state of energy `S^{init}`. -/
def sInit : ℝ := S.1.sInit
/-- Charging efficiency `η^C`. -/
def etaC : ℝ := S.1.etaC
/-- Discharging efficiency `η^D`. -/
def etaD : ℝ := S.1.etaD
/-- Self-discharge retention factor `ρ`. -/
def rho : ℝ := S.1.rho
/-- Maximum charging power `P̄^C`. -/
def pCMax : ℝ := S.1.pCMax
/-- Maximum discharging power `P̄^D`. -/
def pDMax : ℝ := S.1.pDMax

lemma dt_def : S.dt = S.toDevice.dt := by rfl
lemma sMin_def : S.sMin = S.toDevice.sMin := by rfl
lemma sMax_def : S.sMax = S.toDevice.sMax := by rfl
lemma sInit_def : S.sInit = S.toDevice.sInit := by rfl
lemma etaC_def : S.etaC = S.toDevice.etaC := by rfl
lemma etaD_def : S.etaD = S.toDevice.etaD := by rfl
lemma rho_def : S.rho = S.toDevice.rho := by rfl
lemma pCMax_def : S.pCMax = S.toDevice.pCMax := by rfl
lemma pDMax_def : S.pDMax = S.toDevice.pDMax := by rfl

@[simp, grind =] lemma dt_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).dt = p.dt := by rfl
@[simp, grind =] lemma sMin_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).sMin = p.sMin := by rfl
@[simp, grind =] lemma sMax_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).sMax = p.sMax := by rfl
@[simp, grind =] lemma sInit_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).sInit = p.sInit := by rfl
@[simp, grind =] lemma etaC_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).etaC = p.etaC := by rfl
@[simp, grind =] lemma etaD_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).etaD = p.etaD := by rfl
@[simp, grind =] lemma rho_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).rho = p.rho := by rfl
@[simp, grind =] lemma pCMax_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).pCMax = p.pCMax := by rfl
@[simp, grind =] lemma pDMax_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).pDMax = p.pDMax := by rfl

/-- Positivity of the period duration `0 < Δt`. -/
theorem dt_pos : 0 < S.dt := by exact S.2.2.1
/-- Nonnegativity of the lower storage bound `0 ≤ S̲`. -/
theorem sMin_nonneg : 0 ≤ S.sMin := by exact S.2.2.2.1
/-- Strict ordering `S̲ < S̄` between lower and upper storage bounds. -/
theorem sMin_lt_sMax : S.sMin < S.sMax := by exact S.2.2.2.2.1
/-- Initial state lower bound `S̲ ≤ S^{init}`. -/
theorem sMin_le_sInit : S.sMin ≤ S.sInit := by exact S.2.2.2.2.2.1
/-- Initial state upper bound `S^{init} ≤ S̄`. -/
theorem sInit_le_sMax : S.sInit ≤ S.sMax := by exact S.2.2.2.2.2.2.1
/-- Positivity of charging efficiency `0 < η^C`. -/
theorem etaC_pos : 0 < S.etaC := by exact S.2.2.2.2.2.2.2.1
/-- Upper bound on charging efficiency `η^C ≤ 1`. -/
theorem etaC_le_one : S.etaC ≤ 1 := by exact S.2.2.2.2.2.2.2.2.1
/-- Positivity of discharging efficiency `0 < η^D`. -/
theorem etaD_pos : 0 < S.etaD := by exact S.2.2.2.2.2.2.2.2.2.1
/-- Upper bound on discharging efficiency `η^D ≤ 1`. -/
theorem etaD_le_one : S.etaD ≤ 1 := by exact S.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of self-discharge retention `0 < ρ`. -/
theorem rho_pos : 0 < S.rho := by exact S.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound on self-discharge retention `ρ ≤ 1`. -/
theorem rho_le_one : S.rho ≤ 1 := by exact S.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of maximum charging power `0 < P̄^C`. -/
theorem pCMax_pos : 0 < S.pCMax := by exact S.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of maximum discharging power `0 < P̄^D`. -/
theorem pDMax_pos : 0 < S.pDMax := by exact S.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Strict positivity `0 < S̄` of the upper storage capacity. -/
theorem sMax_pos : 0 < S.sMax := lt_of_le_of_lt S.sMin_nonneg S.sMin_lt_sMax
/-- Nonnegativity `0 ≤ ρ` of the self-discharge retention factor. -/
theorem rho_nonneg : 0 ≤ S.rho := le_of_lt S.rho_pos
/-- Nonnegativity `0 ≤ 1 - ρ` of the per-period leakage fraction. -/
theorem one_sub_rho_nonneg : 0 ≤ 1 - S.rho := sub_nonneg.mpr S.rho_le_one
/-- Nonzero period duration `Δt ≠ 0`. -/
theorem dt_ne_zero : S.dt ≠ 0 := ne_of_gt S.dt_pos
/-- Nonzero charging efficiency `η^C ≠ 0`. -/
theorem etaC_ne_zero : S.etaC ≠ 0 := ne_of_gt S.etaC_pos
/-- Nonzero discharging efficiency `η^D ≠ 0`. -/
theorem etaD_ne_zero : S.etaD ≠ 0 := ne_of_gt S.etaD_pos
/-- Nonzero self-discharge retention `ρ ≠ 0`. -/
theorem rho_ne_zero : S.rho ≠ 0 := ne_of_gt S.rho_pos
/-- Nonnegativity `0 ≤ S^{init}` of the initial state of energy. -/
theorem sInit_nonneg : 0 ≤ S.sInit := S.sMin_nonneg.trans S.sMin_le_sInit

end Core

/-! ### Speed, duration, round-trip efficiency, and leakage recoverability -/

section Characteristics

variable {T : ℕ} (S : EnergyStorage T)

/-- Round-trip efficiency `η = η^C * η^D`. -/
def roundTripEff : ℝ := S.etaC * S.etaD

lemma roundTripEff_def : S.roundTripEff = S.etaC * S.etaD := by rfl

@[simp, grind =] lemma roundTripEff_mk (p : StorageDevice) (hp : p.IsAdmissible T) :
    (mk p hp).roundTripEff = p.etaC * p.etaD := by rfl

/-- Positivity `0 < η` of the round-trip efficiency. -/
theorem roundTripEff_pos : 0 < S.roundTripEff := mul_pos S.etaC_pos S.etaD_pos

/-- Upper bound `η ≤ 1` on the round-trip efficiency. -/
theorem roundTripEff_le_one : S.roundTripEff ≤ 1 := by
  rw [roundTripEff_def]
  calc
    S.etaC * S.etaD ≤ 1 * S.etaD :=
      mul_le_mul_of_nonneg_right S.etaC_le_one (le_of_lt S.etaD_pos)
    _ ≤ 1 := by linarith [S.etaD_le_one]

/-- Nonzero round-trip efficiency `η ≠ 0`. -/
theorem roundTripEff_ne_zero : S.roundTripEff ≠ 0 := ne_of_gt S.roundTripEff_pos

/-- Maximum net energy added in one period: `Δt * η^C * P̄^C`. -/
def maxNetChargeStep : ℝ := S.dt * S.etaC * S.pCMax

lemma maxNetChargeStep_def : S.maxNetChargeStep = S.dt * S.etaC * S.pCMax := by rfl

/-- Strict positivity of the maximum single-period net energy addition. -/
theorem maxNetChargeStep_pos : 0 < S.maxNetChargeStep :=
  mul_pos (mul_pos S.dt_pos S.etaC_pos) S.pCMax_pos

/-- Maximum net energy removed in one period: `Δt * (1 / η^D) * P̄^D`. -/
noncomputable def maxNetDischargeStep : ℝ := S.dt * (1 / S.etaD) * S.pDMax

lemma maxNetDischargeStep_def : S.maxNetDischargeStep = S.dt * (1 / S.etaD) * S.pDMax := by rfl

/-- Strict positivity of the maximum single-period net energy removal. -/
theorem maxNetDischargeStep_pos : 0 < S.maxNetDischargeStep := by
  rw [maxNetDischargeStep_def]
  have hdt := S.dt_pos
  have heta := S.etaD_pos
  have hp := S.pDMax_pos
  positivity

/-- Speed of charge `η^C * P̄^C`, the maximum charging rate accounting for charging losses. -/
def chargeSpeed : ℝ := S.etaC * S.pCMax

lemma chargeSpeed_def : S.chargeSpeed = S.etaC * S.pCMax := by rfl

/-- Strict positivity of the speed of charge. -/
theorem chargeSpeed_pos : 0 < S.chargeSpeed := mul_pos S.etaC_pos S.pCMax_pos

/-- Duration of charge `(S̄ - S̲) / (η^C * P̄^C)` from `S̲` to `S̄` without leakage. -/
noncomputable def chargeDuration : ℝ := (S.sMax - S.sMin) / S.chargeSpeed

lemma chargeDuration_def : S.chargeDuration = (S.sMax - S.sMin) / S.chargeSpeed := by rfl

/-- Strict positivity of the duration of charge. -/
theorem chargeDuration_pos : 0 < S.chargeDuration :=
  div_pos (sub_pos.mpr S.sMin_lt_sMax) S.chargeSpeed_pos

/-- Speed of discharge `(1 / η^D) * P̄^D`, the maximum internal energy withdrawal rate. -/
noncomputable def dischargeSpeed : ℝ := (1 / S.etaD) * S.pDMax

lemma dischargeSpeed_def : S.dischargeSpeed = (1 / S.etaD) * S.pDMax := by rfl

/-- Strict positivity of the speed of discharge. -/
theorem dischargeSpeed_pos : 0 < S.dischargeSpeed := by
  rw [dischargeSpeed_def]
  have heta := S.etaD_pos
  have hp := S.pDMax_pos
  positivity

/-- Duration of discharge `(S̄ - S̲) / ((1 / η^D) * P̄^D)` from `S̄` to `S̲` without leakage. -/
noncomputable def dischargeDuration : ℝ := (S.sMax - S.sMin) / S.dischargeSpeed

lemma dischargeDuration_def :
    S.dischargeDuration = (S.sMax - S.sMin) / S.dischargeSpeed := by rfl

/-- Strict positivity of the duration of discharge. -/
theorem dischargeDuration_pos : 0 < S.dischargeDuration :=
  div_pos (sub_pos.mpr S.sMin_lt_sMax) S.dischargeSpeed_pos

/-- Without leakage (`ρ = 1`), the duration of charge is strictly below `Δt` iff one period of
maximum charging from `S̲` exceeds `S̄`. -/
theorem chargeDuration_lt_dt_iff_of_rho_eq_one (hrho : S.rho = 1) :
    S.chargeDuration < S.dt ↔ S.rho * S.sMin + S.maxNetChargeStep > S.sMax := by
  rw [chargeDuration_def, div_lt_iff₀ S.chargeSpeed_pos, hrho, one_mul, maxNetChargeStep_def,
    chargeSpeed_def]
  constructor <;> intro h <;> linarith

/-- Without leakage (`ρ = 1`), the duration of discharge is strictly below `Δt` iff one period of
maximum discharging from `S̄` drops strictly below `S̲`. -/
theorem dischargeDuration_lt_dt_iff_of_rho_eq_one (hrho : S.rho = 1) :
    S.dischargeDuration < S.dt ↔ S.rho * S.sMax - S.maxNetDischargeStep < S.sMin := by
  rw [dischargeDuration_def, div_lt_iff₀ S.dischargeSpeed_pos, hrho, one_mul,
    maxNetDischargeStep_def, dischargeSpeed_def]
  constructor <;> intro h <;> linarith

/-- Leakage-recoverability condition `(1 - ρ) * S̄ ≤ Δt * η^C * P̄^C`, ensuring that self-discharge
losses at full capacity `S̄` can be recovered within a single period of maximum charging. -/
def IsLeakageRecoverable : Prop :=
  (1 - S.rho) * S.sMax ≤ S.maxNetChargeStep

lemma isLeakageRecoverable_def :
    S.IsLeakageRecoverable ↔ (1 - S.rho) * S.sMax ≤ S.maxNetChargeStep := by rfl

@[simp, grind =] lemma isLeakageRecoverable_iff :
    S.IsLeakageRecoverable ↔ (1 - S.rho) * S.sMax ≤ S.dt * S.etaC * S.pCMax := by
  rw [isLeakageRecoverable_def, maxNetChargeStep_def]

/-- Without self-discharge (`ρ = 1`), leakage recoverability holds automatically. -/
theorem isLeakageRecoverable_of_rho_eq_one (hrho : S.rho = 1) : S.IsLeakageRecoverable := by
  rw [isLeakageRecoverable_def, hrho, sub_self, zero_mul]
  exact le_of_lt S.maxNetChargeStep_pos

/-- Whenever a single period of maximum charging from `S̲` exceeds `S̄`, leakage recoverability
holds automatically. -/
theorem isLeakageRecoverable_of_charge_exceeds_sMax
    (h1 : S.rho * S.sMin + S.maxNetChargeStep > S.sMax) : S.IsLeakageRecoverable := by
  rw [isLeakageRecoverable_def]
  have hle : S.rho * S.sMin ≤ S.rho * S.sMax :=
    mul_le_mul_of_nonneg_left (le_of_lt S.sMin_lt_sMax) S.rho_nonneg
  linarith

end Characteristics

/-! ### Storage schedules, state-transition dynamics, and box bounds -/

/-- A discrete-time storage dispatch schedule over `T` periods consisting of end-of-period state of
energy `state`, charging power `charge`, and discharging power `discharge`. -/
@[ext]
structure StorageSchedule (T : ℕ) where
  /-- State of energy trajectory `s_t` at the end of each period `t`. -/
  state : Fin T → ℝ
  /-- Charging power trajectory `p_t^C`. -/
  charge : Fin T → ℝ
  /-- Discharging power trajectory `p_t^D`. -/
  discharge : Fin T → ℝ

/-- Dual multiplier trajectories `(λ, σ̲, σ̄, γ̲, γ̄, δ̲, δ̄)` for the state-transition and box
constraints of the linear relaxation over `T` periods. -/
@[ext]
structure DualMultipliers (T : ℕ) where
  /-- Equality multipliers `λ_t` for the state-of-energy transition equations. -/
  lam : Fin T → ℝ
  /-- Lower-bound multipliers `σ̲_t` for `s_t ≥ S̲`. -/
  sigmaLower : Fin T → ℝ
  /-- Upper-bound multipliers `σ̄_t` for `s_t ≤ S̄`. -/
  sigmaUpper : Fin T → ℝ
  /-- Lower-bound multipliers `γ̲_t` for `p_t^C ≥ 0`. -/
  gammaLower : Fin T → ℝ
  /-- Upper-bound multipliers `γ̄_t` for `p_t^C ≤ P̄^C`. -/
  gammaUpper : Fin T → ℝ
  /-- Lower-bound multipliers `δ̲_t` for `p_t^D ≥ 0`. -/
  deltaLower : Fin T → ℝ
  /-- Upper-bound multipliers `δ̄_t` for `p_t^D ≤ P̄^D`. -/
  deltaUpper : Fin T → ℝ

section Schedule

variable {T : ℕ} (S : EnergyStorage T) (x : StorageSchedule T)

/-- Entering state of energy `s_{t-1}` at period `t`, equal to `S.sInit` when `t = 0`. -/
def prevState (t : Fin T) : ℝ :=
  if _h : t.1 = 0 then S.sInit else x.state ⟨t.1 - 1, by omega⟩

lemma prevState_def (t : Fin T) :
    prevState S x t = if _h : t.1 = 0 then S.sInit else x.state ⟨t.1 - 1, by omega⟩ := by rfl

@[simp, grind =] lemma prevState_zero [NeZero T] :
    prevState S x 0 = S.sInit := by
  simp [prevState]

@[simp, grind =] lemma prevState_mk_zero (h : 0 < T) :
    prevState S x ⟨0, h⟩ = S.sInit := by
  simp [prevState]

@[simp, grind =] lemma prevState_mk_succ (k : ℕ) (hk : k + 1 < T) :
    prevState S x ⟨k + 1, hk⟩ = x.state ⟨k, by omega⟩ := by
  simp [prevState]

@[simp, grind =] lemma prevState_succ {n : ℕ} (S : EnergyStorage (n + 1))
    (x : StorageSchedule (n + 1)) (t : Fin n) :
    prevState S x t.succ = x.state t.castSucc := by
  simp [prevState]
  rfl

/-- Augmented state trajectory indexed over `Fin (T + 1)` with `stateAt 0 = S.sInit` and
`stateAt (t.succ) = x.state t`. -/
def stateAt (k : Fin (T + 1)) : ℝ :=
  if _h : k.1 = 0 then S.sInit else x.state ⟨k.1 - 1, by omega⟩

lemma stateAt_def (k : Fin (T + 1)) :
    stateAt S x k = if _h : k.1 = 0 then S.sInit else x.state ⟨k.1 - 1, by omega⟩ := by rfl

@[simp, grind =] lemma stateAt_zero : stateAt S x 0 = S.sInit := by
  simp [stateAt]

@[simp, grind =] lemma stateAt_succ (t : Fin T) : stateAt S x t.succ = x.state t := by
  simp [stateAt]

lemma stateAt_mk_zero : stateAt S x ⟨0, Nat.zero_lt_succ T⟩ = S.sInit := by
  simp [stateAt]

@[simp, grind =] lemma stateAt_mk_succ (k : ℕ) (hk : k < T) :
    stateAt S x ⟨k + 1, Nat.succ_lt_succ hk⟩ = x.state ⟨k, hk⟩ := by
  simp [stateAt]

/-- Compatibility between `stateAt` on `t.castSucc` and `prevState` at period `t`. -/
theorem stateAt_castSucc (t : Fin T) : stateAt S x t.castSucc = prevState S x t := by
  cases t with
  | mk k hk =>
    cases k with
    | zero => simp [stateAt, prevState]
    | succ k => simp [stateAt, prevState]

/-- Net state-of-energy change `β_t = s_t - ρ * s_{t-1}` across period `t`. -/
def netStateStep (t : Fin T) : ℝ :=
  x.state t - S.rho * prevState S x t

lemma netStateStep_def (t : Fin T) :
    netStateStep S x t = x.state t - S.rho * prevState S x t := by rfl

@[simp, grind =] lemma netStateStep_apply (t : Fin T) :
    netStateStep S x t = x.state t - S.rho * prevState S x t := by rfl

/-- State-of-energy evolution equation `s_t = ρ * s_{t-1} + Δt * (η^C * p_t^C - (1 / η^D) * p_t^D)`
for all `t : Fin T`, with `s_0 = S^{init}`. -/
def HasStorageDynamics : Prop :=
  ∀ t : Fin T,
    x.state t = S.rho * prevState S x t +
      S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t)

lemma hasStorageDynamics_def :
    HasStorageDynamics S x ↔
      ∀ t : Fin T,
        x.state t = S.rho * prevState S x t +
          S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) := by rfl

@[simp, grind =] lemma hasStorageDynamics_iff :
    HasStorageDynamics S x ↔
      ∀ t : Fin T,
        x.state t = S.rho * prevState S x t +
          S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) := by rfl

/-- Box bounds `S̲ ≤ s_t ≤ S̄`, `0 ≤ p_t^C ≤ P̄^C`, and `0 ≤ p_t^D ≤ P̄^D` across all periods. -/
def HasStorageBounds : Prop :=
  (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
  (∀ t : Fin T, 0 ≤ x.charge t ∧ x.charge t ≤ S.pCMax) ∧
  (∀ t : Fin T, 0 ≤ x.discharge t ∧ x.discharge t ≤ S.pDMax)

lemma hasStorageBounds_def :
    HasStorageBounds S x ↔
      (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
      (∀ t : Fin T, 0 ≤ x.charge t ∧ x.charge t ≤ S.pCMax) ∧
      (∀ t : Fin T, 0 ≤ x.discharge t ∧ x.discharge t ≤ S.pDMax) := by rfl

@[simp, grind =] lemma hasStorageBounds_iff :
    HasStorageBounds S x ↔
      (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
      (∀ t : Fin T, 0 ≤ x.charge t ∧ x.charge t ≤ S.pCMax) ∧
      (∀ t : Fin T, 0 ≤ x.discharge t ∧ x.discharge t ≤ S.pDMax) := by rfl

/-- Feasibility of a schedule `x` in the linear relaxation feasible set: state-transition dynamics
together with state, charging, and discharging box bounds. -/
def IsLPFeasible : Prop :=
  HasStorageDynamics S x ∧ HasStorageBounds S x

lemma isLPFeasible_def :
    IsLPFeasible S x ↔ HasStorageDynamics S x ∧ HasStorageBounds S x := by rfl

@[simp, grind =] lemma isLPFeasible_iff :
    IsLPFeasible S x ↔
      (∀ t : Fin T,
        x.state t = S.rho * prevState S x t +
          S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t)) ∧
      (∀ t : Fin T, S.sMin ≤ x.state t ∧ x.state t ≤ S.sMax) ∧
      (∀ t : Fin T, 0 ≤ x.charge t ∧ x.charge t ≤ S.pCMax) ∧
      (∀ t : Fin T, 0 ≤ x.discharge t ∧ x.discharge t ≤ S.pDMax) := by rfl

end Schedule

namespace IsLPFeasible

section

variable {T : ℕ} {S : EnergyStorage T} {x : StorageSchedule T}

/-- State-transition equation at period `t` for an LP-feasible schedule. -/
theorem state_eq (hx : IsLPFeasible S x) (t : Fin T) :
    x.state t = S.rho * prevState S x t +
      S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) :=
  hx.1 t

/-- Net state-of-energy step expressed in terms of charging and discharging powers. -/
theorem netStateStep_eq (hx : IsLPFeasible S x) (t : Fin T) :
    netStateStep S x t = S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) := by
  rw [netStateStep_def, hx.state_eq t]
  ring

/-- Augmented `stateAt` transition equation at period `t` for an LP-feasible schedule. -/
theorem stateAt_succ_eq (hx : IsLPFeasible S x) (t : Fin T) :
    stateAt S x t.succ = S.rho * stateAt S x t.castSucc +
      S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) := by
  rw [stateAt_succ, stateAt_castSucc]
  exact hx.1 t

/-- Lower bound `S̲ ≤ s_t` for an LP-feasible schedule. -/
theorem sMin_le_state (hx : IsLPFeasible S x) (t : Fin T) : S.sMin ≤ x.state t := (hx.2.1 t).1
/-- Upper bound `s_t ≤ S̄` for an LP-feasible schedule. -/
theorem state_le_sMax (hx : IsLPFeasible S x) (t : Fin T) : x.state t ≤ S.sMax := (hx.2.1 t).2
/-- Nonnegativity `0 ≤ p_t^C` for an LP-feasible schedule. -/
theorem charge_nonneg (hx : IsLPFeasible S x) (t : Fin T) : 0 ≤ x.charge t := (hx.2.2.1 t).1
/-- Upper bound `p_t^C ≤ P̄^C` for an LP-feasible schedule. -/
theorem charge_le (hx : IsLPFeasible S x) (t : Fin T) : x.charge t ≤ S.pCMax := (hx.2.2.1 t).2
/-- Nonnegativity `0 ≤ p_t^D` for an LP-feasible schedule. -/
theorem discharge_nonneg (hx : IsLPFeasible S x) (t : Fin T) : 0 ≤ x.discharge t := (hx.2.2.2 t).1
/-- Upper bound `p_t^D ≤ P̄^D` for an LP-feasible schedule. -/
theorem discharge_le (hx : IsLPFeasible S x) (t : Fin T) :
    x.discharge t ≤ S.pDMax := (hx.2.2.2 t).2

/-- Lower bound `S̲ ≤ s_{t-1}` on the entering state at period `t`. -/
theorem sMin_le_prevState (hx : IsLPFeasible S x) (t : Fin T) : S.sMin ≤ prevState S x t := by
  rw [prevState_def]
  split_ifs
  · exact S.sMin_le_sInit
  · exact hx.sMin_le_state _

/-- Upper bound `s_{t-1} ≤ S̄` on the entering state at period `t`. -/
theorem prevState_le_sMax (hx : IsLPFeasible S x) (t : Fin T) : prevState S x t ≤ S.sMax := by
  rw [prevState_def]
  split_ifs
  · exact S.sInit_le_sMax
  · exact hx.state_le_sMax _

/-- Lower bound `S̲ ≤ stateAt S x k` for every `k : Fin (T + 1)`. -/
theorem sMin_le_stateAt (hx : IsLPFeasible S x) (k : Fin (T + 1)) :
    S.sMin ≤ stateAt S x k := by
  rw [stateAt_def]
  split_ifs
  · exact S.sMin_le_sInit
  · exact hx.sMin_le_state _

/-- Upper bound `stateAt S x k ≤ S̄` for every `k : Fin (T + 1)`. -/
theorem stateAt_le_sMax (hx : IsLPFeasible S x) (k : Fin (T + 1)) :
    stateAt S x k ≤ S.sMax := by
  rw [stateAt_def]
  split_ifs
  · exact S.sInit_le_sMax
  · exact hx.state_le_sMax _

/-- Any LP-feasible schedule reaching full capacity `x.state t = S̄` at some period `t` forces the
storage device to satisfy `IsLeakageRecoverable`. -/
theorem isLeakageRecoverable_of_state_eq_sMax (hx : IsLPFeasible S x) {t : Fin T}
    (ht : x.state t = S.sMax) : S.IsLeakageRecoverable := by
  rw [isLeakageRecoverable_iff]
  have hdyn := hx.state_eq t
  have hprev : S.rho * prevState S x t ≤ S.rho * S.sMax :=
    mul_le_mul_of_nonneg_left (hx.prevState_le_sMax t) S.rho_nonneg
  have hc : S.etaC * x.charge t ≤ S.etaC * S.pCMax :=
    mul_le_mul_of_nonneg_left (hx.charge_le t) S.etaC_pos.le
  have hd : 0 ≤ (1 / S.etaD) * x.discharge t :=
    mul_nonneg (one_div_pos.mpr S.etaD_pos).le (hx.discharge_nonneg t)
  have hstep : S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t) ≤
      S.dt * S.etaC * S.pCMax := by
    have hsub : S.etaC * x.charge t - (1 / S.etaD) * x.discharge t ≤ S.etaC * S.pCMax := by
      linarith
    calc
      S.dt * (S.etaC * x.charge t - (1 / S.etaD) * x.discharge t)
        ≤ S.dt * (S.etaC * S.pCMax) := mul_le_mul_of_nonneg_left hsub S.dt_pos.le
      _ = S.dt * S.etaC * S.pCMax := by ring
  linarith

end

end IsLPFeasible

/-! ### Simultaneous charge/discharge and price-regime subsets -/

section Simultaneous

variable {T : ℕ}

/-- Simultaneous strictly positive charging and discharging in time period `t`. -/
def HasSimultaneousCDAt (x : StorageSchedule T) (t : Fin T) : Prop :=
  0 < x.charge t ∧ 0 < x.discharge t

lemma hasSimultaneousCDAt_def (x : StorageSchedule T) (t : Fin T) :
    HasSimultaneousCDAt x t ↔ 0 < x.charge t ∧ 0 < x.discharge t := by rfl

@[simp, grind =] lemma hasSimultaneousCDAt_iff (x : StorageSchedule T) (t : Fin T) :
    HasSimultaneousCDAt x t ↔ 0 < x.charge t ∧ 0 < x.discharge t := by rfl

/-- Simultaneous strictly positive charging and discharging at some period in the horizon. -/
def HasSimultaneousCD (x : StorageSchedule T) : Prop :=
  ∃ t : Fin T, HasSimultaneousCDAt x t

lemma hasSimultaneousCD_def (x : StorageSchedule T) :
    HasSimultaneousCD x ↔ ∃ t : Fin T, 0 < x.charge t ∧ 0 < x.discharge t := by rfl

@[simp, grind =] lemma hasSimultaneousCD_iff (x : StorageSchedule T) :
    HasSimultaneousCD x ↔ ∃ t : Fin T, 0 < x.charge t ∧ 0 < x.discharge t := by rfl

end Simultaneous

section Prices

variable {T : ℕ} (C : Fin T → ℝ)

/-- Subset `{t ∈ T | C_t < 0}` of time periods with strictly negative market prices. -/
noncomputable def negPriceSet : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ C t < 0

/-- Subset `{t ∈ T | 0 ≤ C_t}` of time periods with nonnegative market prices. -/
noncomputable def nonnegPriceSet : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ 0 ≤ C t

/-- Subset `{t ∈ T | C_t = 0}` of time periods with zero market price. -/
noncomputable def zeroPriceSet : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ C t = 0

/-- Subset `{t ∈ T | 0 < C_t}` of time periods with strictly positive market prices. -/
noncomputable def posPriceSet : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ 0 < C t

@[simp, grind =] lemma mem_negPriceSet {t : Fin T} : t ∈ negPriceSet C ↔ C t < 0 := by
  simp [negPriceSet]

@[simp, grind =] lemma mem_nonnegPriceSet {t : Fin T} : t ∈ nonnegPriceSet C ↔ 0 ≤ C t := by
  simp [nonnegPriceSet]

@[simp, grind =] lemma mem_zeroPriceSet {t : Fin T} : t ∈ zeroPriceSet C ↔ C t = 0 := by
  simp [zeroPriceSet]

@[simp, grind =] lemma mem_posPriceSet {t : Fin T} : t ∈ posPriceSet C ↔ 0 < C t := by
  simp [posPriceSet]

/-- The strictly negative-price periods and nonnegative-price periods cover the entire horizon. -/
theorem negPriceSet_union_nonnegPriceSet : negPriceSet C ∪ nonnegPriceSet C = Finset.univ := by
  ext t
  simp only [Finset.mem_union, mem_negPriceSet, mem_nonnegPriceSet, Finset.mem_univ, iff_true]
  exact lt_or_ge (C t) 0

/-- Membership in `negPriceSet C ∪ zeroPriceSet C` is equivalent to `C t ≤ 0`. -/
theorem negPriceSet_union_zeroPriceSet_eq_nonpos :
    ∀ {t : Fin T}, t ∈ negPriceSet C ∪ zeroPriceSet C ↔ C t ≤ 0 := by
  intro t
  rw [Finset.mem_union, mem_negPriceSet, mem_zeroPriceSet]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact lt_or_eq_of_le h

/-- `negPriceSet C ∪ zeroPriceSet C = ∅` iff every market price is strictly positive. -/
theorem negPriceSet_union_zeroPriceSet_eq_empty_iff :
    negPriceSet C ∪ zeroPriceSet C = ∅ ↔ ∀ t : Fin T, 0 < C t := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h t ↦ ?_, fun h t ht ↦ ?_⟩
  · have := h t
    rw [negPriceSet_union_zeroPriceSet_eq_nonpos, not_le] at this
    exact this
  · rw [negPriceSet_union_zeroPriceSet_eq_nonpos] at ht
    linarith [h t]

/-- `negPriceSet C = ∅` iff every market price is nonnegative. -/
theorem negPriceSet_eq_empty_iff :
    negPriceSet C = ∅ ↔ ∀ t : Fin T, 0 ≤ C t := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [not_lt]

/-- Imperfect round-trip efficiency (`η < 1`) together with at least one strictly negative-price
period (`negPriceSet C ≠ ∅`). -/
def IsLossyAndNegPrice (S : EnergyStorage T) (C : Fin T → ℝ) : Prop :=
  S.roundTripEff < 1 ∧ (negPriceSet C).Nonempty

lemma isLossyAndNegPrice_def (S : EnergyStorage T) (C : Fin T → ℝ) :
    S.IsLossyAndNegPrice C ↔ S.roundTripEff < 1 ∧ (negPriceSet C).Nonempty := by rfl

@[simp, grind =] lemma isLossyAndNegPrice_iff (S : EnergyStorage T) (C : Fin T → ℝ) :
    S.IsLossyAndNegPrice C ↔ S.roundTripEff < 1 ∧ ∃ t : Fin T, C t < 0 := by
  simp [IsLossyAndNegPrice, Finset.Nonempty]

end Prices

end EnergyStorage

end Papers.arxiv_2508_12999
