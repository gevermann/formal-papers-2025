module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth-Order Control-Design Model of the SMIB System

This module formalizes the reduced-order fifth-order Control-Design Model (CDM) of the
single-machine infinite-bus (SMIB) power system in Lean with standard axioms, together with
its quasi-steady-state derivation from synchronous generator and network parameters, smoothness
regularity, and the reconstruction of the unmeasurable $q$-axis transient voltage $E'_q$ and
excitation field voltage correlation $V_F \leftrightarrow E_{FD}$.

The fifth-order CDM couples a classical third-order one-axis synchronous generator model
(state variables $E'_q$, $\omega$, $\delta$) with a second-order hydraulic turbine-governor
model (state variables $T_m$, $G_V$), driven by excitation field EMF $E_{FD}$ and turbine valve
control $u_T$, with regulated outputs $(V_t, \omega)$.

## Main declarations

- `Papers.arxiv_2502_10889.CDMParams`: parameter record holding all 25 reduced-order CDM
  coefficients (`f11`..`f13`, `g11`, `f21`..`f28`, `f41`, `f42`, `f51`, `f52`, `g55`, `Vd1`..`Vd3`,
  `Vq1`..`Vq3`, `VInf`, `alpha`).
- `Papers.arxiv_2502_10889.cdmParamsOfPhysical`: canonical derivation of `CDMParams` from
  machine, excitation, turbine-governor, and transmission-line physical parameters.
- `Papers.arxiv_2502_10889.benchmarkCDMParams`: concrete benchmark CDM parameter set.
- `Papers.arxiv_2502_10889.cdmDrift`, `Papers.arxiv_2502_10889.cdmInput`,
  `Papers.arxiv_2502_10889.cdmInputCol1`, `Papers.arxiv_2502_10889.cdmInputCol2`,
  `Papers.arxiv_2502_10889.cdmInput_mulVec_eq`, `Papers.arxiv_2502_10889.cdmRhs`:
  affine-in-control fifth-order CDM state-space dynamics.
- `Papers.arxiv_2502_10889.cdmVd`, `Papers.arxiv_2502_10889.cdmVq`,
  `Papers.arxiv_2502_10889.cdmVt`, `Papers.arxiv_2502_10889.cdmOutput`:
  $dq$-axis terminal voltages, terminal voltage magnitude $V_t = \sqrt{V_d^2 + V_q^2}$, and
  regulated output map.
- `Papers.arxiv_2502_10889.contDiff_cdmDrift`, `Papers.arxiv_2502_10889.contDiff_cdmVd`,
  `Papers.arxiv_2502_10889.contDiff_cdmVq`, `Papers.arxiv_2502_10889.contDiffAt_cdmVt`,
  `Papers.arxiv_2502_10889.contDiffAt_cdmOutput`: $C^\infty$ smoothness regularity.
- `Papers.arxiv_2502_10889.cdmStatorId`, `Papers.arxiv_2502_10889.cdmStatorIq`,
  `Papers.arxiv_2502_10889.cdmAirGapE`, `Papers.arxiv_2502_10889.e11`,
  `Papers.arxiv_2502_10889.e12`, `Papers.arxiv_2502_10889.e13`,
  `Papers.arxiv_2502_10889.e14`, `Papers.arxiv_2502_10889.e15`:
  quasi-steady stator currents, air-gap voltage, and $E'_q$ / $V_F$ correlation coefficients.
- `Papers.arxiv_2502_10889.cdm_quasiSteady_reduction`: exact algebraic reduction from the
  quasi-steady stator equations to the fifth-order CDM dynamics and terminal voltages.
- `Papers.arxiv_2502_10889.eqPrime_reconstruction_from_fieldAndAngle`,
  `Papers.arxiv_2502_10889.eqPrime_reconstruction_from_fieldAndAngle_of_physical`,
  `Papers.arxiv_2502_10889.eqPrime_reconstruction_sensorless`,
  `Papers.arxiv_2502_10889.fieldVoltage_correlation_eq`,
  `Papers.arxiv_2502_10889.cdmImpedanceSqM1_pos`, `Papers.arxiv_2502_10889.e11_pos`:
  $E'_q$ reconstruction formulas, bidirectional $V_F \leftrightarrow E_{FD}$ correlation, and
  positivity of physical denominators.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`:
  - Section III (`\eqref{CDM_one_axis}`–`\eqref{reduced_order_2}`): fifth-order CDM state-space
    dynamics, physical parameter derivation, and terminal voltage outputs.
  - Section IV, Step 6 (`\eqref{EFD_VF_1}`–`\eqref{EFD_VF_6}`): reconstruction of $E'_q$ from
    $(I_F, \delta)$ and $(I_F, I_d)$ and correlation between $V_F$ and $E_{FD}$.
  - Section V: benchmark SMIB parameter values (`benchmarkCDMParams`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_10889

open Matrix

/-! ### 1. Fifth-Order Control-Design Model Parameters -/

/-- Parameter structure for the fifth-order Control-Design Model (CDM) of the SMIB system. -/
@[ext]
structure CDMParams : Type where
  /-- $q$-axis transient voltage self-decay coefficient $f_{11}$. -/
  f11 : ℝ
  /-- $q$-axis transient voltage $\cos(\delta - \alpha)$ coupling coefficient $f_{12}$. -/
  f12 : ℝ
  /-- $q$-axis transient voltage $\sin(\delta - \alpha)$ coupling coefficient $f_{13}$. -/
  f13 : ℝ
  /-- Excitation field EMF input gain $g_{11}$. -/
  g11 : ℝ
  /-- Swing equation quadratic $E'_q$ coefficient $f_{21}$. -/
  f21 : ℝ
  /-- Swing equation $E'_q \cos(\delta - \alpha)$ coupling coefficient $f_{22}$. -/
  f22 : ℝ
  /-- Swing equation $E'_q \sin(\delta - \alpha)$ coupling coefficient $f_{23}$. -/
  f23 : ℝ
  /-- Swing equation $\sin(\delta - \alpha)\cos(\delta - \alpha)$ coefficient $f_{24}$. -/
  f24 : ℝ
  /-- Swing equation $\cos^2(\delta - \alpha)$ coefficient $f_{25}$. -/
  f25 : ℝ
  /-- Swing equation $\sin^2(\delta - \alpha)$ coefficient $f_{26}$. -/
  f26 : ℝ
  /-- Rotor angular speed damping coefficient $f_{27}$. -/
  f27 : ℝ
  /-- Mechanical torque coupling coefficient $f_{28}$. -/
  f28 : ℝ
  /-- Turbine self-decay coefficient $f_{41}$. -/
  f41 : ℝ
  /-- Turbine gate-opening gain $f_{42}$. -/
  f42 : ℝ
  /-- Speed-governor frequency droop feedback coefficient $f_{51}$. -/
  f51 : ℝ
  /-- Speed-governor self-decay coefficient $f_{52}$. -/
  f52 : ℝ
  /-- Turbine valve control input gain $g_{55}$. -/
  g55 : ℝ
  /-- Direct-axis terminal voltage $E'_q$ coefficient $V_{d1}$. -/
  Vd1 : ℝ
  /-- Direct-axis terminal voltage $\cos(\delta - \alpha)$ coefficient $V_{d2}$. -/
  Vd2 : ℝ
  /-- Direct-axis terminal voltage $\sin(\delta - \alpha)$ coefficient $V_{d3}$. -/
  Vd3 : ℝ
  /-- Quadrature-axis terminal voltage $E'_q$ coefficient $V_{q1}$. -/
  Vq1 : ℝ
  /-- Quadrature-axis terminal voltage $\cos(\delta - \alpha)$ coefficient $V_{q2}$. -/
  Vq2 : ℝ
  /-- Quadrature-axis terminal voltage $\sin(\delta - \alpha)$ coefficient $V_{q3}$. -/
  Vq3 : ℝ
  /-- Infinite-bus RMS voltage $V_\infty$. -/
  VInf : ℝ
  /-- Infinite-bus load angle $\alpha$ (radians). -/
  alpha : ℝ

/-- Canonical derivation of the fifth-order CDM parameters from physical synchronous-machine,
turbine-governor, excitation, and transmission-line parameters. -/
noncomputable def cdmParamsOfPhysical
    (Ld LdPrime Lq LF _MF r rF Re Le H omegaR D KT tauT KG tauG RT _k VInf alpha : ℝ) :
    CDMParams :=
  let L1 := Lq + Le
  let L2 := Ld - LdPrime
  let L3 := LdPrime + Le
  let L4 := Lq - LdPrime
  let R1 := r + Re
  let M1 := R1 ^ 2 + L3 * L1
  let tauD0Prime := LF / rF
  let tauJ := 2 * H * omegaR
  { f11 := -(1 + L2 * L1 / M1) / tauD0Prime
    f12 := L2 * L1 * VInf / (M1 * tauD0Prime)
    f13 := L2 * R1 * VInf / (M1 * tauD0Prime)
    g11 := 1 / tauD0Prime
    f21 := -(R1 / (M1 * tauJ) + L4 * L1 * R1 / (M1 ^ 2 * tauJ))
    f22 := (R1 / (M1 * tauJ) + 2 * L4 * L1 * R1 / (M1 ^ 2 * tauJ)) * VInf
    f23 := -(L3 / (M1 * tauJ) + L4 * L1 * L3 / (M1 ^ 2 * tauJ) -
      L4 * R1 ^ 2 / (M1 ^ 2 * tauJ)) * VInf
    f24 := -(L4 * R1 ^ 2 / (M1 ^ 2 * tauJ) - L4 * L1 * L3 / (M1 ^ 2 * tauJ)) * VInf ^ 2
    f25 := -(L4 * L1 * R1 * VInf ^ 2 / (M1 ^ 2 * tauJ))
    f26 := L4 * L3 * R1 * VInf ^ 2 / (M1 ^ 2 * tauJ)
    f27 := -D / tauJ
    f28 := 1 / tauJ
    f41 := -1 / tauT
    f42 := KT / tauT
    f51 := -KG / (tauG * RT)
    f52 := -1 / tauG
    g55 := KG / tauG
    Vd1 := -Lq * R1 / M1
    Vd2 := VInf * Lq * R1 / M1
    Vd3 := -VInf * Lq * L3 / M1
    Vq1 := -LdPrime * L1 / M1
    Vq2 := VInf * LdPrime * L1 / M1
    Vq3 := VInf * LdPrime * R1 / M1
    VInf := VInf
    alpha := alpha }

/-- Definitional equation for `cdmParamsOfPhysical`. -/
theorem cdmParamsOfPhysical_def
    (Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha : ℝ) :
    cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha =
      let L1 := Lq + Le
      let L2 := Ld - LdPrime
      let L3 := LdPrime + Le
      let L4 := Lq - LdPrime
      let R1 := r + Re
      let M1 := R1 ^ 2 + L3 * L1
      let tauD0Prime := LF / rF
      let tauJ := 2 * H * omegaR
      { f11 := -(1 + L2 * L1 / M1) / tauD0Prime
        f12 := L2 * L1 * VInf / (M1 * tauD0Prime)
        f13 := L2 * R1 * VInf / (M1 * tauD0Prime)
        g11 := 1 / tauD0Prime
        f21 := -(R1 / (M1 * tauJ) + L4 * L1 * R1 / (M1 ^ 2 * tauJ))
        f22 := (R1 / (M1 * tauJ) + 2 * L4 * L1 * R1 / (M1 ^ 2 * tauJ)) * VInf
        f23 := -(L3 / (M1 * tauJ) + L4 * L1 * L3 / (M1 ^ 2 * tauJ) -
          L4 * R1 ^ 2 / (M1 ^ 2 * tauJ)) * VInf
        f24 := -(L4 * R1 ^ 2 / (M1 ^ 2 * tauJ) - L4 * L1 * L3 / (M1 ^ 2 * tauJ)) * VInf ^ 2
        f25 := -(L4 * L1 * R1 * VInf ^ 2 / (M1 ^ 2 * tauJ))
        f26 := L4 * L3 * R1 * VInf ^ 2 / (M1 ^ 2 * tauJ)
        f27 := -D / tauJ
        f28 := 1 / tauJ
        f41 := -1 / tauT
        f42 := KT / tauT
        f51 := -KG / (tauG * RT)
        f52 := -1 / tauG
        g55 := KG / tauG
        Vd1 := -Lq * R1 / M1
        Vd2 := VInf * Lq * R1 / M1
        Vd3 := -VInf * Lq * L3 / M1
        Vq1 := -LdPrime * L1 / M1
        Vq2 := VInf * LdPrime * L1 / M1
        Vq3 := VInf * LdPrime * R1 / M1
        VInf := VInf
        alpha := alpha } :=
  rfl

section PhysicalProjections

variable (Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha : ℝ)

@[simp, grind =]
theorem cdmParamsOfPhysical_f11 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f11 =
      -(1 + (Ld - LdPrime) * (Lq + Le) /
        ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le))) / (LF / rF) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f12 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f12 =
      (Ld - LdPrime) * (Lq + Le) * VInf /
        (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (LF / rF)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f13 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f13 =
      (Ld - LdPrime) * (r + Re) * VInf /
        (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (LF / rF)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_g11 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).g11 =
      1 / (LF / rF) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f21 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f21 =
      -((r + Re) / (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (2 * H * omegaR)) +
        (Lq - LdPrime) * (Lq + Le) * (r + Re) /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR))) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f22 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f22 =
      ((r + Re) / (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (2 * H * omegaR)) +
        2 * (Lq - LdPrime) * (Lq + Le) * (r + Re) /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR))) * VInf :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f23 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f23 =
      -((LdPrime + Le) / (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (2 * H * omegaR)) +
        (Lq - LdPrime) * (Lq + Le) * (LdPrime + Le) /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR)) -
        (Lq - LdPrime) * (r + Re) ^ 2 /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR))) * VInf :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f24 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f24 =
      -((Lq - LdPrime) * (r + Re) ^ 2 /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR)) -
        (Lq - LdPrime) * (Lq + Le) * (LdPrime + Le) /
          (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR))) * VInf ^ 2 :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f25 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f25 =
      -((Lq - LdPrime) * (Lq + Le) * (r + Re) * VInf ^ 2 /
        (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR))) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f26 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f26 =
      (Lq - LdPrime) * (LdPrime + Le) * (r + Re) * VInf ^ 2 /
        (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) ^ 2 * (2 * H * omegaR)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f27 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f27 =
      -D / (2 * H * omegaR) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f28 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f28 =
      1 / (2 * H * omegaR) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f41 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f41 =
      -1 / tauT :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f42 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f42 =
      KT / tauT :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f51 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f51 =
      -KG / (tauG * RT) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_f52 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).f52 =
      -1 / tauG :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_g55 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).g55 =
      KG / tauG :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vd1 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vd1 =
      -Lq * (r + Re) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vd2 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vd2 =
      VInf * Lq * (r + Re) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vd3 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vd3 =
      -VInf * Lq * (LdPrime + Le) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vq1 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vq1 =
      -LdPrime * (Lq + Le) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vq2 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vq2 =
      VInf * LdPrime * (Lq + Le) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_Vq3 :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).Vq3 =
      VInf * LdPrime * (r + Re) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_VInf :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).VInf =
      VInf :=
  rfl

@[simp, grind =]
theorem cdmParamsOfPhysical_alpha :
    (cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha).alpha =
      alpha :=
  rfl

end PhysicalProjections

/-- Benchmark fifth-order CDM parameters in the per-unit system from the Section V numerical
case studies. -/
noncomputable def benchmarkCDMParams : CDMParams where
  f11 := -0.5517
  f12 := 0.3822
  f13 := 0.0037
  g11 := 0.1695
  f21 := -0.0101
  f22 := 0.0171
  f23 := -0.3269
  f24 := 0.2235
  f25 := -0.0069
  f26 := 0.0022
  f27 := 0
  f28 := 0.2110
  f41 := -2
  f42 := 2
  f51 := -0.2500
  f52 := -5
  g55 := 5
  Vd1 := -0.0249
  Vd2 := 0.0249
  Vd3 := -0.8037
  Vq1 := -0.3797
  Vq2 := 0.3797
  Vq3 := 0.0037
  VInf := 1
  alpha := 3.5598 * Real.pi / 180

/-- Definitional equation for `benchmarkCDMParams`. -/
theorem benchmarkCDMParams_def :
    benchmarkCDMParams =
      { f11 := -0.5517
        f12 := 0.3822
        f13 := 0.0037
        g11 := 0.1695
        f21 := -0.0101
        f22 := 0.0171
        f23 := -0.3269
        f24 := 0.2235
        f25 := -0.0069
        f26 := 0.0022
        f27 := 0
        f28 := 0.2110
        f41 := -2
        f42 := 2
        f51 := -0.2500
        f52 := -5
        g55 := 5
        Vd1 := -0.0249
        Vd2 := 0.0249
        Vd3 := -0.8037
        Vq1 := -0.3797
        Vq2 := 0.3797
        Vq3 := 0.0037
        VInf := 1
        alpha := 3.5598 * Real.pi / 180 } :=
  rfl

/-! ### 2. Fifth-Order CDM State-Space Dynamics and Regulated Outputs -/

/-- Nonlinear drift vector field $f(x) \in \mathbb{R}^5$ of the fifth-order SMIB control-design
model, with state $x = [E'_q, \omega, \delta, T_m, G_V]^{\mathrm{T}}$. -/
noncomputable def cdmDrift (c : CDMParams) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![c.f11 * x 0 + c.f12 * Real.cos (x 2 - c.alpha) + c.f13 * Real.sin (x 2 - c.alpha),
    c.f21 * x 0 ^ 2 + c.f22 * x 0 * Real.cos (x 2 - c.alpha) +
      c.f23 * x 0 * Real.sin (x 2 - c.alpha) +
      c.f24 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
      c.f25 * Real.cos (x 2 - c.alpha) ^ 2 + c.f26 * Real.sin (x 2 - c.alpha) ^ 2 +
      c.f27 * x 1 + c.f28 * x 3,
    x 1 - 1,
    c.f41 * x 3 + c.f42 * x 4,
    c.f51 * x 1 + c.f52 * x 4]

/-- Definitional equation for `cdmDrift`. -/
theorem cdmDrift_def (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x =
      ![c.f11 * x 0 + c.f12 * Real.cos (x 2 - c.alpha) + c.f13 * Real.sin (x 2 - c.alpha),
        c.f21 * x 0 ^ 2 + c.f22 * x 0 * Real.cos (x 2 - c.alpha) +
          c.f23 * x 0 * Real.sin (x 2 - c.alpha) +
          c.f24 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
          c.f25 * Real.cos (x 2 - c.alpha) ^ 2 + c.f26 * Real.sin (x 2 - c.alpha) ^ 2 +
          c.f27 * x 1 + c.f28 * x 3,
        x 1 - 1,
        c.f41 * x 3 + c.f42 * x 4,
        c.f51 * x 1 + c.f52 * x 4] :=
  rfl

@[simp, grind =]
theorem cdmDrift_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x 0 =
      c.f11 * x 0 + c.f12 * Real.cos (x 2 - c.alpha) + c.f13 * Real.sin (x 2 - c.alpha) :=
  rfl

@[simp, grind =]
theorem cdmDrift_one (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x 1 =
      c.f21 * x 0 ^ 2 + c.f22 * x 0 * Real.cos (x 2 - c.alpha) +
        c.f23 * x 0 * Real.sin (x 2 - c.alpha) +
        c.f24 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
        c.f25 * Real.cos (x 2 - c.alpha) ^ 2 + c.f26 * Real.sin (x 2 - c.alpha) ^ 2 +
        c.f27 * x 1 + c.f28 * x 3 :=
  rfl

@[simp, grind =]
theorem cdmDrift_two (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x 2 = x 1 - 1 :=
  rfl

@[simp, grind =]
theorem cdmDrift_three (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x 3 = c.f41 * x 3 + c.f42 * x 4 :=
  rfl

@[simp, grind =]
theorem cdmDrift_four (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmDrift c x 4 = c.f51 * x 1 + c.f52 * x 4 :=
  rfl

/-- Constant $5 \times 2$ control input matrix $g$ of the fifth-order SMIB CDM. -/
def cdmInput (c : CDMParams) : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![c.g11, 0],
      ![0, 0],
      ![0, 0],
      ![0, 0],
      ![0, c.g55]]

/-- Definitional equation for `cdmInput`. -/
theorem cdmInput_def (c : CDMParams) :
    cdmInput c =
      Matrix.of
        ![![c.g11, 0],
          ![0, 0],
          ![0, 0],
          ![0, 0],
          ![0, c.g55]] :=
  rfl

/-- First column $g_1 = [g_{11}, 0, 0, 0, 0]^{\mathrm{T}}$ of the CDM input matrix
corresponding to the excitation field EMF $E_{FD}$. -/
def cdmInputCol1 (c : CDMParams) : Fin 5 → ℝ := ![c.g11, 0, 0, 0, 0]

/-- Definitional equation for `cdmInputCol1`. -/
theorem cdmInputCol1_def (c : CDMParams) :
    cdmInputCol1 c = ![c.g11, 0, 0, 0, 0] :=
  rfl

@[simp, grind =]
theorem cdmInputCol1_zero (c : CDMParams) : cdmInputCol1 c 0 = c.g11 := rfl

@[simp, grind =]
theorem cdmInputCol1_one (c : CDMParams) : cdmInputCol1 c 1 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol1_two (c : CDMParams) : cdmInputCol1 c 2 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol1_three (c : CDMParams) : cdmInputCol1 c 3 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol1_four (c : CDMParams) : cdmInputCol1 c 4 = 0 := rfl

/-- Second column $g_2 = [0, 0, 0, 0, g_{55}]^{\mathrm{T}}$ of the CDM input matrix
corresponding to the turbine valve control $u_T$. -/
def cdmInputCol2 (c : CDMParams) : Fin 5 → ℝ := ![0, 0, 0, 0, c.g55]

/-- Definitional equation for `cdmInputCol2`. -/
theorem cdmInputCol2_def (c : CDMParams) :
    cdmInputCol2 c = ![0, 0, 0, 0, c.g55] :=
  rfl

@[simp, grind =]
theorem cdmInputCol2_zero (c : CDMParams) : cdmInputCol2 c 0 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol2_one (c : CDMParams) : cdmInputCol2 c 1 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol2_two (c : CDMParams) : cdmInputCol2 c 2 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol2_three (c : CDMParams) : cdmInputCol2 c 3 = 0 := rfl

@[simp, grind =]
theorem cdmInputCol2_four (c : CDMParams) : cdmInputCol2 c 4 = c.g55 := rfl

/-- Column decomposition of the CDM input action $g u = u_1 g_1 + u_2 g_2$. -/
theorem cdmInput_mulVec_eq (c : CDMParams) (u : Fin 2 → ℝ) :
    cdmInput c *ᵥ u = u 0 • cdmInputCol1 c + u 1 • cdmInputCol2 c := by
  ext i
  fin_cases i <;>
    simp [cdmInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

@[simp, grind =]
theorem cdmInput_mulVec_zero (c : CDMParams) (u : Fin 2 → ℝ) :
    (cdmInput c *ᵥ u) 0 = c.g11 * u 0 := by
  rw [cdmInput_mulVec_eq]
  simp [mul_comm]

@[simp, grind =]
theorem cdmInput_mulVec_one (c : CDMParams) (u : Fin 2 → ℝ) :
    (cdmInput c *ᵥ u) 1 = 0 := by
  rw [cdmInput_mulVec_eq]
  simp

@[simp, grind =]
theorem cdmInput_mulVec_two (c : CDMParams) (u : Fin 2 → ℝ) :
    (cdmInput c *ᵥ u) 2 = 0 := by
  rw [cdmInput_mulVec_eq]
  simp

@[simp, grind =]
theorem cdmInput_mulVec_three (c : CDMParams) (u : Fin 2 → ℝ) :
    (cdmInput c *ᵥ u) 3 = 0 := by
  rw [cdmInput_mulVec_eq]
  simp

@[simp, grind =]
theorem cdmInput_mulVec_four (c : CDMParams) (u : Fin 2 → ℝ) :
    (cdmInput c *ᵥ u) 4 = c.g55 * u 1 := by
  rw [cdmInput_mulVec_eq]
  simp [mul_comm]

/-- Full right-hand side $\dot{x} = f(x) + g u$ of the fifth-order SMIB CDM state-space
dynamics. -/
noncomputable def cdmRhs (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) : Fin 5 → ℝ :=
  cdmDrift c x + cdmInput c *ᵥ u

/-- Definitional equation for `cdmRhs`. -/
theorem cdmRhs_def (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    cdmRhs c x u = cdmDrift c x + cdmInput c *ᵥ u :=
  rfl

@[simp, grind =]
theorem cdmRhs_apply (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) (i : Fin 5) :
    cdmRhs c x u i = cdmDrift c x i + (cdmInput c *ᵥ u) i :=
  rfl

/-- Direct-axis terminal voltage $V_d(x)$ in the fifth-order CDM. -/
noncomputable def cdmVd (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  c.Vd1 * x 0 + c.Vd2 * Real.cos (x 2 - c.alpha) + c.Vd3 * Real.sin (x 2 - c.alpha)

/-- Definitional equation for `cdmVd`. -/
theorem cdmVd_def (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVd c x =
      c.Vd1 * x 0 + c.Vd2 * Real.cos (x 2 - c.alpha) + c.Vd3 * Real.sin (x 2 - c.alpha) :=
  rfl

@[simp, grind =]
theorem cdmVd_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVd c x =
      c.Vd1 * x 0 + c.Vd2 * Real.cos (x 2 - c.alpha) + c.Vd3 * Real.sin (x 2 - c.alpha) :=
  rfl

/-- Quadrature-axis terminal voltage $V_q(x)$ in the fifth-order CDM. -/
noncomputable def cdmVq (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  c.Vq1 * x 0 + c.Vq2 * Real.cos (x 2 - c.alpha) + c.Vq3 * Real.sin (x 2 - c.alpha) + x 0

/-- Definitional equation for `cdmVq`. -/
theorem cdmVq_def (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVq c x =
      c.Vq1 * x 0 + c.Vq2 * Real.cos (x 2 - c.alpha) + c.Vq3 * Real.sin (x 2 - c.alpha) + x 0 :=
  rfl

@[simp, grind =]
theorem cdmVq_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVq c x =
      c.Vq1 * x 0 + c.Vq2 * Real.cos (x 2 - c.alpha) + c.Vq3 * Real.sin (x 2 - c.alpha) + x 0 :=
  rfl

/-- Generator terminal voltage magnitude $V_t(x) = \sqrt{V_d(x)^2 + V_q(x)^2}$. -/
noncomputable def cdmVt (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (cdmVd c x ^ 2 + cdmVq c x ^ 2)

/-- Definitional equation for `cdmVt`. -/
theorem cdmVt_def (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVt c x = Real.sqrt (cdmVd c x ^ 2 + cdmVq c x ^ 2) :=
  rfl

@[simp, grind =]
theorem cdmVt_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmVt c x = Real.sqrt (cdmVd c x ^ 2 + cdmVq c x ^ 2) :=
  rfl

/-- Regulated MIMO output vector $y(x) = [V_t(x), \omega]^{\mathrm{T}} \in \mathbb{R}^2$ of
the fifth-order CDM. -/
noncomputable def cdmOutput (c : CDMParams) (x : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![cdmVt c x, x 1]

/-- Definitional equation for `cdmOutput`. -/
theorem cdmOutput_def (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmOutput c x = ![cdmVt c x, x 1] :=
  rfl

@[simp, grind =]
theorem cdmOutput_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmOutput c x 0 = cdmVt c x :=
  rfl

@[simp, grind =]
theorem cdmOutput_one (c : CDMParams) (x : Fin 5 → ℝ) :
    cdmOutput c x 1 = x 1 :=
  rfl

/-- Steady-state equilibrium condition $f(x_0) + g u_0 = 0$ for the fifth-order CDM. -/
def cdmIsEquilibrium (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) : Prop :=
  cdmRhs c x u = 0

/-- Definitional characterization of `cdmIsEquilibrium`. -/
theorem cdmIsEquilibrium_def (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    cdmIsEquilibrium c x u ↔ cdmRhs c x u = 0 :=
  Iff.rfl

@[simp, grind =]
theorem cdmIsEquilibrium_iff (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    cdmIsEquilibrium c x u ↔
      cdmDrift c x 0 + c.g11 * u 0 = 0 ∧
      cdmDrift c x 1 = 0 ∧
      x 1 - 1 = 0 ∧
      c.f41 * x 3 + c.f42 * x 4 = 0 ∧
      c.f51 * x 1 + c.f52 * x 4 + c.g55 * u 1 = 0 := by
  rw [cdmIsEquilibrium_def, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [cdmRhs_apply] using h 0
    · simpa [cdmRhs_apply] using h 1
    · simpa [cdmRhs_apply] using h 2
    · simpa [cdmRhs_apply] using h 3
    · simpa [cdmRhs_apply] using h 4
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i
    · simpa [cdmRhs_apply] using h0
    · simpa [cdmRhs_apply] using h1
    · simpa [cdmRhs_apply] using h2
    · simpa [cdmRhs_apply] using h3
    · simpa [cdmRhs_apply] using h4

/-! ### 3. Smoothness Regularity (`ContDiff ℝ ⊤`) -/

private lemma contDiff_coord (i : Fin 5) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff

private lemma contDiff_cos_sub (alpha : ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => Real.cos (x 2 - alpha)) :=
  Real.contDiff_cos.comp ((contDiff_coord 2).sub contDiff_const)

private lemma contDiff_sin_sub (alpha : ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => Real.sin (x 2 - alpha)) :=
  Real.contDiff_sin.comp ((contDiff_coord 2).sub contDiff_const)

/-- The fifth-order CDM drift vector field `cdmDrift c` is $C^\infty$ smooth on $\mathbb{R}^5$. -/
theorem contDiff_cdmDrift (c : CDMParams) : ContDiff ℝ ⊤ (cdmDrift c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ⊤
      (fun x : Fin 5 → ℝ =>
        c.f11 * x 0 + c.f12 * Real.cos (x 2 - c.alpha) + c.f13 * Real.sin (x 2 - c.alpha))
    exact (((contDiff_const (c := c.f11)).mul (contDiff_coord 0)).add
      ((contDiff_const (c := c.f12)).mul (contDiff_cos_sub c.alpha))).add
      ((contDiff_const (c := c.f13)).mul (contDiff_sin_sub c.alpha))
  · change ContDiff ℝ ⊤
      (fun x : Fin 5 → ℝ =>
        c.f21 * x 0 ^ 2 + c.f22 * x 0 * Real.cos (x 2 - c.alpha) +
          c.f23 * x 0 * Real.sin (x 2 - c.alpha) +
          c.f24 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
          c.f25 * Real.cos (x 2 - c.alpha) ^ 2 + c.f26 * Real.sin (x 2 - c.alpha) ^ 2 +
          c.f27 * x 1 + c.f28 * x 3)
    have h1 := ((contDiff_const (c := c.f21)).mul ((contDiff_coord 0).pow 2)).add
      (((contDiff_const (c := c.f22)).mul (contDiff_coord 0)).mul (contDiff_cos_sub c.alpha))
    have h2 := h1.add
      (((contDiff_const (c := c.f23)).mul (contDiff_coord 0)).mul (contDiff_sin_sub c.alpha))
    have h3 := h2.add
      (((contDiff_const (c := c.f24)).mul (contDiff_sin_sub c.alpha)).mul
        (contDiff_cos_sub c.alpha))
    have h4 := h3.add ((contDiff_const (c := c.f25)).mul ((contDiff_cos_sub c.alpha).pow 2))
    have h5 := h4.add ((contDiff_const (c := c.f26)).mul ((contDiff_sin_sub c.alpha).pow 2))
    exact (h5.add ((contDiff_const (c := c.f27)).mul (contDiff_coord 1))).add
      ((contDiff_const (c := c.f28)).mul (contDiff_coord 3))
  · change ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => x 1 - 1)
    exact (contDiff_coord 1).sub contDiff_const
  · change ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => c.f41 * x 3 + c.f42 * x 4)
    exact ((contDiff_const (c := c.f41)).mul (contDiff_coord 3)).add
      ((contDiff_const (c := c.f42)).mul (contDiff_coord 4))
  · change ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ => c.f51 * x 1 + c.f52 * x 4)
    exact ((contDiff_const (c := c.f51)).mul (contDiff_coord 1)).add
      ((contDiff_const (c := c.f52)).mul (contDiff_coord 4))

/-- The $d$-axis terminal voltage `cdmVd c` is $C^\infty$ smooth on $\mathbb{R}^5$. -/
theorem contDiff_cdmVd (c : CDMParams) : ContDiff ℝ ⊤ (cdmVd c) := by
  change ContDiff ℝ ⊤
    (fun x : Fin 5 → ℝ =>
      c.Vd1 * x 0 + c.Vd2 * Real.cos (x 2 - c.alpha) + c.Vd3 * Real.sin (x 2 - c.alpha))
  exact (((contDiff_const (c := c.Vd1)).mul (contDiff_coord 0)).add
    ((contDiff_const (c := c.Vd2)).mul (contDiff_cos_sub c.alpha))).add
    ((contDiff_const (c := c.Vd3)).mul (contDiff_sin_sub c.alpha))

/-- The $q$-axis terminal voltage `cdmVq c` is $C^\infty$ smooth on $\mathbb{R}^5$. -/
theorem contDiff_cdmVq (c : CDMParams) : ContDiff ℝ ⊤ (cdmVq c) := by
  change ContDiff ℝ ⊤
    (fun x : Fin 5 → ℝ =>
      c.Vq1 * x 0 + c.Vq2 * Real.cos (x 2 - c.alpha) + c.Vq3 * Real.sin (x 2 - c.alpha) + x 0)
  exact ((((contDiff_const (c := c.Vq1)).mul (contDiff_coord 0)).add
    ((contDiff_const (c := c.Vq2)).mul (contDiff_cos_sub c.alpha))).add
    ((contDiff_const (c := c.Vq3)).mul (contDiff_sin_sub c.alpha))).add
    (contDiff_coord 0)

/-- The terminal voltage magnitude `cdmVt c` is $C^\infty$ smooth at every state $x$ where
$V_t(x) \neq 0$ (equivalently $V_d(x)^2 + V_q(x)^2 > 0$). -/
theorem contDiffAt_cdmVt (c : CDMParams) (x : Fin 5 → ℝ) (hVt : cdmVt c x ≠ 0) :
    ContDiffAt ℝ ⊤ (cdmVt c) x := by
  have hsq : cdmVd c x ^ 2 + cdmVq c x ^ 2 ≠ 0 := by
    intro hzero
    apply hVt
    rw [cdmVt_def, hzero, Real.sqrt_zero]
  exact (((contDiff_cdmVd c).pow 2).add ((contDiff_cdmVq c).pow 2)).contDiffAt.sqrt hsq

/-- The regulated output map `cdmOutput c` is $C^\infty$ smooth at every state $x$ where
$V_t(x) \neq 0$. -/
theorem contDiffAt_cdmOutput (c : CDMParams) (x : Fin 5 → ℝ) (hVt : cdmVt c x ≠ 0) :
    ContDiffAt ℝ ⊤ (cdmOutput c) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · change ContDiffAt ℝ ⊤ (cdmVt c) x
    exact contDiffAt_cdmVt c x hVt
  · change ContDiffAt ℝ ⊤ (fun y : Fin 5 → ℝ => y 1) x
    exact (contDiff_coord 1).contDiffAt

/-! ### 4. Quasi-Steady Model Reduction and $E'_q$ / $V_F$ Reconstruction -/

/-- Quasi-steady $d$-axis stator RMS current $I_d$ obtained by solving the quasi-steady stator
and infinite-bus algebraic equations. -/
noncomputable def cdmStatorId
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) : ℝ :=
  let L1 := Lq + Le
  let L3 := LdPrime + Le
  let R1 := r + Re
  let M1 := R1 ^ 2 + L3 * L1
  (-L1 * EqPrime + VInf * L1 * Real.cos (delta - alpha) +
    VInf * R1 * Real.sin (delta - alpha)) / M1

/-- Definitional equation for `cdmStatorId`. -/
theorem cdmStatorId_def
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) :
    cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta =
      (-((Lq + Le) * EqPrime) + VInf * (Lq + Le) * Real.cos (delta - alpha) +
        VInf * (r + Re) * Real.sin (delta - alpha)) /
        ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) := by
  simp only [cdmStatorId]
  ring

@[simp, grind =]
theorem cdmStatorId_apply
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) :
    cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta =
      (-((Lq + Le) * EqPrime) + VInf * (Lq + Le) * Real.cos (delta - alpha) +
        VInf * (r + Re) * Real.sin (delta - alpha)) /
        ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  cdmStatorId_def LdPrime Lq r Re Le VInf alpha EqPrime delta

/-- Quasi-steady $q$-axis stator RMS current $I_q$ obtained by solving the quasi-steady stator
and infinite-bus algebraic equations. -/
noncomputable def cdmStatorIq
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) : ℝ :=
  let L1 := Lq + Le
  let L3 := LdPrime + Le
  let R1 := r + Re
  let M1 := R1 ^ 2 + L3 * L1
  (R1 * EqPrime - VInf * R1 * Real.cos (delta - alpha) +
    VInf * L3 * Real.sin (delta - alpha)) / M1

/-- Definitional equation for `cdmStatorIq`. -/
theorem cdmStatorIq_def
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) :
    cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta =
      ((r + Re) * EqPrime - VInf * (r + Re) * Real.cos (delta - alpha) +
        VInf * (LdPrime + Le) * Real.sin (delta - alpha)) /
        ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) := by
  simp only [cdmStatorIq]

@[simp, grind =]
theorem cdmStatorIq_apply
    (LdPrime Lq r Re Le VInf alpha EqPrime delta : ℝ) :
    cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta =
      ((r + Re) * EqPrime - VInf * (r + Re) * Real.cos (delta - alpha) +
        VInf * (LdPrime + Le) * Real.sin (delta - alpha)) /
        ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  cdmStatorIq_def LdPrime Lq r Re Le VInf alpha EqPrime delta

/-- Stator air-gap RMS voltage $E = E'_q - (L_d - L'_d) I_d$ in the one-axis generator model. -/
def cdmAirGapE (Ld LdPrime EqPrime Id : ℝ) : ℝ :=
  EqPrime - (Ld - LdPrime) * Id

/-- Definitional equation for `cdmAirGapE`. -/
theorem cdmAirGapE_def (Ld LdPrime EqPrime Id : ℝ) :
    cdmAirGapE Ld LdPrime EqPrime Id = EqPrime - (Ld - LdPrime) * Id :=
  rfl

@[simp, grind =]
theorem cdmAirGapE_apply (Ld LdPrime EqPrime Id : ℝ) :
    cdmAirGapE Ld LdPrime EqPrime Id = EqPrime - (Ld - LdPrime) * Id :=
  rfl

/-- Air-gap voltage reconstruction coefficient $e_{11} = 1 + L_1 L_2 / M_1$. -/
noncomputable def e11 (Ld LdPrime Lq r Re Le : ℝ) : ℝ :=
  let L1 := Lq + Le
  let L2 := Ld - LdPrime
  let L3 := LdPrime + Le
  let M1 := (r + Re) ^ 2 + L3 * L1
  1 + L1 * L2 / M1

/-- Definitional equation for `e11`. -/
theorem e11_def (Ld LdPrime Lq r Re Le : ℝ) :
    e11 Ld LdPrime Lq r Re Le =
      1 + (Lq + Le) * (Ld - LdPrime) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem e11_apply (Ld LdPrime Lq r Re Le : ℝ) :
    e11 Ld LdPrime Lq r Re Le =
      1 + (Lq + Le) * (Ld - LdPrime) / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

/-- Air-gap voltage reconstruction coefficient $e_{12} = L_1 L_2 V_\infty / M_1$. -/
noncomputable def e12 (Ld LdPrime Lq r Re Le VInf : ℝ) : ℝ :=
  let L1 := Lq + Le
  let L2 := Ld - LdPrime
  let L3 := LdPrime + Le
  let M1 := (r + Re) ^ 2 + L3 * L1
  L1 * L2 * VInf / M1

/-- Definitional equation for `e12`. -/
theorem e12_def (Ld LdPrime Lq r Re Le VInf : ℝ) :
    e12 Ld LdPrime Lq r Re Le VInf =
      (Lq + Le) * (Ld - LdPrime) * VInf / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem e12_apply (Ld LdPrime Lq r Re Le VInf : ℝ) :
    e12 Ld LdPrime Lq r Re Le VInf =
      (Lq + Le) * (Ld - LdPrime) * VInf / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

/-- Air-gap voltage reconstruction coefficient $e_{13} = R_1 L_2 V_\infty / M_1$. -/
noncomputable def e13 (Ld LdPrime Lq r Re Le VInf : ℝ) : ℝ :=
  let L1 := Lq + Le
  let L2 := Ld - LdPrime
  let L3 := LdPrime + Le
  let R1 := r + Re
  let M1 := R1 ^ 2 + L3 * L1
  R1 * L2 * VInf / M1

/-- Definitional equation for `e13`. -/
theorem e13_def (Ld LdPrime Lq r Re Le VInf : ℝ) :
    e13 Ld LdPrime Lq r Re Le VInf =
      (r + Re) * (Ld - LdPrime) * VInf / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

@[simp, grind =]
theorem e13_apply (Ld LdPrime Lq r Re Le VInf : ℝ) :
    e13 Ld LdPrime Lq r Re Le VInf =
      (r + Re) * (Ld - LdPrime) * VInf / ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) :=
  rfl

/-- Field-current to air-gap voltage coefficient $e_{14} = \omega_R k M_F$. -/
def e14 (omegaR k MF : ℝ) : ℝ :=
  omegaR * k * MF

/-- Definitional equation for `e14`. -/
theorem e14_def (omegaR k MF : ℝ) :
    e14 omegaR k MF = omegaR * k * MF :=
  rfl

@[simp, grind =]
theorem e14_apply (omegaR k MF : ℝ) :
    e14 omegaR k MF = omegaR * k * MF :=
  rfl

/-- Excitation EMF to physical field-voltage ratio $e_{15} = r_F / (\omega_R k M_F)$. -/
noncomputable def e15 (rF omegaR k MF : ℝ) : ℝ :=
  rF / (omegaR * k * MF)

/-- Definitional equation for `e15`. -/
theorem e15_def (rF omegaR k MF : ℝ) :
    e15 rF omegaR k MF = rF / (omegaR * k * MF) :=
  rfl

@[simp, grind =]
theorem e15_apply (rF omegaR k MF : ℝ) :
    e15 rF omegaR k MF = rF / (omegaR * k * MF) :=
  rfl

/-- Uniqueness of the solution $(I_d, I_q)$ to the $2 \times 2$ quasi-steady stator algebraic
equations $R_1 I_d + L_1 I_q = V_\infty \sin(\delta - \alpha)$ and
$-L_3 I_d + R_1 I_q = E'_q - V_\infty \cos(\delta - \alpha)$ when $M_1 = R_1^2 + L_3 L_1 \neq 0$. -/
theorem cdmStator_solve_unique
    (LdPrime Lq r Re Le VInf alpha EqPrime delta Id Iq : ℝ)
    (hM1 : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) ≠ 0)
    (hd : (r + Re) * Id + (Lq + Le) * Iq = VInf * Real.sin (delta - alpha))
    (hq : -(LdPrime + Le) * Id + (r + Re) * Iq = EqPrime - VInf * Real.cos (delta - alpha)) :
    Id = cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta ∧
      Iq = cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta := by
  set R1 := r + Re
  set L1 := Lq + Le
  set L3 := LdPrime + Le
  set M1 := R1 ^ 2 + L3 * L1
  have hId_mul :
      M1 * Id = -L1 * EqPrime + VInf * L1 * Real.cos (delta - alpha) +
        VInf * R1 * Real.sin (delta - alpha) := by
    calc
      M1 * Id = R1 * (R1 * Id + L1 * Iq) - L1 * (-L3 * Id + R1 * Iq) := by ring
      _ = R1 * (VInf * Real.sin (delta - alpha)) -
          L1 * (EqPrime - VInf * Real.cos (delta - alpha)) := by rw [hd, hq]
      _ = -L1 * EqPrime + VInf * L1 * Real.cos (delta - alpha) +
          VInf * R1 * Real.sin (delta - alpha) := by ring
  have hIq_mul :
      M1 * Iq = R1 * EqPrime - VInf * R1 * Real.cos (delta - alpha) +
        VInf * L3 * Real.sin (delta - alpha) := by
    calc
      M1 * Iq = L3 * (R1 * Id + L1 * Iq) + R1 * (-L3 * Id + R1 * Iq) := by ring
      _ = L3 * (VInf * Real.sin (delta - alpha)) +
          R1 * (EqPrime - VInf * Real.cos (delta - alpha)) := by rw [hd, hq]
      _ = R1 * EqPrime - VInf * R1 * Real.cos (delta - alpha) +
          VInf * L3 * Real.sin (delta - alpha) := by ring
  constructor
  · rw [cdmStatorId_def]
    exact (eq_div_of_mul_eq hM1 (mul_comm Id M1 ▸ hId_mul)).trans (by ring)
  · rw [cdmStatorIq_def]
    exact eq_div_of_mul_eq hM1 (mul_comm Iq M1 ▸ hIq_mul)

/-- Quasi-steady-state model reduction: when $M_1 = (r + R_e)^2 + (L'_d + L_e)(L_q + L_e) \neq 0$,
solving the quasi-steady stator equations $R_1 I_d + L_1 I_q = V_\infty \sin(\delta - \alpha)$ and
$-L_3 I_d + R_1 I_q = E'_q - V_\infty \cos(\delta - \alpha)$ determines $(I_d, I_q)$ and yields:
1. the stator air-gap voltage $E = E'_q - L_2 I_d = e_{11} E'_q - e_{12}\cos(\delta - \alpha)
   - e_{13}\sin(\delta - \alpha)$,
2. row 1 of the fifth-order CDM dynamics $(E_{FD} - E)/\tau'_{d0} = f_1(x) + g_{11} E_{FD}$,
3. row 2 of the fifth-order CDM dynamics $(-(E'_q - L_4 I_d) I_q - D\omega + T_m)/\tau_j = f_2(x)$,
4. the $dq$-axis terminal voltages $-L_q I_q = V_d(x)$ and $E'_q + L'_d I_d = V_q(x)$. -/
theorem cdm_quasiSteady_reduction
    (Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha : ℝ)
    (EqPrime omega delta Tm GV EFD Id Iq : ℝ)
    (hM1 : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) ≠ 0)
    (hd : (r + Re) * Id + (Lq + Le) * Iq = VInf * Real.sin (delta - alpha))
    (hq : -(LdPrime + Le) * Id + (r + Re) * Iq = EqPrime - VInf * Real.cos (delta - alpha)) :
    let c := cdmParamsOfPhysical
      Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha
    let x : Fin 5 → ℝ := ![EqPrime, omega, delta, Tm, GV]
    let L2 := Ld - LdPrime
    let L4 := Lq - LdPrime
    let tauD0Prime := LF / rF
    let tauJ := 2 * H * omegaR
    let E := EqPrime - L2 * Id
    (Id = cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta ∧
      Iq = cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta) ∧
      E = e11 Ld LdPrime Lq r Re Le * EqPrime -
        e12 Ld LdPrime Lq r Re Le VInf * Real.cos (delta - alpha) -
        e13 Ld LdPrime Lq r Re Le VInf * Real.sin (delta - alpha) ∧
      (EFD - E) / tauD0Prime = cdmDrift c x 0 + c.g11 * EFD ∧
      (-(EqPrime - L4 * Id) * Iq - D * omega + Tm) / tauJ = cdmDrift c x 1 ∧
      (-Lq * Iq = cdmVd c x ∧ EqPrime + LdPrime * Id = cdmVq c x) := by
  obtain ⟨hId, hIq⟩ := cdmStator_solve_unique
    LdPrime Lq r Re Le VInf alpha EqPrime delta Id Iq hM1 hd hq
  set R1 := r + Re
  set L1 := Lq + Le
  set L2 := Ld - LdPrime
  set L3 := LdPrime + Le
  set L4 := Lq - LdPrime
  set M1 := R1 ^ 2 + L3 * L1
  set cs := Real.cos (delta - alpha)
  set sn := Real.sin (delta - alpha)
  have hM1_eq : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) = M1 := rfl
  have hx0 : (![EqPrime, omega, delta, Tm, GV] : Fin 5 → ℝ) 0 = EqPrime := rfl
  have hx1 : (![EqPrime, omega, delta, Tm, GV] : Fin 5 → ℝ) 1 = omega := rfl
  have hx2 : (![EqPrime, omega, delta, Tm, GV] : Fin 5 → ℝ) 2 = delta := rfl
  have hx3 : (![EqPrime, omega, delta, Tm, GV] : Fin 5 → ℝ) 3 = Tm := rfl
  have hId' : Id = (-L1 * EqPrime + VInf * L1 * cs + VInf * R1 * sn) * M1⁻¹ := by
    rw [hId, cdmStatorId_def, div_eq_mul_inv]
    dsimp only [R1, L1, L3, M1, cs, sn]
    ring
  have hIq' : Iq = (R1 * EqPrime - VInf * R1 * cs + VInf * L3 * sn) * M1⁻¹ := by
    rw [hIq, cdmStatorIq_def, div_eq_mul_inv]
  have hE_eq :
      EqPrime - L2 * Id =
        e11 Ld LdPrime Lq r Re Le * EqPrime -
          e12 Ld LdPrime Lq r Re Le VInf * cs -
          e13 Ld LdPrime Lq r Re Le VInf * sn := by
    rw [hId', e11_def, e12_def, e13_def]
    simp only [div_eq_mul_inv]
    dsimp only [R1, L1, L2, L3, M1, cs, sn]
    ring
  refine ⟨⟨hId, hIq⟩, hE_eq, ?_, ?_, ?_⟩
  · rw [hE_eq, cdmDrift_zero, cdmParamsOfPhysical_f11, cdmParamsOfPhysical_f12,
      cdmParamsOfPhysical_f13, cdmParamsOfPhysical_g11, cdmParamsOfPhysical_alpha,
      e11_def, e12_def, e13_def, hx0, hx2]
    simp only [div_eq_mul_inv, mul_inv]
    dsimp only [cs, sn]
    ring
  · rw [hId', hIq', cdmDrift_one, cdmParamsOfPhysical_f21, cdmParamsOfPhysical_f22,
      cdmParamsOfPhysical_f23, cdmParamsOfPhysical_f24, cdmParamsOfPhysical_f25,
      cdmParamsOfPhysical_f26, cdmParamsOfPhysical_f27, cdmParamsOfPhysical_f28,
      cdmParamsOfPhysical_alpha, hx0, hx1, hx2, hx3]
    simp only [div_eq_mul_inv]
    rw [hM1_eq]
    have hmul1 : (M1 * (2 * H * omegaR))⁻¹ = M1⁻¹ * (2 * H * omegaR)⁻¹ :=
      mul_inv M1 (2 * H * omegaR)
    have hmul2 : (M1 ^ 2 * (2 * H * omegaR))⁻¹ = (M1⁻¹) ^ 2 * (2 * H * omegaR)⁻¹ := by
      rw [mul_inv, inv_pow]
    rw [hmul1, hmul2]
    dsimp only [R1, L1, L3, L4, cs, sn]
    ring
  · constructor
    · rw [hIq', cdmVd_def, cdmParamsOfPhysical_Vd1, cdmParamsOfPhysical_Vd2,
        cdmParamsOfPhysical_Vd3, cdmParamsOfPhysical_alpha, hx0, hx2]
      simp only [div_eq_mul_inv]
      dsimp only [R1, L1, L3, M1, cs, sn]
      ring
    · rw [hId', cdmVq_def, cdmParamsOfPhysical_Vq1, cdmParamsOfPhysical_Vq2,
        cdmParamsOfPhysical_Vq3, cdmParamsOfPhysical_alpha, hx0, hx2]
      simp only [div_eq_mul_inv]
      dsimp only [R1, L1, L3, M1, cs, sn]
      ring

/-- Algebraic reconstruction of the unmeasurable $q$-axis transient voltage $E'_q$ from the
field current $I_F$ and rotor angle $\delta$ when $e_{11} \neq 0$. -/
theorem eqPrime_reconstruction_from_fieldAndAngle
    (c11 c12 c13 c14 E IF EqPrime delta alpha : ℝ)
    (he11 : c11 ≠ 0)
    (hE1 : E = c11 * EqPrime - c12 * Real.cos (delta - alpha) - c13 * Real.sin (delta - alpha))
    (hE2 : E = c14 * IF) :
    EqPrime =
      (c14 / c11) * IF +
        (c12 / c11) * Real.cos (delta - alpha) +
        (c13 / c11) * Real.sin (delta - alpha) := by
  have hmul :
      c11 * EqPrime =
        c14 * IF + c12 * Real.cos (delta - alpha) + c13 * Real.sin (delta - alpha) := by
    linarith
  field_simp
  linarith

/-- Physical-parameter reconstruction of the unmeasurable $q$-axis transient voltage $E'_q$ from
the field current $I_F$ and rotor angle $\delta$ when $M_1 \neq 0$ and $e_{11} \neq 0$. -/
theorem eqPrime_reconstruction_from_fieldAndAngle_of_physical
    (Ld LdPrime Lq r Re Le omegaR k MF VInf alpha EqPrime delta IF : ℝ)
    (hM1 : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) ≠ 0)
    (he11 : e11 Ld LdPrime Lq r Re Le ≠ 0)
    (hAirGap :
      cdmAirGapE Ld LdPrime EqPrime (cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta) =
        e14 omegaR k MF * IF) :
    EqPrime =
      (e14 omegaR k MF / e11 Ld LdPrime Lq r Re Le) * IF +
        (e12 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) *
          Real.cos (delta - alpha) +
        (e13 Ld LdPrime Lq r Re Le VInf / e11 Ld LdPrime Lq r Re Le) *
          Real.sin (delta - alpha) := by
  set Id := cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta
  set Iq := cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta
  have hM1' : (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) ≠ 0 := hM1
  have hId_eq :
      ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Id =
        -((Lq + Le) * EqPrime) + VInf * (Lq + Le) * Real.cos (delta - alpha) +
          VInf * (r + Re) * Real.sin (delta - alpha) := by
    rw [show Id = cdmStatorId LdPrime Lq r Re Le VInf alpha EqPrime delta from rfl, cdmStatorId_def]
    exact mul_div_cancel₀ _ hM1'
  have hIq_eq :
      ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Iq =
        (r + Re) * EqPrime - VInf * (r + Re) * Real.cos (delta - alpha) +
          VInf * (LdPrime + Le) * Real.sin (delta - alpha) := by
    rw [show Iq = cdmStatorIq LdPrime Lq r Re Le VInf alpha EqPrime delta from rfl, cdmStatorIq_def]
    exact mul_div_cancel₀ _ hM1'
  have hd : (r + Re) * Id + (Lq + Le) * Iq = VInf * Real.sin (delta - alpha) := by
    apply mul_left_cancel₀ hM1'
    calc
      ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * ((r + Re) * Id + (Lq + Le) * Iq)
        = (r + Re) * (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Id) +
            (Lq + Le) * (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Iq) := by ring
      _ = (r + Re) * (-((Lq + Le) * EqPrime) + VInf * (Lq + Le) * Real.cos (delta - alpha) +
            VInf * (r + Re) * Real.sin (delta - alpha)) +
            (Lq + Le) * ((r + Re) * EqPrime - VInf * (r + Re) * Real.cos (delta - alpha) +
            VInf * (LdPrime + Le) * Real.sin (delta - alpha)) := by rw [hId_eq, hIq_eq]
      _ = ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (VInf * Real.sin (delta - alpha)) := by
        ring
  have hq : -(LdPrime + Le) * Id + (r + Re) * Iq = EqPrime - VInf * Real.cos (delta - alpha) := by
    apply mul_left_cancel₀ hM1'
    calc
      ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * (-(LdPrime + Le) * Id + (r + Re) * Iq)
        = -(LdPrime + Le) * (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Id) +
            (r + Re) * (((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) * Iq) := by ring
      _ = -(LdPrime + Le) * (-((Lq + Le) * EqPrime) +
            VInf * (Lq + Le) * Real.cos (delta - alpha) +
            VInf * (r + Re) * Real.sin (delta - alpha)) +
            (r + Re) * ((r + Re) * EqPrime - VInf * (r + Re) * Real.cos (delta - alpha) +
            VInf * (LdPrime + Le) * Real.sin (delta - alpha)) := by rw [hId_eq, hIq_eq]
      _ = ((r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le)) *
            (EqPrime - VInf * Real.cos (delta - alpha)) := by ring
  have hred := cdm_quasiSteady_reduction
    Ld LdPrime Lq 1 1 r 1 Re Le 1 1 0 1 1 1 1 1 1 VInf alpha
    EqPrime 1 delta 0 0 0 Id Iq hM1' hd hq
  have hE1 :
      cdmAirGapE Ld LdPrime EqPrime Id =
        e11 Ld LdPrime Lq r Re Le * EqPrime -
          e12 Ld LdPrime Lq r Re Le VInf * Real.cos (delta - alpha) -
          e13 Ld LdPrime Lq r Re Le VInf * Real.sin (delta - alpha) := by
    rw [cdmAirGapE_def]
    exact hred.2.1
  exact eqPrime_reconstruction_from_fieldAndAngle
    (e11 Ld LdPrime Lq r Re Le)
    (e12 Ld LdPrime Lq r Re Le VInf)
    (e13 Ld LdPrime Lq r Re Le VInf)
    (e14 omegaR k MF)
    (cdmAirGapE Ld LdPrime EqPrime Id)
    IF EqPrime delta alpha he11 hE1 hAirGap

/-- Sensorless reconstruction of the unmeasurable $q$-axis transient voltage $E'_q$ from the
field current $I_F$ and $d$-axis stator current $I_d$ without requiring rotor angle $\delta$. -/
theorem eqPrime_reconstruction_sensorless
    (L2 c14 E IF Id EqPrime : ℝ)
    (hE1 : E = EqPrime - L2 * Id)
    (hE2 : E = c14 * IF) :
    EqPrime = c14 * IF + L2 * Id := by
  linarith

/-- Physical-parameter sensorless reconstruction of $E'_q$ from $I_F$ and $I_d$. -/
theorem eqPrime_reconstruction_sensorless_of_physical
    (Ld LdPrime omegaR k MF IF Id EqPrime : ℝ)
    (hAirGap : cdmAirGapE Ld LdPrime EqPrime Id = e14 omegaR k MF * IF) :
    EqPrime = e14 omegaR k MF * IF + (Ld - LdPrime) * Id := by
  rw [cdmAirGapE_def] at hAirGap
  linarith

/-- Bidirectional correlation between the physical excitation field voltage $V_F$ of the
high-fidelity model and the excitation field EMF $E_{FD}$ of the reduced-order CDM. -/
theorem fieldVoltage_correlation_eq
    (omegaR k MF rF VF EFD : ℝ)
    (homegaR : omegaR ≠ 0) (hk : k ≠ 0) (hMF : MF ≠ 0) (hrF : rF ≠ 0) :
    VF = (rF / (omegaR * k * MF)) * EFD ↔ EFD = (omegaR * k * MF / rF) * VF := by
  constructor <;> intro h <;> rw [h] <;> field_simp

/-- Correlation between the feedback-linearized physical field voltage $V_F$ and the CDM
excitation EMF $E_{FD} = \gamma_1(x)^{-1}(w_1 - \sigma_1(x))$. -/
theorem fieldVoltage_feedback_correlation
    (rF omegaR k MF VF EFD w1 sigma1 gamma1 : ℝ)
    (hCorr : VF = e15 rF omegaR k MF * EFD)
    (hEFD : EFD = (w1 - sigma1) / gamma1) :
    VF = e15 rF omegaR k MF * ((w1 - sigma1) / gamma1) := by
  rw [hCorr, hEFD]

/-- Positivity of the quasi-steady stator impedance denominator $M_1 = (r + R_e)^2 +
(L'_d + L_e)(L_q + L_e)$ under positive transient and quadrature inductances. -/
theorem cdmImpedanceSqM1_pos
    (LdPrime Lq r Re Le : ℝ)
    (hL3 : 0 < LdPrime + Le) (hL1 : 0 < Lq + Le) :
    0 < (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) := by
  positivity

/-- Strict positivity ($e_{11} \ge 1 > 0$) of the air-gap voltage reconstruction divisor
$e_{11} = 1 + L_1 L_2 / M_1$ under standard synchronous machine inductance inequalities. -/
theorem e11_pos
    (Ld LdPrime Lq r Re Le : ℝ)
    (hL2 : LdPrime ≤ Ld) (hL3 : 0 < LdPrime + Le) (hL1 : 0 < Lq + Le) :
    0 < e11 Ld LdPrime Lq r Re Le := by
  rw [e11_def]
  have h1 : 0 ≤ Ld - LdPrime := sub_nonneg.mpr hL2
  have h2 : 0 ≤ Lq + Le := le_of_lt hL1
  have hM1 : 0 < (r + Re) ^ 2 + (LdPrime + Le) * (Lq + Le) :=
    cdmImpedanceSqM1_pos LdPrime Lq r Re Le hL3 hL1
  positivity

/-- Steady-state equilibrium relations for the physical CDM parameters: at any equilibrium
$f(x_0) + g u_0 = 0$, the rotor speed is $\omega_0 = 1$, mechanical torque satisfies
$T_{m0} = K_T G_{V0}$, and turbine valve control satisfies $u_{T0} = G_{V0} / K_G + 1 / R_T$. -/
theorem cdmEquilibrium_physical_values
    (Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha : ℝ)
    (x : Fin 5 → ℝ) (u : Fin 2 → ℝ)
    (htauT : tauT ≠ 0) (htauG : tauG ≠ 0) (hKG : KG ≠ 0) (hRT : RT ≠ 0)
    (heq : cdmIsEquilibrium
      (cdmParamsOfPhysical
        Ld LdPrime Lq LF MF r rF Re Le H omegaR D KT tauT KG tauG RT k VInf alpha) x u) :
    x 1 = 1 ∧ x 3 = KT * x 4 ∧ u 1 = x 4 / KG + 1 / RT := by
  rw [cdmIsEquilibrium_iff] at heq
  rcases heq with ⟨_, _, h2, h3, h4⟩
  simp only [cdmParamsOfPhysical_f41, cdmParamsOfPhysical_f42,
    cdmParamsOfPhysical_f51, cdmParamsOfPhysical_f52, cdmParamsOfPhysical_g55] at h3 h4
  have homega : x 1 = 1 := by linarith
  have hTm : x 3 = KT * x 4 := by
    have h3' : (-1 / tauT) * x 3 + (KT / tauT) * x 4 = 0 := h3
    field_simp at h3'
    linarith
  have huT : u 1 = x 4 / KG + 1 / RT := by
    rw [homega] at h4
    have h4' : (-KG / (tauG * RT)) * 1 + (-1 / tauG) * x 4 + (KG / tauG) * u 1 = 0 := h4
    field_simp at h4'
    apply mul_left_cancel₀ (mul_ne_zero hKG hRT)
    calc
      KG * RT * u 1 = KG + RT * x 4 := by linear_combination h4'
      _ = KG * RT * (x 4 / KG + 1 / RT) := by
        field_simp
        ring
  exact ⟨homega, hTm, huT⟩

end Papers.arxiv_2502_10889

end
