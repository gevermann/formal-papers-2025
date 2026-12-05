/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01852.Preliminaries
public import TauCeti.Analysis.ODE.GlobalSolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Battery Thevenin Model and Unified Islanded AC Microgrid Power Balance

Formalization of the Thevenin equivalent battery energy storage dynamics, state-of-charge (SoC)
estimation equations, parameter-identification objective remark, coupled islanded AC microgrid
dynamics in $dq$ coordinates, and bus active-power balance under load-altering attacks (LAAs).

## Main declarations

* Battery parameters & Ohm's law: `Papers.arxiv_2507_01852.BatteryParams`,
  `Papers.arxiv_2507_01852.IsPosBatteryParams`,
  `Papers.arxiv_2507_01852.benchmarkBatteryParams`, `Papers.arxiv_2507_01852.batteryVoc`,
  `Papers.arxiv_2507_01852.batteryCurrent`,
  `Papers.arxiv_2507_01852.batteryDischargeCurrent`,
  `Papers.arxiv_2507_01852.battery_terminal_voltage_consistency`,
  `Papers.arxiv_2507_01852.battery_terminal_voltage_consistency_discharge`,
  `Papers.arxiv_2507_01852.battery_sign_mismatch_forces_vt_eq_voc`,
  `Papers.arxiv_2507_01852.battery_sign_mismatch_inconsistent_example`.
* Battery Thevenin ODE & exact solutions:
  `Papers.arxiv_2507_01852.IsBatteryTheveninSol`,
  `Papers.arxiv_2507_01852.battery_thevenin_differential_relation`,
  `Papers.arxiv_2507_01852.batteryTheveninVF`,
  `Papers.arxiv_2507_01852.batteryTheveninGlobalSol`,
  `Papers.arxiv_2507_01852.batteryDischargeTheveninVF`,
  `Papers.arxiv_2507_01852.batteryDischargeTheveninGlobalSol`,
  `Papers.arxiv_2507_01852.battery_thevenin_beta1_zero_closedForm`,
  `Papers.arxiv_2507_01852.battery_discharge_thevenin_beta1_zero_closedForm`,
  `Papers.arxiv_2507_01852.batteryDischargeThevenin_energy_hasDerivAt_nonpos`.
* Parameter estimation residual objective:
  `Papers.arxiv_2507_01852.batteryParamSignedObjective`,
  `Papers.arxiv_2507_01852.batteryParamLeastSquaresObjective`,
  `Papers.arxiv_2507_01852.batteryParamLeastSquaresObjective_eq_zero_iff`,
  `Papers.arxiv_2507_01852.batteryParamSignedObjective_vanishes_nonzero_example`,
  `Papers.arxiv_2507_01852.batteryParamSignedObjective_unbounded_below`.
* Unified AC microgrid & LAA power balance:
  `Papers.arxiv_2507_01852.MicrogridParams`, `Papers.arxiv_2507_01852.IsPosMicrogridParams`,
  `Papers.arxiv_2507_01852.benchmarkMicrogridParams`,
  `Papers.arxiv_2507_01852.MicrogridState`, `Papers.arxiv_2507_01852.elecSpeed`,
  `Papers.arxiv_2507_01852.genElecTorque`, `Papers.arxiv_2507_01852.microgridVF`,
  `Papers.arxiv_2507_01852.IsCoupledMicrogridSol`,
  `Papers.arxiv_2507_01852.exists_isCoupledMicrogridSol_constOmega`,
  `Papers.arxiv_2507_01852.hasDerivAt_microgrid_capEnergy`,
  `Papers.arxiv_2507_01852.hasDerivAt_microgrid_capActivePower`,
  `Papers.arxiv_2507_01852.hasDerivAt_microgrid_genCapEnergy`,
  `Papers.arxiv_2507_01852.genActivePower`, `Papers.arxiv_2507_01852.batteryActivePower`,
  `Papers.arxiv_2507_01852.loadActivePower`, `Papers.arxiv_2507_01852.alteredLoadPower`,
  `Papers.arxiv_2507_01852.IsPowerBalanced`,
  `Papers.arxiv_2507_01852.laa_battery_power_compensation_iff`,
  `Papers.arxiv_2507_01852.laa_battery_power_compensation_alteredLoad`,
  `Papers.arxiv_2507_01852.laa_battery_current_compensation_iff`,
  `Papers.arxiv_2507_01852.microgrid_laa_mitigation_benchmark_witness`.

## Source correspondence

- `main.tex` (arXiv:2507.01852, Section 3.3, lines 279–293,
  `\eqref{dynamics1}`–`\eqref{dynamics3}`, Ohm's law current equation, linear OCV–SoC law, and
  Remark on parameter estimation): battery Thevenin model, sign conventions, affine ODE global
  existence, closed-form relaxation for `\beta_1 = 0`, energy dissipation, and residual objective.
- `main.tex` (arXiv:2507.01852, Section 3.4, lines 295–330,
  `\eqref{ac_coupled_mgmodel}` and `\eqref{equality_constraint}`): coupled 7-state islanded AC
  microgrid model, capacitive AC power balance, active power definitions, and LAA power
  compensation.
- `main.tex` (arXiv:2507.01852, Section 5, lines 364, 389):
  numerical benchmark parameter values for `benchmarkBatteryParams` and `benchmarkMicrogridParams`.

## Formalization Notes

- **Section 3.3 terminal-voltage vs current sign convention (`\eqref{dynamics1}`, lines 282 and
  288)**: `\eqref{dynamics1}` writes $v_t = v_{\mathrm{oc}}(s) - v_r - v_p - v_b$ with
  $v_r = r_b i_b$ (discharging-positive convention, giving
  $i_b = (v_{\mathrm{oc}}(s) - v_t - v_p - v_b)/r_b$ consistently with
  $\dot{s} = -i_b / (3600 Q_b)$), whereas line 288 writes
  $i_b = (v_t - v_b - v_{\mathrm{oc}}(s) - v_p)/r_b$ (corresponding to
  $v_t = v_{\mathrm{oc}}(s) + v_r + v_p + v_b$). Requiring both literal equations simultaneously
  with $r_b \ne 0$ forces $v_t = v_{\mathrm{oc}}(s)$ and $r_b i_b = -(v_p + v_b)$
  (`battery_sign_mismatch_forces_vt_eq_voc`), which fails at the nominal grid voltage
  (`battery_sign_mismatch_inconsistent_example`).
- **Section 3.3 parameter-estimation objective (Remark, line 292)**: the stated objective
  $\sum_{i=1}^n (\hat{v}_i - v_i)$ omits squaring or absolute value; the signed sum can vanish
  with nonzero individual residuals (`batteryParamSignedObjective_vanishes_nonzero_example`) and is
  unbounded below (`batteryParamSignedObjective_unbounded_below`), unlike the least-squares
  objective $\sum_{i=1}^n (\hat{v}_i - v_i)^2$ (`batteryParamLeastSquaresObjective_eq_zero_iff`).
- **Section 3.4 sign reference between ODE and bus power balance (`\eqref{ac_coupled_mgmodel}` line
  301 vs `\eqref{equality_constraint}` line 327)**: in `\eqref{ac_coupled_mgmodel}`, the
  capacitive node equation $c \dot{\mathbf{v}}_c = \mathbf{i} - \mathbf{i}_L + \omega_e c J
  \mathbf{v}_c$ has steady-state balance $\hat{p}_g - \hat{p}_L = 0$ with
  $\hat{p}_g = \frac{1}{2}\mathbf{v}_c^\top \mathbf{i}$ and
  $\hat{p}_L = \frac{1}{2}\mathbf{v}_c^\top \mathbf{i}_L$, whereas `\eqref{equality_constraint}`
  writes the symmetric algebraic sum $\hat{p}_g + \hat{p}_L + \hat{p}_b = 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_01852

/-! ### 1. Battery Thevenin Parameters, Open-Circuit Voltage, and Ohm's Law -/

section BatteryModel

/-- Physical parameters of a Thevenin equivalent battery model: internal resistance `rb`,
polarization resistance `rp`, polarization capacitance `cp`, battery capacity `qb`, and affine
open-circuit voltage coefficients `beta1`, `beta2`. -/
@[ext]
structure BatteryParams where
  /-- Internal ohmic resistance in Ohms. -/
  rb : ℝ
  /-- Polarization RC branch resistance in Ohms. -/
  rp : ℝ
  /-- Polarization RC branch capacitance in Farads. -/
  cp : ℝ
  /-- Rated battery capacity in Ampere-hours. -/
  qb : ℝ
  /-- Linear SoC-to-OCV slope coefficient. -/
  beta1 : ℝ
  /-- Open-circuit voltage intercept. -/
  beta2 : ℝ

/-- Positivity of the physical resistance, capacitance, and capacity parameters of a battery. -/
def IsPosBatteryParams (b : BatteryParams) : Prop :=
  0 < b.rb ∧ 0 < b.rp ∧ 0 < b.cp ∧ 0 < b.qb

/-- Definitional unfolding of `IsPosBatteryParams`. -/
theorem isPosBatteryParams_def (b : BatteryParams) :
    IsPosBatteryParams b = (0 < b.rb ∧ 0 < b.rp ∧ 0 < b.cp ∧ 0 < b.qb) := rfl

@[simp, grind =]
theorem isPosBatteryParams_iff (b : BatteryParams) :
    IsPosBatteryParams b ↔ 0 < b.rb ∧ 0 < b.rp ∧ 0 < b.cp ∧ 0 < b.qb := Iff.rfl

theorem IsPosBatteryParams.rb_pos {b : BatteryParams} (hb : IsPosBatteryParams b) : 0 < b.rb :=
  hb.1

theorem IsPosBatteryParams.rp_pos {b : BatteryParams} (hb : IsPosBatteryParams b) : 0 < b.rp :=
  hb.2.1

theorem IsPosBatteryParams.cp_pos {b : BatteryParams} (hb : IsPosBatteryParams b) : 0 < b.cp :=
  hb.2.2.1

theorem IsPosBatteryParams.qb_pos {b : BatteryParams} (hb : IsPosBatteryParams b) : 0 < b.qb :=
  hb.2.2.2

theorem IsPosBatteryParams.rb_ne_zero {b : BatteryParams} (hb : IsPosBatteryParams b) : b.rb ≠ 0 :=
  hb.rb_pos.ne'

theorem IsPosBatteryParams.rp_ne_zero {b : BatteryParams} (hb : IsPosBatteryParams b) : b.rp ≠ 0 :=
  hb.rp_pos.ne'

theorem IsPosBatteryParams.cp_ne_zero {b : BatteryParams} (hb : IsPosBatteryParams b) : b.cp ≠ 0 :=
  hb.cp_pos.ne'

theorem IsPosBatteryParams.qb_ne_zero {b : BatteryParams} (hb : IsPosBatteryParams b) : b.qb ≠ 0 :=
  hb.qb_pos.ne'

/-- Benchmark battery parameters used in the numerical simulation (`r_b = 0.3`, `r_p = 0.09`,
`c_p = 1e-5`, `Q_b = 25`, `v_{oc}(s) = 1.071 s + 3.357`). -/
def benchmarkBatteryParams : BatteryParams where
  rb := 0.3
  rp := 0.09
  cp := 1e-5
  qb := 25
  beta1 := 1.071
  beta2 := 3.357

/-- The benchmark battery parameters satisfy `IsPosBatteryParams`. -/
theorem isPosBatteryParams_benchmark : IsPosBatteryParams benchmarkBatteryParams := by
  simp only [isPosBatteryParams_iff, benchmarkBatteryParams]
  norm_num

/-- Affine battery open-circuit voltage `v_oc(s) = beta1 * s + beta2` as a function of SoC `s`. -/
def batteryVoc (b : BatteryParams) (s : ℝ) : ℝ :=
  b.beta1 * s + b.beta2

/-- Definitional unfolding of `batteryVoc`. -/
theorem batteryVoc_def (b : BatteryParams) (s : ℝ) :
    batteryVoc b s = b.beta1 * s + b.beta2 := rfl

@[simp, grind =]
theorem batteryVoc_apply (b : BatteryParams) (s : ℝ) :
    batteryVoc b s = b.beta1 * s + b.beta2 := rfl

/-- Charging-positive battery current expression `(v_t - v_b - v_oc(s) - v_p) / r_b`. -/
noncomputable def batteryCurrent (b : BatteryParams) (vt vb vp s : ℝ) : ℝ :=
  (vt - vb - batteryVoc b s - vp) / b.rb

/-- Definitional unfolding of `batteryCurrent`. -/
theorem batteryCurrent_def (b : BatteryParams) (vt vb vp s : ℝ) :
    batteryCurrent b vt vb vp s = (vt - vb - batteryVoc b s - vp) / b.rb := rfl

@[simp, grind =]
theorem batteryCurrent_apply (b : BatteryParams) (vt vb vp s : ℝ) :
    batteryCurrent b vt vb vp s = (vt - vb - batteryVoc b s - vp) / b.rb := rfl

/-- Discharging-positive battery current `(v_oc(s) - v_t - v_b - v_p) / r_b` matching the
Kirchhoff terminal-voltage equation `v_t = v_oc(s) - r_b * i_b - v_p - v_b`. -/
noncomputable def batteryDischargeCurrent (b : BatteryParams) (vt vb vp s : ℝ) : ℝ :=
  (batteryVoc b s - vt - vb - vp) / b.rb

/-- Definitional unfolding of `batteryDischargeCurrent`. -/
theorem batteryDischargeCurrent_def (b : BatteryParams) (vt vb vp s : ℝ) :
    batteryDischargeCurrent b vt vb vp s = (batteryVoc b s - vt - vb - vp) / b.rb := rfl

@[simp, grind =]
theorem batteryDischargeCurrent_apply (b : BatteryParams) (vt vb vp s : ℝ) :
    batteryDischargeCurrent b vt vb vp s = (batteryVoc b s - vt - vb - vp) / b.rb := rfl

/-- Under `b.rb ≠ 0`, `ib = batteryCurrent b vt vb vp s` is equivalent to the consistent
charging-positive Kirchhoff terminal-voltage law `vt = batteryVoc b s + b.rb * ib + vp + vb`. -/
theorem battery_terminal_voltage_consistency {b : BatteryParams} (hrb : b.rb ≠ 0)
    (vt vb vp s ib : ℝ) :
    ib = batteryCurrent b vt vb vp s ↔ vt = batteryVoc b s + b.rb * ib + vp + vb := by
  rw [batteryCurrent_apply, eq_div_iff hrb]
  constructor <;> intro h <;> linarith

/-- Under `b.rb ≠ 0`, `ib = batteryDischargeCurrent b vt vb vp s` is equivalent to the
discharging-positive Kirchhoff terminal-voltage law `vt = batteryVoc b s - b.rb * ib - vp - vb`. -/
theorem battery_terminal_voltage_consistency_discharge {b : BatteryParams} (hrb : b.rb ≠ 0)
    (vt vb vp s ib : ℝ) :
    ib = batteryDischargeCurrent b vt vb vp s ↔ vt = batteryVoc b s - b.rb * ib - vp - vb := by
  rw [batteryDischargeCurrent_apply, eq_div_iff hrb]
  constructor <;> intro h <;> linarith

/-- Under `0 < b.rb`, the charging-positive current `batteryCurrent` is strictly positive if and
only if the terminal voltage exceeds `batteryVoc b s + vp + vb`. -/
theorem batteryCurrent_pos_iff {b : BatteryParams} (hrb : 0 < b.rb) (vt vb vp s : ℝ) :
    0 < batteryCurrent b vt vb vp s ↔ batteryVoc b s + vp + vb < vt := by
  rw [batteryCurrent_apply, div_pos_iff_of_pos_right hrb]
  constructor <;> intro h <;> linarith

/-- Under `0 < b.rb`, the discharging-positive current `batteryDischargeCurrent` is strictly
positive if and only if `vt + vp + vb < batteryVoc b s`. -/
theorem batteryDischargeCurrent_pos_iff {b : BatteryParams} (hrb : 0 < b.rb) (vt vb vp s : ℝ) :
    0 < batteryDischargeCurrent b vt vb vp s ↔ vt + vp + vb < batteryVoc b s := by
  rw [batteryDischargeCurrent_apply, div_pos_iff_of_pos_right hrb]
  constructor <;> intro h <;> linarith

/-- Under the discharging-positive Ohm's law, the SoC derivative `-i_b / (3600 Q_b)` is strictly
negative precisely during discharge (`vt + vp + vb < batteryVoc b s`). -/
theorem battery_soc_deriv_neg_of_discharging_convention {b : BatteryParams}
    (hb : IsPosBatteryParams b) (vt vb vp s : ℝ) :
    -batteryDischargeCurrent b vt vb vp s / (3600 * b.qb) < 0 ↔
      vt + vp + vb < batteryVoc b s := by
  have hden : 0 < 3600 * b.qb := by linarith [hb.qb_pos]
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact (batteryDischargeCurrent_pos_iff hb.rb_pos vt vb vp s).mp (by linarith)
  · intro h
    right
    have hpos := (batteryDischargeCurrent_pos_iff hb.rb_pos vt vb vp s).mpr h
    exact ⟨by linarith, hden⟩

/-- Under `batteryCurrent`, a negative SoC rate `-i_b / (3600 Q_b) < 0` holds iff `i_b > 0`, i.e.,
`batteryVoc b s + vp + vb < vt` (charging voltage excess). -/
theorem battery_soc_deriv_neg_of_charging_convention {b : BatteryParams}
    (hb : IsPosBatteryParams b) (vt vb vp s : ℝ) :
    -batteryCurrent b vt vb vp s / (3600 * b.qb) < 0 ↔
      batteryVoc b s + vp + vb < vt := by
  have hden : 0 < 3600 * b.qb := by linarith [hb.qb_pos]
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact (batteryCurrent_pos_iff hb.rb_pos vt vb vp s).mp (by linarith)
  · intro h
    right
    have hpos := (batteryCurrent_pos_iff hb.rb_pos vt vb vp s).mpr h
    exact ⟨by linarith, hden⟩

/-- Requiring both the discharging-positive terminal-voltage equation
`vt = batteryVoc b s - b.rb * ib - vp - vb` and the charging-positive current formula
`ib = batteryCurrent b vt vb vp s` simultaneously with `b.rb ≠ 0` forces `vt = batteryVoc b s`
and `b.rb * ib = -(vp + vb)`. -/
theorem battery_sign_mismatch_forces_vt_eq_voc {b : BatteryParams} (hrb : b.rb ≠ 0)
    {vt vb vp s ib : ℝ} (h1 : vt = batteryVoc b s - b.rb * ib - vp - vb)
    (h2 : ib = batteryCurrent b vt vb vp s) :
    vt = batteryVoc b s ∧ b.rb * ib = -(vp + vb) := by
  have h2' := (battery_terminal_voltage_consistency hrb vt vb vp s ib).mp h2
  constructor <;> linarith

/-- Concrete counterexample on `benchmarkBatteryParams` showing that the two sign conventions are
mutually inconsistent at the nominal terminal voltage `vt = 12`, `vb = 0`, `vp = 0`, `s = 0`. -/
theorem battery_sign_mismatch_inconsistent_example :
    ¬ ∃ ib : ℝ,
      (12 : ℝ) = batteryVoc benchmarkBatteryParams 0 - benchmarkBatteryParams.rb * ib - 0 - 0 ∧
      ib = batteryCurrent benchmarkBatteryParams 12 0 0 0 := by
  rintro ⟨ib, h1, h2⟩
  have hne : benchmarkBatteryParams.rb ≠ 0 := isPosBatteryParams_benchmark.rb_ne_zero
  have hvt := (battery_sign_mismatch_forces_vt_eq_voc hne h1 h2).1
  simp only [batteryVoc_apply, benchmarkBatteryParams, mul_zero, zero_add] at hvt
  norm_num at hvt

/-- Realistic OCV-range counterexample on `benchmarkBatteryParams` (`vt = 4`, `s = 0.5`,
`v_oc(0.5) = 3.8925`, `vb = 0`, `vp = 0`) showing the two sign conventions are incompatible. -/
theorem battery_sign_mismatch_inconsistent_realistic_example :
    ¬ ∃ ib : ℝ,
      (4 : ℝ) = batteryVoc benchmarkBatteryParams 0.5 - benchmarkBatteryParams.rb * ib - 0 - 0 ∧
      ib = batteryCurrent benchmarkBatteryParams 4 0 0 0.5 := by
  rintro ⟨ib, h1, h2⟩
  have hne : benchmarkBatteryParams.rb ≠ 0 := isPosBatteryParams_benchmark.rb_ne_zero
  have hvt := (battery_sign_mismatch_forces_vt_eq_voc hne h1 h2).1
  simp only [batteryVoc_apply, benchmarkBatteryParams] at hvt
  norm_num at hvt

end BatteryModel

/-! ### 2. Closed-Loop Affine Thevenin ODE, Global Existence, and Closed-Form Relaxation -/

section BatteryODE

/-- Differential solution predicate for the battery polarization voltage `vp` and SoC `s` driven
by a current signal `ib : ℝ → ℝ`. -/
def IsBatteryTheveninSol (b : BatteryParams) (ib vp s : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt vp ((ib t - vp t / b.rp) / b.cp) t) ∧
    (∀ t : ℝ, HasDerivAt s (-ib t / (3600 * b.qb)) t)

/-- Definitional unfolding of `IsBatteryTheveninSol`. -/
theorem isBatteryTheveninSol_def (b : BatteryParams) (ib vp s : ℝ → ℝ) :
    IsBatteryTheveninSol b ib vp s =
      ((∀ t : ℝ, HasDerivAt vp ((ib t - vp t / b.rp) / b.cp) t) ∧
        (∀ t : ℝ, HasDerivAt s (-ib t / (3600 * b.qb)) t)) := rfl

@[simp, grind =]
theorem isBatteryTheveninSol_iff (b : BatteryParams) (ib vp s : ℝ → ℝ) :
    IsBatteryTheveninSol b ib vp s ↔
      (∀ t : ℝ, HasDerivAt vp ((ib t - vp t / b.rp) / b.cp) t) ∧
        (∀ t : ℝ, HasDerivAt s (-ib t / (3600 * b.qb)) t) := Iff.rfl

/-- Exact charge–polarization differential conservation identity along any `IsBatteryTheveninSol`:
`3600 * Q_b * s'(t) + c_p * v_p'(t) + v_p(t) / r_p = 0`. -/
theorem battery_thevenin_differential_relation {b : BatteryParams} (hb : IsPosBatteryParams b)
    {ib vp s : ℝ → ℝ} (hsol : IsBatteryTheveninSol b ib vp s) (t : ℝ) :
    3600 * b.qb * deriv s t + b.cp * deriv vp t + vp t / b.rp = 0 := by
  rw [(hsol.1 t).deriv, (hsol.2 t).deriv]
  have hcp : b.cp ≠ 0 := hb.cp_ne_zero
  have hqb : b.qb ≠ 0 := hb.qb_ne_zero
  field_simp [hcp, hqb]
  ring

private noncomputable def mkEuc2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

@[simp]
private theorem mkEuc2_zero (a b : ℝ) : (mkEuc2 a b).ofLp 0 = a := rfl

@[simp]
private theorem mkEuc2_one (a b : ℝ) : (mkEuc2 a b).ofLp 1 = b := rfl

private theorem mkEuc2_add (a₁ b₁ a₂ b₂ : ℝ) :
    mkEuc2 (a₁ + a₂) (b₁ + b₂) = mkEuc2 a₁ b₁ + mkEuc2 a₂ b₂ := by
  ext i
  fin_cases i <;> rfl

private theorem mkEuc2_smul (c a b : ℝ) :
    mkEuc2 (c * a) (c * b) = c • mkEuc2 a b := by
  ext i
  fin_cases i <;> rfl

/-- Closed-loop Thevenin vector field on `EuclideanSpace ℝ (Fin 2)` (index `0` is `v_p`, index `1`
is `s`) under constant `(vt, vb)` using `batteryCurrent`. -/
noncomputable def batteryTheveninVF (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp
    else -batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb))

/-- Definitional unfolding of `batteryTheveninVF`. -/
theorem batteryTheveninVF_def (b : BatteryParams) (vt vb : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    batteryTheveninVF b vt vb x =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then (batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp
        else -batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb)) := rfl

@[simp, grind =]
theorem batteryTheveninVF_apply_zero (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (batteryTheveninVF b vt vb x).ofLp 0 =
      (batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp := rfl

@[simp, grind =]
theorem batteryTheveninVF_apply_one (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (batteryTheveninVF b vt vb x).ofLp 1 =
      -batteryCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb) := rfl

/-- Closed-loop discharging-convention Thevenin vector field on `EuclideanSpace ℝ (Fin 2)`
under constant `(vt, vb)` using `batteryDischargeCurrent`. -/
noncomputable def batteryDischargeTheveninVF (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then
      (batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp
    else -batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb))

/-- Definitional unfolding of `batteryDischargeTheveninVF`. -/
theorem batteryDischargeTheveninVF_def (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    batteryDischargeTheveninVF b vt vb x =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then
          (batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp
        else -batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb)) := rfl

@[simp, grind =]
theorem batteryDischargeTheveninVF_apply_zero (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (batteryDischargeTheveninVF b vt vb x).ofLp 0 =
      (batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) - x.ofLp 0 / b.rp) / b.cp := rfl

@[simp, grind =]
theorem batteryDischargeTheveninVF_apply_one (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (batteryDischargeTheveninVF b vt vb x).ofLp 1 =
      -batteryDischargeCurrent b vt vb (x.ofLp 0) (x.ofLp 1) / (3600 * b.qb) := rfl

private noncomputable def signedTheveninLinearMap (b : BatteryParams) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := mkEuc2
    (((σ * b.beta1 * x.ofLp 1 - x.ofLp 0) / b.rb - x.ofLp 0 / b.rp) / b.cp)
    (-((σ * b.beta1 * x.ofLp 1 - x.ofLp 0) / b.rb) / (3600 * b.qb))
  map_add' x y := by
    rw [← mkEuc2_add]
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← mkEuc2_smul]
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def signedTheveninCLM (b : BatteryParams) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (signedTheveninLinearMap b σ).toContinuousLinearMap

private theorem batteryTheveninVF_eq_clm_add (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    batteryTheveninVF b vt vb x =
      signedTheveninCLM b (-1) x +
        mkEuc2 (((vt - vb - b.beta2) / b.rb) / b.cp)
          (-((vt - vb - b.beta2) / b.rb) / (3600 * b.qb)) := by
  ext i
  fin_cases i
  · change (batteryTheveninVF b vt vb x).ofLp 0 =
      (signedTheveninLinearMap b (-1) x).ofLp 0 + ((vt - vb - b.beta2) / b.rb) / b.cp
    simp only [batteryTheveninVF_apply_zero, batteryCurrent_apply, batteryVoc_apply,
      signedTheveninLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mkEuc2_zero]
    ring
  · change (batteryTheveninVF b vt vb x).ofLp 1 =
      (signedTheveninLinearMap b (-1) x).ofLp 1 + -((vt - vb - b.beta2) / b.rb) / (3600 * b.qb)
    simp only [batteryTheveninVF_apply_one, batteryCurrent_apply, batteryVoc_apply,
      signedTheveninLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mkEuc2_one]
    ring

private theorem batteryDischargeTheveninVF_eq_clm_add (b : BatteryParams) (vt vb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    batteryDischargeTheveninVF b vt vb x =
      signedTheveninCLM b 1 x +
        mkEuc2 (((b.beta2 - vt - vb) / b.rb) / b.cp)
          (-((b.beta2 - vt - vb) / b.rb) / (3600 * b.qb)) := by
  ext i
  fin_cases i
  · change (batteryDischargeTheveninVF b vt vb x).ofLp 0 =
      (signedTheveninLinearMap b 1 x).ofLp 0 + ((b.beta2 - vt - vb) / b.rb) / b.cp
    simp only [batteryDischargeTheveninVF_apply_zero, batteryDischargeCurrent_apply,
      batteryVoc_apply, signedTheveninLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mkEuc2_zero]
    ring
  · change (batteryDischargeTheveninVF b vt vb x).ofLp 1 =
      (signedTheveninLinearMap b 1 x).ofLp 1 + -((b.beta2 - vt - vb) / b.rb) / (3600 * b.qb)
    simp only [batteryDischargeTheveninVF_apply_one, batteryDischargeCurrent_apply,
      batteryVoc_apply, signedTheveninLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mkEuc2_one]
    ring

/-- The closed-loop affine vector field `batteryTheveninVF` is globally Lipschitz. -/
theorem lipschitzWith_batteryTheveninVF (b : BatteryParams) (vt vb : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (batteryTheveninVF b vt vb) := by
  refine ⟨‖signedTheveninCLM b (-1)‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [batteryTheveninVF_eq_clm_add b vt vb x, batteryTheveninVF_eq_clm_add b vt vb y,
    dist_add_right]
  exact (signedTheveninCLM b (-1)).lipschitzWith.dist_le_mul x y

/-- The closed-loop discharging vector field `batteryDischargeTheveninVF` is globally Lipschitz. -/
theorem lipschitzWith_batteryDischargeTheveninVF (b : BatteryParams) (vt vb : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (batteryDischargeTheveninVF b vt vb) := by
  refine ⟨‖signedTheveninCLM b 1‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [batteryDischargeTheveninVF_eq_clm_add b vt vb x,
    batteryDischargeTheveninVF_eq_clm_add b vt vb y, dist_add_right]
  exact (signedTheveninCLM b 1).lipschitzWith.dist_le_mul x y

/-- Global solution of the closed-loop Thevenin ODE `batteryTheveninVF b vt vb` on `ℝ` starting
from `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def batteryTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ODE.globalSolution (batteryTheveninVF b vt vb)
    (lipschitzWith_batteryTheveninVF b vt vb).choose_spec x₀

/-- The global solution `batteryTheveninGlobalSol` starts at `x₀` at `t = 0`. -/
@[simp]
theorem batteryTheveninGlobalSol_zero (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    batteryTheveninGlobalSol b vt vb x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ _

/-- The global solution `batteryTheveninGlobalSol` solves `γ' = batteryTheveninVF b vt vb ∘ γ`
everywhere on `ℝ`. -/
theorem hasDerivAt_batteryTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (batteryTheveninGlobalSol b vt vb x₀)
      (batteryTheveninVF b vt vb (batteryTheveninGlobalSol b vt vb x₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ t

/-- Uniqueness of global solutions to `γ' = batteryTheveninVF b vt vb ∘ γ` on `ℝ`. -/
theorem eq_batteryTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryTheveninVF b vt vb (γ t)) t) :
    γ = batteryTheveninGlobalSol b vt vb (γ 0) :=
  ODE.eq_globalSolution _ _ hγ

private theorem hasDerivAt_euc2_coord_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).ofLp 0) (v.ofLp 0) t :=
  (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ

private theorem hasDerivAt_euc2_coord_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).ofLp 1) (v.ofLp 1) t :=
  (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ

/-- Any solution of `batteryTheveninVF` satisfies `IsBatteryTheveninSol` and the differential
conservation relation `3600 * Q_b * s'(t) + c_p * v_p'(t) + v_p(t) / r_p = 0`. -/
theorem isBatteryTheveninSol_of_hasDerivAt_batteryTheveninVF (b : BatteryParams) (vt vb : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryTheveninVF b vt vb (γ t)) t) :
    IsBatteryTheveninSol b
      (fun t ↦ batteryCurrent b vt vb ((γ t).ofLp 0) ((γ t).ofLp 1))
      (fun t ↦ (γ t).ofLp 0) (fun t ↦ (γ t).ofLp 1) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [batteryTheveninVF_apply_zero] using hasDerivAt_euc2_coord_zero (hγ t)
  · simpa only [batteryTheveninVF_apply_one] using hasDerivAt_euc2_coord_one (hγ t)

/-- Global solution of the closed-loop discharging Thevenin ODE `batteryDischargeTheveninVF` on
`ℝ` starting from `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def batteryDischargeTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ODE.globalSolution (batteryDischargeTheveninVF b vt vb)
    (lipschitzWith_batteryDischargeTheveninVF b vt vb).choose_spec x₀

/-- The global discharging solution starts at `x₀` at `t = 0`. -/
@[simp]
theorem batteryDischargeTheveninGlobalSol_zero (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    batteryDischargeTheveninGlobalSol b vt vb x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ _

/-- The global discharging solution solves `γ' = batteryDischargeTheveninVF b vt vb ∘ γ`
everywhere on `ℝ`. -/
theorem hasDerivAt_batteryDischargeTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (batteryDischargeTheveninGlobalSol b vt vb x₀)
      (batteryDischargeTheveninVF b vt vb
        (batteryDischargeTheveninGlobalSol b vt vb x₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ t

/-- Uniqueness of global solutions to `γ' = batteryDischargeTheveninVF b vt vb ∘ γ` on `ℝ`. -/
theorem eq_batteryDischargeTheveninGlobalSol (b : BatteryParams) (vt vb : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryDischargeTheveninVF b vt vb (γ t)) t) :
    γ = batteryDischargeTheveninGlobalSol b vt vb (γ 0) :=
  ODE.eq_globalSolution _ _ hγ

/-- Any solution of `batteryDischargeTheveninVF` satisfies `IsBatteryTheveninSol` with
`batteryDischargeCurrent`. -/
theorem isBatteryTheveninSol_of_hasDerivAt_batteryDischargeTheveninVF (b : BatteryParams)
    (vt vb : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryDischargeTheveninVF b vt vb (γ t)) t) :
    IsBatteryTheveninSol b
      (fun t ↦ batteryDischargeCurrent b vt vb ((γ t).ofLp 0) ((γ t).ofLp 1))
      (fun t ↦ (γ t).ofLp 0) (fun t ↦ (γ t).ofLp 1) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [batteryDischargeTheveninVF_apply_zero] using hasDerivAt_euc2_coord_zero (hγ t)
  · simpa only [batteryDischargeTheveninVF_apply_one] using hasDerivAt_euc2_coord_one (hγ t)

private theorem closedForm_scalar_exp_relaxation {rate vpEq : ℝ} {vp : ℝ → ℝ}
    (hvp : ∀ t : ℝ, HasDerivAt vp (-rate * (vp t - vpEq)) t) (t : ℝ) :
    vp t = vpEq + Real.exp (-rate * t) * (vp 0 - vpEq) := by
  let P : ℝ → ℝ := fun u ↦ vp u - vpEq
  have hP : ∀ u ∈ Set.univ, HasDerivWithinAt P ((-rate) • P u) Set.univ u := fun u _ ↦ by
    simpa only [P, smul_eq_mul] using ((hvp u).sub_const vpEq).hasDerivWithinAt
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_univ
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -rate) Set.univ) hP
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, P] at hsol
  rw [mul_comm t (-rate)] at hsol
  linarith

private theorem closedForm_soc_of_exp {a b c s0 : ℝ} {s : ℝ → ℝ}
    (hs0 : s 0 = s0)
    (hs : ∀ t : ℝ, HasDerivAt s (a + b * Real.exp (-c * t)) t) (hc : c ≠ 0) (t : ℝ) :
    s t = s0 + a * t + (b / c) * (1 - Real.exp (-c * t)) := by
  let g : ℝ → ℝ := fun u ↦ s0 + a * u + (b / c) * (1 - Real.exp (-c * u))
  have hg : ∀ u : ℝ, HasDerivAt g (a + b * Real.exp (-c * u)) u := by
    intro u
    have h1 : HasDerivAt (fun r ↦ s0 + a * r) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_add s0
    have h2 : HasDerivAt (fun r ↦ 1 - Real.exp (-c * r)) (c * Real.exp (-c * u)) u := by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-c * r)) (-c * Real.exp (-c * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-c)).exp
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hexp
    have h2' : HasDerivAt (fun r ↦ (b / c) * (1 - Real.exp (-c * r)))
        (b * Real.exp (-c * u)) u := by
      refine (h2.const_mul (b / c)).congr_deriv ?_
      field_simp [hc]
    exact h1.fun_add h2'
  have hdiff : ∀ u : ℝ, HasDerivAt (fun r ↦ s r - g r) 0 u := fun u ↦ by
    simpa only [sub_self] using (hs u).fun_sub (hg u)
  have hconst : s t - g t = s 0 - g 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hdiff u).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) convex_univ
      (Set.mem_univ 0) (Set.mem_univ t)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hg0 : g 0 = s0 := by simp [g]
  linarith

private theorem theveninBeta1ZeroClosedForm_aux {b : BatteryParams} (hb : IsPosBatteryParams b)
    (c0 : ℝ) {vp s : ℝ → ℝ}
    (hvp : ∀ u : ℝ, HasDerivAt vp (((c0 - vp u) / b.rb - vp u / b.rp) / b.cp) u)
    (hs : ∀ u : ℝ, HasDerivAt s (-((c0 - vp u) / b.rb) / (3600 * b.qb)) u) (t : ℝ) :
    let rate := (1 / b.rb + 1 / b.rp) / b.cp
    let vpEq := (b.rp / (b.rb + b.rp)) * c0
    vp t = vpEq + Real.exp (-rate * t) * (vp 0 - vpEq) ∧
    s t = s 0 - (c0 / (3600 * b.qb * (b.rb + b.rp))) * t +
      ((vp 0 - vpEq) / (3600 * b.qb * b.rb * rate)) * (1 - Real.exp (-rate * t)) := by
  dsimp only
  set rate := (1 / b.rb + 1 / b.rp) / b.cp
  set vpEq := (b.rp / (b.rb + b.rp)) * c0
  have hrb : b.rb ≠ 0 := hb.rb_ne_zero
  have hrp : b.rp ≠ 0 := hb.rp_ne_zero
  have hcp : b.cp ≠ 0 := hb.cp_ne_zero
  have hqb : b.qb ≠ 0 := hb.qb_ne_zero
  have hrbp : b.rb + b.rp ≠ 0 := by linarith [hb.rb_pos, hb.rp_pos]
  have hrate_pos : 0 < rate := by
    apply div_pos _ hb.cp_pos
    exact add_pos (one_div_pos.mpr hb.rb_pos) (one_div_pos.mpr hb.rp_pos)
  have hvp_ode : ∀ u : ℝ, HasDerivAt vp (-rate * (vp u - vpEq)) u := fun u ↦ by
    refine (hvp u).congr_deriv ?_
    dsimp only [rate, vpEq]
    field_simp [hrb, hrp, hcp, hrbp]
    ring
  have hvp_eq : ∀ u : ℝ, vp u = vpEq + Real.exp (-rate * u) * (vp 0 - vpEq) :=
    fun u ↦ closedForm_scalar_exp_relaxation hvp_ode u
  refine ⟨hvp_eq t, ?_⟩
  have hs_ode : ∀ u : ℝ, HasDerivAt s
      (-(c0 / (3600 * b.qb * (b.rb + b.rp))) +
        ((vp 0 - vpEq) / (3600 * b.qb * b.rb)) * Real.exp (-rate * u)) u := fun u ↦ by
    refine (hs u).congr_deriv ?_
    rw [hvp_eq u]
    dsimp only [vpEq]
    field_simp [hrb, hqb, hrbp]
    ring
  have hs_eq := closedForm_soc_of_exp rfl hs_ode hrate_pos.ne' t
  rw [div_div] at hs_eq
  linarith [hs_eq]

/-- Explicit closed-form exponential relaxation for polarization voltage and SoC along any
solution of `batteryTheveninVF` when `b.beta1 = 0` and `(vt, vb)` are constant. -/
theorem battery_thevenin_beta1_zero_closedForm {b : BatteryParams} (hb : IsPosBatteryParams b)
    (hbeta : b.beta1 = 0) (vt vb : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryTheveninVF b vt vb (γ t)) t) (t : ℝ) :
    let rate := (1 / b.rb + 1 / b.rp) / b.cp
    let vpEq := (b.rp / (b.rb + b.rp)) * (vt - vb - b.beta2)
    (γ t).ofLp 0 = vpEq + Real.exp (-rate * t) * ((γ 0).ofLp 0 - vpEq) ∧
    (γ t).ofLp 1 = (γ 0).ofLp 1 -
      ((vt - vb - b.beta2) / (3600 * b.qb * (b.rb + b.rp))) * t +
      (((γ 0).ofLp 0 - vpEq) / (3600 * b.qb * b.rb * rate)) * (1 - Real.exp (-rate * t)) :=
  theveninBeta1ZeroClosedForm_aux hb (vt - vb - b.beta2)
    (fun u ↦ by
      refine (hasDerivAt_euc2_coord_zero (hγ u)).congr_deriv ?_
      simp only [batteryTheveninVF_apply_zero, batteryCurrent_apply, batteryVoc_apply, hbeta,
        zero_mul, zero_add])
    (fun u ↦ by
      refine (hasDerivAt_euc2_coord_one (hγ u)).congr_deriv ?_
      simp only [batteryTheveninVF_apply_one, batteryCurrent_apply, batteryVoc_apply, hbeta,
        zero_mul, zero_add])
    t

/-- Explicit closed-form exponential relaxation for polarization voltage and SoC along any
solution of `batteryDischargeTheveninVF` when `b.beta1 = 0` and `(vt, vb)` are constant. -/
theorem battery_discharge_thevenin_beta1_zero_closedForm {b : BatteryParams}
    (hb : IsPosBatteryParams b) (hbeta : b.beta1 = 0) (vt vb : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryDischargeTheveninVF b vt vb (γ t)) t) (t : ℝ) :
    let rate := (1 / b.rb + 1 / b.rp) / b.cp
    let vpEq := (b.rp / (b.rb + b.rp)) * (b.beta2 - vt - vb)
    (γ t).ofLp 0 = vpEq + Real.exp (-rate * t) * ((γ 0).ofLp 0 - vpEq) ∧
    (γ t).ofLp 1 = (γ 0).ofLp 1 -
      ((b.beta2 - vt - vb) / (3600 * b.qb * (b.rb + b.rp))) * t +
      (((γ 0).ofLp 0 - vpEq) / (3600 * b.qb * b.rb * rate)) * (1 - Real.exp (-rate * t)) :=
  theveninBeta1ZeroClosedForm_aux hb (b.beta2 - vt - vb)
    (fun u ↦ by
      refine (hasDerivAt_euc2_coord_zero (hγ u)).congr_deriv ?_
      simp only [batteryDischargeTheveninVF_apply_zero, batteryDischargeCurrent_apply,
        batteryVoc_apply, hbeta, zero_mul, zero_add])
    (fun u ↦ by
      refine (hasDerivAt_euc2_coord_one (hγ u)).congr_deriv ?_
      simp only [batteryDischargeTheveninVF_apply_one, batteryDischargeCurrent_apply,
        batteryVoc_apply, hbeta, zero_mul, zero_add])
    t

/-- Lyapunov energy dissipation along the discharging-positive Thevenin dynamics for any
equilibrium `sEq` satisfying `batteryVoc b sEq = vt + vb`: the stored polarization and SoC energy
`(b.cp / 2) * vp(t)^2 + 1800 * b.qb * b.beta1 * (s(t) - sEq)^2` has derivative
`-b.rb * i_b(t)^2 - vp(t)^2 / b.rp ≤ 0`. -/
theorem batteryDischargeThevenin_energy_hasDerivAt_nonpos {b : BatteryParams}
    (hb : IsPosBatteryParams b) (vt vb sEq : ℝ) (hsEq : batteryVoc b sEq = vt + vb)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (batteryDischargeTheveninVF b vt vb (γ t)) t) (t : ℝ) :
    let E : ℝ → ℝ := fun u ↦
      (b.cp / 2) * ((γ u).ofLp 0) ^ 2 + 1800 * b.qb * b.beta1 * ((γ u).ofLp 1 - sEq) ^ 2
    let ib := batteryDischargeCurrent b vt vb ((γ t).ofLp 0) ((γ t).ofLp 1)
    HasDerivAt E (-b.rb * ib ^ 2 - ((γ t).ofLp 0) ^ 2 / b.rp) t ∧
      deriv E t ≤ 0 := by
  dsimp only
  set vp : ℝ → ℝ := fun u ↦ (γ u).ofLp 0
  set s : ℝ → ℝ := fun u ↦ (γ u).ofLp 1
  set E : ℝ → ℝ := fun u ↦ (b.cp / 2) * vp u ^ 2 + 1800 * b.qb * b.beta1 * (s u - sEq) ^ 2
  set ib := batteryDischargeCurrent b vt vb (vp t) (s t)
  have hvp : HasDerivAt vp ((ib - vp t / b.rp) / b.cp) t := by
    simpa only [batteryDischargeTheveninVF_apply_zero, vp, s, ib] using
      hasDerivAt_euc2_coord_zero (hγ t)
  have hs : HasDerivAt s (-ib / (3600 * b.qb)) t := by
    simpa only [batteryDischargeTheveninVF_apply_one, vp, s, ib] using
      hasDerivAt_euc2_coord_one (hγ t)
  have h1 : HasDerivAt (fun u ↦ (b.cp / 2) * vp u ^ 2)
      (b.cp * vp t * ((ib - vp t / b.rp) / b.cp)) t := by
    have hsq : HasDerivAt (fun u ↦ vp u ^ 2) (2 * vp t * ((ib - vp t / b.rp) / b.cp)) t :=
      (hvp.fun_pow 2).congr_deriv (by simp [pow_one])
    refine (hsq.const_mul (b.cp / 2)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun u ↦ 1800 * b.qb * b.beta1 * (s u - sEq) ^ 2)
      (3600 * b.qb * b.beta1 * (s t - sEq) * (-ib / (3600 * b.qb))) t := by
    have hsq : HasDerivAt (fun u ↦ (s u - sEq) ^ 2)
        (2 * (s t - sEq) * (-ib / (3600 * b.qb))) t :=
      ((hs.sub_const sEq).fun_pow 2).congr_deriv (by simp [pow_one])
    refine (hsq.const_mul (1800 * b.qb * b.beta1)).congr_deriv ?_
    ring
  have hE : HasDerivAt E (-b.rb * ib ^ 2 - vp t ^ 2 / b.rp) t := by
    refine (h1.fun_add h2).congr_deriv ?_
    have hrb : b.rb ≠ 0 := hb.rb_ne_zero
    have hcp : b.cp ≠ 0 := hb.cp_ne_zero
    have hqb : b.qb ≠ 0 := hb.qb_ne_zero
    have hvoc_diff : b.beta1 * (s t - sEq) = batteryVoc b (s t) - (vt + vb) := by
      simp only [batteryVoc_apply] at hsEq ⊢
      linarith
    have hib_def : b.rb * ib = batteryVoc b (s t) - vt - vb - vp t := by
      simp only [ib, batteryDischargeCurrent_apply]
      field_simp [hrb]
    have hsq : b.rb * ib ^ 2 = (batteryVoc b (s t) - vt - vb - vp t) * ib := by
      calc b.rb * ib ^ 2 = (b.rb * ib) * ib := by ring
        _ = (batteryVoc b (s t) - vt - vb - vp t) * ib := by rw [hib_def]
    have hcancel1 : b.cp * vp t * ((ib - vp t / b.rp) / b.cp) =
        vp t * ib - vp t ^ 2 / b.rp := by
      field_simp [hcp]
    have hcancel2 : 3600 * b.qb * b.beta1 * (s t - sEq) * (-ib / (3600 * b.qb)) =
        -(b.beta1 * (s t - sEq)) * ib := by
      field_simp [hqb]
    rw [hcancel1, hcancel2, hvoc_diff]
    linarith [hsq]
  refine ⟨hE, ?_⟩
  rw [hE.deriv]
  have hrb_nn : 0 ≤ b.rb * ib ^ 2 := mul_nonneg hb.rb_pos.le (sq_nonneg _)
  have hrp_nn : 0 ≤ vp t ^ 2 / b.rp := div_nonneg (sq_nonneg _) hb.rp_pos.le
  linarith

end BatteryODE

/-! ### 3. Parameter Estimation Residual Objective -/

section ParameterObjective

/-- Literal signed terminal-voltage residual sum `∑ i, (vhat i - v i)`. -/
def batteryParamSignedObjective {n : ℕ} (vhat v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (vhat i - v i)

/-- Definitional unfolding of `batteryParamSignedObjective`. -/
theorem batteryParamSignedObjective_def {n : ℕ} (vhat v : Fin n → ℝ) :
    batteryParamSignedObjective vhat v = ∑ i : Fin n, (vhat i - v i) := rfl

@[simp, grind =]
theorem batteryParamSignedObjective_apply {n : ℕ} (vhat v : Fin n → ℝ) :
    batteryParamSignedObjective vhat v = ∑ i : Fin n, (vhat i - v i) := rfl

/-- Least-squares terminal-voltage residual objective `∑ i, (vhat i - v i) ^ 2`. -/
def batteryParamLeastSquaresObjective {n : ℕ} (vhat v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (vhat i - v i) ^ 2

/-- Definitional unfolding of `batteryParamLeastSquaresObjective`. -/
theorem batteryParamLeastSquaresObjective_def {n : ℕ} (vhat v : Fin n → ℝ) :
    batteryParamLeastSquaresObjective vhat v = ∑ i : Fin n, (vhat i - v i) ^ 2 := rfl

@[simp, grind =]
theorem batteryParamLeastSquaresObjective_apply {n : ℕ} (vhat v : Fin n → ℝ) :
    batteryParamLeastSquaresObjective vhat v = ∑ i : Fin n, (vhat i - v i) ^ 2 := rfl

/-- Nonnegativity of the least-squares residual objective. -/
theorem batteryParamLeastSquaresObjective_nonneg {n : ℕ} (vhat v : Fin n → ℝ) :
    0 ≤ batteryParamLeastSquaresObjective vhat v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact matching characterization: the least-squares residual objective vanishes if and only
if every predicted voltage equals its measured counterpart. -/
theorem batteryParamLeastSquaresObjective_eq_zero_iff {n : ℕ} (vhat v : Fin n → ℝ) :
    batteryParamLeastSquaresObjective vhat v = 0 ↔ ∀ i : Fin n, vhat i = v i := by
  rw [batteryParamLeastSquaresObjective_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]

/-- The literal signed residual sum can vanish even when every sample has a nonzero error. -/
theorem batteryParamSignedObjective_vanishes_nonzero_example :
    ∃ vhat v : Fin 2 → ℝ,
      batteryParamSignedObjective vhat v = 0 ∧ ∀ i : Fin 2, vhat i ≠ v i := by
  refine ⟨![13, 11], ![12, 12], ?_, fun i ↦ ?_⟩
  · simp [batteryParamSignedObjective_apply, Fin.sum_univ_two]
    norm_num
  · fin_cases i <;> norm_num

/-- For any positive sample size `n + 1`, the literal signed residual sum is unbounded below. -/
theorem batteryParamSignedObjective_unbounded_below (n : ℕ) (v : Fin (n + 1) → ℝ) (M : ℝ) :
    ∃ vhat : Fin (n + 1) → ℝ, batteryParamSignedObjective vhat v < M := by
  let vhat : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then v 0 + (M - 1) else v i
  refine ⟨vhat, ?_⟩
  rw [batteryParamSignedObjective_apply, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, (vhat i.succ - v i.succ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [vhat, Fin.succ_ne_zero]
  simp only [vhat, ↓reduceIte, add_sub_cancel_left, hrest, add_zero]
  linarith

end ParameterObjective

/-! ### 4. Unified Islanded AC Microgrid Dynamics and LAA Power Balance -/

section AC_Microgrid

/-- Physical parameters of the unified islanded AC microgrid: mechanical inertia `τ`, damping `d`,
generator inductance `l` and resistance `r`, terminal capacitance `c`, load resistance `rL` and
inductance `lL`, and generator pole count `z`. -/
@[ext]
structure MicrogridParams where
  /-- Prime-mover moment of inertia in kg-m^2. -/
  τ : ℝ
  /-- Mechanical damping coefficient. -/
  d : ℝ
  /-- Generator stator inductance in Henrys. -/
  l : ℝ
  /-- Generator stator resistance in Ohms. -/
  r : ℝ
  /-- Bus terminal capacitance in Farads. -/
  c : ℝ
  /-- AC load resistance in Ohms. -/
  rL : ℝ
  /-- AC load inductance in Henrys. -/
  lL : ℝ
  /-- Number of generator magnetic poles. -/
  z : ℕ

/-- Positivity of all physical parameters and pole count of the AC microgrid. -/
def IsPosMicrogridParams (m : MicrogridParams) : Prop :=
  0 < m.τ ∧ 0 < m.d ∧ 0 < m.l ∧ 0 < m.r ∧ 0 < m.c ∧ 0 < m.rL ∧ 0 < m.lL ∧ 0 < m.z

/-- Definitional unfolding of `IsPosMicrogridParams`. -/
theorem isPosMicrogridParams_def (m : MicrogridParams) :
    IsPosMicrogridParams m =
      (0 < m.τ ∧ 0 < m.d ∧ 0 < m.l ∧ 0 < m.r ∧ 0 < m.c ∧ 0 < m.rL ∧ 0 < m.lL ∧ 0 < m.z) :=
  rfl

@[simp, grind =]
theorem isPosMicrogridParams_iff (m : MicrogridParams) :
    IsPosMicrogridParams m ↔
      0 < m.τ ∧ 0 < m.d ∧ 0 < m.l ∧ 0 < m.r ∧ 0 < m.c ∧ 0 < m.rL ∧ 0 < m.lL ∧ 0 < m.z :=
  Iff.rfl

theorem IsPosMicrogridParams.τ_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) : 0 < m.τ :=
  hm.1

theorem IsPosMicrogridParams.d_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) : 0 < m.d :=
  hm.2.1

theorem IsPosMicrogridParams.l_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) : 0 < m.l :=
  hm.2.2.1

theorem IsPosMicrogridParams.r_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) : 0 < m.r :=
  hm.2.2.2.1

theorem IsPosMicrogridParams.c_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) : 0 < m.c :=
  hm.2.2.2.2.1

theorem IsPosMicrogridParams.rL_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) :
    0 < m.rL :=
  hm.2.2.2.2.2.1

theorem IsPosMicrogridParams.lL_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) :
    0 < m.lL :=
  hm.2.2.2.2.2.2.1

theorem IsPosMicrogridParams.z_pos {m : MicrogridParams} (hm : IsPosMicrogridParams m) :
    0 < m.z :=
  hm.2.2.2.2.2.2.2

/-- Benchmark microgrid parameters used in the numerical simulation (`τ = 2.5`, `d = 0.3`,
`l = 0.03`, `r = 0.2`, `c = 1e-5`, `r_L = 0.3`, `l_L = 0.03`, `z = 8`). -/
def benchmarkMicrogridParams : MicrogridParams where
  τ := 2.5
  d := 0.3
  l := 0.03
  r := 0.2
  c := 1e-5
  rL := 0.3
  lL := 0.03
  z := 8

/-- The benchmark microgrid parameters satisfy `IsPosMicrogridParams`. -/
theorem isPosMicrogridParams_benchmark : IsPosMicrogridParams benchmarkMicrogridParams := by
  simp only [isPosMicrogridParams_iff, benchmarkMicrogridParams]
  norm_num

/-- Coupled 7-dimensional microgrid state `(ω_m, i, v_c, i_L)` in $dq$ coordinates. -/
abbrev MicrogridState : Type :=
  ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Electrical angular frequency `ω_e = z * ω_m / 2`. -/
noncomputable def elecSpeed (m : MicrogridParams) (ωm : ℝ) : ℝ :=
  (m.z : ℝ) * ωm / 2

/-- Definitional unfolding of `elecSpeed`. -/
theorem elecSpeed_def (m : MicrogridParams) (ωm : ℝ) :
    elecSpeed m ωm = (m.z : ℝ) * ωm / 2 := rfl

@[simp, grind =]
theorem elecSpeed_apply (m : MicrogridParams) (ωm : ℝ) :
    elecSpeed m ωm = (m.z : ℝ) * ωm / 2 := rfl

/-- Generator electrical torque `T_e = ⟪v_c, i⟫_ℝ / ω_e`. -/
noncomputable def genElecTorque (m : MicrogridParams) (ωm : ℝ)
    (vc i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪vc, i⟫_ℝ / elecSpeed m ωm

/-- Definitional unfolding of `genElecTorque`. -/
theorem genElecTorque_def (m : MicrogridParams) (ωm : ℝ)
    (vc i : EuclideanSpace ℝ (Fin 2)) :
    genElecTorque m ωm vc i = ⟪vc, i⟫_ℝ / elecSpeed m ωm := rfl

@[simp, grind =]
theorem genElecTorque_apply (m : MicrogridParams) (ωm : ℝ)
    (vc i : EuclideanSpace ℝ (Fin 2)) :
    genElecTorque m ωm vc i = ⟪vc, i⟫_ℝ / elecSpeed m ωm := rfl

/-- Guarded torque–speed product `elecSpeed m ωm * genElecTorque m ωm vc i = ⟪vc, i⟫_ℝ` whenever
`elecSpeed m ωm ≠ 0`. -/
theorem elecSpeed_mul_genElecTorque (m : MicrogridParams) {ωm : ℝ} (hω : elecSpeed m ωm ≠ 0)
    (vc i : EuclideanSpace ℝ (Fin 2)) :
    elecSpeed m ωm * genElecTorque m ωm vc i = ⟪vc, i⟫_ℝ := by
  rw [genElecTorque_apply, mul_div_cancel₀ _ hω]

/-- Coupled 7-state islanded AC microgrid vector field in $dq$ coordinates. -/
noncomputable def microgridVF (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) : MicrogridState :=
  ((-m.d * x.1 + Tm - Te) / m.τ,
    (-(m.r / m.l)) • x.2.1 + elecSpeed m x.1 • skewJCLM x.2.1 + m.l⁻¹ • (v - x.2.2.1),
    m.c⁻¹ • (x.2.1 - x.2.2.2) + elecSpeed m x.1 • skewJCLM x.2.2.1,
    (-(m.rL / m.lL)) • x.2.2.2 + elecSpeed m x.1 • skewJCLM x.2.2.2 + m.lL⁻¹ • (vL - x.2.2.1))

/-- Definitional unfolding of `microgridVF`. -/
theorem microgridVF_def (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) :
    microgridVF m Tm Te v vL x =
      ((-m.d * x.1 + Tm - Te) / m.τ,
        (-(m.r / m.l)) • x.2.1 + elecSpeed m x.1 • skewJCLM x.2.1 + m.l⁻¹ • (v - x.2.2.1),
        m.c⁻¹ • (x.2.1 - x.2.2.2) + elecSpeed m x.1 • skewJCLM x.2.2.1,
        (-(m.rL / m.lL)) • x.2.2.2 + elecSpeed m x.1 • skewJCLM x.2.2.2 +
          m.lL⁻¹ • (vL - x.2.2.1)) := rfl

@[simp, grind =]
theorem microgridVF_fst (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) :
    (microgridVF m Tm Te v vL x).1 = (-m.d * x.1 + Tm - Te) / m.τ := rfl

@[simp, grind =]
theorem microgridVF_genCurrent (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) :
    (microgridVF m Tm Te v vL x).2.1 =
      (-(m.r / m.l)) • x.2.1 + elecSpeed m x.1 • skewJCLM x.2.1 + m.l⁻¹ • (v - x.2.2.1) := rfl

@[simp, grind =]
theorem microgridVF_capVoltage (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) :
    (microgridVF m Tm Te v vL x).2.2.1 =
      m.c⁻¹ • (x.2.1 - x.2.2.2) + elecSpeed m x.1 • skewJCLM x.2.2.1 := rfl

@[simp, grind =]
theorem microgridVF_loadCurrent (m : MicrogridParams) (Tm Te : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (x : MicrogridState) :
    (microgridVF m Tm Te v vL x).2.2.2 =
      (-(m.rL / m.lL)) • x.2.2.2 + elecSpeed m x.1 • skewJCLM x.2.2.2 +
        m.lL⁻¹ • (vL - x.2.2.1) := rfl

/-- Solution predicate for the coupled 7-state islanded AC microgrid ODE. -/
def IsCoupledMicrogridSol (m : MicrogridParams) (Tm Te : ℝ → ℝ)
    (v vL : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ → MicrogridState) : Prop :=
  ∀ t : ℝ, ∃ (ωm' : ℝ) (i' vc' iL' : EuclideanSpace ℝ (Fin 2)),
    HasDerivAt x (ωm', i', vc', iL') t ∧
    m.τ * ωm' = -m.d * (x t).1 + Tm t - Te t ∧
    m.l • i' = (-m.r) • (x t).2.1 + (m.l * elecSpeed m (x t).1) • skewJCLM (x t).2.1 +
      v t - (x t).2.2.1 ∧
    m.c • vc' = (x t).2.1 - (x t).2.2.2 +
      (elecSpeed m (x t).1 * m.c) • skewJCLM (x t).2.2.1 ∧
    m.lL • iL' = (-m.rL) • (x t).2.2.2 + (m.lL * elecSpeed m (x t).1) • skewJCLM (x t).2.2.2 +
      vL t - (x t).2.2.1

/-- Definitional unfolding of `IsCoupledMicrogridSol`. -/
theorem isCoupledMicrogridSol_def (m : MicrogridParams) (Tm Te : ℝ → ℝ)
    (v vL : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ → MicrogridState) :
    IsCoupledMicrogridSol m Tm Te v vL x =
      (∀ t : ℝ, ∃ (ωm' : ℝ) (i' vc' iL' : EuclideanSpace ℝ (Fin 2)),
        HasDerivAt x (ωm', i', vc', iL') t ∧
        m.τ * ωm' = -m.d * (x t).1 + Tm t - Te t ∧
        m.l • i' = (-m.r) • (x t).2.1 + (m.l * elecSpeed m (x t).1) • skewJCLM (x t).2.1 +
          v t - (x t).2.2.1 ∧
        m.c • vc' = (x t).2.1 - (x t).2.2.2 +
          (elecSpeed m (x t).1 * m.c) • skewJCLM (x t).2.2.1 ∧
        m.lL • iL' = (-m.rL) • (x t).2.2.2 + (m.lL * elecSpeed m (x t).1) • skewJCLM (x t).2.2.2 +
          vL t - (x t).2.2.1) := rfl

@[simp, grind =]
theorem isCoupledMicrogridSol_iff (m : MicrogridParams) (Tm Te : ℝ → ℝ)
    (v vL : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ → MicrogridState) :
    IsCoupledMicrogridSol m Tm Te v vL x ↔
      ∀ t : ℝ, ∃ (ωm' : ℝ) (i' vc' iL' : EuclideanSpace ℝ (Fin 2)),
        HasDerivAt x (ωm', i', vc', iL') t ∧
        m.τ * ωm' = -m.d * (x t).1 + Tm t - Te t ∧
        m.l • i' = (-m.r) • (x t).2.1 + (m.l * elecSpeed m (x t).1) • skewJCLM (x t).2.1 +
          v t - (x t).2.2.1 ∧
        m.c • vc' = (x t).2.1 - (x t).2.2.2 +
          (elecSpeed m (x t).1 * m.c) • skewJCLM (x t).2.2.1 ∧
        m.lL • iL' = (-m.rL) • (x t).2.2.2 + (m.lL * elecSpeed m (x t).1) • skewJCLM (x t).2.2.2 +
          vL t - (x t).2.2.1 := Iff.rfl

private theorem elec_rl_branch_scale {ind res ωe : ℝ} (hind : ind ≠ 0)
    (i v vc : EuclideanSpace ℝ (Fin 2)) :
    ind • ((-(res / ind)) • i + ωe • skewJCLM i + ind⁻¹ • (v - vc)) =
      (-res) • i + (ind * ωe) • skewJCLM i + v - vc := by
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : ind * (-(res / ind)) = -res := by field_simp [hind]
  have h2 : ind * ind⁻¹ = 1 := mul_inv_cancel₀ hind
  rw [h1, h2, one_smul]
  abel

/-- Under positive microgrid parameters, `IsCoupledMicrogridSol` is equivalent to solving the
explicit ODE `HasDerivAt x (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)) t`. -/
theorem isCoupledMicrogridSol_iff_hasDerivAt_microgridVF {m : MicrogridParams}
    (hm : IsPosMicrogridParams m) (Tm Te : ℝ → ℝ) (v vL : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : ℝ → MicrogridState) :
    IsCoupledMicrogridSol m Tm Te v vL x ↔
      ∀ t : ℝ, HasDerivAt x (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)) t := by
  have hτ : m.τ ≠ 0 := hm.τ_pos.ne'
  have hl : m.l ≠ 0 := hm.l_pos.ne'
  have hc : m.c ≠ 0 := hm.c_pos.ne'
  have hlL : m.lL ≠ 0 := hm.lL_pos.ne'
  constructor
  · intro hsol t
    rcases hsol t with ⟨ωm', i', vc', iL', hderiv, h1, h2, h3, h4⟩
    have hω : ωm' = (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).1 := by
      rw [microgridVF_fst, eq_div_iff hτ, mul_comm]; exact h1
    have hi : i' = (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.1 := by
      rw [microgridVF_genCurrent]
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hl
      dsimp only
      rw [h2, elec_rl_branch_scale hl]
    have hvc : vc' = (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.2.1 := by
      rw [microgridVF_capVoltage]
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hc
      dsimp only
      rw [h3, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_comm m.c]
    have hiL : iL' = (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.2.2 := by
      rw [microgridVF_loadCurrent]
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hlL
      dsimp only
      rw [h4, elec_rl_branch_scale hlL]
    have heq : (ωm', i', vc', iL') = microgridVF m (Tm t) (Te t) (v t) (vL t) (x t) :=
      Prod.ext hω (Prod.ext hi (Prod.ext hvc hiL))
    rwa [← heq]
  · intro hderiv t
    refine ⟨(microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).1,
      (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.1,
      (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.2.1,
      (microgridVF m (Tm t) (Te t) (v t) (vL t) (x t)).2.2.2,
      hderiv t, ?_, ?_, ?_, ?_⟩
    · rw [microgridVF_fst]; field_simp [hτ]
    · rw [microgridVF_genCurrent, elec_rl_branch_scale hl]
    · rw [microgridVF_capVoltage, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul, mul_comm m.c]
    · rw [microgridVF_loadCurrent, elec_rl_branch_scale hlL]

/-- Electrical 6-state subsystem `(i, v_c, i_L)` in $dq$ coordinates. -/
abbrev ElecSubState : Type :=
  EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Linear part of the fixed-speed microgrid electrical ODE as a continuous linear map. -/
noncomputable def microgridElecLinear (m : MicrogridParams) (ωe : ℝ) :
    ElecSubState →L[ℝ] ElecSubState :=
  let pI : ElecSubState →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.fst ℝ _ _
  let pVc : ElecSubState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pIL : ElecSubState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let rhsI := (-(m.r / m.l)) • pI + ωe • (skewJCLM.comp pI) - m.l⁻¹ • pVc
  let rhsVc := m.c⁻¹ • (pI - pIL) + ωe • (skewJCLM.comp pVc)
  let rhsIL := (-(m.rL / m.lL)) • pIL + ωe • (skewJCLM.comp pIL) - m.lL⁻¹ • pVc
  rhsI.prod (rhsVc.prod rhsIL)

/-- Electrical-subsystem affine vector field at fixed electrical speed `ωe` and constant
voltages `(v, vL)`. -/
noncomputable def microgridElecVF (m : MicrogridParams) (ωe : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (y : ElecSubState) : ElecSubState :=
  microgridElecLinear m ωe y + (m.l⁻¹ • v, (0 : EuclideanSpace ℝ (Fin 2)), m.lL⁻¹ • vL)

@[simp, grind =]
theorem microgridElecVF_apply (m : MicrogridParams) (ωe : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) (y : ElecSubState) :
    microgridElecVF m ωe v vL y =
      ((-(m.r / m.l)) • y.1 + ωe • skewJCLM y.1 + m.l⁻¹ • (v - y.2.1),
        m.c⁻¹ • (y.1 - y.2.2) + ωe • skewJCLM y.2.1,
        (-(m.rL / m.lL)) • y.2.2 + ωe • skewJCLM y.2.2 + m.lL⁻¹ • (vL - y.2.1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (-(m.r / m.l)) • y.1 + ωe • skewJCLM y.1 - m.l⁻¹ • y.2.1 + m.l⁻¹ • v = _
    module
  · change m.c⁻¹ • (y.1 - y.2.2) + ωe • skewJCLM y.2.1 + 0 = _
    rw [add_zero]
  · change (-(m.rL / m.lL)) • y.2.2 + ωe • skewJCLM y.2.2 - m.lL⁻¹ • y.2.1 + m.lL⁻¹ • vL = _
    module

/-- The fixed-speed electrical-subsystem vector field `microgridElecVF` is globally Lipschitz. -/
theorem lipschitzWith_microgridElecVF (m : MicrogridParams) (ωe : ℝ)
    (v vL : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : ℝ≥0, LipschitzWith K (microgridElecVF m ωe v vL) := by
  refine ⟨‖microgridElecLinear m ωe‖₊, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  simp only [microgridElecVF, dist_add_right]
  exact (microgridElecLinear m ωe).lipschitzWith.dist_le_mul y z

/-- Global existence of a coupled microgrid trajectory when the mechanical speed is regulated to a
constant `ωm₀` (`Tm t = m.d * ωm₀ + Te t`) under constant converter inputs `(v, vL)`. -/
theorem exists_isCoupledMicrogridSol_constOmega {m : MicrogridParams}
    (hm : IsPosMicrogridParams m) (ωm₀ : ℝ) (Te : ℝ → ℝ) (v vL : EuclideanSpace ℝ (Fin 2))
    (y₀ : ElecSubState) :
    ∃ x : ℝ → MicrogridState,
      x 0 = (ωm₀, y₀) ∧
      IsCoupledMicrogridSol m (fun t ↦ m.d * ωm₀ + Te t) Te (fun _ ↦ v) (fun _ ↦ vL) x := by
  have hlip := (lipschitzWith_microgridElecVF m (elecSpeed m ωm₀) v vL).choose_spec
  let y := ODE.globalSolution (microgridElecVF m (elecSpeed m ωm₀) v vL) hlip y₀
  let x : ℝ → MicrogridState := fun t ↦ (ωm₀, y t)
  refine ⟨x, Prod.ext rfl (ODE.globalSolution_zero _ _ _), ?_⟩
  rw [isCoupledMicrogridSol_iff_hasDerivAt_microgridVF hm]
  intro t
  have hy := ODE.hasDerivAt_globalSolution (microgridElecVF m (elecSpeed m ωm₀) v vL) hlip y₀ t
  have hω : HasDerivAt (fun _ : ℝ ↦ ωm₀) (0 : ℝ) t := hasDerivAt_const t ωm₀
  refine (HasDerivAt.prodMk hω hy).congr_deriv ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [x, microgridVF_fst]
    ring
  · simp only [x, microgridVF_genCurrent, microgridElecVF_apply]; rfl
  · simp only [x, microgridVF_capVoltage, microgridElecVF_apply]; rfl
  · simp only [x, microgridVF_loadCurrent, microgridElecVF_apply]; rfl

/-- Instantaneous AC capacitive power balance along any coupled microgrid solution:
`(m.c / 2) * d/dt ‖v_c(t)‖^2 = ⟪v_c(t), i(t)⟫_ℝ - ⟪v_c(t), i_L(t)⟫_ℝ`. -/
theorem hasDerivAt_microgrid_capEnergy {m : MicrogridParams} {Tm Te : ℝ → ℝ}
    {v vL : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → MicrogridState}
    (hsol : IsCoupledMicrogridSol m Tm Te v vL x) (t : ℝ) :
    HasDerivAt (fun s ↦ (m.c / 2) * ‖(x s).2.2.1‖ ^ 2)
      (⟪(x t).2.2.1, (x t).2.1⟫_ℝ - ⟪(x t).2.2.1, (x t).2.2.2⟫_ℝ) t := by
  rcases hsol t with ⟨ωm', i', vc', iL', hderiv, _, _, hvc_eq, _⟩
  have hvc_deriv : HasDerivAt (fun s ↦ (x s).2.2.1) vc' t :=
    hderiv.snd.snd.fst
  have hnorm_sq : HasDerivAt (fun s ↦ ‖(x s).2.2.1‖ ^ 2)
      (2 * ⟪(x t).2.2.1, vc'⟫_ℝ) t := by
    have hinner := hvc_deriv.inner ℝ hvc_deriv
    refine (hinner.congr_of_eventuallyEq
      (.of_forall fun s ↦ (real_inner_self_eq_norm_sq ((x s).2.2.1)).symm)).congr_deriv ?_
    rw [real_inner_comm vc' (x t).2.2.1]; ring
  have hscaled := hnorm_sq.const_mul (m.c / 2)
  refine hscaled.congr_deriv ?_
  have hinner_eq : (m.c / 2) * (2 * ⟪(x t).2.2.1, vc'⟫_ℝ) = ⟪(x t).2.2.1, m.c • vc'⟫_ℝ := by
    rw [inner_smul_right]; ring
  rw [hinner_eq, hvc_eq, inner_add_right, inner_sub_right, inner_smul_right,
    skewJ_inner_self, mul_zero, add_zero]

/-- Inductive–capacitive generator-bus energy balance along any coupled microgrid solution:
`(m.l / 2) ‖i(t)‖^2 + (m.c / 2) ‖v_c(t)‖^2` has derivative
`-m.r * ‖i(t)‖^2 + ⟪i(t), v(t)⟫_ℝ - ⟪v_c(t), i_L(t)⟫_ℝ`, cancelling the reactive coupling. -/
theorem hasDerivAt_microgrid_genCapEnergy {m : MicrogridParams} {Tm Te : ℝ → ℝ}
    {v vL : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → MicrogridState}
    (hsol : IsCoupledMicrogridSol m Tm Te v vL x) (t : ℝ) :
    HasDerivAt (fun s ↦ (m.l / 2) * ‖(x s).2.1‖ ^ 2 + (m.c / 2) * ‖(x s).2.2.1‖ ^ 2)
      (-m.r * ‖(x t).2.1‖ ^ 2 + ⟪(x t).2.1, v t⟫_ℝ - ⟪(x t).2.2.1, (x t).2.2.2⟫_ℝ) t := by
  rcases hsol t with ⟨ωm', i', vc', iL', hderiv, _, hi_eq, _, _⟩
  have hi_deriv : HasDerivAt (fun s ↦ (x s).2.1) i' t :=
    hderiv.snd.fst
  have hi_norm_sq : HasDerivAt (fun s ↦ ‖(x s).2.1‖ ^ 2)
      (2 * ⟪(x t).2.1, i'⟫_ℝ) t := by
    have hinner := hi_deriv.inner ℝ hi_deriv
    refine (hinner.congr_of_eventuallyEq
      (.of_forall fun s ↦ (real_inner_self_eq_norm_sq ((x s).2.1)).symm)).congr_deriv ?_
    rw [real_inner_comm i' (x t).2.1]; ring
  have hgen_energy : HasDerivAt (fun s ↦ (m.l / 2) * ‖(x s).2.1‖ ^ 2)
      (-m.r * ‖(x t).2.1‖ ^ 2 + ⟪(x t).2.1, v t⟫_ℝ - ⟪(x t).2.1, (x t).2.2.1⟫_ℝ) t := by
    refine (hi_norm_sq.const_mul (m.l / 2)).congr_deriv ?_
    have hinner_eq : (m.l / 2) * (2 * ⟪(x t).2.1, i'⟫_ℝ) = ⟪(x t).2.1, m.l • i'⟫_ℝ := by
      rw [inner_smul_right]; ring
    rw [hinner_eq, hi_eq, inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, skewJ_inner_self, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hcap_energy := hasDerivAt_microgrid_capEnergy hsol t
  refine (hgen_energy.fun_add hcap_energy).congr_deriv ?_
  rw [real_inner_comm (x t).2.1 (x t).2.2.1]
  ring

end AC_Microgrid

/-! ### 5. Bus Active Power Measurements and LAA Power-Balance Mitigation -/

section PowerBalance

/-- AC generator active power measurement `p_g = (1 / 2) * ⟪v_c, i⟫_ℝ`. -/
noncomputable def genActivePower (vc i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ⟪vc, i⟫_ℝ

/-- Definitional unfolding of `genActivePower`. -/
theorem genActivePower_def (vc i : EuclideanSpace ℝ (Fin 2)) :
    genActivePower vc i = (1 / 2) * ⟪vc, i⟫_ℝ := rfl

@[simp, grind =]
theorem genActivePower_apply (vc i : EuclideanSpace ℝ (Fin 2)) :
    genActivePower vc i = (1 / 2) * ⟪vc, i⟫_ℝ := rfl

/-- DC battery active power measurement `p_b = v_c * i_b`. -/
def batteryActivePower (vcDC ib : ℝ) : ℝ :=
  vcDC * ib

/-- Definitional unfolding of `batteryActivePower`. -/
theorem batteryActivePower_def (vcDC ib : ℝ) :
    batteryActivePower vcDC ib = vcDC * ib := rfl

@[simp, grind =]
theorem batteryActivePower_apply (vcDC ib : ℝ) :
    batteryActivePower vcDC ib = vcDC * ib := rfl

/-- AC load active power measurement `p_L = (1 / 2) * ⟪v_c, i_L⟫_ℝ`. -/
noncomputable def loadActivePower (vc iL : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ⟪vc, iL⟫_ℝ

/-- Definitional unfolding of `loadActivePower`. -/
theorem loadActivePower_def (vc iL : EuclideanSpace ℝ (Fin 2)) :
    loadActivePower vc iL = (1 / 2) * ⟪vc, iL⟫_ℝ := rfl

@[simp, grind =]
theorem loadActivePower_apply (vc iL : EuclideanSpace ℝ (Fin 2)) :
    loadActivePower vc iL = (1 / 2) * ⟪vc, iL⟫_ℝ := rfl

/-- Altered AC load active power measurement `p_L_hat = (1 / 2) * ⟪v_c, i_L⟫_ℝ + w_L` under false
data injection `w_L`. -/
noncomputable def alteredLoadPower (vc iL : EuclideanSpace ℝ (Fin 2)) (wL : ℝ) : ℝ :=
  loadActivePower vc iL + wL

/-- Definitional unfolding of `alteredLoadPower`. -/
theorem alteredLoadPower_def (vc iL : EuclideanSpace ℝ (Fin 2)) (wL : ℝ) :
    alteredLoadPower vc iL wL = loadActivePower vc iL + wL := rfl

@[simp, grind =]
theorem alteredLoadPower_apply (vc iL : EuclideanSpace ℝ (Fin 2)) (wL : ℝ) :
    alteredLoadPower vc iL wL = loadActivePower vc iL + wL := rfl

/-- Bus power-balance equality constraint `p_g + p_L + p_b = 0`. -/
def IsPowerBalanced (pg pL pb : ℝ) : Prop :=
  pg + pL + pb = 0

/-- Definitional unfolding of `IsPowerBalanced`. -/
theorem isPowerBalanced_def (pg pL pb : ℝ) :
    IsPowerBalanced pg pL pb = (pg + pL + pb = 0) := rfl

@[simp, grind =]
theorem isPowerBalanced_iff (pg pL pb : ℝ) :
    IsPowerBalanced pg pL pb ↔ pg + pL + pb = 0 := Iff.rfl

/-- Active-power form of the capacitive microgrid power balance: along any coupled microgrid
solution,
`(m.c / 4) * d/dt ‖v_c(t)‖^2 = genActivePower v_c(t) i(t) - loadActivePower v_c(t) i_L(t)`. -/
theorem hasDerivAt_microgrid_capActivePower {m : MicrogridParams} {Tm Te : ℝ → ℝ}
    {v vL : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → MicrogridState}
    (hsol : IsCoupledMicrogridSol m Tm Te v vL x) (t : ℝ) :
    HasDerivAt (fun s ↦ (m.c / 4) * ‖(x s).2.2.1‖ ^ 2)
      (genActivePower (x t).2.2.1 (x t).2.1 - loadActivePower (x t).2.2.1 (x t).2.2.2) t := by
  have h := (hasDerivAt_microgrid_capEnergy hsol t).const_mul (1 / 2 : ℝ)
  refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · ring
  · simp only [genActivePower_apply, loadActivePower_apply]
    ring

/-- Steady-state bus capacitor voltage (`deriv (fun s ↦ (m.c / 4) * ‖v_c(s)‖^2) t = 0`) holds
if and only if `genActivePower v_c(t) i(t) + (-loadActivePower v_c(t) i_L(t)) + 0 = 0`. -/
theorem capEnergy_deriv_zero_iff_powerBalanced {m : MicrogridParams} {Tm Te : ℝ → ℝ}
    {v vL : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → MicrogridState}
    (hsol : IsCoupledMicrogridSol m Tm Te v vL x) (t : ℝ) :
    deriv (fun s ↦ (m.c / 4) * ‖(x s).2.2.1‖ ^ 2) t = 0 ↔
      IsPowerBalanced (genActivePower (x t).2.2.1 (x t).2.1)
        (-loadActivePower (x t).2.2.1 (x t).2.2.2) 0 := by
  rw [(hasDerivAt_microgrid_capActivePower hsol t).deriv, isPowerBalanced_iff]
  constructor <;> intro h <;> linarith

/-- General LAA power-balance compensation theorem: if the nominal bus satisfies
`IsPowerBalanced pg pL pb0`, then under an altered load measurement `pL + wL` with identical
generator active power `pg`, bus power balance holds iff `pbHat = pb0 - wL`. -/
theorem laa_battery_power_compensation_iff {pg pL pb0 wL pbHat : ℝ}
    (hnom : IsPowerBalanced pg pL pb0) :
    IsPowerBalanced pg (pL + wL) pbHat ↔ pbHat = pb0 - wL := by
  simp only [isPowerBalanced_iff] at hnom ⊢
  constructor <;> intro h <;> linarith

/-- Zero-nominal-battery LAA power-balance compensation: if `pg + pL = 0`, then under altered
load `pL + wL` with unchanged `pg`, bus power balance holds iff `pbHat = -wL`. -/
theorem laa_battery_power_compensation_zero {pg pL wL pbHat : ℝ} (hnom : pg + pL = 0) :
    IsPowerBalanced pg (pL + wL) pbHat ↔ pbHat = -wL := by
  have h := laa_battery_power_compensation_iff (pg := pg) (pL := pL) (pb0 := 0) (wL := wL)
    (pbHat := pbHat) (by simp [hnom])
  simpa using h

/-- Bus-measurement form of LAA power compensation: given nominal power balance with
`genActivePower vc i`, `loadActivePower vc iL`, and `batteryActivePower vcDC ib0`, maintaining bus
power balance under `alteredLoadPower vc iL wL` requires `batteryActivePower vcDC ibHat` to equal
`batteryActivePower vcDC ib0 - wL`. -/
theorem laa_battery_power_compensation_alteredLoad {vc i iL : EuclideanSpace ℝ (Fin 2)}
    {vcDC ib0 wL ibHat : ℝ}
    (hnom : IsPowerBalanced (genActivePower vc i) (loadActivePower vc iL)
      (batteryActivePower vcDC ib0)) :
    IsPowerBalanced (genActivePower vc i) (alteredLoadPower vc iL wL)
        (batteryActivePower vcDC ibHat) ↔
      batteryActivePower vcDC ibHat = batteryActivePower vcDC ib0 - wL := by
  rw [alteredLoadPower_apply]
  exact laa_battery_power_compensation_iff hnom

/-- Battery current change required to mitigate an LAA injection `w_L`: for nonzero DC bus voltage
`vcDC ≠ 0`, maintaining bus power balance under `alteredLoadPower vc iL wL` with identical
generator active power holds if and only if `ibHat - ib0 = -wL / vcDC`. -/
theorem laa_battery_current_compensation_iff {vc i iL : EuclideanSpace ℝ (Fin 2)}
    {vcDC ib0 wL ibHat : ℝ} (hvc : vcDC ≠ 0)
    (hnom : IsPowerBalanced (genActivePower vc i) (loadActivePower vc iL)
      (batteryActivePower vcDC ib0)) :
    IsPowerBalanced (genActivePower vc i) (alteredLoadPower vc iL wL)
        (batteryActivePower vcDC ibHat) ↔
      ibHat - ib0 = -wL / vcDC := by
  rw [laa_battery_power_compensation_alteredLoad hnom,
    batteryActivePower_apply, batteryActivePower_apply]
  rw [eq_div_iff hvc]
  constructor <;> intro h <;> linarith

/-- Non-vacuity benchmark witness combining `benchmarkMicrogridParams`, `benchmarkBatteryParams`,
a globally defined constant-speed coupled microgrid trajectory, and exact LAA battery power and
current compensation (`vcDC = 12`, `wL = 18`, `ib0 = 0`, `ibHat = -1.5`). -/
theorem microgrid_laa_mitigation_benchmark_witness :
    let vc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![12, 0])
    let i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![6, 0])
    let iL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-6, 0])
    IsPosMicrogridParams benchmarkMicrogridParams ∧
      IsPosBatteryParams benchmarkBatteryParams ∧
      (∃ x : ℝ → MicrogridState,
        x 0 = (94.4, i, vc, iL) ∧
        IsCoupledMicrogridSol benchmarkMicrogridParams
          (fun _ ↦ benchmarkMicrogridParams.d * 94.4) (fun _ ↦ 0) (fun _ ↦ vc) (fun _ ↦ vc) x) ∧
      IsPowerBalanced (genActivePower vc i) (loadActivePower vc iL)
        (batteryActivePower 12 0) ∧
      IsPowerBalanced (genActivePower vc i) (alteredLoadPower vc iL 18)
        (batteryActivePower 12 (-1.5)) := by
  dsimp only
  let vc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![12, 0])
  let i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![6, 0])
  let iL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![-6, 0])
  refine ⟨isPosMicrogridParams_benchmark, isPosBatteryParams_benchmark, ?_, ?_, ?_⟩
  · simpa using exists_isCoupledMicrogridSol_constOmega isPosMicrogridParams_benchmark 94.4
      (fun _ ↦ 0) vc vc (i, vc, iL)
  · simp only [isPowerBalanced_iff, genActivePower_apply, loadActivePower_apply,
      batteryActivePower_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    norm_num [vc, i, iL]
  · simp only [isPowerBalanced_iff, genActivePower_apply, alteredLoadPower_apply,
      loadActivePower_apply, batteryActivePower_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, star_trivial]
    norm_num [vc, i, iL]

end PowerBalance

end Papers.arxiv_2507_01852
