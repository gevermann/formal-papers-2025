module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeff Moehlis, Michael Zimet, and Faranak Rajabi, "Nearly Optimal Chaotic Desynchronization of
Neural Oscillators", arXiv:2509.19531 (v1), https://arxiv.org/abs/2509.19531v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2509_19531/README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reduced Hodgkin–Huxley Dynamics, Electrotonic Population Coupling, and Event-Based Control

Formalization under standard Lean axioms of the Reduced Hodgkin–Huxley (RHH) single-neuron model,
the all-to-all electrotonically coupled neural population, and the threshold-triggered single-cycle
event-based control and horizon energy accounting from Jeff Moehlis, Michael Zimet, and Faranak
Rajabi, *Nearly Optimal Chaotic Desynchronization of Neural Oscillators* (`arXiv:2509.19531v1`).

To eliminate the removable `0 / 0` singularities in the classical Hodgkin–Huxley rate functions
`a_m(V)` at `V = -40` and `a_n(V)` at `V = -55`, we represent the rate kernel `x / (1 - exp(-x))` as
the reciprocal of the smooth integral `∫ s in 0..1, exp(-s * x)`. This agrees with the elementary
quotient at every nonzero argument, takes its exact l'Hôpital value `1` at `0`, and is globally
strictly positive and `C^1` on `ℝ` via differentiation under the integral sign.

## Main declarations

- **Smooth removable-singularity Hodgkin–Huxley rate kernel and gating kinetics**:
  - `hhExpIntegral`, `hhExpRate`, `hhExpRate_zero`, `hhExpRate_of_ne_zero`, `hhExpRate_pos`,
    `continuous_hhExpRate`, `contDiff_hhExpRate`.
  - `rhhAlphaM`, `rhhBetaM`, `rhhMInf`, `rhhAlphaN`, `rhhBetaN`, `rhhNInf`, together with
    removable-singularity evaluations at `V = -40` and `V = -55`, strict positivity, `(0, 1)`
    bounds on `rhhMInf` and `rhhNInf`, and `C^1` regularity.
  - Biophysical parameters `rhhVNa`, `rhhVK`, `rhhVL`, `rhhGNa`, `rhhGK`, `rhhGL`, `rhhCap`,
    `rhhBaselineCurrent`, `rhhNaturalPeriod`, `rhhPopCoupling`, `rhhNoiseIntensity`, and
    `rhhThresholdVoltage`.
- **Single-neuron RHH vector field and gating invariance**:
  - `rhhFV`, `rhhFN`, `contDiff_rhhFV`, `contDiff_rhhFN`, `rhhFN_zero_right_pos`,
    `rhhFN_one_right_neg`, `rhhFN_eq_zero_iff`.
  - `IsRHHTrajectoryOn`, `rhh_gating_mem_Icc_of_hasDerivWithinAt`, and
    `IsRHHTrajectoryOn.gating_mem_Icc`.
- **All-to-all electrotonically coupled RHH population and synchronizing variance decay**:
  - `meanVoltage` (reusing `ProbabilityTheory.sampleMean`), `electrotonicCoupling`,
    `electrotonicCoupling_eq_mul_meanVoltage_sub`, `sum_electrotonicCoupling`,
    `electrotonicCoupling_const`.
  - `coupledRHHDriftV`, `IsCoupledRHHTrajectoryOn`,
    `IsCoupledRHHTrajectoryOn.hasDerivWithinAt_meanVoltage`, and
    `isCoupledRHHTrajectoryOn_const_iff`.
  - `voltageVariance` (reusing `ProbabilityTheory.sampleVariance`), `voltageVariance_nonneg`,
    `voltageVariance_eq_zero_iff`, `sum_sub_meanVoltage_mul_electrotonicCoupling`, and
    `voltageVariance_eq_exp_mul_of_electrotonicCoupling`.
- **Event-based threshold control scheme and multi-cycle horizon energy**:
  - `IsSeparatedTriggerSchedule`, `singleCyclePulse`, `eventTriggeredSignal`,
    `pairwise_disjoint_Ico_of_isSeparatedTriggerSchedule`,
    `eventTriggeredSignal_eq_of_mem_Ico`, `eventTriggeredSignal_eq_zero_of_forall_notMem_Ico`,
    `eventTriggeredSignal_sq`, and `integral_eventTriggeredSignal_sq`.
  - `IsThresholdTriggered`, `exists_coupledRHHTrajectoryOn_hundred`,
    `exists_electrotonicCoupling_variance_decay_witness`, and
    `exists_eventTriggered_population_benchmark`.

## Source correspondence

- `\label{eq:Vndot}` (`cdc25.tex`, Section III): `IsRHHTrajectoryOn` and
  `isRHHTrajectoryOn_zero_iff`.
- `\label{eq:fv}` (`cdc25.tex`, Appendix): `rhhFV`, `rhhMInf`, `rhhAlphaM`, `rhhBetaM`, and
  `contDiff_rhhFV`.
- `\label{eq:fn}` (`cdc25.tex`, Appendix): `rhhFN`, `rhhAlphaN`, `rhhBetaN`, `contDiff_rhhFN`, and
  `rhh_gating_mem_Icc_of_hasDerivWithinAt`.
- `\label{pop}` and `\label{eq:Vndot_pop}` (`cdc25.tex`, Section IV, Table I):
  `meanVoltage`, `electrotonicCoupling`, `coupledRHHDriftV`, `IsCoupledRHHTrajectoryOn`,
  `IsCoupledRHHTrajectoryOn.hasDerivWithinAt_meanVoltage`, `isCoupledRHHTrajectoryOn_const_iff`,
  `voltageVariance_eq_exp_mul_of_electrotonicCoupling`, `IsSeparatedTriggerSchedule`,
  `eventTriggeredSignal`, `integral_eventTriggeredSignal_sq`, and `IsThresholdTriggered`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19531

open Filter MeasureTheory Set
open scoped Topology

/-! ### Smooth removable-singularity Hodgkin–Huxley rate kernel -/

/-- Integral representation `∫ s in 0..1, exp(-s * x)` of `(1 - exp(-x)) / x`, extending smoothly
across the removable singularity at `x = 0` where its value is `1`. -/
noncomputable def hhExpIntegral (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-s * x)

theorem hhExpIntegral_def (x : ℝ) : hhExpIntegral x = ∫ s in (0 : ℝ)..1, Real.exp (-s * x) := rfl

@[simp, grind =]
theorem hhExpIntegral_zero : hhExpIntegral 0 = 1 := by simp [hhExpIntegral]

/-- Away from `x = 0`, `hhExpIntegral x` equals `(1 - exp(-x)) / x`. -/
theorem hhExpIntegral_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    hhExpIntegral x = (1 - Real.exp (-x)) / x := by
  rw [hhExpIntegral]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t * x) / x) (Real.exp (-s * x)) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * x) (-x) s := by
      simpa using (hasDerivAt_id s).neg.mul_const x
    refine ((hlin.exp.neg).div_const x).congr_deriv ?_
    field_simp [hx]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, zero_mul, Real.exp_zero, neg_one_mul]
  ring

/-- `hhExpIntegral x` is strictly positive for every `x : ℝ`. -/
theorem hhExpIntegral_pos (x : ℝ) : 0 < hhExpIntegral x := by
  rw [hhExpIntegral]
  have hcont_const : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-x ⊓ 0)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hcont_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).intervalIntegrable 0 1
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, Real.exp (-x ⊓ 0) ≤ Real.exp (-s * x) := by
    intro s hs
    apply Real.exp_le_exp.mpr
    rcases le_total 0 x with hx | hx
    · exact inf_le_left.trans (by nlinarith [hs.2])
    · exact inf_le_right.trans (by nlinarith [hs.1])
  have hle := intervalIntegral.integral_mono_on zero_le_one hcont_const hcont_exp hmono
  have hconst : (∫ _ in (0 : ℝ)..1, Real.exp (-x ⊓ 0)) = Real.exp (-x ⊓ 0) := by simp
  exact (Real.exp_pos _).trans_le (hconst ▸ hle)

theorem hhExpIntegral_ne_zero (x : ℝ) : hhExpIntegral x ≠ 0 := (hhExpIntegral_pos x).ne'

private lemma contDiff_hhExpIntegral_aux (n : ℕ∞) : ContDiff ℝ n hhExpIntegral :=
  (Real.contDiff_exp.comp ((contDiff_snd.neg).mul contDiff_fst)).parametric_intervalIntegral

/-- Smooth removable-singularity Hodgkin–Huxley rate kernel `(∫ s in 0..1, exp(-s * x))⁻¹`,
agreeing with `x / (1 - exp(-x))` for `x ≠ 0` and taking value `1` at `x = 0`. -/
noncomputable def hhExpRate (x : ℝ) : ℝ := (hhExpIntegral x)⁻¹

theorem hhExpRate_def (x : ℝ) : hhExpRate x = (hhExpIntegral x)⁻¹ := rfl

@[simp, grind =]
theorem hhExpRate_zero : hhExpRate 0 = 1 := by simp [hhExpRate]

/-- Away from `x = 0`, `hhExpRate x` equals the elementary Hodgkin–Huxley quotient
`x / (1 - exp(-x))`. -/
theorem hhExpRate_of_ne_zero {x : ℝ} (hx : x ≠ 0) : hhExpRate x = x / (1 - Real.exp (-x)) := by
  rw [hhExpRate, hhExpIntegral_of_ne_zero hx, inv_div]

/-- `hhExpRate x` is strictly positive for all `x : ℝ`. -/
theorem hhExpRate_pos (x : ℝ) : 0 < hhExpRate x := inv_pos.mpr (hhExpIntegral_pos x)

theorem hhExpRate_ne_zero (x : ℝ) : hhExpRate x ≠ 0 := (hhExpRate_pos x).ne'

/-- `hhExpRate` is continuously differentiable (`C^1`) on all of `ℝ`. -/
theorem contDiff_hhExpRate : ContDiff ℝ 1 hhExpRate :=
  (contDiff_hhExpIntegral_aux 1).inv hhExpIntegral_ne_zero

/-- `hhExpRate` is continuous on all of `ℝ`. -/
theorem continuous_hhExpRate : Continuous hhExpRate := contDiff_hhExpRate.continuous

/-! ### Appendix gating rate functions and biophysical parameters -/

/-- Sodium activation opening rate `a_m(V)` from the RHH model, smoothly extended across the
removable singularity at `V = -40`. -/
noncomputable def rhhAlphaM (V : ℝ) : ℝ := hhExpRate ((V + 40) / 10)

theorem rhhAlphaM_def (V : ℝ) : rhhAlphaM V = hhExpRate ((V + 40) / 10) := rfl

@[simp, grind =]
theorem rhhAlphaM_neg_forty : rhhAlphaM (-40) = 1 := by simp [rhhAlphaM]

/-- Away from `V = -40`, `rhhAlphaM V` matches the Appendix formula
`0.1 (V + 40) / (1 - exp(-(V + 40) / 10))`. -/
theorem rhhAlphaM_of_ne_neg_forty {V : ℝ} (hV : V ≠ -40) :
    rhhAlphaM V = (1 / 10) * (V + 40) / (1 - Real.exp (-(V + 40) / 10)) := by
  have hx : (V + 40) / 10 ≠ 0 := fun h0 ↦ hV (by linarith)
  rw [rhhAlphaM, hhExpRate_of_ne_zero hx]
  have hneg : -((V + 40) / 10) = -(V + 40) / 10 := by ring
  rw [hneg]; ring

/-- `rhhAlphaM V` is strictly positive for every membrane voltage `V`. -/
theorem rhhAlphaM_pos (V : ℝ) : 0 < rhhAlphaM V := hhExpRate_pos ((V + 40) / 10)

/-- `rhhAlphaM` is `C^1` on `ℝ`. -/
theorem contDiff_rhhAlphaM : ContDiff ℝ 1 rhhAlphaM :=
  contDiff_hhExpRate.comp (((contDiff_id.add contDiff_const)).div_const 10)

/-- Sodium activation closing rate `b_m(V) = 4 exp(-(V + 65) / 18)`. -/
noncomputable def rhhBetaM (V : ℝ) : ℝ := 4 * Real.exp (-(V + 65) / 18)

theorem rhhBetaM_def (V : ℝ) : rhhBetaM V = 4 * Real.exp (-(V + 65) / 18) := rfl

/-- `rhhBetaM V` is strictly positive for every membrane voltage `V`. -/
theorem rhhBetaM_pos (V : ℝ) : 0 < rhhBetaM V := mul_pos (by norm_num) (Real.exp_pos _)

/-- `rhhBetaM` is `C^1` on `ℝ`. -/
theorem contDiff_rhhBetaM : ContDiff ℝ 1 rhhBetaM :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).neg).div_const 18))

/-- Steady-state sodium activation `m_∞(V) = a_m(V) / (a_m(V) + b_m(V))`. -/
noncomputable def rhhMInf (V : ℝ) : ℝ := rhhAlphaM V / (rhhAlphaM V + rhhBetaM V)

theorem rhhMInf_def (V : ℝ) : rhhMInf V = rhhAlphaM V / (rhhAlphaM V + rhhBetaM V) := rfl

/-- The denominator `rhhAlphaM V + rhhBetaM V` of `rhhMInf V` is strictly positive. -/
theorem rhhAlphaM_add_rhhBetaM_pos (V : ℝ) : 0 < rhhAlphaM V + rhhBetaM V :=
  add_pos (rhhAlphaM_pos V) (rhhBetaM_pos V)

/-- Steady-state sodium activation `rhhMInf V` is strictly positive for every `V`. -/
theorem rhhMInf_pos (V : ℝ) : 0 < rhhMInf V :=
  div_pos (rhhAlphaM_pos V) (rhhAlphaM_add_rhhBetaM_pos V)

/-- Steady-state sodium activation `rhhMInf V` is strictly less than `1` for every `V`. -/
theorem rhhMInf_lt_one (V : ℝ) : rhhMInf V < 1 :=
  (div_lt_one (rhhAlphaM_add_rhhBetaM_pos V)).mpr (lt_add_of_pos_right _ (rhhBetaM_pos V))

/-- `rhhMInf` is `C^1` on `ℝ`. -/
theorem contDiff_rhhMInf : ContDiff ℝ 1 rhhMInf :=
  contDiff_rhhAlphaM.div (contDiff_rhhAlphaM.add contDiff_rhhBetaM) fun V ↦
    (rhhAlphaM_add_rhhBetaM_pos V).ne'

/-- Potassium gating opening rate `a_n(V)` from the RHH model, smoothly extended across the
removable singularity at `V = -55`. -/
noncomputable def rhhAlphaN (V : ℝ) : ℝ := (1 / 10 : ℝ) * hhExpRate ((V + 55) / 10)

theorem rhhAlphaN_def (V : ℝ) : rhhAlphaN V = (1 / 10 : ℝ) * hhExpRate ((V + 55) / 10) := rfl

@[simp, grind =]
theorem rhhAlphaN_neg_fifty_five : rhhAlphaN (-55) = 1 / 10 := by simp [rhhAlphaN]

/-- Away from `V = -55`, `rhhAlphaN V` matches the Appendix formula
`0.01 (V + 55) / (1 - exp(-(V + 55) / 10))`. -/
theorem rhhAlphaN_of_ne_neg_fifty_five {V : ℝ} (hV : V ≠ -55) :
    rhhAlphaN V = (1 / 100) * (V + 55) / (1 - Real.exp (-(V + 55) / 10)) := by
  have hx : (V + 55) / 10 ≠ 0 := fun h0 ↦ hV (by linarith)
  rw [rhhAlphaN, hhExpRate_of_ne_zero hx]
  have hneg : -((V + 55) / 10) = -(V + 55) / 10 := by ring
  rw [hneg]; ring

/-- `rhhAlphaN V` is strictly positive for every membrane voltage `V`. -/
theorem rhhAlphaN_pos (V : ℝ) : 0 < rhhAlphaN V :=
  mul_pos (by norm_num) (hhExpRate_pos ((V + 55) / 10))

/-- `rhhAlphaN` is `C^1` on `ℝ`. -/
theorem contDiff_rhhAlphaN : ContDiff ℝ 1 rhhAlphaN :=
  contDiff_const.mul (contDiff_hhExpRate.comp (((contDiff_id.add contDiff_const)).div_const 10))

/-- Potassium gating closing rate `b_n(V) = 0.125 exp(-(V + 65) / 80)`. -/
noncomputable def rhhBetaN (V : ℝ) : ℝ := (1 / 8 : ℝ) * Real.exp (-(V + 65) / 80)

theorem rhhBetaN_def (V : ℝ) : rhhBetaN V = (1 / 8 : ℝ) * Real.exp (-(V + 65) / 80) := rfl

/-- `rhhBetaN V` is strictly positive for every membrane voltage `V`. -/
theorem rhhBetaN_pos (V : ℝ) : 0 < rhhBetaN V := mul_pos (by norm_num) (Real.exp_pos _)

/-- `rhhBetaN` is `C^1` on `ℝ`. -/
theorem contDiff_rhhBetaN : ContDiff ℝ 1 rhhBetaN :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).neg).div_const 80))

/-- Steady-state potassium gating value `n_∞(V) = a_n(V) / (a_n(V) + b_n(V))`. -/
noncomputable def rhhNInf (V : ℝ) : ℝ := rhhAlphaN V / (rhhAlphaN V + rhhBetaN V)

theorem rhhNInf_def (V : ℝ) : rhhNInf V = rhhAlphaN V / (rhhAlphaN V + rhhBetaN V) := rfl

/-- The denominator `rhhAlphaN V + rhhBetaN V` of `rhhNInf V` is strictly positive. -/
theorem rhhAlphaN_add_rhhBetaN_pos (V : ℝ) : 0 < rhhAlphaN V + rhhBetaN V :=
  add_pos (rhhAlphaN_pos V) (rhhBetaN_pos V)

/-- Steady-state potassium gating `rhhNInf V` is strictly positive for every `V`. -/
theorem rhhNInf_pos (V : ℝ) : 0 < rhhNInf V :=
  div_pos (rhhAlphaN_pos V) (rhhAlphaN_add_rhhBetaN_pos V)

/-- Steady-state potassium gating `rhhNInf V` is strictly less than `1` for every `V`. -/
theorem rhhNInf_lt_one (V : ℝ) : rhhNInf V < 1 :=
  (div_lt_one (rhhAlphaN_add_rhhBetaN_pos V)).mpr (lt_add_of_pos_right _ (rhhBetaN_pos V))

/-- `rhhNInf` is `C^1` on `ℝ`. -/
theorem contDiff_rhhNInf : ContDiff ℝ 1 rhhNInf :=
  contDiff_rhhAlphaN.div (contDiff_rhhAlphaN.add contDiff_rhhBetaN) fun V ↦
    (rhhAlphaN_add_rhhBetaN_pos V).ne'

/-- Sodium reversal potential `V_{Na} = 50` mV. -/
noncomputable def rhhVNa : ℝ := 50
/-- Potassium reversal potential `V_K = -77` mV. -/
noncomputable def rhhVK : ℝ := -77
/-- Leak reversal potential `V_L = -54.4` mV (`-272 / 5`). -/
noncomputable def rhhVL : ℝ := -272 / 5
/-- Maximal sodium conductance `\bar{g}_{Na} = 120` mS/cm`^2`. -/
noncomputable def rhhGNa : ℝ := 120
/-- Maximal potassium conductance `\bar{g}_K = 36` mS/cm`^2`. -/
noncomputable def rhhGK : ℝ := 36
/-- Leak conductance `\bar{g}_L = 0.3` mS/cm`^2` (`3 / 10`). -/
noncomputable def rhhGL : ℝ := 3 / 10
/-- Membrane capacitance `C = 1` `\mu`F/cm`^2`. -/
noncomputable def rhhCap : ℝ := 1
/-- Baseline neuronal current `I_b = 10` `\mu`A/cm`^2`. -/
noncomputable def rhhBaselineCurrent : ℝ := 10
/-- Natural spiking period `T = 11.85` ms (`1185 / 100`) of the RHH neuron at `I_b = 10`. -/
noncomputable def rhhNaturalPeriod : ℝ := 1185 / 100

theorem rhhNaturalPeriod_def : rhhNaturalPeriod = 1185 / 100 := rfl
/-- Homogeneous electrotonic population coupling strength `\alpha = 0.04` (`4 / 100`). -/
noncomputable def rhhPopCoupling : ℝ := 4 / 100
/-- Intrinsic noise parameter `D = 2` in the coupled population simulations. -/
noncomputable def rhhNoiseIntensity : ℝ := 2
/-- Event-based mean-voltage activation threshold `\bar{V} = -30` mV. -/
noncomputable def rhhThresholdVoltage : ℝ := -30

/-! ### Single-neuron RHH vector field, regularity, and gating `[0, 1]` invariance -/

/-- Voltage rate function `f_V(V, n)` of the Reduced Hodgkin–Huxley model with baseline current
`Ib` and membrane capacitance `C`. -/
noncomputable def rhhFV (Ib C V n : ℝ) : ℝ :=
  (Ib - rhhGNa * (rhhMInf V) ^ 3 * (4 / 5 - n) * (V - rhhVNa) -
    rhhGK * n ^ 4 * (V - rhhVK) - rhhGL * (V - rhhVL)) / C

theorem rhhFV_def (Ib C V n : ℝ) :
    rhhFV Ib C V n =
      (Ib - rhhGNa * (rhhMInf V) ^ 3 * (4 / 5 - n) * (V - rhhVNa) -
        rhhGK * n ^ 4 * (V - rhhVK) - rhhGL * (V - rhhVL)) / C := rfl

/-- Gating rate function `f_n(V, n) = a_n(V) (1 - n) - b_n(V) n` of the Reduced Hodgkin–Huxley
model. -/
noncomputable def rhhFN (V n : ℝ) : ℝ := rhhAlphaN V * (1 - n) - rhhBetaN V * n

theorem rhhFN_def (V n : ℝ) : rhhFN V n = rhhAlphaN V * (1 - n) - rhhBetaN V * n := rfl

/-- For nonzero capacitance `C ≠ 0`, the voltage vector field component `(V, n) ↦ rhhFV Ib C V n`
is jointly `C^1` on `ℝ × ℝ`. -/
theorem contDiff_rhhFV (Ib : ℝ) {C : ℝ} (hC : C ≠ 0) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rhhFV Ib C p.1 p.2) := by
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (rhhMInf p.1) ^ 3) :=
    (contDiff_rhhMInf.comp contDiff_fst).pow 3
  have hna : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ rhhGNa * (rhhMInf p.1) ^ 3 * (4 / 5 - p.2) * (p.1 - rhhVNa)) :=
    ((contDiff_const.mul hm).mul (contDiff_const.sub contDiff_snd)).mul
      (contDiff_fst.sub contDiff_const)
  have hk : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rhhGK * p.2 ^ 4 * (p.1 - rhhVK)) :=
    (contDiff_const.mul (contDiff_snd.pow 4)).mul (contDiff_fst.sub contDiff_const)
  have hl : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rhhGL * (p.1 - rhhVL)) :=
    contDiff_const.mul (contDiff_fst.sub contDiff_const)
  exact (((contDiff_const.sub hna).sub hk).sub hl).div contDiff_const fun _ ↦ hC

/-- The gating vector field component `(V, n) ↦ rhhFN V n` is jointly `C^1` on `ℝ × ℝ`. -/
theorem contDiff_rhhFN : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rhhFN p.1 p.2) :=
  ((contDiff_rhhAlphaN.comp contDiff_fst).mul (contDiff_const.sub contDiff_snd)).sub
    ((contDiff_rhhBetaN.comp contDiff_fst).mul contDiff_snd)

@[simp, grind =]
theorem rhhFN_zero_right (V : ℝ) : rhhFN V 0 = rhhAlphaN V := by simp [rhhFN]

/-- At the lower boundary `n = 0`, the gating drift `rhhFN V 0` is strictly inward (`> 0`). -/
theorem rhhFN_zero_right_pos (V : ℝ) : 0 < rhhFN V 0 := by simpa using rhhAlphaN_pos V

@[simp, grind =]
theorem rhhFN_one_right (V : ℝ) : rhhFN V 1 = -rhhBetaN V := by simp [rhhFN]

/-- At the upper boundary `n = 1`, the gating drift `rhhFN V 1` is strictly inward (`< 0`). -/
theorem rhhFN_one_right_neg (V : ℝ) : rhhFN V 1 < 0 := by
  simpa using neg_lt_zero.mpr (rhhBetaN_pos V)

/-- For fixed voltage `V`, the gating rate `rhhFN V n` vanishes if and only if `n = rhhNInf V`. -/
theorem rhhFN_eq_zero_iff (V n : ℝ) : rhhFN V n = 0 ↔ n = rhhNInf V := by
  have hsum : rhhAlphaN V + rhhBetaN V ≠ 0 := (rhhAlphaN_add_rhhBetaN_pos V).ne'
  rw [rhhFN, rhhNInf]
  have hlin : rhhAlphaN V * (1 - n) - rhhBetaN V * n =
      rhhAlphaN V - n * (rhhAlphaN V + rhhBetaN V) := by ring
  rw [hlin, sub_eq_zero, eq_div_iff hsum, eq_comm]

/-- Controlled single-neuron Reduced Hodgkin–Huxley trajectory `(V, n)` on `[a, b]` driven by
stimulus `u`, reducing at `u = 0` to the autonomous system `V' = f_V(V, n)`, `n' = f_n(V, n)`. -/
def IsRHHTrajectoryOn (Ib C : ℝ) (u V n : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    HasDerivWithinAt V (rhhFV Ib C (V t) (n t) + u t) (Icc a b) t ∧
      HasDerivWithinAt n (rhhFN (V t) (n t)) (Icc a b) t

theorem isRHHTrajectoryOn_def (Ib C : ℝ) (u V n : ℝ → ℝ) (a b : ℝ) :
    IsRHHTrajectoryOn Ib C u V n a b ↔
      ∀ t ∈ Icc a b,
        HasDerivWithinAt V (rhhFV Ib C (V t) (n t) + u t) (Icc a b) t ∧
          HasDerivWithinAt n (rhhFN (V t) (n t)) (Icc a b) t := Iff.rfl

@[simp, grind =]
theorem isRHHTrajectoryOn_zero_iff (Ib C : ℝ) (V n : ℝ → ℝ) (a b : ℝ) :
    IsRHHTrajectoryOn Ib C (fun _ ↦ 0) V n a b ↔
      ∀ t ∈ Icc a b,
        HasDerivWithinAt V (rhhFV Ib C (V t) (n t)) (Icc a b) t ∧
          HasDerivWithinAt n (rhhFN (V t) (n t)) (Icc a b) t := by simp [IsRHHTrajectoryOn]

private lemma nonneg_on_Icc_of_deriv_pos_at_zero {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hfa : 0 ≤ f a) (hzero : ∀ t ∈ Icc a b, f t = 0 → 0 < f' t) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  by_contra! hneg
  rcases hneg with ⟨t₁, ht₁, hft₁⟩
  let S : Set ℝ := {s ∈ Icc a t₁ | 0 ≤ f s}
  have haS : a ∈ S := ⟨⟨le_rfl, ht₁.1⟩, hfa⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_cl : t₀ ∈ closure S := csSup_mem_closure hSne hSbdd
  have hS_sub_at₁ : S ⊆ Icc a t₁ := fun _ hs ↦ hs.1
  have ht₀_at₁ : t₀ ∈ Icc a t₁ := isClosed_Icc.closure_subset_iff.mpr hS_sub_at₁ ht₀_cl
  have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀_at₁.1, ht₀_at₁.2.trans ht₁.2⟩
  have hft₀_nonneg : 0 ≤ f t₀ := by
    obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp ht₀_cl
    have hu_mem : ∀ᶠ k in atTop, u k ∈ Icc a b :=
      Eventually.of_forall fun k ↦ ⟨(huS k).1.1, (huS k).1.2.trans ht₁.2⟩
    have hu_ab : Tendsto u atTop (𝓝[Icc a b] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_mem
    exact ge_of_tendsto' ((hf t₀ ht₀_ab).continuousWithinAt.tendsto.comp hu_ab) fun k ↦ (huS k).2
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_at₁.2 fun h_eq ↦ by linarith [h_eq ▸ hft₀_nonneg]
  have hIoc_sub : Ioc t₀ t₁ ⊆ Icc a b := fun s hs ↦
    ⟨ht₀_at₁.1.trans hs.1.le, hs.2.trans ht₁.2⟩
  have hIoc_neg : ∀ s ∈ Ioc t₀ t₁, f s < 0 := by
    intro s hs
    by_contra! hfs
    exact hs.1.not_ge (le_csSup hSbdd ⟨⟨ht₀_at₁.1.trans hs.1.le, hs.2⟩, hfs⟩)
  have hneBot : (𝓝[Ioc t₀ t₁] t₀).NeBot :=
    (nhdsGT_neBot t₀).mono (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT ht₀_lt))
  have hft₀_nonpos : f t₀ ≤ 0 := by
    have hcont : Tendsto f (𝓝[Ioc t₀ t₁] t₀) (𝓝 (f t₀)) :=
      ((hf t₀ ht₀_ab).continuousWithinAt.mono hIoc_sub).tendsto
    exact le_of_tendsto hcont (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun s hs ↦ (hIoc_neg s hs).le))
  have hft₀ : f t₀ = 0 := le_antisymm hft₀_nonpos hft₀_nonneg
  have hderiv_Ioc : HasDerivWithinAt f (f' t₀) (Ioc t₀ t₁) t₀ := (hf t₀ ht₀_ab).mono hIoc_sub
  have hdiff_eq : Ioc t₀ t₁ \ {t₀} = Ioc t₀ t₁ :=
    sdiff_singleton_eq_self fun hmem ↦ hmem.1.ne rfl
  have hslope_lim : Tendsto (slope f t₀) (𝓝[Ioc t₀ t₁] t₀) (𝓝 (f' t₀)) := by
    simpa [hdiff_eq] using hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioc
  have hslope_nonpos : ∀ᶠ s in 𝓝[Ioc t₀ t₁] t₀, slope f t₀ s ≤ 0 := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_)
    rw [slope_def_field, hft₀, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hIoc_neg s hs).le (sub_pos.mpr hs.1).le
  have hf'_nonpos : f' t₀ ≤ 0 := le_of_tendsto hslope_lim hslope_nonpos
  linarith [hzero t₀ ht₀_ab hft₀]

/-- Positive invariance of the gating interval `[0, 1]` under the RHH gating equation: for any
voltage trace `V : ℝ → ℝ` on `[a, b]`, if `n` satisfies `n'(t) = rhhFN (V t) (n t)` within `[a, b]`
and starts in `[0, 1]` at `t = a`, then `n t ∈ [0, 1]` for all `t ∈ [a, b]`. -/
theorem rhh_gating_mem_Icc_of_hasDerivWithinAt {V n : ℝ → ℝ} {a b : ℝ}
    (hn : ∀ t ∈ Icc a b, HasDerivWithinAt n (rhhFN (V t) (n t)) (Icc a b) t)
    (hna : n a ∈ Icc 0 1) :
    ∀ t ∈ Icc a b, n t ∈ Icc 0 1 := by
  have hlo : ∀ t ∈ Icc a b, 0 ≤ n t := by
    refine nonneg_on_Icc_of_deriv_pos_at_zero hn hna.1 fun t _ hnt ↦ ?_
    rw [hnt]; exact rhhFN_zero_right_pos (V t)
  have hhi : ∀ t ∈ Icc a b, 0 ≤ 1 - n t := by
    refine nonneg_on_Icc_of_deriv_pos_at_zero (f := fun t ↦ 1 - n t)
      (f' := fun t ↦ -rhhFN (V t) (n t)) ?_ (sub_nonneg.mpr hna.2) ?_
    · intro t ht
      simpa using (hasDerivWithinAt_const t (Icc a b) (1 : ℝ)).fun_sub (hn t ht)
    · intro t _ hsub
      have hnt : n t = 1 := by linarith
      rw [hnt, rhhFN_one_right, neg_neg]
      exact rhhBetaN_pos (V t)
  exact fun t ht ↦ ⟨hlo t ht, sub_nonneg.mp (hhi t ht)⟩

/-- Along any controlled RHH trajectory on `[a, b]` with initial gating variable `n a ∈ [0, 1]`,
`n t ∈ [0, 1]` holds throughout `[a, b]`. -/
theorem IsRHHTrajectoryOn.gating_mem_Icc {Ib C : ℝ} {u V n : ℝ → ℝ} {a b : ℝ}
    (htraj : IsRHHTrajectoryOn Ib C u V n a b) (hna : n a ∈ Icc 0 1) :
    ∀ t ∈ Icc a b, n t ∈ Icc 0 1 :=
  rhh_gating_mem_Icc_of_hasDerivWithinAt (fun t ht ↦ (htraj t ht).2) hna

/-! ### All-to-all electrotonically coupled RHH population -/

/-- Population mean membrane voltage `\bar{V} = N⁻¹ ∑ j, V_j`, reusing the canonical
`ProbabilityTheory.sampleMean`. -/
noncomputable abbrev meanVoltage {N : ℕ} (V : Fin N → ℝ) : ℝ := ProbabilityTheory.sampleMean V

theorem meanVoltage_def {N : ℕ} (V : Fin N → ℝ) : meanVoltage V = (N : ℝ)⁻¹ * ∑ j : Fin N, V j := by
  rw [meanVoltage, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

theorem meanVoltage_zero (N : ℕ) : meanVoltage (fun _ : Fin N ↦ (0 : ℝ)) = 0 := by simp

/-- For a nonempty population (`0 < N`), the mean voltage of a synchronized state `fun _ ↦ v₀` is
`v₀`. -/
theorem meanVoltage_const {N : ℕ} (hN : 0 < N) (v₀ : ℝ) :
    meanVoltage (fun _ : Fin N ↦ v₀) = v₀ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ProbabilityTheory.sampleMean_const v₀

/-- All-to-all electrotonic coupling current `(1 / N) ∑ j, α (V_j - V_i)` acting on neuron `i`. -/
noncomputable def electrotonicCoupling {N : ℕ} (α : ℝ) (V : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, α * (V j - V i)

theorem electrotonicCoupling_def {N : ℕ} (α : ℝ) (V : Fin N → ℝ) (i : Fin N) :
    electrotonicCoupling α V i = (N : ℝ)⁻¹ * ∑ j : Fin N, α * (V j - V i) := rfl

/-- Mean-field form of all-to-all electrotonic coupling: each neuron feels a diffusive pull
`α * (meanVoltage V - V i)` toward the population mean voltage. -/
theorem electrotonicCoupling_eq_mul_meanVoltage_sub {N : ℕ} (α : ℝ) (V : Fin N → ℝ) (i : Fin N) :
    electrotonicCoupling α V i = α * (meanVoltage V - V i) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [electrotonicCoupling, meanVoltage_def]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN]

/-- Electrotonic coupling is conservative across the population: the sum of coupling currents over
all neurons is identically zero. -/
@[simp, grind =]
theorem sum_electrotonicCoupling {N : ℕ} (α : ℝ) (V : Fin N → ℝ) :
    ∑ i : Fin N, electrotonicCoupling α V i = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp_rw [electrotonicCoupling_eq_mul_meanVoltage_sub, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      meanVoltage_def]
    rw [mul_inv_cancel_left₀ hN', sub_self, mul_zero]

/-- Electrotonic coupling vanishes identically on any synchronized state `fun _ ↦ v₀`. -/
@[simp]
theorem electrotonicCoupling_const {N : ℕ} (α v₀ : ℝ) (i : Fin N) :
    electrotonicCoupling α (fun _ : Fin N ↦ v₀) i = 0 := by
  simp [electrotonicCoupling]

/-- Voltage drift `f_V(V_i, n_i) + (1 / N) ∑ j, α (V_j - V_i) + u(t) + η_i(t)` of neuron `i` in
the coupled RHH population with common control input `u` and neuron-specific realizations `η_i`. -/
noncomputable def coupledRHHDriftV {N : ℕ} (Ib C α : ℝ) (u : ℝ → ℝ) (η : Fin N → ℝ → ℝ)
    (t : ℝ) (V n : Fin N → ℝ) (i : Fin N) : ℝ :=
  rhhFV Ib C (V i) (n i) + electrotonicCoupling α V i + u t + η i t

theorem coupledRHHDriftV_def {N : ℕ} (Ib C α : ℝ) (u : ℝ → ℝ) (η : Fin N → ℝ → ℝ)
    (t : ℝ) (V n : Fin N → ℝ) (i : Fin N) :
    coupledRHHDriftV Ib C α u η t V n i =
      rhhFV Ib C (V i) (n i) + electrotonicCoupling α V i + u t + η i t := rfl

/-- Trajectory predicate for an `N`-neuron all-to-all electrotonically coupled RHH population on
`[a, b]` driven by common stimulus `u` and additive per-neuron inputs `η_i`. -/
def IsCoupledRHHTrajectoryOn {N : ℕ} (Ib C α : ℝ) (u : ℝ → ℝ) (η : Fin N → ℝ → ℝ)
    (V n : Fin N → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ i : Fin N, ∀ t ∈ Icc a b,
    HasDerivWithinAt (V i)
      (coupledRHHDriftV Ib C α u η t (fun j ↦ V j t) (fun j ↦ n j t) i) (Icc a b) t ∧
      HasDerivWithinAt (n i) (rhhFN (V i t) (n i t)) (Icc a b) t

theorem isCoupledRHHTrajectoryOn_def {N : ℕ} (Ib C α : ℝ) (u : ℝ → ℝ) (η : Fin N → ℝ → ℝ)
    (V n : Fin N → ℝ → ℝ) (a b : ℝ) :
    IsCoupledRHHTrajectoryOn Ib C α u η V n a b ↔
      ∀ i : Fin N, ∀ t ∈ Icc a b,
        HasDerivWithinAt (V i)
          (coupledRHHDriftV Ib C α u η t (fun j ↦ V j t) (fun j ↦ n j t) i) (Icc a b) t ∧
          HasDerivWithinAt (n i) (rhhFN (V i t) (n i t)) (Icc a b) t := Iff.rfl

/-- Every neuron's gating variable `n_i(t)` remains in `[0, 1]` along any coupled population
trajectory on `[a, b]` whenever `n_i(a) ∈ [0, 1]`. -/
theorem IsCoupledRHHTrajectoryOn.gating_mem_Icc {N : ℕ} {Ib C α : ℝ} {u : ℝ → ℝ}
    {η V n : Fin N → ℝ → ℝ} {a b : ℝ}
    (htraj : IsCoupledRHHTrajectoryOn Ib C α u η V n a b) (i : Fin N) (hna : n i a ∈ Icc 0 1) :
    ∀ t ∈ Icc a b, n i t ∈ Icc 0 1 :=
  rhh_gating_mem_Icc_of_hasDerivWithinAt (fun t ht ↦ (htraj i t ht).2) hna

/-- Mean-voltage evolution law: along any coupled RHH population trajectory (`0 < N`), internal
electrotonic coupling currents cancel identically in the mean membrane voltage derivative, leaving
the mean intrinsic ionic current plus the common input `u(t)` and the empirical noise average. -/
theorem IsCoupledRHHTrajectoryOn.hasDerivWithinAt_meanVoltage {N : ℕ} {Ib C α : ℝ} {u : ℝ → ℝ}
    {η V n : Fin N → ℝ → ℝ} {a b t : ℝ} (hN : 0 < N)
    (htraj : IsCoupledRHHTrajectoryOn Ib C α u η V n a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ meanVoltage (fun i ↦ V i s))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, rhhFV Ib C (V i t) (n i t) + u t +
        (N : ℝ)⁻¹ * ∑ i : Fin N, η i t) (Icc a b) t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [meanVoltage_def]
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V i s)
      (∑ i : Fin N, coupledRHHDriftV Ib C α u η t (fun j ↦ V j t) (fun j ↦ n j t) i)
      (Icc a b) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (htraj i t ht).1
  have hmul : HasDerivWithinAt (fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, V i s)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        coupledRHHDriftV Ib C α u η t (fun j ↦ V j t) (fun j ↦ n j t) i) (Icc a b) t :=
    hsum.const_mul (N : ℝ)⁻¹
  refine hmul.congr_deriv ?_
  simp only [coupledRHHDriftV, Finset.sum_add_distrib, sum_electrotonicCoupling, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

/-- Synchronized manifold invariance: in the absence of per-neuron noise (`η = 0`), a homogeneous
state `(fun _ ↦ V₀, fun _ ↦ n₀)` of a nonempty coupled population (`0 < N`) solves the coupled
RHH equations if and only if `(V₀, n₀)` solves the single-neuron controlled RHH equations. -/
theorem isCoupledRHHTrajectoryOn_const_iff {N : ℕ} (hN : 0 < N) (Ib C α : ℝ)
    (u V₀ n₀ : ℝ → ℝ) (a b : ℝ) :
    IsCoupledRHHTrajectoryOn (N := N) Ib C α u (fun _ _ ↦ 0) (fun _ ↦ V₀) (fun _ ↦ n₀) a b ↔
      IsRHHTrajectoryOn Ib C u V₀ n₀ a b := by
  constructor
  · intro hpop t ht
    have h0 := hpop ⟨0, hN⟩ t ht
    simpa [coupledRHHDriftV] using h0
  · intro hsingle i t ht
    simpa [coupledRHHDriftV] using hsingle t ht

/-- Empirical voltage variance `(1 / N) ∑ i, (V_i - meanVoltage V) ^ 2` measuring voltage
desynchronization across the population, reusing the canonical `ProbabilityTheory.sampleVariance`.
-/
noncomputable abbrev voltageVariance {N : ℕ} (V : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.sampleVariance V

theorem voltageVariance_def {N : ℕ} (V : Fin N → ℝ) :
    voltageVariance V = (N : ℝ)⁻¹ * ∑ i : Fin N, (V i - meanVoltage V) ^ 2 := by
  rw [voltageVariance, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin, div_eq_inv_mul]

/-- Population voltage variance is always nonnegative. -/
theorem voltageVariance_nonneg {N : ℕ} (V : Fin N → ℝ) : 0 ≤ voltageVariance V :=
  ProbabilityTheory.sampleVariance_nonneg V

/-- Population voltage variance vanishes if and only if all neurons share the exact same membrane
voltage. -/
theorem voltageVariance_eq_zero_iff {N : ℕ} (V : Fin N → ℝ) :
    voltageVariance V = 0 ↔ ∀ i j : Fin N, V i = V j :=
  ProbabilityTheory.sampleVariance_eq_zero_iff V

/-- Coupling-dissipation identity: the inner product of voltage deviations from the mean with the
electrotonic coupling vector equals `-α` times the squared deviation sum. -/
theorem sum_sub_meanVoltage_mul_electrotonicCoupling {N : ℕ} (α : ℝ) (V : Fin N → ℝ) :
    ∑ i : Fin N, (V i - meanVoltage V) * electrotonicCoupling α V i =
      -α * ∑ i : Fin N, (V i - meanVoltage V) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [electrotonicCoupling_eq_mul_meanVoltage_sub]
  ring

/-- Synchronizing effect of electrotonic coupling: under pure all-to-all electrotonic coupling plus
any common stimulus `u(t)` (`V_i'(t) = electrotonicCoupling α (V(t)) i + u(t)` on `[a, b]`), the
common input cancels out of voltage differences and the population voltage variance evolves as
`voltageVariance (V(t)) = exp(-2 α (t - a)) * voltageVariance (V(a))` (decaying exponentially for
`α > 0`). -/
theorem voltageVariance_eq_exp_mul_of_electrotonicCoupling {N : ℕ} {α : ℝ} {u : ℝ → ℝ}
    {V : Fin N → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : ∀ i : Fin N, ∀ t ∈ Icc a b,
      HasDerivWithinAt (V i) (electrotonicCoupling α (fun j ↦ V j t) i + u t) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      voltageVariance (fun i ↦ V i t) =
        Real.exp (-2 * α * (t - a)) * voltageVariance (fun i ↦ V i a) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro t _
    simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmean : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun τ ↦ meanVoltage (fun j ↦ V j τ)) (u s) (Icc a b) s := by
      intro s hs
      simp_rw [meanVoltage_def]
      have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hV j s hs
      have hmul : HasDerivWithinAt (fun τ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, V j τ)
          ((N : ℝ)⁻¹ * ∑ j : Fin N, (electrotonicCoupling α (fun k ↦ V k s) j + u s))
          (Icc a b) s := hsum.const_mul (N : ℝ)⁻¹
      refine hmul.congr_deriv ?_
      simp only [Finset.sum_add_distrib, sum_electrotonicCoupling, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN']
    have hvar : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun τ ↦ voltageVariance (fun i ↦ V i τ))
          (-2 * α * voltageVariance (fun i ↦ V i s)) (Icc a b) s := by
      intro s hs
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          HasDerivWithinAt (fun τ ↦ (V i τ - meanVoltage (fun j ↦ V j τ)) ^ 2)
            (2 * (V i s - meanVoltage (fun j ↦ V j s)) *
              electrotonicCoupling α (fun j ↦ V j s) i) (Icc a b) s := by
        intro i _
        have hdiff := (hV i s hs).fun_sub (hmean s hs)
        have hsq := hdiff.fun_mul hdiff
        simp_rw [← sq] at hsq
        refine hsq.congr_deriv ?_
        ring
      have hsum : HasDerivWithinAt
          (fun τ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (V i τ - meanVoltage (fun j ↦ V j τ)) ^ 2)
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
            2 * (V i s - meanVoltage (fun j ↦ V j s)) *
              electrotonicCoupling α (fun j ↦ V j s) i) (Icc a b) s :=
        (HasDerivWithinAt.fun_sum hterm).const_mul (N : ℝ)⁻¹
      simp_rw [voltageVariance_def]
      refine hsum.congr_deriv ?_
      have hfactor : ∑ i : Fin N,
          2 * (V i s - meanVoltage (fun j ↦ V j s)) *
            electrotonicCoupling α (fun j ↦ V j s) i =
          2 * ∑ i : Fin N,
            (V i s - meanVoltage (fun j ↦ V j s)) *
              electrotonicCoupling α (fun j ↦ V j s) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, sum_sub_meanVoltage_mul_electrotonicCoupling]
      ring
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * (s - a)) * voltageVariance (fun i ↦ V i s)
    have hg : ∀ s ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) s := by
      intro s hs
      have hlin : HasDerivWithinAt (fun τ ↦ 2 * α * (τ - a)) (2 * α) (Icc a b) s := by
        simpa using ((hasDerivWithinAt_id s (Icc a b)).sub_const a).const_mul (2 * α)
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (2 * α * (τ - a)))
          (Real.exp (2 * α * (s - a)) * (2 * α)) (Icc a b) s := hlin.exp
      refine (hexp.fun_mul (hvar s hs)).congr_deriv ?_
      ring
    intro t ht
    have hnorm : ‖g t - g a‖ ≤ 0 * ‖t - a‖ :=
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg (fun _ _ ↦ by simp)
        ⟨le_rfl, hab⟩ ht
    have hga : g t = g a := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
    have hexp_ga : Real.exp (2 * α * (t - a)) * voltageVariance (fun i ↦ V i t) =
        voltageVariance (fun i ↦ V i a) := by simpa [g] using hga
    calc
      voltageVariance (fun i ↦ V i t) =
          Real.exp (-2 * α * (t - a)) *
            (Real.exp (2 * α * (t - a)) * voltageVariance (fun i ↦ V i t)) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-2 * α * (t - a)) * voltageVariance (fun i ↦ V i a) := by rw [hexp_ga]

/-! ### Event-based threshold control scheme and multi-cycle horizon energy -/

/-- A trigger schedule `τ = [t₁, t₂, ...]` is `T`-separated if each activation starts only after
the previous single-cycle stimulus window `[t_k, t_k + T)` has finished (`t_k + T ≤ t_{k+1}`). -/
def IsSeparatedTriggerSchedule (T : ℝ) (τ : List ℝ) : Prop := τ.IsChain (fun t₁ t₂ ↦ t₁ + T ≤ t₂)

theorem isSeparatedTriggerSchedule_def (T : ℝ) (τ : List ℝ) :
    IsSeparatedTriggerSchedule T τ ↔ τ.IsChain (fun t₁ t₂ ↦ t₁ + T ≤ t₂) := Iff.rfl

@[simp]
theorem isSeparatedTriggerSchedule_nil (T : ℝ) : IsSeparatedTriggerSchedule T [] := List.IsChain.nil

@[simp]
theorem isSeparatedTriggerSchedule_singleton (T t₀ : ℝ) : IsSeparatedTriggerSchedule T [t₀] :=
  List.IsChain.singleton t₀

/-- Single-cycle control pulse starting at trigger time `t₀` of duration `T`, applying the
waveform `s ↦ w (s - t₀)` on `[t₀, t₀ + T)` and `0` outside. -/
noncomputable def singleCyclePulse (T t₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ico t₀ (t₀ + T)).indicator (fun s ↦ w (s - t₀)) t

theorem singleCyclePulse_def (T t₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    singleCyclePulse T t₀ w t = (Ico t₀ (t₀ + T)).indicator (fun s ↦ w (s - t₀)) t := rfl

theorem singleCyclePulse_of_mem {T t₀ : ℝ} (w : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    singleCyclePulse T t₀ w t = w (t - t₀) := indicator_of_mem ht _

theorem singleCyclePulse_of_notMem {T t₀ : ℝ} (w : ℝ → ℝ) {t : ℝ} (ht : t ∉ Ico t₀ (t₀ + T)) :
    singleCyclePulse T t₀ w t = 0 := indicator_of_notMem ht _

/-- Event-triggered multi-cycle control signal formed by summing single-cycle pulses over the
activation schedule `τ`. -/
noncomputable def eventTriggeredSignal (T : ℝ) (w : ℝ → ℝ) (τ : List ℝ) (t : ℝ) : ℝ :=
  (τ.map (fun t₀ ↦ singleCyclePulse T t₀ w t)).sum

theorem eventTriggeredSignal_def (T : ℝ) (w : ℝ → ℝ) (τ : List ℝ) (t : ℝ) :
    eventTriggeredSignal T w τ t = (τ.map (fun t₀ ↦ singleCyclePulse T t₀ w t)).sum := rfl

@[simp, grind =]
theorem eventTriggeredSignal_nil (T : ℝ) (w : ℝ → ℝ) (t : ℝ) : eventTriggeredSignal T w [] t = 0 :=
  rfl

@[simp, grind =]
theorem eventTriggeredSignal_cons (T : ℝ) (w : ℝ → ℝ) (t₀ : ℝ) (τ : List ℝ) (t : ℝ) :
    eventTriggeredSignal T w (t₀ :: τ) t =
      singleCyclePulse T t₀ w t + eventTriggeredSignal T w τ t := by simp [eventTriggeredSignal]

private lemma pairwise_le_of_isSeparatedTriggerSchedule {T : ℝ} {τ : List ℝ} (hT : 0 ≤ T)
    (hτ : IsSeparatedTriggerSchedule T τ) : τ.Pairwise (fun t₁ t₂ ↦ t₁ + T ≤ t₂) := by
  rw [IsSeparatedTriggerSchedule] at hτ
  induction hτ with
  | nil => exact List.Pairwise.nil
  | singleton a => exact List.pairwise_singleton _ a
  | cons_cons hab _ ih =>
      refine List.Pairwise.cons (fun c hc ↦ ?_) ih
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab
      · linarith [(List.pairwise_cons.mp ih).1 c hc']

/-- Under `0 < T` and `IsSeparatedTriggerSchedule T τ`, the active cycle windows `[t_k, t_k + T)`
are pairwise disjoint along the schedule `τ`. -/
theorem pairwise_disjoint_Ico_of_isSeparatedTriggerSchedule {T : ℝ} {τ : List ℝ} (hT : 0 < T)
    (hτ : IsSeparatedTriggerSchedule T τ) :
    τ.Pairwise (fun t₁ t₂ ↦ Disjoint (Ico t₁ (t₁ + T)) (Ico t₂ (t₂ + T))) := by
  refine (pairwise_le_of_isSeparatedTriggerSchedule hT.le hτ).imp ?_
  intro t₁ t₂ hle
  exact Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by linarith [ht₁.2, ht₂.1]

/-- Under `0 < T` and `IsSeparatedTriggerSchedule T τ`, all trigger times in `τ` are distinct. -/
theorem nodup_of_isSeparatedTriggerSchedule {T : ℝ} {τ : List ℝ} (hT : 0 < T)
    (hτ : IsSeparatedTriggerSchedule T τ) : τ.Nodup := by
  refine (pairwise_le_of_isSeparatedTriggerSchedule hT.le hτ).imp ?_
  intro t₁ t₂ hle h_eq
  linarith

/-- If no trigger window `[t₀, t₀ + T)` in `τ` contains `t`, the event-triggered control signal
evaluates to `0` at `t`. -/
theorem eventTriggeredSignal_eq_zero_of_forall_notMem_Ico {T : ℝ} {w : ℝ → ℝ} {τ : List ℝ}
    {t : ℝ} (ht : ∀ t₀ ∈ τ, t ∉ Ico t₀ (t₀ + T)) :
    eventTriggeredSignal T w τ t = 0 := by
  induction τ with
  | nil => simp
  | cons t₀ rest ih =>
      rw [eventTriggeredSignal_cons,
        singleCyclePulse_of_notMem w (ht t₀ List.mem_cons_self),
        ih fun s hs ↦ ht s (List.mem_cons_of_mem t₀ hs), add_zero]

/-- For `0 < T` and a `T`-separated schedule `τ`, if `t` lies in `[t₀, t₀ + T)` for `t₀ ∈ τ`, then
all other pulses vanish at `t` and `eventTriggeredSignal T w τ t = w (t - t₀)`. -/
theorem eventTriggeredSignal_eq_of_mem_Ico {T : ℝ} {w : ℝ → ℝ} {τ : List ℝ} {t₀ t : ℝ}
    (hT : 0 < T) (hτ : IsSeparatedTriggerSchedule T τ) (ht₀ : t₀ ∈ τ)
    (ht : t ∈ Ico t₀ (t₀ + T)) :
    eventTriggeredSignal T w τ t = w (t - t₀) := by
  have hdisj := pairwise_disjoint_Ico_of_isSeparatedTriggerSchedule hT hτ
  induction τ with
  | nil => cases ht₀
  | cons a rest ih =>
      obtain ⟨ha_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
      have hrest_sep : IsSeparatedTriggerSchedule T rest := hτ.tail
      rcases List.mem_cons.mp ht₀ with rfl | ht₀_rest
      · rw [eventTriggeredSignal_cons, singleCyclePulse_of_mem w ht,
          eventTriggeredSignal_eq_zero_of_forall_notMem_Ico, add_zero]
        intro s hs hts
        exact Set.disjoint_left.mp (ha_disj s hs) ht hts
      · have hta : t ∉ Ico a (a + T) := fun hta ↦
          Set.disjoint_left.mp (ha_disj t₀ ht₀_rest) hta ht
        rw [eventTriggeredSignal_cons, singleCyclePulse_of_notMem w hta, zero_add]
        exact ih hrest_sep ht₀_rest hrest_disj

/-- Because separated trigger windows are disjoint, the pointwise square of the event-triggered
control signal equals the sum of the squared individual single-cycle pulses. -/
theorem eventTriggeredSignal_sq {T : ℝ} {w : ℝ → ℝ} {τ : List ℝ} (hT : 0 < T)
    (hτ : IsSeparatedTriggerSchedule T τ) (t : ℝ) :
    (eventTriggeredSignal T w τ t) ^ 2 =
      (τ.map (fun t₀ ↦ (singleCyclePulse T t₀ w t) ^ 2)).sum := by
  have hdisj := pairwise_disjoint_Ico_of_isSeparatedTriggerSchedule hT hτ
  induction τ with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
      have hrest_sep : IsSeparatedTriggerSchedule T rest := hτ.tail
      rw [eventTriggeredSignal_cons, List.map_cons, List.sum_cons, ← ih hrest_sep hrest_disj]
      by_cases hta : t ∈ Ico a (a + T)
      · have hzero : eventTriggeredSignal T w rest t = 0 := by
          refine eventTriggeredSignal_eq_zero_of_forall_notMem_Ico fun s hs hts ↦ ?_
          exact Set.disjoint_left.mp (ha_disj s hs) hta hts
        rw [hzero, add_zero, zero_pow two_ne_zero, add_zero]
      · rw [singleCyclePulse_of_notMem w hta, zero_add, zero_pow two_ne_zero, zero_add]

private lemma intervalIntegrable_and_integral_singleCyclePulse_sq {T T_sim t₀ : ℝ} {w : ℝ → ℝ}
    (hT : 0 < T) (hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 T) (ht₀_lo : 0 ≤ t₀)
    (ht₀_hi : t₀ + T ≤ T_sim) :
    IntervalIntegrable (fun t ↦ (singleCyclePulse T t₀ w t) ^ 2) volume 0 T_sim ∧
      (∫ t in (0 : ℝ)..T_sim, (singleCyclePulse T t₀ w t) ^ 2) =
        ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ (singleCyclePulse T t₀ w t) ^ 2
  have h1_eq : EqOn (fun _ : ℝ ↦ (0 : ℝ)) f (uIoo 0 t₀) := by
    rw [uIoo_of_le ht₀_lo]; intro t ht
    simp [f, singleCyclePulse_of_notMem w fun hmem ↦ ht.2.not_ge hmem.1]
  have h2_eq : EqOn (fun t : ℝ ↦ (w (t - t₀)) ^ 2) f (uIoo t₀ (t₀ + T)) := by
    rw [uIoo_of_le (by linarith)]; intro t ht
    simp [f, singleCyclePulse_of_mem w ⟨ht.1.le, ht.2⟩]
  have h3_eq : EqOn (fun _ : ℝ ↦ (0 : ℝ)) f (uIoo (t₀ + T) T_sim) := by
    rw [uIoo_of_le ht₀_hi]; intro t ht
    simp [f, singleCyclePulse_of_notMem w fun hmem ↦ ht.1.not_ge hmem.2.le]
  have hint1 : IntervalIntegrable f volume 0 t₀ :=
    (IntervalIntegrable.zero (μ := volume) (a := 0) (b := t₀)).congr_uIoo h1_eq
  have hint2_shift : IntervalIntegrable (fun t ↦ (w (t - t₀)) ^ 2) volume t₀ (t₀ + T) := by
    simpa [zero_add, add_comm T t₀] using hw.comp_sub_right t₀
  have hint2 : IntervalIntegrable f volume t₀ (t₀ + T) := hint2_shift.congr_uIoo h2_eq
  have hint3 : IntervalIntegrable f volume (t₀ + T) T_sim :=
    (IntervalIntegrable.zero (μ := volume) (a := t₀ + T) (b := T_sim)).congr_uIoo h3_eq
  have hint12 : IntervalIntegrable f volume 0 (t₀ + T) := hint1.trans hint2
  refine ⟨hint12.trans hint3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ t in (0 : ℝ)..t₀, f t) = 0 := by
    rw [← intervalIntegral.integral_congr_uIoo h1_eq]; simp
  have hi2 : (∫ t in t₀..(t₀ + T), f t) = ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
    rw [← intervalIntegral.integral_congr_uIoo h2_eq,
      intervalIntegral.integral_comp_sub_right (fun s ↦ (w s) ^ 2) t₀]; simp
  have hi3 : (∫ t in (t₀ + T)..T_sim, f t) = 0 := by
    rw [← intervalIntegral.integral_congr_uIoo h3_eq]; simp
  rw [hi1, hi2, hi3, zero_add, add_zero]

private lemma intervalIntegrable_and_integral_sum_singleCyclePulse_sq {T T_sim : ℝ} {w : ℝ → ℝ}
    (hT : 0 < T) (hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 T) :
    ∀ l : List ℝ, (∀ t₀ ∈ l, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim) →
      IntervalIntegrable (fun t ↦ (l.map (fun t₀ ↦ (singleCyclePulse T t₀ w t) ^ 2)).sum)
        volume 0 T_sim ∧
      (∫ t in (0 : ℝ)..T_sim, (l.map (fun t₀ ↦ (singleCyclePulse T t₀ w t) ^ 2)).sum) =
        (l.length : ℝ) * ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
  intro l hwin
  induction l with
  | nil => simp
  | cons t₀ rest ih =>
      obtain ⟨ht₀_int, ht₀_val⟩ := intervalIntegrable_and_integral_singleCyclePulse_sq hT hw
        (hwin t₀ List.mem_cons_self).1 (hwin t₀ List.mem_cons_self).2
      obtain ⟨hrest_int, hrest_val⟩ := ih fun s hs ↦ hwin s (List.mem_cons_of_mem t₀ hs)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨ht₀_int.add hrest_int, ?_⟩
      rw [intervalIntegral.integral_add ht₀_int hrest_int, ht₀_val, hrest_val]
      ring

/-- Exact multi-cycle horizon energy identity: for `0 < T`, any square-integrable single-cycle
waveform `w` on `[0, T]`, and any `T`-separated trigger schedule `τ` whose cycles all complete
within `[0, T_sim]`, the total horizon control energy `∫ t in 0..T_sim, u(t)^2` equals the cycle
count `τ.length` times the single-cycle pulse energy `∫ s in 0..T, w(s)^2`. -/
theorem integral_eventTriggeredSignal_sq {T T_sim : ℝ} {w : ℝ → ℝ} {τ : List ℝ}
    (hT : 0 < T) (hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 T)
    (hτ : IsSeparatedTriggerSchedule T τ) (hwin : ∀ t₀ ∈ τ, 0 ≤ t₀ ∧ t₀ + T ≤ T_sim) :
    (∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w τ t) ^ 2) =
      (τ.length : ℝ) * ∫ s in (0 : ℝ)..T, (w s) ^ 2 := by
  have hcongr : (∫ t in (0 : ℝ)..T_sim, (eventTriggeredSignal T w τ t) ^ 2) =
      ∫ t in (0 : ℝ)..T_sim, (τ.map (fun t₀ ↦ (singleCyclePulse T t₀ w t) ^ 2)).sum :=
    intervalIntegral.integral_congr fun t _ ↦ eventTriggeredSignal_sq hT hτ t
  rw [hcongr]
  exact (intervalIntegrable_and_integral_sum_singleCyclePulse_sq hT hw τ hwin).2

/-- Event-based threshold activation compatibility: every trigger time `t₀ ∈ τ` occurs when the
population mean voltage reaches or exceeds the threshold `V_th`. -/
def IsThresholdTriggered {N : ℕ} (V_th : ℝ) (V : Fin N → ℝ → ℝ) (τ : List ℝ) : Prop :=
  ∀ t₀ ∈ τ, V_th ≤ meanVoltage (fun i ↦ V i t₀)

theorem isThresholdTriggered_def {N : ℕ} (V_th : ℝ) (V : Fin N → ℝ → ℝ) (τ : List ℝ) :
    IsThresholdTriggered V_th V τ ↔ ∀ t₀ ∈ τ, V_th ≤ meanVoltage (fun i ↦ V i t₀) := Iff.rfl

@[simp]
theorem isThresholdTriggered_nil {N : ℕ} (V_th : ℝ) (V : Fin N → ℝ → ℝ) :
    IsThresholdTriggered V_th V [] := by simp [IsThresholdTriggered]

/-! ### Concrete intended-domain non-vacuity benchmarks (`N = 100`, `T = 11.85`, `T_sim = 350`) -/

/-- Intended-domain inhabitation of `IsCoupledRHHTrajectoryOn` on a `100`-neuron population over the
`[0, 350]` ms horizon with the paper's biophysical constants `rhhBaselineCurrent`, `rhhCap`, and
`rhhPopCoupling`, keeping all gating variables strictly inside `(0, 1) ⊆ [0, 1]`. -/
theorem exists_coupledRHHTrajectoryOn_hundred :
    ∃ (u : ℝ → ℝ) (V n : Fin 100 → ℝ → ℝ),
      IsCoupledRHHTrajectoryOn rhhBaselineCurrent rhhCap rhhPopCoupling u (fun _ _ ↦ 0) V n 0 350 ∧
        ∀ i : Fin 100, ∀ t ∈ Icc (0 : ℝ) 350, n i t ∈ Icc 0 1 := by
  let v₀ : ℝ := -25
  let n₀ : ℝ := rhhNInf v₀
  let u : ℝ → ℝ := fun _ ↦ -rhhFV rhhBaselineCurrent rhhCap v₀ n₀
  refine ⟨u, fun _ _ ↦ v₀, fun _ _ ↦ n₀, ?_, ?_⟩
  · rw [isCoupledRHHTrajectoryOn_const_iff (by decide : 0 < 100)]
    intro t _
    refine ⟨by simpa [u] using hasDerivWithinAt_const t (Icc (0 : ℝ) 350) v₀, ?_⟩
    have hfn : rhhFN v₀ n₀ = 0 := (rhhFN_eq_zero_iff v₀ n₀).mpr rfl
    simpa [hfn] using hasDerivWithinAt_const t (Icc (0 : ℝ) 350) n₀
  · intro _ _ _
    exact ⟨(rhhNInf_pos v₀).le, (rhhNInf_lt_one v₀).le⟩

/-- Intended-domain non-degenerate witness for `voltageVariance_eq_exp_mul_of_electrotonicCoupling`
on a `100`-neuron population with coupling strength `rhhPopCoupling` (`0.04`) on `[0, 350]` ms:
an initially desynchronized bimodal population (`-30 ± 1` mV, initial variance `1 > 0`) evolves
under pure electrotonic coupling with common input `u = 0` so that its final voltage variance at
`t = 350` ms decays strictly to `exp(-2 * rhhPopCoupling * 350) < 1`. -/
theorem exists_electrotonicCoupling_variance_decay_witness :
    ∃ (u : ℝ → ℝ) (V : Fin 100 → ℝ → ℝ),
      (∀ i : Fin 100, ∀ t ∈ Icc (0 : ℝ) 350,
        HasDerivWithinAt (V i)
          (electrotonicCoupling rhhPopCoupling (fun j ↦ V j t) i + u t) (Icc 0 350) t) ∧
      voltageVariance (fun i ↦ V i 0) = 1 ∧
      0 < voltageVariance (fun i ↦ V i 0) ∧
      voltageVariance (fun i ↦ V i 350) = Real.exp (-2 * rhhPopCoupling * 350) ∧
      voltageVariance (fun i ↦ V i 350) < 1 := by
  let s : Fin 100 → ℝ := fun i ↦ if (i : ℕ) < 50 then 1 else -1
  let u : ℝ → ℝ := fun _ ↦ 0
  let V : Fin 100 → ℝ → ℝ := fun i t ↦ (-30 : ℝ) + s i * Real.exp (-rhhPopCoupling * t)
  have hsum_s : ∑ i : Fin 100, s i = 0 := by
    have hrev : ∑ i : Fin 100, s (Fin.rev i) = ∑ i : Fin 100, s i :=
      Equiv.sum_comp Fin.revPerm s
    have hneg : ∑ i : Fin 100, s (Fin.rev i) = -∑ i : Fin 100, s i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [s, Fin.val_rev]
      split_ifs with h1 h2
      · omega
      · norm_num
      · norm_num
      · omega
    linarith
  have hmean : ∀ t : ℝ, meanVoltage (fun i ↦ V i t) = -30 := by
    intro t
    rw [meanVoltage_def]
    simp only [V, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_s, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hode : ∀ i : Fin 100, ∀ t ∈ Icc (0 : ℝ) 350,
      HasDerivWithinAt (V i)
        (electrotonicCoupling rhhPopCoupling (fun j ↦ V j t) i + u t) (Icc 0 350) t := by
    intro i t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ -rhhPopCoupling * τ) (-rhhPopCoupling) t := by
      simpa using (hasDerivAt_id t).const_mul (-rhhPopCoupling)
    have hV : HasDerivAt (V i)
        (s i * (Real.exp (-rhhPopCoupling * t) * (-rhhPopCoupling))) t := by
      simpa [V] using (hlin.exp.const_mul (s i)).const_add (-30 : ℝ)
    refine hV.hasDerivWithinAt.congr_deriv ?_
    rw [electrotonicCoupling_eq_mul_meanVoltage_sub, hmean t]
    simp only [V, u]
    ring
  have hvar0 : voltageVariance (fun i ↦ V i 0) = 1 := by
    rw [voltageVariance_def, hmean 0]
    have hsq : ∀ i : Fin 100, (V i 0 - (-30 : ℝ)) ^ 2 = 1 := by
      intro i
      simp only [V, s, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
      split_ifs <;> norm_num
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hdecay := voltageVariance_eq_exp_mul_of_electrotonicCoupling
    (by norm_num : (0 : ℝ) ≤ 350) hode 350 ⟨by norm_num, le_rfl⟩
  have hvar350 : voltageVariance (fun i ↦ V i 350) = Real.exp (-2 * rhhPopCoupling * 350) := by
    simpa [hvar0, sub_zero] using hdecay
  have hlt : Real.exp (-2 * rhhPopCoupling * 350) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [rhhPopCoupling])
  exact ⟨u, V, hode, hvar0, by linarith, hvar350, hvar350.symm ▸ hlt⟩

/-- Intended-domain population benchmark with `N = 100` neurons, threshold
`V_th = rhhThresholdVoltage` (`-30` mV), natural period `T = rhhNaturalPeriod` (`11.85` ms), and
simulation horizon `T_sim = 350` ms, exhibiting a nontrivial multi-cycle separated trigger schedule
with strictly positive horizon control energy. -/
theorem exists_eventTriggered_population_benchmark :
    ∃ (V : Fin 100 → ℝ → ℝ) (w : ℝ → ℝ) (τ : List ℝ),
      τ ≠ [] ∧
        IsSeparatedTriggerSchedule rhhNaturalPeriod τ ∧
        (∀ t₀ ∈ τ, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350) ∧
        IsThresholdTriggered rhhThresholdVoltage V τ ∧
        0 < (∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w τ t) ^ 2) ∧
        (∫ t in (0 : ℝ)..350, (eventTriggeredSignal rhhNaturalPeriod w τ t) ^ 2) =
          (τ.length : ℝ) * ∫ s in (0 : ℝ)..rhhNaturalPeriod, (w s) ^ 2 := by
  let V : Fin 100 → ℝ → ℝ := fun _ _ ↦ -25
  let w : ℝ → ℝ := fun _ ↦ 1
  let τ : List ℝ := [10, 50, 120, 200, 300]
  have hT : 0 < rhhNaturalPeriod := by norm_num [rhhNaturalPeriod]
  have hsep : IsSeparatedTriggerSchedule rhhNaturalPeriod τ := by
    repeat' refine List.IsChain.cons_cons (by norm_num [rhhNaturalPeriod]) ?_
    exact List.IsChain.singleton _
  have hwin : ∀ t₀ ∈ τ, 0 ≤ t₀ ∧ t₀ + rhhNaturalPeriod ≤ 350 := by
    intro t₀ ht₀
    simp only [τ, List.mem_cons, List.not_mem_nil, or_false] at ht₀
    rcases ht₀ with rfl | rfl | rfl | rfl | rfl <;> norm_num [rhhNaturalPeriod]
  have hth : IsThresholdTriggered rhhThresholdVoltage V τ := by
    intro t₀ _
    rw [meanVoltage_const (by decide : 0 < 100) (-25)]
    norm_num [rhhThresholdVoltage]
  have hw : IntervalIntegrable (fun s ↦ (w s) ^ 2) volume 0 rhhNaturalPeriod :=
    (continuous_const.pow 2).intervalIntegrable 0 rhhNaturalPeriod
  have henergy := integral_eventTriggeredSignal_sq hT hw hsep hwin
  refine ⟨V, w, τ, by simp [τ], hsep, hwin, hth, ?_, henergy⟩
  rw [henergy]
  simp [τ, w, rhhNaturalPeriod]

end Papers.arxiv_2509_19531
