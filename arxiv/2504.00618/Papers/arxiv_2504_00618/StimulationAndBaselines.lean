module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Steffen and Mark Cannon, "Deep Learning Model Predictive Control for Deep Brain
Stimulation in Parkinson's Disease", arXiv:2504.00618v2 (2025-09-07),
https://arxiv.org/abs/2504.00618v2. Original paper copyright (c) 2025 Sebastian Steffen and Mark
Cannon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2504.00618/README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Synthetic Stimulation Dynamics, Baseline Controllers, and Linear MPC

Lean 4 formalization of Section IV (`\label{sec:simulations}`) of Sebastian Steffen and Mark
Cannon, *Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease*
(`arXiv:2504.00618v2`), covering the synthetic beta-band stimulation response, second-order
continuous-time stimulation dynamics and exact zero-order-hold (ZOH) discretization, baseline
on-off and saturated incremental PI controllers, the augmented ARI-plus-stimulation linear MPC
formulation, two source-equation discrepancy counterexamples with repairs, and existence and
uniqueness of the constrained quadratic linear MPC optimizer.

## Main declarations

- `Dynamics.betaResponse`, `Dynamics.betaResponse_pos`, `Dynamics.betaResponse_nonneg`,
  `Dynamics.betaResponse_le_self`, `Dynamics.betaResponse_lt_self`,
  `Dynamics.antitone_betaResponse`, `Dynamics.log_betaResponse`.
- `Dynamics.stimDriftMat`, `Dynamics.stimInputVec`, `Dynamics.stimOutputRow`,
  `Dynamics.stimReadout`, `Dynamics.avgStimGain`, `Dynamics.avgTau1`, `Dynamics.avgTau2`,
  `Dynamics.dbsSamplePeriod`, `Dynamics.IsBoundedParamWalk`, `Dynamics.paramWalk_pos_of_pos`,
  `Dynamics.avgStimParams_pos_on_walk`, `Dynamics.trace_stimDriftMat_neg`,
  `Dynamics.det_stimDriftMat_pos`, `Dynamics.stim_equilibrium_iff`,
  `Dynamics.stimReadout_equilibrium`, `Dynamics.stimZohA`, `Dynamics.stimZohB`,
  `Dynamics.hasDerivAt_stimZohTrajectory`, `Dynamics.stimZohA_nonneg`, `Dynamics.stimZohB_pos`,
  `Dynamics.stimZohA_diag_mem_Ioo`.
- `Dynamics.onOffStep`, `Dynamics.onOffStep_mem_Icc`, `Dynamics.abs_onOffStep_sub_le`,
  `Dynamics.onOffRollout`, `Dynamics.onOffRollout_mem_Icc`, `Dynamics.abs_onOffRollout_sub_le`.
- `Dynamics.piRawIncrement`, `Dynamics.piSaturatedStep`, `Dynamics.piSaturatedStep_mem_Icc`,
  `Dynamics.abs_piSaturatedStep_sub_le`, `Dynamics.piSaturatedStep_eq_uPrev_of_le`.
- `Dynamics.ariPrintedIncrement`, `Dynamics.ariRepairedIncrement`, `Dynamics.ariPrinted_eq_sum_mul`,
  `Dynamics.ariPrinted_eq_repaired_fin1`, `Dynamics.ariRepairedIncrement_inj_right`,
  `Dynamics.ariPrinted_unidentifiable_counterexample`, `Dynamics.ariStateMatrix`,
  `Dynamics.ariStateMatrix_mulVec_cons`, `Dynamics.linearMpcA`, `Dynamics.linearMpcB`,
  `Dynamics.linearMpcPrintedC`, `Dynamics.linearMpcRepairedC`, `Dynamics.linearMpc_step_append`,
  `Dynamics.stimRollout`, `Dynamics.linearMpcRollout`, `Dynamics.linearMpcRollout_append`,
  `Dynamics.dotProduct_linearMpcPrintedC`, `Dynamics.dotProduct_linearMpcRepairedC`,
  `Dynamics.dotProduct_linearMpcRepairedC_log_betaResponse`,
  `Dynamics.linearMpc_printedC_sign_reversal_counterexample`, `Dynamics.controlStepIncrement`,
  `Dynamics.IsRateBoxAdmissible`, `Dynamics.rateBoxAdmissibleSet_nonempty`,
  `Dynamics.convex_rateBoxAdmissible`, `Dynamics.isClosed_rateBoxAdmissible`,
  `Dynamics.isCompact_rateBoxAdmissible`, `Dynamics.linearMpcCost`,
  `Dynamics.continuous_linearMpcCost`, `Dynamics.convexOn_linearMpcCost`,
  `Dynamics.strictConvexOn_linearMpcCost`, `Dynamics.existsUnique_linearMpc_optimal`.

## Source correspondence

- `\label{eq:beta_response}` (Eq. (10)): `betaResponse`, `log_betaResponse`.
- `\label{eqn:stim_dynamics}` (Eq. (11)) and `\label{ssec:stim_train}`: `stimDriftMat`,
  `stimInputVec`, `stimOutputRow`, `stimReadout`, `avgStimGain`, `avgTau1`, `avgTau2`,
  `dbsSamplePeriod`, `IsBoundedParamWalk`, `stimZohA`, `stimZohB`, `hasDerivAt_stimZohTrajectory`,
  `stimZohA_nonneg`, `stimZohB_pos`.
- `\label{eqn:onoff}` (Eq. (12)): `onOffStep`, `onOffRollout`.
- `\label{eqn:pid}` (Eq. (13)): `piRawIncrement`, `piSaturatedStep`.
- `\label{eq:linear_beta}` (Eq. (14)): `ariPrintedIncrement`, `ariRepairedIncrement`,
  `ariStateMatrix`.
- `\label{eqn:ss}` (Eq. (15)): `linearMpcA`, `linearMpcB`, `linearMpcPrintedC`,
  `linearMpcRepairedC`, `linearMpcRollout`.
- Linear MPC (Eq. (16)): `IsRateBoxAdmissible`, `linearMpcCost`, `existsUnique_linearMpc_optimal`.

## Formalization notes

1. `\label{eq:linear_beta}` (Eq. (14), line 319): the printed ARI sum uses constant lag
   $\Delta \xi_{\beta, k-1}$ independent of $i$, making $\theta$ unidentifiable for $n_\beta \ge 2$
   (`ariPrinted_unidentifiable_counterexample`). The indexed lag $\Delta \xi_{\beta, k-i}$
   (`ariRepairedIncrement`) is injective and matches `ariStateMatrix`.
2. `\label{eqn:ss}` (Eq. (15), lines 332–334): the printed output row
   $[0, 1, -1, \mathbf{0}_{1 \times n_\beta}]$ (`linearMpcPrintedC`) evaluates
   $\xi_{\eta, k} - \xi_{\beta, k} = -\xi_k$, causing positive stimulation $u > 0$ to increase
   rather than attenuate the output (`linearMpc_printedC_sign_reversal_counterexample`). The
   repaired row $[0, -1, 1, \mathbf{0}_{1 \times n_\beta}]$ (`linearMpcRepairedC`) restores exact
   agreement with `Real.log (betaResponse yBeta (stimReadout xη))`.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2504_00618

namespace Dynamics

/-! ### 1. Synthetic Beta-Band Stimulation Response -/

section BetaResponse

/-- Synthetic beta-band envelope response `yBeta * exp (-η)`. -/
noncomputable def betaResponse (yBeta η : ℝ) : ℝ := yBeta * Real.exp (-η)
theorem betaResponse_def (yBeta η : ℝ) : betaResponse yBeta η = yBeta * Real.exp (-η) := rfl

@[simp, grind =] theorem betaResponse_zero_right (yBeta : ℝ) : betaResponse yBeta 0 = yBeta := by
  simp [betaResponse_def]
@[simp, grind =] theorem betaResponse_zero_left (η : ℝ) : betaResponse 0 η = 0 := by
  simp [betaResponse_def]

/-- Positivity of `betaResponse` when `0 < yBeta`. -/
theorem betaResponse_pos {yBeta : ℝ} (hy : 0 < yBeta) (η : ℝ) : 0 < betaResponse yBeta η :=
  mul_pos hy (Real.exp_pos (-η))
/-- Nonnegativity of `betaResponse` when `0 ≤ yBeta`. -/
theorem betaResponse_nonneg {yBeta : ℝ} (hy : 0 ≤ yBeta) (η : ℝ) : 0 ≤ betaResponse yBeta η :=
  mul_nonneg hy (Real.exp_nonneg (-η))
/-- Attenuation upper bound: for `0 ≤ yBeta` and `0 ≤ η`, `betaResponse yBeta η ≤ yBeta`. -/
theorem betaResponse_le_self {yBeta η : ℝ} (hy : 0 ≤ yBeta) (hη : 0 ≤ η) :
    betaResponse yBeta η ≤ yBeta :=
  mul_le_of_le_one_right hy (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη))
/-- Strict attenuation: for `0 < yBeta` and `0 < η`, `betaResponse yBeta η < yBeta`. -/
theorem betaResponse_lt_self {yBeta η : ℝ} (hy : 0 < yBeta) (hη : 0 < η) :
    betaResponse yBeta η < yBeta :=
  mul_lt_of_lt_one_right hy (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
/-- Monotone attenuation: `betaResponse yBeta` is antitone for `0 ≤ yBeta`. -/
theorem antitone_betaResponse {yBeta : ℝ} (hy : 0 ≤ yBeta) : Antitone (betaResponse yBeta) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) hy
/-- Logarithmic linearizing identity for positive nominal activity `yBeta`. -/
theorem log_betaResponse {yBeta : ℝ} (hy : 0 < yBeta) (η : ℝ) :
    Real.log (betaResponse yBeta η) = Real.log yBeta - η := by
  rw [betaResponse_def, Real.log_mul hy.ne' (Real.exp_ne_zero (-η)), Real.log_exp, sub_eq_add_neg]
end BetaResponse

/-! ### 2. Second-Order Continuous-Time Stimulation Dynamics & Exact ZOH Discretization -/

section StimulationDynamics

/-- Continuous-time `2 × 2` drift matrix for the second-order stimulation response dynamics. -/
noncomputable def stimDriftMat (τ₁ τ₂ g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then -1 / τ₁ else if i.1 = 1 ∧ j.1 = 0 then g / τ₂
  else if i.1 = 1 ∧ j.1 = 1 then -1 / τ₂ else 0
theorem stimDriftMat_def (τ₁ τ₂ g : ℝ) : stimDriftMat τ₁ τ₂ g = Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then -1 / τ₁ else if i.1 = 1 ∧ j.1 = 0 then g / τ₂
    else if i.1 = 1 ∧ j.1 = 1 then -1 / τ₂ else 0 := rfl
@[simp, grind =] theorem stimDriftMat_zero_zero (τ₁ τ₂ g : ℝ) :
    stimDriftMat τ₁ τ₂ g 0 0 = -1 / τ₁ := by simp [stimDriftMat]
@[simp, grind =] theorem stimDriftMat_zero_one (τ₁ τ₂ g : ℝ) :
    stimDriftMat τ₁ τ₂ g 0 1 = 0 := by simp [stimDriftMat]
@[simp, grind =] theorem stimDriftMat_one_zero (τ₁ τ₂ g : ℝ) :
    stimDriftMat τ₁ τ₂ g 1 0 = g / τ₂ := by simp [stimDriftMat]
@[simp, grind =] theorem stimDriftMat_one_one (τ₁ τ₂ g : ℝ) :
    stimDriftMat τ₁ τ₂ g 1 1 = -1 / τ₂ := by simp [stimDriftMat]
/-- Continuous-time `2`-vector input matrix for the second-order stimulation dynamics. -/
noncomputable def stimInputVec (τ₁ g : ℝ) : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then g / τ₁ else 0
theorem stimInputVec_def (τ₁ g : ℝ) : stimInputVec τ₁ g = fun i ↦ if i.1 = 0 then g / τ₁ else 0 :=
  rfl
@[simp, grind =] theorem stimInputVec_zero (τ₁ g : ℝ) : stimInputVec τ₁ g 0 = g / τ₁ := by
  simp [stimInputVec]
@[simp, grind =] theorem stimInputVec_one (τ₁ g : ℝ) : stimInputVec τ₁ g 1 = 0 := by
  simp [stimInputVec]
/-- Output readout row `[0, 1]` extracting the stimulation attenuation coordinate. -/
def stimOutputRow : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
theorem stimOutputRow_def : stimOutputRow = fun i ↦ if i.1 = 0 then 0 else 1 := rfl
@[simp, grind =] theorem stimOutputRow_zero : stimOutputRow 0 = 0 := by simp [stimOutputRow]
@[simp, grind =] theorem stimOutputRow_one : stimOutputRow 1 = 1 := by simp [stimOutputRow]
/-- Scalar attenuation readout `dotProduct stimOutputRow x` of a stimulation state `x`. -/
def stimReadout (x : Fin 2 → ℝ) : ℝ := dotProduct stimOutputRow x
theorem stimReadout_def (x : Fin 2 → ℝ) : stimReadout x = dotProduct stimOutputRow x := rfl
@[simp, grind =] theorem stimReadout_eq (x : Fin 2 → ℝ) : stimReadout x = x 1 := by
  simp [stimReadout, dotProduct, Fin.sum_univ_two]
/-- Patient-averaged stimulation gain `62.11`. -/
noncomputable def avgStimGain : ℝ := 6211 / 100
/-- Patient-averaged fast stimulation time constant `0.05` s. -/
noncomputable def avgTau1 : ℝ := 5 / 100
/-- Patient-averaged slow stimulation time constant `0.25` s. -/
noncomputable def avgTau2 : ℝ := 25 / 100
/-- Sampling period `0.02` s (`50` Hz). -/
noncomputable def dbsSamplePeriod : ℝ := 1 / 50
/-- Positivity of `avgStimGain`. -/
theorem avgStimGain_pos : 0 < avgStimGain := by norm_num [avgStimGain]
/-- Positivity of `avgTau1`. -/
theorem avgTau1_pos : 0 < avgTau1 := by norm_num [avgTau1]
/-- Positivity of `avgTau2`. -/
theorem avgTau2_pos : 0 < avgTau2 := by norm_num [avgTau2]
/-- Positivity of `dbsSamplePeriod`. -/
theorem dbsSamplePeriod_pos : 0 < dbsSamplePeriod := by norm_num [dbsSamplePeriod]
/-- Distinctness of `avgTau1` and `avgTau2`. -/
theorem avgTau1_ne_avgTau2 : avgTau1 ≠ avgTau2 := by norm_num [avgTau1, avgTau2]

/-- Random-walk box constraint around nominal `θBar`: steps `≤ 2.5%` and total deviation `≤ 40%`. -/
def IsBoundedParamWalk (θBar : ℝ) (N : ℕ) (θ : Fin (N + 1) → ℝ) : Prop :=
  (∀ k : Fin N, |θ k.succ - θ k.castSucc| ≤ (1 / 40 : ℝ) * θBar) ∧
    (∀ k : Fin (N + 1), |θ k - θBar| ≤ (2 / 5 : ℝ) * θBar)
theorem isBoundedParamWalk_def (θBar : ℝ) (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    IsBoundedParamWalk θBar N θ = ((∀ k : Fin N, |θ k.succ - θ k.castSucc| ≤ (1 / 40 : ℝ) * θBar) ∧
      (∀ k : Fin (N + 1), |θ k - θBar| ≤ (2 / 5 : ℝ) * θBar)) := rfl
@[simp, grind =] theorem isBoundedParamWalk_iff (θBar : ℝ) (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    IsBoundedParamWalk θBar N θ ↔ (∀ k : Fin N, |θ k.succ - θ k.castSucc| ≤ (1 / 40 : ℝ) * θBar) ∧
      (∀ k : Fin (N + 1), |θ k - θBar| ≤ (2 / 5 : ℝ) * θBar) := Iff.rfl

/-- Any bounded parameter walk around `0 < θBar` stays bounded below by `(3 / 5) * θBar > 0`. -/
theorem paramWalk_pos_of_pos {θBar : ℝ} (hθ : 0 < θBar) {N : ℕ} {θ : Fin (N + 1) → ℝ}
    (hwalk : IsBoundedParamWalk θBar N θ) (k : Fin (N + 1)) :
    (3 / 5 : ℝ) * θBar ≤ θ k ∧ 0 < θ k := by
  have hlow : (3 / 5 : ℝ) * θBar ≤ θ k := by linarith [(abs_le.mp (hwalk.2 k)).1]
  exact ⟨hlow, lt_of_lt_of_le (mul_pos (by norm_num) hθ) hlow⟩
/-- All three stochastic stimulation parameters remain strictly positive along bounded walks. -/
theorem avgStimParams_pos_on_walk {N : ℕ} {τ₁ τ₂ g : Fin (N + 1) → ℝ}
    (hτ₁ : IsBoundedParamWalk avgTau1 N τ₁) (hτ₂ : IsBoundedParamWalk avgTau2 N τ₂)
    (hg : IsBoundedParamWalk avgStimGain N g) (k : Fin (N + 1)) :
    0 < τ₁ k ∧ 0 < τ₂ k ∧ 0 < g k :=
  ⟨(paramWalk_pos_of_pos avgTau1_pos hτ₁ k).2, (paramWalk_pos_of_pos avgTau2_pos hτ₂ k).2,
    (paramWalk_pos_of_pos avgStimGain_pos hg k).2⟩

/-- Non-constant bounded parameter walk witness for `avgTau1` over `1` step. -/
theorem exists_nonconst_boundedParamWalk_avgTau1 :
    ∃ θ : Fin 2 → ℝ, IsBoundedParamWalk avgTau1 1 θ ∧ θ 0 ≠ θ 1 := by
  have hpos := avgTau1_pos
  refine ⟨fun k ↦ if k.1 = 0 then avgTau1 else (41 / 40 : ℝ) * avgTau1, ⟨fun k ↦ ?_, fun k ↦ ?_⟩,
    by simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, ne_eq]; linarith⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    rw [show (41 / 40 : ℝ) * avgTau1 - avgTau1 = (1 / 40 : ℝ) * avgTau1 by ring,
      abs_of_nonneg (by positivity)]
  · fin_cases k
    · simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) hpos.le]
    · simp only [one_ne_zero, ↓reduceIte]
      rw [show (41 / 40 : ℝ) * avgTau1 - avgTau1 = (1 / 40 : ℝ) * avgTau1 by ring,
        abs_of_nonneg (by positivity)]; linarith

/-- Hurwitz trace condition: `stimDriftMat τ₁ τ₂ g` has strictly negative trace for `0 < τ₁, τ₂`. -/
theorem trace_stimDriftMat_neg {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (g : ℝ) :
    Matrix.trace (stimDriftMat τ₁ τ₂ g) < 0 := by
  rw [Matrix.trace_fin_two, stimDriftMat_zero_zero, stimDriftMat_one_one, neg_div, neg_div]
  linarith [div_pos one_pos hτ₁, div_pos one_pos hτ₂]
/-- Hurwitz determinant condition: `0 < det (stimDriftMat τ₁ τ₂ g)` for `0 < τ₁, τ₂`. -/
theorem det_stimDriftMat_pos {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (g : ℝ) :
    0 < Matrix.det (stimDriftMat τ₁ τ₂ g) := by
  rw [Matrix.det_fin_two, stimDriftMat_zero_zero, stimDriftMat_zero_one, stimDriftMat_one_zero,
    stimDriftMat_one_one]
  linarith [mul_pos (div_pos one_pos hτ₁) (div_pos one_pos hτ₂),
    show (-1 / τ₁) * (-1 / τ₂) - 0 * (g / τ₂) = (1 / τ₁) * (1 / τ₂) by ring]

/-- Unique equilibrium characterization for constant stimulation `u₀` when `0 < τ₁, τ₂`. -/
theorem stim_equilibrium_iff {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (g u₀ : ℝ)
    (x : Fin 2 → ℝ) : stimDriftMat τ₁ τ₂ g *ᵥ x + u₀ • stimInputVec τ₁ g = 0 ↔
      x = fun i ↦ if i.1 = 0 then g * u₀ else g ^ 2 * u₀ := by
  constructor
  · intro heq
    have h0 : (g * u₀ - x 0) / τ₁ = 0 := by
      have hc := congr_fun heq 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, stimDriftMat_zero_zero, stimDriftMat_zero_one, zero_mul, add_zero,
        stimInputVec_zero, Pi.zero_apply] at hc
      linarith [show (g * u₀ - x 0) / τ₁ = -1 / τ₁ * x 0 + u₀ * (g / τ₁) by ring]
    have hx0 : x 0 = g * u₀ := by linarith [(div_eq_zero_iff.mp h0).resolve_right hτ₁.ne']
    have h1 : (g * x 0 - x 1) / τ₂ = 0 := by
      have hc := congr_fun heq 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, stimDriftMat_one_zero, stimDriftMat_one_one, stimInputVec_one, mul_zero,
        add_zero, Pi.zero_apply] at hc
      linarith [show (g * x 0 - x 1) / τ₂ = g / τ₂ * x 0 + -1 / τ₂ * x 1 by ring]
    have hx1 : x 1 = g ^ 2 * u₀ := by
      have := (div_eq_zero_iff.mp h1).resolve_right hτ₂.ne'
      rw [hx0] at this; linarith [show g * (g * u₀) = g ^ 2 * u₀ by ring]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · intro hx; subst hx; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Steady-state DC gain at equilibrium: `stimReadout x = g ^ 2 * u₀`. -/
theorem stimReadout_equilibrium {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {g u₀ : ℝ}
    {x : Fin 2 → ℝ} (hx : stimDriftMat τ₁ τ₂ g *ᵥ x + u₀ • stimInputVec τ₁ g = 0) :
    stimReadout x = g ^ 2 * u₀ := by
  rw [(stim_equilibrium_iff hτ₁ hτ₂ g u₀ x).mp hx, stimReadout_eq]; simp

/-- Exact ZOH state-transition matrix `exp (t * stimDriftMat τ₁ τ₂ g)` for both distinct and
repeated poles. -/
noncomputable def stimZohA (τ₁ τ₂ g t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then Real.exp (-t / τ₁)
  else if i.1 = 1 ∧ j.1 = 1 then Real.exp (-t / τ₂)
  else if i.1 = 1 ∧ j.1 = 0 then
    if τ₁ = τ₂ then (g * t / τ₁) * Real.exp (-t / τ₁)
    else (g * τ₁ / (τ₁ - τ₂)) * (Real.exp (-t / τ₁) - Real.exp (-t / τ₂))
  else 0
@[simp, grind =] theorem stimZohA_zero_zero (τ₁ τ₂ g t : ℝ) :
    stimZohA τ₁ τ₂ g t 0 0 = Real.exp (-t / τ₁) := by simp [stimZohA]
@[simp, grind =] theorem stimZohA_zero_one (τ₁ τ₂ g t : ℝ) :
    stimZohA τ₁ τ₂ g t 0 1 = 0 := by simp [stimZohA]
@[simp, grind =] theorem stimZohA_one_one (τ₁ τ₂ g t : ℝ) :
    stimZohA τ₁ τ₂ g t 1 1 = Real.exp (-t / τ₂) := by simp [stimZohA]
@[simp, grind =] theorem stimZohA_one_zero (τ₁ τ₂ g t : ℝ) : stimZohA τ₁ τ₂ g t 1 0 =
    if τ₁ = τ₂ then (g * t / τ₁) * Real.exp (-t / τ₁)
    else (g * τ₁ / (τ₁ - τ₂)) * (Real.exp (-t / τ₁) - Real.exp (-t / τ₂)) := by simp [stimZohA]
/-- Exact ZOH input vector `∫₀ᵗ exp (s * A_c) B_c ds` for both distinct and repeated poles. -/
noncomputable def stimZohB (τ₁ τ₂ g t : ℝ) : Fin 2 → ℝ := fun i ↦
  if i.1 = 0 then g * (1 - Real.exp (-t / τ₁))
  else if τ₁ = τ₂ then g ^ 2 * (1 - Real.exp (-t / τ₁) * (1 + t / τ₁))
  else g ^ 2 * (1 - (τ₁ * Real.exp (-t / τ₁) - τ₂ * Real.exp (-t / τ₂)) / (τ₁ - τ₂))
@[simp, grind =] theorem stimZohB_zero_apply (τ₁ τ₂ g t : ℝ) :
    stimZohB τ₁ τ₂ g t 0 = g * (1 - Real.exp (-t / τ₁)) := by simp [stimZohB]
@[simp, grind =] theorem stimZohB_one_apply (τ₁ τ₂ g t : ℝ) : stimZohB τ₁ τ₂ g t 1 =
    if τ₁ = τ₂ then g ^ 2 * (1 - Real.exp (-t / τ₁) * (1 + t / τ₁))
    else g ^ 2 * (1 - (τ₁ * Real.exp (-t / τ₁) - τ₂ * Real.exp (-t / τ₂)) / (τ₁ - τ₂)) := by
  simp [stimZohB]
@[simp, grind =] theorem stimZohA_zero (τ₁ τ₂ g : ℝ) : stimZohA τ₁ τ₂ g 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem stimZohB_zero (τ₁ τ₂ g : ℝ) : stimZohB τ₁ τ₂ g 0 = 0 := by
  ext i; fin_cases i
  · simp
  · by_cases h : τ₁ = τ₂ <;> [simp [h]; simp [h, div_self (sub_ne_zero.mpr h)]]

private lemma hasDerivAt_neg_div_exp (τ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s / τ)) ((-1 / τ) * Real.exp (-t / τ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t :=
    (((hasDerivAt_id t).const_mul (-1 / τ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [id_eq]; ring)).congr_deriv (by simp)
  exact hlin.exp.congr_deriv (mul_comm _ _)

/-- Exact ODE verification for the ZOH trajectory: for `0 < τ₁` and `0 < τ₂`, any `g u₀ : ℝ`,
initial state `x₀`, time `t`, and coordinate `i`, the ZOH curve satisfies the stimulation ODE. -/
theorem hasDerivAt_stimZohTrajectory {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (g u₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ (stimZohA τ₁ τ₂ g s *ᵥ x₀ + u₀ • stimZohB τ₁ τ₂ g s) i)
      ((stimDriftMat τ₁ τ₂ g *ᵥ (stimZohA τ₁ τ₂ g t *ᵥ x₀ + u₀ • stimZohB τ₁ τ₂ g t) +
        u₀ • stimInputVec τ₁ g) i) t := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have hd := ((hasDerivAt_neg_div_exp τ₁ t).const_mul (x₀ 0 - u₀ * g)).add_const (u₀ * g)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, stimZohA_zero_zero, stimZohA_zero_one, zero_mul, add_zero,
        stimZohB_zero_apply]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, stimDriftMat_zero_zero, stimDriftMat_zero_one, zero_mul, add_zero,
        stimZohA_zero_zero, stimZohA_zero_one, stimZohB_zero_apply, stimInputVec_zero]; ring
  · by_cases hτ : τ₁ = τ₂
    · subst hτ
      have hd₁ := hasDerivAt_neg_div_exp τ₁ t
      have hd_lin : HasDerivAt (fun s ↦ g * s / τ₁) (g / τ₁) t :=
        ((hasDerivAt_id t).const_mul (g / τ₁)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp; ring) |>.congr_deriv (by simp)
      have hd_one : HasDerivAt (fun s ↦ 1 + s / τ₁) (1 / τ₁) t :=
        (((hasDerivAt_id t).const_mul (1 / τ₁)).const_add 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp; ring) |>.congr_deriv (by simp)
      have hd_sum := (((hd_lin.mul hd₁).mul_const (x₀ 0)).add (hd₁.mul_const (x₀ 1))).add
        ((((hd₁.mul hd_one).const_sub 1).const_mul (g ^ 2)).const_mul u₀)
      refine (hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, stimZohA_one_zero, stimZohA_one_one, stimZohB_one_apply,
          ↓reduceIte]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, stimDriftMat_one_zero, stimDriftMat_one_one, stimZohA_zero_zero,
          stimZohA_zero_one, zero_mul, add_zero, stimZohB_zero_apply, stimZohA_one_zero,
          stimZohA_one_one, stimZohB_one_apply, stimInputVec_one, mul_zero, ↓reduceIte]
        field_simp [hτ₁.ne']; ring
    · have hd₁ := hasDerivAt_neg_div_exp τ₁ t
      have hd₂ := hasDerivAt_neg_div_exp τ₂ t
      have hd_sum :=
        ((((hd₁.sub hd₂).const_mul (g * τ₁ / (τ₁ - τ₂))).mul_const (x₀ 0)).add
          (hd₂.mul_const (x₀ 1))).add
          ((((((hd₁.const_mul τ₁).sub (hd₂.const_mul τ₂)).div_const (τ₁ - τ₂)).const_sub 1
            ).const_mul (g ^ 2)).const_mul u₀)
      refine (hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, stimZohA_one_zero, hτ, ↓reduceIte, stimZohA_one_one,
          stimZohB_one_apply]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, stimDriftMat_one_zero, stimDriftMat_one_one, stimZohA_zero_zero,
          stimZohA_zero_one, zero_mul, add_zero, stimZohB_zero_apply, stimZohA_one_zero, hτ,
          ↓reduceIte, stimZohA_one_one, stimZohB_one_apply, stimInputVec_one, mul_zero]
        field_simp [sub_ne_zero.mpr hτ, hτ₁.ne', hτ₂.ne']; ring

/-- Nonnegativity of every entry of `stimZohA` for `0 < τ₁, τ₂`, `0 ≤ g`, and `0 ≤ Ts`. -/
theorem stimZohA_nonneg {τ₁ τ₂ g Ts : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hg : 0 ≤ g)
    (hTs : 0 ≤ Ts) (i j : Fin 2) : 0 ≤ stimZohA τ₁ τ₂ g Ts i j := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [Real.exp_nonneg]
  · simp
  · rw [stimZohA_one_zero]; split_ifs with hτ
    · positivity
    · rcases lt_or_gt_of_ne hτ with h12 | h21
      · have hexp : Real.exp (-Ts / τ₁) ≤ Real.exp (-Ts / τ₂) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hTs hτ₁ h12.le
        rw [show (g * τ₁ / (τ₁ - τ₂)) * (Real.exp (-Ts / τ₁) - Real.exp (-Ts / τ₂)) =
            (g * τ₁) * ((Real.exp (-Ts / τ₁) - Real.exp (-Ts / τ₂)) / (τ₁ - τ₂)) by ring]
        exact mul_nonneg (mul_nonneg hg hτ₁.le)
          (div_nonneg_of_nonpos (sub_nonpos.mpr hexp) (sub_nonpos.mpr h12.le))
      · have hexp : Real.exp (-Ts / τ₂) ≤ Real.exp (-Ts / τ₁) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hTs hτ₂ h21.le
        exact mul_nonneg (div_nonneg (mul_nonneg hg hτ₁.le) (sub_nonneg.mpr h21.le))
          (sub_nonneg.mpr hexp)
  · simp [Real.exp_nonneg]

/-- Strict positivity of both coordinates of `stimZohB` for `0 < τ₁, τ₂, g, Ts`, proved via
`hasDerivAt_stimZohTrajectory` and monotonicity on `[0, Ts]`. -/
theorem stimZohB_pos {τ₁ τ₂ g Ts : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hg : 0 < g) (hTs : 0 < Ts) :
    0 < stimZohB τ₁ τ₂ g Ts 0 ∧ 0 < stimZohB τ₁ τ₂ g Ts 1 := by
  refine ⟨by rw [stimZohB_zero_apply]; exact mul_pos hg (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTs) hτ₁))), ?_⟩
  let φ : ℝ → ℝ := fun s ↦ stimZohB τ₁ τ₂ g s 1
  have hderiv : ∀ s, HasDerivAt φ
      ((stimDriftMat τ₁ τ₂ g *ᵥ stimZohB τ₁ τ₂ g s + (1 : ℝ) • stimInputVec τ₁ g) 1) s :=
    fun s ↦ by simpa [φ] using hasDerivAt_stimZohTrajectory hτ₁ hτ₂ g 1 0 s 1
  have hcont : ContinuousOn φ (Set.Icc 0 Ts) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
  have hmono : StrictMonoOn φ (Set.Icc 0 Ts) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 Ts) hcont
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs; have hs_pos : 0 < s := hs.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, stimDriftMat_one_zero, stimDriftMat_one_one, stimZohB_zero_apply,
      stimZohB_one_apply, stimInputVec_one, mul_zero, add_zero]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      have halg : (g / τ₁) * (g * (1 - Real.exp (-s / τ₁))) +
          (-1 / τ₁) * (g ^ 2 * (1 - Real.exp (-s / τ₁) * (1 + s / τ₁))) =
          (g ^ 2 * s / τ₁ ^ 2) * Real.exp (-s / τ₁) := by field_simp [hτ₁.ne']; ring
      simp only [↓reduceIte]; rw [halg]; positivity
    · have halg : (g / τ₂) * (g * (1 - Real.exp (-s / τ₁))) + (-1 / τ₂) *
          (g ^ 2 * (1 - (τ₁ * Real.exp (-s / τ₁) - τ₂ * Real.exp (-s / τ₂)) / (τ₁ - τ₂))) =
          g ^ 2 * ((Real.exp (-s / τ₁) - Real.exp (-s / τ₂)) / (τ₁ - τ₂)) := by
        field_simp [sub_ne_zero.mpr hτ, hτ₁.ne', hτ₂.ne']; ring
      simp only [hτ, ↓reduceIte]; rw [halg]
      refine mul_pos (sq_pos_of_pos hg) ?_
      rcases lt_or_gt_of_ne hτ with h12 | h21
      · have hexp : Real.exp (-s / τ₁) < Real.exp (-s / τ₂) := by
          rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
          exact div_lt_div_of_pos_left hs_pos hτ₁ h12
        exact div_pos_of_neg_of_neg (sub_neg.mpr hexp) (sub_neg.mpr h12)
      · have hexp : Real.exp (-s / τ₂) < Real.exp (-s / τ₁) := by
          rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
          exact div_lt_div_of_pos_left hs_pos hτ₂ h21
        exact div_pos (sub_pos.mpr hexp) (sub_pos.mpr h21)
  have hlt := hmono (Set.left_mem_Icc.mpr hTs.le) (Set.right_mem_Icc.mpr hTs.le) hTs
  have hφ0 : φ 0 = 0 := congr_fun (stimZohB_zero τ₁ τ₂ g) 1
  rwa [hφ0] at hlt

/-- Schur contraction of the diagonal eigenvalues of `stimZohA` into `(0, 1)`. -/
theorem stimZohA_diag_mem_Ioo {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (g : ℝ) {Ts : ℝ}
    (hTs : 0 < Ts) :
    stimZohA τ₁ τ₂ g Ts 0 0 ∈ Set.Ioo 0 1 ∧ stimZohA τ₁ τ₂ g Ts 1 1 ∈ Set.Ioo 0 1 :=
  ⟨⟨by simp [Real.exp_pos], by
      rw [stimZohA_zero_zero, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTs) hτ₁⟩,
    ⟨by simp [Real.exp_pos], by
      rw [stimZohA_one_one, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTs) hτ₂⟩⟩
end StimulationDynamics

/-! ### 3. On-Off Threshold Switching Controller -/
section OnOffController

/-- Single-step update of the thresholded on-off switching controller. -/
noncomputable def onOffStep (β₀ uMax duMax uPrev yk : ℝ) : ℝ :=
  if β₀ < yk then min (uPrev + duMax) uMax else max (uPrev - duMax) 0
theorem onOffStep_def (β₀ uMax duMax uPrev yk : ℝ) : onOffStep β₀ uMax duMax uPrev yk =
    if β₀ < yk then min (uPrev + duMax) uMax else max (uPrev - duMax) 0 := rfl
/-- Evaluation of `onOffStep` when `β₀ < yk`. -/
theorem onOffStep_of_gt {β₀ uMax duMax uPrev yk : ℝ} (hy : β₀ < yk) :
    onOffStep β₀ uMax duMax uPrev yk = min (uPrev + duMax) uMax := by simp [onOffStep_def, hy]
/-- Evaluation of `onOffStep` when `yk ≤ β₀`. -/
theorem onOffStep_of_le {β₀ uMax duMax uPrev yk : ℝ} (hy : yk ≤ β₀) :
    onOffStep β₀ uMax duMax uPrev yk = max (uPrev - duMax) 0 := by
  simp [onOffStep_def, not_lt.mpr hy]
/-- Box invariance of `onOffStep` in `[0, uMax]`. -/
theorem onOffStep_mem_Icc (β₀ : ℝ) {uMax duMax uPrev : ℝ} (hdu : 0 ≤ duMax)
    (hu : uPrev ∈ Set.Icc 0 uMax) (yk : ℝ) : onOffStep β₀ uMax duMax uPrev yk ∈ Set.Icc 0 uMax := by
  have huMax : 0 ≤ uMax := hu.1.trans hu.2
  by_cases hy : β₀ < yk
  · rw [onOffStep_of_gt hy]; exact ⟨le_min (add_nonneg hu.1 hdu) huMax, min_le_right _ _⟩
  · rw [onOffStep_of_le (le_of_not_gt hy)]
    exact ⟨le_max_right _ _, max_le ((sub_le_self uPrev hdu).trans hu.2) huMax⟩
/-- Slew-rate invariance of `onOffStep` within `[-duMax, duMax]`. -/
theorem abs_onOffStep_sub_le (β₀ : ℝ) {uMax duMax uPrev : ℝ} (hdu : 0 ≤ duMax)
    (hu : uPrev ∈ Set.Icc 0 uMax) (yk : ℝ) :
    |onOffStep β₀ uMax duMax uPrev yk - uPrev| ≤ duMax := by
  by_cases hy : β₀ < yk
  · rw [onOffStep_of_gt hy, abs_le]
    have h1 := le_min (show uPrev - duMax ≤ uPrev + duMax by linarith)
      (show uPrev - duMax ≤ uMax by linarith [hu.2])
    exact ⟨by linarith, by linarith [min_le_left (uPrev + duMax) uMax]⟩
  · rw [onOffStep_of_le (le_of_not_gt hy), abs_le]
    have h2 := max_le (show uPrev - duMax ≤ uPrev + duMax by linarith)
      (show (0 : ℝ) ≤ uPrev + duMax by linarith [hu.1])
    exact ⟨by linarith [le_max_left (uPrev - duMax) 0], by linarith⟩
/-- Multi-step closed-loop rollout of the on-off switching controller starting from `uInit`. -/
noncomputable def onOffRollout (β₀ uMax duMax uInit : ℝ) (ySeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => uInit
  | k + 1 => onOffStep β₀ uMax duMax (onOffRollout β₀ uMax duMax uInit ySeq k) (ySeq k)
@[simp, grind =] theorem onOffRollout_zero (β₀ uMax duMax uInit : ℝ) (ySeq : ℕ → ℝ) :
    onOffRollout β₀ uMax duMax uInit ySeq 0 = uInit := rfl
@[simp, grind =] theorem onOffRollout_succ (β₀ uMax duMax uInit : ℝ) (ySeq : ℕ → ℝ) (k : ℕ) :
    onOffRollout β₀ uMax duMax uInit ySeq (k + 1) =
      onOffStep β₀ uMax duMax (onOffRollout β₀ uMax duMax uInit ySeq k) (ySeq k) := rfl
/-- Box invariance along `onOffRollout`. -/
theorem onOffRollout_mem_Icc (β₀ : ℝ) {uMax duMax uInit : ℝ} (hdu : 0 ≤ duMax)
    (huInit : uInit ∈ Set.Icc 0 uMax) (ySeq : ℕ → ℝ) (k : ℕ) :
    onOffRollout β₀ uMax duMax uInit ySeq k ∈ Set.Icc 0 uMax := by
  induction k with
  | zero => exact huInit
  | succ k ih => exact onOffStep_mem_Icc β₀ hdu ih (ySeq k)
/-- Slew-rate bound between consecutive controls along `onOffRollout`. -/
theorem abs_onOffRollout_sub_le (β₀ : ℝ) {uMax duMax uInit : ℝ} (hdu : 0 ≤ duMax)
    (huInit : uInit ∈ Set.Icc 0 uMax) (ySeq : ℕ → ℝ) (k : ℕ) :
    |onOffRollout β₀ uMax duMax uInit ySeq (k + 1) -
        onOffRollout β₀ uMax duMax uInit ySeq k| ≤ duMax :=
  abs_onOffStep_sub_le β₀ hdu (onOffRollout_mem_Icc β₀ hdu huInit ySeq k) (ySeq k)
end OnOffController

/-! ### 4. Saturated Incremental PI Controller -/
section PIController

/-- Raw incremental proportional-integral control update `Kp * (ek - ePrev) + Ki * Ts * ek`. -/
def piRawIncrement (Kp Ki Ts ePrev ek : ℝ) : ℝ := Kp * (ek - ePrev) + Ki * Ts * ek
theorem piRawIncrement_def (Kp Ki Ts ePrev ek : ℝ) :
    piRawIncrement Kp Ki Ts ePrev ek = Kp * (ek - ePrev) + Ki * Ts * ek := rfl
@[simp, grind =] theorem piRawIncrement_zero (Kp Ki Ts : ℝ) : piRawIncrement Kp Ki Ts 0 0 = 0 := by
  simp [piRawIncrement_def]
/-- Saturated incremental PI update using hinge tracking errors `Real.relu (y - β₀)`. -/
noncomputable def piSaturatedStep (β₀ Kp Ki Ts uMax duMax uPrev yPrev yk : ℝ) : ℝ :=
  max 0 (min uMax (uPrev + max (-duMax)
    (min duMax (piRawIncrement Kp Ki Ts (Real.relu (yPrev - β₀)) (Real.relu (yk - β₀))))))
theorem piSaturatedStep_def (β₀ Kp Ki Ts uMax duMax uPrev yPrev yk : ℝ) :
    piSaturatedStep β₀ Kp Ki Ts uMax duMax uPrev yPrev yk = max 0 (min uMax (uPrev + max (-duMax)
      (min duMax (piRawIncrement Kp Ki Ts (Real.relu (yPrev - β₀)) (Real.relu (yk - β₀)))))) := rfl
/-- Box invariance of `piSaturatedStep` in `[0, uMax]` for any `0 ≤ uMax`. -/
theorem piSaturatedStep_mem_Icc (β₀ Kp Ki Ts : ℝ) {uMax : ℝ} (huMax : 0 ≤ uMax)
    (duMax uPrev yPrev yk : ℝ) :
    piSaturatedStep β₀ Kp Ki Ts uMax duMax uPrev yPrev yk ∈ Set.Icc 0 uMax := by
  rw [piSaturatedStep_def]; exact ⟨le_max_left _ _, max_le huMax (min_le_left _ _)⟩
/-- Slew-rate invariance of `piSaturatedStep` when `0 ≤ duMax` and `uPrev ∈ [0, uMax]`. -/
theorem abs_piSaturatedStep_sub_le (β₀ Kp Ki Ts : ℝ) {uMax duMax uPrev : ℝ} (hdu : 0 ≤ duMax)
    (hu : uPrev ∈ Set.Icc 0 uMax) (yPrev yk : ℝ) :
    |piSaturatedStep β₀ Kp Ki Ts uMax duMax uPrev yPrev yk - uPrev| ≤ duMax := by
  rw [piSaturatedStep_def, abs_le]
  set δ : ℝ := max (-duMax)
    (min duMax (piRawIncrement Kp Ki Ts (Real.relu (yPrev - β₀)) (Real.relu (yk - β₀))))
  have hδ_low : -duMax ≤ δ := le_max_left _ _
  have hδ_high : δ ≤ duMax := max_le (by linarith) (min_le_left _ _)
  have hmin : uPrev - duMax ≤ min uMax (uPrev + δ) := le_min (by linarith [hu.2]) (by linarith)
  have hmax : max 0 (min uMax (uPrev + δ)) ≤ uPrev + duMax :=
    max_le (by linarith [hu.1]) ((min_le_right uMax (uPrev + δ)).trans (by linarith))
  exact ⟨by linarith [le_max_right (0 : ℝ) (min uMax (uPrev + δ))], by linarith⟩
/-- Deadband preservation: when `yPrev ≤ β₀` and `yk ≤ β₀`, `piSaturatedStep` holds `uPrev`. -/
theorem piSaturatedStep_eq_uPrev_of_le (β₀ Kp Ki Ts : ℝ) {uMax duMax uPrev yPrev yk : ℝ}
    (hdu : 0 ≤ duMax) (hu : uPrev ∈ Set.Icc 0 uMax) (hyPrev : yPrev ≤ β₀) (hyk : yk ≤ β₀) :
    piSaturatedStep β₀ Kp Ki Ts uMax duMax uPrev yPrev yk = uPrev := by
  rw [piSaturatedStep_def, Real.relu_of_nonpos (sub_nonpos.mpr hyPrev),
    Real.relu_of_nonpos (sub_nonpos.mpr hyk), piRawIncrement_zero, min_eq_right hdu,
    max_eq_right (neg_nonpos.mpr hdu), add_zero, min_eq_right hu.2, max_eq_right hu.1]
end PIController

/-! ### 5. Augmented Linear MPC Model, Errata Witnesses, and Optimal Control -/
section LinearMPC

/-- Printed ARI nominal beta increment using the constant lag `dξPrev`. -/
def ariPrintedIncrement {nβ : ℕ} (θ : Fin nβ → ℝ) (dξPrev : ℝ) : ℝ := ∑ i : Fin nβ, θ i * dξPrev
theorem ariPrintedIncrement_def {nβ : ℕ} (θ : Fin nβ → ℝ) (dξPrev : ℝ) :
    ariPrintedIncrement θ dξPrev = ∑ i : Fin nβ, θ i * dξPrev := rfl
/-- Repaired ARI nominal beta increment using indexed lag history `dξHist i`. -/
def ariRepairedIncrement {nβ : ℕ} (θ dξHist : Fin nβ → ℝ) : ℝ := ∑ i : Fin nβ, θ i * dξHist i
theorem ariRepairedIncrement_def {nβ : ℕ} (θ dξHist : Fin nβ → ℝ) :
    ariRepairedIncrement θ dξHist = ∑ i : Fin nβ, θ i * dξHist i := rfl
/-- Collapse of the printed ARI increment to `(∑ i, θ i) * dξPrev`. -/
theorem ariPrinted_eq_sum_mul {nβ : ℕ} (θ : Fin nβ → ℝ) (dξPrev : ℝ) :
    ariPrintedIncrement θ dξPrev = (∑ i : Fin nβ, θ i) * dξPrev := by
  rw [ariPrintedIncrement_def, Finset.sum_mul]
/-- Agreement of the printed and repaired ARI increments when `nβ = 1`. -/
theorem ariPrinted_eq_repaired_fin1 (θ dξHist : Fin 1 → ℝ) :
    ariPrintedIncrement θ (dξHist 0) = ariRepairedIncrement θ dξHist := by
  simp [ariPrintedIncrement_def, ariRepairedIncrement_def]
/-- Identifiability of `ariRepairedIncrement`: `θ ↦ ariRepairedIncrement θ` is injective. -/
theorem ariRepairedIncrement_inj_right {nβ : ℕ} {θ₁ θ₂ : Fin nβ → ℝ}
    (h : ∀ dξHist : Fin nβ → ℝ, ariRepairedIncrement θ₁ dξHist = ariRepairedIncrement θ₂ dξHist) :
    θ₁ = θ₂ := by
  classical
  ext j; simpa [ariRepairedIncrement_def, Pi.single_apply] using h (Pi.single j 1)

/-- Printed-ARI non-identifiability counterexample: for every `2 ≤ nβ`, distinct `θ₁ ≠ θ₂` give
identical `ariPrintedIncrement` for all `dξPrev : ℝ`, whereas `ariRepairedIncrement` separates
them. -/
theorem ariPrinted_unidentifiable_counterexample {nβ : ℕ} (hn : 2 ≤ nβ) :
    ∃ θ₁ θ₂ : Fin nβ → ℝ, θ₁ ≠ θ₂ ∧
      (∀ dξPrev : ℝ, ariPrintedIncrement θ₁ dξPrev = ariPrintedIncrement θ₂ dξPrev) ∧
      (∃ dξHist : Fin nβ → ℝ, ariRepairedIncrement θ₁ dξHist ≠ ariRepairedIncrement θ₂ dξHist) := by
  let i₀ : Fin nβ := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let i₁ : Fin nβ := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  let θ₁ : Fin nβ → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let θ₂ : Fin nβ → ℝ := fun i ↦ if i = i₁ then 1 else 0
  have hi : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Fin.val h; simp [i₀, i₁] at this
  refine ⟨θ₁, θ₂, fun h_eq ↦ ?_, fun dξPrev ↦ ?_, ⟨θ₁, ?_⟩⟩
  · have h0 := congr_fun h_eq i₀; simp [θ₁, θ₂, hi] at h0
  · rw [ariPrinted_eq_sum_mul, ariPrinted_eq_sum_mul]; simp [θ₁, θ₂]
  · simp [ariRepairedIncrement_def, θ₁, θ₂, hi]

/-- Concrete `nβ = 2` non-identifiability witness for the printed ARI model. -/
theorem ariPrinted_unidentifiable_fin2 :
    ∃ θ₁ θ₂ : Fin 2 → ℝ, θ₁ ≠ θ₂ ∧
      (∀ dξPrev : ℝ, ariPrintedIncrement θ₁ dξPrev = ariPrintedIncrement θ₂ dξPrev) ∧
      (∃ dξHist : Fin 2 → ℝ, ariRepairedIncrement θ₁ dξHist ≠ ariRepairedIncrement θ₂ dξHist) :=
  ariPrinted_unidentifiable_counterexample (le_refl 2)

/-- Companion `(nβ + 1) × (nβ + 1)` transition matrix `A_β(θ)` on state `Fin.cons ξk dξHist`. -/
def ariStateMatrix {nβ : ℕ} (θ : Fin nβ → ℝ) : Matrix (Fin (nβ + 1)) (Fin (nβ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then Fin.cases 1 θ j else if i.1 = 1 then Fin.cases 0 θ j
    else if j.1 + 1 = i.1 then 1 else 0

/-- Action of `ariStateMatrix θ` on `Fin.cons ξk dξHist`: updates `ξk` by
`ariRepairedIncrement θ dξHist`, places it in lag slot `0`, and shifts older lags rightward. -/
theorem ariStateMatrix_mulVec_cons {nβ : ℕ} (θ : Fin nβ → ℝ) (ξk : ℝ) (dξHist : Fin nβ → ℝ) :
    ariStateMatrix θ *ᵥ Fin.cons ξk dξHist =
      Fin.cons (ξk + ariRepairedIncrement θ dξHist)
        (fun r : Fin nβ ↦ if r.1 = 0 then ariRepairedIncrement θ dξHist
          else dξHist ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) := by
  ext i; refine Fin.cases ?_ ?_ i
  · simp [Matrix.mulVec, dotProduct, ariStateMatrix, Fin.sum_univ_succ, ariRepairedIncrement_def]
  · intro r; simp only [Fin.cons_succ]
    by_cases hr : r.1 = 0
    · simp [hr, Matrix.mulVec, dotProduct, ariStateMatrix, Fin.sum_univ_succ,
        ariRepairedIncrement_def]
    · have hr1 : r.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hr2 : r.1 + 1 ≠ 1 := by omega
      simp only [hr, ↓reduceIte, Matrix.mulVec, dotProduct, ariStateMatrix, Matrix.of_apply,
        Fin.val_succ, hr1, hr2]
      let target : Fin (nβ + 1) := ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      let stateVec : Fin (nβ + 1) → ℝ := Fin.cons ξk dξHist
      have hsum : (∑ j : Fin (nβ + 1), (if j.1 + 1 = r.1 + 1 then (1 : ℝ) else 0) * stateVec j) =
          stateVec target := by
        rw [Finset.sum_eq_single target]
        · simp only [show target.1 + 1 = r.1 + 1 from rfl, ↓reduceIte, one_mul]
        · intro j _ hj
          simp only [show j.1 + 1 ≠ r.1 + 1 from fun heq ↦ hj (Fin.ext (Nat.add_right_cancel heq)),
            ↓reduceIte, zero_mul]
        · exact fun hmem ↦ absurd (Finset.mem_univ target) hmem
      have htarget :
          target = (⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ : Fin nβ).succ := by
        ext; simp [target]; omega
      simpa only [stateVec, htarget, Fin.cons_succ] using hsum

/-- Block-diagonal augmented linear MPC state matrix combining `Aη` and `ariStateMatrix θ`. -/
def linearMpcA {nβ : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin nβ → ℝ) :
    Matrix (Fin (2 + (nβ + 1))) (Fin (2 + (nβ + 1))) ℝ :=
  Matrix.of <|
    Fin.addCases (fun i ↦ Fin.append (Aη i) 0) (fun i ↦ Fin.append 0 (ariStateMatrix θ i))

/-- Augmented linear MPC input vector appending zeros to `Bη`. -/
def linearMpcB (nβ : ℕ) (Bη : Fin 2 → ℝ) : Fin (2 + (nβ + 1)) → ℝ := Fin.append Bη 0
/-- Printed augmented linear MPC output row `[0, 1, -1, 0, ...]`. -/
def linearMpcPrintedC (nβ : ℕ) : Fin (2 + (nβ + 1)) → ℝ :=
  Fin.append stimOutputRow (Fin.cons (-1) 0)
/-- Repaired augmented linear MPC output row `[0, -1, 1, 0, ...]` yielding `ξ_β - ξ_η`. -/
def linearMpcRepairedC (nβ : ℕ) : Fin (2 + (nβ + 1)) → ℝ :=
  Fin.append (-stimOutputRow) (Fin.cons 1 0)

/-- Single-step decoupling of the augmented state-space transition on `Fin.append xη xβ`. -/
theorem linearMpc_step_append {nβ : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (xη : Fin 2 → ℝ) (xβ : Fin (nβ + 1) → ℝ) (u : ℝ) :
    linearMpcA Aη θ *ᵥ Fin.append xη xβ + u • linearMpcB nβ Bη =
      Fin.append (Aη *ᵥ xη + u • Bη) (ariStateMatrix θ *ᵥ xβ) := by
  ext i; refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, linearMpcA, linearMpcB, Fin.sum_univ_add]

/-- Discrete-time trajectory of the `2`-dimensional stimulation subsystem over `N` steps. -/
def stimRollout {N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ) (xη : Fin 2 → ℝ)
    (uSeq : Fin N → ℝ) (k : Fin (N + 1)) : Fin 2 → ℝ :=
  Fin.induction (motive := fun _ ↦ Fin 2 → ℝ) xη (fun i prev ↦ Aη *ᵥ prev + uSeq i • Bη) k
@[simp, grind =] theorem stimRollout_zero {N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (xη : Fin 2 → ℝ) (uSeq : Fin N → ℝ) : stimRollout Aη Bη xη uSeq 0 = xη := Fin.induction_zero _ _
@[simp, grind =] theorem stimRollout_succ {N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (xη : Fin 2 → ℝ) (uSeq : Fin N → ℝ) (k : Fin N) : stimRollout Aη Bη xη uSeq k.succ =
      Aη *ᵥ stimRollout Aη Bη xη uSeq k.castSucc + uSeq k • Bη := Fin.induction_succ _ _ k

/-- Discrete-time rollout of the augmented linear MPC state-space model over `N` steps. -/
def linearMpcRollout {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (uSeq : Fin N → ℝ)
    (k : Fin (N + 1)) : Fin (2 + (nβ + 1)) → ℝ :=
  Fin.induction (motive := fun _ ↦ Fin (2 + (nβ + 1)) → ℝ) x₀
    (fun i prev ↦ linearMpcA Aη θ *ᵥ prev + uSeq i • linearMpcB nβ Bη) k
@[simp, grind =] theorem linearMpcRollout_zero {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ)
    (Bη : Fin 2 → ℝ) (θ : Fin nβ → ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (uSeq : Fin N → ℝ) :
    linearMpcRollout Aη Bη θ x₀ uSeq 0 = x₀ := Fin.induction_zero _ _
@[simp, grind =] theorem linearMpcRollout_succ {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ)
    (Bη : Fin 2 → ℝ) (θ : Fin nβ → ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (uSeq : Fin N → ℝ)
    (k : Fin N) : linearMpcRollout Aη Bη θ x₀ uSeq k.succ =
      linearMpcA Aη θ *ᵥ linearMpcRollout Aη Bη θ x₀ uSeq k.castSucc +
        uSeq k • linearMpcB nβ Bη := Fin.induction_succ _ _ k

/-- Multi-step decoupling of `linearMpcRollout` into `stimRollout` and powers of
`ariStateMatrix θ`. -/
theorem linearMpcRollout_append {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (xη : Fin 2 → ℝ) (xβ : Fin (nβ + 1) → ℝ) (uSeq : Fin N → ℝ)
    (k : Fin (N + 1)) : linearMpcRollout Aη Bη θ (Fin.append xη xβ) uSeq k =
      Fin.append (stimRollout Aη Bη xη uSeq k) ((ariStateMatrix θ) ^ k.1 *ᵥ xβ) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [linearMpcRollout_succ, ih, linearMpc_step_append, stimRollout_succ, Fin.val_succ,
      pow_succ', Matrix.mulVec_mulVec]; simp

/-- Output evaluation under `linearMpcPrintedC`: yields `xη 1 - ξβ`. -/
theorem dotProduct_linearMpcPrintedC (nβ : ℕ) (xη : Fin 2 → ℝ) (ξβ : ℝ) (dξ : Fin nβ → ℝ) :
    dotProduct (linearMpcPrintedC nβ) (Fin.append xη (Fin.cons ξβ dξ)) = xη 1 - ξβ := by
  simp [linearMpcPrintedC, dotProduct, Fin.sum_univ_add, Fin.sum_univ_succ, sub_eq_add_neg]
/-- Output evaluation under `linearMpcRepairedC`: yields `ξβ - xη 1`. -/
theorem dotProduct_linearMpcRepairedC (nβ : ℕ) (xη : Fin 2 → ℝ) (ξβ : ℝ) (dξ : Fin nβ → ℝ) :
    dotProduct (linearMpcRepairedC nβ) (Fin.append xη (Fin.cons ξβ dξ)) = ξβ - xη 1 := by
  simp [linearMpcRepairedC, dotProduct, Fin.sum_univ_add, Fin.sum_univ_succ, sub_eq_add_neg,
    add_comm]
/-- Consistency of `linearMpcRepairedC` with `Real.log (betaResponse yBeta (stimReadout xη))`. -/
theorem dotProduct_linearMpcRepairedC_log_betaResponse (nβ : ℕ) (xη : Fin 2 → ℝ) {yBeta : ℝ}
    (hy : 0 < yBeta) (dξ : Fin nβ → ℝ) :
    dotProduct (linearMpcRepairedC nβ) (Fin.append xη (Fin.cons (Real.log yBeta) dξ)) =
      Real.log (betaResponse yBeta (stimReadout xη)) := by
  rw [dotProduct_linearMpcRepairedC, log_betaResponse hy, stimReadout_eq]

/-- Sign-reversal counterexample and repair for the augmented state-space output row on the
averaged ZOH system: for any `nβ`, `θ`, `xη`, `xβ`, and `0 < u`, `linearMpcPrintedC` increases
under stimulation and negates `Real.log yBeta` at zero stimulation state for `1 < yBeta`, while
`linearMpcRepairedC` strictly decreases. -/
theorem linearMpc_printedC_sign_reversal_counterexample (nβ : ℕ) (θ : Fin nβ → ℝ)
    (xη : Fin 2 → ℝ) (xβ : Fin (nβ + 1) → ℝ) {u : ℝ} (hu : 0 < u) :
    let Aη := stimZohA avgTau1 avgTau2 avgStimGain dbsSamplePeriod
    let Bη := stimZohB avgTau1 avgTau2 avgStimGain dbsSamplePeriod
    let step : ℝ → Fin (2 + (nβ + 1)) → ℝ :=
      fun v ↦ linearMpcA Aη θ *ᵥ Fin.append xη xβ + v • linearMpcB nβ Bη
    dotProduct (linearMpcPrintedC nβ) (step 0) < dotProduct (linearMpcPrintedC nβ) (step u) ∧
      dotProduct (linearMpcRepairedC nβ) (step u) < dotProduct (linearMpcRepairedC nβ) (step 0) ∧
      (∀ (yBeta : ℝ) (dξ : Fin nβ → ℝ), 1 < yBeta →
        dotProduct (linearMpcPrintedC nβ)
            (Fin.append 0 (Fin.cons (Real.log yBeta) dξ)) = -Real.log yBeta ∧
          -Real.log yBeta ≠ Real.log (betaResponse yBeta (stimReadout (0 : Fin 2 → ℝ)))) := by
  intro Aη Bη step
  have hB : 0 < Bη 1 :=
    (stimZohB_pos avgTau1_pos avgTau2_pos avgStimGain_pos dbsSamplePeriod_pos).2
  have hcons : ariStateMatrix θ *ᵥ xβ =
      Fin.cons ((ariStateMatrix θ *ᵥ xβ) 0) (Fin.tail (ariStateMatrix θ *ᵥ xβ)) :=
    (Fin.cons_self_tail _).symm
  have hstep_p : ∀ v : ℝ, dotProduct (linearMpcPrintedC nβ) (step v) =
      (Aη *ᵥ xη + v • Bη) 1 - (ariStateMatrix θ *ᵥ xβ) 0 := fun v ↦ by
    change dotProduct (linearMpcPrintedC nβ)
      (linearMpcA Aη θ *ᵥ Fin.append xη xβ + v • linearMpcB nβ Bη) = _
    rw [linearMpc_step_append]; nth_rw 1 [hcons]; rw [dotProduct_linearMpcPrintedC]
  have hstep_r : ∀ v : ℝ, dotProduct (linearMpcRepairedC nβ) (step v) =
      (ariStateMatrix θ *ᵥ xβ) 0 - (Aη *ᵥ xη + v • Bη) 1 := fun v ↦ by
    change dotProduct (linearMpcRepairedC nβ)
      (linearMpcA Aη θ *ᵥ Fin.append xη xβ + v • linearMpcB nβ Bη) = _
    rw [linearMpc_step_append]; nth_rw 1 [hcons]; rw [dotProduct_linearMpcRepairedC]
  refine ⟨?_, ?_, fun yBeta dξ hy ↦ ?_⟩
  · rw [hstep_p 0, hstep_p u]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    linarith [mul_pos hu hB]
  · rw [hstep_r u, hstep_r 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    linarith [mul_pos hu hB]
  · have hlog_pos : 0 < Real.log yBeta := Real.log_pos hy
    have hbeta : Real.log (betaResponse yBeta (stimReadout (0 : Fin 2 → ℝ))) = Real.log yBeta := by
      simp [stimReadout_eq]
    exact ⟨by rw [dotProduct_linearMpcPrintedC]; simp, by rw [hbeta]; linarith⟩

/-- Discrete control-input increment `Δu_i = u_i - u_{i-1}` with `u_{-1} = uPrev`. -/
def controlStepIncrement {N : ℕ} (uPrev : ℝ) (uSeq : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 = 0 then uSeq i - uPrev
  else uSeq i - uSeq ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) i.2⟩
theorem controlStepIncrement_def {N : ℕ} (uPrev : ℝ) (uSeq : Fin N → ℝ) (i : Fin N) :
    controlStepIncrement uPrev uSeq i = if h : i.1 = 0 then uSeq i - uPrev
      else uSeq i -
        uSeq ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) i.2⟩ := rfl

/-- Admissibility predicate for `uSeq : Fin N → ℝ` under amplitude bounds `[uMin, uMax]` and
slew-rate bounds `[-duMax, duMax]` relative to initial input `uPrev`. -/
def IsRateBoxAdmissible (uMin uMax duMax uPrev : ℝ) {N : ℕ} (uSeq : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, uSeq i ∈ Set.Icc uMin uMax) ∧
    (∀ i : Fin N, controlStepIncrement uPrev uSeq i ∈ Set.Icc (-duMax) duMax)
theorem isRateBoxAdmissible_def (uMin uMax duMax uPrev : ℝ) {N : ℕ} (uSeq : Fin N → ℝ) :
    IsRateBoxAdmissible uMin uMax duMax uPrev uSeq = ((∀ i : Fin N, uSeq i ∈ Set.Icc uMin uMax) ∧
      (∀ i : Fin N, controlStepIncrement uPrev uSeq i ∈ Set.Icc (-duMax) duMax)) := rfl
@[simp, grind =] theorem isRateBoxAdmissible_iff (uMin uMax duMax uPrev : ℝ) {N : ℕ}
    (uSeq : Fin N → ℝ) : IsRateBoxAdmissible uMin uMax duMax uPrev uSeq ↔
      (∀ i : Fin N, uSeq i ∈ Set.Icc uMin uMax) ∧
        (∀ i : Fin N, controlStepIncrement uPrev uSeq i ∈ Set.Icc (-duMax) duMax) := Iff.rfl

private lemma controlStepIncrement_combo {N : ℕ} (uPrev : ℝ) (u₁ u₂ : Fin N → ℝ)
    {a b : ℝ} (hab : a + b = 1) (i : Fin N) :
    controlStepIncrement uPrev (a • u₁ + b • u₂) i =
      a * controlStepIncrement uPrev u₁ i + b * controlStepIncrement uPrev u₂ i := by
  by_cases hi : i.1 = 0
  · simp only [controlStepIncrement_def, hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * u₁ i + b * u₂ i - uPrev = a * u₁ i + b * u₂ i - (a + b) * uPrev := by rw [hab, one_mul]
      _ = a * (u₁ i - uPrev) + b * (u₂ i - uPrev) := by ring
  · simp only [controlStepIncrement_def, hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Nonemptiness of the rate- and box-constrained admissible set via `fun _ ↦ uPrev`. -/
theorem rateBoxAdmissibleSet_nonempty {N : ℕ} {uMin uMax duMax uPrev : ℝ} (hdu : 0 ≤ duMax)
    (huPrev : uPrev ∈ Set.Icc uMin uMax) :
    ({uSeq : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev uSeq}).Nonempty := by
  refine ⟨fun _ ↦ uPrev, fun _ ↦ huPrev, fun i ↦ ?_⟩
  by_cases hi : i.1 = 0 <;> simp [controlStepIncrement_def, hi, neg_nonpos.mpr hdu, hdu]
/-- Convexity of the rate- and box-constrained admissible control set. -/
theorem convex_rateBoxAdmissible (uMin uMax duMax uPrev : ℝ) (N : ℕ) :
    Convex ℝ {uSeq : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev uSeq} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply] using
      (convex_Icc uMin uMax) (hu₁.1 i) (hu₂.1 i) ha hb hab
  · rw [controlStepIncrement_combo uPrev u₁ u₂ hab i]
    exact (convex_Icc (-duMax) duMax) (hu₁.2 i) (hu₂.2 i) ha hb hab
/-- Closedness of the rate- and box-constrained admissible control set. -/
theorem isClosed_rateBoxAdmissible (uMin uMax duMax uPrev : ℝ) (N : ℕ) :
    IsClosed {uSeq : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev uSeq} := by
  have h_eq : {uSeq : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev uSeq} =
      (⋂ i : Fin N, (fun u : Fin N → ℝ ↦ u i) ⁻¹' Set.Icc uMin uMax) ∩
        (⋂ i : Fin N,
          (fun u : Fin N → ℝ ↦ controlStepIncrement uPrev u i) ⁻¹' Set.Icc (-duMax) duMax) := by
    ext u; simp [isRateBoxAdmissible_iff]
  rw [h_eq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i))
    (isClosed_iInter fun i ↦ isClosed_Icc.preimage ?_)
  by_cases hi : i.1 = 0 <;> simp only [controlStepIncrement_def, hi, ↓reduceDIte] <;> fun_prop
/-- Compactness of the rate- and box-constrained admissible control set. -/
theorem isCompact_rateBoxAdmissible (uMin uMax duMax uPrev : ℝ) (N : ℕ) :
    IsCompact {uSeq : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev uSeq} :=
  (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_rateBoxAdmissible uMin uMax duMax uPrev N) fun _ hu i _ ↦ hu.1 i
/-- Linearity of `linearMpcRollout` in `(x₀, uSeq)`. -/
theorem linearMpcRollout_linear {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (a b : ℝ) (x₀ x₁ : Fin (2 + (nβ + 1)) → ℝ) (u₀ u₁ : Fin N → ℝ)
    (k : Fin (N + 1)) : linearMpcRollout Aη Bη θ (a • x₀ + b • x₁) (a • u₀ + b • u₁) k =
      a • linearMpcRollout Aη Bη θ x₀ u₀ k + b • linearMpcRollout Aη Bη θ x₁ u₁ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [linearMpcRollout_succ, ih, linearMpcRollout_succ, linearMpcRollout_succ,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Continuity of `uSeq ↦ linearMpcRollout Aη Bη θ x₀ uSeq k`. -/
@[fun_prop] theorem continuous_linearMpcRollout {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ)
    (Bη : Fin 2 → ℝ) (θ : Fin nβ → ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (k : Fin (N + 1)) :
    Continuous (fun uSeq : Fin N → ℝ ↦ linearMpcRollout Aη Bη θ x₀ uSeq k) := by
  induction k using Fin.induction with
  | zero =>
    simpa [linearMpcRollout_zero] using (continuous_const : Continuous (fun _ : Fin N → ℝ ↦ x₀))
  | succ k ih =>
    refine continuous_pi fun j ↦ ?_
    simp only [linearMpcRollout_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]; fun_prop
/-- Quadratic threshold linear MPC objective over an `N`-step horizon. -/
noncomputable def linearMpcCost {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (ξ₀ R : ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (uSeq : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ((Real.relu (dotProduct (linearMpcRepairedC nβ)
    (linearMpcRollout Aη Bη θ x₀ uSeq i.castSucc) - ξ₀)) ^ 2 + R * (uSeq i) ^ 2)
theorem linearMpcCost_def {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (ξ₀ R : ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (uSeq : Fin N → ℝ) :
    linearMpcCost Aη Bη θ ξ₀ R x₀ uSeq = ∑ i : Fin N,
      ((Real.relu (dotProduct (linearMpcRepairedC nβ)
        (linearMpcRollout Aη Bη θ x₀ uSeq i.castSucc) - ξ₀)) ^ 2 + R * (uSeq i) ^ 2) := rfl
/-- Continuity of `linearMpcCost` in `uSeq : Fin N → ℝ`. -/
theorem continuous_linearMpcCost {nβ : ℕ} (N : ℕ) (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (ξ₀ R : ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) :
    Continuous (linearMpcCost (N := N) Aη Bη θ ξ₀ R x₀) := by
  rw [show linearMpcCost (N := N) Aη Bη θ ξ₀ R x₀ = _ from
    funext (linearMpcCost_def Aη Bη θ ξ₀ R x₀)]
  simp only [dotProduct]; fun_prop

private lemma sq_combo_diff (a b x y : ℝ) (hab : a + b = 1) :
    a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
      = a * (1 - a) * x ^ 2 - 2 * a * b * (x * y) + b * (1 - b) * y ^ 2 := by ring
    _ = a * b * x ^ 2 - 2 * a * b * (x * y) + b * a * y ^ 2 := by rw [ha1, hb1]
    _ = a * b * (x - y) ^ 2 := by ring

private lemma hinge_sq_convex_step {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (ξ₀ : ℝ) (x₀ : Fin (2 + (nβ + 1)) → ℝ) (u₁ u₂ : Fin N → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin N) :
    (Real.relu (dotProduct (linearMpcRepairedC nβ)
        (linearMpcRollout Aη Bη θ x₀ (a • u₁ + b • u₂) i.castSucc) - ξ₀)) ^ 2 ≤
      a * (Real.relu (dotProduct (linearMpcRepairedC nβ)
          (linearMpcRollout Aη Bη θ x₀ u₁ i.castSucc) - ξ₀)) ^ 2 +
        b * (Real.relu (dotProduct (linearMpcRepairedC nβ)
          (linearMpcRollout Aη Bη θ x₀ u₂ i.castSucc) - ξ₀)) ^ 2 := by
  have hx₀ : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
  have hroll := linearMpcRollout_linear Aη Bη θ a b x₀ x₀ u₁ u₂ i.castSucc
  rw [hx₀] at hroll
  let L : (Fin N → ℝ) → ℝ := fun u ↦
    dotProduct (linearMpcRepairedC nβ) (linearMpcRollout Aη Bη θ x₀ u i.castSucc) - ξ₀
  have hL : L (a • u₁ + b • u₂) = a * L u₁ + b * L u₂ := by
    simp only [L, hroll, dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc _ - ξ₀ = _ - (a + b) * ξ₀ := by rw [hab, one_mul]
      _ = _ := by ring
  have hrelu := Optimization.convexOn_relu.2 (Set.mem_univ (L u₁)) (Set.mem_univ (L u₂)) ha hb hab
  simp only [smul_eq_mul, ← hL] at hrelu
  have hsq1 := pow_le_pow_left₀ (Real.relu_nonneg _) hrelu 2
  have hdiff := sq_combo_diff a b (Real.relu (L u₁)) (Real.relu (L u₂)) hab
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.relu (L u₁) - Real.relu (L u₂)))]

private lemma quad_combo_le {R a b x y : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : R * (a * x + b * y) ^ 2 ≤ a * (R * x ^ 2) + b * (R * y ^ 2) := by
  have hdiff := sq_combo_diff a b x y hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Global convexity of `linearMpcCost` for any nonnegative control penalty weight `0 ≤ R`. -/
theorem convexOn_linearMpcCost {nβ : ℕ} (N : ℕ) (Aη : Matrix (Fin 2) (Fin 2) ℝ) (Bη : Fin 2 → ℝ)
    (θ : Fin nβ → ℝ) (ξ₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) (x₀ : Fin (2 + (nβ + 1)) → ℝ) :
    ConvexOn ℝ Set.univ (linearMpcCost (N := N) Aη Bη θ ξ₀ R x₀) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [linearMpcCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := hinge_sq_convex_step Aη Bη θ ξ₀ x₀ u₁ u₂ ha hb hab i
  have h2 := quad_combo_le (x := u₁ i) (y := u₂ i) hR ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Global strict convexity of `linearMpcCost` for any `0 < R` and any horizon `N : ℕ`. -/
theorem strictConvexOn_linearMpcCost {nβ : ℕ} (N : ℕ) (Aη : Matrix (Fin 2) (Fin 2) ℝ)
    (Bη : Fin 2 → ℝ) (θ : Fin nβ → ℝ) (ξ₀ : ℝ) {R : ℝ} (hR : 0 < R)
    (x₀ : Fin (2 + (nβ + 1)) → ℝ) :
    StrictConvexOn ℝ Set.univ (linearMpcCost (N := N) Aη Bη θ ξ₀ R x₀) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  simp only [linearMpcCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h1 := hinge_sq_convex_step Aη Bη θ ξ₀ x₀ u₁ u₂ ha.le hb.le hab i
    have h2 := quad_combo_le (x := u₁ i) (y := u₂ i) hR.le ha.le hb.le hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · have hhinge := hinge_sq_convex_step Aη Bη θ ξ₀ x₀ u₁ u₂ ha.le hb.le hab i₀
    have hdiff := sq_combo_diff a b (u₁ i₀) (u₂ i₀) hab
    have hsq_pos : 0 < (u₁ i₀ - u₂ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_pos (mul_pos (mul_pos hR ha) hb) hsq_pos]

/-- Existence and uniqueness of the optimal constrained linear MPC control sequence `uStar` for
any `0 < R`, `0 ≤ duMax`, and `uPrev ∈ [uMin, uMax]`. -/
theorem existsUnique_linearMpc_optimal {nβ N : ℕ} (Aη : Matrix (Fin 2) (Fin 2) ℝ)
    (Bη : Fin 2 → ℝ) (θ : Fin nβ → ℝ) (ξ₀ : ℝ) {R : ℝ} (hR : 0 < R)
    (uMin uMax duMax uPrev : ℝ) (hdu : 0 ≤ duMax) (huPrev : uPrev ∈ Set.Icc uMin uMax)
    (x₀ : Fin (2 + (nβ + 1)) → ℝ) :
    ∃! uStar : Fin N → ℝ,
      uStar ∈ {u : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev u} ∧
        IsMinOn (linearMpcCost Aη Bη θ ξ₀ R x₀)
          {u : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev u} uStar := by
  let S : Set (Fin N → ℝ) := {u : Fin N → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev u}
  obtain ⟨uStar, huStar, huMin⟩ :=
    (isCompact_rateBoxAdmissible uMin uMax duMax uPrev N).exists_isMinOn
      (rateBoxAdmissibleSet_nonempty hdu huPrev)
      (continuous_linearMpcCost N Aη Bη θ ξ₀ R x₀).continuousOn
  refine ⟨uStar, ⟨huStar, huMin⟩, fun v ⟨hv, hvMin⟩ ↦ ?_⟩
  exact ((strictConvexOn_linearMpcCost N Aη Bη θ ξ₀ hR x₀).subset (Set.subset_univ S)
    (convex_rateBoxAdmissible uMin uMax duMax uPrev N)).eq_of_isMinOn hvMin huMin hv huStar

/-- Non-vacuity witness showing the constrained admissible set contains at least two distinct
control sequences when `uMin < uMax` and `0 < duMax` over a `2`-step horizon. -/
theorem exists_nontrivial_linearMpc_feasible_pair {uMin uMax duMax uPrev : ℝ}
    (huPrev : uPrev ∈ Set.Icc uMin uMax) (hdu : 0 < duMax) (hgap : uMin < uMax) :
    ∃ u₁ u₂ : Fin 2 → ℝ,
      u₁ ∈ {u : Fin 2 → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev u} ∧
        u₂ ∈ {u : Fin 2 → ℝ | IsRateBoxAdmissible uMin uMax duMax uPrev u} ∧ u₁ ≠ u₂ := by
  let step : ℝ := if uPrev < uMax then min uMax (uPrev + duMax) else max uMin (uPrev - duMax)
  have hne : step ≠ uPrev := by
    by_cases h : uPrev < uMax <;> simp only [step, h, ↓reduceIte, ne_eq]
    · exact ne_of_gt (lt_min h (by linarith))
    · exact ne_of_lt (max_lt (by linarith [huPrev.2]) (by linarith))
  have hbox : step ∈ Set.Icc uMin uMax := by
    by_cases h : uPrev < uMax <;> simp only [step, h, ↓reduceIte]
    · exact ⟨le_min (huPrev.1.trans huPrev.2) (by linarith [huPrev.1]), min_le_left _ _⟩
    · exact ⟨le_max_left _ _, max_le hgap.le (by linarith [huPrev.2])⟩
  have hrate : step - uPrev ∈ Set.Icc (-duMax) duMax := by
    by_cases h : uPrev < uMax <;> simp only [step, h, ↓reduceIte]
    · have hmin : uPrev - duMax ≤ min uMax (uPrev + duMax) := le_min (by linarith) (by linarith)
      exact ⟨by linarith, by linarith [min_le_right uMax (uPrev + duMax)]⟩
    · have hmax : max uMin (uPrev - duMax) ≤ uPrev + duMax :=
        max_le (by linarith [huPrev.2]) (by linarith)
      exact ⟨by linarith [le_max_right uMin (uPrev - duMax)], by linarith⟩
  refine ⟨fun _ ↦ uPrev, fun _ ↦ step, ⟨fun _ ↦ huPrev, fun i ↦ ?_⟩, ⟨fun _ ↦ hbox, fun i ↦ ?_⟩,
    fun heq ↦ hne (congr_fun heq 0).symm⟩
  · by_cases hi : i.1 = 0 <;> simp [controlStepIncrement_def, hi, neg_nonpos.mpr hdu.le, hdu.le]
  · by_cases hi : i.1 = 0
    · simpa [controlStepIncrement_def, hi] using hrate
    · simp [controlStepIncrement_def, hi, neg_nonpos.mpr hdu.le, hdu.le]

end LinearMPC
end Dynamics

end Papers.arxiv_2504_00618
