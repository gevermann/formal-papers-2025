module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2505_00782.CostLibrary
public import Papers.arxiv_2505_00782.ValidationSystems

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Adam Parameter Navigation, Experimental Decay Schedules, and Joint Pipeline Benchmark

This module formalizes the Adam-based parameter-space navigation step with gradient norm clipping
and exponential learning-rate decay, the concrete learning-rate schedules and parameter excursion
budgets of Section 4, and the end-to-end joint pipeline
non-vacuity benchmark synthesizing Sections 2–4 of Max M. Chumley and Firas A. Khasawneh,
*Dynamical System Parameter Path Optimization using Persistent Homology* (`arXiv:2505.00782v1`),
under standard Lean axioms.

## Main declarations

- **Adam parameter navigation & box-buffer safety**: `adamParamNavStep`, `adamParamNavStep_def`,
  `adamParamNavStep_step`, `isAdmissible_decayedAdamParams`, `adamParamNavRollout`,
  `adamParamNavRollout_zero`, `adamParamNavRollout_succ`, `adamParamNavRollout_step`,
  `abs_adamParamNavStep_sub_le`, `adamParamNavStep_mem_box_of_buffer`, `validationAdamParams`, and
  `validationAdamParams_isAdmissible`.
- **Experimental learning-rate decay schedules & step budgets**: `rosslerSchedule_099`,
  `rosslerSchedule_0999`, `rosslerSchedule_095`, `lorenzSchedule_099`, `lorenzSchedule_0995`,
  exact total step-budget identities `tsum_rosslerSchedule_099`, `tsum_rosslerSchedule_0999`,
  `tsum_rosslerSchedule_095`, `tsum_lorenzSchedule_099`, `tsum_lorenzSchedule_0995`, and
  experimental parameter excursion comparisons `abs_rosslerConvergedFP_sub_lt_budget_095` and
  `dist_lorenzConvergedPeriodic_lt_budget_099`.
- **End-to-end joint non-vacuity benchmark**: `planarOscillatorField`,
  `planarOscillatorTrajectory`, `benchmarkSampleTimes`, `exists_joint_pipeline_nonvacuity_witness`,
  and `benchmark_adamParamNavStep_witness`.

## Source correspondence

- `Sections/validation.tex`, lines 3, 56, 81, 97, 109, 126, 144, 186, 209, 241, 248:
  `adamParamNavStep`, `adamParamNavRollout`, `abs_adamParamNavStep_sub_le`,
  `adamParamNavStep_mem_box_of_buffer`, `validationAdamParams`, `rosslerSchedule_099`,
  `rosslerSchedule_0999`, `rosslerSchedule_095`, `lorenzSchedule_099`, `lorenzSchedule_0995`,
  `tsum_rosslerSchedule_099`, `tsum_rosslerSchedule_0999`, `tsum_rosslerSchedule_095`,
  `tsum_lorenzSchedule_099`, `tsum_lorenzSchedule_0995`,
  `abs_rosslerConvergedFP_sub_lt_budget_095`, `dist_lorenzConvergedPeriodic_lt_budget_099`.
- `Sections/methods.tex` (§2.1–§2.4) & `Sections/validation.tex` (§4):
  `planarOscillatorField`, `planarOscillatorTrajectory`, `benchmarkSampleTimes`,
  `exists_joint_pipeline_nonvacuity_witness`, `benchmark_adamParamNavStep_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2505_00782

/-! ### 1. Adam Parameter Navigation with Gradient Clipping and LR Decay (§4) -/

section AdamNavigation

/-- Single parameter-space navigation step combining decayed learning rate `decayedLR`,
Euclidean gradient norm clipping `clipGrad`, and Adam moment adaptation `Optimization.adamStep`. -/
noncomputable def adamParamNavStep {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (st : Optimization.AdamState (Fin D)) (g : EuclideanSpace ℝ (Fin D)) :
    Optimization.AdamState (Fin D) :=
  let cfg_t : Optimization.AdamParams :=
    { lr := decayedLR cfg.lr γ st.step
      beta1 := cfg.beta1
      beta2 := cfg.beta2
      eps := cfg.eps }
  Optimization.adamStep cfg_t st (clipGrad cGrad g).ofLp

lemma adamParamNavStep_def {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (st : Optimization.AdamState (Fin D)) (g : EuclideanSpace ℝ (Fin D)) :
    adamParamNavStep cfg γ cGrad st g =
      Optimization.adamStep
        { lr := decayedLR cfg.lr γ st.step
          beta1 := cfg.beta1
          beta2 := cfg.beta2
          eps := cfg.eps }
        st (clipGrad cGrad g).ofLp := rfl

@[simp, grind =]
lemma adamParamNavStep_step {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (st : Optimization.AdamState (Fin D)) (g : EuclideanSpace ℝ (Fin D)) :
    (adamParamNavStep cfg γ cGrad st g).step = st.step + 1 := rfl

/-- Admissibility of the decayed-learning-rate Adam parameter record when `0 < γ`. -/
lemma isAdmissible_decayedAdamParams {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {γ : ℝ} (hγ : 0 < γ) (epoch : ℕ) :
    ({ lr := decayedLR cfg.lr γ epoch
       beta1 := cfg.beta1
       beta2 := cfg.beta2
       eps := cfg.eps } : Optimization.AdamParams).IsAdmissible :=
  ⟨decayedLR_pos hcfg.lr_pos hγ epoch, hcfg.beta1_nonneg, hcfg.beta1_lt_one,
    hcfg.beta2_nonneg, hcfg.beta2_lt_one, hcfg.eps_pos⟩

/-- Multi-epoch closed-loop Adam parameter navigation rollout from initial state `st`. -/
noncomputable def adamParamNavRollout {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (grad : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) :
    ℕ → Optimization.AdamState (Fin D) → Optimization.AdamState (Fin D)
  | 0, st => st
  | n + 1, st =>
    let s := adamParamNavRollout cfg γ cGrad grad n st
    adamParamNavStep cfg γ cGrad s (grad s.params)

@[simp, grind =]
lemma adamParamNavRollout_zero {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (grad : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) (st : Optimization.AdamState (Fin D)) :
    adamParamNavRollout cfg γ cGrad grad 0 st = st := rfl

@[simp, grind =]
lemma adamParamNavRollout_succ {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (grad : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) (n : ℕ)
    (st : Optimization.AdamState (Fin D)) :
    adamParamNavRollout cfg γ cGrad grad (n + 1) st =
      adamParamNavStep cfg γ cGrad (adamParamNavRollout cfg γ cGrad grad n st)
        (grad (adamParamNavRollout cfg γ cGrad grad n st).params) := rfl

@[simp, grind =]
lemma adamParamNavRollout_step {D : ℕ} (cfg : Optimization.AdamParams) (γ cGrad : ℝ)
    (grad : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) (n : ℕ)
    (st : Optimization.AdamState (Fin D)) :
    (adamParamNavRollout cfg γ cGrad grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.add_assoc]

/-- Coordinatewise step-size overshoot bound for `adamParamNavStep` under admissible Adam
hyperparameters and `0 < γ`: `|θ' i - θ i| ≤ (decayedLR cfg.lr γ st.step / cfg.eps) * |m̂' i|`.
-/
theorem abs_adamParamNavStep_sub_le {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {γ : ℝ} (hγ : 0 < γ) (cGrad : ℝ)
    (st : Optimization.AdamState (Fin D)) (g : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    |(adamParamNavStep cfg γ cGrad st g).params i - st.params i| ≤
      decayedLR cfg.lr γ st.step *
        |Optimization.adamFirstMomentHat
          { lr := decayedLR cfg.lr γ st.step
            beta1 := cfg.beta1
            beta2 := cfg.beta2
            eps := cfg.eps }
          (adamParamNavStep cfg γ cGrad st g) i| / cfg.eps := by
  rw [adamParamNavStep_def]
  exact Optimization.abs_adamStep_params_sub_le _ st _ i
    (isAdmissible_decayedAdamParams hcfg hγ st.step)

/-- Single-step box-buffer safety: whenever `st.params` lies strictly inside `[μMin + δ, μMax - δ]`
with buffer margin `δ` exceeding the Adam step bound, `adamParamNavStep` remains strictly inside
the open parameter box `(μMin, μMax)`. -/
theorem adamParamNavStep_mem_box_of_buffer {D : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) {γ : ℝ} (hγ : 0 < γ) (cGrad : ℝ)
    (st : Optimization.AdamState (Fin D)) (g : EuclideanSpace ℝ (Fin D))
    {μMin μMax : Fin D → ℝ} (hbuf : ∀ i,
      μMin i + decayedLR cfg.lr γ st.step *
        |Optimization.adamFirstMomentHat
          { lr := decayedLR cfg.lr γ st.step
            beta1 := cfg.beta1
            beta2 := cfg.beta2
            eps := cfg.eps }
          (adamParamNavStep cfg γ cGrad st g) i| / cfg.eps < st.params i ∧
      st.params i < μMax i - decayedLR cfg.lr γ st.step *
        |Optimization.adamFirstMomentHat
          { lr := decayedLR cfg.lr γ st.step
            beta1 := cfg.beta1
            beta2 := cfg.beta2
            eps := cfg.eps }
          (adamParamNavStep cfg γ cGrad st g) i| / cfg.eps) (i : Fin D) :
    μMin i < (adamParamNavStep cfg γ cGrad st g).params i ∧
      (adamParamNavStep cfg γ cGrad st g).params i < μMax i := by
  have hstep := abs_adamParamNavStep_sub_le hcfg hγ cGrad st g i
  have habs := abs_le.mp hstep
  obtain ⟨hlo, hhi⟩ := hbuf i
  exact ⟨by linarith, by linarith⟩

/-- Baseline Adam hyperparameter configuration (`lr = 1/100`, `beta1 = 9/10`, `beta2 = 999/1000`,
`eps = 10⁻⁸`) with standard Kingma–Ba moment decays and learning rate `0.01`. -/
noncomputable def validationAdamParams : Optimization.AdamParams where
  lr := 1 / 100
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 100000000

/-- `validationAdamParams` satisfies `Optimization.AdamParams.IsAdmissible`. -/
theorem validationAdamParams_isAdmissible : validationAdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]
  dsimp [validationAdamParams]
  norm_num

/-- Rössler learning-rate schedule `η_k = (1/100) * (99/100)^k` (`1%` decay per epoch). -/
noncomputable def rosslerSchedule_099 : ℕ → ℝ := decayedLR (1 / 100) (99 / 100)

/-- Rössler slow-decay learning-rate schedule `η_k = (1/100) * (999/1000)^k` (`0.1%` decay per
epoch). -/
noncomputable def rosslerSchedule_0999 : ℕ → ℝ := decayedLR (1 / 100) (999 / 1000)

/-- Rössler fast-decay learning-rate schedule `η_k = (1/100) * (95/100)^k` (`5%` decay per
epoch). -/
noncomputable def rosslerSchedule_095 : ℕ → ℝ := decayedLR (1 / 100) (95 / 100)

/-- Lorenz learning-rate schedule `η_k = 1 * (99/100)^k` (`1%` decay per epoch). -/
noncomputable def lorenzSchedule_099 : ℕ → ℝ := decayedLR 1 (99 / 100)

/-- Lorenz slow-decay learning-rate schedule `η_k = 1 * (995/1000)^k` (`0.5%` decay per epoch). -/
noncomputable def lorenzSchedule_0995 : ℕ → ℝ := decayedLR 1 (995 / 1000)

@[simp, grind =]
lemma rosslerSchedule_099_apply (k : ℕ) :
    rosslerSchedule_099 k = (1 / 100 : ℝ) * (99 / 100) ^ k := rfl

@[simp, grind =]
lemma rosslerSchedule_0999_apply (k : ℕ) :
    rosslerSchedule_0999 k = (1 / 100 : ℝ) * (999 / 1000) ^ k := rfl

@[simp, grind =]
lemma rosslerSchedule_095_apply (k : ℕ) :
    rosslerSchedule_095 k = (1 / 100 : ℝ) * (95 / 100) ^ k := rfl

@[simp, grind =]
lemma lorenzSchedule_099_apply (k : ℕ) :
    lorenzSchedule_099 k = 1 * (99 / 100 : ℝ) ^ k := rfl

@[simp, grind =]
lemma lorenzSchedule_0995_apply (k : ℕ) :
    lorenzSchedule_0995 k = 1 * (995 / 1000 : ℝ) ^ k := rfl

/-- Total infinite-horizon learning-rate step budget `∑' k, rosslerSchedule_099 k = 1`. -/
theorem tsum_rosslerSchedule_099 : ∑' k, rosslerSchedule_099 k = 1 := by
  rw [rosslerSchedule_099, tsum_decayedLR (1 / 100) (by norm_num)]
  norm_num

/-- Total infinite-horizon learning-rate step budget `∑' k, rosslerSchedule_0999 k = 10`. -/
theorem tsum_rosslerSchedule_0999 : ∑' k, rosslerSchedule_0999 k = 10 := by
  rw [rosslerSchedule_0999, tsum_decayedLR (1 / 100) (by norm_num)]
  norm_num

/-- Total infinite-horizon learning-rate step budget `∑' k, rosslerSchedule_095 k = 1 / 5`. -/
theorem tsum_rosslerSchedule_095 : ∑' k, rosslerSchedule_095 k = 1 / 5 := by
  rw [rosslerSchedule_095, tsum_decayedLR (1 / 100) (by norm_num)]
  norm_num

/-- Total infinite-horizon learning-rate step budget `∑' k, lorenzSchedule_099 k = 100`. -/
theorem tsum_lorenzSchedule_099 : ∑' k, lorenzSchedule_099 k = 100 := by
  rw [lorenzSchedule_099, tsum_decayedLR 1 (by norm_num)]
  norm_num

/-- Total infinite-horizon learning-rate step budget `∑' k, lorenzSchedule_0995 k = 200`. -/
theorem tsum_lorenzSchedule_0995 : ∑' k, lorenzSchedule_0995 k = 200 := by
  rw [lorenzSchedule_0995, tsum_decayedLR 1 (by norm_num)]
  norm_num

/-- Coordinatewise displacement from `rosslerPeriodicInitParams = (0.1, 0.2)` to
`rosslerConvergedFP = (-0.0664, 0.3136)` lies strictly within the `1 / 5` step budget of
`rosslerSchedule_095`. -/
theorem abs_rosslerConvergedFP_sub_lt_budget_095 (i : Fin 2) :
    |rosslerConvergedFP i - rosslerPeriodicInitParams i| < ∑' k, rosslerSchedule_095 k := by
  rw [tsum_rosslerSchedule_095]
  fin_cases i
  · change |-(664 / 10000 : ℝ) - (1 / 10 : ℝ)| < 1 / 5
    norm_num
  · change |(3136 / 10000 : ℝ) - (1 / 5 : ℝ)| < 1 / 5
    norm_num

/-- Euclidean distance from `lorenzInitParams = (20, 190)` to
`lorenzConvergedPeriodic = (6.776, 175.996)` lies strictly within the total step budgets of both
`lorenzSchedule_099` (`100`) and `lorenzSchedule_0995` (`200`). -/
theorem dist_lorenzConvergedPeriodic_lt_budget_099 :
    dist lorenzConvergedPeriodic lorenzInitParams < ∑' k, lorenzSchedule_099 k ∧
      ∑' k, lorenzSchedule_099 k < ∑' k, lorenzSchedule_0995 k := by
  rw [tsum_lorenzSchedule_099, tsum_lorenzSchedule_0995]
  refine ⟨?_, by norm_num⟩
  have hsq : dist lorenzConvergedPeriodic lorenzInitParams ^ 2 < 100 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    change |(6776 / 1000 : ℝ) - 20| ^ 2 + |(175996 / 1000 : ℝ) - 190| ^ 2 < 100 ^ 2
    norm_num
  nlinarith [dist_nonneg (x := lorenzConvergedPeriodic) (y := lorenzInitParams)]

end AdamNavigation

/-! ### 2. End-to-End Joint Non-Vacuity Benchmark (§2–§4 Synthesis) -/

section JointBenchmark

/-- Parameterized smooth planar periodic oscillator `dx/dt = (μ₀ sin t, μ₁ cos t)` with exact
closed-form trajectory `(μ₀ (1 - cos t), μ₁ sin t)` from fixed initial state `(0, 0)` on `[0, 2π]`.
-/
noncomputable def planarOscillatorField (_x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ 0 * Real.sin t, μ 1 * Real.cos t]

/-- Exact closed-form periodic trajectory `x_μ(t) = (μ₀ (1 - cos t), μ₁ sin t)` solving
`planarOscillatorField` from fixed initial condition `x_μ(0) = 0`. -/
noncomputable def planarOscillatorTrajectory (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[μ 0 * (1 - Real.cos t), μ 1 * Real.sin t]

/-- Four sample times in `[0, 2π]` yielding a non-degenerate general-position quadrilateral along
`planarOscillatorTrajectory !₂[2, 2]` whose four cycle edges are strictly shorter than both
diagonals. -/
noncomputable def benchmarkSampleTimes : Fin 4 → ℝ :=
  ![0, Real.arccos (3 / 5), Real.pi, Real.pi + Real.arccos (4 / 5)]

private lemma benchmarkSampleTimes_mem_Icc (k : Fin 4) :
    benchmarkSampleTimes k ∈ Icc (0 : ℝ) (2 * Real.pi) := by
  fin_cases k
  · change (0 : ℝ) ∈ Icc 0 (2 * Real.pi)
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · change Real.arccos (3 / 5) ∈ Icc 0 (2 * Real.pi)
    exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩
  · change Real.pi ∈ Icc 0 (2 * Real.pi)
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  · change Real.pi + Real.arccos (4 / 5) ∈ Icc 0 (2 * Real.pi)
    exact ⟨add_nonneg Real.pi_pos.le (Real.arccos_nonneg _),
      by linarith [Real.arccos_le_pi (4 / 5 : ℝ)]⟩

private lemma benchmarkQuad_eval (μ : EuclideanSpace ℝ (Fin 2)) :
    trajectorySampleMap planarOscillatorTrajectory benchmarkSampleTimes μ =
      ![!₂[0, 0], !₂[(2 / 5 : ℝ) * μ 0, (4 / 5 : ℝ) * μ 1],
        !₂[2 * μ 0, 0], !₂[(9 / 5 : ℝ) * μ 0, -(3 / 5 : ℝ) * μ 1]] := by
  have hcos1 : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin1 : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos]
    have h16 : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have hcos3 : Real.cos (Real.pi + Real.arccos (4 / 5)) = -(4 / 5) := by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero,
      Real.cos_arccos (by norm_num) (by norm_num)]
    ring
  have hsin3 : Real.sin (Real.pi + Real.arccos (4 / 5)) = -(3 / 5) := by
    rw [Real.sin_add, Real.sin_pi, Real.cos_pi, zero_mul, zero_add, Real.sin_arccos]
    have h9 : (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    ring
  ext k i
  fin_cases k <;> fin_cases i <;>
    simp [trajectorySampleMap_apply, planarOscillatorTrajectory, benchmarkSampleTimes,
      hcos1, hsin1, hcos3, hsin3] <;>
    ring

private def benchmarkDistSqMul25 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0
  | 0, 1 => 80
  | 0, 2 => 400
  | 0, 3 => 360
  | 1, 0 => 80
  | 1, 1 => 0
  | 1, 2 => 320
  | 1, 3 => 392
  | 2, 0 => 400
  | 2, 1 => 320
  | 2, 2 => 0
  | 2, 3 => 40
  | 3, 0 => 360
  | 3, 1 => 392
  | 3, 2 => 40
  | 3, 3 => 0

private lemma benchmarkQuad_dist_sq_mul25 (i j : Fin 4) :
    25 * dist
      (trajectorySampleMap planarOscillatorTrajectory benchmarkSampleTimes !₂[(2 : ℝ), 2] i)
      (trajectorySampleMap planarOscillatorTrajectory benchmarkSampleTimes !₂[(2 : ℝ), 2] j) ^ 2 =
      (benchmarkDistSqMul25 i j : ℝ) := by
  rw [benchmarkQuad_eval]
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkDistSqMul25, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq] <;>
    norm_num

/-- **End-to-End Joint Pipeline Non-Vacuity Theorem**: at the interior benchmark parameter
`μ₀ = (2, 2) ∈ (1, 3) × (1, 3)` for `planarOscillatorField` over `[0, 2π]` with sample times
`benchmarkSampleTimes` and 1D loop attaching pair `(0, 3)` (birth 1-simplex `{0, 3}` of squared
distance `360 / 25`, after cycle edges `{2, 3}, {0, 1}, {1, 2}`) / `(1, 3)` (death 2-simplex
`{0, 1, 3}` of squared diameter `392 / 25`), all pipeline hypotheses hold simultaneously, the
combinatorial simplex-diameter filtration map agrees locally in Fréchet derivative with
`vrPersistencePairMap`, the multi-sample adjoint gradient matches the chain-rule derivative and is
nonzero, and small clipped gradient-descent steps decrease the loss while staying strictly inside
`(1, 3) × (1, 3)`. -/
theorem exists_joint_pipeline_nonvacuity_witness :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
    let μMin : Fin 2 → ℝ := ![1, 1]
    let μMax : Fin 2 → ℝ := ![3, 3]
    let B' : EuclideanSpace ℝ (Fin 2) → PointCloud 4 2 :=
      trajectorySampleMap planarOscillatorTrajectory benchmarkSampleTimes
    let loopPair : AttachingPair 4 := ⟨0, 3, 1, 3⟩
    let pairs : Fin 1 → AttachingPair 4 := fun _ ↦ loopPair
    let B : PointCloud 4 2 → Fin 1 → ℝ × ℝ := vrPersistencePairMap pairs
    let V : (Fin 1 → ℝ × ℝ) → ℝ := fun D ↦ -diagramMaxPers D
    let df_x : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let df_μ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ euclideanMatrixCLM !![Real.sin t, 0; 0, Real.cos t]
    let dB' : EuclideanSpace ℝ (Fin 2) →L[ℝ] PointCloud 4 2 :=
      ContinuousLinearMap.pi fun k ↦
        euclideanMatrixCLM !![1 - Real.cos (benchmarkSampleTimes k), 0;
          0, Real.sin (benchmarkSampleTimes k)]
    let dV : (Fin 1 → ℝ × ℝ) →L[ℝ] ℝ := negSingleLifespanCLM
    let a : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ cloudPartialGrad (dV.comp (vrPersistenceFDeriv pairs (B' μ₀))) k
    IsParamODESolutionOn planarOscillatorField μ₀ (planarOscillatorTrajectory μ₀)
        0 (2 * Real.pi) ∧
      IsInGeneralPosition (B' μ₀) ∧
      vrSimplexWeight (B' μ₀) {0, 3} = dist (B' μ₀ 0) (B' μ₀ 3) ∧
      vrSimplexWeight (B' μ₀) {0, 1, 3} = dist (B' μ₀ 1) (B' μ₀ 3) ∧
      HasFDerivAt (fun Y : PointCloud 4 2 ↦
        fun _ : Fin 1 ↦ (vrSimplexWeight Y {0, 3}, vrSimplexWeight Y {0, 1, 3}))
        (vrPersistenceFDeriv pairs (B' μ₀)) (B' μ₀) ∧
      0 < diagramMaxPers (B (B' μ₀)) ∧
      boxForbiddenPenalty 10 μMin μMax μ₀.ofLp < 4 ∧
      (∀ k, IsAdjointSolutionOn df_x (a k) 0 (benchmarkSampleTimes k)) ∧
      HasGradientAt (fullPipeline B' B V)
        (∑ k : Fin 4, ∫ t in (0 : ℝ)..(benchmarkSampleTimes k), (df_μ t).adjoint (a k t)) μ₀ ∧
      HasFDerivAt (fullPipeline B' B V)
        (dV.comp ((vrPersistenceFDeriv pairs (B' μ₀)).comp dB')) μ₀ ∧
      gradient (fullPipeline B' B V) μ₀ ≠ 0 ∧
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
        let g := clipGrad 1 (gradient (fullPipeline B' B V) μ₀)
        let μ₁ := μ₀ - η • g
        fullPipeline B' B V μ₁ < fullPipeline B' B V μ₀ ∧
          ∀ i : Fin 2, μMin i < μ₁ i ∧ μ₁ i < μMax i := by
  intro μ₀ μMin μMax B' loopPair pairs B V df_x df_μ dB' dV a
  have hode : IsParamODESolutionOn planarOscillatorField μ₀
      (planarOscillatorTrajectory μ₀) 0 (2 * Real.pi) := by
    refine ⟨by linarith [Real.pi_pos], ?_, ?_⟩
    · apply Continuous.continuousOn
      have hvec : Continuous (fun s : ℝ ↦ ![μ₀ 0 * (1 - Real.cos s), μ₀ 1 * Real.sin s]) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact continuous_const.mul (continuous_const.sub Real.continuous_cos)
        · exact continuous_const.mul Real.continuous_sin
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hvec
    · intro t _
      have hd0 : HasDerivAt (fun s : ℝ ↦ μ₀ 0 * (1 - Real.cos s)) (μ₀ 0 * Real.sin t) t := by
        have h := ((Real.hasDerivAt_cos t).const_sub 1).const_mul (μ₀ 0)
        convert h using 1
        ring
      have hd1 : HasDerivAt (fun s : ℝ ↦ μ₀ 1 * Real.sin s) (μ₀ 1 * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul (μ₀ 1)
      have hderiv_vec : HasDerivAt (fun s : ℝ ↦ ![μ₀ 0 * (1 - Real.cos s), μ₀ 1 * Real.sin s])
          ![μ₀ 0 * Real.sin t, μ₀ 1 * Real.cos t] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i <;> assumption
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t hderiv_vec
  have hgp : IsInGeneralPosition (B' μ₀) := by
    refine ⟨fun i j hij heq ↦ ?_, fun i j k l hij hkl hne hd ↦ hne ?_⟩
    · have h0 : (benchmarkDistSqMul25 i j : ℝ) = 0 := by
        have hsq := benchmarkQuad_dist_sq_mul25 i j
        change 25 * dist (B' μ₀ i) (B' μ₀ j) ^ 2 = (benchmarkDistSqMul25 i j : ℝ) at hsq
        rw [heq, dist_self] at hsq
        linarith
      have hpos : ∀ c d : Fin 4, c ≠ d → 0 < benchmarkDistSqMul25 c d := by decide
      exact (Nat.ne_of_gt (hpos i j hij)) (Nat.cast_eq_zero.mp h0)
    · have heq25 : benchmarkDistSqMul25 i j = benchmarkDistSqMul25 k l := by
        have hsq : 25 * dist (B' μ₀ i) (B' μ₀ j) ^ 2 = 25 * dist (B' μ₀ k) (B' μ₀ l) ^ 2 := by
          rw [hd]
        have hij25 : 25 * dist (B' μ₀ i) (B' μ₀ j) ^ 2 = (benchmarkDistSqMul25 i j : ℝ) :=
          benchmarkQuad_dist_sq_mul25 i j
        have hkl25 : 25 * dist (B' μ₀ k) (B' μ₀ l) ^ 2 = (benchmarkDistSqMul25 k l : ℝ) :=
          benchmarkQuad_dist_sq_mul25 k l
        exact_mod_cast hij25.symm.trans (hsq.trans hkl25)
      have huniq : ∀ c d e f : Fin 4, c ≠ d → e ≠ f →
          ({c, d} : Finset (Fin 4)) ≠ {e, f} →
          benchmarkDistSqMul25 c d ≠ benchmarkDistSqMul25 e f := by decide
      by_contra hcon
      exact huniq i j k l hij hkl hcon heq25
  have hwB : vrSimplexWeight (B' μ₀) {0, 3} = dist (B' μ₀ 0) (B' μ₀ 3) :=
    vrSimplexWeight_pair (B' μ₀) 0 3
  have hwD : vrSimplexWeight (B' μ₀) {0, 1, 3} = dist (B' μ₀ 1) (B' μ₀ 3) := by
    apply le_antisymm
    · rw [vrSimplexWeight_le_iff ⟨0, by simp⟩]
      intro i hi j hj
      have hij : 25 * dist (B' μ₀ i) (B' μ₀ j) ^ 2 = (benchmarkDistSqMul25 i j : ℝ) :=
        benchmarkQuad_dist_sq_mul25 i j
      have h13 : 25 * dist (B' μ₀ 1) (B' μ₀ 3) ^ 2 = (benchmarkDistSqMul25 1 3 : ℝ) :=
        benchmarkQuad_dist_sq_mul25 1 3
      have hle_nat : benchmarkDistSqMul25 i j ≤ benchmarkDistSqMul25 1 3 := by
        fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
      have hle_real : (benchmarkDistSqMul25 i j : ℝ) ≤ (benchmarkDistSqMul25 1 3 : ℝ) := by
        exact_mod_cast hle_nat
      nlinarith [dist_nonneg (x := B' μ₀ i) (y := B' μ₀ j),
        dist_nonneg (x := B' μ₀ 1) (y := B' μ₀ 3)]
    · exact dist_le_vrSimplexWeight (B' μ₀) (by simp) (by simp)
  have hp_dist : ∀ k : Fin 1, (pairs k).HasDistinctVertices := fun _ ↦ ⟨by decide, by decide⟩
  have hB_vr : HasFDerivAt
      (fun Y : PointCloud 4 2 ↦
        fun _ : Fin 1 ↦ (vrSimplexWeight Y {0, 3}, vrSimplexWeight Y {0, 1, 3}))
      (vrPersistenceFDeriv pairs (B' μ₀)) (B' μ₀) :=
    hgp.hasFDerivAt_vrSimplexWeight_pairs (σ := fun _ ↦ {0, 3}) (τ := fun _ ↦ {0, 1, 3})
      hp_dist (fun _ ↦ by simp [pairs, loopPair]) (fun _ ↦ by simp [pairs, loopPair])
      (fun _ ↦ hwB) (fun _ ↦ hwD)
  have hpers_pos : 0 < diagramMaxPers (B (B' μ₀)) := by
    have h03 : dist (B' μ₀ 0) (B' μ₀ 3) ^ 2 = 360 / 25 := by
      have h : 25 * dist (B' μ₀ 0) (B' μ₀ 3) ^ 2 = (benchmarkDistSqMul25 0 3 : ℝ) :=
        benchmarkQuad_dist_sq_mul25 0 3
      dsimp [benchmarkDistSqMul25] at h
      linarith
    have h13 : dist (B' μ₀ 1) (B' μ₀ 3) ^ 2 = 392 / 25 := by
      have h : 25 * dist (B' μ₀ 1) (B' μ₀ 3) ^ 2 = (benchmarkDistSqMul25 1 3 : ℝ) :=
        benchmarkQuad_dist_sq_mul25 1 3
      dsimp [benchmarkDistSqMul25] at h
      linarith
    have hlt : dist (B' μ₀ 0) (B' μ₀ 3) < dist (B' μ₀ 1) (B' μ₀ 3) := by
      nlinarith [dist_nonneg (x := B' μ₀ 0) (y := B' μ₀ 3),
        dist_nonneg (x := B' μ₀ 1) (y := B' μ₀ 3)]
    have hlife : 0 < AlgebraicTopology.persistenceLifespan (B (B' μ₀) 0) := by
      simpa [B, pairs, loopPair, vrPersistencePairMap_apply,
        AlgebraicTopology.persistenceLifespan_apply] using hlt
    rw [diagramMaxPers_apply]
    exact lt_of_lt_of_le hlife (le_maxPers (fun i ↦
      AlgebraicTopology.persistenceLifespan (B (B' μ₀) i)) 0)
  have hbox : boxForbiddenPenalty 10 μMin μMax μ₀.ofLp < 4 := by
    have hlow : ∀ i : Fin 2, μMin i < μ₀.ofLp i := by
      intro i; fin_cases i <;> simp [μMin, μ₀]
    have hhigh : ∀ i : Fin 2, μ₀.ofLp i < μMax i := by
      intro i; fin_cases i <;> simp [μMax, μ₀] <;> norm_num
    have hlt := boxForbiddenPenalty_lt_two_mul_dim (D := 2) (by decide)
      (by norm_num : (0 : ℝ) < 10) hlow hhigh
    norm_num at hlt
    exact hlt
  have hha : ∀ k : Fin 4, IsAdjointSolutionOn df_x (a k) 0 (benchmarkSampleTimes k) := by
    intro k
    refine ⟨(benchmarkSampleTimes_mem_Icc k).1, continuousOn_const, fun t _ ↦ ?_⟩
    simpa [df_x] using hasDerivAt_const t (a k 0)
  have hV_eq : V = dV := by
    ext D
    simp [V, dV, negSingleLifespanCLM_apply, diagramMaxPers_apply, maxPers_eq_sup',
      Finset.univ_unique]
  have hB'_k : ∀ k : Fin 4,
      HasFDerivAt (fun ν ↦ planarOscillatorTrajectory ν (benchmarkSampleTimes k))
        (euclideanMatrixCLM !![1 - Real.cos (benchmarkSampleTimes k), 0;
          0, Real.sin (benchmarkSampleTimes k)]) μ₀ := by
    intro k
    have hlin : (fun ν : EuclideanSpace ℝ (Fin 2) ↦
        planarOscillatorTrajectory ν (benchmarkSampleTimes k)) =
        euclideanMatrixCLM !![1 - Real.cos (benchmarkSampleTimes k), 0;
          0, Real.sin (benchmarkSampleTimes k)] := by
      ext ν i
      fin_cases i <;>
        simp [planarOscillatorTrajectory, euclideanMatrixCLM_apply, dotProduct,
          Fin.sum_univ_two] <;>
        ring
    rw [hlin]
    exact (euclideanMatrixCLM !![1 - Real.cos (benchmarkSampleTimes k), 0;
      0, Real.sin (benchmarkSampleTimes k)]).hasFDerivAt
  have hB' : HasFDerivAt B' dB' μ₀ := hasFDerivAt_trajectorySampleMap hB'_k
  have hB : HasFDerivAt B (vrPersistenceFDeriv pairs (B' μ₀)) (B' μ₀) :=
    hgp.hasFDerivAt_vrPersistencePairMap hp_dist
  have hV : HasFDerivAt V dV (B (B' μ₀)) := by
    rw [hV_eq]
    exact dV.hasFDerivAt
  have hfull_fderiv : HasFDerivAt (fullPipeline B' B V)
      (dV.comp ((vrPersistenceFDeriv pairs (B' μ₀)).comp dB')) μ₀ :=
    hasFDerivAt_fullPipeline hB' hB hV
  have hs_fwd : ∀ δμ : EuclideanSpace ℝ (Fin 2),
      IsForwardSensitivityOn df_x df_μ δμ
        (fun t ↦ !₂[δμ 0 * (1 - Real.cos t), δμ 1 * Real.sin t]) 0 (2 * Real.pi) := by
    intro δμ
    refine ⟨by linarith [Real.pi_pos], by simp, ?_, ?_⟩
    · apply Continuous.continuousOn
      have hpi : Continuous (fun t : ℝ ↦ ![δμ 0 * (1 - Real.cos t), δμ 1 * Real.sin t]) := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact continuous_const.mul (continuous_const.sub Real.continuous_cos)
        · exact continuous_const.mul Real.continuous_sin
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    · intro t _
      have hd0 : HasDerivAt (fun s : ℝ ↦ δμ 0 * (1 - Real.cos s)) (δμ 0 * Real.sin t) t := by
        have h := ((Real.hasDerivAt_cos t).const_sub 1).const_mul (δμ 0)
        convert h using 1; ring
      have hd1 : HasDerivAt (fun s : ℝ ↦ δμ 1 * Real.sin s) (δμ 1 * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul (δμ 1)
      have hpi : HasDerivAt (fun s : ℝ ↦ ![δμ 0 * (1 - Real.cos s), δμ 1 * Real.sin s])
          ![δμ 0 * Real.sin t, δμ 1 * Real.cos t] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i <;> assumption
      have hfull := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t hpi
      refine hfull.congr_deriv ?_
      ext i
      fin_cases i <;>
        simp [df_x, df_μ, euclideanMatrixCLM_apply, dotProduct, Fin.sum_univ_two] <;>
        ring
  have hs_τ : ∀ (δμ : EuclideanSpace ℝ (Fin 2)) (k : Fin 4),
      !₂[δμ 0 * (1 - Real.cos (benchmarkSampleTimes k)),
        δμ 1 * Real.sin (benchmarkSampleTimes k)] =
        euclideanMatrixCLM !![1 - Real.cos (benchmarkSampleTimes k), 0;
          0, Real.sin (benchmarkSampleTimes k)] δμ := by
    intro δμ k
    ext i
    fin_cases i <;>
      simp [euclideanMatrixCLM_apply, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hhint : ∀ k : Fin 4, IntervalIntegrable
      (fun t ↦ (df_μ t).adjoint (a k t)) volume 0 (benchmarkSampleTimes k) := by
    intro k
    refine intervalIntegrable_adjoint_apply_of_continuousOn
      (benchmarkSampleTimes_mem_Icc k).1 ?_ continuousOn_const
    let C0 : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ Real.sin t • (euclideanMatrixCLM !![1, 0; 0, 0]) +
        Real.cos t • (euclideanMatrixCLM !![0, 0; 0, 1])
    have heq : df_μ = C0 := by
      ext t v i
      fin_cases i <;>
        simp [C0, df_μ, euclideanMatrixCLM_apply, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((Real.continuous_sin.smul continuous_const).add
      (Real.continuous_cos.smul continuous_const)).continuousOn
  have hgrad_adj : HasGradientAt (fullPipeline B' B V)
      (∑ k : Fin 4, ∫ t in (0 : ℝ)..(benchmarkSampleTimes k), (df_μ t).adjoint (a k t)) μ₀ :=
    fullPipeline_multiSample_adjoint_hasGradientAt hB hV benchmarkSampleTimes_mem_Icc
      hB'_k hha (fun _ ↦ rfl) hs_fwd hs_τ hhint
  have hgrad_ne : gradient (fullPipeline B' B V) μ₀ ≠ 0 := by
    intro h0
    have hdf0 : dV.comp ((vrPersistenceFDeriv pairs (B' μ₀)).comp dB') = 0 := by
      have h1 : HasFDerivAt (fullPipeline B' B V)
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) μ₀ := by
        simpa [h0] using hfull_fderiv.differentiableAt.hasGradientAt.hasFDerivAt
      exact hfull_fderiv.unique h1
    have heval : (dV.comp ((vrPersistenceFDeriv pairs (B' μ₀)).comp dB')) μ₀ =
        -(diagramMaxPers (B (B' μ₀))) := by
      have hB'self : dB' μ₀ = B' μ₀ := by
        ext k i
        fin_cases i <;>
          simp [dB', B', trajectorySampleMap_apply, planarOscillatorTrajectory,
            euclideanMatrixCLM_apply, dotProduct, Fin.sum_univ_two] <;>
          ring
      have hdist_pt : ∀ k : Fin 1, (pairs k).HasDistinctPoints (B' μ₀) :=
        fun k ↦ hgp.hasDistinctPoints (hp_dist k)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hB'self,
        vrPersistenceFDeriv_apply, persistenceDirDeriv_self hdist_pt]
      change dV (B (B' μ₀)) = -diagramMaxPers (B (B' μ₀))
      rw [← hV_eq]
    have hcontra : -(diagramMaxPers (B (B' μ₀))) = 0 := by
      rw [← heval, hdf0, zero_apply]
    linarith
  have hgrad_at : HasGradientAt (fullPipeline B' B V)
      (gradient (fullPipeline B' B V) μ₀) μ₀ :=
    hfull_fderiv.differentiableAt.hasGradientAt
  let grad₀ := gradient (fullPipeline B' B V) μ₀
  let g := clipGrad 1 grad₀
  have hg_inner : 0 < ⟪g, grad₀⟫ := inner_clipGrad_self_pos zero_lt_one hgrad_ne
  have hg_cont : Continuous (fun η : ℝ ↦ -(η • g)) :=
    (continuous_id.smul continuous_const).neg
  have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hgrad_at
  have hbound : ∀ᶠ h : EuclideanSpace ℝ (Fin 2) in 𝓝 0,
      ‖fullPipeline B' B V (μ₀ + h) - fullPipeline B' B V μ₀ - ⟪grad₀, h⟫‖ ≤
        (1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1))) * ‖h‖ := by
    have hc_pos : 0 < 1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1)) := by positivity
    exact ho.def hc_pos
  have htend : Tendsto (fun η : ℝ ↦ -(η • g)) (𝓝 0) (𝓝 0) := by
    simpa using hg_cont.tendsto 0
  have hpull : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ‖fullPipeline B' B V (μ₀ + -(η • g)) - fullPipeline B' B V μ₀ - ⟪grad₀, -(η • g)⟫‖ ≤
        (1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1))) * ‖-(η • g)‖ :=
    (htend.mono_left nhdsWithin_le_nhds).eventually hbound
  rw [eventually_nhdsWithin_iff] at hpull
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hpull
  let η₀ : ℝ := min r₁ (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hr₁_pos (by norm_num)
  refine ⟨hode, hgp, hwB, hwD, hB_vr, hpers_pos, hbox, hha, hgrad_adj, hfull_fderiv, hgrad_ne,
    η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hdist : dist η 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_bound := hr₁ hdist hη_pos
  rw [← sub_eq_add_neg, inner_neg_right, inner_smul_right, real_inner_comm g grad₀,
    sub_neg_eq_add, Real.norm_eq_abs, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη_pos] at hη_bound
  have hupper : fullPipeline B' B V (μ₀ - η • g) - fullPipeline B' B V μ₀ + η * ⟪g, grad₀⟫ ≤
      (1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1))) * (η * ‖g‖) :=
    (le_abs_self _).trans hη_bound
  have hnorm_lt : ‖g‖ / (‖g‖ + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [norm_nonneg g]
  have hcoef : (1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1))) * (η * ‖g‖) < η * ⟪g, grad₀⟫ := by
    have hmul : (1 / 2 * (⟪g, grad₀⟫ / (‖g‖ + 1))) * (η * ‖g‖) =
        (η * ⟪g, grad₀⟫) * ((1 / 2) * (‖g‖ / (‖g‖ + 1))) := by ring
    rw [hmul]
    have hfrac : (1 / 2) * (‖g‖ / (‖g‖ + 1)) < 1 := by linarith
    have heta_g : 0 < η * ⟪g, grad₀⟫ := mul_pos hη_pos hg_inner
    nlinarith
  have hdec : fullPipeline B' B V (μ₀ - η • g) < fullPipeline B' B V μ₀ := by linarith
  have hgnorm : ‖g‖ ≤ 1 := norm_clipGrad_le zero_le_one grad₀
  have hbox1 : ∀ i : Fin 2, μMin i < (μ₀ - η • g) i ∧ (μ₀ - η • g) i < μMax i := by
    intro i
    have hgi : |g i| ≤ 1 := by
      have hle := PiLp.norm_apply_le g i
      rw [Real.norm_eq_abs] at hle
      exact hle.trans hgnorm
    have hη_half : η < 1 / 2 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hdisp : |η * g i| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hη_pos]
      nlinarith
    have hdisp_b := abs_lt.mp hdisp
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hmin0 : μMin 0 = 1 := by simp [μMin]
      have hmax0 : μMax 0 = 3 := by simp [μMax]
      have hval0 : (μ₀ - η • g) 0 = 2 - η * g 0 := by simp [μ₀]
      rw [hmin0, hmax0, hval0]
      exact ⟨by linarith [hdisp_b.2], by linarith [hdisp_b.1]⟩
    · have hmin1 : μMin 1 = 1 := by simp [μMin]
      have hmax1 : μMax 1 = 3 := by simp [μMax]
      have hval1 : (μ₀ - η • g) 1 = 2 - η * g 1 := by simp [μ₀]
      rw [hmin1, hmax1, hval1]
      exact ⟨by linarith [hdisp_b.2], by linarith [hdisp_b.1]⟩
  exact ⟨hdec, hbox1⟩

/-- **End-to-End Adam Parameter Navigation Step Witness**: at the benchmark parameter
`μ₀ = !₂[2, 2]` with `cfg = validationAdamParams` (`lr = 1/100, beta1 = 9/10, beta2 = 999/1000,
eps = 1/100000000`), learning-rate decay `γ = 99/100`, and gradient clip `cGrad = 1` applied to
`gradient (fullPipeline B' B V) μ₀` for the 1D loop attaching pair `(0, 3)` / `(1, 3)`,
`adamParamNavStep` from `AdamState.init μ₀.ofLp` produces a well-defined updated state `st₁` with
`st₁.step = 1` that nontrivially moves the parameters, satisfies the coordinatewise Adam overshoot
bound and `|st₁.params i - μ₀ i| < 1 / 100`, and stays strictly inside `(1, 3) × (1, 3)`. -/
theorem benchmark_adamParamNavStep_witness :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
    let μMin : Fin 2 → ℝ := ![1, 1]
    let μMax : Fin 2 → ℝ := ![3, 3]
    let B' : EuclideanSpace ℝ (Fin 2) → PointCloud 4 2 :=
      trajectorySampleMap planarOscillatorTrajectory benchmarkSampleTimes
    let pairs : Fin 1 → AttachingPair 4 := fun _ ↦ ⟨0, 3, 1, 3⟩
    let B : PointCloud 4 2 → Fin 1 → ℝ × ℝ := vrPersistencePairMap pairs
    let V : (Fin 1 → ℝ × ℝ) → ℝ := fun D ↦ -diagramMaxPers D
    let cfg : Optimization.AdamParams := validationAdamParams
    let st₀ : Optimization.AdamState (Fin 2) := Optimization.AdamState.init μ₀.ofLp
    let g₀ : EuclideanSpace ℝ (Fin 2) := gradient (fullPipeline B' B V) μ₀
    let st₁ : Optimization.AdamState (Fin 2) := adamParamNavStep cfg (99 / 100) 1 st₀ g₀
    cfg.IsAdmissible ∧
      st₁.step = 1 ∧
      st₁.params ≠ μ₀.ofLp ∧
      (∀ i : Fin 2,
        |st₁.params i - st₀.params i| ≤
          decayedLR cfg.lr (99 / 100) st₀.step *
            |Optimization.adamFirstMomentHat
              { lr := decayedLR cfg.lr (99 / 100) st₀.step
                beta1 := cfg.beta1
                beta2 := cfg.beta2
                eps := cfg.eps }
              st₁ i| / cfg.eps) ∧
      (∀ i : Fin 2, |st₁.params i - μ₀ i| < 1 / 100) ∧
      (∀ i : Fin 2, μMin i < st₁.params i ∧ st₁.params i < μMax i) := by
  intro μ₀ μMin μMax B' pairs B V cfg st₀ g₀ st₁
  have hcfg : cfg.IsAdmissible := validationAdamParams_isAdmissible
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hgrad_ne, _⟩ := exists_joint_pipeline_nonvacuity_witness
  have hg_ne : g₀ ≠ 0 := hgrad_ne
  have hcfg_eq : ({ lr := decayedLR cfg.lr (99 / 100) st₀.step
                    beta1 := cfg.beta1
                    beta2 := cfg.beta2
                    eps := cfg.eps } : Optimization.AdamParams) = cfg := by
    ext <;> simp [st₀]
  have hst₁_eq : st₁ = Optimization.adamStep cfg st₀ (clipGrad 1 g₀).ofLp := by
    rw [show st₁ = adamParamNavStep cfg (99 / 100) 1 st₀ g₀ from rfl,
      adamParamNavStep_def, hcfg_eq]
  have hclip_ne : clipGrad 1 g₀ ≠ 0 := by
    intro h0
    have hpos := inner_clipGrad_self_pos zero_lt_one hg_ne
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hmove : st₁.params ≠ μ₀.ofLp := by
    intro hpar
    have hofLp_ne : (clipGrad 1 g₀).ofLp ≠ 0 := by
      intro hz
      exact hclip_ne (WithLp.ofLp_injective 2 hz)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hofLp_ne
    have habs_eq : |st₁.params i - μ₀.ofLp i| =
        cfg.lr * |(clipGrad 1 g₀).ofLp i| / (|(clipGrad 1 g₀).ofLp i| + cfg.eps) := by
      rw [hst₁_eq]
      exact Optimization.abs_adamStep_init_params_sub cfg μ₀.ofLp (clipGrad 1 g₀).ofLp i hcfg
    have hpos_num : 0 < cfg.lr * |(clipGrad 1 g₀).ofLp i| :=
      mul_pos hcfg.lr_pos (abs_pos.mpr hi)
    have hpos_den : 0 < |(clipGrad 1 g₀).ofLp i| + cfg.eps :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) hcfg.eps_pos
    have hpos_step : 0 < |st₁.params i - μ₀.ofLp i| := by
      rw [habs_eq]
      exact div_pos hpos_num hpos_den
    rw [hpar, sub_self, abs_zero] at hpos_step
    exact lt_irrefl 0 hpos_step
  have hovershoot : ∀ i : Fin 2,
      |st₁.params i - st₀.params i| ≤
        decayedLR cfg.lr (99 / 100) st₀.step *
          |Optimization.adamFirstMomentHat
            { lr := decayedLR cfg.lr (99 / 100) st₀.step
              beta1 := cfg.beta1
              beta2 := cfg.beta2
              eps := cfg.eps }
            st₁ i| / cfg.eps :=
    fun i ↦ abs_adamParamNavStep_sub_le hcfg (by norm_num) 1 st₀ g₀ i
  have hlt100 : ∀ i : Fin 2, |st₁.params i - μ₀ i| < 1 / 100 := by
    intro i
    have hlt := Optimization.abs_adamStep_init_params_sub_lt cfg μ₀.ofLp
      (clipGrad 1 g₀).ofLp i hcfg
    rw [← hst₁_eq] at hlt
    exact hlt
  have hbox : ∀ i : Fin 2, μMin i < st₁.params i ∧ st₁.params i < μMax i := by
    intro i
    have hb := abs_lt.mp (hlt100 i)
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hmin0 : μMin 0 = 1 := by simp [μMin]
      have hmax0 : μMax 0 = 3 := by simp [μMax]
      have hμ0 : μ₀ 0 = 2 := by simp [μ₀]
      rw [hmin0, hmax0]
      rw [hμ0] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hmin1 : μMin 1 = 1 := by simp [μMin]
      have hmax1 : μMax 1 = 3 := by simp [μMax]
      have hμ1 : μ₀ 1 = 2 := by simp [μ₀]
      rw [hmin1, hmax1]
      rw [hμ1] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  exact ⟨hcfg, rfl, hmove, hovershoot, hlt100, hbox⟩

end JointBenchmark

end Papers.arxiv_2505_00782
