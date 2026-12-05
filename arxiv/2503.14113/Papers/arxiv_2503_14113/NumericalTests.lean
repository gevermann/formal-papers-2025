module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2503_14113.Microscopic
public import Papers.arxiv_2503_14113.SparseLyapunov

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Experiments and Non-Vacuity Witnesses

Formalizes the simulation parameters, Cucker--Smale attraction kernel properties, exponential
reference decay curves, and explicit analytical non-vacuity trajectories for the microscopic
full-control and leader-follower sparse-control models.

## Main declarations

- **Benchmark parameters and kernel properties**:
  - `Papers.arxiv_2503_14113.benchmarkPBar`
  - `Papers.arxiv_2503_14113.benchmarkTarget`
  - `Papers.arxiv_2503_14113.benchmarkGain`
  - `Papers.arxiv_2503_14113.benchmarkDt`
  - `Papers.arxiv_2503_14113.benchmarkHorizon`
  - `Papers.arxiv_2503_14113.benchmarkMicroAgents`
  - `Papers.arxiv_2503_14113.benchmarkMFParticles`
  - `Papers.arxiv_2503_14113.benchmarkMFSubsample`
  - `Papers.arxiv_2503_14113.benchmarkLFLeaders`
  - `Papers.arxiv_2503_14113.benchmarkLFFollowers`
  - `Papers.arxiv_2503_14113.benchmarkFollowerMass`
  - `Papers.arxiv_2503_14113.benchmarkLeaderMass`
  - `Papers.arxiv_2503_14113.benchmarkKernel_symmetric`
  - `Papers.arxiv_2503_14113.benchmarkKernel_posOffDiag`
  - `Papers.arxiv_2503_14113.benchmarkKernel_self`
  - `Papers.arxiv_2503_14113.benchmark_cond_decay`
  - `Papers.arxiv_2503_14113.benchmark_sharp_gain_condition`
- **Reference exponential decay rates**:
  - `Papers.arxiv_2503_14113.paperRefDecayRate`
  - `Papers.arxiv_2503_14113.benchmark_paperRefDecayRate_neg`
  - `Papers.arxiv_2503_14113.benchmark_fig4_paperRefDecayRate_neg`
  - `Papers.arxiv_2503_14113.benchmark_fig5_rate_strictMono`
  - `Papers.arxiv_2503_14113.benchmark_fig5_rate_one_fifth_lt_two_fifths`
  - `Papers.arxiv_2503_14113.benchmark_fig5_weights_neg`
- **Analytical non-vacuity witnesses**:
  - `Papers.arxiv_2503_14113.fullControlWitnessTraj`
  - `Papers.arxiv_2503_14113.isMicroFeedbackSol_fullControlWitnessTraj`
  - `Papers.arxiv_2503_14113.fullControlWitnessTraj_zero_ne_consensus`
  - `Papers.arxiv_2503_14113.prop_micro_full_control_witness`
  - `Papers.arxiv_2503_14113.sparseLFWitnessTraj`
  - `Papers.arxiv_2503_14113.isLeaderFollowerMicroSol_sparseLFWitnessTraj`
  - `Papers.arxiv_2503_14113.sparseLFWitnessTraj_zero_mem_Icc`
  - `Papers.arxiv_2503_14113.sparseLFWitnessTraj_lyapunov_zero_pos`
  - `Papers.arxiv_2503_14113.prop_micro_sparse_control_witness`

## Source correspondence

Formalizes Section 5 of `main.tex`
(`arXiv:2503.14113`):
- Benchmark Cucker--Smale attraction kernel, time step, horizon, target, gain, and particle
  counts (lines 758--781)
- Reference exponential decay rate `\beta = (4 \bar{p} - 2 |k|) \sqrt{\omega^F \omega^L} / 2` and
  monotone dependence on the single-leader weight `\omega^L` in Figures 4 and 5 (lines 839--861)
- Explicit closed-form analytical solutions verifying non-vacuity of Propositions
  `\ref{prop:micro_full_control}` and `\ref{prop:micro_sparse_control}` on the benchmark
  parameter regime

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2503_14113

/-! ### 1. Benchmark parameters and Cucker--Smale attraction kernel properties -/

section BenchmarkParameters

/-- Maximum attraction strength `0.04` used in the numerical simulations. -/
@[expose] def benchmarkPBar : ℝ := 4 / 100

/-- Definitional equality for `benchmarkPBar`. -/
theorem benchmarkPBar_def : benchmarkPBar = 4 / 100 := rfl

/-- Positivity of the benchmark maximum attraction strength `benchmarkPBar`. -/
theorem benchmarkPBar_pos : 0 < benchmarkPBar := by
  rw [benchmarkPBar_def]
  norm_num

/-- Target consensus state `1` used in the numerical simulations. -/
@[expose] def benchmarkTarget : ℝ := 1

/-- Definitional equality for `benchmarkTarget`. -/
theorem benchmarkTarget_def : benchmarkTarget = 1 := rfl

/-- Feedback control gain `-0.1` used in the numerical simulations. -/
@[expose] def benchmarkGain : ℝ := -(1 / 10)

/-- Definitional equality for `benchmarkGain`. -/
theorem benchmarkGain_def : benchmarkGain = -(1 / 10) := rfl

/-- Forward-Euler time step `0.01` used in the numerical simulations. -/
@[expose] def benchmarkDt : ℝ := 1 / 100

/-- Definitional equality for `benchmarkDt`. -/
theorem benchmarkDt_def : benchmarkDt = 1 / 100 := rfl

/-- Total simulation time horizon `400` used in the numerical simulations. -/
@[expose] def benchmarkHorizon : ℝ := 400

/-- Definitional equality for `benchmarkHorizon`. -/
theorem benchmarkHorizon_def : benchmarkHorizon = 400 := rfl

/-- Number of agents `50` in the purely microscopic simulations. -/
@[expose] def benchmarkMicroAgents : ℕ := 50

/-- Definitional equality for `benchmarkMicroAgents`. -/
theorem benchmarkMicroAgents_def : benchmarkMicroAgents = 50 := rfl

/-- Total Monte Carlo particle count `10000` in the mean-field simulations. -/
@[expose] def benchmarkMFParticles : ℕ := 10000

/-- Definitional equality for `benchmarkMFParticles`. -/
theorem benchmarkMFParticles_def : benchmarkMFParticles = 10000 := rfl

/-- Monte Carlo interaction subsample size `1000` in the mean-field simulations. -/
@[expose] def benchmarkMFSubsample : ℕ := 1000

/-- Definitional equality for `benchmarkMFSubsample`. -/
theorem benchmarkMFSubsample_def : benchmarkMFSubsample = 1000 := rfl

/-- Number of leaders `1` in the leader-follower simulations. -/
@[expose] def benchmarkLFLeaders : ℕ := 1

/-- Definitional equality for `benchmarkLFLeaders`. -/
theorem benchmarkLFLeaders_def : benchmarkLFLeaders = 1 := rfl

/-- Number of sampled followers `9999` in the leader-follower simulations. -/
@[expose] def benchmarkLFFollowers : ℕ := 9999

/-- Definitional equality for `benchmarkLFFollowers`. -/
theorem benchmarkLFFollowers_def : benchmarkLFFollowers = 9999 := rfl

/-- Total follower mass `0.9` in the leader-follower simulations. -/
@[expose] def benchmarkFollowerMass : ℝ := 9 / 10

/-- Definitional equality for `benchmarkFollowerMass`. -/
theorem benchmarkFollowerMass_def : benchmarkFollowerMass = 9 / 10 := rfl

/-- Total leader mass `0.1` in the leader-follower simulations. -/
@[expose] def benchmarkLeaderMass : ℝ := 1 / 10

/-- Definitional equality for `benchmarkLeaderMass`. -/
theorem benchmarkLeaderMass_def : benchmarkLeaderMass = 1 / 10 := rfl

/-- The benchmark follower and leader masses sum to `1`. -/
theorem benchmark_mass_add : benchmarkFollowerMass + benchmarkLeaderMass = 1 := by
  rw [benchmarkFollowerMass_def, benchmarkLeaderMass_def]
  norm_num

/-- The benchmark leader and follower particle counts sum to `benchmarkMFParticles`. -/
theorem benchmark_lf_total_agents :
    benchmarkLFLeaders + benchmarkLFFollowers = benchmarkMFParticles := by
  rw [benchmarkLFLeaders_def, benchmarkLFFollowers_def, benchmarkMFParticles_def]

/-- Symmetry of the benchmark Cucker--Smale attraction kernel. -/
theorem benchmarkKernel_symmetric :
    IsSymmetricKernel (cuckerSmaleAttractionKernel benchmarkPBar) :=
  isSymmetricKernel_cuckerSmaleAttractionKernel benchmarkPBar

/-- Nonnegativity and strict off-diagonal positivity of the benchmark Cucker--Smale attraction
kernel. -/
theorem benchmarkKernel_posOffDiag :
    IsPosOffDiagKernel (cuckerSmaleAttractionKernel benchmarkPBar) :=
  isPosOffDiagKernel_cuckerSmaleAttractionKernel benchmarkPBar_pos

/-- Diagonal evaluation of the benchmark Cucker--Smale attraction kernel at `benchmarkTarget`. -/
theorem benchmarkKernel_self :
    cuckerSmaleAttractionKernel benchmarkPBar benchmarkTarget benchmarkTarget = benchmarkPBar :=
  cuckerSmaleAttractionKernel_self benchmarkPBar benchmarkTarget

/-- The benchmark parameters satisfy `k < 0` and `2 * pBar < |k|`. -/
theorem benchmark_cond_decay :
    benchmarkGain < 0 ∧ 2 * benchmarkPBar < |benchmarkGain| := by
  rw [benchmarkGain_def, benchmarkPBar_def]
  norm_num

/-- The benchmark parameters satisfy the sharp quadratic exponential-decay gain condition
`(2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL`. -/
theorem benchmark_sharp_gain_condition :
    (2 * benchmarkPBar - |benchmarkGain|) ^ 2 * benchmarkFollowerMass <
      4 * benchmarkPBar * |benchmarkGain| * benchmarkLeaderMass := by
  rw [benchmarkPBar_def, benchmarkGain_def, benchmarkFollowerMass_def, benchmarkLeaderMass_def]
  norm_num

end BenchmarkParameters

/-! ### 2. Reference exponential decay curves -/

section ReferenceDecayCurves

/-- Reference exponential decay exponent `(4 * pBar - 2 * |k|) * (Real.sqrt (ωF * ωL) / 2)`
plotted in the leader-follower numerical experiments. -/
@[expose] def paperRefDecayRate (pBar k ωF ωL : ℝ) : ℝ :=
  (4 * pBar - 2 * |k|) * (Real.sqrt (ωF * ωL) / 2)

/-- Definitional equality for `paperRefDecayRate`. -/
theorem paperRefDecayRate_def :
    paperRefDecayRate = fun pBar k ωF ωL ↦ (4 * pBar - 2 * |k|) * (Real.sqrt (ωF * ωL) / 2) :=
  rfl

/-- Evaluation of `paperRefDecayRate`. -/
@[simp]
theorem paperRefDecayRate_apply (pBar k ωF ωL : ℝ) :
    paperRefDecayRate pBar k ωF ωL = (4 * pBar - 2 * |k|) * (Real.sqrt (ωF * ωL) / 2) :=
  rfl

/-- For any positive weights `ωF, ωL > 0`, the benchmark reference decay exponent
`paperRefDecayRate benchmarkPBar benchmarkGain ωF ωL` is strictly negative. -/
theorem benchmark_paperRefDecayRate_neg {ωF ωL : ℝ} (hωF : 0 < ωF) (hωL : 0 < ωL) :
    paperRefDecayRate benchmarkPBar benchmarkGain ωF ωL < 0 := by
  rw [paperRefDecayRate_apply]
  have hcoef : 4 * benchmarkPBar - 2 * |benchmarkGain| < 0 := by
    rw [benchmarkPBar_def, benchmarkGain_def]
    norm_num
  have hsqrt : 0 < Real.sqrt (ωF * ωL) / 2 :=
    half_pos (Real.sqrt_pos.mpr (mul_pos hωF hωL))
  exact mul_neg_of_neg_of_pos hcoef hsqrt

/-- The benchmark reference decay exponent is strictly negative for the per-agent weights
`ωF = benchmarkFollowerMass / benchmarkLFFollowers` and
`ωL = benchmarkLeaderMass / benchmarkLFLeaders`. -/
theorem benchmark_fig4_paperRefDecayRate_neg :
    paperRefDecayRate benchmarkPBar benchmarkGain
      (benchmarkFollowerMass / (benchmarkLFFollowers : ℝ))
      (benchmarkLeaderMass / (benchmarkLFLeaders : ℝ)) < 0 := by
  refine benchmark_paperRefDecayRate_neg ?_ ?_
  · rw [benchmarkFollowerMass_def, benchmarkLFFollowers_def]
    norm_num
  · rw [benchmarkLeaderMass_def, benchmarkLFLeaders_def]
    norm_num

/-- On `(0, 1 / 2]`, the magnitude `|paperRefDecayRate benchmarkPBar benchmarkGain (1 - ωL) ωL|`
is strictly increasing in the single-leader weight `ωL`. -/
theorem benchmark_fig5_rate_strictMono :
    StrictMonoOn
      (fun ωL : ℝ ↦ |paperRefDecayRate benchmarkPBar benchmarkGain (1 - ωL) ωL|)
      (Set.Ioc 0 (1 / 2)) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  dsimp only
  have habs_eq :
      ∀ ω : ℝ, 0 < ω → ω ≤ 1 / 2 →
        |paperRefDecayRate benchmarkPBar benchmarkGain (1 - ω) ω| =
          (1 / 50) * Real.sqrt ((1 - ω) * ω) := by
    intro ω h0 hhalf
    rw [paperRefDecayRate_apply, benchmarkPBar_def, benchmarkGain_def]
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 - ω) * ω) := Real.sqrt_nonneg _
    have hsimp :
        (4 * (4 / 100 : ℝ) - 2 * |-(1 / 10 : ℝ)|) * (Real.sqrt ((1 - ω) * ω) / 2) =
          -((1 / 50) * Real.sqrt ((1 - ω) * ω)) := by
      norm_num
      ring
    rw [hsimp, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs_eq ω₁ hω₁.1 hω₁.2, habs_eq ω₂ hω₂.1 hω₂.2]
  have hprod_lt : (1 - ω₁) * ω₁ < (1 - ω₂) * ω₂ := by
    have h1 : 0 < ω₂ - ω₁ := sub_pos.mpr hlt
    have h2 : 0 < 1 - (ω₁ + ω₂) := by linarith [hω₁.2, hω₂.2, hlt]
    nlinarith
  have hprod_nonneg : 0 ≤ (1 - ω₁) * ω₁ := mul_nonneg (by linarith [hω₁.2]) hω₁.1.le
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hprod_nonneg hprod_lt) (by norm_num)

/-- Increasing the single-leader weight from `1 / 5` to `2 / 5` strictly increases the benchmark
reference decay rate magnitude. -/
theorem benchmark_fig5_rate_one_fifth_lt_two_fifths :
    |paperRefDecayRate benchmarkPBar benchmarkGain (1 - 1 / 5) (1 / 5)| <
      |paperRefDecayRate benchmarkPBar benchmarkGain (1 - 2 / 5) (2 / 5)| :=
  benchmark_fig5_rate_strictMono
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- For every single-leader weight `ωL ∈ {1 / 5, 2 / 5, 3 / 5, 4 / 5}` with follower weight
`ωF = 1 - ωL`, the benchmark reference decay exponent is strictly negative. -/
theorem benchmark_fig5_weights_neg :
    ∀ ωL ∈ ({1 / 5, 2 / 5, 3 / 5, 4 / 5} : Set ℝ),
      paperRefDecayRate benchmarkPBar benchmarkGain (1 - ωL) ωL < 0 := by
  intro ωL hωL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hωL
  rcases hωL with rfl | rfl | rfl | rfl <;>
    exact benchmark_paperRefDecayRate_neg (by norm_num) (by norm_num)

end ReferenceDecayCurves

/-! ### 3. Analytical non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Explicit two-agent closed-loop full-control trajectory starting at `(2, 4)` for the constant
kernel `fun _ _ ↦ benchmarkPBar`, target `benchmarkTarget`, and gain `benchmarkGain`. -/
@[expose] def fullControlWitnessTraj (t : ℝ) (i : Fin 2) : ℝ :=
  benchmarkTarget + ((if i = 0 then (2 : ℝ) else 4) - 3) * Real.exp (-benchmarkPBar * t) +
    2 * Real.exp (benchmarkGain * t)

/-- Definitional equality for `fullControlWitnessTraj`. -/
theorem fullControlWitnessTraj_def :
    fullControlWitnessTraj = fun t i ↦
      benchmarkTarget + ((if i = 0 then (2 : ℝ) else 4) - 3) * Real.exp (-benchmarkPBar * t) +
        2 * Real.exp (benchmarkGain * t) :=
  rfl

/-- Pointwise evaluation of `fullControlWitnessTraj`. -/
@[simp]
theorem fullControlWitnessTraj_apply (t : ℝ) (i : Fin 2) :
    fullControlWitnessTraj t i =
      benchmarkTarget + ((if i = 0 then (2 : ℝ) else 4) - 3) * Real.exp (-benchmarkPBar * t) +
        2 * Real.exp (benchmarkGain * t) :=
  rfl

private lemma hasDerivAt_fullControlWitnessTraj (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ fullControlWitnessTraj s i)
      (((if i = 0 then (2 : ℝ) else 4) - 3) * (-benchmarkPBar * Real.exp (-benchmarkPBar * t)) +
        2 * (benchmarkGain * Real.exp (benchmarkGain * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -benchmarkPBar * s) (-benchmarkPBar) t := by
    simpa using (hasDerivAt_id t).const_mul (-benchmarkPBar)
  have h2 : HasDerivAt (fun s : ℝ ↦ benchmarkGain * s) benchmarkGain t := by
    simpa using (hasDerivAt_id t).const_mul benchmarkGain
  have he1 :
      HasDerivAt (fun s : ℝ ↦ ((if i = 0 then (2 : ℝ) else 4) - 3) * Real.exp (-benchmarkPBar * s))
        (((if i = 0 then (2 : ℝ) else 4) - 3) *
          (Real.exp (-benchmarkPBar * t) * (-benchmarkPBar))) t :=
    (h1.exp).const_mul _
  have he2 :
      HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (benchmarkGain * s))
        (2 * (Real.exp (benchmarkGain * t) * benchmarkGain)) t :=
    (h2.exp).const_mul 2
  convert (hasDerivAt_const t benchmarkTarget).fun_add (he1.fun_add he2) using 1
  · ext s
    rw [fullControlWitnessTraj_apply]
    ring
  · ring

/-- `fullControlWitnessTraj` is a global closed-loop full-control microscopic solution for the
constant kernel `fun _ _ ↦ benchmarkPBar`, gain `benchmarkGain`, and target `benchmarkTarget`. -/
theorem isMicroFeedbackSol_fullControlWitnessTraj :
    IsMicroFeedbackSol (fun _ _ ↦ benchmarkPBar) 2 (fun _ ↦ 1) benchmarkGain benchmarkTarget
      fullControlWitnessTraj := by
  intro t i
  have hode := hasDerivAt_fullControlWitnessTraj t i
  have hrhs :
      interactionField (fun _ _ ↦ benchmarkPBar) 2 (fullControlWitnessTraj t) i +
          (1 : ℝ) * meanFeedback 2 benchmarkGain benchmarkTarget (fullControlWitnessTraj t) =
        ((if i = 0 then (2 : ℝ) else 4) - 3) * (-benchmarkPBar * Real.exp (-benchmarkPBar * t)) +
          2 * (benchmarkGain * Real.exp (benchmarkGain * t)) := by
    rw [interactionField_const_kernel, meanFeedback_eq_sum_sub (by decide : 0 < 2)]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
          fullControlWitnessTraj_apply, ↓reduceIte, one_ne_zero]
        norm_num
        ring
  exact hrhs ▸ hode

/-- At `t = 0`, `fullControlWitnessTraj 0` is distinct from `consensusState 2 benchmarkTarget`. -/
theorem fullControlWitnessTraj_zero_ne_consensus :
    fullControlWitnessTraj 0 ≠ consensusState 2 benchmarkTarget := by
  intro h
  have h0 := congrFun h 0
  simp only [fullControlWitnessTraj_apply, ↓reduceIte, mul_zero, Real.exp_zero,
    consensusState_apply] at h0
  linarith

/-- Joint non-vacuity witness for `prop_micro_full_control` on the benchmark parameters: at `t = 0`,
`microLyapunov 2 benchmarkTarget (fullControlWitnessTraj s)` has strictly negative derivative. -/
theorem prop_micro_full_control_witness :
    (∃ L' < 0,
      HasDerivAt (fun s ↦ microLyapunov 2 benchmarkTarget (fullControlWitnessTraj s)) L' 0) ∧
      deriv (fun s ↦ microLyapunov 2 benchmarkTarget (fullControlWitnessTraj s)) 0 < 0 :=
  prop_micro_full_control
    (fun _ _ ↦ rfl)
    ⟨fun _ _ ↦ benchmarkPBar_pos.le, fun _ _ _ ↦ benchmarkPBar_pos⟩
    (by decide : 0 < 2)
    benchmark_cond_decay.1
    isMicroFeedbackSol_fullControlWitnessTraj
    fullControlWitnessTraj_zero_ne_consensus

/-- Explicit two-agent leader-follower sparse-control trajectory for follower `{0}`, leader `{1}`,
masses `benchmarkFollowerMass = 9 / 10` and `benchmarkLeaderMass = 1 / 10`, constant kernel
`fun _ _ ↦ benchmarkPBar`, target `benchmarkTarget`, and gain `benchmarkGain`. -/
@[expose] def sparseLFWitnessTraj (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then
    benchmarkTarget + 4 * Real.exp (-(1 / 100 : ℝ) * t) - Real.exp (-(1 / 25 : ℝ) * t)
  else
    benchmarkTarget - 6 * Real.exp (-(1 / 100 : ℝ) * t) + 9 * Real.exp (-(1 / 25 : ℝ) * t)

/-- Definitional equality for `sparseLFWitnessTraj`. -/
theorem sparseLFWitnessTraj_def :
    sparseLFWitnessTraj = fun t i ↦
      if i = 0 then
        benchmarkTarget + 4 * Real.exp (-(1 / 100 : ℝ) * t) - Real.exp (-(1 / 25 : ℝ) * t)
      else
        benchmarkTarget - 6 * Real.exp (-(1 / 100 : ℝ) * t) + 9 * Real.exp (-(1 / 25 : ℝ) * t) :=
  rfl

/-- Follower-coordinate evaluation of `sparseLFWitnessTraj`. -/
@[simp]
theorem sparseLFWitnessTraj_apply_zero (t : ℝ) :
    sparseLFWitnessTraj t 0 =
      benchmarkTarget + 4 * Real.exp (-(1 / 100 : ℝ) * t) - Real.exp (-(1 / 25 : ℝ) * t) :=
  rfl

/-- Leader-coordinate evaluation of `sparseLFWitnessTraj`. -/
@[simp]
theorem sparseLFWitnessTraj_apply_one (t : ℝ) :
    sparseLFWitnessTraj t 1 =
      benchmarkTarget - 6 * Real.exp (-(1 / 100 : ℝ) * t) + 9 * Real.exp (-(1 / 25 : ℝ) * t) :=
  rfl

private lemma hasDerivAt_sparseLFWitnessTraj_zero (t : ℝ) :
    HasDerivAt (fun s ↦ sparseLFWitnessTraj s 0)
      (-(1 / 25 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) +
        (1 / 25 : ℝ) * Real.exp (-(1 / 25 : ℝ) * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 100 : ℝ) * s) (-(1 / 100 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 100 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ -(1 / 25 : ℝ) * s) (-(1 / 25 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 25 : ℝ))
  have he1 :
      HasDerivAt (fun s : ℝ ↦ 4 * Real.exp (-(1 / 100 : ℝ) * s))
        (4 * (Real.exp (-(1 / 100 : ℝ) * t) * (-(1 / 100 : ℝ)))) t :=
    (h1.exp).const_mul 4
  have he2 :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 25 : ℝ) * s))
        (Real.exp (-(1 / 25 : ℝ) * t) * (-(1 / 25 : ℝ))) t :=
    h2.exp
  convert ((hasDerivAt_const t benchmarkTarget).fun_add he1).fun_sub he2 using 1
  · ext s
    rfl
  · ring

private lemma hasDerivAt_sparseLFWitnessTraj_one (t : ℝ) :
    HasDerivAt (fun s ↦ sparseLFWitnessTraj s 1)
      ((3 / 50 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) -
        (9 / 25 : ℝ) * Real.exp (-(1 / 25 : ℝ) * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 100 : ℝ) * s) (-(1 / 100 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 100 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ -(1 / 25 : ℝ) * s) (-(1 / 25 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 25 : ℝ))
  have he1 :
      HasDerivAt (fun s : ℝ ↦ 6 * Real.exp (-(1 / 100 : ℝ) * s))
        (6 * (Real.exp (-(1 / 100 : ℝ) * t) * (-(1 / 100 : ℝ)))) t :=
    (h1.exp).const_mul 6
  have he2 :
      HasDerivAt (fun s : ℝ ↦ 9 * Real.exp (-(1 / 25 : ℝ) * s))
        (9 * (Real.exp (-(1 / 25 : ℝ) * t) * (-(1 / 25 : ℝ)))) t :=
    (h2.exp).const_mul 9
  convert ((hasDerivAt_const t benchmarkTarget).fun_sub he1).fun_add he2 using 1
  · ext s
    rfl
  · ring

/-- `sparseLFWitnessTraj` is a global microscopic leader-follower solution for follower `{0}`,
leader `{1}`, masses `benchmarkFollowerMass` and `benchmarkLeaderMass`, constant kernel
`fun _ _ ↦ benchmarkPBar`, gain `benchmarkGain`, and target `benchmarkTarget`. -/
theorem isLeaderFollowerMicroSol_sparseLFWitnessTraj :
    IsLeaderFollowerMicroSol (fun _ _ ↦ benchmarkPBar) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) benchmarkFollowerMass benchmarkLeaderMass benchmarkGain
      benchmarkTarget sparseLFWitnessTraj := by
  refine ⟨fun t i hi ↦ ?_, fun t i hi ↦ ?_⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    have hrhs :
        benchmarkFollowerMass *
              ∑ j ∈ ({0} : Finset (Fin 2)),
                benchmarkPBar * (sparseLFWitnessTraj t j - sparseLFWitnessTraj t 0) +
            benchmarkLeaderMass *
              ∑ j ∈ ({1} : Finset (Fin 2)),
                benchmarkPBar * (sparseLFWitnessTraj t j - sparseLFWitnessTraj t 0) =
          -(1 / 25 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) +
            (1 / 25 : ℝ) * Real.exp (-(1 / 25 : ℝ) * t) := by
      simp only [Finset.sum_singleton, sparseLFWitnessTraj_apply_zero,
        sparseLFWitnessTraj_apply_one, benchmarkFollowerMass_def, benchmarkLeaderMass_def,
        benchmarkPBar_def]
      ring
    exact hrhs ▸ hasDerivAt_sparseLFWitnessTraj_zero t
  · rw [Finset.mem_singleton] at hi
    subst hi
    have hrhs :
        benchmarkFollowerMass *
              ∑ j ∈ ({0} : Finset (Fin 2)),
                benchmarkPBar * (sparseLFWitnessTraj t j - sparseLFWitnessTraj t 1) +
            benchmarkLeaderMass *
              ∑ j ∈ ({1} : Finset (Fin 2)),
                benchmarkPBar * (sparseLFWitnessTraj t j - sparseLFWitnessTraj t 1) +
            benchmarkGain *
              (benchmarkFollowerMass *
                  ∑ j ∈ ({0} : Finset (Fin 2)), (sparseLFWitnessTraj t j - benchmarkTarget) +
                benchmarkLeaderMass *
                  ∑ j ∈ ({1} : Finset (Fin 2)), (sparseLFWitnessTraj t j - benchmarkTarget)) =
          (3 / 50 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) -
            (9 / 25 : ℝ) * Real.exp (-(1 / 25 : ℝ) * t) := by
      simp only [Finset.sum_singleton, sparseLFWitnessTraj_apply_zero,
        sparseLFWitnessTraj_apply_one, benchmarkFollowerMass_def, benchmarkLeaderMass_def,
        benchmarkPBar_def, benchmarkGain_def]
      ring
    exact hrhs ▸ hasDerivAt_sparseLFWitnessTraj_one t

/-- At `t = 0`, both agents of `sparseLFWitnessTraj 0` lie in the benchmark initialization interval
`[2, 5]`. -/
theorem sparseLFWitnessTraj_zero_mem_Icc :
    ∀ i : Fin 2, sparseLFWitnessTraj 0 i ∈ Set.Icc (2 : ℝ) 5 := by
  intro i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sparseLFWitnessTraj_apply_zero,
        sparseLFWitnessTraj_apply_one, mul_zero, Real.exp_zero, benchmarkTarget_def, Set.mem_Icc]
      constructor <;> norm_num

/-- At `t = 0`, the total leader-follower Lyapunov functional along `sparseLFWitnessTraj` is
strictly positive. -/
theorem sparseLFWitnessTraj_lyapunov_zero_pos :
    0 <
      followerLyapunov ({0} : Finset (Fin 2)) benchmarkFollowerMass benchmarkTarget
          (sparseLFWitnessTraj 0) +
        leaderLyapunov ({1} : Finset (Fin 2)) benchmarkLeaderMass benchmarkTarget
          (sparseLFWitnessTraj 0) := by
  rw [followerLyapunov_def, leaderLyapunov_def]
  simp only [Finset.sum_singleton, sparseLFWitnessTraj_apply_zero, sparseLFWitnessTraj_apply_one,
    mul_zero, Real.exp_zero, benchmarkFollowerMass_def, benchmarkLeaderMass_def,
    benchmarkTarget_def]
  norm_num

/-- Joint non-vacuity witness for `prop_micro_sparse_control` on the benchmark parameters: there
exists an exponential decay rate `β < 0` bounding the derivative of the total microscopic
leader-follower Lyapunov functional everywhere along `sparseLFWitnessTraj`. -/
theorem prop_micro_sparse_control_witness :
    ∃ β < 0, ∀ t : ℝ,
      HasDerivAt
        (fun s ↦
          followerLyapunov ({0} : Finset (Fin 2)) benchmarkFollowerMass benchmarkTarget
              (sparseLFWitnessTraj s) +
            leaderLyapunov ({1} : Finset (Fin 2)) benchmarkLeaderMass benchmarkTarget
              (sparseLFWitnessTraj s))
        (deriv
          (fun s ↦
            followerLyapunov ({0} : Finset (Fin 2)) benchmarkFollowerMass benchmarkTarget
                (sparseLFWitnessTraj s) +
              leaderLyapunov ({1} : Finset (Fin 2)) benchmarkLeaderMass benchmarkTarget
                (sparseLFWitnessTraj s)) t) t ∧
      deriv
        (fun s ↦
          followerLyapunov ({0} : Finset (Fin 2)) benchmarkFollowerMass benchmarkTarget
              (sparseLFWitnessTraj s) +
            leaderLyapunov ({1} : Finset (Fin 2)) benchmarkLeaderMass benchmarkTarget
              (sparseLFWitnessTraj s)) t ≤
        β *
          (followerLyapunov ({0} : Finset (Fin 2)) benchmarkFollowerMass benchmarkTarget
              (sparseLFWitnessTraj t) +
            leaderLyapunov ({1} : Finset (Fin 2)) benchmarkLeaderMass benchmarkTarget
              (sparseLFWitnessTraj t)) := by
  have hgain :
      (2 * benchmarkPBar - |benchmarkGain|) ^ 2 *
          (benchmarkFollowerMass * (({0} : Finset (Fin 2)).card : ℝ)) <
        4 * benchmarkPBar * |benchmarkGain| *
          (benchmarkLeaderMass * (({1} : Finset (Fin 2)).card : ℝ)) := by
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using benchmark_sharp_gain_condition
  exact prop_micro_sparse_control
    (fun _ _ ↦ rfl)
    ⟨fun _ _ ↦ benchmarkPBar_pos.le, fun _ _ _ ↦ benchmarkPBar_pos⟩
    rfl
    (Finset.singleton_nonempty 0)
    (Finset.singleton_nonempty 1)
    (by rw [benchmarkFollowerMass_def]; norm_num)
    (by rw [benchmarkLeaderMass_def]; norm_num)
    benchmark_cond_decay.1
    hgain
    isLeaderFollowerMicroSol_sparseLFWitnessTraj

end NonVacuityWitnesses

end Papers.arxiv_2503_14113
