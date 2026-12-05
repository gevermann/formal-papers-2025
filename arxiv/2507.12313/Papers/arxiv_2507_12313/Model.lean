module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhanker Howlader, Sayantan Mondal,
   Prasenjit Das, "Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble
   Particle in a Shear-Thickening Medium", arXiv:2507.12313 (v1),
   https://arxiv.org/abs/2507.12313v1, DOI: https://doi.org/10.1103/sy7f-7mn4. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_12313/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inertial Run-and-Tumble Particle Model and Fokker–Planck Reduction

Definitions and foundational dynamical and PDE reductions for an athermal inertial
run-and-tumble particle in a one-dimensional shear-thickening medium (`arXiv:2507.12313v1`,
Section 2, Subsection 2a, Subsection 2c, Section 3, and Section 4).

## Main declarations

* `dimensionalLangevinRHS`, `dichotomousAutocorr`, `nondimTime`, `nondimVel`,
  `scaledStrength`, `scaledFlipRate`, `nondimensionalize_langevin`,
  `nondimensionalize_autocorr`: dimensional and nondimensional velocity dynamics and
  symmetric dichotomous noise autocorrelation.
* `maxVelocity`, `deterministicVelRHS`, `deterministic_velocity_confined`: deterministic
  attractors `±arctan sigma` and positive invariance of `[-maxVelocity sigma, maxVelocity sigma]`
  inside `(-π / 2, π / 2)`.
* `fpPlusOperator`, `fpMinusOperator`, `fpSumOperator`, `fpDiffOperator`,
  `steadyFpSumOperator`, `steadyFpDiffOperator`, `fp_sum_diff_equivalence`,
  `steady_state_flux_constant`, `steady_state_U_eq`, `steady_state_ode`: two-state
  Fokker–Planck equations and steady-state ODE reduction.
* `unnormSteadyStateDist`, `normalizationConst`, `steadyStateDist`, `boundaryExponent`,
  `effectivePotential`, `effectiveDiffusionCoeff`, `eulerVelStep`, `eulerPosStep`,
  `flipTransitionProb`, `steadyStateMeanSqVel`, `cubicMaxVelocity`,
  `cubicSteadyStateDist`: closed-form steady-state density, quadrature diffusion formula,
  Euler discretization, and cubic shear-thickening model.

## Source correspondence

* `main.tex`, Section `sec2` (`apeqn1`–`apeqn4`):
  dimensional and nondimensional Langevin equations, dichotomous autocorrelation, and
  deterministic velocity bounds.
* `main.tex`, Subsection `2a` (`apeqn5`–`apeqn18`):
  two-state Fokker–Planck system, sum/difference reformulation, zero-flux relation, and
  steady-state ODE.
* `main.tex`, Subsection `sec2c`, Section `sec3`, and Section
  `sec4` (`apeqn27`–`apeqn41`): effective potential, Lindner diffusion quadrature, Euler
  discretization, and cubic shear-thickening model.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_12313

open MeasureTheory Set

/-! ### Dimensional and nondimensional Langevin model -/

/-- Right-hand side of the one-dimensional dimensional Langevin equation
`m * dv/dt = -A * tan(v / a) + ξ` for an inertial particle of mass `m` in a tangent-type
shear-thickening medium with drag amplitude `A` and characteristic velocity scale `a`. -/
noncomputable def dimensionalLangevinRHS (m A a v ξ : ℝ) : ℝ :=
  (-A * Real.tan (v / a) + ξ) / m

/-- Equation-defining unfolding lemma for `dimensionalLangevinRHS`. -/
theorem dimensionalLangevinRHS_def (m A a v ξ : ℝ) :
    dimensionalLangevinRHS m A a v ξ = (-A * Real.tan (v / a) + ξ) / m := rfl

/-- Two-time autocorrelation function `ν² * exp(-2 * Γ * |t - t'|)` of symmetric dichotomous
noise switching between `±ν` at uniform transition rate `Γ`. -/
noncomputable def dichotomousAutocorr (ν Γ t t' : ℝ) : ℝ :=
  ν ^ 2 * Real.exp (-2 * Γ * |t - t'|)

/-- Equation-defining unfolding lemma for `dichotomousAutocorr`. -/
theorem dichotomousAutocorr_def (ν Γ t t' : ℝ) :
    dichotomousAutocorr ν Γ t t' = ν ^ 2 * Real.exp (-2 * Γ * |t - t'|) := rfl

/-- Symmetry of the dichotomous noise autocorrelation under exchanging `t` and `t'`. -/
theorem dichotomousAutocorr_symm (ν Γ t t' : ℝ) :
    dichotomousAutocorr ν Γ t' t = dichotomousAutocorr ν Γ t t' := by
  simp only [dichotomousAutocorr_def, abs_sub_comm]

/-- Equal-time variance `ν²` of the symmetric dichotomous noise. -/
@[simp]
theorem dichotomousAutocorr_self (ν Γ t : ℝ) :
    dichotomousAutocorr ν Γ t t = ν ^ 2 := by
  simp [dichotomousAutocorr_def]

/-- Nonnegativity of the dichotomous noise autocorrelation function. -/
theorem dichotomousAutocorr_nonneg (ν Γ t t' : ℝ) :
    0 ≤ dichotomousAutocorr ν Γ t t' := by
  rw [dichotomousAutocorr_def]
  exact mul_nonneg (sq_nonneg ν) (Real.exp_nonneg _)

/-- Dimensional time `t = (m * a / A) * t'` expressed in terms of dimensionless time `t'`. -/
noncomputable def nondimTime (m A a t' : ℝ) : ℝ :=
  (m * a / A) * t'

/-- Equation-defining unfolding lemma for `nondimTime`. -/
theorem nondimTime_def (m A a t' : ℝ) :
    nondimTime m A a t' = (m * a / A) * t' := rfl

/-- Dimensional velocity `v = a * v'` expressed in terms of dimensionless velocity `v'`. -/
def nondimVel (a v' : ℝ) : ℝ :=
  a * v'

/-- Equation-defining unfolding lemma for `nondimVel`. -/
theorem nondimVel_def (a v' : ℝ) :
    nondimVel a v' = a * v' := rfl

/-- Dimensionless active force amplitude `sigma = ν / A`. -/
noncomputable def scaledStrength (A ν : ℝ) : ℝ :=
  ν / A

/-- Equation-defining unfolding lemma for `scaledStrength`. -/
theorem scaledStrength_def (A ν : ℝ) :
    scaledStrength A ν = ν / A := rfl

/-- Dimensionless active force flipping rate `lam = m * a * Γ / A`. -/
noncomputable def scaledFlipRate (m A a Γ : ℝ) : ℝ :=
  (m * a * Γ) / A

/-- Equation-defining unfolding lemma for `scaledFlipRate`. -/
theorem scaledFlipRate_def (m A a Γ : ℝ) :
    scaledFlipRate m A a Γ = (m * a * Γ) / A := rfl

/-- Nondimensionalization of the one-dimensional dimensional Langevin velocity equation:
if `v(t)` satisfies `dv/dt = (-A * tan(v/a) + ξ(t)) / m` at `t = (m * a / A) * t'`, then the
rescaled velocity `v'(t') = v((m * a / A) * t') / a` satisfies
`dv'/dt' = -tan(v'(t')) + ξ((m * a / A) * t') / A`. -/
theorem nondimensionalize_langevin {m A a t' : ℝ} (hm : 0 < m) (hA : 0 < A) (ha : 0 < a)
    {v ξ : ℝ → ℝ}
    (hv : HasDerivAt v (dimensionalLangevinRHS m A a (v (nondimTime m A a t'))
      (ξ (nondimTime m A a t'))) (nondimTime m A a t')) :
    HasDerivAt (fun s ↦ v (nondimTime m A a s) / a)
      (-Real.tan (v (nondimTime m A a t') / a) + ξ (nondimTime m A a t') / A) t' := by
  have hlin : HasDerivAt (fun s ↦ (m * a / A) * s) (m * a / A) t' := by
    simpa using (hasDerivAt_id t').const_mul (m * a / A)
  have hcomp : HasDerivAt (fun s ↦ v (nondimTime m A a s))
      (dimensionalLangevinRHS m A a (v (nondimTime m A a t'))
        (ξ (nondimTime m A a t')) * (m * a / A)) t' :=
    hv.comp t' hlin
  have hdiv : HasDerivAt (fun s ↦ v (nondimTime m A a s) / a)
      ((dimensionalLangevinRHS m A a (v (nondimTime m A a t'))
        (ξ (nondimTime m A a t')) * (m * a / A)) / a) t' :=
    hcomp.div_const a
  convert hdiv using 1
  rw [dimensionalLangevinRHS_def]
  have hm0 : m ≠ 0 := hm.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [hm0, hA0, ha0]

/-- Nondimensionalization of the dichotomous noise autocorrelation function under the time
rescaling `t = (m * a / A) * t'` and noise scaling `η(t') = ξ(t) / A`. -/
theorem nondimensionalize_autocorr {m A a ν Γ t' s' : ℝ} (hm : 0 ≤ m) (hA : 0 < A) (ha : 0 ≤ a) :
    dichotomousAutocorr ν Γ (nondimTime m A a t') (nondimTime m A a s') / A ^ 2 =
      dichotomousAutocorr (scaledStrength A ν) (scaledFlipRate m A a Γ) t' s' := by
  rw [dichotomousAutocorr_def, dichotomousAutocorr_def, nondimTime_def, nondimTime_def,
    scaledStrength_def, scaledFlipRate_def]
  have hscale_nonneg : 0 ≤ m * a / A := div_nonneg (mul_nonneg hm ha) hA.le
  have habs : |(m * a / A) * t' - (m * a / A) * s'| = (m * a / A) * |t' - s'| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hscale_nonneg]
  rw [habs, div_pow]
  have hA0 : A ≠ 0 := hA.ne'
  have hexp : -2 * Γ * ((m * a / A) * |t' - s'|) = -2 * (m * a * Γ / A) * |t' - s'| := by
    field_simp [hA0]
  rw [hexp]
  ring

/-! ### Deterministic velocity fixed points and confinement -/

/-- Maximum attainable velocity magnitude `v_m = arctan sigma` in the tangent shear-thickening
medium for dimensionless active force amplitude `sigma > 0`. -/
noncomputable def maxVelocity (sigma : ℝ) : ℝ :=
  Real.arctan sigma

/-- Equation-defining unfolding lemma for `maxVelocity`. -/
theorem maxVelocity_def (sigma : ℝ) :
    maxVelocity sigma = Real.arctan sigma := rfl

/-- Positivity of `maxVelocity sigma` when `0 < sigma`. -/
theorem maxVelocity_pos {sigma : ℝ} (hsigma : 0 < sigma) :
    0 < maxVelocity sigma := by
  rw [maxVelocity_def, Real.arctan_pos]
  exact hsigma

/-- Strict upper bound `maxVelocity sigma < π / 2`. -/
theorem maxVelocity_lt_half_pi (sigma : ℝ) :
    maxVelocity sigma < Real.pi / 2 := by
  rw [maxVelocity_def]
  exact Real.arctan_lt_pi_div_two sigma

/-- Strict lower bound `-(π / 2) < -maxVelocity sigma`. -/
theorem neg_half_pi_lt_neg_maxVelocity (sigma : ℝ) :
    -(Real.pi / 2) < -maxVelocity sigma :=
  neg_lt_neg (maxVelocity_lt_half_pi sigma)

/-- Identity `tan (maxVelocity sigma) = sigma`. -/
@[simp]
theorem tan_maxVelocity (sigma : ℝ) :
    Real.tan (maxVelocity sigma) = sigma := by
  rw [maxVelocity_def, Real.tan_arctan]

/-- Identity `tan (-maxVelocity sigma) = -sigma`. -/
theorem tan_neg_maxVelocity (sigma : ℝ) :
    Real.tan (-maxVelocity sigma) = -sigma := by
  rw [Real.tan_neg, tan_maxVelocity]

/-- For `v ∈ (-maxVelocity sigma, maxVelocity sigma)`, `|tan v| < sigma`. -/
theorem abs_tan_lt_of_mem_Ioo {sigma v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    |Real.tan v| < sigma := by
  have hv_lo : -(Real.pi / 2) < v := lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hv.1
  have hv_hi : v < Real.pi / 2 := lt_trans hv.2 (maxVelocity_lt_half_pi sigma)
  rw [abs_lt]
  constructor
  · have hlt := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (neg_half_pi_lt_neg_maxVelocity sigma) hv_hi hv.1
    simpa [tan_neg_maxVelocity] using hlt
  · have hlt := Real.tan_lt_tan_of_lt_of_lt_pi_div_two hv_lo (maxVelocity_lt_half_pi sigma) hv.2
    simpa [tan_maxVelocity] using hlt

/-- Positivity of `sigma² - tan²(v)` on `(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem sub_tan_sq_pos_of_mem_Ioo {sigma v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    0 < sigma ^ 2 - Real.tan v ^ 2 := by
  have habs := abs_tan_lt_of_mem_Ioo hv
  have hsq : Real.tan v ^ 2 < sigma ^ 2 := by
    nlinarith [abs_nonneg (Real.tan v), neg_abs_le (Real.tan v), le_abs_self (Real.tan v)]
  linarith

/-- Deterministic velocity vector field `-tan(v) + σ * sigma` for dichotomous state
`σ ∈ {-1, 1}`. -/
noncomputable def deterministicVelRHS (sigma σ v : ℝ) : ℝ :=
  -Real.tan v + σ * sigma

/-- Equation-defining unfolding lemma for `deterministicVelRHS`. -/
theorem deterministicVelRHS_def (sigma σ v : ℝ) :
    deterministicVelRHS sigma σ v = -Real.tan v + σ * sigma := rfl

/-- In the `+sigma` state (`σ = 1`), `v = maxVelocity sigma` is a fixed point. -/
theorem deterministicVelRHS_pos_state_zero (sigma : ℝ) :
    deterministicVelRHS sigma 1 (maxVelocity sigma) = 0 := by
  simp [deterministicVelRHS_def]

/-- In the `-sigma` state (`σ = -1`), `v = -maxVelocity sigma` is a fixed point. -/
theorem deterministicVelRHS_neg_state_zero (sigma : ℝ) :
    deterministicVelRHS sigma (-1) (-maxVelocity sigma) = 0 := by
  simp [deterministicVelRHS_def]

/-- Uniqueness of the deterministic fixed point `v = maxVelocity sigma` in `(-π / 2, π / 2)`
for the `+sigma` force state. -/
theorem deterministicVelRHS_unique_root_pos {sigma v : ℝ}
    (hv : v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hroot : deterministicVelRHS sigma 1 v = 0) :
    v = maxVelocity sigma := by
  rw [deterministicVelRHS_def, one_mul, neg_add_eq_zero] at hroot
  rw [maxVelocity_def, ← hroot, Real.arctan_tan hv.1 hv.2]

/-- Uniqueness of the deterministic fixed point `v = -maxVelocity sigma` in `(-π / 2, π / 2)`
for the `-sigma` force state. -/
theorem deterministicVelRHS_unique_root_neg {sigma v : ℝ}
    (hv : v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hroot : deterministicVelRHS sigma (-1) v = 0) :
    v = -maxVelocity sigma := by
  rw [deterministicVelRHS_def, neg_one_mul, neg_add_eq_zero] at hroot
  have hneg : Real.tan (-v) = sigma := by rw [Real.tan_neg, hroot, neg_neg]
  have hvneg : -v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have heq : -v = maxVelocity sigma := by
    rw [maxVelocity_def, ← hneg, Real.arctan_tan hvneg.1 hvneg.2]
  linarith

private lemma confined_upper {sigma T : ℝ}
    {v η : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_range : ∀ t ∈ Ioo 0 T, v t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (-Real.tan (v t) + η t) t)
    (hη_bound : ∀ t ∈ Ioo 0 T, η t ≤ sigma)
    (hv0 : v 0 ≤ maxVelocity sigma) :
    ∀ t ∈ Icc 0 T, v t ≤ maxVelocity sigma := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {u ∈ Icc 0 t | v u ≤ maxVelocity sigma}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, hv0⟩
  have hS_bdd : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
  let s : ℝ := sSup S
  have hs_ge0 : 0 ≤ s := le_csSup hS_bdd h0S
  have hs_let : s ≤ t := csSup_le ⟨0, h0S⟩ (fun u hu ↦ hu.1.2)
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv_cont_t : ContinuousOn v (Icc 0 t) := hv_cont.mono hsub_t
  have hs_mem : s ∈ Icc 0 t := ⟨hs_ge0, hs_let⟩
  have hs_le : v s ≤ maxVelocity sigma := by
    by_contra hnot
    push Not at hnot
    have hnhds : ∀ᶠ u in nhdsWithin s (Icc 0 t), maxVelocity sigma < v u :=
      (hv_cont_t s hs_mem).eventually (lt_mem_nhds hnot)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    obtain ⟨u, huS, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self s hδ_pos)
    have hu_le_s : u ≤ s := le_csSup hS_bdd huS
    have hdist : dist u s < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_le_s)]
      linarith
    have hgt := hδ hdist huS.1
    linarith [huS.2]
  have hs_lt_t : s < t := lt_of_le_of_ne hs_let (fun hst ↦ not_lt.mpr (hst ▸ hs_le) hlt)
  have hv_cont_st : ContinuousOn v (Icc s t) := hv_cont_t.mono (Icc_subset_Icc_left hs_ge0)
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope v (deriv v) hs_lt_t hv_cont_st
      (fun c hc ↦ (hv_deriv c ⟨lt_of_le_of_lt hs_ge0 hc.1,
        lt_of_lt_of_le hc.2 ht.2⟩).differentiableAt.hasDerivAt)
  have hc_0T : c ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs_ge0 hc.1, lt_of_lt_of_le hc.2 ht.2⟩
  have hderiv_c : deriv v c = -Real.tan (v c) + η c := (hv_deriv c hc_0T).deriv
  have hvc_gt : maxVelocity sigma < v c := by
    by_contra hvc_le
    push Not at hvc_le
    have hcS : c ∈ S := ⟨⟨hc_0T.1.le, hc.2.le⟩, hvc_le⟩
    exact not_lt_of_ge (le_csSup hS_bdd hcS) hc.1
  have htan_gt : sigma < Real.tan (v c) := by
    have hlt' := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (Real.neg_pi_div_two_lt_arctan sigma) (hv_range c hc_0T).2 hvc_gt
    simpa [tan_maxVelocity] using hlt'
  have hderiv_neg : deriv v c < 0 := by
    linarith [hderiv_c, htan_gt, hη_bound c hc_0T]
  have hslope_pos : 0 < (v t - v s) / (t - s) :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt hs_le hlt)) (sub_pos.mpr hs_lt_t)
  linarith

/-- Positive invariance of `[-maxVelocity sigma, maxVelocity sigma]` inside `(-π / 2, π / 2)`:
any continuous trajectory `v : ℝ → ℝ` remaining in `(-π / 2, π / 2)` whose derivative satisfies
`dv/dt = -tan(v(t)) + η(t)` with `|η(t)| ≤ sigma` and initial condition `|v(0)| ≤ maxVelocity sigma`
remains confined to `[-maxVelocity sigma, maxVelocity sigma]` for all `t ∈ [0, T]`. -/
theorem deterministic_velocity_confined {sigma T : ℝ}
    {v η : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_range : ∀ t ∈ Ioo 0 T, v t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (-Real.tan (v t) + η t) t)
    (hη_bound : ∀ t ∈ Ioo 0 T, |η t| ≤ sigma)
    (hv0 : |v 0| ≤ maxVelocity sigma) :
    ∀ t ∈ Icc 0 T, |v t| ≤ maxVelocity sigma := by
  rw [abs_le] at hv0
  have hupper := confined_upper hv_cont hv_range hv_deriv
    (fun t ht ↦ (abs_le.mp (hη_bound t ht)).2) hv0.2
  have hneg_cont : ContinuousOn (fun t ↦ -v t) (Icc 0 T) := hv_cont.neg
  have hneg_range : ∀ t ∈ Ioo 0 T, -v t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [(hv_range t ht).2], by linarith [(hv_range t ht).1]⟩
  have hneg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ -v s) (-Real.tan (-v t) + (-η t)) t := by
    intro t ht
    convert (hv_deriv t ht).neg using 1
    rw [Real.tan_neg]
    ring
  have hlower := confined_upper hneg_cont hneg_range hneg_deriv
    (fun t ht ↦ by
      have h1 : -sigma ≤ η t := (abs_le.mp (hη_bound t ht)).1
      linarith)
    (by linarith [hv0.1])
  intro t ht
  rw [abs_le]
  exact ⟨by linarith [hlower t ht], hupper t ht⟩

/-! ### Two-state Fokker–Planck equations and steady-state ODE reduction -/

/-- Residual of the Fokker–Planck PDE for the `+sigma` active state `W_{+\sigma}(v, t)`:
`∂_t W_+ + ∂_v[(-tan v + sigma) W_+] + lam (W_+ - W_-)`. -/
noncomputable def fpPlusOperator (sigma lam : ℝ) (Wp Wm : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun s ↦ Wp v s) t +
    deriv (fun u ↦ (-Real.tan u + sigma) * Wp u t) v +
    lam * (Wp v t - Wm v t)

/-- Equation-defining unfolding lemma for `fpPlusOperator`. -/
theorem fpPlusOperator_def (sigma lam : ℝ) (Wp Wm : ℝ → ℝ → ℝ) (v t : ℝ) :
    fpPlusOperator sigma lam Wp Wm v t =
      deriv (fun s ↦ Wp v s) t +
        deriv (fun u ↦ (-Real.tan u + sigma) * Wp u t) v +
        lam * (Wp v t - Wm v t) := rfl

/-- Residual of the Fokker–Planck PDE for the `-sigma` active state `W_{-\sigma}(v, t)`:
`∂_t W_- + ∂_v[(-tan v - sigma) W_-] - lam (W_+ - W_-)`. -/
noncomputable def fpMinusOperator (sigma lam : ℝ) (Wp Wm : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun s ↦ Wm v s) t +
    deriv (fun u ↦ (-Real.tan u - sigma) * Wm u t) v -
    lam * (Wp v t - Wm v t)

/-- Equation-defining unfolding lemma for `fpMinusOperator`. -/
theorem fpMinusOperator_def (sigma lam : ℝ) (Wp Wm : ℝ → ℝ → ℝ) (v t : ℝ) :
    fpMinusOperator sigma lam Wp Wm v t =
      deriv (fun s ↦ Wm v s) t +
        deriv (fun u ↦ (-Real.tan u - sigma) * Wm u t) v -
        lam * (Wp v t - Wm v t) := rfl

/-- Residual of the marginal velocity density Fokker–Planck equation for `W = W_+ + W_-` and
`U = lam (W_+ - W_-)`:
`∂_t W + ∂_v[(-tan v) W] + (sigma / lam) ∂_v U`. -/
noncomputable def fpSumOperator (sigma lam : ℝ) (W U : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun s ↦ W v s) t +
    deriv (fun u ↦ -Real.tan u * W u t) v +
    (sigma / lam) * deriv (fun u ↦ U u t) v

/-- Equation-defining unfolding lemma for `fpSumOperator`. -/
theorem fpSumOperator_def (sigma lam : ℝ) (W U : ℝ → ℝ → ℝ) (v t : ℝ) :
    fpSumOperator sigma lam W U v t =
      deriv (fun s ↦ W v s) t +
        deriv (fun u ↦ -Real.tan u * W u t) v +
        (sigma / lam) * deriv (fun u ↦ U u t) v := rfl

/-- Residual of the active-state difference Fokker–Planck equation for `W = W_+ + W_-` and
`U = lam (W_+ - W_-)`:
`∂_t U + ∂_v[(-tan v) U] + 2 * lam * U + sigma * lam * ∂_v W`. -/
noncomputable def fpDiffOperator (sigma lam : ℝ) (W U : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun s ↦ U v s) t +
    deriv (fun u ↦ -Real.tan u * U u t) v +
    2 * lam * U v t +
    sigma * lam * deriv (fun u ↦ W u t) v

/-- Equation-defining unfolding lemma for `fpDiffOperator`. -/
theorem fpDiffOperator_def (sigma lam : ℝ) (W U : ℝ → ℝ → ℝ) (v t : ℝ) :
    fpDiffOperator sigma lam W U v t =
      deriv (fun s ↦ U v s) t +
        deriv (fun u ↦ -Real.tan u * U u t) v +
        2 * lam * U v t +
        sigma * lam * deriv (fun u ↦ W u t) v := rfl

/-- Algebraic and differential equivalence between the two-state Fokker–Planck PDEs for
`(W_+, W_-)` and the coupled system for `W = W_+ + W_-` and `U = lam (W_+ - W_-)`. -/
theorem fp_sum_diff_equivalence {sigma lam v t : ℝ} (hlam : lam ≠ 0)
    {Wp Wm : ℝ → ℝ → ℝ}
    (hWp_t : DifferentiableAt ℝ (fun s ↦ Wp v s) t)
    (hWm_t : DifferentiableAt ℝ (fun s ↦ Wm v s) t)
    (hWp_v : DifferentiableAt ℝ (fun u ↦ Wp u t) v)
    (hWm_v : DifferentiableAt ℝ (fun u ↦ Wm u t) v)
    (hcos : Real.cos v ≠ 0) :
    (fpPlusOperator sigma lam Wp Wm v t = 0 ∧ fpMinusOperator sigma lam Wp Wm v t = 0) ↔
      (fpSumOperator sigma lam (fun u s ↦ Wp u s + Wm u s)
        (fun u s ↦ lam * (Wp u s - Wm u s)) v t = 0 ∧
       fpDiffOperator sigma lam (fun u s ↦ Wp u s + Wm u s)
        (fun u s ↦ lam * (Wp u s - Wm u s)) v t = 0) := by
  have htan : DifferentiableAt ℝ Real.tan v := Real.differentiableAt_tan.mpr hcos
  have hneg_tan : DifferentiableAt ℝ (fun u ↦ -Real.tan u) v := htan.neg
  have h_dt_sum : deriv (fun s ↦ Wp v s + Wm v s) t =
      deriv (fun s ↦ Wp v s) t + deriv (fun s ↦ Wm v s) t :=
    (hWp_t.hasDerivAt.add hWm_t.hasDerivAt).deriv
  have h_dt_diff : deriv (fun s ↦ lam * (Wp v s - Wm v s)) t =
      lam * (deriv (fun s ↦ Wp v s) t - deriv (fun s ↦ Wm v s) t) :=
    ((hWp_t.hasDerivAt.sub hWm_t.hasDerivAt).const_mul lam).deriv
  have h_dv_sum : deriv (fun u ↦ Wp u t + Wm u t) v =
      deriv (fun u ↦ Wp u t) v + deriv (fun u ↦ Wm u t) v :=
    (hWp_v.hasDerivAt.add hWm_v.hasDerivAt).deriv
  have h_dv_diff : deriv (fun u ↦ lam * (Wp u t - Wm u t)) v =
      lam * (deriv (fun u ↦ Wp u t) v - deriv (fun u ↦ Wm u t) v) :=
    ((hWp_v.hasDerivAt.sub hWm_v.hasDerivAt).const_mul lam).deriv
  have h_flux_p : deriv (fun u ↦ (-Real.tan u + sigma) * Wp u t) v =
      deriv (fun u ↦ -Real.tan u * Wp u t) v + sigma * deriv (fun u ↦ Wp u t) v := by
    have hfun : (fun u ↦ (-Real.tan u + sigma) * Wp u t) =
        fun u ↦ (-Real.tan u * Wp u t) + sigma * Wp u t := by
      ext u; ring
    rw [hfun]
    exact ((hneg_tan.mul hWp_v).hasDerivAt.add (hWp_v.hasDerivAt.const_mul sigma)).deriv
  have h_flux_m : deriv (fun u ↦ (-Real.tan u - sigma) * Wm u t) v =
      deriv (fun u ↦ -Real.tan u * Wm u t) v - sigma * deriv (fun u ↦ Wm u t) v := by
    have hfun : (fun u ↦ (-Real.tan u - sigma) * Wm u t) =
        fun u ↦ (-Real.tan u * Wm u t) - sigma * Wm u t := by
      ext u; ring
    rw [hfun]
    exact ((hneg_tan.mul hWm_v).hasDerivAt.sub (hWm_v.hasDerivAt.const_mul sigma)).deriv
  have h_flux_W : deriv (fun u ↦ -Real.tan u * (Wp u t + Wm u t)) v =
      deriv (fun u ↦ -Real.tan u * Wp u t) v + deriv (fun u ↦ -Real.tan u * Wm u t) v := by
    have hfun : (fun u ↦ -Real.tan u * (Wp u t + Wm u t)) =
        fun u ↦ (-Real.tan u * Wp u t) + (-Real.tan u * Wm u t) := by
      ext u; ring
    rw [hfun]
    exact ((hneg_tan.mul hWp_v).hasDerivAt.add (hneg_tan.mul hWm_v).hasDerivAt).deriv
  have h_flux_U : deriv (fun u ↦ -Real.tan u * (lam * (Wp u t - Wm u t))) v =
      lam * (deriv (fun u ↦ -Real.tan u * Wp u t) v -
        deriv (fun u ↦ -Real.tan u * Wm u t) v) := by
    have hfun : (fun u ↦ -Real.tan u * (lam * (Wp u t - Wm u t))) =
        fun u ↦ lam * ((-Real.tan u * Wp u t) - (-Real.tan u * Wm u t)) := by
      ext u; ring
    rw [hfun]
    exact (((hneg_tan.mul hWp_v).hasDerivAt.sub (hneg_tan.mul hWm_v).hasDerivAt).const_mul
      lam).deriv
  have hsum_id : fpSumOperator sigma lam (fun u s ↦ Wp u s + Wm u s)
      (fun u s ↦ lam * (Wp u s - Wm u s)) v t =
      fpPlusOperator sigma lam Wp Wm v t + fpMinusOperator sigma lam Wp Wm v t := by
    rw [fpSumOperator_def, fpPlusOperator_def, fpMinusOperator_def, h_dt_sum, h_flux_W, h_dv_diff,
      h_flux_p, h_flux_m]
    field_simp [hlam]
    ring
  have hdiff_id : fpDiffOperator sigma lam (fun u s ↦ Wp u s + Wm u s)
      (fun u s ↦ lam * (Wp u s - Wm u s)) v t =
      lam * (fpPlusOperator sigma lam Wp Wm v t - fpMinusOperator sigma lam Wp Wm v t) := by
    rw [fpDiffOperator_def, fpPlusOperator_def, fpMinusOperator_def, h_dt_diff, h_flux_U, h_dv_sum,
      h_flux_p, h_flux_m]
    ring
  rw [hsum_id, hdiff_id]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨by linarith, by rw [hp, hm]; ring⟩
  · rintro ⟨hs, hd⟩
    have hsub : fpPlusOperator sigma lam Wp Wm v t - fpMinusOperator sigma lam Wp Wm v t = 0 :=
      (mul_eq_zero.mp hd).resolve_left hlam
    exact ⟨by linarith, by linarith⟩

/-- Steady-state marginal velocity Fokker–Planck residual:
`-∂_v[(-tan v) W_s(v)] - (sigma / lam) ∂_v U_s(v)`. -/
noncomputable def steadyFpSumOperator (sigma lam : ℝ) (Ws Us : ℝ → ℝ) (v : ℝ) : ℝ :=
  -deriv (fun u ↦ -Real.tan u * Ws u) v - (sigma / lam) * deriv Us v

/-- Equation-defining unfolding lemma for `steadyFpSumOperator`. -/
theorem steadyFpSumOperator_def (sigma lam : ℝ) (Ws Us : ℝ → ℝ) (v : ℝ) :
    steadyFpSumOperator sigma lam Ws Us v =
      -deriv (fun u ↦ -Real.tan u * Ws u) v - (sigma / lam) * deriv Us v := rfl

/-- Steady-state active-difference Fokker–Planck residual:
`-∂_v[(-tan v) U_s(v)] - 2 * lam * U_s(v) - sigma * lam * ∂_v W_s(v)`. -/
noncomputable def steadyFpDiffOperator (sigma lam : ℝ) (Ws Us : ℝ → ℝ) (v : ℝ) : ℝ :=
  -deriv (fun u ↦ -Real.tan u * Us u) v - 2 * lam * Us v - sigma * lam * deriv Ws v

/-- Equation-defining unfolding lemma for `steadyFpDiffOperator`. -/
theorem steadyFpDiffOperator_def (sigma lam : ℝ) (Ws Us : ℝ → ℝ) (v : ℝ) :
    steadyFpDiffOperator sigma lam Ws Us v =
      -deriv (fun u ↦ -Real.tan u * Us u) v - 2 * lam * Us v - sigma * lam * deriv Ws v := rfl

/-- First integral of the steady-state marginal Fokker–Planck equation on `(-π / 2, π / 2)`:
the total probability current `J(v) = -tan(v) * W_s(v) + (sigma / lam) * U_s(v)` is
constant across `(-π / 2, π / 2)`. -/
theorem steady_state_flux_constant {sigma lam : ℝ} {Ws Us : ℝ → ℝ}
    (hWs : DifferentiableOn ℝ Ws (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hUs : DifferentiableOn ℝ Us (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (heq : ∀ v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      steadyFpSumOperator sigma lam Ws Us v = 0) :
    ∃ C : ℝ, ∀ v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      -Real.tan v * Ws v + (sigma / lam) * Us v = C := by
  let J : ℝ → ℝ := fun v ↦ -Real.tan v * Ws v + (sigma / lam) * Us v
  have hJ_diff : DifferentiableOn ℝ J (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro v hv
    have htan : DifferentiableAt ℝ Real.tan v :=
      Real.differentiableAt_tan.mpr (Real.cos_pos_of_mem_Ioo hv).ne'
    have hWs_at : DifferentiableAt ℝ Ws v := (hWs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    have hUs_at : DifferentiableAt ℝ Us v := (hUs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    exact ((htan.neg.mul hWs_at).add (hUs_at.const_mul (sigma / lam))).differentiableWithinAt
  have hJ_deriv_zero : EqOn (deriv J) 0 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro v hv
    have htan : DifferentiableAt ℝ Real.tan v :=
      Real.differentiableAt_tan.mpr (Real.cos_pos_of_mem_Ioo hv).ne'
    have hWs_at : DifferentiableAt ℝ Ws v := (hWs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    have hUs_at : DifferentiableAt ℝ Us v := (hUs v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
    have hJ_v : deriv J v =
        deriv (fun u ↦ -Real.tan u * Ws u) v + (sigma / lam) * deriv Us v :=
      ((htan.neg.mul hWs_at).hasDerivAt.add (hUs_at.hasDerivAt.const_mul (sigma / lam))).deriv
    have heqv := heq v hv
    rw [steadyFpSumOperator_def] at heqv
    simp only [Pi.zero_apply]
    linarith
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hJ_diff hJ_deriv_zero

/-- Zero-flux boundary condition: if `W_s` and `U_s` vanish at some point `v₀ ∈ (-π / 2, π / 2)`
(for example outside `[-maxVelocity sigma, maxVelocity sigma]`), then `C = 0` and
`U_s(v) = (lam / sigma) * tan(v) * W_s(v)` throughout `(-π / 2, π / 2)`. -/
theorem steady_state_U_eq {sigma lam v₀ : ℝ} (hsigma : sigma ≠ 0) (hlam : lam ≠ 0)
    {Ws Us : ℝ → ℝ}
    (hWs : DifferentiableOn ℝ Ws (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hUs : DifferentiableOn ℝ Us (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (heq : ∀ v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      steadyFpSumOperator sigma lam Ws Us v = 0)
    (hv₀ : v₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hvanish : Ws v₀ = 0 ∧ Us v₀ = 0) :
    ∀ v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Us v = (lam / sigma) * Real.tan v * Ws v := by
  obtain ⟨C, hC⟩ := steady_state_flux_constant hWs hUs heq
  have hC0 : C = 0 := by
    have h0 := hC v₀ hv₀
    rw [hvanish.1, hvanish.2] at h0
    linarith
  intro v hv
  have hCv := hC v hv
  rw [hC0] at hCv
  have hUs_v : (sigma / lam) * Us v = Real.tan v * Ws v := by linarith
  calc Us v = (lam / sigma) * ((sigma / lam) * Us v) := by field_simp [hsigma, hlam]
    _ = (lam / sigma) * (Real.tan v * Ws v) := by rw [hUs_v]
    _ = (lam / sigma) * Real.tan v * Ws v := by ring

/-- Reduction of the steady-state Fokker–Planck system to the first-order linear ODE
`W_s'(v) = (2 * tan(v) / (sigma² - tan²(v))) * (sec²(v) - lam) * W_s(v)` on
`(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem steady_state_ode {sigma lam v : ℝ} (hsigma : sigma ≠ 0) (hlam : lam ≠ 0)
    {Ws Us : ℝ → ℝ}
    (hWs : DifferentiableAt ℝ Ws v)
    (hv_tan : sigma ^ 2 - Real.tan v ^ 2 ≠ 0)
    (hcos : Real.cos v ≠ 0)
    (hU_eq : ∀ᶠ u in nhds v, Us u = (lam / sigma) * Real.tan u * Ws u)
    (hdiff_eq : steadyFpDiffOperator sigma lam Ws Us v = 0) :
    deriv Ws v =
      (2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v := by
  have htan_at : HasDerivAt Real.tan ((Real.cos v ^ 2)⁻¹) v := by
    simpa [one_div] using Real.hasDerivAt_tan hcos
  have hUs_at : Us v = (lam / sigma) * Real.tan v * Ws v := hU_eq.self_of_nhds
  have hprod_eq : (fun u ↦ -Real.tan u * Us u) =ᶠ[nhds v]
      fun u ↦ -(lam / sigma) * (Real.tan u ^ 2 * Ws u) := by
    filter_upwards [hU_eq] with u hu
    rw [hu]
    ring
  have htan2_at : HasDerivAt (fun u ↦ Real.tan u ^ 2)
      (2 * Real.tan v * (Real.cos v ^ 2)⁻¹) v := by
    have hmul : HasDerivAt (fun u ↦ Real.tan u * Real.tan u)
        ((Real.cos v ^ 2)⁻¹ * Real.tan v + Real.tan v * (Real.cos v ^ 2)⁻¹) v :=
      htan_at.mul htan_at
    convert hmul using 1
    · ext u; ring
    · ring
  have hprod_at : HasDerivAt (fun u ↦ -(lam / sigma) * (Real.tan u ^ 2 * Ws u))
      (-(lam / sigma) * ((2 * Real.tan v * (Real.cos v ^ 2)⁻¹) * Ws v +
        Real.tan v ^ 2 * deriv Ws v)) v :=
    (htan2_at.mul hWs.hasDerivAt).const_mul (-(lam / sigma))
  have hderiv_prod : deriv (fun u ↦ -Real.tan u * Us u) v =
      -(lam / sigma) * ((2 * Real.tan v * (Real.cos v ^ 2)⁻¹) * Ws v +
        Real.tan v ^ 2 * deriv Ws v) :=
    (hprod_at.congr_of_eventuallyEq hprod_eq).deriv
  rw [steadyFpDiffOperator_def, hderiv_prod, hUs_at] at hdiff_eq
  have hlin : (lam / sigma) * ((sigma ^ 2 - Real.tan v ^ 2) * deriv Ws v -
      2 * Real.tan v * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v) = 0 := by
    have hclear : -(lam / sigma) * (2 * Real.tan v * (Real.cos v ^ 2)⁻¹ * Ws v +
        Real.tan v ^ 2 * deriv Ws v) + 2 * lam * (lam / sigma * Real.tan v * Ws v) +
        sigma * lam * deriv Ws v = 0 := by linarith
    calc (lam / sigma) * ((sigma ^ 2 - Real.tan v ^ 2) * deriv Ws v -
          2 * Real.tan v * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v)
        = -(lam / sigma) * (2 * Real.tan v * (Real.cos v ^ 2)⁻¹ * Ws v +
            Real.tan v ^ 2 * deriv Ws v) + 2 * lam * (lam / sigma * Real.tan v * Ws v) +
            sigma * lam * deriv Ws v := by field_simp [hsigma]; ring
      _ = 0 := hclear
  have hfac : (sigma ^ 2 - Real.tan v ^ 2) * deriv Ws v -
      2 * Real.tan v * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v = 0 :=
    (mul_eq_zero.mp hlin).resolve_left (div_ne_zero hlam hsigma)
  have hmul : (sigma ^ 2 - Real.tan v ^ 2) * deriv Ws v =
      2 * Real.tan v * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v := sub_eq_zero.mp hfac
  calc deriv Ws v = ((sigma ^ 2 - Real.tan v ^ 2) * deriv Ws v) / (sigma ^ 2 - Real.tan v ^ 2) := by
        field_simp [hv_tan]
    _ = (2 * Real.tan v * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v) / (sigma ^ 2 - Real.tan v ^ 2) := by
        rw [hmul]
    _ = (2 * Real.tan v / (sigma ^ 2 - Real.tan v ^ 2)) * ((Real.cos v ^ 2)⁻¹ - lam) * Ws v := by
        ring

/-! ### Closed-form steady-state distribution, quadrature diffusion, and discretization -/

/-- Boundary power-law exponent `lam / (1 + sigma²)` governing the singularity or vanishing of
the steady-state velocity distribution at `v = ±maxVelocity sigma`. -/
noncomputable def boundaryExponent (sigma lam : ℝ) : ℝ :=
  lam / (1 + sigma ^ 2)

/-- Equation-defining unfolding lemma for `boundaryExponent`. -/
theorem boundaryExponent_def (sigma lam : ℝ) :
    boundaryExponent sigma lam = lam / (1 + sigma ^ 2) := rfl

/-- Unnormalized steady-state velocity probability density on
`(-maxVelocity sigma, maxVelocity sigma)`, extended by zero outside:
`(sigma² - tan²(v))⁻¹ * ((sigma² - tan²(v)) / (1 + tan²(v))) ^ (lam / (1 + sigma²))`. -/
noncomputable def unnormSteadyStateDist (sigma lam v : ℝ) : ℝ :=
  if v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) then
    (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
      ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ (lam / (1 + sigma ^ 2))
  else
    0

/-- Equation-defining unfolding lemma for `unnormSteadyStateDist`. -/
theorem unnormSteadyStateDist_def (sigma lam v : ℝ) :
    unnormSteadyStateDist sigma lam v =
      if v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) then
        (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
          ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ (lam / (1 + sigma ^ 2))
      else
        0 := rfl

/-- Evaluation of `unnormSteadyStateDist` inside `(-maxVelocity sigma, maxVelocity sigma)`. -/
@[simp]
theorem unnormSteadyStateDist_of_mem {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    unnormSteadyStateDist sigma lam v =
      (1 / (sigma ^ 2 - Real.tan v ^ 2)) *
        ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ (lam / (1 + sigma ^ 2)) := by
  simp [unnormSteadyStateDist_def, hv]

/-- Evaluation of `unnormSteadyStateDist` outside `(-maxVelocity sigma, maxVelocity sigma)`. -/
@[simp]
theorem unnormSteadyStateDist_of_not_mem {sigma lam v : ℝ}
    (hv : v ∉ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    unnormSteadyStateDist sigma lam v = 0 := by
  simp [unnormSteadyStateDist_def, hv]

/-- Normalization constant `N = (∫_{-v_m}^{v_m} unnormSteadyStateDist sigma lam v dv)⁻¹`. -/
noncomputable def normalizationConst (sigma lam : ℝ) : ℝ :=
  (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), unnormSteadyStateDist sigma lam v)⁻¹

/-- Equation-defining unfolding lemma for `normalizationConst`. -/
theorem normalizationConst_def (sigma lam : ℝ) :
    normalizationConst sigma lam =
      (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), unnormSteadyStateDist sigma lam v)⁻¹ :=
  rfl

/-- Normalized steady-state velocity probability density function `W_s(v)`. -/
noncomputable def steadyStateDist (sigma lam v : ℝ) : ℝ :=
  normalizationConst sigma lam * unnormSteadyStateDist sigma lam v

/-- Equation-defining unfolding lemma for `steadyStateDist`. -/
theorem steadyStateDist_def (sigma lam v : ℝ) :
    steadyStateDist sigma lam v =
      normalizationConst sigma lam * unnormSteadyStateDist sigma lam v := rfl

/-- Auxiliary potential function `V(x) = 2 * lam * ∫_0^x tan(x') / (sigma² - tan²(x')) dx'`
appearing in the quadrature representation of the effective diffusion coefficient. -/
noncomputable def effectivePotential (sigma lam x : ℝ) : ℝ :=
  2 * lam * ∫ x' in (0 : ℝ)..x, Real.tan x' / (sigma ^ 2 - Real.tan x' ^ 2)

/-- Equation-defining unfolding lemma for `effectivePotential`. -/
theorem effectivePotential_def (sigma lam x : ℝ) :
    effectivePotential sigma lam x =
      2 * lam * ∫ x' in (0 : ℝ)..x, Real.tan x' / (sigma ^ 2 - Real.tan x' ^ 2) := rfl

/-- Lindner quadrature formula for the effective diffusion coefficient `D_eff`:
`2 * lam * sigma² * (∫_0^{v_m} exp(V(x)) (sigma² - tan² x)⁻¹`
`(∫_x^{v_m} y exp(-V(y)) (sigma² - tan² y)⁻¹ dy)² dx) /`
`(∫_0^{v_m} exp(-V(z)) (sigma² - tan² z)⁻¹ dz)`. -/
noncomputable def effectiveDiffusionCoeff (sigma lam : ℝ) : ℝ :=
  2 * lam * sigma ^ 2 *
    (∫ x in Ioo 0 (maxVelocity sigma),
      Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
        (∫ y in Ioo x (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) /
    (∫ z in Ioo 0 (maxVelocity sigma),
      Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹)

/-- Equation-defining unfolding lemma for `effectiveDiffusionCoeff`. -/
theorem effectiveDiffusionCoeff_def (sigma lam : ℝ) :
    effectiveDiffusionCoeff sigma lam =
      2 * lam * sigma ^ 2 *
        (∫ x in Ioo 0 (maxVelocity sigma),
          Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
            (∫ y in Ioo x (maxVelocity sigma),
              y * Real.exp (-effectivePotential sigma lam y) *
                (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) /
        (∫ z in Ioo 0 (maxVelocity sigma),
          Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹) := rfl

/-- Euler velocity discretization step `v(t + dt) = v(t) - (tan(v(t)) - η(t)) * dt`. -/
noncomputable def eulerVelStep (dt v η : ℝ) : ℝ :=
  v - (Real.tan v - η) * dt

/-- Equation-defining unfolding lemma for `eulerVelStep`. -/
theorem eulerVelStep_def (dt v η : ℝ) :
    eulerVelStep dt v η = v - (Real.tan v - η) * dt := rfl

/-- Euler position discretization step `r(t + dt) = r(t) + v(t) * dt`. -/
def eulerPosStep (dt r v : ℝ) : ℝ :=
  r + v * dt

/-- Equation-defining unfolding lemma for `eulerPosStep`. -/
theorem eulerPosStep_def (dt r v : ℝ) :
    eulerPosStep dt r v = r + v * dt := rfl

/-- Exact two-state dichotomous noise transition probability `(1 - exp(-2 * lam * dt)) / 2`
over time step `dt`. -/
noncomputable def flipTransitionProb (lam dt : ℝ) : ℝ :=
  (1 - Real.exp (-2 * lam * dt)) / 2

/-- Equation-defining unfolding lemma for `flipTransitionProb`. -/
theorem flipTransitionProb_def (lam dt : ℝ) :
    flipTransitionProb lam dt = (1 - Real.exp (-2 * lam * dt)) / 2 := rfl

/-- Steady-state mean-squared velocity
`(∫_{-v_m}^{v_m} v² W_s(v) dv) / (∫_{-v_m}^{v_m} W_s(v) dv)`. -/
noncomputable def steadyStateMeanSqVel (sigma lam : ℝ) : ℝ :=
  (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), v ^ 2 * steadyStateDist sigma lam v) /
    (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), steadyStateDist sigma lam v)

/-- Equation-defining unfolding lemma for `steadyStateMeanSqVel`. -/
theorem steadyStateMeanSqVel_def (sigma lam : ℝ) :
    steadyStateMeanSqVel sigma lam =
      (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), v ^ 2 * steadyStateDist sigma lam v) /
        (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), steadyStateDist sigma lam v) := rfl

/-- Maximum attainable velocity magnitude `v_m = sigma^(1/3)` for the cubic shear-thickening
drag model `dv/dt = -v³ + η(t)`. -/
noncomputable def cubicMaxVelocity (sigma : ℝ) : ℝ :=
  Real.rpow sigma (1 / 3 : ℝ)

/-- Equation-defining unfolding lemma for `cubicMaxVelocity`. -/
theorem cubicMaxVelocity_def (sigma : ℝ) :
    cubicMaxVelocity sigma = Real.rpow sigma (1 / 3 : ℝ) := rfl

/-- Deterministic velocity vector field `-v³ + σ * sigma` for the cubic shear-thickening model. -/
def cubicDeterministicVelRHS (sigma σ v : ℝ) : ℝ :=
  -(v ^ 3) + σ * sigma

/-- Equation-defining unfolding lemma for `cubicDeterministicVelRHS`. -/
theorem cubicDeterministicVelRHS_def (sigma σ v : ℝ) :
    cubicDeterministicVelRHS sigma σ v = -(v ^ 3) + σ * sigma := rfl

/-- Boundary power-law exponent `lam / (3 * sigma^(2/3))` for the steady-state velocity
distribution of the cubic shear-thickening model `dv/dt = -v³ + η(t)`. -/
noncomputable def cubicBoundaryExponent (sigma lam : ℝ) : ℝ :=
  lam / (3 * Real.rpow sigma (2 / 3 : ℝ))

/-- Equation-defining unfolding lemma for `cubicBoundaryExponent`. -/
theorem cubicBoundaryExponent_def (sigma lam : ℝ) :
    cubicBoundaryExponent sigma lam = lam / (3 * Real.rpow sigma (2 / 3 : ℝ)) := rfl

/-- Unnormalized steady-state velocity density
`(sigma² - v⁶)⁻¹ * exp(-2 * lam * ∫_0^v s³ / (sigma² - s⁶) ds)`
for the cubic shear-thickening model on `(-sigma^(1/3), sigma^(1/3))`. -/
noncomputable def cubicUnnormSteadyStateDist (sigma lam v : ℝ) : ℝ :=
  if v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) then
    (1 / (sigma ^ 2 - v ^ 6)) *
      Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, s ^ 3 / (sigma ^ 2 - s ^ 6))
  else
    0

/-- Equation-defining unfolding lemma for `cubicUnnormSteadyStateDist`. -/
theorem cubicUnnormSteadyStateDist_def (sigma lam v : ℝ) :
    cubicUnnormSteadyStateDist sigma lam v =
      if v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) then
        (1 / (sigma ^ 2 - v ^ 6)) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, s ^ 3 / (sigma ^ 2 - s ^ 6))
      else
        0 := rfl

/-- Normalization constant for `cubicUnnormSteadyStateDist`. -/
noncomputable def cubicNormalizationConst (sigma lam : ℝ) : ℝ :=
  (∫ v in Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma),
    cubicUnnormSteadyStateDist sigma lam v)⁻¹

/-- Equation-defining unfolding lemma for `cubicNormalizationConst`. -/
theorem cubicNormalizationConst_def (sigma lam : ℝ) :
    cubicNormalizationConst sigma lam =
      (∫ v in Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma),
        cubicUnnormSteadyStateDist sigma lam v)⁻¹ := rfl

/-- Normalized steady-state velocity distribution `W_s^{(3)}(v)` for the cubic shear-thickening
model `dv/dt = -v³ + η(t)`. -/
noncomputable def cubicSteadyStateDist (sigma lam v : ℝ) : ℝ :=
  cubicNormalizationConst sigma lam * cubicUnnormSteadyStateDist sigma lam v

/-- Equation-defining unfolding lemma for `cubicSteadyStateDist`. -/
theorem cubicSteadyStateDist_def (sigma lam v : ℝ) :
    cubicSteadyStateDist sigma lam v =
      cubicNormalizationConst sigma lam * cubicUnnormSteadyStateDist sigma lam v := rfl

end Papers.arxiv_2507_12313
end
