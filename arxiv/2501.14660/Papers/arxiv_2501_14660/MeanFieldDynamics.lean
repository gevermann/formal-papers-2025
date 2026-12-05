module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_14660.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean-Field Drift Regularity, Torus Strong Solutions, and Weak Continuity Equation

This module defines the global Lipschitz drift condition, strong solutions to the torus
McKean–Vlasov and interacting `N`-particle equations (together with their integral-equation
characterizations), `2π`-periodic test functions, coordinate partial derivatives, and weak
solutions to the nonlinear continuity equation for `arXiv:2501.14660v1`. All results in this
module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_14660.IsGloballyLipschitzDrift`
* `Papers.arxiv_2501_14660.IsMcKeanStrongSolution`
* `Papers.arxiv_2501_14660.IsParticleSystemStrongSolution`
* `Papers.arxiv_2501_14660.IsTwoPiPeriodic`, `Papers.arxiv_2501_14660.liftPeriodicToTorus`
* `Papers.arxiv_2501_14660.coordPartial`, `Papers.arxiv_2501_14660.torusContinuityGen`
* `Papers.arxiv_2501_14660.IsNonlinearContinuitySolution`

## Source correspondence

* Section 2.3 (`particleN`, `FKP`, `MKV`, `Lipschitz`):
  `IsGloballyLipschitzDrift`, `IsMcKeanStrongSolution`, `IsParticleSystemStrongSolution`,
  `IsTwoPiPeriodic`, `liftPeriodicToTorus`, `coordPartial`, `torusContinuityGen`,
  `IsNonlinearContinuitySolution`.
-/


public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal

/-! ### Globally Lipschitz drifts and strong torus ODE/McKean–Vlasov solutions -/

/-- Global Lipschitz condition on a torus mean-field drift with respect to the `ℓ¹` torus norm
and the `2`-Wasserstein distance. -/
def IsGloballyLipschitzDrift {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d) (C : ℝ) : Prop :=
  ∀ x y μ ν, ‖b (x, μ) - b (y, ν)‖ ≤ C * (‖x - y‖ + wassersteinDist 2 μ ν)

theorem isGloballyLipschitzDrift_def {d : ℕ} :
    (@IsGloballyLipschitzDrift d) = fun b C ↦
      ∀ x y μ ν, ‖b (x, μ) - b (y, ν)‖ ≤ C * (‖x - y‖ + wassersteinDist 2 μ ν) := by rfl

@[simp]
theorem isGloballyLipschitzDrift_iff {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C : ℝ} :
    IsGloballyLipschitzDrift b C ↔
      ∀ x y μ ν, ‖b (x, μ) - b (y, ν)‖ ≤ C * (‖x - y‖ + wassersteinDist 2 μ ν) := by rfl

/-- Uniform `ℓ¹` norm bound on `Torus d × ProbabilityMeasure (Torus d)` for any globally
Lipschitz drift. -/
theorem norm_drift_le_of_isGloballyLipschitzDrift {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C : ℝ}
    (hb : IsGloballyLipschitzDrift b C) (hC : 0 ≤ C)
    (x : Torus d) (μ : ProbabilityMeasure (Torus d)) :
    ‖b (x, μ)‖ ≤ ‖b (0, uniformTorusMeasure d)‖ + 3 * C * d * Real.pi := by
  have hsub := hb x 0 μ (uniformTorusMeasure d)
  rw [sub_zero] at hsub
  have hx : ‖x‖ ≤ d * Real.pi := norm_torus_le x
  have hW : wassersteinDist 2 μ (uniformTorusMeasure d) ≤ 2 * d * Real.pi :=
    wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top μ (uniformTorusMeasure d)
  have htri : ‖b (x, μ)‖ ≤
      ‖b (0, uniformTorusMeasure d)‖ + ‖b (x, μ) - b (0, uniformTorusMeasure d)‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (b (0, uniformTorusMeasure d)) (b (x, μ) - b (0, uniformTorusMeasure d))
  have hmul : C * (‖x‖ + wassersteinDist 2 μ (uniformTorusMeasure d)) ≤ 3 * C * d * Real.pi := by
    calc C * (‖x‖ + wassersteinDist 2 μ (uniformTorusMeasure d))
        ≤ C * (d * Real.pi + 2 * d * Real.pi) :=
          mul_le_mul_of_nonneg_left (add_le_add hx hW) hC
      _ = 3 * C * d * Real.pi := by ring
  linarith

/-- Continuity of any globally Lipschitz drift with respect to the product of the torus topology
and the narrow topology on probability measures. -/
theorem IsGloballyLipschitzDrift.continuous {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C : ℝ}
    (hb : IsGloballyLipschitzDrift b C) : Continuous b := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have h1 : Tendsto (fun z : Torus d × ProbabilityMeasure (Torus d) ↦ ‖z.1 - z₀.1‖)
      (𝓝 z₀) (𝓝 0) := by
    have hc : Continuous fun z : Torus d × ProbabilityMeasure (Torus d) ↦ ‖z.1 - z₀.1‖ :=
      continuous_norm.comp (continuous_fst.sub continuous_const)
    have h0 : ‖z₀.1 - z₀.1‖ = 0 := by simp
    exact h0 ▸ hc.continuousAt.tendsto
  have h2 : Tendsto
      (fun z : Torus d × ProbabilityMeasure (Torus d) ↦ wassersteinDist 2 z.2 z₀.2)
      (𝓝 z₀) (𝓝 0) :=
    (tendsto_probabilityMeasure_iff_tendsto_wassersteinDist
      one_le_two ENNReal.ofNat_ne_top).mp continuousAt_snd
  have hrhs : Tendsto
      (fun z : Torus d × ProbabilityMeasure (Torus d) ↦
        C' * (‖z.1 - z₀.1‖ + wassersteinDist 2 z.2 z₀.2))
      (𝓝 z₀) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul C'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun z ↦ (hb z.1 z₀.1 z.2 z₀.2).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left C 0)
    (add_nonneg (norm_nonneg _) (wassersteinDist_nonneg 2 z.2 z₀.2))

/-- Narrow continuity of the marginal law curve `t ↦ μ t` on `[0, T]` for any measurable torus
process with pathwise continuous trajectories. -/
theorem continuousOn_law_of_continuousOn_traj {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℝ}
    {θ : ℝ → Ω → Torus d} {μ : ℝ → ProbabilityMeasure (Torus d)}
    (hmeas : ∀ t ∈ Icc 0 T, Measurable (θ t))
    (hlaw : ∀ t ∈ Icc 0 T, (μ t : Measure (Torus d)) = P.map (θ t))
    (hcont : ∀ ω, ContinuousOn (fun t ↦ θ t ω) (Icc 0 T)) :
    ContinuousOn μ (Icc 0 T) := by
  intro t ht
  rw [ContinuousWithinAt,
    tendsto_probabilityMeasure_iff_tendsto_wassersteinDist one_le_two ENNReal.ofNat_ne_top]
  have hint_tend : Tendsto (fun s ↦ ∫ ω, dist (θ s ω) (θ t ω) ^ 2 ∂P)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (F := fun s ω ↦ dist (θ s ω) (θ t ω) ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun _ : Ω ↦ (2 * d * Real.pi) ^ 2)
      (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun s hs ↦
        ((continuous_dist.measurable.comp ((hmeas s hs).prodMk (hmeas t ht))).pow_const
          2).aestronglyMeasurable)
      (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun s _ ↦
        Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ dist_nonneg (dist_torus_le (θ s ω) (θ t ω)) 2)
      (integrable_const (μ := P) _)
      (Filter.Eventually.of_forall fun ω ↦ by
        have hc : ContinuousOn (fun s ↦ dist (θ s ω) (θ t ω) ^ 2) (Icc 0 T) :=
          (continuous_dist.comp_continuousOn ((hcont ω).prodMk continuousOn_const)).pow 2
        have h0 : dist (θ t ω) (θ t ω) ^ 2 = 0 := by simp
        exact h0 ▸ (hc t ht).tendsto)
    rwa [integral_zero] at hdct
  have hsqrt : Tendsto (fun s ↦ Real.sqrt (∫ ω, dist (θ s ω) (θ t ω) ^ 2 ∂P))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hint_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Filter.Eventually.of_forall fun s ↦ wassersteinDist_nonneg 2 (μ s) (μ t)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsq := wassersteinDist_two_sq_le_of_hasLaw P (hmeas s hs) (hmeas t ht)
    ⟨(hmeas s hs).aemeasurable, (hlaw s hs).symm⟩
    ⟨(hmeas t ht).aemeasurable, (hlaw t ht).symm⟩
  exact Real.le_sqrt_of_sq_le hsq

/-- Strong solution on `[0, T]` to the deterministic McKean–Vlasov equation on the torus. -/
structure IsMcKeanStrongSolution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (T : ℝ) (θ₀ : Ω → Torus d) (θ : ℝ → Ω → Torus d)
    (μ : ℝ → ProbabilityMeasure (Torus d)) : Prop where
  init : θ 0 = θ₀
  measurable_state : ∀ t ∈ Icc 0 T, Measurable (θ t)
  law_eq : ∀ t ∈ Icc 0 T, (μ t : Measure (Torus d)) = P.map (θ t)
  continuousOn_traj : ∀ ω, ContinuousOn (fun t ↦ θ t ω) (Icc 0 T)
  hasDeriv : ∀ ω, ∀ t ∈ Icc 0 T,
    HasTorusDerivWithinAt (fun s ↦ θ s ω) (b (θ t ω, μ t)) (Icc 0 T) t

/-- Narrow continuity on `[0, T]` of the marginal law curve of any `IsMcKeanStrongSolution`. -/
theorem IsMcKeanStrongSolution.continuousOn_measure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d}
    {T : ℝ} {θ₀ : Ω → Torus d} {θ : ℝ → Ω → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)}
    (h : IsMcKeanStrongSolution P b T θ₀ θ μ) :
    ContinuousOn μ (Icc 0 T) :=
  continuousOn_law_of_continuousOn_traj P h.measurable_state h.law_eq h.continuousOn_traj

/-- Equivalence between `IsMcKeanStrongSolution` and the pathwise Bochner integral equation on
`[0, T]` for a globally Lipschitz drift. -/
theorem isMcKeanStrongSolution_iff_integral_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    (θ₀ : Ω → Torus d) (θ : ℝ → Ω → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)) :
    IsMcKeanStrongSolution P b T θ₀ θ μ ↔
      θ 0 = θ₀ ∧
        (∀ t ∈ Icc 0 T, Measurable (θ t)) ∧
        (∀ t ∈ Icc 0 T, (μ t : Measure (Torus d)) = P.map (θ t)) ∧
        (∀ ω, ContinuousOn (fun t ↦ θ t ω) (Icc 0 T)) ∧
        ∀ ω, ∀ t ∈ Icc 0 T,
          θ t ω = θ₀ ω + toTorus d (∫ s in (0 : ℝ)..t, b (θ s ω, μ s)) := by
  constructor
  · intro h
    have hμ_cont := h.continuousOn_measure
    refine ⟨h.init, h.measurable_state, h.law_eq, h.continuousOn_traj, fun ω t ht ↦ ?_⟩
    have hw : ContinuousOn (fun s ↦ b (θ s ω, μ s)) (Icc 0 T) :=
      hb.continuous.comp_continuousOn ((h.continuousOn_traj ω).prodMk hμ_cont)
    have hint := (hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral hT hw).mp
      ⟨h.hasDeriv ω, h.continuousOn_traj ω⟩ t ht
    rwa [congr_fun h.init ω] at hint
  · rintro ⟨hinit, hmeas, hlaw, hcont, hint⟩
    have hμ_cont := continuousOn_law_of_continuousOn_traj P hmeas hlaw hcont
    refine ⟨hinit, hmeas, hlaw, hcont, fun ω t ht ↦ ?_⟩
    have hw : ContinuousOn (fun s ↦ b (θ s ω, μ s)) (Icc 0 T) :=
      hb.continuous.comp_continuousOn ((hcont ω).prodMk hμ_cont)
    refine ((hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral hT hw).mpr
      fun u hu ↦ ?_).1 t ht
    rw [congr_fun hinit ω]
    exact hint ω u hu

/-- Integral-equation representation of trajectories for `IsMcKeanStrongSolution`. -/
theorem IsMcKeanStrongSolution.integral_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {θ₀ : Ω → Torus d} {θ : ℝ → Ω → Torus d} {μ : ℝ → ProbabilityMeasure (Torus d)}
    (h : IsMcKeanStrongSolution P b T θ₀ θ μ) (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 T) :
    θ t ω = θ₀ ω + toTorus d (∫ s in (0 : ℝ)..t, b (θ s ω, μ s)) :=
  ((isMcKeanStrongSolution_iff_integral_eq P hT hb θ₀ θ μ).mp h).2.2.2.2 ω t ht

/-- Strong solution on `[0, T]` to the interacting `N`-particle system on the torus. -/
structure IsParticleSystemStrongSolution {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω]
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (T : ℝ) (Θ₀ : Ω → Fin N → Torus d)
    (Θ : ℝ → Ω → Fin N → Torus d) : Prop where
  init : Θ 0 = Θ₀
  measurable_state : ∀ t ∈ Icc 0 T, Measurable (Θ t)
  continuousOn_traj : ∀ ω i, ContinuousOn (fun t ↦ Θ t ω i) (Icc 0 T)
  hasDeriv : ∀ ω i, ∀ t ∈ Icc 0 T,
    HasTorusDerivWithinAt (fun s ↦ Θ s ω i)
      (b (Θ t ω i, empiricalTorusMeasure (Θ t ω))) (Icc 0 T) t

/-- Equivalence between `IsParticleSystemStrongSolution` and the pathwise Bochner integral
equation on `[0, T]` for a globally Lipschitz drift. -/
theorem isParticleSystemStrongSolution_iff_integral_eq {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    (Θ₀ : Ω → Fin N → Torus d) (Θ : ℝ → Ω → Fin N → Torus d) :
    IsParticleSystemStrongSolution b T Θ₀ Θ ↔
      Θ 0 = Θ₀ ∧
        (∀ t ∈ Icc 0 T, Measurable (Θ t)) ∧
        (∀ ω i, ContinuousOn (fun t ↦ Θ t ω i) (Icc 0 T)) ∧
        ∀ ω i, ∀ t ∈ Icc 0 T,
          Θ t ω i = Θ₀ ω i +
            toTorus d (∫ s in (0 : ℝ)..t, b (Θ s ω i, empiricalTorusMeasure (Θ s ω))) := by
  constructor
  · intro h
    refine ⟨h.init, h.measurable_state, h.continuousOn_traj, fun ω i t ht ↦ ?_⟩
    have hΘ_cont : ContinuousOn (fun s ↦ Θ s ω) (Icc 0 T) :=
      continuousOn_pi.mpr fun j ↦ h.continuousOn_traj ω j
    have hw : ContinuousOn (fun s ↦ b (Θ s ω i, empiricalTorusMeasure (Θ s ω))) (Icc 0 T) :=
      hb.continuous.comp_continuousOn
        ((h.continuousOn_traj ω i).prodMk
          ((continuous_empiricalTorusMeasure d N).comp_continuousOn hΘ_cont))
    have hint := (hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral hT hw).mp
      ⟨h.hasDeriv ω i, h.continuousOn_traj ω i⟩ t ht
    rwa [congr_fun (congr_fun h.init ω) i] at hint
  · rintro ⟨hinit, hmeas, hcont, hint⟩
    refine ⟨hinit, hmeas, hcont, fun ω i t ht ↦ ?_⟩
    have hΘ_cont : ContinuousOn (fun s ↦ Θ s ω) (Icc 0 T) :=
      continuousOn_pi.mpr fun j ↦ hcont ω j
    have hw : ContinuousOn (fun s ↦ b (Θ s ω i, empiricalTorusMeasure (Θ s ω))) (Icc 0 T) :=
      hb.continuous.comp_continuousOn
        ((hcont ω i).prodMk
          ((continuous_empiricalTorusMeasure d N).comp_continuousOn hΘ_cont))
    refine ((hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral hT hw).mpr
      fun u hu ↦ ?_).1 t ht
    rw [congr_fun (congr_fun hinit ω) i]
    exact hint ω i u hu

/-- Integral-equation representation of particle trajectories for
`IsParticleSystemStrongSolution`. -/
theorem IsParticleSystemStrongSolution.integral_eq {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {Θ₀ : Ω → Fin N → Torus d} {Θ : ℝ → Ω → Fin N → Torus d}
    (h : IsParticleSystemStrongSolution b T Θ₀ Θ) (ω : Ω) (i : Fin N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Θ t ω i = Θ₀ ω i +
      toTorus d (∫ s in (0 : ℝ)..t, b (Θ s ω i, empiricalTorusMeasure (Θ s ω))) :=
  ((isParticleSystemStrongSolution_iff_integral_eq hT hb Θ₀ Θ).mp h).2.2.2 ω i t ht

/-! ### Periodic test functions and weak nonlinear continuity equation -/

/-- Coordinatewise `2π`-periodicity of a function on `ℝ^d`. -/
def IsTwoPiPeriodic {d : ℕ} {α : Type*} (φ : (Fin d → ℝ) → α) : Prop :=
  ∀ θ (k : Fin d), φ (Function.update θ k (θ k + 2 * Real.pi)) = φ θ

theorem isTwoPiPeriodic_def {d : ℕ} {α : Type*} :
    (@IsTwoPiPeriodic d α) =
      fun φ ↦ ∀ θ (k : Fin d), φ (Function.update θ k (θ k + 2 * Real.pi)) = φ θ := by rfl

@[simp]
theorem isTwoPiPeriodic_iff {d : ℕ} {α : Type*} {φ : (Fin d → ℝ) → α} :
    IsTwoPiPeriodic φ ↔
      ∀ θ (k : Fin d), φ (Function.update θ k (θ k + 2 * Real.pi)) = φ θ := by rfl

/-- Invariance of a `2π`-periodic function under arbitrary integer-multiple shifts of `2π` in one
coordinate. -/
theorem IsTwoPiPeriodic.update_add_int_mul {d : ℕ} {α : Type*} {φ : (Fin d → ℝ) → α}
    (hφ : IsTwoPiPeriodic φ) (θ : Fin d → ℝ) (k : Fin d) (m : ℤ) :
    φ (Function.update θ k (θ k + m * (2 * Real.pi))) = φ θ := by
  have hstep : ∀ z : ℤ,
      φ (Function.update θ k (θ k + (z + 1 : ℤ) * (2 * Real.pi))) =
        φ (Function.update θ k (θ k + z * (2 * Real.pi))) := fun z ↦ by
    let ψ := Function.update θ k (θ k + z * (2 * Real.pi))
    have heq : Function.update θ k (θ k + (z + 1 : ℤ) * (2 * Real.pi)) =
        Function.update ψ k (ψ k + 2 * Real.pi) := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp only [ψ, Function.update_self]; push_cast; ring
      · simp [ψ, hjk]
    rw [heq]; exact hφ ψ k
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => exact (hstep n).trans ih
  | pred n ih =>
    have hsub : (-(n : ℤ) - 1 + 1 : ℤ) = -(n : ℤ) := by omega
    rw [← hstep (-(n : ℤ) - 1), hsub]
    exact ih

/-- Equality of a `2π`-periodic function on points congruent modulo `2π` in every coordinate. -/
theorem IsTwoPiPeriodic.eq_of_coe_addCircle_eq {d : ℕ} {α : Type*} {φ : (Fin d → ℝ) → α}
    (hφ : IsTwoPiPeriodic φ) {x y : Fin d → ℝ}
    (hxy : ∀ k : Fin d, (x k : AddCircle (2 * Real.pi)) = (y k : AddCircle (2 * Real.pi))) :
    φ x = φ y := by
  suffices ∀ (s : Finset (Fin d)) (u v : Fin d → ℝ),
      (∀ k, (u k : AddCircle (2 * Real.pi)) = (v k : AddCircle (2 * Real.pi))) →
      (∀ k ∉ s, u k = v k) → φ u = φ v from this Finset.univ x y hxy (by simp)
  intro s; induction s using Finset.induction with
  | empty => intro u v _ hall; congr 1; ext k; exact hall k (Finset.notMem_empty k)
  | insert k s _ ih =>
    intro u v hmod hall
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (hmod k))
    let u' := Function.update u k (v k)
    have hu' : u' = Function.update u k (u k + m * (2 * Real.pi)) := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp only [u', Function.update_self, zsmul_eq_mul] at hm ⊢; linarith
      · simp [u', hjk]
    refine (hu' ▸ hφ.update_add_int_mul u k m).symm.trans (ih u' v (fun j ↦ ?_) fun j hj ↦ ?_)
    · by_cases hjk : j = k <;> simp [u', hjk, hmod j]
    · by_cases hjk : j = k
      · subst hjk; simp [u']
      · simp [u', hjk, hall j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjk hj]

/-- Canonical lift of a function on `ℝ^d` to the `2π`-periodic torus via `[0, 2π)` coordinate
representatives. -/
noncomputable def liftPeriodicToTorus {d : ℕ} {α : Type*}
    (g : (Fin d → ℝ) → α) (θ : Torus d) : α :=
  g (fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))

theorem liftPeriodicToTorus_def {d : ℕ} {α : Type*} :
    (@liftPeriodicToTorus d α) = fun g θ ↦
      g (fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ)) := by rfl

theorem liftPeriodicToTorus_apply {d : ℕ} {α : Type*} (g : (Fin d → ℝ) → α) (θ : Torus d) :
    liftPeriodicToTorus g θ = g (fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ)) := by
  rfl

/-- Compatibility of `liftPeriodicToTorus` with the quotient projection `toTorus` for
`2π`-periodic functions. -/
theorem IsTwoPiPeriodic.liftPeriodicToTorus_toTorus {d : ℕ} {α : Type*}
    {g : (Fin d → ℝ) → α} (hg : IsTwoPiPeriodic g) (v : TangentL1 d) :
    liftPeriodicToTorus g (toTorus d v) = g v := by
  rw [liftPeriodicToTorus_apply]
  exact hg.eq_of_coe_addCircle_eq fun k ↦ by rw [AddCircle.coe_equivIco, toTorus_apply]

/-- Continuity on `Torus d` of `liftPeriodicToTorus g` when `g` is continuous and `2π`-periodic. -/
theorem IsTwoPiPeriodic.continuous_liftPeriodicToTorus {d : ℕ} {α : Type*} [TopologicalSpace α]
    {g : (Fin d → ℝ) → α} (hg : IsTwoPiPeriodic g) (hcont : Continuous g) :
    Continuous (liftPeriodicToTorus g) := by
  rw [continuous_iff_continuousAt]; intro θ₀
  let a : Fin d → ℝ := fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ₀ k) : ℝ) - Real.pi
  have hshift : liftPeriodicToTorus g =
      fun θ : Torus d ↦ g (fun k ↦ (AddCircle.equivIco (2 * Real.pi) (a k) (θ k) : ℝ)) := by
    ext θ; rw [liftPeriodicToTorus_apply]
    exact hg.eq_of_coe_addCircle_eq fun k ↦ by rw [AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  rw [hshift]; refine hcont.continuousAt.comp (continuousAt_pi.mpr fun k ↦ ?_)
  have hne : θ₀ k ≠ (a k : AddCircle (2 * Real.pi)) := by
    intro heq
    have hcoe : ((AddCircle.equivIco (2 * Real.pi) 0 (θ₀ k) : ℝ) : AddCircle (2 * Real.pi)) =
        θ₀ k := AddCircle.coe_equivIco
    have hdiff : θ₀ k - (a k : AddCircle (2 * Real.pi)) =
        (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← hcoe, ← QuotientAddGroup.mk_sub]; congr 1; dsimp [a]; ring
    rw [heq, sub_self] at hdiff
    have hnorm := congr_arg norm hdiff
    have hhalf := AddCircle.norm_half_period_eq (2 * Real.pi)
    rw [mul_div_cancel_left₀ _ two_ne_zero, abs_of_pos Real.two_pi_pos,
      mul_div_cancel_left₀ _ two_ne_zero] at hhalf
    rw [norm_zero, hhalf] at hnorm; linarith [Real.pi_pos]
  have hcoord : ContinuousAt (fun θ : Torus d ↦ θ k) θ₀ :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 1 _)).continuousAt
  exact continuous_subtype_val.continuousAt.comp <|
    ContinuousAt.comp (AddCircle.continuousAt_equivIco (2 * Real.pi) (a k) hne) hcoord

/-- Measurability on `Torus d` of `liftPeriodicToTorus g` when `g` is continuous and
`2π`-periodic. -/
theorem IsTwoPiPeriodic.measurable_liftPeriodicToTorus {d : ℕ} {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {g : (Fin d → ℝ) → α} (hg : IsTwoPiPeriodic g) (hcont : Continuous g) :
    Measurable (liftPeriodicToTorus g) :=
  (hg.continuous_liftPeriodicToTorus hcont).measurable

/-- Partial derivative along coordinate `i` of a real-valued function on `ℝ^d`. -/
noncomputable def coordPartial {d : ℕ} (g : (Fin d → ℝ) → ℝ) (i : Fin d)
    (θ : Fin d → ℝ) : ℝ :=
  deriv (fun r ↦ g (Function.update θ i r)) (θ i)

theorem coordPartial_def {d : ℕ} :
    (@coordPartial d) =
      fun g i θ ↦ deriv (fun r ↦ g (Function.update θ i r)) (θ i) := by rfl

@[simp]
theorem coordPartial_apply {d : ℕ} (g : (Fin d → ℝ) → ℝ) (i : Fin d) (θ : Fin d → ℝ) :
    coordPartial g i θ = deriv (fun r ↦ g (Function.update θ i r)) (θ i) := by rfl

/-- Coordinate partial differentiation preserves `2π`-periodicity. -/
theorem IsTwoPiPeriodic.coordPartial {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsTwoPiPeriodic g) (i : Fin d) :
    IsTwoPiPeriodic (coordPartial g i) := by
  intro θ k; simp only [coordPartial_apply]
  by_cases hik : i = k
  · subst hik; simp only [Function.update_self, Function.update_idem]
    let h : ℝ → ℝ := fun r ↦ g (Function.update θ i r)
    have hfun : (fun r ↦ h (r + 2 * Real.pi)) = h := funext fun r ↦ by
      have hupd : Function.update θ i (r + 2 * Real.pi) =
          Function.update (Function.update θ i r) i
            ((Function.update θ i r) i + 2 * Real.pi) := by
        ext j; by_cases hji : j = i <;> simp [hji]
      dsimp [h]; rw [hupd, hg]
    change deriv h (θ i + 2 * Real.pi) = deriv h (θ i)
    rw [← deriv_comp_add_const h (2 * Real.pi) (θ i), hfun]
  · simp only [Function.update_of_ne hik]; congr 1; ext r
    have hcomm : Function.update (Function.update θ k (θ k + 2 * Real.pi)) i r =
        Function.update (Function.update θ i r) k
          ((Function.update θ i r) k + 2 * Real.pi) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hik]
      · by_cases hjk : j = k
        · subst hjk; simp [hji]
        · simp [hji, hjk]
    rw [hcomm, hg]

/-- Space-time Fréchet derivative decomposition along `(1, w)` on `ℝ × (Fin d → ℝ)`. -/
theorem fderiv_time_space_eq_deriv_add_sum_coordPartial {d : ℕ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} {s : ℝ} {x w : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ φ (s, x)) :
    fderiv ℝ φ (s, x) (1, w) =
      deriv (fun r ↦ φ (r, x)) s +
        ∑ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k x * w k := by
  have ht : deriv (fun r ↦ φ (r, x)) s = fderiv ℝ φ (s, x) (1, 0) :=
    (hφ.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).deriv
  have hx : ∀ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k x =
      fderiv ℝ φ (s, x) (0, Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ)) := fun k ↦ by
    let ek : Fin d → ℝ := Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ)
    have hpi : HasDerivAt (fun r : ℝ ↦ Function.update x k r) ek (x k) :=
      hasDerivAt_pi.mpr fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          have hek : ek j = 1 := Pi.single_eq_same j 1
          rw [hek]
          exact (hasDerivAt_id' (x j)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦ Function.update_self j r x)
        · have hek : ek j = 0 := Pi.single_eq_of_ne hjk 1
          rw [hek]
          exact (hasDerivAt_const (x k) (x j)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦ Function.update_of_ne hjk r x)
    have hk2 : HasDerivAt (fun r : ℝ ↦ (s, Function.update x k r)) (0, ek) (x k) :=
      (hasDerivAt_const (x k) s).prodMk hpi
    have hf' : HasFDerivAt φ (fderiv ℝ φ (s, x)) (s, Function.update x k (x k)) := by
      simpa only [Function.update_eq_self] using hφ.hasFDerivAt
    rw [coordPartial_apply]
    exact (hf'.comp_hasDerivAt (x k) hk2).deriv
  have hvec : ((1 : ℝ), w) =
      (1, 0) + ∑ k : Fin d, w k • ((0 : ℝ), Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (funext fun j ↦ by simp [Prod.snd_sum, Pi.single_apply])
  rw [hvec, map_add, map_sum, ht]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k, map_smul, smul_eq_mul, mul_comm]

/-- Transport generator acting on space-time periodic `C¹` test functions for the nonlinear
continuity equation on the torus. -/
noncomputable def torusContinuityGen {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (μ : ℝ → ProbabilityMeasure (Torus d))
    (s : ℝ) (θ : Torus d) : ℝ :=
  liftPeriodicToTorus
    (fun x ↦ deriv (fun r ↦ φ (r, x)) s +
      ∑ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k x * b (θ, μ s) k) θ

theorem torusContinuityGen_def {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (μ : ℝ → ProbabilityMeasure (Torus d)) :
    torusContinuityGen b φ μ = fun s θ ↦
      liftPeriodicToTorus
        (fun x ↦ deriv (fun r ↦ φ (r, x)) s +
          ∑ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k x * b (θ, μ s) k) θ := by rfl

@[simp]
theorem torusContinuityGen_apply {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (μ : ℝ → ProbabilityMeasure (Torus d))
    (s : ℝ) (θ : Torus d) :
    torusContinuityGen b φ μ s θ =
      deriv (fun r ↦ φ (r, fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))) s +
        ∑ k : Fin d,
          coordPartial (fun y ↦ φ (s, y)) k
            (fun j ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ j) : ℝ)) *
            b (θ, μ s) k := by rfl

/-- Evaluation of `torusContinuityGen` on `toTorus d v` for spatially `2π`-periodic test
functions. -/
theorem torusContinuityGen_toTorus {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hper : ∀ t, IsTwoPiPeriodic (fun x ↦ φ (t, x)))
    (μ : ℝ → ProbabilityMeasure (Torus d)) (s : ℝ) (v : TangentL1 d) :
    torusContinuityGen b φ μ s (toTorus d v) =
      deriv (fun r ↦ φ (r, v)) s +
        ∑ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k v * b (toTorus d v, μ s) k := by
  have hg : IsTwoPiPeriodic (fun x ↦ deriv (fun r ↦ φ (r, x)) s +
      ∑ k : Fin d, coordPartial (fun y ↦ φ (s, y)) k x * b (toTorus d v, μ s) k) := fun x k ↦ by
    have ht : (fun r ↦ φ (r, Function.update x k (x k + 2 * Real.pi))) = fun r ↦ φ (r, x) :=
      funext fun r ↦ hper r x k
    simp only [ht, add_right_inj]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hper s).coordPartial j x k]
  exact hg.liftPeriodicToTorus_toTorus v

/-- Space-time Fréchet derivative representation of `torusContinuityGen` for differentiable test
functions. -/
theorem torusContinuityGen_eq_fderiv_lift {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hdiff : Differentiable ℝ φ)
    (μ : ℝ → ProbabilityMeasure (Torus d)) (s : ℝ) (θ : Torus d) :
    torusContinuityGen b φ μ s θ =
      liftPeriodicToTorus
        (fun x ↦ fderiv ℝ φ (s, x) (1, WithLp.ofLp (b (θ, μ s)))) θ := by
  rw [torusContinuityGen_apply, liftPeriodicToTorus_apply,
    fderiv_time_space_eq_deriv_add_sum_coordPartial (hdiff _)]

/-- Weak solution on `[0, T]` to the nonlinear continuity equation on the `d`-dimensional torus. -/
structure IsNonlinearContinuitySolution {d : ℕ}
    (b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d)
    (T : ℝ) (μ₀ : ProbabilityMeasure (Torus d))
    (μ : ℝ → ProbabilityMeasure (Torus d)) : Prop where
  init : μ 0 = μ₀
  continuousOn_measure : ContinuousOn μ (Icc 0 T)
  weak_eq : ∀ (φ : ℝ × (Fin d → ℝ) → ℝ), ContDiff ℝ 1 φ →
    (∀ t, IsTwoPiPeriodic (fun x ↦ φ (t, x))) →
    ∀ t ∈ Icc 0 T,
      ∫ θ, liftPeriodicToTorus (fun x ↦ φ (t, x)) θ ∂(μ t : Measure (Torus d)) -
        ∫ θ, liftPeriodicToTorus (fun x ↦ φ (0, x)) θ ∂(μ₀ : Measure (Torus d)) =
      ∫ s in (0 : ℝ)..t, ∫ θ, torusContinuityGen b φ μ s θ ∂(μ s : Measure (Torus d))

end Papers.arxiv_2501_14660
