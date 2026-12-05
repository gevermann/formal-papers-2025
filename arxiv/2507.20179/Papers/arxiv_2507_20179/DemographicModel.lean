module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Propagators and Two-Cohort McKendrick–von Foerster Solution

This module formalizes the characteristic propagators and closed-form two-cohort solution of the
age-structured McKendrick–von Foerster demographic partial differential equation with immigration:
$$\frac{\partial u}{\partial t} + \frac{\partial u}{\partial a} = -\mu(a, t)\,u(a, t) + \xi(a, t),
  \qquad u(0, t) = \alpha(t), \qquad u(a, t_0) = u_0(a).$$

## Main declarations

* `Papers.arxiv_2507_20179.charCumHazard`, `Papers.arxiv_2507_20179.charSurvival`,
  `Papers.arxiv_2507_20179.charPropagate`: cumulative hazard, exponential survival factor, and
  inhomogeneous Duhamel propagator along characteristic rays $(a_0 + s, t_0 + s)$.
* `Papers.arxiv_2507_20179.charPropagate_eq_duhamel`,
  `Papers.arxiv_2507_20179.hasDerivAt_charPropagate`,
  `Papers.arxiv_2507_20179.charPropagate_add`,
  `Papers.arxiv_2507_20179.continuous_uncurry_charPropagate`,
  `Papers.arxiv_2507_20179.charPropagate_pos`: Duhamel kernel identity, characteristic ODE
  satisfaction, semigroup property, joint continuity, and strict positivity.
* `Papers.arxiv_2507_20179.demographicSol`, `Papers.arxiv_2507_20179.demographicSol_init`,
  `Papers.arxiv_2507_20179.demographicSol_birth`,
  `Papers.arxiv_2507_20179.continuous_uncurry_demographicSol`,
  `Papers.arxiv_2507_20179.demographicSol_pos`: two-cohort method-of-characteristics solution,
  initial/boundary evaluations, joint continuity, and strict positivity.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Section 2
  (`\label{sec:model}`, lines 119–132) and Eq. (1) (`\label{demographicModel}`, lines 126–131).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

open MeasureTheory Set intervalIntegral
open scoped Topology

section CharacteristicOperators

/-- Cumulative mortality hazard integrated along the characteristic ray `(a₀ + τ, t₀ + τ)` for
elapsed time `τ ∈ [0, s]`. -/
noncomputable def charCumHazard (μ : ℝ → ℝ → ℝ) (a₀ t₀ s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, μ (a₀ + τ) (t₀ + τ)

/-- Unfolded function-level formula for `charCumHazard`. -/
theorem charCumHazard_def (μ : ℝ → ℝ → ℝ) :
    charCumHazard μ = fun a₀ t₀ s ↦ ∫ τ in (0 : ℝ)..s, μ (a₀ + τ) (t₀ + τ) := rfl

@[simp, grind =]
theorem charCumHazard_apply (μ : ℝ → ℝ → ℝ) (a₀ t₀ s : ℝ) :
    charCumHazard μ a₀ t₀ s = ∫ τ in (0 : ℝ)..s, μ (a₀ + τ) (t₀ + τ) := rfl

@[grind =]
theorem charCumHazard_zero (μ : ℝ → ℝ → ℝ) (a₀ t₀ : ℝ) :
    charCumHazard μ a₀ t₀ 0 = 0 := by simp

/-- Exponential cohort survival factor `exp(-∫₀ˢ μ(a₀ + τ, t₀ + τ) dτ)` along a characteristic
ray starting at `(a₀, t₀)`. -/
noncomputable def charSurvival (μ : ℝ → ℝ → ℝ) (a₀ t₀ s : ℝ) : ℝ :=
  Real.exp (-charCumHazard μ a₀ t₀ s)

/-- Unfolded function-level formula for `charSurvival`. -/
theorem charSurvival_def (μ : ℝ → ℝ → ℝ) :
    charSurvival μ = fun a₀ t₀ s ↦ Real.exp (-charCumHazard μ a₀ t₀ s) := rfl

@[simp, grind =]
theorem charSurvival_apply (μ : ℝ → ℝ → ℝ) (a₀ t₀ s : ℝ) :
    charSurvival μ a₀ t₀ s = Real.exp (-charCumHazard μ a₀ t₀ s) := rfl

@[grind =]
theorem charSurvival_zero (μ : ℝ → ℝ → ℝ) (a₀ t₀ : ℝ) :
    charSurvival μ a₀ t₀ 0 = 1 := by simp

/-- The characteristic survival factor is strictly positive everywhere. -/
theorem charSurvival_pos (μ : ℝ → ℝ → ℝ) (a₀ t₀ s : ℝ) :
    0 < charSurvival μ a₀ t₀ s := Real.exp_pos _

/-- Inhomogeneous variation-of-constants propagator evolving an initial value `initVal` from
`(a₀, t₀)` along the characteristic ray `(a₀ + s, t₀ + s)` under mortality hazard `μ` and
immigration source `ξ`. -/
noncomputable def charPropagate (μ ξ : ℝ → ℝ → ℝ) (initVal a₀ t₀ s : ℝ) : ℝ :=
  charSurvival μ a₀ t₀ s *
    (initVal + ∫ r in (0 : ℝ)..s, ξ (a₀ + r) (t₀ + r) * Real.exp (charCumHazard μ a₀ t₀ r))

/-- Unfolded function-level formula for `charPropagate`. -/
theorem charPropagate_def (μ ξ : ℝ → ℝ → ℝ) :
    charPropagate μ ξ = fun initVal a₀ t₀ s ↦
      charSurvival μ a₀ t₀ s *
        (initVal + ∫ r in (0 : ℝ)..s, ξ (a₀ + r) (t₀ + r) * Real.exp (charCumHazard μ a₀ t₀ r)) :=
  rfl

@[simp, grind =]
theorem charPropagate_apply (μ ξ : ℝ → ℝ → ℝ) (initVal a₀ t₀ s : ℝ) :
    charPropagate μ ξ initVal a₀ t₀ s =
      charSurvival μ a₀ t₀ s *
        (initVal + ∫ r in (0 : ℝ)..s, ξ (a₀ + r) (t₀ + r) * Real.exp (charCumHazard μ a₀ t₀ r)) :=
  rfl

@[grind =]
theorem charPropagate_zero (μ ξ : ℝ → ℝ → ℝ) (initVal a₀ t₀ : ℝ) :
    charPropagate μ ξ initVal a₀ t₀ 0 = initVal := by simp

/-- Two characteristic propagations sharing `(μ, ξ, a₀, t₀, s)` differ linearly by their initial
value scaled by `charSurvival μ a₀ t₀ s`. -/
theorem charPropagate_sub_left (μ ξ : ℝ → ℝ → ℝ) (v₁ v₂ a₀ t₀ s : ℝ) :
    charPropagate μ ξ v₁ a₀ t₀ s - charPropagate μ ξ v₂ a₀ t₀ s =
      (v₁ - v₂) * charSurvival μ a₀ t₀ s := by
  rw [charPropagate_apply, charPropagate_apply]; ring

/-- Scaling identity `(∫ τ in 0..s, f τ) = s * ∫ θ in 0..1, f (s * θ)`. -/
theorem integral_zero_to_eq_mul_unit (f : ℝ → ℝ) (s : ℝ) :
    (∫ τ in (0 : ℝ)..s, f τ) = s * ∫ θ in (0 : ℝ)..1, f (s * θ) := by
  simpa only [mul_zero, mul_one, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f s).symm

/-- **Duhamel kernel representation along characteristics.** When `τ ↦ μ (a₀ + τ) (t₀ + τ)` is
continuous on `[0, s]` (`0 ≤ s`), `charPropagate` decomposes into the attenuated initial cohort
plus the integrated immigrant cohorts weighted by residual survival
`exp(-∫_r^s μ(a₀ + τ, t₀ + τ) dτ)`. -/
theorem charPropagate_eq_duhamel {μ ξ : ℝ → ℝ → ℝ} {a₀ t₀ s : ℝ} (initVal : ℝ) (hs : 0 ≤ s)
    (hμ : ContinuousOn (fun τ ↦ μ (a₀ + τ) (t₀ + τ)) (Icc 0 s)) :
    charPropagate μ ξ initVal a₀ t₀ s =
      initVal * charSurvival μ a₀ t₀ s +
        ∫ r in (0 : ℝ)..s,
          ξ (a₀ + r) (t₀ + r) * Real.exp (-∫ τ in r..s, μ (a₀ + τ) (t₀ + τ)) := by
  rw [charPropagate_apply, mul_add, mul_comm (charSurvival μ a₀ t₀ s) initVal,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs] at hr
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hμ.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
    ((hμ.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2)
  have hexp : -charCumHazard μ a₀ t₀ s + charCumHazard μ a₀ t₀ r =
      -∫ τ in r..s, μ (a₀ + τ) (t₀ + τ) := by
    simp only [charCumHazard_apply]; linarith
  rw [charSurvival_apply, show Real.exp (-charCumHazard μ a₀ t₀ s) *
      (ξ (a₀ + r) (t₀ + r) * Real.exp (charCumHazard μ a₀ t₀ r)) =
    ξ (a₀ + r) (t₀ + r) * (Real.exp (-charCumHazard μ a₀ t₀ s) *
      Real.exp (charCumHazard μ a₀ t₀ r)) by ring, ← Real.exp_add, hexp]

/-- Derivative of `s ↦ charCumHazard μ a₀ t₀ s` when `μ` is continuous along the ray. -/
theorem hasDerivAt_charCumHazard {μ : ℝ → ℝ → ℝ} {a₀ t₀ : ℝ}
    (hμ : Continuous (fun s ↦ μ (a₀ + s) (t₀ + s))) (s : ℝ) :
    HasDerivAt (charCumHazard μ a₀ t₀) (μ (a₀ + s) (t₀ + s)) s := by
  rw [charCumHazard_def]
  exact intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable 0 s)
    (hμ.stronglyMeasurableAtFilter volume (𝓝 s)) hμ.continuousAt

/-- Derivative of `s ↦ charSurvival μ a₀ t₀ s` when `μ` is continuous along the ray. -/
theorem hasDerivAt_charSurvival {μ : ℝ → ℝ → ℝ} {a₀ t₀ : ℝ}
    (hμ : Continuous (fun s ↦ μ (a₀ + s) (t₀ + s))) (s : ℝ) :
    HasDerivAt (charSurvival μ a₀ t₀) (-μ (a₀ + s) (t₀ + s) * charSurvival μ a₀ t₀ s) s := by
  have h : HasDerivAt (fun r ↦ Real.exp (-charCumHazard μ a₀ t₀ r))
      (Real.exp (-charCumHazard μ a₀ t₀ s) * -μ (a₀ + s) (t₀ + s)) s :=
    ((hasDerivAt_charCumHazard hμ s).neg).exp
  rw [charSurvival_def]
  exact h.congr_deriv (by ring)

/-- **Characteristic ODE satisfaction.** When `μ` and `ξ` are continuous along `(a₀ + s, t₀ + s)`,
`s ↦ charPropagate μ ξ initVal a₀ t₀ s` satisfies
`y'(s) = -μ(a₀ + s, t₀ + s) y(s) + ξ(a₀ + s, t₀ + s)` for every `s : ℝ`. -/
theorem hasDerivAt_charPropagate {μ ξ : ℝ → ℝ → ℝ} {a₀ t₀ : ℝ} (initVal : ℝ)
    (hμ : Continuous (fun s ↦ μ (a₀ + s) (t₀ + s)))
    (hξ : Continuous (fun s ↦ ξ (a₀ + s) (t₀ + s))) (s : ℝ) :
    HasDerivAt (charPropagate μ ξ initVal a₀ t₀)
      (-μ (a₀ + s) (t₀ + s) * charPropagate μ ξ initVal a₀ t₀ s + ξ (a₀ + s) (t₀ + s)) s := by
  have hCumCont : Continuous (charCumHazard μ a₀ t₀) :=
    (show Differentiable ℝ (charCumHazard μ a₀ t₀) from
      fun r ↦ (hasDerivAt_charCumHazard hμ r).differentiableAt).continuous
  let g : ℝ → ℝ := fun r ↦ ξ (a₀ + r) (t₀ + r) * Real.exp (charCumHazard μ a₀ t₀ r)
  have hgCont : Continuous g := hξ.mul (Real.continuous_exp.comp hCumCont)
  have hIntDeriv : HasDerivAt (fun r ↦ initVal + ∫ τ in (0 : ℝ)..r, g τ) (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hgCont.intervalIntegrable 0 s)
      (hgCont.stronglyMeasurableAtFilter volume (𝓝 s)) hgCont.continuousAt).const_add initVal
  have hProd : HasDerivAt
      (fun r ↦ charSurvival μ a₀ t₀ r * (initVal + ∫ τ in (0 : ℝ)..r, g τ))
      (-μ (a₀ + s) (t₀ + s) * charSurvival μ a₀ t₀ s * (initVal + ∫ τ in (0 : ℝ)..s, g τ) +
        charSurvival μ a₀ t₀ s * g s) s :=
    (hasDerivAt_charSurvival hμ s).mul hIntDeriv
  change HasDerivAt (fun r ↦ charSurvival μ a₀ t₀ r * (initVal + ∫ τ in (0 : ℝ)..r, g τ))
    (-μ (a₀ + s) (t₀ + s) * charPropagate μ ξ initVal a₀ t₀ s + ξ (a₀ + s) (t₀ + s)) s
  refine hProd.congr_deriv ?_
  have hexp : charSurvival μ a₀ t₀ s * Real.exp (charCumHazard μ a₀ t₀ s) = 1 := by
    rw [charSurvival_apply, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hring : -μ (a₀ + s) (t₀ + s) * charSurvival μ a₀ t₀ s *
        (initVal + ∫ τ in (0 : ℝ)..s, g τ) + charSurvival μ a₀ t₀ s * g s =
      -μ (a₀ + s) (t₀ + s) * charPropagate μ ξ initVal a₀ t₀ s +
        ξ (a₀ + s) (t₀ + s) * (charSurvival μ a₀ t₀ s * Real.exp (charCumHazard μ a₀ t₀ s)) := by
    simp only [charPropagate_apply, g]; ring
  rw [hring, hexp, mul_one]

/-- Semigroup (cocycle) property of `charPropagate` along characteristic rays under continuous
rates `μ` and `ξ`. -/
theorem charPropagate_add {μ ξ : ℝ → ℝ → ℝ} (hμ : Continuous (Function.uncurry μ))
    (hξ : Continuous (Function.uncurry ξ)) (initVal a₀ t₀ s₁ s₂ : ℝ) :
    charPropagate μ ξ initVal a₀ t₀ (s₁ + s₂) =
      charPropagate μ ξ (charPropagate μ ξ initVal a₀ t₀ s₁) (a₀ + s₁) (t₀ + s₁) s₂ := by
  have hμRay : Continuous (fun τ ↦ μ (a₀ + τ) (t₀ + τ)) := by fun_prop
  have hCumSplit : ∀ r : ℝ, charCumHazard μ a₀ t₀ (s₁ + r) =
      charCumHazard μ a₀ t₀ s₁ + charCumHazard μ (a₀ + s₁) (t₀ + s₁) r := by
    intro r
    simp only [charCumHazard_apply]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hμRay.intervalIntegrable 0 s₁)
      (hμRay.intervalIntegrable s₁ (s₁ + r))]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun τ ↦ μ (a₀ + τ) (t₀ + τ)) s₁ (a := 0) (b := r)
    rw [zero_add, add_comm r s₁] at hshift
    rw [← hshift]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [add_assoc, add_comm s₁]
  have hCumCont : Continuous (charCumHazard μ a₀ t₀) :=
    (show Differentiable ℝ (charCumHazard μ a₀ t₀) from
      fun r ↦ (hasDerivAt_charCumHazard hμRay r).differentiableAt).continuous
  have hξRay : Continuous (fun τ ↦ ξ (a₀ + τ) (t₀ + τ) * Real.exp (charCumHazard μ a₀ t₀ τ)) :=
    (by fun_prop : Continuous fun τ ↦ ξ (a₀ + τ) (t₀ + τ)).mul (Real.continuous_exp.comp hCumCont)
  have hSrcSplit :
      (∫ τ in (0 : ℝ)..(s₁ + s₂), ξ (a₀ + τ) (t₀ + τ) * Real.exp (charCumHazard μ a₀ t₀ τ)) =
        (∫ τ in (0 : ℝ)..s₁, ξ (a₀ + τ) (t₀ + τ) * Real.exp (charCumHazard μ a₀ t₀ τ)) +
          Real.exp (charCumHazard μ a₀ t₀ s₁) * ∫ r in (0 : ℝ)..s₂,
            ξ (a₀ + s₁ + r) (t₀ + s₁ + r) * Real.exp (charCumHazard μ (a₀ + s₁) (t₀ + s₁) r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hξRay.intervalIntegrable 0 s₁)
      (hξRay.intervalIntegrable s₁ (s₁ + s₂))]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun τ ↦ ξ (a₀ + τ) (t₀ + τ) * Real.exp (charCumHazard μ a₀ t₀ τ)) s₁ (a := 0) (b := s₂)
    rw [zero_add, add_comm s₂ s₁] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hr := hCumSplit r
    rw [show s₁ + r = r + s₁ by ring] at hr
    rw [hr, Real.exp_add]; simp only [add_assoc, add_comm s₁]; ring
  have hSurvSplit : charSurvival μ a₀ t₀ (s₁ + s₂) =
      charSurvival μ a₀ t₀ s₁ * charSurvival μ (a₀ + s₁) (t₀ + s₁) s₂ := by
    simp only [charSurvival_apply, hCumSplit s₂, neg_add, Real.exp_add]
  have hexpCancel : charSurvival μ a₀ t₀ s₁ * Real.exp (charCumHazard μ a₀ t₀ s₁) = 1 := by
    rw [charSurvival_apply, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [charPropagate_apply]
  rw [hSurvSplit, hSrcSplit]
  linear_combination (∫ r in (0 : ℝ)..s₂,
    ξ (a₀ + s₁ + r) (t₀ + s₁ + r) * Real.exp (charCumHazard μ (a₀ + s₁) (t₀ + s₁) r)) *
    charSurvival μ (a₀ + s₁) (t₀ + s₁) s₂ * hexpCancel

/-- Closed-form two-cohort method-of-characteristics solution of the McKendrick–von Foerster
demographic equation with mortality hazard `μ`, immigration `ξ`, birth inflow `α`, and initial age
profile `u₀` at time `t₀`. -/
noncomputable def demographicSol (t₀ : ℝ) (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if t - t₀ ≤ a then
    charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ (t - t₀)
  else
    charPropagate μ ξ (α (t - a)) 0 (t - a) a

/-- Unfolded formula for `demographicSol`. -/
theorem demographicSol_def (t₀ : ℝ) (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (a t : ℝ) :
    demographicSol t₀ μ ξ α u₀ a t =
      if t - t₀ ≤ a then
        charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ (t - t₀)
      else
        charPropagate μ ξ (α (t - a)) 0 (t - a) a := rfl

/-- Evaluation of `demographicSol` on the initial-cohort region `t - t₀ ≤ a`. -/
theorem demographicSol_of_sub_le {t₀ : ℝ} (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) {a t : ℝ}
    (h : t - t₀ ≤ a) :
    demographicSol t₀ μ ξ α u₀ a t =
      charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ (t - t₀) := by
  simp only [demographicSol_def, h, ↓reduceIte]

/-- Evaluation of `demographicSol` on the birth-cohort region `a < t - t₀`. -/
theorem demographicSol_of_lt_sub {t₀ : ℝ} (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) {a t : ℝ}
    (h : a < t - t₀) :
    demographicSol t₀ μ ξ α u₀ a t = charPropagate μ ξ (α (t - a)) 0 (t - a) a := by
  simp only [demographicSol_def, h.not_ge, ↓reduceIte]

/-- At initial time `t = t₀`, `demographicSol` recovers `u₀ a` for every `0 ≤ a`. -/
@[simp]
theorem demographicSol_init {t₀ : ℝ} (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    demographicSol t₀ μ ξ α u₀ a t₀ = u₀ a := by
  rw [demographicSol_of_sub_le μ ξ α u₀ (by simpa using ha)]; simp

/-- At age `a = 0` and any `t > t₀`, `demographicSol` recovers the birth inflow `α t`. -/
@[simp]
theorem demographicSol_birth {t₀ : ℝ} (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) {t : ℝ} (ht : t₀ < t) :
    demographicSol t₀ μ ξ α u₀ 0 t = α t := by
  rw [demographicSol_of_lt_sub μ ξ α u₀ (sub_pos.mpr ht)]; simp

/-- When corner compatibility `u₀ 0 = α t₀` holds, `demographicSol` agrees with `α t` at `a = 0`
for all `t ≥ t₀`. -/
theorem demographicSol_birth_of_le {t₀ : ℝ} (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) {t : ℝ}
    (ht : t₀ ≤ t) (hcompat : u₀ 0 = α t₀) :
    demographicSol t₀ μ ξ α u₀ 0 t = α t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [demographicSol_init μ ξ α u₀ le_rfl, hcompat]
  · exact demographicSol_birth μ ξ α u₀ hlt

private lemma continuous_parametric_zero_to_var {X : Type*} [TopologicalSpace X] {g : X × ℝ → ℝ}
    (hg : Continuous g) :
    Continuous (fun p : X × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, g (p.1, τ)) := by
  have heq : (fun p : X × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, g (p.1, τ)) =
      fun p : X × ℝ ↦ p.2 * ∫ θ in (0 : ℝ)..1, g (p.1, p.2 * θ) := by
    ext p; exact integral_zero_to_eq_mul_unit (fun τ ↦ g (p.1, τ)) p.2
  rw [heq]
  have hInt : Continuous (fun p : X × ℝ ↦ ∫ θ in (0 : ℝ)..1, g (p.1, p.2 * θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : X × ℝ) (θ : ℝ) ↦ g (p.1, p.2 * θ)) (by fun_prop) 0 1
  fun_prop

/-- Joint continuity of `charPropagate` on `ℝ × ℝ × ℝ × ℝ` when `μ` and `ξ` are continuous. -/
theorem continuous_uncurry_charPropagate {μ ξ : ℝ → ℝ → ℝ}
    (hμ : Continuous (Function.uncurry μ)) (hξ : Continuous (Function.uncurry ξ)) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ charPropagate μ ξ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hCum : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ charCumHazard μ q.1.1 q.1.2 q.2) := by
    simpa only [charCumHazard_apply] using
      continuous_parametric_zero_to_var (g := fun p : (ℝ × ℝ) × ℝ ↦ μ (p.1.1 + p.2) (p.1.2 + p.2))
        (by fun_prop)
  have hSrc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      ∫ r in (0 : ℝ)..q.2, ξ (q.1.1 + r) (q.1.2 + r) *
        Real.exp (charCumHazard μ q.1.1 q.1.2 r)) :=
    continuous_parametric_zero_to_var
      (g := fun p : (ℝ × ℝ) × ℝ ↦
        ξ (p.1.1 + p.2) (p.1.2 + p.2) * Real.exp (charCumHazard μ p.1.1 p.1.2 p.2))
      (by fun_prop)
  have hCum4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ charCumHazard μ p.2.1 p.2.2.1 p.2.2.2) :=
    hCum.comp ((continuous_snd.fst.prodMk continuous_snd.snd.fst).prodMk continuous_snd.snd.snd)
  have hSrc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      ∫ r in (0 : ℝ)..p.2.2.2, ξ (p.2.1 + r) (p.2.2.1 + r) *
        Real.exp (charCumHazard μ p.2.1 p.2.2.1 r)) :=
    hSrc.comp ((continuous_snd.fst.prodMk continuous_snd.snd.fst).prodMk continuous_snd.snd.snd)
  simp only [charPropagate_apply, charSurvival_apply]; fun_prop

/-- Joint continuity of `demographicSol` on `ℝ × ℝ` when `μ`, `ξ`, `α`, and `u₀` are continuous
and satisfy zeroth-order corner compatibility `u₀ 0 = α t₀`. -/
theorem continuous_uncurry_demographicSol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    (hμ : Continuous (Function.uncurry μ)) (hξ : Continuous (Function.uncurry ξ))
    (hα : Continuous α) (hu₀ : Continuous u₀) (hcompat : u₀ 0 = α t₀) :
    Continuous (Function.uncurry (demographicSol t₀ μ ξ α u₀)) := by
  have hProp := continuous_uncurry_charPropagate hμ hξ
  have hF₁ : Continuous (fun p : ℝ × ℝ ↦
      charPropagate μ ξ (u₀ (p.1 - (p.2 - t₀))) (p.1 - (p.2 - t₀)) t₀ (p.2 - t₀)) :=
    hProp.comp ((hu₀.comp (continuous_fst.sub (continuous_snd.sub continuous_const))).prodMk
      ((continuous_fst.sub (continuous_snd.sub continuous_const)).prodMk
        (continuous_const.prodMk (continuous_snd.sub continuous_const))))
  have hF₂ : Continuous (fun p : ℝ × ℝ ↦
      charPropagate μ ξ (α (p.2 - p.1)) 0 (p.2 - p.1) p.1) :=
    hProp.comp ((hα.comp (continuous_snd.sub continuous_fst)).prodMk
      (continuous_const.prodMk ((continuous_snd.sub continuous_fst).prodMk continuous_fst)))
  refine Continuous.if_le hF₁ hF₂ (continuous_snd.sub continuous_const) continuous_fst fun p hp ↦ ?_
  rw [show p.1 - (p.2 - t₀) = 0 by linarith, show p.2 - p.1 = t₀ by linarith, hp, hcompat]

/-- Strict positivity of `charPropagate` along forward characteristic segments from positive
initial data and nonnegative immigration under continuous rates. -/
theorem charPropagate_pos {μ ξ : ℝ → ℝ → ℝ} {initVal a₀ t₁ s : ℝ} (hs : 0 ≤ s)
    (hinit : 0 < initVal) (hμ : Continuous (Function.uncurry μ))
    (hξ : Continuous (Function.uncurry ξ))
    (hξ_nonneg : ∀ r ∈ Icc 0 s, 0 ≤ ξ (a₀ + r) (t₁ + r)) :
    0 < charPropagate μ ξ initVal a₀ t₁ s := by
  have hμRay : Continuous (fun r ↦ μ (a₀ + r) (t₁ + r)) := by fun_prop
  have hξRay : Continuous (fun r ↦ ξ (a₀ + r) (t₁ + r)) := by fun_prop
  let w : ℝ → ℝ := fun r ↦ Real.exp (charCumHazard μ a₀ t₁ r) * charPropagate μ ξ initVal a₀ t₁ r
  have hwDeriv : ∀ r : ℝ,
      HasDerivAt w (Real.exp (charCumHazard μ a₀ t₁ r) * ξ (a₀ + r) (t₁ + r)) r := fun r ↦
    ((hasDerivAt_charCumHazard hμRay r).exp.mul
      (hasDerivAt_charPropagate initVal hμRay hξRay r)).congr_deriv (by ring)
  have hwMono : MonotoneOn w (Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun r _ ↦ (hwDeriv r).differentiableAt.continuousAt.continuousWithinAt)
      (fun r _ ↦ (hwDeriv r).hasDerivWithinAt)
      (fun r hr ↦ mul_nonneg (Real.exp_pos _).le (hξ_nonneg r (interior_subset hr)))
  have hw0 : w 0 = initVal := by simp [w]
  have hle : w 0 ≤ w s := hwMono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  rw [hw0] at hle
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (charCumHazard μ a₀ t₁ s))).mp (hinit.trans_le hle)

/-- **Strict positivity of the demographic population density.** For positive initial distribution
`u₀ > 0` on `[0, ∞)`, positive birth inflow `α > 0` on `[t₀, ∞)`, and nonnegative immigration
`ξ ≥ 0` on `[0, ∞) × [t₀, ∞)` under continuous `μ` and `ξ`, `demographicSol` is strictly positive
throughout `[0, ∞) × [t₀, ∞)`. -/
theorem demographicSol_pos {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ} {a t : ℝ}
    (ha : 0 ≤ a) (ht : t₀ ≤ t) (hu₀ : ∀ x ≥ 0, 0 < u₀ x) (hα : ∀ τ ≥ t₀, 0 < α τ)
    (hξ_nonneg : ∀ x ≥ 0, ∀ τ ≥ t₀, 0 ≤ ξ x τ)
    (hμ : Continuous (Function.uncurry μ)) (hξ : Continuous (Function.uncurry ξ)) :
    0 < demographicSol t₀ μ ξ α u₀ a t := by
  by_cases h : t - t₀ ≤ a
  · rw [demographicSol_of_sub_le μ ξ α u₀ h]
    exact charPropagate_pos (sub_nonneg.mpr ht) (hu₀ _ (sub_nonneg.mpr h)) hμ hξ
      (fun r hr ↦ hξ_nonneg _ (add_nonneg (sub_nonneg.mpr h) hr.1) _ (by linarith [hr.1]))
  · push Not at h
    rw [demographicSol_of_lt_sub μ ξ α u₀ h]
    exact charPropagate_pos ha (hα _ (by linarith)) hμ hξ
      (fun r hr ↦ hξ_nonneg _ (by linarith [hr.1]) _ (by linarith [hr.1]))

end CharacteristicOperators

end Papers.arxiv_2507_20179
