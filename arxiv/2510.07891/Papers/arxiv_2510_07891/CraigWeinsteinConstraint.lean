module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Signature `(2, 2)` Craig--Weinstein Fourier-Cone Constraint and Nonlocality

Formalizes the nonlocal Fourier-cone constraint for the split-signature `(2, 2)` ultrahyperbolic
wave equation cited in Section 3 of Miguel Bermudez, *Metric Signature as an Auxiliary Order
Parameter: A Causal Viability Criterion* (`arXiv:2510.07891v1`), following John (1938) and
Craig--Weinstein (2009).

In coordinates $(t_2, y) = (t_2, t_1, x_1, x_2) \in \mathbb{R} \times \mathbb{R}^3$, the split
`(2, 2)` ultrahyperbolic PDE
$$
  -\partial_{t_2}^2 u - \partial_{t_1}^2 u + \partial_{x_1}^2 u + \partial_{x_2}^2 u = 0
$$
becomes in spatial Fourier variables $\eta = (\eta_0, \eta_1, \eta_2)$ (dual to $(t_1, x_1, x_2)$)
$$
  \partial_{t_2}^2 \hat{u}(t_2, \eta)
  = (2\pi)^2 (\eta_0^2 - \eta_1^2 - \eta_2^2)\,\hat{u}(t_2, \eta)
  = -(2\pi)^2 (\eta_1^2 + \eta_2^2 - \eta_0^2)\,\hat{u}(t_2, \eta).
$$
Thus modes with $\eta_1^2 + \eta_2^2 < \eta_0^2$ satisfy $z'' = \kappa^2 z$ ($\kappa > 0$) and
cannot remain globally bounded unless they vanish (`craigWeinstein_mode_constraint`), whereas
modes in the oscillatory cone `InHyperbolicCone` ($\eta_0^2 \le \eta_1^2 + \eta_2^2$) evolve
oscillatorily and generate a global `(2, 2)` solution (`craigWeinstein_fourier_wellPosed`, with
nonzero Schwartz witness `craigWeinstein_fourier_wellPosed_nonvacuous`).
By analytic continuation of complexified Fourier slices, any continuous compactly supported datum
satisfying the cone constraint vanishes identically (`craigWeinstein_constraint_nonlocal`).

## Main declarations

* `Papers.arxiv_2510_07891.craigWeinstein_mode_constraint`: every globally bounded $C^2$ solution
  of $z'' - \kappa^2 z = 0$ ($\kappa > 0$) vanishes identically; contrasted with bounded oscillatory
  solutions (`oscillatory_cexp_bounded_and_solves`, `oscillatory_cos_bounded_and_solves`,
  `oscillatory_sin_bounded_and_solves`) for $\mu \le 0$.
* `Papers.arxiv_2510_07891.InHyperbolicCone`, `Papers.arxiv_2510_07891.cwFreq`,
  `Papers.arxiv_2510_07891.cwMultiplier`, `Papers.arxiv_2510_07891.cwSolution`,
  `Papers.arxiv_2510_07891.craigWeinstein_fourier_wellPosed`,
  `Papers.arxiv_2510_07891.craigWeinstein_fourier_wellPosed_nonvacuous`: Fourier-cone evolution
  formula, stability bound, initial data recovery, exact `(2, 2)` spatial PDE satisfaction, and
  nonzero Schwartz witness.
* `Papers.arxiv_2510_07891.craigWeinstein_constraint_nonlocal`,
  `Papers.arxiv_2510_07891.craigWeinstein_constraint_nonlocal_of_lt_sum_sq`,
  `Papers.arxiv_2510_07891.craigWeinstein_cauchy_data_vanishes_if_compactSupport`: nonlocality
  of Fourier-cone constraints for continuous compactly supported initial data.

## Source correspondence

* Section 3 (`signature_order_parameter_note.tex`, lines 314--318), citing John (1938) and
  Craig--Weinstein (2009).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Filter MeasureTheory Metric Set Topology
open scoped FourierTransform RealInnerProductSpace

/-! ### 1. Craig--Weinstein Mode Necessity and Oscillatory Contrast -/

section ModeConstraint

private lemma hasDerivAt_ofReal_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (c * s) : ℂ)) (c * Real.exp (c * t) : ℂ) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := h1.exp
  have h3 : HasDerivAt (fun s : ℝ ↦ (Real.exp (c * s) : ℂ))
      ((Real.exp (c * t) * c : ℝ) : ℂ) t := h2.ofReal_comp
  convert h3 using 1
  push_cast
  ring

private lemma const_of_hasDerivAt_exp_factor (c : ℝ) {w w' : ℝ → ℂ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, w' t = (-c : ℂ) * w t) (t : ℝ) :
    (Real.exp (c * t) : ℂ) * w t = w 0 := by
  let g : ℝ → ℂ := fun s ↦ (Real.exp (c * s) : ℂ) * w s
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hmul := (hasDerivAt_ofReal_exp_mul c s).mul (hw s)
    convert hmul using 1
    rw [hw' s]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simpa [g] using hconst

/-- **Craig--Weinstein mode necessity**: any globally bounded $C^2$ solution `z : ℝ → ℂ` of
`z''(t) - κ^2 z(t) = 0` with `0 < κ` vanishes identically. -/
theorem craigWeinstein_mode_constraint {κ : ℝ} (hκ : 0 < κ) {z z' : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' ((κ : ℂ) ^ 2 * z t) t)
    (hbound : ∃ C : ℝ, ∀ t, ‖z t‖ ≤ C) : z = 0 := by
  obtain ⟨C, hC⟩ := hbound
  let p : ℝ → ℂ := fun t ↦ z' t + (κ : ℂ) * z t
  let q : ℝ → ℂ := fun t ↦ z' t - (κ : ℂ) * z t
  have hp : ∀ t, HasDerivAt p ((κ : ℂ) * p t) t := fun t ↦ by
    have h := (hz' t).add ((hz t).const_mul (κ : ℂ))
    convert h using 1
    simp only [p]
    ring
  have hq : ∀ t, HasDerivAt q (-(κ : ℂ) * q t) t := fun t ↦ by
    have h := (hz' t).sub ((hz t).const_mul (κ : ℂ))
    convert h using 1
    simp only [q]
    ring
  have hp_const : ∀ t, (Real.exp (-κ * t) : ℂ) * p t = p 0 := fun t ↦
    const_of_hasDerivAt_exp_factor (-κ) (fun s ↦ hp s) (fun s ↦ by push_cast; ring) t
  have hq_const : ∀ t, (Real.exp (κ * t) : ℂ) * q t = q 0 := fun t ↦
    const_of_hasDerivAt_exp_factor κ (fun s ↦ hq s) (fun s ↦ by ring) t
  have hdiff : ∀ t, 2 * (κ : ℂ) * z t =
      (Real.exp (κ * t) : ℂ) * p 0 - (Real.exp (-κ * t) : ℂ) * q 0 := by
    intro t
    have h1 : p t = (Real.exp (κ * t) : ℂ) * p 0 := by
      have := congrArg (fun u ↦ (Real.exp (κ * t) : ℂ) * u) (hp_const t)
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add] at this
      simpa [add_neg_cancel, Real.exp_zero] using this
    have h2 : q t = (Real.exp (-κ * t) : ℂ) * q 0 := by
      have := congrArg (fun u ↦ (Real.exp (-κ * t) : ℂ) * u) (hq_const t)
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add] at this
      simpa [neg_add_cancel, Real.exp_zero] using this
    have hpq : p t - q t = 2 * (κ : ℂ) * z t := by simp only [p, q]; ring
    rw [← hpq, h1, h2]
  have hp0_norm : ‖p 0‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto
        (fun t : ℝ ↦ (2 * κ * max C 0 + ‖q 0‖) * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 * κ * max C 0 + ‖q 0‖)
    refine ge_of_tendsto htend (Eventually.of_forall fun t ↦ ?_)
    have hpos : 0 ≤ t ∨ t ≤ 0 := le_total 0 t
    have hle : ∀ s : ℝ, 0 ≤ s →
        ‖p 0‖ ≤ (2 * κ * max C 0 + ‖q 0‖) * Real.exp (-κ * s) := by
      intro s hs
      have hp0_eq : p 0 = (Real.exp (-κ * s) : ℂ) * (2 * (κ : ℂ) * z s) +
          (Real.exp (-2 * κ * s) : ℂ) * q 0 := by
        have hmul : (Real.exp (-κ * s) : ℂ) * (2 * (κ : ℂ) * z s) =
            ((Real.exp (-κ * s) * Real.exp (κ * s) : ℝ) : ℂ) * p 0 -
              ((Real.exp (-κ * s) * Real.exp (-κ * s) : ℝ) : ℂ) * q 0 := by
          calc (Real.exp (-κ * s) : ℂ) * (2 * (κ : ℂ) * z s)
              = (Real.exp (-κ * s) : ℂ) *
                  ((Real.exp (κ * s) : ℂ) * p 0 - (Real.exp (-κ * s) : ℂ) * q 0) :=
                congrArg (fun u ↦ (Real.exp (-κ * s) : ℂ) * u) (hdiff s)
            _ = ((Real.exp (-κ * s) * Real.exp (κ * s) : ℝ) : ℂ) * p 0 -
                  ((Real.exp (-κ * s) * Real.exp (-κ * s) : ℝ) : ℂ) * q 0 := by
                push_cast; ring
        rw [← Real.exp_add, ← Real.exp_add] at hmul
        have hzero : -κ * s + κ * s = 0 := by ring
        have htwo : -κ * s + -κ * s = -2 * κ * s := by ring
        rw [hzero, Real.exp_zero, Complex.ofReal_one, one_mul, htwo] at hmul
        linear_combination -hmul
      rw [hp0_eq]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(Real.exp (-κ * s) : ℂ) * (2 * (κ : ℂ) * z s)‖ ≤
          2 * κ * max C 0 * Real.exp (-κ * s) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hκ.le]
        have hzs : ‖z s‖ ≤ max C 0 := (hC s).trans (le_max_left C 0)
        calc Real.exp (-κ * s) * (2 * κ * ‖z s‖)
            ≤ Real.exp (-κ * s) * (2 * κ * max C 0) := by gcongr
          _ = 2 * κ * max C 0 * Real.exp (-κ * s) := by ring
      have h2 : ‖(Real.exp (-2 * κ * s) : ℂ) * q 0‖ ≤ ‖q 0‖ * Real.exp (-κ * s) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-2 * κ * s) ≤ Real.exp (-κ * s) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hκ, hs]
        nlinarith [norm_nonneg (q 0)]
      linarith
    rcases le_or_gt 0 t with ht | ht
    · exact hle t ht
    · have := hle 0 le_rfl
      simp only [mul_zero, Real.exp_zero, mul_one] at this
      have hexp : 1 ≤ Real.exp (-κ * t) := by
        rw [Real.one_le_exp_iff]
        nlinarith [hκ, ht]
      have hnn : 0 ≤ 2 * κ * max C 0 + ‖q 0‖ := by positivity
      exact this.trans (le_mul_of_one_le_right hnn hexp)
  have hp0 : p 0 = 0 := norm_eq_zero.mp hp0_norm
  have hq0_norm : ‖q 0‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun t : ℝ ↦ (2 * κ * max C 0) * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 * κ * max C 0)
    refine ge_of_tendsto htend (Eventually.of_forall fun t ↦ ?_)
    have hmul := hdiff (-t)
    rw [hp0, mul_zero, zero_sub, neg_mul_neg] at hmul
    have hq0_eq : q 0 = -(Real.exp (-κ * t) : ℂ) * (2 * (κ : ℂ) * z (-t)) := by
      have h3 : (Real.exp (-κ * t) : ℂ) * (2 * (κ : ℂ) * z (-t)) =
          -((Real.exp (-κ * t) * Real.exp (κ * t) : ℝ) : ℂ) * q 0 := by
        calc (Real.exp (-κ * t) : ℂ) * (2 * (κ : ℂ) * z (-t))
            = (Real.exp (-κ * t) : ℂ) * -((Real.exp (κ * t) : ℂ) * q 0) :=
              congrArg (fun u ↦ (Real.exp (-κ * t) : ℂ) * u) hmul
          _ = -((Real.exp (-κ * t) * Real.exp (κ * t) : ℝ) : ℂ) * q 0 := by
              push_cast; ring
      rw [← Real.exp_add] at h3
      have hzero : -κ * t + κ * t = 0 := by ring
      rw [hzero, Real.exp_zero, Complex.ofReal_one] at h3
      linear_combination h3
    rw [hq0_eq, neg_mul, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    have hzt : ‖z (-t)‖ ≤ max C 0 := (hC (-t)).trans (le_max_left C 0)
    calc Real.exp (-κ * t) * (2 * κ * ‖z (-t)‖)
        ≤ Real.exp (-κ * t) * (2 * κ * max C 0) := by gcongr
      _ = 2 * κ * max C 0 * Real.exp (-κ * t) := by ring
  have hq0 : q 0 = 0 := norm_eq_zero.mp hq0_norm
  ext t
  have hzt : 2 * (κ : ℂ) * z t = 0 := by
    rw [hdiff t, hp0, hq0, mul_zero, mul_zero, sub_zero]
  have h2κ : (2 : ℂ) * (κ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  exact (mul_eq_zero.mp hzt).resolve_left h2κ

/-- Initial-data corollary of `craigWeinstein_mode_constraint`: both `z 0 = 0` and `z' 0 = 0`. -/
theorem craigWeinstein_mode_constraint_init {κ : ℝ} (hκ : 0 < κ) {z z' : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : ∀ t, HasDerivAt z' ((κ : ℂ) ^ 2 * z t) t)
    (hbound : ∃ C : ℝ, ∀ t, ‖z t‖ ≤ C) : z 0 = 0 ∧ z' 0 = 0 := by
  have hz0 : z = 0 := craigWeinstein_mode_constraint hκ hz hz' hbound
  refine ⟨congrFun hz0 0, ?_⟩
  have hzd : HasDerivAt (0 : ℝ → ℂ) (z' 0) 0 := hz0 ▸ hz 0
  exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).unique hzd |>.symm

/-- Oscillatory contrast (complex exponential mode): for `μ ≤ 0`, the mode
`t ↦ Complex.exp (Complex.I * Real.sqrt (-μ) * t)` has constant unit modulus `1` and solves
`z'' = μ z`. -/
theorem oscillatory_cexp_bounded_and_solves {μ : ℝ} (hμ : μ ≤ 0) :
    let ω : ℝ := Real.sqrt (-μ)
    let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let u' : ℝ → ℂ := fun t ↦ Complex.I * (ω : ℂ) * u t
    (∀ t, ‖u t‖ = 1) ∧ (∀ t, HasDerivAt u (u' t) t ∧ HasDerivAt u' ((μ : ℂ) * u t) t) := by
  intro ω u u'
  have hωsq : ω ^ 2 = -μ := Real.sq_sqrt (neg_nonneg.mpr hμ)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [u, Complex.norm_exp]
    have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by
      rw [mul_assoc, ← Complex.ofReal_mul]
      simp
    rw [hre, Real.exp_zero]
  · have hu : HasDerivAt u (u' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
          (Complex.I * (ω : ℂ) * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (ω : ℂ))
      simpa [u, u', mul_comm (u t)] using hlin.cexp
    have hu' : HasDerivAt u' ((μ : ℂ) * u t) t := by
      have hconst := hu.const_mul (Complex.I * (ω : ℂ))
      convert hconst using 1
      simp only [u']
      have hsq : (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ)) = (μ : ℂ) := by
        calc (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ))
            = Complex.I ^ 2 * ((ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = (-1 : ℂ) * ((-μ : ℝ) : ℂ) := by rw [Complex.I_sq, hωsq]
          _ = (μ : ℂ) := by push_cast; ring
      rw [← mul_assoc, hsq]
    exact ⟨hu, hu'⟩

/-- Oscillatory contrast (cosine mode): for `μ ≤ 0`, `t ↦ (Real.cos (Real.sqrt (-μ) * t) : ℂ)`
satisfies `‖u t‖ ≤ 1` everywhere and solves `z'' = μ z`. -/
theorem oscillatory_cos_bounded_and_solves {μ : ℝ} (hμ : μ ≤ 0) :
    let ω : ℝ := Real.sqrt (-μ)
    let u : ℝ → ℂ := fun t ↦ (Real.cos (ω * t) : ℂ)
    let u' : ℝ → ℂ := fun t ↦ (-ω * Real.sin (ω * t) : ℂ)
    (∀ t, ‖u t‖ ≤ 1) ∧ (∀ t, HasDerivAt u (u' t) t ∧ HasDerivAt u' ((μ : ℂ) * u t) t) := by
  intro ω u u'
  have hωsq : ω ^ 2 = -μ := Real.sq_sqrt (neg_nonneg.mpr hμ)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hu_real : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      convert hlin.cos using 1
      ring
    have hu' : HasDerivAt (fun s : ℝ ↦ -ω * Real.sin (ω * s)) (μ * Real.cos (ω * t)) t := by
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := hlin.sin
      convert hsin.const_mul (-ω) using 1
      calc μ * Real.cos (ω * t) = -(ω ^ 2) * Real.cos (ω * t) := by rw [hωsq, neg_neg]
        _ = -ω * (Real.cos (ω * t) * ω) := by ring
    refine ⟨?_, ?_⟩
    · simpa [u, u'] using hu_real.ofReal_comp
    · have hu'_eq : u' = fun s ↦ ((-ω * Real.sin (ω * s) : ℝ) : ℂ) := by
        ext s
        simp only [u', Complex.ofReal_mul, Complex.ofReal_neg]
      rw [hu'_eq]
      convert hu'.ofReal_comp using 1
      simp only [u, Complex.ofReal_mul]

/-- Oscillatory contrast (sine mode): for `μ ≤ 0`, `t ↦ (Real.sin (Real.sqrt (-μ) * t) : ℂ)`
satisfies `‖u t‖ ≤ 1` everywhere and solves `z'' = μ z`. -/
theorem oscillatory_sin_bounded_and_solves {μ : ℝ} (hμ : μ ≤ 0) :
    let ω : ℝ := Real.sqrt (-μ)
    let u : ℝ → ℂ := fun t ↦ (Real.sin (ω * t) : ℂ)
    let u' : ℝ → ℂ := fun t ↦ (ω * Real.cos (ω * t) : ℂ)
    (∀ t, ‖u t‖ ≤ 1) ∧ (∀ t, HasDerivAt u (u' t) t ∧ HasDerivAt u' ((μ : ℂ) * u t) t) := by
  intro ω u u'
  have hωsq : ω ^ 2 = -μ := Real.sq_sqrt (neg_nonneg.mpr hμ)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [u]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hu_real : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      convert hlin.sin using 1
      ring
    have hu' : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (μ * Real.sin (ω * t)) t := by
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := hlin.cos
      convert hcos.const_mul ω using 1
      calc μ * Real.sin (ω * t) = -(ω ^ 2) * Real.sin (ω * t) := by rw [hωsq, neg_neg]
        _ = ω * (-Real.sin (ω * t) * ω) := by ring
    refine ⟨?_, ?_⟩
    · simpa [u, u'] using hu_real.ofReal_comp
    · have hu'_eq : u' = fun s ↦ ((ω * Real.cos (ω * s) : ℝ) : ℂ) := by
        ext s
        simp only [u', Complex.ofReal_mul]
      rw [hu'_eq]
      convert hu'.ofReal_comp using 1
      simp only [u, Complex.ofReal_mul]

end ModeConstraint

/-! ### 2. Split `(2, 2)` Fourier-Cone Evolution and Well-Posedness -/

section FourierWellPosed

/-- Oscillatory Fourier-cone predicate for `(2, 2)` ultrahyperbolic Cauchy data on `{t₂ = 0}`:
for spatial/temporal hypersurface frequency `η = (η₀, η₁, η₂)` dual to `(t₁, x₁, x₂)`,
oscillatory propagation occurs when `η₀² ≤ η₁² + η₂²`. -/
def InHyperbolicCone (η : EuclideanSpace ℝ (Fin 3)) : Prop :=
  η 0 ^ 2 ≤ η 1 ^ 2 + η 2 ^ 2

theorem inHyperbolicCone_def :
    InHyperbolicCone = fun η : EuclideanSpace ℝ (Fin 3) ↦ η 0 ^ 2 ≤ η 1 ^ 2 + η 2 ^ 2 := by rfl

@[simp]
theorem inHyperbolicCone_iff (η : EuclideanSpace ℝ (Fin 3)) :
    InHyperbolicCone η ↔ η 0 ^ 2 ≤ η 1 ^ 2 + η 2 ^ 2 := Iff.rfl

theorem not_inHyperbolicCone_iff (η : EuclideanSpace ℝ (Fin 3)) :
    ¬ InHyperbolicCone η ↔ η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 := not_le

/-- Radial `(2, 2)` oscillatory frequency `2π √(max 0 (η₁² + η₂² - η₀²))` on the cone. -/
def cwFreq (η : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * Real.pi * Real.sqrt (max 0 (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2))

theorem cwFreq_def :
    cwFreq = fun η : EuclideanSpace ℝ (Fin 3) ↦
      2 * Real.pi * Real.sqrt (max 0 (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2)) := by rfl

theorem cwFreq_apply (η : EuclideanSpace ℝ (Fin 3)) :
    cwFreq η = 2 * Real.pi * Real.sqrt (max 0 (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2)) := by rfl

theorem cwFreq_nonneg (η : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cwFreq η := by
  rw [cwFreq_apply]
  positivity

theorem cwFreq_sq_of_inHyperbolicCone {η : EuclideanSpace ℝ (Fin 3)} (hη : InHyperbolicCone η) :
    cwFreq η ^ 2 = (2 * Real.pi) ^ 2 * (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2) := by
  have hnn : 0 ≤ η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2 := sub_nonneg.mpr hη
  rw [cwFreq_apply, mul_pow, Real.sq_sqrt (le_max_of_le_right hnn), max_eq_right hnn]

theorem cwFreq_eq_zero_of_not_inHyperbolicCone {η : EuclideanSpace ℝ (Fin 3)}
    (hη : ¬ InHyperbolicCone η) : cwFreq η = 0 := by
  have hlt : η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2 < 0 := sub_neg.mpr (not_le.mp hη)
  rw [cwFreq_apply, max_eq_left hlt.le, Real.sqrt_zero, mul_zero]

theorem cwFreq_sq_le_sq_norm (η : EuclideanSpace ℝ (Fin 3)) :
    cwFreq η ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 := by
  rw [cwFreq_apply, mul_pow, Real.sq_sqrt (le_max_left _ _)]
  have hnorm_sq : ‖η‖ ^ 2 = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
  have hmax : max 0 (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2) ≤ ‖η‖ ^ 2 := by
    refine max_le (sq_nonneg _) ?_
    rw [hnorm_sq]
    linarith [sq_nonneg (η 0)]
  nlinarith [sq_nonneg (2 * Real.pi)]

theorem cwFreq_le_two_pi_mul_norm (η : EuclideanSpace ℝ (Fin 3)) :
    cwFreq η ≤ 2 * Real.pi * ‖η‖ := by
  have hsq : cwFreq η ^ 2 ≤ (2 * Real.pi * ‖η‖) ^ 2 := by
    rw [mul_pow]
    exact cwFreq_sq_le_sq_norm η
  exact le_of_sq_le_sq hsq (by positivity)

theorem continuous_cwFreq : Continuous cwFreq := by
  rw [cwFreq_def]
  have hcoord : ∀ j : Fin 3, Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ η j :=
    fun j ↦ (EuclideanSpace.proj j).continuous
  fun_prop

/-- Fourier-space multiplier for the `(2, 2)` Cauchy problem with initial data `(f, g)` at
`t₂ = 0`. -/
def cwMultiplier (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Real.cos (cwFreq η * t₂) • 𝓕 f η + (t₂ * Real.sinc (cwFreq η * t₂)) • 𝓕 g η

theorem cwMultiplier_def :
    cwMultiplier = fun (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
      (η : EuclideanSpace ℝ (Fin 3)) ↦
      Real.cos (cwFreq η * t₂) • 𝓕 f η + (t₂ * Real.sinc (cwFreq η * t₂)) • 𝓕 g η := by
  rfl

theorem cwMultiplier_apply (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    cwMultiplier f g t₂ η =
      Real.cos (cwFreq η * t₂) • 𝓕 f η + (t₂ * Real.sinc (cwFreq η * t₂)) • 𝓕 g η := by
  rfl

theorem cwMultiplier_eq_ite (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    cwMultiplier f g t₂ η = Real.cos (cwFreq η * t₂) • 𝓕 f η +
      (if cwFreq η = 0 then (t₂ : ℂ) else ((Real.sin (cwFreq η * t₂) / cwFreq η : ℝ) : ℂ)) *
        𝓕 g η := by
  rw [cwMultiplier_apply]
  congr 1
  rw [Complex.real_smul]
  congr 1
  split_ifs with hω
  · simp [hω]
  · by_cases ht : t₂ = 0
    · simp [ht]
    · have hmul : cwFreq η * t₂ ≠ 0 := mul_ne_zero hω ht
      norm_cast
      rw [Real.sinc_of_ne_zero hmul]
      field_simp [hω, ht]

@[simp]
theorem cwMultiplier_zero (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (η : EuclideanSpace ℝ (Fin 3)) :
    cwMultiplier f g 0 η = 𝓕 f η := by
  simp [cwMultiplier_apply]

/-- First `t₂`-derivative of `cwMultiplier` in Fourier space. -/
def cwMultiplierDeriv (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (-cwFreq η * Real.sin (cwFreq η * t₂)) • 𝓕 f η + Real.cos (cwFreq η * t₂) • 𝓕 g η

theorem cwMultiplierDeriv_def :
    cwMultiplierDeriv = fun (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
      (η : EuclideanSpace ℝ (Fin 3)) ↦
      (-cwFreq η * Real.sin (cwFreq η * t₂)) • 𝓕 f η + Real.cos (cwFreq η * t₂) • 𝓕 g η := by
  rfl

@[simp]
theorem cwMultiplierDeriv_zero (f g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (η : EuclideanSpace ℝ (Fin 3)) : cwMultiplierDeriv f g 0 η = 𝓕 g η := by
  simp [cwMultiplierDeriv]

private lemma hasDerivAt_mul_sinc (ω t₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sinc (ω * t)) (Real.cos (ω * t₂)) t₂ := by
  by_cases hω : ω = 0
  · have hfn : (fun t : ℝ ↦ t * Real.sinc (ω * t)) = id := by
      ext t
      simp [hω]
    rw [hfn, hω, zero_mul, Real.cos_zero]
    exact hasDerivAt_id t₂
  · have hfn : (fun t : ℝ ↦ t * Real.sinc (ω * t)) = fun t ↦ Real.sin (ω * t) / ω := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
        field_simp [hω, ht]
    rw [hfn]
    have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω t₂ := by
      simpa using (hasDerivAt_id t₂).const_mul ω
    have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t) / ω)
        ((Real.cos (ω * t₂) * ω) / ω) t₂ := hlin.sin.div_const ω
    convert hdiv using 1
    field_simp [hω]

private lemma hasDerivAt_cos_mul (ω t₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-ω * Real.sin (ω * t₂)) t₂ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω t₂ := by
    simpa using (hasDerivAt_id t₂).const_mul ω
  convert hlin.cos using 1
  ring

private lemma hasDerivAt_neg_mul_sin_mul (ω t₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -ω * Real.sin (ω * t)) (-(ω ^ 2) * Real.cos (ω * t₂)) t₂ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω t₂ := by
    simpa using (hasDerivAt_id t₂).const_mul ω
  convert hlin.sin.const_mul (-ω) using 1
  ring

private lemma hasDerivAt_cos_mul_second_sinc (ω t₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-(ω ^ 2) * (t₂ * Real.sinc (ω * t₂))) t₂ := by
  convert hasDerivAt_cos_mul ω t₂ using 1
  by_cases hω : ω = 0
  · simp [hω]
  · by_cases ht : t₂ = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
      field_simp [hω, ht]

theorem cwMultiplier_hasDerivAt_first (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ cwMultiplier f g t η) (cwMultiplierDeriv f g t₂ η) t₂ := by
  simp only [cwMultiplier, cwMultiplierDeriv, Complex.real_smul]
  have h1 := ((hasDerivAt_cos_mul (cwFreq η) t₂).ofReal_comp).mul_const (𝓕 f η)
  have h2 := ((hasDerivAt_mul_sinc (cwFreq η) t₂).ofReal_comp).mul_const (𝓕 g η)
  exact h1.add h2

theorem cwMultiplierDeriv_hasDerivAt (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ cwMultiplierDeriv f g t η)
      (-(cwFreq η ^ 2 : ℂ) * cwMultiplier f g t₂ η) t₂ := by
  simp only [cwMultiplierDeriv, cwMultiplier, Complex.real_smul]
  have h1 := ((hasDerivAt_neg_mul_sin_mul (cwFreq η) t₂).ofReal_comp).mul_const (𝓕 f η)
  have h2 := ((hasDerivAt_cos_mul_second_sinc (cwFreq η) t₂).ofReal_comp).mul_const (𝓕 g η)
  convert h1.add h2 using 1
  push_cast
  ring

theorem cwMultiplier_hasDerivAt_second (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : InHyperbolicCone η) :
    HasDerivAt (fun t ↦ cwMultiplier f g t η) (cwMultiplierDeriv f g t₂ η) t₂ ∧
      HasDerivAt (fun t ↦ cwMultiplierDeriv f g t η)
        (((2 * Real.pi) ^ 2 * (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2) : ℝ) •
          cwMultiplier f g t₂ η) t₂ := by
  refine ⟨cwMultiplier_hasDerivAt_first f g t₂ η, ?_⟩
  convert cwMultiplierDeriv_hasDerivAt f g t₂ η using 1
  rw [Complex.real_smul, ← Complex.ofReal_pow, cwFreq_sq_of_inHyperbolicCone hη]
  push_cast
  ring

theorem cwMultiplier_hasDerivAt_second_of_cone (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3))
    (hcone : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ξ 1 ^ 2 + ξ 2 ^ 2 < ξ 0 ^ 2 → 𝓕 f ξ = 0 ∧ 𝓕 g ξ = 0) :
    HasDerivAt (fun t ↦ cwMultiplier f g t η) (cwMultiplierDeriv f g t₂ η) t₂ ∧
      HasDerivAt (fun t ↦ cwMultiplierDeriv f g t η)
        (((2 * Real.pi) ^ 2 * (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2) : ℝ) •
          cwMultiplier f g t₂ η) t₂ := by
  by_cases hη : InHyperbolicCone η
  · exact cwMultiplier_hasDerivAt_second f g t₂ hη
  · obtain ⟨hf0, hg0⟩ := hcone η ((not_inHyperbolicCone_iff η).mp hη)
    have hm0 : ∀ t, cwMultiplier f g t η = 0 := fun t ↦ by
      simp [cwMultiplier_apply, hf0, hg0]
    have hmd0 : ∀ t, cwMultiplierDeriv f g t η = 0 := fun t ↦ by
      simp [cwMultiplierDeriv, hf0, hg0]
    simp only [hm0, hmd0, smul_zero]
    exact ⟨hasDerivAt_const t₂ 0, hasDerivAt_const t₂ 0⟩

theorem norm_cwMultiplier_le (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    ‖cwMultiplier f g t₂ η‖ ≤ ‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖ := by
  rw [cwMultiplier_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hcos : |Real.cos (cwFreq η * t₂)| ≤ 1 := Real.abs_cos_le_one _
  have hsinc : |Real.sinc (cwFreq η * t₂)| ≤ 1 := Real.abs_sinc_le_one _
  gcongr
  · exact mul_le_of_le_one_left (norm_nonneg _) hcos
  · exact mul_le_of_le_one_right (abs_nonneg _) hsinc

theorem integrable_cwMultiplier {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Integrable (𝓕 f)) (hg : Integrable (𝓕 g)) (t₂ : ℝ) :
    Integrable (cwMultiplier f g t₂) := by
  have hcont1 : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (cwFreq η * t₂) :=
    Real.continuous_cos.comp (continuous_cwFreq.mul continuous_const)
  have hcont2 : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦
      t₂ * Real.sinc (cwFreq η * t₂) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_cwFreq.mul continuous_const))
  have hm : AEStronglyMeasurable (cwMultiplier f g t₂) volume :=
    (hcont1.aestronglyMeasurable.smul hf.aestronglyMeasurable).add
      (hcont2.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  refine (hf.norm.add (hg.norm.const_mul |t₂|)).mono' hm (ae_of_all _ fun η ↦ ?_)
  exact norm_cwMultiplier_le f g t₂ η

/-- Spatial `(2, 2)` Fourier-cone solution `u(t₂, y) = 𝓕⁻ (cwMultiplier f g t₂) y` for initial
data `(f, g)` on `{t₂ = 0}` with `y = (t₁, x₁, x₂)`. -/
def cwSolution (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  𝓕⁻ (cwMultiplier f g t₂) y

theorem cwSolution_def :
    cwSolution = fun f g t₂ y ↦ 𝓕⁻ (cwMultiplier f g t₂) y := by rfl

theorem cwSolution_apply (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    cwSolution f g t₂ y = 𝓕⁻ (cwMultiplier f g t₂) y := by rfl

theorem norm_cwSolution_le {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Integrable (𝓕 f)) (hg : Integrable (𝓕 g))
    (t₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖cwSolution f g t₂ y‖ ≤ ∫ η, (‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖) := by
  rw [cwSolution_apply, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  refine integral_mono (integrable_cwMultiplier hf hg t₂).norm
    (hf.norm.add (hg.norm.const_mul |t₂|)) (fun η ↦ norm_cwMultiplier_le f g t₂ η)

theorem cwSolution_zero {f : EuclideanSpace ℝ (Fin 3) → ℂ} (g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf_cont : Continuous f) (hf_int : Integrable f) (h'f : Integrable (𝓕 f)) :
    cwSolution f g 0 = f := by
  have hmul : cwMultiplier f g 0 = 𝓕 f := by
    ext η
    exact cwMultiplier_zero f g η
  ext y
  rw [cwSolution_apply, hmul]
  exact congrFun (hf_cont.fourierInv_fourier_eq hf_int h'f) y

theorem integrable_fourier_of_integrable_norm_sq_mul {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_int : Integrable f) (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖)) :
    Integrable (𝓕 f) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hf_int
  let B : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ^ 0 * ‖f y‖
  have hB_ind : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
      (fun _ ↦ ∫ y, ‖f y‖)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).measure_lt_top.ne
  refine (hB_ind.add hf_sq).mono' hcont.aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hη : η ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  · rw [indicator_of_mem hη]
    have h1 : ‖𝓕 f η‖ ≤ ∫ y, ‖f y‖ := Real.norm_fourier_le_integral_norm f η
    have h2 : 0 ≤ ‖η‖ ^ 2 * ‖𝓕 f η‖ := by positivity
    linarith
  · rw [indicator_of_notMem hη, zero_add]
    have hgt : 1 < ‖η‖ := by
      simpa [mem_closedBall, dist_zero_right] using hη
    have h1 : 1 ≤ ‖η‖ ^ 2 := by nlinarith
    calc ‖𝓕 f η‖ = 1 * ‖𝓕 f η‖ := (one_mul _).symm
      _ ≤ ‖η‖ ^ 2 * ‖𝓕 f η‖ := by gcongr

private lemma integrable_norm_mul_of_integrable_norm_sq_mul {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_int : Integrable (𝓕 f)) (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖)) :
    Integrable (fun η ↦ ‖η‖ * ‖𝓕 f η‖) := by
  have hm : AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin 3) ↦ ‖η‖ * ‖𝓕 f η‖) volume :=
    (continuous_norm.aestronglyMeasurable).mul hf_int.norm.aestronglyMeasurable
  refine (hf_int.norm.add hf_sq).mono' hm (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : ‖η‖ ≤ 1 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg (‖η‖ - 1)]
  calc ‖η‖ * ‖𝓕 f η‖ ≤ (1 + ‖η‖ ^ 2) * ‖𝓕 f η‖ := by gcongr
    _ = ‖𝓕 f η‖ + ‖η‖ ^ 2 * ‖𝓕 f η‖ := by ring

private noncomputable def cwTimeDeriv1 (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ η, Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) * cwMultiplierDeriv f g t₂ η

private noncomputable def cwTimeDeriv2 (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ η, Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) *
    (-(cwFreq η ^ 2 : ℂ) * cwMultiplier f g t₂ η)

private noncomputable def cwAxisDeriv1 (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (j : Fin 3) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ η, (2 * Real.pi * Complex.I * (η j : ℂ)) *
    (Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) * cwMultiplier f g t₂ η)

private noncomputable def cwAxisDeriv2 (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (j : Fin 3) (t₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ η, (-(2 * Real.pi) ^ 2 * (η j : ℂ) ^ 2) *
    (Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) * cwMultiplier f g t₂ η)

private lemma norm_cexp_two_pi_inner_mul_I (η y : EuclideanSpace ℝ (Fin 3)) :
    ‖Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (((2 * Real.pi * ⟪η, y⟫ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma cwMultiplierDeriv_aestronglyMeasurable {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Integrable (𝓕 f)) (hg : Integrable (𝓕 g)) (t₂ : ℝ) :
    AEStronglyMeasurable (cwMultiplierDeriv f g t₂) volume := by
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦
      -cwFreq η * Real.sin (cwFreq η * t₂) :=
    continuous_cwFreq.neg.mul (Real.continuous_sin.comp (continuous_cwFreq.mul continuous_const))
  have h2 : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (cwFreq η * t₂) :=
    Real.continuous_cos.comp (continuous_cwFreq.mul continuous_const)
  exact (h1.aestronglyMeasurable.smul hf.aestronglyMeasurable).add
    (h2.aestronglyMeasurable.smul hg.aestronglyMeasurable)

private lemma cwSolution_hasDerivAt_t2_aux {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_int : Integrable (𝓕 f)) (hg_int : Integrable (𝓕 g))
    (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖))
    (hg_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 g η‖))
    (y : EuclideanSpace ℝ (Fin 3)) (t₂ : ℝ) :
    Integrable (fun η ↦ Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) *
      cwMultiplierDeriv f g t₂ η) ∧
    HasDerivAt (fun t ↦ cwSolution f g t y) (cwTimeDeriv1 f g t₂ y) t₂ ∧
    Integrable (fun η ↦ Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) *
      (-(cwFreq η ^ 2 : ℂ) * cwMultiplier f g t₂ η)) ∧
    HasDerivAt (fun t ↦ cwTimeDeriv1 f g t y) (cwTimeDeriv2 f g t₂ y) t₂ := by
  have hf_lin := integrable_norm_mul_of_integrable_norm_sq_mul hf_int hf_sq
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t η ↦
    Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) * cwMultiplier f g t η
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t η ↦
    Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) * cwMultiplierDeriv f g t η
  let F'' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t η ↦
    Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) *
      (-(cwFreq η ^ 2 : ℂ) * cwMultiplier f g t η)
  have hphase_cont : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp ((2 * Real.pi * ⟪η, y⟫ : ℝ) * Complex.I) := by
    have hin : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ ⟪η, y⟫ :=
      continuous_id.inner continuous_const
    fun_prop
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦
    hphase_cont.aestronglyMeasurable.mul (integrable_cwMultiplier hf_int hg_int t).1
  have hF'_meas : ∀ t : ℝ, AEStronglyMeasurable (F' t) volume := fun t ↦
    hphase_cont.aestronglyMeasurable.mul (cwMultiplierDeriv_aestronglyMeasurable hf_int hg_int t)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := t₂)
    univ_mem (Eventually.of_forall hF_meas)
    (by
      refine (integrable_cwMultiplier hf_int hg_int t₂).norm.mono' (hF_meas t₂) ?_
      refine ae_of_all _ fun η ↦ ?_
      rw [norm_mul, norm_cexp_two_pi_inner_mul_I, one_mul])
    (hF'_meas t₂)
    (bound := fun η ↦ 2 * Real.pi * (‖η‖ * ‖𝓕 f η‖) + ‖𝓕 g η‖)
    (ae_of_all _ fun η t _ ↦ by
      rw [norm_mul, norm_cexp_two_pi_inner_mul_I, one_mul, cwMultiplierDeriv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (cwFreq_nonneg η)]
      have hsin : |Real.sin (cwFreq η * t)| ≤ 1 := Real.abs_sin_le_one _
      have hcos : |Real.cos (cwFreq η * t)| ≤ 1 := Real.abs_cos_le_one _
      have hfreq : cwFreq η ≤ 2 * Real.pi * ‖η‖ := cwFreq_le_two_pi_mul_norm η
      have h1' : cwFreq η * |Real.sin (cwFreq η * t)| * ‖𝓕 f η‖ ≤
          2 * Real.pi * (‖η‖ * ‖𝓕 f η‖) := by
        calc cwFreq η * |Real.sin (cwFreq η * t)| * ‖𝓕 f η‖
            ≤ (2 * Real.pi * ‖η‖) * 1 * ‖𝓕 f η‖ := by gcongr
          _ = 2 * Real.pi * (‖η‖ * ‖𝓕 f η‖) := by ring
      have h2' : |Real.cos (cwFreq η * t)| * ‖𝓕 g η‖ ≤ ‖𝓕 g η‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hcos
      linarith)
    ((hf_lin.const_mul (2 * Real.pi)).add hg_int.norm)
    (ae_of_all _ fun η t _ ↦ (cwMultiplier_hasDerivAt_first f g t η).const_mul _)
  have hF_eq : (fun t ↦ ∫ η, F t η) = fun t ↦ cwSolution f g t y := by
    ext t
    simp only [F, cwSolution_apply, Real.fourierInv_eq', smul_eq_mul]
  have hF''_meas : AEStronglyMeasurable (F'' t₂) volume := by
    have hfreq_cont : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ -(cwFreq η ^ 2 : ℂ) :=
      ((Complex.continuous_ofReal.comp continuous_cwFreq).pow 2).neg
    exact hphase_cont.aestronglyMeasurable.mul
      (hfreq_cont.aestronglyMeasurable.mul (integrable_cwMultiplier hf_int hg_int t₂).1)
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball t₂ 1) (x₀ := t₂)
    (ball_mem_nhds t₂ zero_lt_one) (Eventually.of_forall hF'_meas) h1.1 hF''_meas
    (bound := fun η ↦
      (2 * Real.pi) ^ 2 * (‖η‖ ^ 2 * ‖𝓕 f η‖) +
        (2 * Real.pi) ^ 2 * (|t₂| + 1) * (‖η‖ ^ 2 * ‖𝓕 g η‖))
    (ae_of_all _ fun η t ht ↦ by
      have ht_abs : |t| ≤ |t₂| + 1 := by
        rw [mem_ball, Real.dist_eq] at ht
        have : |t| - |t₂| ≤ |t - t₂| := abs_sub_abs_le_abs_sub t t₂
        linarith
      dsimp only [F'']
      rw [norm_mul, norm_cexp_two_pi_inner_mul_I, one_mul, norm_mul, norm_neg,
        Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (cwFreq_nonneg η)]
      have hm := norm_cwMultiplier_le f g t η
      have hfreq2 : cwFreq η ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 := cwFreq_sq_le_sq_norm η
      have hterm1 : cwFreq η ^ 2 * ‖cwMultiplier f g t η‖ ≤
          (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 * (‖𝓕 f η‖ + (|t₂| + 1) * ‖𝓕 g η‖) := by
        calc cwFreq η ^ 2 * ‖cwMultiplier f g t η‖
            ≤ ((2 * Real.pi) ^ 2 * ‖η‖ ^ 2) * (‖𝓕 f η‖ + |t| * ‖𝓕 g η‖) := by gcongr
          _ ≤ ((2 * Real.pi) ^ 2 * ‖η‖ ^ 2) * (‖𝓕 f η‖ + (|t₂| + 1) * ‖𝓕 g η‖) := by gcongr
      linarith)
    ((hf_sq.const_mul ((2 * Real.pi) ^ 2)).add (hg_sq.const_mul ((2 * Real.pi) ^ 2 * (|t₂| + 1))))
    (ae_of_all _ fun η t _ ↦ (cwMultiplierDeriv_hasDerivAt f g t η).const_mul _)
  rw [hF_eq] at h1
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private lemma hasDerivAt_cexp_axis (η y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ Complex.exp ((2 * Real.pi * ⟪η, y + r • EuclideanSpace.single j 1⟫ : ℝ) *
        Complex.I))
      ((2 * Real.pi * Complex.I * (η j : ℂ)) *
        Complex.exp ((2 * Real.pi * ⟪η, y + s • EuclideanSpace.single j 1⟫ : ℝ) * Complex.I))
      s := by
  have hinner : ∀ r : ℝ,
      ⟪η, y + r • EuclideanSpace.single j 1⟫ = ⟪η, y⟫ + r * η j := fun r ↦ by
    simp [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  have harg : (fun r : ℝ ↦ ((2 * Real.pi * ⟪η, y + r • EuclideanSpace.single j 1⟫ : ℝ) : ℂ) *
      Complex.I) = fun r : ℝ ↦ ((2 * Real.pi * ⟪η, y⟫ : ℝ) : ℂ) * Complex.I +
        (2 * Real.pi * Complex.I * (η j : ℂ)) * (r : ℂ) := by
    ext r
    rw [hinner r]
    push_cast
    ring
  rw [funext (fun r ↦ congrArg Complex.exp (congrFun harg r))]
  have hlin : HasDerivAt
      (fun r : ℝ ↦ ((2 * Real.pi * ⟪η, y⟫ : ℝ) : ℂ) * Complex.I +
        (2 * Real.pi * Complex.I * (η j : ℂ)) * (r : ℂ))
      (2 * Real.pi * Complex.I * (η j : ℂ)) s := by
    have h1 := ((hasDerivAt_id s).ofReal_comp).const_mul (2 * Real.pi * Complex.I * (η j : ℂ))
    simpa using h1.const_add (((2 * Real.pi * ⟪η, y⟫ : ℝ) : ℂ) * Complex.I)
  convert hlin.cexp using 1
  rw [← congrFun harg s]
  ring

private lemma cwSolution_hasDerivAt_axis_aux {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_int : Integrable (𝓕 f)) (hg_int : Integrable (𝓕 g))
    (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖))
    (hg_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 g η‖))
    (j : Fin 3) (t₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    Integrable (fun η ↦ (2 * Real.pi * Complex.I * (η j : ℂ)) *
      (Complex.exp ((2 * Real.pi * ⟪η, y + s • EuclideanSpace.single j 1⟫ : ℝ) * Complex.I) *
        cwMultiplier f g t₂ η)) ∧
    HasDerivAt (fun r : ℝ ↦ cwSolution f g t₂ (y + r • EuclideanSpace.single j 1))
      (cwAxisDeriv1 f g j t₂ (y + s • EuclideanSpace.single j 1)) s ∧
    Integrable (fun η ↦ (-(2 * Real.pi) ^ 2 * (η j : ℂ) ^ 2) *
      (Complex.exp ((2 * Real.pi * ⟪η, y + s • EuclideanSpace.single j 1⟫ : ℝ) * Complex.I) *
        cwMultiplier f g t₂ η)) ∧
    HasDerivAt (fun r : ℝ ↦ cwAxisDeriv1 f g j t₂ (y + r • EuclideanSpace.single j 1))
      (cwAxisDeriv2 f g j t₂ (y + s • EuclideanSpace.single j 1)) s := by
  have hf_lin := integrable_norm_mul_of_integrable_norm_sq_mul hf_int hf_sq
  have hg_lin := integrable_norm_mul_of_integrable_norm_sq_mul hg_int hg_sq
  let y_s : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ y + r • EuclideanSpace.single j 1
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun r η ↦
    Complex.exp ((2 * Real.pi * ⟪η, y_s r⟫ : ℝ) * Complex.I) * cwMultiplier f g t₂ η
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun r η ↦
    (2 * Real.pi * Complex.I * (η j : ℂ)) * F r η
  let F'' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun r η ↦
    (-(2 * Real.pi : ℂ) ^ 2 * (η j : ℂ) ^ 2) * F r η
  have hphase_cont : ∀ r : ℝ, Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp ((2 * Real.pi * ⟪η, y_s r⟫ : ℝ) * Complex.I) := fun r ↦ by
    have hin : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ ⟪η, y_s r⟫ :=
      continuous_id.inner continuous_const
    fun_prop
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := fun r ↦
    (hphase_cont r).aestronglyMeasurable.mul (integrable_cwMultiplier hf_int hg_int t₂).1
  have hηj_cont : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ η j :=
    (EuclideanSpace.proj j).continuous
  have hF'_meas : ∀ r : ℝ, AEStronglyMeasurable (F' r) volume := fun r ↦
    ((continuous_const.mul (Complex.continuous_ofReal.comp hηj_cont)).aestronglyMeasurable).mul
      (hF_meas r)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := s)
    univ_mem (Eventually.of_forall hF_meas)
    (by
      refine (integrable_cwMultiplier hf_int hg_int t₂).norm.mono' (hF_meas s) ?_
      refine ae_of_all _ fun η ↦ ?_
      rw [norm_mul, norm_cexp_two_pi_inner_mul_I, one_mul])
    (hF'_meas s)
    (bound := fun η ↦ 2 * Real.pi * (‖η‖ * ‖𝓕 f η‖) + 2 * Real.pi * |t₂| * (‖η‖ * ‖𝓕 g η‖))
    (ae_of_all _ fun η r _ ↦ by
      dsimp only [F', F]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Real.norm_eq_abs, norm_cexp_two_pi_inner_mul_I, one_mul]
      have hj : |η j| ≤ ‖η‖ := PiLp.norm_apply_le η j
      have hm := norm_cwMultiplier_le f g t₂ η
      calc 2 * Real.pi * |η j| * ‖cwMultiplier f g t₂ η‖
          ≤ 2 * Real.pi * ‖η‖ * (‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖) := by gcongr
        _ = 2 * Real.pi * (‖η‖ * ‖𝓕 f η‖) + 2 * Real.pi * |t₂| * (‖η‖ * ‖𝓕 g η‖) := by ring)
    ((hf_lin.const_mul (2 * Real.pi)).add (hg_lin.const_mul (2 * Real.pi * |t₂|)))
    (ae_of_all _ fun η r _ ↦ by
      convert (hasDerivAt_cexp_axis η y j r).mul_const (cwMultiplier f g t₂ η) using 1
      simp only [F', F, y_s, mul_assoc])
  have hF_eq : (fun r ↦ ∫ η, F r η) = fun r ↦ cwSolution f g t₂ (y_s r) := by
    ext r
    simp only [F, cwSolution_apply, Real.fourierInv_eq', smul_eq_mul]
  have hF''_meas : AEStronglyMeasurable (F'' s) volume := by
    have hcoeff : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦
        -(2 * Real.pi : ℂ) ^ 2 * (η j : ℂ) ^ 2 := by
      have : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ (η j : ℂ) :=
        Complex.continuous_ofReal.comp hηj_cont
      fun_prop
    exact hcoeff.aestronglyMeasurable.mul (hF_meas s)
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := s)
    univ_mem (Eventually.of_forall hF'_meas) h1.1 hF''_meas
    (bound := fun η ↦
      (2 * Real.pi) ^ 2 * (‖η‖ ^ 2 * ‖𝓕 f η‖) +
        (2 * Real.pi) ^ 2 * |t₂| * (‖η‖ ^ 2 * ‖𝓕 g η‖))
    (ae_of_all _ fun η r _ ↦ by
      dsimp only [F'', F]
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_cexp_two_pi_inner_mul_I, one_mul,
        Real.norm_eq_abs, sq_abs]
      have hj : η j ^ 2 ≤ ‖η‖ ^ 2 := by
        have h : |η j| ≤ ‖η‖ := PiLp.norm_apply_le η j
        rw [← sq_abs (η j)]
        gcongr
      have hm := norm_cwMultiplier_le f g t₂ η
      calc (2 * Real.pi) ^ 2 * η j ^ 2 * ‖cwMultiplier f g t₂ η‖
          ≤ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 * (‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖) := by gcongr
        _ = (2 * Real.pi) ^ 2 * (‖η‖ ^ 2 * ‖𝓕 f η‖) +
              (2 * Real.pi) ^ 2 * |t₂| * (‖η‖ ^ 2 * ‖𝓕 g η‖) := by ring)
    ((hf_sq.const_mul ((2 * Real.pi) ^ 2)).add (hg_sq.const_mul ((2 * Real.pi) ^ 2 * |t₂|)))
    (ae_of_all _ fun η r _ ↦ by
      have hderiv := ((hasDerivAt_cexp_axis η y j r).mul_const (cwMultiplier f g t₂ η)).const_mul
        (2 * Real.pi * Complex.I * (η j : ℂ))
      convert hderiv using 1
      dsimp only [F'', F]
      have hsq : (2 * Real.pi * Complex.I * (η j : ℂ)) *
          (2 * Real.pi * Complex.I * (η j : ℂ)) = -(2 * Real.pi : ℂ) ^ 2 * (η j : ℂ) ^ 2 := by
        calc (2 * Real.pi * Complex.I * (η j : ℂ)) * (2 * Real.pi * Complex.I * (η j : ℂ))
            = (2 * Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (η j : ℂ) ^ 2 := by ring
          _ = (2 * Real.pi : ℂ) ^ 2 * (-1) * (η j : ℂ) ^ 2 := by rw [Complex.I_sq]
          _ = -(2 * Real.pi : ℂ) ^ 2 * (η j : ℂ) ^ 2 := by ring
      rw [← hsq]
      ring)
  rw [hF_eq] at h1
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private lemma iteratedDeriv_two_eq_of_hasDerivAt {F F' : ℝ → ℂ} {F'' : ℂ} {t₀ : ℝ}
    (h1 : ∀ t, HasDerivAt F (F' t) t) (h2 : HasDerivAt F' F'' t₀) :
    iteratedDeriv 2 F t₀ = F'' := by
  have hderiv : deriv F = F' := funext fun t ↦ (h1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hderiv]
  exact h2.deriv

theorem cwSolution_satisfies_pde {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_int : Integrable (𝓕 f)) (hg_int : Integrable (𝓕 g))
    (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖))
    (hg_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 g η‖))
    (hcone : ∀ η : EuclideanSpace ℝ (Fin 3),
      η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 → 𝓕 f η = 0 ∧ 𝓕 g η = 0)
    (t₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    -(iteratedDeriv 2 (fun t ↦ cwSolution f g t y) t₂)
      - iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 0 1)) 0
      + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 1 1)) 0
      + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 2 1)) 0
      = 0 := by
  have ht := cwSolution_hasDerivAt_t2_aux hf_int hg_int hf_sq hg_sq y t₂
  have h0 := cwSolution_hasDerivAt_axis_aux hf_int hg_int hf_sq hg_sq 0 t₂ y 0
  have h1 := cwSolution_hasDerivAt_axis_aux hf_int hg_int hf_sq hg_sq 1 t₂ y 0
  have h2 := cwSolution_hasDerivAt_axis_aux hf_int hg_int hf_sq hg_sq 2 t₂ y 0
  have hdt : iteratedDeriv 2 (fun t ↦ cwSolution f g t y) t₂ = cwTimeDeriv2 f g t₂ y :=
    iteratedDeriv_two_eq_of_hasDerivAt
      (fun t ↦ (cwSolution_hasDerivAt_t2_aux hf_int hg_int hf_sq hg_sq y t).2.1) ht.2.2.2
  have hd_axis : ∀ j : Fin 3,
      iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single j 1)) 0 =
        cwAxisDeriv2 f g j t₂ y := fun j ↦ by
    have hj := cwSolution_hasDerivAt_axis_aux hf_int hg_int hf_sq hg_sq j t₂ y 0
    have heq := iteratedDeriv_two_eq_of_hasDerivAt
      (fun s : ℝ ↦ (cwSolution_hasDerivAt_axis_aux hf_int hg_int hf_sq hg_sq j t₂ y s).2.1)
      hj.2.2.2
    simpa using heq
  rw [hdt, hd_axis 0, hd_axis 1, hd_axis 2]
  have hint_t := ht.2.2.1
  have hint_0 := h0.2.2.1
  have hint_1 := h1.2.2.1
  have hint_2 := h2.2.2.1
  simp only [zero_smul, add_zero] at hint_0 hint_1 hint_2
  change -(∫ η, _) - (∫ η, _) + (∫ η, _) + (∫ η, _) = 0
  rw [← integral_neg', ← integral_sub' hint_t.neg hint_0,
    ← integral_add' (hint_t.neg.sub hint_0) hint_1,
    ← integral_add' ((hint_t.neg.sub hint_0).add hint_1) hint_2]
  convert integral_zero (EuclideanSpace ℝ (Fin 3)) ℂ using 2
  ext η
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  by_cases hη : InHyperbolicCone η
  · have hfreq : cwFreq η ^ 2 = (2 * Real.pi) ^ 2 * (η 1 ^ 2 + η 2 ^ 2 - η 0 ^ 2) :=
      cwFreq_sq_of_inHyperbolicCone hη
    have hfreqC : (cwFreq η ^ 2 : ℂ) =
        ((2 * Real.pi : ℂ) ^ 2 * ((η 1 : ℂ) ^ 2 + (η 2 : ℂ) ^ 2 - (η 0 : ℂ) ^ 2)) := by
      exact_mod_cast hfreq
    rw [hfreqC]
    ring
  · obtain ⟨hf0, hg0⟩ := hcone η ((not_inHyperbolicCone_iff η).mp hη)
    have hm0 : cwMultiplier f g t₂ η = 0 := by simp [cwMultiplier_apply, hf0, hg0]
    simp [hm0]

/-- **Split `(2, 2)` Fourier-cone well-posedness**: for continuous integrable initial data `(f, g)`
satisfying weighted `‖η‖^2` Fourier integrability and supported in `InHyperbolicCone`,
`cwSolution f g` obeys the stability estimate, attains initial data `(f, g)` at `t₂ = 0`, and
solves the `(2, 2)` ultrahyperbolic PDE everywhere. -/
theorem craigWeinstein_fourier_wellPosed {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hg_cont : Continuous g) (hg_int : Integrable g)
    (hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖))
    (hg_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 g η‖))
    (hcone : ∀ η : EuclideanSpace ℝ (Fin 3),
      η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 → 𝓕 f η = 0 ∧ 𝓕 g η = 0) :
    (∀ t₂ y, ‖cwSolution f g t₂ y‖ ≤ ∫ η, (‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖)) ∧
    (cwSolution f g 0 = f) ∧
    (∀ y, HasDerivAt (fun t ↦ cwSolution f g t y) (g y) 0) ∧
    (∀ t₂ y,
      -(iteratedDeriv 2 (fun t ↦ cwSolution f g t y) t₂)
        - iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 0 1)) 0
        + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 1 1)) 0
        + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 2 1)) 0
        = 0) := by
  have hf_fint : Integrable (𝓕 f) := integrable_fourier_of_integrable_norm_sq_mul hf_int hf_sq
  have hg_fint : Integrable (𝓕 g) := integrable_fourier_of_integrable_norm_sq_mul hg_int hg_sq
  refine ⟨fun t₂ y ↦ norm_cwSolution_le hf_fint hg_fint t₂ y,
    cwSolution_zero g hf_cont hf_int hf_fint, fun y ↦ ?_,
    fun t₂ y ↦ cwSolution_satisfies_pde hf_fint hg_fint hf_sq hg_sq hcone t₂ y⟩
  have ht0 := (cwSolution_hasDerivAt_t2_aux hf_fint hg_fint hf_sq hg_sq y 0).2.1
  have hval : cwTimeDeriv1 f g 0 y = g y := by
    have hmul : cwTimeDeriv1 f g 0 y = 𝓕⁻ (𝓕 g) y := by
      simp only [cwTimeDeriv1, cwMultiplierDeriv_zero, Real.fourierInv_eq', smul_eq_mul]
    rw [hmul]
    exact congrFun (hg_cont.fourierInv_fourier_eq hg_int hg_fint) y
  rwa [hval] at ht0

/-- Non-vacuity of `craigWeinstein_fourier_wellPosed`: there exists a nonzero pair of smooth
Schwartz initial data `(f, g)` satisfying all hypotheses of `craigWeinstein_fourier_wellPosed`. -/
theorem craigWeinstein_fourier_wellPosed_nonvacuous :
    ∃ f g : EuclideanSpace ℝ (Fin 3) → ℂ,
      f ≠ 0 ∧ g ≠ 0 ∧ Continuous f ∧ Integrable f ∧ Continuous g ∧ Integrable g ∧
      Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 f η‖) ∧
      Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 g η‖) ∧
      (∀ η : EuclideanSpace ℝ (Fin 3), η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 → 𝓕 f η = 0 ∧ 𝓕 g η = 0) := by
  let c : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 1 1
  let b : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let fHat₀ : EuclideanSpace ℝ (Fin 3) → ℂ := fun η ↦ (b η : ℂ)
  have hb_cont : ContDiff ℝ (⊤ : ℕ∞) fHat₀ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hb_supp : HasCompactSupport fHat₀ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let fHat : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hb_supp.toSchwartzMap hb_cont
  let fS : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := 𝓕⁻ fHat
  let gS : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := (2 : ℂ) • fS
  have hf_fourier : 𝓕 (fS : EuclideanSpace ℝ (Fin 3) → ℂ) = ⇑fHat := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq fHat)
  have hg_fourier : 𝓕 (gS : EuclideanSpace ℝ (Fin 3) → ℂ) = ⇑((2 : ℂ) • fHat) := by
    rw [← SchwartzMap.fourier_coe]
    have hgS : 𝓕 gS = (2 : ℂ) • fHat := by
      dsimp only [gS, fS]
      rw [FourierSMul.fourier_smul, FourierInvPair.fourier_fourierInv_eq]
    exact congrArg DFunLike.coe hgS
  have hf_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 (fS : EuclideanSpace ℝ (Fin 3) → ℂ) η‖) := by
    simpa [hf_fourier] using fHat.integrable_pow_mul volume 2
  have hg_sq : Integrable (fun η ↦ ‖η‖ ^ 2 * ‖𝓕 (gS : EuclideanSpace ℝ (Fin 3) → ℂ) η‖) := by
    simpa [hg_fourier] using ((2 : ℂ) • fHat).integrable_pow_mul volume 2
  have hcone : ∀ η : EuclideanSpace ℝ (Fin 3),
      η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 →
      𝓕 (fS : EuclideanSpace ℝ (Fin 3) → ℂ) η = 0 ∧
        𝓕 (gS : EuclideanSpace ℝ (Fin 3) → ℂ) η = 0 := by
    intro η hη
    have hb0 : b η = 0 := by
      refine b.zero_of_le_dist ?_
      by_contra hlt
      push Not at hlt
      rw [dist_eq_norm] at hlt
      have hrOut : b.rOut = 1 / 2 := rfl
      rw [hrOut] at hlt
      have h0 : |η 0| < 1 / 2 := by
        simpa [c] using (PiLp.norm_apply_le (η - c) 0).trans_lt hlt
      have h1 : |η 1 - 2| < 1 / 2 := by
        simpa [c] using (PiLp.norm_apply_le (η - c) 1).trans_lt hlt
      have h0_sq : η 0 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp h0]
      have h1_lt : 3 / 2 < η 1 := by linarith [(abs_lt.mp h1).1]
      have h1_sq : 9 / 4 < η 1 ^ 2 := by nlinarith
      nlinarith [sq_nonneg (η 2)]
    simp [hf_fourier, hg_fourier, fHat, fHat₀, hb0]
  have hf_ne : (fS : EuclideanSpace ℝ (Fin 3) → ℂ) ≠ 0 := by
    intro hf0
    have hc1 : b c = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    have hF0 : 𝓕 (fS : EuclideanSpace ℝ (Fin 3) → ℂ) c = 0 := by
      rw [hf0]
      simp [Real.fourier_eq']
    have hFc : 𝓕 (fS : EuclideanSpace ℝ (Fin 3) → ℂ) c = 1 := by
      simp [hf_fourier, fHat, fHat₀, hc1]
    exact one_ne_zero (hFc.symm.trans hF0)
  have hg_ne : (gS : EuclideanSpace ℝ (Fin 3) → ℂ) ≠ 0 := by
    intro hg0
    apply hf_ne
    ext x
    have hx : (2 : ℂ) * fS x = 0 := congrFun hg0 x
    exact (mul_eq_zero.mp hx).resolve_left two_ne_zero
  exact ⟨fS, gS, hf_ne, hg_ne, fS.continuous, fS.integrable, gS.continuous, gS.integrable,
    hf_sq, hg_sq, hcone⟩

/-- Nonzero global `(2, 2)` Fourier-cone solution obtained by applying
`craigWeinstein_fourier_wellPosed` to `craigWeinstein_fourier_wellPosed_nonvacuous`. -/
theorem craigWeinstein_fourier_wellPosed_exists_nonzero_solution :
    ∃ f g : EuclideanSpace ℝ (Fin 3) → ℂ,
      f ≠ 0 ∧ g ≠ 0 ∧
      (∀ t₂ y, ‖cwSolution f g t₂ y‖ ≤ ∫ η, (‖𝓕 f η‖ + |t₂| * ‖𝓕 g η‖)) ∧
      (cwSolution f g 0 = f) ∧
      (∀ y, HasDerivAt (fun t ↦ cwSolution f g t y) (g y) 0) ∧
      (∀ t₂ y,
        -(iteratedDeriv 2 (fun t ↦ cwSolution f g t y) t₂)
          - iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 0 1)) 0
          + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 1 1)) 0
          + iteratedDeriv 2 (fun s : ℝ ↦ cwSolution f g t₂ (y + s • EuclideanSpace.single 2 1)) 0
          = 0) := by
  obtain ⟨f, g, hf_ne, hg_ne, hfc, hfi, hgc, hgi, hfs, hgs, hcone⟩ :=
    craigWeinstein_fourier_wellPosed_nonvacuous
  exact ⟨f, g, hf_ne, hg_ne, craigWeinstein_fourier_wellPosed hfc hfi hgc hgi hfs hgs hcone⟩

end FourierWellPosed

/-! ### 3. Nonlocality of the Craig--Weinstein Constraint -/

section Nonlocality

private noncomputable def sliceFourierIntegral (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (z : ℂ) : ℂ :=
  let η' := η - η i • EuclideanSpace.single i 1
  ∫ y : EuclideanSpace ℝ (Fin 3),
    Complex.exp (-2 * Real.pi * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * z)) * f y

private lemma sliceFourierIntegral_ofReal (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (r : ℝ) :
    sliceFourierIntegral f η i (r : ℂ) =
      𝓕 f (η + (r - η i) • EuclideanSpace.single i 1) := by
  let η' := η - η i • EuclideanSpace.single i 1
  have hη : η' + r • EuclideanSpace.single i 1 = η + (r - η i) • EuclideanSpace.single i 1 := by
    simp only [η']
    module
  rw [← hη, sliceFourierIntegral, Real.fourier_eq']
  dsimp only
  congr 1 with y
  rw [smul_eq_mul]
  congr 2
  have hinner : ⟪y, η' + r • EuclideanSpace.single i 1⟫ = ⟪y, η'⟫ + y i * r := by
    simp [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
    ring
  rw [hinner]
  push_cast
  ring

private lemma differentiable_sliceFourierIntegral {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Differentiable ℂ (sliceFourierIntegral f η i) := by
  let η' := η - η i • EuclideanSpace.single i 1
  let K : Set (EuclideanSpace ℝ (Fin 3)) := tsupport f
  have hK : IsCompact K := hf_supp.isCompact
  obtain ⟨M_f, hM_f⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  have hcont_y : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) K :=
    continuous_norm.continuousOn
  obtain ⟨R_y, hR_y⟩ := hK.exists_bound_of_continuousOn hcont_y
  let F : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ := fun z y ↦
    Complex.exp (-2 * Real.pi * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * z)) * f y
  let F' : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ := fun z y ↦
    (-2 * Real.pi * Complex.I * (y i : ℂ)) * F z y
  intro z₀
  let C : ℝ := (2 * Real.pi * max R_y 0) *
      Real.exp (2 * Real.pi * max R_y 0 * (‖z₀‖ + 1)) * max M_f 0
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hC_int : Integrable (K.indicator (fun _ ↦ C)) := by
    rw [integrable_indicator_iff hK_meas]
    exact integrableOn_const hK.measure_lt_top.ne
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z ↦ by
    have hcont : Continuous (F z) := by
      have hin : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, η'⟫ :=
        continuous_id.inner continuous_const
      have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i :=
        (EuclideanSpace.proj i).continuous
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i :=
      (EuclideanSpace.proj i).continuous
    have hcont : Continuous (F' z₀) := by
      have hin : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, η'⟫ :=
        continuous_id.inner continuous_const
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F z₀) := by
    have hcont : Continuous (F z₀) := by
      have hin : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, η'⟫ :=
        continuous_id.inner continuous_const
      have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i :=
        (EuclideanSpace.proj i).continuous
      fun_prop
    have hsupp : HasCompactSupport (F z₀) := by
      dsimp only [F]
      exact hf_supp.mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hdiff_pt : ∀ (y : EuclideanSpace ℝ (Fin 3)) (z : ℂ),
      HasDerivAt (fun w ↦ F w y) (F' z y) z := fun y z ↦ by
    have harg : HasDerivAt
        (fun w : ℂ ↦ -2 * Real.pi * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * w))
        (-2 * Real.pi * Complex.I * (y i : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (⟪y, η'⟫ : ℂ) + (y i : ℂ) * w) (y i : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (y i : ℂ)).const_add (⟪y, η'⟫ : ℂ)
      convert h1.const_mul (-2 * Real.pi * Complex.I) using 1
    convert harg.cexp.mul_const (f y) using 1
    simp only [F', F]
    ring
  have hbound : ∀ (y : EuclideanSpace ℝ (Fin 3)) (z : ℂ), z ∈ ball z₀ 1 →
      ‖F' z y‖ ≤ K.indicator (fun _ ↦ C) y := fun y z hz ↦ by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have hnorm_y : ‖y‖ ≤ max R_y 0 := by
        have := hR_y y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left R_y 0)
      have hyi : |y i| ≤ max R_y 0 := (PiLp.norm_apply_le y i).trans hnorm_y
      have hfy : ‖f y‖ ≤ max M_f 0 := (hM_f y hy).trans (le_max_left M_f 0)
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hz
        have := norm_sub_norm_le z z₀
        linarith
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * z)).re ≤
          2 * Real.pi * max R_y 0 * (‖z₀‖ + 1) := by
        have hre_eq : (-2 * (Real.pi : ℂ) * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * z)).re =
            2 * Real.pi * y i * z.im := by
          simp [Complex.mul_re, Complex.mul_im]
          ring
        rw [hre_eq]
        have hzim : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
        have h1 : |2 * Real.pi * y i * z.im| ≤ 2 * Real.pi * max R_y 0 * (‖z₀‖ + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
          calc 2 * Real.pi * |y i| * |z.im|
              ≤ 2 * Real.pi * max R_y 0 * ‖z‖ := by gcongr
            _ ≤ 2 * Real.pi * max R_y 0 * (‖z₀‖ + 1) := by gcongr
        exact (le_abs_self _).trans h1
      have hF_le : ‖F z y‖ ≤ Real.exp (2 * Real.pi * max R_y 0 * (‖z₀‖ + 1)) * max M_f 0 := by
        rw [norm_mul, Complex.norm_exp]
        have hexp : Real.exp
            (-2 * (Real.pi : ℂ) * Complex.I * ((⟪y, η'⟫ : ℂ) + (y i : ℂ) * z)).re ≤
            Real.exp (2 * Real.pi * max R_y 0 * (‖z₀‖ + 1)) := Real.exp_le_exp.mpr hre
        exact mul_le_mul hexp hfy (norm_nonneg _) (Real.exp_pos _).le
      dsimp only [F']
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hmul : 2 * Real.pi * |y i| * ‖F z y‖ ≤
          (2 * Real.pi * max R_y 0) *
            (Real.exp (2 * Real.pi * max R_y 0 * (‖z₀‖ + 1)) * max M_f 0) := by gcongr
      exact hmul.trans_eq (by dsimp only [C]; ring)
    · rw [indicator_of_notMem hy]
      have hfy0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [F', F, hfy0]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball z₀ 1) (x₀ := z₀)
    (ball_mem_nhds z₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    (ae_of_all _ hbound) hC_int (ae_of_all _ fun y z _ ↦ hdiff_pt y z)
  exact hres.2.differentiableAt

private lemma fourier_eq_zero_of_eventually_slice_zero {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) {R : ℝ}
    (hvanish : ∀ r : ℝ, R < r → 𝓕 f (η + (r - η i) • EuclideanSpace.single i 1) = 0) :
    𝓕 f η = 0 := by
  let F : ℂ → ℂ := sliceFourierIntegral f η i
  have hdiff : DifferentiableOn ℂ F univ :=
    (differentiable_sliceFourierIntegral hf_cont hf_supp η i).differentiableOn
  have hana : AnalyticOnNhd ℂ F univ := hdiff.analyticOnNhd isOpen_univ
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by
    rw [frequently_nhdsWithin_iff, Filter.Frequently]
    intro hne
    rw [Filter.eventually_iff, _root_.mem_nhds_iff] at hne
    obtain ⟨U, hUsub, hUopen, hz₀U⟩ := hne
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀U
    let ε : ℝ := min (δ / 2) 1
    have hεpos : 0 < ε := lt_min (half_pos hδpos) zero_lt_one
    have hεlt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
    let z : ℂ := ((R + 1 + ε : ℝ) : ℂ)
    have hz_ball : z ∈ ball z₀ δ := by
      rw [mem_ball, dist_eq_norm]
      have hsub : z - z₀ = (ε : ℂ) := by simp only [z, z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
      exact hεlt
    have hz_ne : z ≠ z₀ := by
      intro h
      have := congrArg Complex.re h
      simp only [z, z₀, Complex.ofReal_re] at this
      linarith
    have hFz0 : F z = 0 := by
      dsimp only [F, z]
      rw [sliceFourierIntegral_ofReal]
      exact hvanish (R + 1 + ε) (by linarith)
    exact hUsub (hδball hz_ball) ⟨hFz0, hz_ne⟩
  have heq : EqOn F 0 univ :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z₀) hfreq
  have hFη : F (η i : ℂ) = 0 := heq (mem_univ (η i : ℂ))
  dsimp only [F] at hFη
  rw [sliceFourierIntegral_ofReal, sub_self, zero_smul, add_zero] at hFη
  exact hFη

/-- **Nonlocality of the `(2, 2)` Craig--Weinstein constraint**: if `f` is continuous with compact
support and `𝓕 f` vanishes outside the oscillatory `(2, 2)` cone `η₀² ≤ η₁² + η₂²` (i.e.
`η₁² + η₂² < η₀² → 𝓕 f η = 0`), then `f = 0` identically. -/
theorem craigWeinstein_constraint_nonlocal {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hcone : ∀ η : EuclideanSpace ℝ (Fin 3), η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 → 𝓕 f η = 0) :
    f = 0 := by
  have hF : 𝓕 f = 0 := by
    ext η
    refine fourier_eq_zero_of_eventually_slice_zero hf_cont hf_supp η 0 (R := |η 1| + |η 2|) ?_
    intro r hr
    let ξ : EuclideanSpace ℝ (Fin 3) := η + (r - η 0) • EuclideanSpace.single 0 1
    have h0 : ξ 0 = r := by simp [ξ]
    have h1 : ξ 1 = η 1 := by simp [ξ]
    have h2 : ξ 2 = η 2 := by simp [ξ]
    apply hcone ξ
    rw [h0, h1, h2]
    have hrnn : 0 ≤ |η 1| + |η 2| := by positivity
    have hsq : (|η 1| + |η 2|) ^ 2 < r ^ 2 := by nlinarith
    have hsum : η 1 ^ 2 + η 2 ^ 2 ≤ (|η 1| + |η 2|) ^ 2 := by
      have : (|η 1| + |η 2|) ^ 2 = η 1 ^ 2 + 2 * |η 1| * |η 2| + η 2 ^ 2 := by
        rw [add_sq, sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (η 1)) (abs_nonneg (η 2))]
    linarith
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have h'f_int : Integrable (𝓕 f) := by rw [hF]; exact integrable_zero _ _ _
  have hinv := hf_cont.fourierInv_fourier_eq hf_int h'f_int
  rw [hF] at hinv
  have hzero : 𝓕⁻ (0 : EuclideanSpace ℝ (Fin 3) → ℂ) = 0 := by
    ext y
    simp [Real.fourierInv_eq']
  rw [hzero] at hinv
  exact hinv.symm

/-- Dual-cone nonlocality: if `f` is continuous with compact support and `𝓕 f` vanishes on
`η₀² < η₁² + η₂²`, then `f = 0` identically. -/
theorem craigWeinstein_constraint_nonlocal_of_lt_sum_sq {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hcone : ∀ η : EuclideanSpace ℝ (Fin 3), η 0 ^ 2 < η 1 ^ 2 + η 2 ^ 2 → 𝓕 f η = 0) :
    f = 0 := by
  have hF : 𝓕 f = 0 := by
    ext η
    refine fourier_eq_zero_of_eventually_slice_zero hf_cont hf_supp η 1 (R := |η 0|) ?_
    intro r hr
    let ξ : EuclideanSpace ℝ (Fin 3) := η + (r - η 1) • EuclideanSpace.single 1 1
    have h0 : ξ 0 = η 0 := by simp [ξ]
    have h1 : ξ 1 = r := by simp [ξ]
    have h2 : ξ 2 = η 2 := by simp [ξ]
    apply hcone ξ
    rw [h0, h1, h2]
    have hsq : |η 0| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg (η 0)]
    rw [sq_abs] at hsq
    linarith [sq_nonneg (η 2)]
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have h'f_int : Integrable (𝓕 f) := by rw [hF]; exact integrable_zero _ _ _
  have hinv := hf_cont.fourierInv_fourier_eq hf_int h'f_int
  rw [hF] at hinv
  have hzero : 𝓕⁻ (0 : EuclideanSpace ℝ (Fin 3) → ℂ) = 0 := by
    ext y
    simp [Real.fourierInv_eq']
  rw [hzero] at hinv
  exact hinv.symm

/-- Combined Craig--Weinstein `(2, 2)` Cauchy obstruction: any continuous compactly supported
initial data `(f, g)` whose Fourier modes `(uHat · η)` solve the `(2, 2)` mode ODE
`uHat'' = (2π)^2 (η₀^2 - η₁^2 - η₂^2) uHat` and remain bounded in `t₂` must vanish identically. -/
theorem craigWeinstein_cauchy_data_vanishes_if_compactSupport
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (uHat uHat' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hinit : ∀ η, uHat 0 η = 𝓕 f η ∧ uHat' 0 η = 𝓕 g η)
    (hode : ∀ η t₂, HasDerivAt (fun t ↦ uHat t η) (uHat' t₂ η) t₂ ∧
      HasDerivAt (fun t ↦ uHat' t η)
        (((2 * Real.pi) ^ 2 * (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2) : ℝ) • uHat t₂ η) t₂)
    (hbound : ∀ η, ∃ C : ℝ, ∀ t₂, ‖uHat t₂ η‖ ≤ C) :
    f = 0 ∧ g = 0 := by
  have hcone : ∀ η : EuclideanSpace ℝ (Fin 3),
      η 1 ^ 2 + η 2 ^ 2 < η 0 ^ 2 → 𝓕 f η = 0 ∧ 𝓕 g η = 0 := by
    intro η hη
    let κ : ℝ := 2 * Real.pi * Real.sqrt (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2)
    have hdiff : 0 < η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2 := by linarith
    have hκ : 0 < κ := by positivity
    have hκsq : κ ^ 2 = (2 * Real.pi) ^ 2 * (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2) := by
      dsimp only [κ]
      rw [mul_pow, Real.sq_sqrt hdiff.le]
    have hz' : ∀ t₂, HasDerivAt (fun t ↦ uHat' t η) ((κ : ℂ) ^ 2 * uHat t₂ η) t₂ := by
      intro t₂
      convert (hode η t₂).2 using 1
      rw [Complex.real_smul, ← Complex.ofReal_pow, hκsq]
    obtain ⟨h0, h0'⟩ := craigWeinstein_mode_constraint_init hκ
      (fun t ↦ (hode η t).1) hz' (hbound η)
    obtain ⟨hf_eq, hg_eq⟩ := hinit η
    exact ⟨hf_eq ▸ h0, hg_eq ▸ h0'⟩
  exact ⟨craigWeinstein_constraint_nonlocal hf_cont hf_supp (fun η hη ↦ (hcone η hη).1),
    craigWeinstein_constraint_nonlocal hg_cont hg_supp (fun η hη ↦ (hcone η hη).2)⟩

end Nonlocality

end Papers.arxiv_2510_07891
