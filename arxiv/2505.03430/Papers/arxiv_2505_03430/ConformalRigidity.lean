module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim, Habin Yim, "Exact solutions
   of fluid equations on a sphere", arXiv:2505.03430, https://arxiv.org/abs/2505.03430v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim and Habin Yim,
"Exact solutions of fluid equations on a sphere", arXiv:2505.03430 (v1),
https://arxiv.org/abs/2505.03430v1. Original paper copyright (c) 2025 Sun-Chul Kim and Habin Yim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_03430/README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Conformal and Harmonic Rigidity for Spherical Fluid Flows

This module establishes the ordinary differential equation classification, real-slice holomorphic
identity extension, global conformal-spherical rigidity on `ℂ`, and local-to-global harmonic
functional relation theorem underlying the uniqueness of stationary vanishing-convection fluid
flows on the sphere in conformal Mercator coordinates `z = χ + i φ`.

## Main declarations

* `Papers.arxiv_2505_03430.log_deriv_ode_cosh_sq`: every scaled squared hyperbolic
  cosine `s ↦ β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2` (`β ≠ 0`) satisfies the nonlinear second-order
  ordinary differential equation `(Φ' / Φ)' * Φ = 2`.
* `Papers.arxiv_2505_03430.log_deriv_ode_exp_eq_zero`: every nonzero exponential profile
  `s ↦ A * Real.exp (B * s)` (`A ≠ 0`) has constant logarithmic derivative and therefore satisfies
  `(Φ' / Φ)' * Φ = 0` rather than `(Φ' / Φ)' * Φ = 2`.
* `Papers.arxiv_2505_03430.exists_cosh_sq_of_log_deriv_ode`: every positive `C²`
  solution of `(Φ' / Φ)' * Φ = 2` on a nonempty open interval `Metric.ball s₀ δ` has the form
  `Φ s = β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2` for some `β > 0` and `ω₀ : ℝ`.
* `Papers.arxiv_2505_03430.norm_deriv_sq_mul_cosh_sq_eq_on_univ_of_ball`: if an entire
  function `ζ : ℂ → ℂ` satisfies `‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2`
  on an open disk `Metric.ball z₀ r` (`r > 0`), then the identity holds for all `z : ℂ`.
* `Papers.arxiv_2505_03430.re_eq_or_neg_of_norm_deriv_sq_mul_cosh_sq_eq`: if an entire
  function `ζ : ℂ → ℂ` satisfies `‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2`
  across all of `ℂ`, then either `∀ z, (ζ z).re = z.re` or `∀ z, (ζ z).re = -z.re`.
* `Papers.arxiv_2505_03430.re_linear_of_harmonic_functional_relation_on_ball`: if an
  entire function `W : ℂ → ℂ` satisfies `deriv W z₀ ≠ 0`, `(W z₀).re ≠ 0`, and the conformal
  Poisson relation `Δ(F ∘ Re W)(z) = -(cosh z.re)⁻² * (W z).re` for a `C⁴` profile `F` on a
  neighborhood of `z₀`, then `(W z).re = K₁ * z.re + K₂` globally on `ℂ` with `K₁ ≠ 0`.

## Source correspondence

* Section 3, Theorem 1 (`eq:gg`, `eq:kam04`) and Theorem 2 (`eq:goert01`, `eq:goert02`) of
  `arXiv:2505.03430v1`: reduction of functional relations between stream function and harmonic
  vorticity in Mercator coordinates `z = χ + i φ` (`sin θ = (cosh χ)⁻¹`) to zonal dependence
  `(W z).re = K₁ * z.re + K₂`.

## Formalization Notes

* In `arXiv:2505.03430v1`, Section 3, line 236, equation (`eq:gg`), namely `(Φ' / Φ)' * Φ = 2`, is
  integrated as `Φ(ω) = A e^{B ω}`. For `Φ(ω) = A e^{B ω}` (`A ≠ 0`), `Φ' / Φ = B` is constant so
  `(Φ' / Φ)' * Φ = 0` (`log_deriv_ode_exp_eq_zero`). The positive `C²` solutions of
  `(Φ' / Φ)' * Φ = 2` on an open interval are `Φ(s) = β⁻² cosh²(β(s - ω₀))` with `β > 0`
  (`exists_cosh_sq_of_log_deriv_ode`, `log_deriv_ode_cosh_sq`). Substituting this profile yields
  the local conformal metric relation `‖ζ'(z)‖² cosh²(Re z) = cosh²(Re ζ(z))` for
  `ζ(z) = β(W(z) - ω₀)`, which extends to all of `ℂ` by analytic continuation and forces
  `Re ζ(z) = ±Re z` because `ζ` is entire (`re_eq_or_neg_of_norm_deriv_sq_mul_cosh_sq_eq`),
  recovering the zonal conclusion `(W z).re = K₁ * z.re + K₂`.
-/

@[expose] public section

open Complex InnerProductSpace Laplacian Metric Set
open scoped Topology

namespace Papers.arxiv_2505_03430

/-! ### Part 1: Positive ODE Classification for `(Φ' / Φ)' * Φ = 2` -/

/-- Every scaled squared hyperbolic cosine profile `s ↦ β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2`
with `β ≠ 0` satisfies the nonlinear second-order ordinary differential equation
`deriv (fun t ↦ deriv Φ t / Φ t) s * Φ s = 2` at every `s : ℝ`. -/
theorem log_deriv_ode_cosh_sq {β : ℝ} (hβ : β ≠ 0) (ω₀ s : ℝ) :
    deriv (fun t ↦ deriv (fun u ↦ β⁻¹ ^ 2 * Real.cosh (β * (u - ω₀)) ^ 2) t /
        (β⁻¹ ^ 2 * Real.cosh (β * (t - ω₀)) ^ 2)) s *
      (β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2) = 2 := by
  have hderiv₁ : ∀ t : ℝ,
      deriv (fun u ↦ β⁻¹ ^ 2 * Real.cosh (β * (u - ω₀)) ^ 2) t /
        (β⁻¹ ^ 2 * Real.cosh (β * (t - ω₀)) ^ 2) =
      2 * β * (Real.sinh (β * (t - ω₀)) / Real.cosh (β * (t - ω₀))) := by
    intro t
    have hlin : HasDerivAt (fun u ↦ β * (u - ω₀)) (β * 1) t :=
      ((hasDerivAt_id t).sub_const ω₀).const_mul β
    have hcosh : HasDerivAt (fun u ↦ Real.cosh (β * (u - ω₀)))
        (Real.sinh (β * (t - ω₀)) * (β * 1)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (β * (t - ω₀))).comp t hlin
    have hsq : HasDerivAt (fun u ↦ β⁻¹ ^ 2 * Real.cosh (β * (u - ω₀)) ^ 2)
        (β⁻¹ ^ 2 * ((2 : ℕ) * Real.cosh (β * (t - ω₀)) ^ (2 - 1) *
          (Real.sinh (β * (t - ω₀)) * (β * 1)))) t :=
      (hcosh.pow 2).const_mul (β⁻¹ ^ 2)
    rw [hsq.deriv]
    have hc : Real.cosh (β * (t - ω₀)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
    ring
  have hfun : (fun t ↦ deriv (fun u ↦ β⁻¹ ^ 2 * Real.cosh (β * (u - ω₀)) ^ 2) t /
        (β⁻¹ ^ 2 * Real.cosh (β * (t - ω₀)) ^ 2)) =
      fun t ↦ 2 * β * (Real.sinh (β * (t - ω₀)) / Real.cosh (β * (t - ω₀))) :=
    funext hderiv₁
  rw [hfun]
  have hlin : HasDerivAt (fun t ↦ β * (t - ω₀)) (β * 1) s :=
    ((hasDerivAt_id s).sub_const ω₀).const_mul β
  have hsinh : HasDerivAt (fun t ↦ Real.sinh (β * (t - ω₀)))
      (Real.cosh (β * (s - ω₀)) * (β * 1)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (β * (s - ω₀))).comp s hlin
  have hcosh : HasDerivAt (fun t ↦ Real.cosh (β * (t - ω₀)))
      (Real.sinh (β * (s - ω₀)) * (β * 1)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (β * (s - ω₀))).comp s hlin
  have hc : Real.cosh (β * (s - ω₀)) ≠ 0 := (Real.cosh_pos _).ne'
  have hquot : HasDerivAt (fun t ↦ 2 * β * (Real.sinh (β * (t - ω₀)) / Real.cosh (β * (t - ω₀))))
      (2 * β * ((Real.cosh (β * (s - ω₀)) * (β * 1) * Real.cosh (β * (s - ω₀)) -
        Real.sinh (β * (s - ω₀)) * (Real.sinh (β * (s - ω₀)) * (β * 1))) /
        Real.cosh (β * (s - ω₀)) ^ 2)) s :=
    (hsinh.div hcosh hc).const_mul (2 * β)
  rw [hquot.deriv]
  have hcs : Real.cosh (β * (s - ω₀)) ^ 2 - Real.sinh (β * (s - ω₀)) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (β * (s - ω₀))
  field_simp
  linear_combination hcs

/-- Every nonzero exponential profile `s ↦ A * Real.exp (B * s)` (`A ≠ 0`) has constant logarithmic
derivative `B` and therefore satisfies `deriv (fun t ↦ deriv Φ t / Φ t) s * Φ s = 0`. -/
theorem log_deriv_ode_exp_eq_zero {A : ℝ} (hA : A ≠ 0) (B s : ℝ) :
    deriv (fun t ↦ deriv (fun u ↦ A * Real.exp (B * u)) t / (A * Real.exp (B * t))) s *
      (A * Real.exp (B * s)) = 0 := by
  have hderiv₁ : ∀ t : ℝ,
      deriv (fun u ↦ A * Real.exp (B * u)) t / (A * Real.exp (B * t)) = B := by
    intro t
    have hlin : HasDerivAt (fun u ↦ B * u) (B * 1) t := (hasDerivAt_id t).const_mul B
    have hexp_inner : HasDerivAt (fun u ↦ Real.exp (B * u)) (Real.exp (B * t) * (B * 1)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (B * t)).comp t hlin
    have hexp : HasDerivAt (fun u ↦ A * Real.exp (B * u)) (A * (Real.exp (B * t) * (B * 1))) t :=
      hexp_inner.const_mul A
    rw [hexp.deriv]
    have he : Real.exp (B * t) ≠ 0 := Real.exp_ne_zero (B * t)
    field_simp
  have hfun : (fun t ↦ deriv (fun u ↦ A * Real.exp (B * u)) t / (A * Real.exp (B * t))) =
      fun _ ↦ B := funext hderiv₁
  rw [hfun, deriv_const, zero_mul]

private lemma eq_on_ball_of_hasDerivAt_zero {f : ℝ → ℝ} {s₀ δ : ℝ}
    (hf : ∀ s ∈ ball s₀ δ, HasDerivAt f 0 s) {s : ℝ} (hs : s ∈ ball s₀ δ)
    (hs₀ : s₀ ∈ ball s₀ δ) : f s = f s₀ := by
  refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ δ).isPreconnected
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hf t ht).deriv) hs hs₀

/-- Every positive `C²` solution `Φ : ℝ → ℝ` of `deriv (fun t ↦ deriv Φ t / Φ t) s * Φ s = 2` on
`Metric.ball s₀ δ` (`0 < δ`) has the form `Φ s = β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2` for some
`β > 0` and `ω₀ : ℝ`. -/
theorem exists_cosh_sq_of_log_deriv_ode {Φ : ℝ → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hΦ_reg : ∀ s ∈ ball s₀ δ, ContDiffAt ℝ 2 Φ s)
    (hΦ_pos : ∀ s ∈ ball s₀ δ, 0 < Φ s)
    (hΦ_ode : ∀ s ∈ ball s₀ δ, deriv (fun t ↦ deriv Φ t / Φ t) s * Φ s = 2) :
    ∃ β > 0, ∃ ω₀ : ℝ,
      ∀ s ∈ ball s₀ δ, Φ s = β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2 := by
  have hs₀ : s₀ ∈ ball s₀ δ := mem_ball_self hδ
  let h : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.log (Φ s)
  let h₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (deriv Φ s / Φ s)
  have hexp₂ : ∀ s ∈ ball s₀ δ, Real.exp (2 * h s) = Φ s := by
    intro s hs
    have h2 : 2 * h s = Real.log (Φ s) := by dsimp [h]; ring
    rw [h2, Real.exp_log (hΦ_pos s hs)]
  have hexp_neg₂ : ∀ s ∈ ball s₀ δ, Real.exp (-2 * h s) = (Φ s)⁻¹ := by
    intro s hs
    rw [show -2 * h s = -(2 * h s) by ring, Real.exp_neg, hexp₂ s hs]
  have hh_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt h (h₁ s) s := by
    intro s hs
    have hdΦ : HasDerivAt Φ (deriv Φ s) s :=
      ((hΦ_reg s hs).differentiableAt two_ne_zero).hasDerivAt
    have hlog : HasDerivAt (fun t ↦ Real.log (Φ t)) (deriv Φ s / Φ s) s :=
      hdΦ.log (hΦ_pos s hs).ne'
    simpa [h, h₁] using hlog.const_mul (1 / 2 : ℝ)
  have hh₁_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt h₁ (Real.exp (-2 * h s)) s := by
    intro s hs
    have hdΦ : DifferentiableAt ℝ Φ s := (hΦ_reg s hs).differentiableAt two_ne_zero
    have hd₂Φ : DifferentiableAt ℝ (deriv Φ) s :=
      ((hΦ_reg s hs).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
    have hquot_diff : DifferentiableAt ℝ (fun t ↦ deriv Φ t / Φ t) s :=
      hd₂Φ.div hdΦ (hΦ_pos s hs).ne'
    have hquot_val : deriv (fun t ↦ deriv Φ t / Φ t) s = 2 * (Φ s)⁻¹ := by
      have hne : Φ s ≠ 0 := (hΦ_pos s hs).ne'
      have hode := hΦ_ode s hs
      field_simp at hode ⊢
      linarith
    have h_raw : HasDerivAt h₁ ((1 / 2 : ℝ) * (2 * (Φ s)⁻¹)) s := by
      simpa [h₁, hquot_val] using hquot_diff.hasDerivAt.const_mul (1 / 2 : ℝ)
    convert h_raw using 1
    rw [hexp_neg₂ s hs]
    ring
  let q : ℝ → ℝ := fun s ↦ h₁ s ^ 2 + Real.exp (-2 * h s)
  have hq_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt q 0 s := by
    intro s hs
    have hsq : HasDerivAt (fun t ↦ h₁ t ^ 2)
        ((2 : ℕ) * h₁ s ^ (2 - 1) * Real.exp (-2 * h s)) s := (hh₁_deriv s hs).pow 2
    have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * h t))
        (Real.exp (-2 * h s) * (-2 * h₁ s)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-2 * h s)).comp s ((hh_deriv s hs).const_mul (-2))
    convert hsq.add hexp using 1
    push_cast
    ring
  have hq_const : ∀ s ∈ ball s₀ δ, q s = q s₀ :=
    fun s hs ↦ eq_on_ball_of_hasDerivAt_zero hq_deriv hs hs₀
  have hq₀_pos : 0 < q s₀ := by
    dsimp [q]
    positivity
  let β : ℝ := Real.sqrt (q s₀)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hq₀_pos
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hβ_sq : ∀ s ∈ ball s₀ δ, h₁ s ^ 2 + Real.exp (-2 * h s) = β ^ 2 := by
    intro s hs
    rw [show h₁ s ^ 2 + Real.exp (-2 * h s) = q s from rfl, hq_const s hs]
    exact (Real.sq_sqrt hq₀_pos.le).symm
  let B : ℝ → ℝ := fun s ↦ β * Real.exp (h s)
  let B₁ : ℝ → ℝ := fun s ↦ β * (h₁ s * Real.exp (h s))
  have hB_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt B (B₁ s) s := by
    intro s hs
    have hexp : HasDerivAt (fun t ↦ Real.exp (h t)) (Real.exp (h s) * h₁ s) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (h s)).comp s (hh_deriv s hs)
    convert hexp.const_mul β using 1
    dsimp [B₁]
    ring
  have hB₁_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt B₁ (β ^ 2 * B s) s := by
    intro s hs
    have hexp : HasDerivAt (fun t ↦ Real.exp (h t)) (Real.exp (h s) * h₁ s) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (h s)).comp s (hh_deriv s hs)
    have hprod : HasDerivAt B₁
        (β * (Real.exp (-2 * h s) * Real.exp (h s) + h₁ s * (Real.exp (h s) * h₁ s))) s :=
      ((hh₁_deriv s hs).mul hexp).const_mul β
    convert hprod using 1
    dsimp [B]
    linear_combination -β * Real.exp (h s) * hβ_sq s hs
  let fPos : ℝ → ℝ := fun s ↦ Real.exp (-β * (s - s₀)) * (B₁ s + β * B s)
  let fNeg : ℝ → ℝ := fun s ↦ Real.exp (β * (s - s₀)) * (B₁ s - β * B s)
  have hfPos_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt fPos 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun t ↦ -β * (t - s₀)) (-β * 1) s :=
      ((hasDerivAt_id s).sub_const s₀).const_mul (-β)
    have hexp : HasDerivAt (fun t ↦ Real.exp (-β * (t - s₀)))
        (Real.exp (-β * (s - s₀)) * (-β * 1)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-β * (s - s₀))).comp s hlin
    have hsum : HasDerivAt (fun t ↦ B₁ t + β * B t) (β ^ 2 * B s + β * B₁ s) s :=
      (hB₁_deriv s hs).add ((hB_deriv s hs).const_mul β)
    convert hexp.mul hsum using 1
    ring
  have hfNeg_deriv : ∀ s ∈ ball s₀ δ, HasDerivAt fNeg 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun t ↦ β * (t - s₀)) (β * 1) s :=
      ((hasDerivAt_id s).sub_const s₀).const_mul β
    have hexp : HasDerivAt (fun t ↦ Real.exp (β * (t - s₀)))
        (Real.exp (β * (s - s₀)) * (β * 1)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (β * (s - s₀))).comp s hlin
    have hdiff : HasDerivAt (fun t ↦ B₁ t - β * B t) (β ^ 2 * B s - β * B₁ s) s :=
      (hB₁_deriv s hs).sub ((hB_deriv s hs).const_mul β)
    convert hexp.mul hdiff using 1
    ring
  let aPos : ℝ := B s₀ + β⁻¹ * B₁ s₀
  let aNeg : ℝ := B s₀ - β⁻¹ * B₁ s₀
  have ha_prod : aPos * aNeg = 1 := by
    have hsq₀ : β ^ 2 - h₁ s₀ ^ 2 = Real.exp (-2 * h s₀) := by
      linarith [hβ_sq s₀ hs₀]
    have hexp_cancel : Real.exp (-2 * h s₀) * Real.exp (h s₀) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      convert Real.exp_zero
      ring
    calc
      aPos * aNeg = (β ^ 2 - h₁ s₀ ^ 2) * Real.exp (h s₀) ^ 2 := by
        dsimp [aPos, aNeg, B, B₁]
        field_simp
        ring
      _ = Real.exp (-2 * h s₀) * Real.exp (h s₀) ^ 2 := by rw [hsq₀]
      _ = 1 := hexp_cancel
  have ha_sum_pos : 0 < aPos + aNeg := by
    have hsum : aPos + aNeg = 2 * (β * Real.exp (h s₀)) := by dsimp [aPos, aNeg, B]; ring
    rw [hsum]
    positivity
  have haPos_pos : 0 < aPos := by
    by_contra hle
    push Not at hle
    have haNeg_pos : 0 < aNeg := by linarith
    have hprod_nonpos : aPos * aNeg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle haNeg_pos.le
    linarith [ha_prod]
  let ω₀ : ℝ := s₀ - β⁻¹ * Real.log aPos
  have haPos_eq : aPos = Real.exp (β * (s₀ - ω₀)) := by
    have harg : β * (s₀ - ω₀) = Real.log aPos := by
      dsimp [ω₀]
      field_simp
      ring
    rw [harg, Real.exp_log haPos_pos]
  have haNeg_eq : aNeg = Real.exp (-β * (s₀ - ω₀)) := by
    rw [show -β * (s₀ - ω₀) = -(β * (s₀ - ω₀)) by ring, Real.exp_neg, ← haPos_eq]
    exact eq_inv_of_mul_eq_one_right ha_prod
  refine ⟨β, hβ_pos, ω₀, fun s hs ↦ ?_⟩
  have hfPos_eq : fPos s = B₁ s₀ + β * B s₀ := by
    simpa [fPos] using eq_on_ball_of_hasDerivAt_zero hfPos_deriv hs hs₀
  have hfNeg_eq : fNeg s = B₁ s₀ - β * B s₀ := by
    simpa [fNeg] using eq_on_ball_of_hasDerivAt_zero hfNeg_deriv hs hs₀
  have hsum₁ : B₁ s + β * B s = (B₁ s₀ + β * B s₀) * Real.exp (β * (s - s₀)) := by
    calc
      B₁ s + β * B s = (Real.exp (β * (s - s₀)) * Real.exp (-β * (s - s₀))) *
          (B₁ s + β * B s) := by
        rw [← Real.exp_add, show β * (s - s₀) + -β * (s - s₀) = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (β * (s - s₀)) * fPos s := by dsimp [fPos]; ring
      _ = (B₁ s₀ + β * B s₀) * Real.exp (β * (s - s₀)) := by rw [hfPos_eq]; ring
  have hsum₂ : B₁ s - β * B s = (B₁ s₀ - β * B s₀) * Real.exp (-β * (s - s₀)) := by
    calc
      B₁ s - β * B s = (Real.exp (-β * (s - s₀)) * Real.exp (β * (s - s₀))) *
          (B₁ s - β * B s) := by
        rw [← Real.exp_add, show -β * (s - s₀) + β * (s - s₀) = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (-β * (s - s₀)) * fNeg s := by dsimp [fNeg]; ring
      _ = (B₁ s₀ - β * B s₀) * Real.exp (-β * (s - s₀)) := by rw [hfNeg_eq]; ring
  have hB_cosh : B s = Real.cosh (β * (s - ω₀)) := by
    have h2β : 2 * β * B s = (B₁ s₀ + β * B s₀) * Real.exp (β * (s - s₀)) -
        (B₁ s₀ - β * B s₀) * Real.exp (-β * (s - s₀)) := by
      linarith [hsum₁, hsum₂]
    have hB_exp : B s = (aPos * Real.exp (β * (s - s₀)) + aNeg * Real.exp (-β * (s - s₀))) / 2 := by
      dsimp [aPos, aNeg]
      field_simp at h2β ⊢
      linarith
    rw [hB_exp, haPos_eq, haNeg_eq, ← Real.exp_add, ← Real.exp_add,
      show β * (s₀ - ω₀) + β * (s - s₀) = β * (s - ω₀) by ring,
      show -β * (s₀ - ω₀) + -β * (s - s₀) = -(β * (s - ω₀)) by ring, Real.cosh_eq]
  calc
    Φ s = Real.exp (2 * h s) := (hexp₂ s hs).symm
    _ = Real.exp (h s) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    _ = (β⁻¹ * B s) ^ 2 := by dsimp [B]; field_simp
    _ = β⁻¹ ^ 2 * Real.cosh (β * (s - ω₀)) ^ 2 := by rw [hB_cosh, mul_pow]

/-! ### Part 2: Real-Slice-to-`ℂ` Holomorphic Identity Extension -/

private lemma differentiable_deriv_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  fun z ↦ (Differentiable.analyticAt hf z).deriv.differentiableAt

private lemma differentiable_conj_comp_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun t ↦ starRingEnd ℂ (f (starRingEnd ℂ t))) := by
  intro t
  have hfr : Differentiable ℝ f := hf.restrictScalars ℝ
  have h_eq : (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) = conjCLE ∘ f ∘ conjCLE := rfl
  rw [h_eq, differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨by fun_prop, ?_⟩
  have hcr : fderiv ℝ f (starRingEnd ℂ t) Complex.I =
      Complex.I * fderiv ℝ f (starRingEnd ℂ t) 1 := by
    simpa [smul_eq_mul] using
      (differentiableAt_complex_iff_differentiableAt_real.mp (hf (conjCLE t))).2
  rw [fderiv_comp t conjCLE.differentiableAt (hfr.differentiableAt.comp t conjCLE.differentiableAt),
    fderiv_comp t hfr.differentiableAt conjCLE.differentiableAt,
    conjCLE.fderiv, conjCLE.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    map_one, Complex.conj_I, map_neg, smul_eq_mul, hcr, map_mul]
  ring_nf

/-- If an entire function `ζ : ℂ → ℂ` satisfies the spherical conformal relation
`‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2` on an open disk
`Metric.ball z₀ r` (`0 < r`), then the relation holds for every `z : ℂ`. -/
theorem norm_deriv_sq_mul_cosh_sq_eq_on_univ_of_ball {ζ : ℂ → ℂ} (hζ : Differentiable ℂ ζ)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ z ∈ ball z₀ r, ‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2) :
    ∀ z : ℂ, ‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2 := by
  intro z
  let v : ℂ := z - z₀
  have hdζ : Differentiable ℂ (deriv ζ) := differentiable_deriv_entire hζ
  have hdζ_conj : Differentiable ℂ (fun u ↦ starRingEnd ℂ (deriv ζ (starRingEnd ℂ u))) :=
    differentiable_conj_comp_conj hdζ
  have hζ_conj : Differentiable ℂ (fun u ↦ starRingEnd ℂ (ζ (starRingEnd ℂ u))) :=
    differentiable_conj_comp_conj hζ
  let φ₁ : ℂ → ℂ := fun t ↦ z₀ + t * v
  let φ₂ : ℂ → ℂ := fun t ↦ starRingEnd ℂ z₀ + t * starRingEnd ℂ v
  have hφ₁ : Differentiable ℂ φ₁ := by dsimp [φ₁]; fun_prop
  have hφ₂ : Differentiable ℂ φ₂ := by dsimp [φ₂]; fun_prop
  let G : ℂ → ℂ := fun t ↦
    deriv ζ (φ₁ t) * (fun u ↦ starRingEnd ℂ (deriv ζ (starRingEnd ℂ u))) (φ₂ t) *
      Complex.cosh ((φ₁ t + φ₂ t) / 2) ^ 2 -
    Complex.cosh ((ζ (φ₁ t) + (fun u ↦ starRingEnd ℂ (ζ (starRingEnd ℂ u))) (φ₂ t)) / 2) ^ 2
  have hG_diff : Differentiable ℂ G := by
    refine (((hdζ.comp hφ₁).mul (hdζ_conj.comp hφ₂)).mul ?_).sub ?_
    · exact (Complex.differentiable_cosh.comp ((hφ₁.add hφ₂).div_const 2)).pow 2
    · exact (Complex.differentiable_cosh.comp
        (((hζ.comp hφ₁).add (hζ_conj.comp hφ₂)).div_const 2)).pow 2
  have hG_ana : AnalyticOnNhd ℂ G univ :=
    DifferentiableOn.analyticOnNhd hG_diff.differentiableOn isOpen_univ
  have hG_real : ∀ x : ℝ, G (x : ℂ) =
      ((‖deriv ζ (z₀ + (x : ℂ) * v)‖ ^ 2 * Real.cosh (z₀ + (x : ℂ) * v).re ^ 2 -
        Real.cosh (ζ (z₀ + (x : ℂ) * v)).re ^ 2 : ℝ) : ℂ) := by
    intro x
    set w : ℂ := z₀ + (x : ℂ) * v
    have hφ₁x : φ₁ (x : ℂ) = w := rfl
    have hφ₂x : φ₂ (x : ℂ) = starRingEnd ℂ w := by
      dsimp [φ₂, w]
      simp [map_add, map_mul]
    have hconj_w : starRingEnd ℂ (starRingEnd ℂ w) = w := Complex.conj_conj w
    have hre_eq : ∀ u : ℂ, (u + starRingEnd ℂ u) / 2 = (u.re : ℂ) := by
      intro u
      apply Complex.ext <;> simp
    have hmul_conj : deriv ζ w * starRingEnd ℂ (deriv ζ w) = ((‖deriv ζ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul']
      exact (Complex.ofReal_pow _ 2).symm
    dsimp [G]
    rw [hφ₁x, hφ₂x, hconj_w, hre_eq w, hre_eq (ζ w), hmul_conj, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cosh]
    push_cast
    ring
  have hG_freq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), G t = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin_iff] at hS
    obtain ⟨ε, hε, hsub⟩ := hS
    let δ : ℝ := min (ε / 2) (r / (2 * (‖v‖ + 1)))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨(δ : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hle : δ ≤ ε / 2 := min_le_left _ _
      linarith
    · exact Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    · rw [hG_real δ]
      have hw_mem : z₀ + (δ : ℂ) * v ∈ ball z₀ r := by
        rw [mem_ball, dist_self_add_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le]
        have hle : δ ≤ r / (2 * (‖v‖ + 1)) := min_le_right _ _
        have hv_pos : 0 < ‖v‖ + 1 := by positivity
        calc
          δ * ‖v‖ ≤ δ * (‖v‖ + 1) := by gcongr; linarith
          _ ≤ r / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr
          _ = r / 2 := by field_simp
          _ < r := by linarith
      rw [hball _ hw_mem, sub_self, Complex.ofReal_zero]
  have hG_zero : EqOn G 0 univ :=
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hG_freq
  have hG₁ : G ((1 : ℝ) : ℂ) = 0 := by simpa using hG_zero (mem_univ 1)
  rw [hG_real 1] at hG₁
  have hz_eq : z₀ + ((1 : ℝ) : ℂ) * v = z := by dsimp [v]; ring
  rw [hz_eq, Complex.ofReal_eq_zero, sub_eq_zero] at hG₁
  exact hG₁

/-! ### Part 3: Global Conformal-Spherical Rigidity on `ℂ` via Wirtinger Calculus -/

private noncomputable def wirtinger (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I

private lemma wirtinger_sub {F₁ F₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ F₁ z)
    (h₂ : DifferentiableAt ℝ F₂ z) :
    wirtinger (fun w ↦ F₁ w - F₂ w) z = wirtinger F₁ z - wirtinger F₂ z := by
  dsimp [wirtinger]
  rw [show (fun w ↦ F₁ w - F₂ w) = F₁ - F₂ from rfl, fderiv_sub h₁ h₂]
  simp only [sub_apply]
  ring

private lemma wirtinger_mul {F₁ F₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ F₁ z)
    (h₂ : DifferentiableAt ℝ F₂ z) :
    wirtinger (fun w ↦ F₁ w * F₂ w) z = F₁ z * wirtinger F₂ z + wirtinger F₁ z * F₂ z := by
  dsimp [wirtinger]
  rw [show (fun w ↦ F₁ w * F₂ w) = F₁ * F₂ from rfl, fderiv_mul h₁ h₂]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma wirtinger_holomorphic {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℂ H z) :
    wirtinger H z = 2 * deriv H z := by
  dsimp [wirtinger]
  rw [(hH.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ← toSpanSingleton_deriv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wirtinger_conj_holomorphic {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℂ H z) :
    wirtinger (fun w ↦ starRingEnd ℂ (H w)) z = 0 := by
  dsimp [wirtinger]
  have hHr : DifferentiableAt ℝ H z := hH.restrictScalars ℝ
  rw [show (fun w ↦ starRingEnd ℂ (H w)) = conjCLE ∘ H from rfl,
    fderiv_comp z conjCLE.differentiableAt hHr, conjCLE.fderiv,
    (hH.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_restrictScalars', ← toSpanSingleton_deriv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, conjCLE_apply, map_mul, map_one,
    Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wirtinger_ofReal_comp_re {g : ℝ → ℝ} {g' : ℝ} {H : ℂ → ℂ} {z : ℂ}
    (hg : HasDerivAt g g' (H z).re) (hH : DifferentiableAt ℂ H z) :
    wirtinger (fun w ↦ (g (H w).re : ℂ)) z = (g' : ℂ) * deriv H z := by
  dsimp [wirtinger]
  have hHr : HasFDerivAt H (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H z)) z :=
    hH.hasFDerivAt.restrictScalars ℝ
  have h₁ : HasFDerivAt (fun w ↦ (H w).re)
      (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H z))) z :=
    reCLM.hasFDerivAt.comp z hHr
  have h₂ : HasFDerivAt (fun w ↦ g (H w).re)
      ((ContinuousLinearMap.toSpanSingleton ℝ g').comp
        (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H z)))) z :=
    hg.hasFDerivAt.comp z h₁
  have hcomp : HasFDerivAt (fun w ↦ (g (H w).re : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ g').comp
        (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H z))))) z :=
    ofRealCLM.hasFDerivAt.comp z h₂
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ← toSpanSingleton_deriv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private lemma hasDerivAt_real_tanh (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdiv : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
      ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext fun x ↦ Real.tanh_eq_sinh_div_cosh x
  rw [hfun]
  convert hdiv using 1
  dsimp only
  field_simp

private lemma c₁_c₂_eq_zero_of_exp_comb_ne_zero {c₀ c₁ c₂ : ℂ}
    (hdisc : c₀ ^ 2 - 4 * c₁ * c₂ = 1)
    (hne : ∀ z : ℂ, c₀ + c₁ * Complex.exp z + c₂ * Complex.exp (-z) ≠ 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc₁ : c₁ = 0 := by
    by_contra hc₁_ne
    let w₁ : ℂ := (-c₀ + 1) / (2 * c₁)
    let w₂ : ℂ := (-c₀ - 1) / (2 * c₁)
    have hw_or : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hdiff : w₁ - w₂ = c₁⁻¹ := by
        dsimp [w₁, w₂]
        field_simp
        ring
      rw [hboth.1, hboth.2, sub_self] at hdiff
      exact inv_ne_zero hc₁_ne hdiff.symm
    have hroot : ∀ w : ℂ, w = w₁ ∨ w = w₂ → c₁ * w ^ 2 + c₀ * w + c₂ = 0 := by
      intro w hw
      have h4 : 4 * c₁ ≠ 0 := mul_ne_zero (by norm_num) hc₁_ne
      apply mul_left_cancel₀ h4
      rcases hw with rfl | rfl
      · dsimp [w₁]
        field_simp
        linear_combination -hdisc
      · dsimp [w₂]
        field_simp
        linear_combination -hdisc
    obtain ⟨w, hw_ne, hw_quad⟩ : ∃ w : ℂ, w ≠ 0 ∧ c₁ * w ^ 2 + c₀ * w + c₂ = 0 := by
      rcases hw_or with hw₁ | hw₂
      · exact ⟨w₁, hw₁, hroot w₁ (Or.inl rfl)⟩
      · exact ⟨w₂, hw₂, hroot w₂ (Or.inr rfl)⟩
    let z : ℂ := Complex.log w
    have hexp : Complex.exp z = w := Complex.exp_log hw_ne
    have hexp_neg : Complex.exp (-z) = w⁻¹ := by rw [Complex.exp_neg, hexp]
    apply hne z
    rw [hexp, hexp_neg]
    field_simp
    linear_combination hw_quad
  refine ⟨hc₁, ?_⟩
  by_contra hc₂_ne
  have hc₀_sq : c₀ ^ 2 = 1 := by linear_combination hdisc + 4 * c₂ * hc₁
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hc₀_sq
    exact zero_ne_one hc₀_sq
  let w : ℂ := -c₂ / c₀
  have hw_ne : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc₂_ne) hc₀_ne
  let z : ℂ := Complex.log w
  have hexp_neg : Complex.exp (-z) = w⁻¹ := by rw [Complex.exp_neg, Complex.exp_log hw_ne]
  apply hne z
  rw [hc₁, zero_mul, add_zero, hexp_neg]
  dsimp [w]
  field_simp
  ring

/-- If an entire function `ζ : ℂ → ℂ` satisfies the conformal spherical metric identity
`‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2` for every `z : ℂ`, then either
`∀ z : ℂ, (ζ z).re = z.re` or `∀ z : ℂ, (ζ z).re = -z.re`. -/
theorem re_eq_or_neg_of_norm_deriv_sq_mul_cosh_sq_eq {ζ : ℂ → ℂ} (hζ : Differentiable ℂ ζ)
    (h_eq : ∀ z : ℂ, ‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2) :
    (∀ z : ℂ, (ζ z).re = z.re) ∨ (∀ z : ℂ, (ζ z).re = -z.re) := by
  have hdζ_diff : Differentiable ℂ (deriv ζ) := differentiable_deriv_entire hζ
  have hdζ_ne : ∀ z : ℂ, deriv ζ z ≠ 0 := by
    intro z h0
    have hpos : 0 < Real.cosh (ζ z).re ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    have heq := h_eq z
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at heq
    linarith
  obtain ⟨v, hv_def⟩ : ∃ v : ℂ → ℂ, v = fun z ↦ (deriv ζ z)⁻¹ := ⟨_, rfl⟩
  have hv_diff : Differentiable ℂ v := fun z ↦ by rw [hv_def]; exact (hdζ_diff z).inv (hdζ_ne z)
  have hv_ne : ∀ z : ℂ, v z ≠ 0 := fun z ↦ by rw [hv_def]; exact inv_ne_zero (hdζ_ne z)
  have hv_mul : ∀ z : ℂ, v z * deriv ζ z = 1 := fun z ↦ by
    rw [hv_def]; exact inv_mul_cancel₀ (hdζ_ne z)
  have hv₁_diff : Differentiable ℂ (deriv v) := differentiable_deriv_entire hv_diff
  have hv₂_diff : Differentiable ℂ (deriv (deriv v)) := differentiable_deriv_entire hv₁_diff
  have hv₃_diff : Differentiable ℂ (deriv (deriv (deriv v))) := differentiable_deriv_entire hv₂_diff
  have hv_id : ∀ z : ℂ,
      (v z * starRingEnd ℂ (v z)) * ((Real.cosh (ζ z).re ^ 2 : ℝ) : ℂ) =
        ((Real.cosh z.re ^ 2 : ℝ) : ℂ) := by
    intro z
    have hmul : v z * starRingEnd ℂ (v z) = ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul']
      exact (Complex.ofReal_pow _ 2).symm
    rw [hmul, ← Complex.ofReal_mul]
    congr 1
    have hvn : ‖v z‖ = ‖deriv ζ z‖⁻¹ := by rw [hv_def]; exact norm_inv (deriv ζ z)
    have hdn : ‖deriv ζ z‖ ≠ 0 := norm_ne_zero_iff.mpr (hdζ_ne z)
    rw [hvn, inv_pow, ← h_eq z]
    field_simp
  have htanh_id : ∀ z : ℂ,
      (Real.tanh (ζ z).re : ℂ) = v z * (Real.tanh z.re : ℂ) - deriv v z := by
    intro z
    have hw_eq :
        wirtinger (fun w ↦ (v w * starRingEnd ℂ (v w)) * ((Real.cosh (ζ w).re ^ 2 : ℝ) : ℂ)) z =
          wirtinger (fun w ↦ ((Real.cosh w.re ^ 2 : ℝ) : ℂ)) z :=
      congrArg (fun F ↦ wirtinger F z) (funext hv_id)
    have hcosh_sq : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.cosh x ^ 2)
        (2 * Real.cosh t * Real.sinh t) t := by
      intro t
      convert (Real.hasDerivAt_cosh t).pow 2 using 1
      push_cast
      ring
    have hv_real : DifferentiableAt ℝ v z := (hv_diff z).restrictScalars ℝ
    have hv_conj_real : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (v w)) z := by
      simpa [Function.comp_def] using conjCLE.differentiableAt.comp z hv_real
    have hcosh_ζ_real : DifferentiableAt ℝ (fun w ↦ ((Real.cosh (ζ w).re ^ 2 : ℝ) : ℂ)) z := by
      have h₁ : DifferentiableAt ℝ (fun w ↦ (ζ w).re) z := by
        simpa [Function.comp_def] using reCLM.differentiableAt.comp z ((hζ z).restrictScalars ℝ)
      have h₂ : DifferentiableAt ℝ (fun w ↦ Real.cosh (ζ w).re ^ 2) z := by
        have hcosh_w : DifferentiableAt ℝ (fun w ↦ Real.cosh (ζ w).re) z := by
          simpa [Function.comp_def] using Real.differentiable_cosh.differentiableAt.comp z h₁
        exact hcosh_w.pow 2
      simpa [Function.comp_def] using ofRealCLM.differentiableAt.comp z h₂
    rw [wirtinger_mul (F₁ := fun w ↦ v w * starRingEnd ℂ (v w))
        (F₂ := fun w ↦ ((Real.cosh (ζ w).re ^ 2 : ℝ) : ℂ)) (hv_real.mul hv_conj_real)
        hcosh_ζ_real,
      wirtinger_mul hv_real hv_conj_real, wirtinger_conj_holomorphic (hv_diff z),
      wirtinger_holomorphic (hv_diff z),
      wirtinger_ofReal_comp_re (g := fun x ↦ Real.cosh x ^ 2) (hcosh_sq (ζ z).re) (hζ z),
      wirtinger_ofReal_comp_re (H := fun w : ℂ ↦ w) (g := fun x ↦ Real.cosh x ^ 2)
        (hcosh_sq z.re) differentiableAt_id,
      deriv_id''] at hw_eq
    have hc_z : (Real.cosh z.re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos z.re).ne'
    have hc_ζ : (Real.cosh (ζ z).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos (ζ z).re).ne'
    have h_step : 2 * (Real.cosh (ζ z).re : ℂ) * (Real.cosh z.re : ℂ) *
        ((Real.tanh (ζ z).re : ℂ) - (v z * (Real.tanh z.re : ℂ) - deriv v z)) = 0 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow] at hw_eq hv_id ⊢
      have h1 := hv_id z
      have h2 := hv_mul z
      field_simp [hc_z, hc_ζ] at hw_eq h1 ⊢
      have h_core : 2 * (Real.sinh (ζ z).re : ℂ) * (Real.cosh z.re : ℂ) +
          2 * (Real.cosh z.re : ℂ) * (Real.cosh (ζ z).re : ℂ) * deriv v z -
          2 * (Real.cosh (ζ z).re : ℂ) * v z * (Real.sinh z.re : ℂ) = 0 := by
        apply mul_right_cancel₀ hc_z
        rw [zero_mul]
        linear_combination
          (Real.cosh (ζ z).re : ℂ) * v z * hw_eq -
          2 * (Real.sinh (ζ z).re : ℂ) * (v z * starRingEnd ℂ (v z) *
            (Real.cosh (ζ z).re : ℂ) ^ 2) * h2 -
          2 * (Real.sinh (ζ z).re : ℂ) * h1 -
          2 * (Real.cosh (ζ z).re : ℂ) * deriv v z * h1
      linear_combination h_core
    have h2c_ne : 2 * (Real.cosh (ζ z).re : ℂ) * (Real.cosh z.re : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hc_ζ) hc_z
    exact sub_eq_zero.mp ((mul_eq_zero.mp h_step).resolve_left h2c_ne)
  have hquad_ode : ∀ z : ℂ, deriv v z ^ 2 - 2 * v z * deriv (deriv v) z + v z ^ 2 = 1 := by
    intro z
    have hw_eq : wirtinger (fun w ↦ (Real.tanh (ζ w).re : ℂ)) z =
        wirtinger (fun w ↦ v w * (Real.tanh w.re : ℂ) - deriv v w) z :=
      congrArg (fun F ↦ wirtinger F z) (funext htanh_id)
    have hv_real : DifferentiableAt ℝ v z := (hv_diff z).restrictScalars ℝ
    have hv₁_real : DifferentiableAt ℝ (deriv v) z := (hv₁_diff z).restrictScalars ℝ
    have htanh_real : DifferentiableAt ℝ (fun w ↦ (Real.tanh w.re : ℂ)) z := by
      have hre : DifferentiableAt ℝ (fun w : ℂ ↦ w.re) z := reCLM.differentiableAt
      have ht : DifferentiableAt ℝ (fun w : ℂ ↦ Real.tanh w.re) z := by
        simpa [Function.comp_def] using (hasDerivAt_real_tanh z.re).differentiableAt.comp z hre
      simpa [Function.comp_def] using ofRealCLM.differentiableAt.comp z ht
    rw [wirtinger_ofReal_comp_re (hasDerivAt_real_tanh (ζ z).re) (hζ z),
      wirtinger_sub (F₁ := fun w ↦ v w * (Real.tanh w.re : ℂ)) (F₂ := deriv v)
        (hv_real.mul htanh_real) hv₁_real,
      wirtinger_mul hv_real htanh_real,
      wirtinger_ofReal_comp_re (H := fun w : ℂ ↦ w) (hasDerivAt_real_tanh z.re)
        differentiableAt_id,
      deriv_id'', wirtinger_holomorphic (hv_diff z),
      wirtinger_holomorphic (hv₁_diff z)] at hw_eq
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] at hw_eq
    have ht := htanh_id z
    have hvm := hv_mul z
    linear_combination -v z * hw_eq + (1 - (Real.tanh (ζ z).re : ℂ) ^ 2) * hvm -
      ((Real.tanh (ζ z).re : ℂ) + v z * (Real.tanh z.re : ℂ) - deriv v z) * ht
  have hv₃_eq : ∀ z : ℂ, deriv (deriv (deriv v)) z = deriv v z := by
    intro z
    have hd_lhs : HasDerivAt (fun w ↦ deriv v w ^ 2 - 2 * v w * deriv (deriv v) w + v w ^ 2)
        (-2 * v z * (deriv (deriv (deriv v)) z - deriv v z)) z := by
      have h1 : HasDerivAt (fun w ↦ deriv v w ^ 2)
          ((2 : ℕ) * deriv v z ^ (2 - 1) * deriv (deriv v) z) z :=
        (hv₁_diff z).hasDerivAt.pow 2
      have h2 : HasDerivAt (fun w ↦ 2 * v w * deriv (deriv v) w)
          (2 * deriv v z * deriv (deriv v) z + 2 * v z * deriv (deriv (deriv v)) z) z := by
        have hmul_raw := (((hv_diff z).hasDerivAt.const_mul 2).mul (hv₂_diff z).hasDerivAt)
        convert hmul_raw using 1
      have h3 : HasDerivAt (fun w ↦ v w ^ 2) ((2 : ℕ) * v z ^ (2 - 1) * deriv v z) z :=
        (hv_diff z).hasDerivAt.pow 2
      convert (h1.sub h2).add h3 using 1
      push_cast
      ring
    have hd_rhs :
        HasDerivAt (fun w ↦ deriv v w ^ 2 - 2 * v w * deriv (deriv v) w + v w ^ 2) 0 z := by
      rw [funext hquad_ode]
      exact hasDerivAt_const z 1
    have hzero : -2 * v z * (deriv (deriv (deriv v)) z - deriv v z) = 0 :=
      hd_lhs.unique hd_rhs
    have h2v_ne : -2 * v z ≠ 0 := mul_ne_zero (by norm_num) (hv_ne z)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h2v_ne)
  let k₀ : ℂ → ℂ := fun z ↦ v z - deriv (deriv v) z
  let kPos : ℂ → ℂ := fun z ↦ Complex.exp (-z) * (deriv v z + deriv (deriv v) z)
  let kNeg : ℂ → ℂ := fun z ↦ Complex.exp z * (deriv (deriv v) z - deriv v z)
  have hk₀_const : ∀ z : ℂ, k₀ z = k₀ 0 := by
    refine fun z ↦ is_const_of_deriv_eq_zero (hv_diff.sub hv₂_diff) (fun w ↦ ?_) z 0
    have hd : HasDerivAt k₀ (deriv v w - deriv (deriv (deriv v)) w) w :=
      (hv_diff w).hasDerivAt.sub (hv₂_diff w).hasDerivAt
    have hdk : deriv (v - deriv (deriv v)) w = deriv k₀ w := rfl
    rw [hdk, hd.deriv, hv₃_eq w, sub_self]
  have hkPos_const : ∀ z : ℂ, kPos z = kPos 0 := by
    refine fun z ↦ is_const_of_deriv_eq_zero
      ((Complex.differentiable_exp.comp differentiable_neg).mul (hv₁_diff.add hv₂_diff))
      (fun w ↦ ?_) z 0
    have hexp : HasDerivAt (fun u ↦ Complex.exp (-u)) (Complex.exp (-w) * (-1)) w := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
    have hd : HasDerivAt kPos (Complex.exp (-w) * (-1) * (deriv v w + deriv (deriv v) w) +
        Complex.exp (-w) * (deriv (deriv v) w + deriv (deriv (deriv v)) w)) w :=
      hexp.mul ((hv₁_diff w).hasDerivAt.add (hv₂_diff w).hasDerivAt)
    have hdk : deriv (Complex.exp ∘ Neg.neg * (deriv v + deriv (deriv v))) w = deriv kPos w := rfl
    rw [hdk, hd.deriv, hv₃_eq w]
    ring
  have hkNeg_const : ∀ z : ℂ, kNeg z = kNeg 0 := by
    refine fun z ↦ is_const_of_deriv_eq_zero
      (Complex.differentiable_exp.mul (hv₂_diff.sub hv₁_diff)) (fun w ↦ ?_) z 0
    have hd : HasDerivAt kNeg (Complex.exp w * (deriv (deriv v) w - deriv v w) +
        Complex.exp w * (deriv (deriv (deriv v)) w - deriv (deriv v) w)) w :=
      (Complex.hasDerivAt_exp w).mul ((hv₂_diff w).hasDerivAt.sub (hv₁_diff w).hasDerivAt)
    have hdk : deriv (Complex.exp * (deriv (deriv v) - deriv v)) w = deriv kNeg w := rfl
    rw [hdk, hd.deriv, hv₃_eq w]
    ring
  let c₀ : ℂ := k₀ 0
  let c₁ : ℂ := kPos 0 / 2
  let c₂ : ℂ := kNeg 0 / 2
  have hv_form : ∀ z : ℂ, v z = c₀ + c₁ * Complex.exp z + c₂ * Complex.exp (-z) := by
    intro z
    have h₁ : deriv v z + deriv (deriv v) z = kPos 0 * Complex.exp z := by
      calc
        deriv v z + deriv (deriv v) z =
            (Complex.exp z * Complex.exp (-z)) * (deriv v z + deriv (deriv v) z) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp z * kPos z := by dsimp [kPos]; ring
        _ = kPos 0 * Complex.exp z := by rw [hkPos_const z]; ring
    have h₂ : deriv (deriv v) z - deriv v z = kNeg 0 * Complex.exp (-z) := by
      calc
        deriv (deriv v) z - deriv v z =
            (Complex.exp (-z) * Complex.exp z) * (deriv (deriv v) z - deriv v z) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp (-z) * kNeg z := by dsimp [kNeg]; ring
        _ = kNeg 0 * Complex.exp (-z) := by rw [hkNeg_const z]; ring
    have h₃ : v z - deriv (deriv v) z = c₀ := hk₀_const z
    dsimp [c₁, c₂]
    linear_combination h₃ + (1 / 2 : ℂ) * h₁ + (1 / 2 : ℂ) * h₂
  have hdisc : c₀ ^ 2 - 4 * c₁ * c₂ = 1 := by
    have hv₀ : v 0 = c₀ + c₁ + c₂ := by simpa using hv_form 0
    have hv₁₀ : deriv v 0 = c₁ - c₂ := by
      have hexp_neg0 : HasDerivAt (fun z ↦ Complex.exp (-z)) (Complex.exp (-0) * (-1)) 0 := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id 0).neg
      have hd : HasDerivAt (fun z ↦ c₀ + c₁ * Complex.exp z + c₂ * Complex.exp (-z))
          (0 + c₁ * Complex.exp 0 + c₂ * (Complex.exp (-0) * (-1))) 0 :=
        ((hasDerivAt_const 0 c₀).add ((Complex.hasDerivAt_exp 0).const_mul c₁)).add
          (hexp_neg0.const_mul c₂)
      rw [funext hv_form, hd.deriv]
      simp
      ring
    have hv₂₀ : deriv (deriv v) 0 = c₁ + c₂ := by
      have hk : v 0 - deriv (deriv v) 0 = c₀ := hk₀_const 0
      linear_combination hv₀ - hk
    have hq₀ := hquad_ode 0
    rw [hv₀, hv₁₀, hv₂₀] at hq₀
    linear_combination hq₀
  obtain ⟨hc₁_zero, hc₂_zero⟩ :=
    c₁_c₂_eq_zero_of_exp_comb_ne_zero hdisc (fun z ↦ by rw [← hv_form z]; exact hv_ne z)
  have hv_const : ∀ z : ℂ, v z = c₀ := by
    intro z
    rw [hv_form z, hc₁_zero, hc₂_zero]
    ring
  have hc₀_sq : c₀ ^ 2 = 1 := by linear_combination hdisc + 4 * c₂ * hc₁_zero
  have hre₀ : (ζ 0).re = 0 := by
    have heq₀ := h_eq 0
    have hnorm₁ : ‖deriv ζ 0‖ ^ 2 = 1 := by
      have hv₀ : (deriv ζ 0)⁻¹ = c₀ := by rw [← congrFun hv_def 0]; exact hv_const 0
      have hn : ‖c₀‖ ^ 2 = 1 := by
        rw [← norm_pow, hc₀_sq, norm_one]
      rw [← hv₀, norm_inv, inv_pow] at hn
      exact inv_eq_one.mp hn
    rw [hnorm₁, one_mul, Complex.zero_re, Real.cosh_zero, one_pow] at heq₀
    have hc_ge : 1 ≤ Real.cosh (ζ 0).re := Real.one_le_cosh (ζ 0).re
    have hc_eq : Real.cosh (ζ 0).re = 1 := by nlinarith
    by_contra hne₀
    have hlt : 1 < Real.cosh (ζ 0).re := Real.one_lt_cosh.mpr hne₀
    linarith
  rcases sq_eq_one_iff.mp hc₀_sq with hc₀_one | hc₀_neg
  · left
    have hdζ_eq : ∀ z : ℂ, deriv ζ z = 1 := by
      intro z
      have hvz : (deriv ζ z)⁻¹ = 1 := by
        rw [← hc₀_one, ← congrFun hv_def z]; exact hv_const z
      exact inv_eq_one.mp hvz
    have hζ_lin : ∀ z : ℂ, ζ z = z + ζ 0 := by
      intro z
      have hconst : ζ z - z = ζ 0 - 0 :=
        is_const_of_deriv_eq_zero (hζ.sub differentiable_id) (fun w ↦ by
          rw [deriv_sub (hζ w) differentiableAt_id, hdζ_eq w, deriv_id, sub_self]) z 0
      linear_combination hconst
    intro z
    rw [hζ_lin z, Complex.add_re, hre₀, add_zero]
  · right
    have hdζ_eq : ∀ z : ℂ, deriv ζ z = -1 := by
      intro z
      have hvz : (deriv ζ z)⁻¹ = -1 := by
        rw [← hc₀_neg, ← congrFun hv_def z]; exact hv_const z
      rw [← inv_inv (deriv ζ z), hvz, inv_neg, inv_one]
    have hζ_lin : ∀ z : ℂ, ζ z = -z + ζ 0 := by
      intro z
      have hconst : ζ z + z = ζ 0 + 0 :=
        is_const_of_deriv_eq_zero (hζ.add differentiable_id) (fun w ↦ by
          rw [deriv_add (hζ w) differentiableAt_id, hdζ_eq w, deriv_id, neg_add_cancel]) z 0
      linear_combination hconst
    intro z
    rw [hζ_lin z, Complex.add_re, Complex.neg_re, hre₀, add_zero]

/-! ### Part 4: Local-to-Global Harmonic Functional Relation Theorem -/

private lemma laplacian_comp_re_of_differentiable {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {g : ℝ → ℝ} {z : ℂ} (hg : ContDiffAt ℝ 2 g (H z).re) :
    Δ (fun w ↦ g (H w).re) z = deriv (deriv g) (H z).re * ‖deriv H z‖ ^ 2 := by
  have hdH : Differentiable ℂ (deriv H) := differentiable_deriv_entire hH
  have hHr : Differentiable ℝ H := hH.restrictScalars ℝ
  have hf_re : ∀ w : ℂ, HasFDerivAt (fun u ↦ (H u).re)
      (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H w))) w := by
    intro w
    have hHw : HasFDerivAt H (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H w)) w :=
      (hH w).hasFDerivAt.restrictScalars ℝ
    exact reCLM.hasFDerivAt.comp w hHw
  have hf₁ : ∀ v : ℂ,
      (fun w ↦ fderiv ℝ (fun u ↦ g (H u).re) w v) =ᶠ[𝓝 z]
        fun w ↦ deriv g (H w).re * (deriv H w * v).re := by
    intro v
    have h_ev : ∀ᶠ t in 𝓝 (H z).re, ContDiffAt ℝ 2 g t := hg.eventually (by simp)
    filter_upwards [(reCLM.continuous.comp hH.continuous).continuousAt.preimage_mem_nhds h_ev]
      with w hw
    have hw' : ContDiffAt ℝ 2 g (H w).re := hw
    have hg_diff : HasDerivAt g (deriv g (H w).re) (H w).re :=
      (hw'.differentiableAt two_ne_zero).hasDerivAt
    have hcomp : HasFDerivAt (fun u ↦ g (H u).re)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (H w).re)).comp
          (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H w)))) w :=
      hg_diff.hasFDerivAt.comp w (hf_re w)
    rw [hcomp.fderiv]
    simp [reCLM_apply, toSpanSingleton_deriv]
    ring
  have hf₂ : ∀ v : ℂ, iteratedFDeriv ℝ 2 (fun u ↦ g (H u).re) z ![v, v] =
      deriv (deriv g) (H z).re * (deriv H z * v).re ^ 2 +
        deriv g (H z).re * (deriv (deriv H) z * v * v).re := by
    intro v
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdg_diff : HasDerivAt (deriv g) (deriv (deriv g) (H z).re) (H z).re :=
      ((hg.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
    have h_factor₁ : HasFDerivAt (fun w ↦ deriv g (H w).re)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv g) (H z).re)).comp
          (reCLM.comp (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ H z)))) z :=
      HasFDerivAt.comp (f := fun u ↦ (H u).re) (g := deriv g) z hdg_diff.hasFDerivAt (hf_re z)
    have h_mul_v : HasDerivAt (fun w ↦ deriv H w * v) (deriv (deriv H) z * v) z :=
      (hdH z).hasDerivAt.mul_const v
    have h_mul_v_r : DifferentiableAt ℝ (fun w ↦ deriv H w * v) z :=
      ((hdH z).mul_const v).restrictScalars ℝ
    have h_factor₂ : HasFDerivAt (fun w ↦ (deriv H w * v).re)
        (reCLM.comp (fderiv ℝ (fun w ↦ deriv H w * v) z)) z :=
      reCLM.hasFDerivAt.comp (𝕜 := ℝ) z h_mul_v_r.hasFDerivAt
    have h_prod : HasFDerivAt (fun w ↦ deriv g (H w).re * (deriv H w * v).re) _ z :=
      h_factor₁.mul h_factor₂
    have h_congr : HasFDerivAt (fun w ↦ fderiv ℝ (fun u ↦ g (H u).re) w v) _ z :=
      h_prod.congr_of_eventuallyEq (hf₁ v)
    have hf_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ g (H u).re)) z := by
      have hf_c2 : ContDiffAt ℝ 2 (fun u ↦ g (H u).re) z :=
        hg.comp z (reCLM.contDiff.contDiffAt.comp z (hH.contDiff.contDiffAt.restrict_scalars ℝ))
      exact (hf_c2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hclm : fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ g (H u).re) w v) z =
        (fderiv ℝ (fderiv ℝ (fun u ↦ g (H u).re)) z).flip v := by
      simpa using fderiv_clm_apply hf_fderiv (differentiableAt_const v)
    have happly : (fderiv ℝ (fderiv ℝ (fun u ↦ g (H u).re)) z v) v =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ g (H u).re) w v) z v := by
      rw [hclm, ContinuousLinearMap.flip_apply]
    rw [happly, h_congr.fderiv,
      ((hdH z).mul_const v).fderiv_restrictScalars (𝕜 := ℝ), h_mul_v.hasFDerivAt.fderiv]
    simp [reCLM_apply, toSpanSingleton_deriv]
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [hf₂ 1, hf₂ Complex.I]
  have hnorm : (deriv H z * 1).re ^ 2 + (deriv H z * Complex.I).re ^ 2 = ‖deriv H z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hcancel : (deriv (deriv H) z * 1 * 1).re +
      (deriv (deriv H) z * Complex.I * Complex.I).re = 0 := by
    rw [mul_assoc (deriv (deriv H) z) Complex.I Complex.I, Complex.I_mul_I]
    simp
  linear_combination deriv (deriv g) (H z).re * hnorm + deriv g (H z).re * hcancel

private lemma deriv_two_neg_two_log_cosh (x : ℝ) :
    deriv (deriv (fun t ↦ -2 * Real.log (Real.cosh t))) x = -2 * (Real.cosh x)⁻¹ ^ 2 := by
  have hd₁ : deriv (fun t ↦ -2 * Real.log (Real.cosh t)) = fun t ↦ -2 * Real.tanh t := by
    ext t
    have hlog : HasDerivAt (fun u ↦ -2 * Real.log (Real.cosh u))
        (-2 * (Real.sinh t / Real.cosh t)) t :=
      ((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').const_mul (-2)
    rw [hlog.deriv, Real.tanh_eq_sinh_div_cosh]
  rw [hd₁]
  have hd₂ : HasDerivAt (fun t ↦ -2 * Real.tanh t) (-2 * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_real_tanh x).const_mul (-2)
  rw [hd₂.deriv, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linear_combination -hcs

/-- If an entire function `W : ℂ → ℂ` satisfies `deriv W z₀ ≠ 0`, `(W z₀).re ≠ 0`, and the local
conformal Poisson relation `Δ(F ∘ Re W)(z) = -(Real.cosh z.re)⁻¹ ^ 2 * (W z).re` on an open disk
`Metric.ball z₀ r` (`0 < r`) for a `C⁴` profile `F` on an open set `U` containing
`(W '' Metric.ball z₀ r).re`, then `(W z).re = K₁ * z.re + K₂` for all `z : ℂ` with `K₁ ≠ 0`. -/
theorem re_linear_of_harmonic_functional_relation_on_ball {W : ℂ → ℂ}
    (hW : Differentiable ℂ W) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℝ} (hU : IsOpen U)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 4 F U) (hdW : deriv W z₀ ≠ 0) (hWre : (W z₀).re ≠ 0)
    (hWU : ∀ z ∈ ball z₀ r, (W z).re ∈ U)
    (hlap : ∀ z ∈ ball z₀ r,
      Δ (fun w ↦ F (W w).re) z = -(Real.cosh z.re)⁻¹ ^ 2 * (W z).re) :
    ∃ K₁ K₂ : ℝ, K₁ ≠ 0 ∧ ∀ z : ℂ, (W z).re = K₁ * z.re + K₂ := by
  let ω : ℂ → ℝ := fun z ↦ (W z).re
  have hdW_entire : Differentiable ℂ (deriv W) := differentiable_deriv_entire hW
  have hω_cont : Continuous ω := reCLM.continuous.comp hW.continuous
  have hF₂_on : ContDiffOn ℝ 2 (deriv (deriv F)) U :=
    (hF.deriv_of_isOpen hU (m := 3) (by decide)).deriv_of_isOpen hU (m := 2) (by decide)
  -- Step 1: Shrink to a ball `ball z₀ r₁ ⊆ ball z₀ r` where `deriv W ≠ 0` and `ω ≠ 0`.
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :
      ∃ r₁ > 0, ball z₀ r₁ ⊆ ball z₀ r ∩ {z | deriv W z ≠ 0 ∧ ω z ≠ 0} := by
    have h_ev₁ : {z | deriv W z ≠ 0} ∈ 𝓝 z₀ :=
      hdW_entire.continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdW)
    have h_ev₂ : {z | ω z ≠ 0} ∈ 𝓝 z₀ :=
      hω_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hWre)
    have hmem : ball z₀ r ∩ {z | deriv W z ≠ 0 ∧ ω z ≠ 0} ∈ 𝓝 z₀ :=
      Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) (Filter.inter_mem h_ev₁ h_ev₂)
    exact Metric.mem_nhds_iff.mp hmem
  let Φ : ℝ → ℝ := fun s ↦ -s / deriv (deriv F) s
  have hFpp_ne : ∀ z ∈ ball z₀ r₁, deriv (deriv F) (ω z) ≠ 0 := by
    intro z hz
    obtain ⟨hz_r, hdWz, hωz⟩ := hr₁_sub hz
    have hF_c2 : ContDiffAt ℝ 2 F (ω z) :=
      (hF.contDiffAt (hU.mem_nhds (hWU z hz_r))).of_le (by decide)
    have hlap_eq := hlap z hz_r
    rw [laplacian_comp_re_of_differentiable hW hF_c2] at hlap_eq
    intro h0
    rw [h0, zero_mul] at hlap_eq
    have hne_rhs : -(Real.cosh z.re)⁻¹ ^ 2 * ω z ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos _).ne'))) hωz
    exact hne_rhs hlap_eq.symm
  have hΦ_ball₁ : ∀ z ∈ ball z₀ r₁, Φ (ω z) = ‖deriv W z‖ ^ 2 * Real.cosh z.re ^ 2 := by
    intro z hz
    obtain ⟨hz_r, _, _⟩ := hr₁_sub hz
    have hF_c2 : ContDiffAt ℝ 2 F (ω z) :=
      (hF.contDiffAt (hU.mem_nhds (hWU z hz_r))).of_le (by decide)
    have hlap_eq := hlap z hz_r
    rw [laplacian_comp_re_of_differentiable hW hF_c2] at hlap_eq
    have hne := hFpp_ne z hz
    have hc : Real.cosh z.re ≠ 0 := (Real.cosh_pos z.re).ne'
    dsimp [Φ]
    field_simp at hlap_eq ⊢
    linarith
  -- Step 2: Establish `C²` regularity and positivity of `Φ` on `ball s₀ δ₁`.
  let s₀ : ℝ := ω z₀
  have hz₀_r₁ : z₀ ∈ ball z₀ r₁ := mem_ball_self hr₁_pos
  have hs₀_U : s₀ ∈ U := hWU z₀ (mem_ball_self hr)
  have hFpp_s₀ : deriv (deriv F) s₀ ≠ 0 := hFpp_ne z₀ hz₀_r₁
  have hΦ_s₀_pos : 0 < Φ s₀ := by
    rw [hΦ_ball₁ z₀ hz₀_r₁]
    have hdn : 0 < ‖deriv W z₀‖ := norm_pos_iff.mpr hdW
    positivity
  have hΦ_c2_at : ∀ s ∈ U, deriv (deriv F) s ≠ 0 → ContDiffAt ℝ 2 Φ s := by
    intro s hsU hne
    exact contDiffAt_id.neg.div (hF₂_on.contDiffAt (hU.mem_nhds hsU)) hne
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :
      ∃ δ₁ > 0, ball s₀ δ₁ ⊆ U ∩ {s | deriv (deriv F) s ≠ 0 ∧ 0 < Φ s} := by
    have hFpp_cont : ContinuousAt (deriv (deriv F)) s₀ :=
      (hF₂_on.contDiffAt (hU.mem_nhds hs₀_U)).continuousAt
    have hΦ_cont : ContinuousAt Φ s₀ := (hΦ_c2_at s₀ hs₀_U hFpp_s₀).continuousAt
    have hmem : U ∩ {s | deriv (deriv F) s ≠ 0 ∧ 0 < Φ s} ∈ 𝓝 s₀ :=
      Filter.inter_mem (hU.mem_nhds hs₀_U)
        (Filter.inter_mem (hFpp_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hFpp_s₀))
          (hΦ_cont.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds
            hΦ_s₀_pos)))
    exact Metric.mem_nhds_iff.mp hmem
  -- Step 3: Shrink `ball z₀ r₁` to `ball z₀ r₂` mapping into `ball s₀ δ₁` and deduce the ODE.
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :
      ∃ r₂ > 0, ball z₀ r₂ ⊆ ball z₀ r₁ ∩ ω ⁻¹' ball s₀ δ₁ := by
    have hmem : ball z₀ r₁ ∩ ω ⁻¹' ball s₀ δ₁ ∈ 𝓝 z₀ :=
      Filter.inter_mem (isOpen_ball.mem_nhds hz₀_r₁)
        (hω_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ₁_pos)))
    exact Metric.mem_nhds_iff.mp hmem
  have hΦ_ode_on_r₂ : ∀ z ∈ ball z₀ r₂,
      deriv (fun t ↦ deriv Φ t / Φ t) (ω z) * Φ (ω z) = 2 := by
    intro z hz
    obtain ⟨hz_r₁, hz_δ₁⟩ := hr₂_sub hz
    obtain ⟨_, hdWz, _⟩ := hr₁_sub hz_r₁
    have hlogΦ_c2 : ContDiffAt ℝ 2 (Real.log ∘ Φ) (ω z) := by
      obtain ⟨hsU, hne, hpos⟩ := hδ₁_sub hz_δ₁
      exact (Real.contDiffAt_log.2 hpos.ne').comp (ω z) (hΦ_c2_at (ω z) hsU hne)
    have h_ev : (fun w ↦ Real.log (Φ (ω w)) + -2 * Real.log (Real.cosh w.re)) =ᶠ[𝓝 z]
        ((2 : ℝ) • fun w ↦ Real.log ‖deriv W w‖) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      obtain ⟨hw_r₁, _⟩ := hr₂_sub hw
      obtain ⟨_, hdWw, _⟩ := hr₁_sub hw_r₁
      have hdn : 0 < ‖deriv W w‖ := norm_pos_iff.mpr hdWw
      have hc : 0 < Real.cosh w.re := Real.cosh_pos w.re
      rw [hΦ_ball₁ w hw_r₁, Real.log_mul (sq_pos_of_pos hdn).ne' (sq_pos_of_pos hc).ne',
        Real.log_pow, Real.log_pow]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hharm : HarmonicAt ((2 : ℝ) • fun w ↦ Real.log ‖deriv W w‖) z := by
      have hana : AnalyticAt ℂ (deriv W) z :=
        (DifferentiableOn.analyticOnNhd hdW_entire.differentiableOn isOpen_univ) z (mem_univ z)
      exact (hana.harmonicAt_log_norm hdWz).const_smul
    have hlap_zero :
        Δ (fun w ↦ Real.log (Φ (ω w)) + -2 * Real.log (Real.cosh w.re)) z = 0 := by
      have hcongr := (laplacian_congr_nhds h_ev).trans hharm.2
      exact hcongr.self_of_nhds
    have hterm₁_c2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (Φ (ω w))) z := by
      have hW_c2 : ContDiffAt ℝ 2 W z :=
        ((DifferentiableOn.analyticOnNhd hW.differentiableOn isOpen_univ) z
          (mem_univ z)).contDiffAt.restrict_scalars ℝ
      exact hlogΦ_c2.comp z (reCLM.contDiff.contDiffAt.comp z hW_c2)
    have hlog_cosh_c2 : ContDiffAt ℝ 2 (fun t ↦ -2 * Real.log (Real.cosh t)) z.re := by
      have hlc : ContDiffAt ℝ 2 (fun t ↦ Real.log (Real.cosh t)) z.re :=
        (Real.contDiffAt_log.2 (Real.cosh_pos z.re).ne').comp z.re
          Real.contDiff_cosh.contDiffAt
      exact contDiffAt_const.mul hlc
    have hterm₂_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ -2 * Real.log (Real.cosh w.re)) z :=
      hlog_cosh_c2.comp z reCLM.contDiff.contDiffAt
    have hlap_add : Δ (fun w ↦ Real.log (Φ (ω w)) + -2 * Real.log (Real.cosh w.re)) z =
        Δ (fun w ↦ Real.log (Φ (ω w))) z +
          Δ (fun w : ℂ ↦ -2 * Real.log (Real.cosh w.re)) z := by
      exact hterm₁_c2.laplacian_add hterm₂_c2
    rw [hlap_add] at hlap_zero
    change Δ (fun w ↦ (Real.log ∘ Φ) (W w).re) z +
      Δ (fun w : ℂ ↦ -2 * Real.log (Real.cosh (id w).re)) z = 0 at hlap_zero
    rw [laplacian_comp_re_of_differentiable (g := Real.log ∘ Φ) hW hlogΦ_c2,
      laplacian_comp_re_of_differentiable (H := id) (g := fun t ↦ -2 * Real.log (Real.cosh t))
        differentiable_id hlog_cosh_c2,
      deriv_id, norm_one, one_pow, mul_one, deriv_two_neg_two_log_cosh] at hlap_zero
    have hderiv_logΦ : deriv (deriv (Real.log ∘ Φ)) (ω z) =
        deriv (fun t ↦ deriv Φ t / Φ t) (ω z) := by
      have heq_nhds : deriv (Real.log ∘ Φ) =ᶠ[𝓝 (ω z)] fun t ↦ deriv Φ t / Φ t := by
        filter_upwards [isOpen_ball.mem_nhds hz_δ₁] with t ht
        obtain ⟨htU, htne, htpos⟩ := hδ₁_sub ht
        have hdΦ : HasDerivAt Φ (deriv Φ t) t :=
          ((hΦ_c2_at t htU htne).differentiableAt two_ne_zero).hasDerivAt
        exact (hdΦ.log htpos.ne').deriv
      exact heq_nhds.deriv_eq
    rw [hderiv_logΦ] at hlap_zero
    have hc : Real.cosh z.re ≠ 0 := (Real.cosh_pos z.re).ne'
    dsimp only [id_eq] at hlap_zero
    rw [hΦ_ball₁ z hz_r₁]
    field_simp at hlap_zero ⊢
    linear_combination hlap_zero
  -- Step 4: Cover an open interval `ball s₀ δ` in the image `ω '' ball z₀ r₂` via IVT.
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * starRingEnd ℂ (deriv W z₀)
  let c : ℝ := ‖deriv W z₀‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hdW)
  have hγ_deriv : HasDerivAt (ω ∘ γ) c 0 := by
    have hγ_c : HasDerivAt γ (1 * starRingEnd ℂ (deriv W z₀)) (0 : ℝ) :=
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const
        (starRingEnd ℂ (deriv W z₀))).const_add z₀
    have hWγ : HasDerivAt (W ∘ γ) (deriv W z₀ * (1 * starRingEnd ℂ (deriv W z₀))) (0 : ℝ) := by
      have h₀ : γ 0 = z₀ := by simp [γ]
      have hdW₀ : HasDerivAt W (deriv W z₀) (γ 0) := by rw [h₀]; exact (hW z₀).hasDerivAt
      exact hdW₀.comp (0 : ℝ) hγ_c
    have hre : HasDerivAt (ω ∘ γ) (deriv W z₀ * (1 * starRingEnd ℂ (deriv W z₀))).re 0 := by
      have hf : HasDerivAt (⇑reCLM ∘ W ∘ γ)
          ((reCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ
            (deriv W z₀ * (1 * starRingEnd ℂ (deriv W z₀))))) 1) 0 :=
        (reCLM.hasFDerivAt.comp (0 : ℝ) hWγ.hasFDerivAt).hasDerivAt
      refine hf.congr_deriv ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      exact reCLM_apply _
    convert hre using 1
    dsimp only [c]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  let τ : ℝ := r₂ / (2 * ‖deriv W z₀‖)
  have hτ_pos : 0 < τ := by
    have hdn : 0 < ‖deriv W z₀‖ := norm_pos_iff.mpr hdW
    positivity
  have hγ_ball : ∀ t : ℝ, |t| ≤ τ → γ t ∈ ball z₀ r₂ := by
    intro t ht
    have hdn : 0 < ‖deriv W z₀‖ := norm_pos_iff.mpr hdW
    rw [mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj]
    calc
      |t| * ‖deriv W z₀‖ ≤ τ * ‖deriv W z₀‖ := by gcongr
      _ = r₂ / 2 := by dsimp [τ]; field_simp
      _ < r₂ := by linarith
  obtain ⟨t₁, ht₁_pos, ht₁_le, ht₁_lt, ht₁_gt⟩ :
      ∃ t₁ > 0, t₁ ≤ τ ∧ ω (γ (-t₁)) < s₀ ∧ s₀ < ω (γ t₁) := by
    have h_tendsto := (hasDerivAt_iff_tendsto_slope_zero.mp hγ_deriv)
    have h_ev : {t : ℝ | t⁻¹ • (ω (γ (0 + t)) - ω (γ 0)) ∈ Ioi (c / 2)} ∈ 𝓝[≠] (0 : ℝ) :=
      h_tendsto (Ioi_mem_nhds (by linarith))
    rw [Metric.mem_nhdsWithin_iff] at h_ev
    obtain ⟨ε, hε_pos, hε_sub⟩ := h_ev
    let t₁ : ℝ := min (ε / 2) τ
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) hτ_pos
    have hγ0 : ω (γ 0) = s₀ := by simp [γ, s₀]
    have hpos_slope : c / 2 < t₁⁻¹ * (ω (γ t₁) - s₀) := by
      have hm : t₁ ∈ ball (0 : ℝ) ε ∩ {(0 : ℝ)}ᶜ := by
        refine ⟨?_, ht₁_pos.ne'⟩
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      simpa [hγ0, smul_eq_mul] using hε_sub hm
    have hneg_slope : c / 2 < (-t₁)⁻¹ * (ω (γ (-t₁)) - s₀) := by
      have hm : -t₁ ∈ ball (0 : ℝ) ε ∩ {(0 : ℝ)}ᶜ := by
        refine ⟨?_, neg_ne_zero.mpr ht₁_pos.ne'⟩
        rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      simpa [hγ0, smul_eq_mul] using hε_sub hm
    have hgt : s₀ < ω (γ t₁) := by
      have hmul : 0 < t₁ * (t₁⁻¹ * (ω (γ t₁) - s₀)) :=
        mul_pos ht₁_pos (by linarith)
      rw [← mul_assoc, mul_inv_cancel₀ ht₁_pos.ne', one_mul] at hmul
      linarith
    have hlt : ω (γ (-t₁)) < s₀ := by
      have hmul : (-t₁) * ((-t₁)⁻¹ * (ω (γ (-t₁)) - s₀)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr ht₁_pos.ne'), one_mul] at hmul
      linarith
    exact ⟨t₁, ht₁_pos, min_le_right _ _, hlt, hgt⟩
  let δ : ℝ := min δ₁ (min (s₀ - ω (γ (-t₁))) (ω (γ t₁) - s₀))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (by linarith) (by linarith))
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hΦ_ode_ball : ∀ s ∈ ball s₀ δ, deriv (fun t ↦ deriv Φ t / Φ t) s * Φ s = 2 := by
    intro s hs
    rw [Real.ball_eq_Ioo] at hs
    have hs_Icc : s ∈ Icc (ω (γ (-t₁))) (ω (γ t₁)) := by
      have h₁ : δ ≤ s₀ - ω (γ (-t₁)) := (min_le_right _ _).trans (min_le_left _ _)
      have h₂ : δ ≤ ω (γ t₁) - s₀ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hγ_cont : ContinuousOn (ω ∘ γ) (Icc (-t₁) t₁) := by
      have hcγ : Continuous γ := by dsimp [γ]; fun_prop
      exact (hω_cont.comp hcγ).continuousOn
    obtain ⟨t, ht_Icc, hts⟩ := intermediate_value_Icc (by linarith : -t₁ ≤ t₁) hγ_cont hs_Icc
    have ht_abs : |t| ≤ τ := (abs_le.mpr ht_Icc).trans ht₁_le
    rw [← hts]
    exact hΦ_ode_on_r₂ (γ t) (hγ_ball t ht_abs)
  -- Step 5: Solve the ODE on `ball s₀ δ` and lift to global conformal rigidity on `ℂ`.
  obtain ⟨β, hβ_pos, ω₀, hΦ_cosh⟩ := exists_cosh_sq_of_log_deriv_ode hδ_pos
    (fun s hs ↦ by
      obtain ⟨hsU, hne, _⟩ := hδ₁_sub (ball_subset_ball hδ_le_δ₁ hs)
      exact hΦ_c2_at s hsU hne)
    (fun s hs ↦ (hδ₁_sub (ball_subset_ball hδ_le_δ₁ hs)).2.2)
    hΦ_ode_ball
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ :
      ∃ r₃ > 0, ball z₀ r₃ ⊆ ball z₀ r₁ ∩ ω ⁻¹' ball s₀ δ := by
    have hmem : ball z₀ r₁ ∩ ω ⁻¹' ball s₀ δ ∈ 𝓝 z₀ :=
      Filter.inter_mem (isOpen_ball.mem_nhds hz₀_r₁)
        (hω_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
    exact Metric.mem_nhds_iff.mp hmem
  let ζ : ℂ → ℂ := fun z ↦ (β : ℂ) * (W z - (ω₀ : ℂ))
  have hζ_diff : Differentiable ℂ ζ := (hW.sub_const (ω₀ : ℂ)).const_mul (β : ℂ)
  have hζ_ball : ∀ z ∈ ball z₀ r₃,
      ‖deriv ζ z‖ ^ 2 * Real.cosh z.re ^ 2 = Real.cosh (ζ z).re ^ 2 := by
    intro z hz
    obtain ⟨hz_r₁, hz_δ⟩ := hr₃_sub hz
    have hdζ : deriv ζ z = (β : ℂ) * deriv W z := by
      have hd : HasDerivAt ζ ((β : ℂ) * deriv W z) z :=
        ((hW z).hasDerivAt.sub_const (ω₀ : ℂ)).const_mul (β : ℂ)
      exact hd.deriv
    have hre_ζ : (ζ z).re = β * (ω z - ω₀) := by
      dsimp [ζ, ω]
      simp [Complex.mul_re]
    rw [hdζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le, mul_pow, mul_assoc,
      ← hΦ_ball₁ z hz_r₁, hΦ_cosh (ω z) hz_δ, hre_ζ]
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    field_simp
  have hζ_univ := norm_deriv_sq_mul_cosh_sq_eq_on_univ_of_ball hζ_diff hr₃_pos hζ_ball
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  rcases re_eq_or_neg_of_norm_deriv_sq_mul_cosh_sq_eq hζ_diff hζ_univ with hpos | hneg
  · refine ⟨β⁻¹, ω₀, inv_ne_zero hβ_ne, fun z ↦ ?_⟩
    have hz := hpos z
    have hre_ζ : (ζ z).re = β * ((W z).re - ω₀) := by
      dsimp [ζ]
      simp [Complex.mul_re]
    rw [hre_ζ] at hz
    field_simp at hz ⊢
    linarith
  · refine ⟨-β⁻¹, ω₀, neg_ne_zero.mpr (inv_ne_zero hβ_ne), fun z ↦ ?_⟩
    have hz := hneg z
    have hre_ζ : (ζ z).re = β * ((W z).re - ω₀) := by
      dsimp [ζ]
      simp [Complex.mul_re]
    rw [hre_ζ] at hz
    field_simp at hz ⊢
    linarith

end Papers.arxiv_2505_03430
