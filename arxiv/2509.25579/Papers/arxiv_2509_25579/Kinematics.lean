module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Velimir Todorovski, Kwang
   Hak Kim, Alessandro Astolfi, "Integrator Forwading Design for Unicycles with Constant and
   Actuated Velocity in Polar Coordinates", arXiv:2509.25579,
   https://arxiv.org/abs/2509.25579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section 2 (Part 1): Unicycle Kinematics, Polar Coordinates, and State Spaces

This module formalizes the kinematic models, polar coordinate transformation, modular feedback
reduction, state spaces, metrics, and metric-continuity equivalences from Section 2 ("Modular
Feedback Design for the Unicycle") of Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, and
Alessandro Astolfi, *Integrator Forwading Design for Unicycles with Constant and Actuated Velocity
in Polar Coordinates*, `arXiv:2509.25579`, in Lean with standard axioms.

## Main declarations

- **Cartesian and polar vector fields & modular feedback**:
  `Papers.arxiv_2509_25579.unicycleCartesianField`,
  `Papers.arxiv_2509_25579.unicyclePolarField`,
  `Papers.arxiv_2509_25579.unicyclePolarClosedLoopField`,
  `Papers.arxiv_2509_25579.forwardVelLaw`,
  `Papers.arxiv_2509_25579.steeringCancelLaw`,
  `Papers.arxiv_2509_25579.reducedModularField`,
  `Papers.arxiv_2509_25579.unicyclePolarClosedLoopField_modular_eq`.
- **Polar coordinate transformation and ODE equivalence**:
  `Papers.arxiv_2509_25579.atan2`,
  `Papers.arxiv_2509_25579.cartesianToPolar`,
  `Papers.arxiv_2509_25579.polarToCartesian`,
  `Papers.arxiv_2509_25579.polarToCartesian_cartesianToPolar`,
  `Papers.arxiv_2509_25579.polarToCartesian_fst_pos`,
  `Papers.arxiv_2509_25579.abs_add_abs_add_abs_polarToCartesian_le`,
  `Papers.arxiv_2509_25579.metricS_cartesianToPolar_le`,
  `Papers.arxiv_2509_25579.hasDerivWithinAt_polarToCartesian`,
  `Papers.arxiv_2509_25579.hasDerivAt_polarToCartesian`.
- **Polar state spaces, state-space metrics, and subspace continuity**:
  `Papers.arxiv_2509_25579.stateSpaceS`,
  `Papers.arxiv_2509_25579.sigmaSpace`,
  `Papers.arxiv_2509_25579.stateSpaceS1`,
  `Papers.arxiv_2509_25579.sigmaSpace1`,
  `Papers.arxiv_2509_25579.stateSpaceSHalf`,
  `Papers.arxiv_2509_25579.metricS`,
  `Papers.arxiv_2509_25579.metricS1`,
  `Papers.arxiv_2509_25579.distS`,
  `Papers.arxiv_2509_25579.distS1`,
  `Papers.arxiv_2509_25579.continuousOn_iff_metric_distS`,
  `Papers.arxiv_2509_25579.continuousOn_iff_metric_distS1`.
- **Benchmark coordinate evaluations**:
  `Papers.arxiv_2509_25579.cartesianToPolar_one_one_pi_div_four`,
  `Papers.arxiv_2509_25579.cartesianToPolar_neg_two_zero_zero`,
  `Papers.arxiv_2509_25579.cartesianToPolar_two_zero_pi_mem_stateSpaceSHalf`.

## Source correspondence

All references below refer to `root.tex` (`arXiv:2509.25579`):
- Equation `\eqref{eq:unicycle_cartesian}`: `unicycleCartesianField`.
- Equations `\eqref{eq:unicycle_polar_closed_loop-Gv-1}` (`\eqref{eq:unicycle_polar_rhodot}`–
  `\eqref{eq:unicycle_polar_gammadot}`): `unicyclePolarField`.
- Figure 1 (`Figures/unicycle_ver2.pdf`) and lines 199–200: `atan2`, `cartesianToPolar`,
  `polarToCartesian`, `polarToCartesian_cartesianToPolar`, `hasDerivWithinAt_polarToCartesian`,
  `hasDerivAt_polarToCartesian`.
- Section 2.1, equations `\eqref{eq-basic-v-control}`,
  `\eqref{eq:unicycle_polar_closed_loop-Gv-2}`, `\eqref{eq:unicycle_polar_closed_loop-Gv-3}`,
  `\eqref{eq-omega-general}`, `\eqref{eq:unicycle_polar_closed_loop-Gv-3-pass}`:
  `forwardVelLaw`, `steeringCancelLaw`, `reducedModularField`,
  `unicyclePolarClosedLoopField_modular_eq`.
- Section 2.2, equations `\eqref{eq:ss_S}`, `\eqref{eq:ss_S1}` and associated metrics:
  `stateSpaceS`, `sigmaSpace`, `stateSpaceS1`, `sigmaSpace1`, `stateSpaceSHalf`,
  `metricS`, `metricS1`, `distS`, `distS1`, `continuousOn_iff_metric_distS`,
  `continuousOn_iff_metric_distS1`.
- Corollary 1 coordinate norm bounds (line 480):
  `abs_add_abs_add_abs_polarToCartesian_le`, `metricS_cartesianToPolar_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_25579

/-! ## 1. Cartesian and Polar Unicycle Kinematics and Modular Feedback -/

section KinematicsFields

/-- Cartesian unicycle kinematics `(x, y, θ) ↦ (v cos θ, v sin θ, ω)`. -/
noncomputable def unicycleCartesianField (v ω : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v * Real.cos p.2.2, v * Real.sin p.2.2, ω)

/-- Defining equality for `unicycleCartesianField`. -/
theorem unicycleCartesianField_def (v ω : ℝ) (p : ℝ × ℝ × ℝ) :
    unicycleCartesianField v ω p = (v * Real.cos p.2.2, v * Real.sin p.2.2, ω) := rfl

@[simp, grind =]
theorem unicycleCartesianField_apply (v ω : ℝ) (p : ℝ × ℝ × ℝ) :
    unicycleCartesianField v ω p = (v * Real.cos p.2.2, v * Real.sin p.2.2, ω) := rfl

/-- Polar unicycle kinematics `(ρ, δ, γ) ↦ (-v cos γ, v sin γ / ρ, v sin γ / ρ - ω)`. -/
noncomputable def unicyclePolarField (v ω : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v * Real.cos p.2.2, v * (Real.sin p.2.2 / p.1), v * (Real.sin p.2.2 / p.1) - ω)

/-- Defining equality for `unicyclePolarField`. -/
theorem unicyclePolarField_def (v ω : ℝ) (p : ℝ × ℝ × ℝ) :
    unicyclePolarField v ω p =
      (-v * Real.cos p.2.2, v * (Real.sin p.2.2 / p.1), v * (Real.sin p.2.2 / p.1) - ω) := rfl

@[simp, grind =]
theorem unicyclePolarField_apply (v ω : ℝ) (p : ℝ × ℝ × ℝ) :
    unicyclePolarField v ω p =
      (-v * Real.cos p.2.2, v * (Real.sin p.2.2 / p.1), v * (Real.sin p.2.2 / p.1) - ω) := rfl

/-- Closed-loop polar unicycle vector field under state feedback laws `(vLaw, ωLaw)`. -/
noncomputable def unicyclePolarClosedLoopField (vLaw ωLaw : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  unicyclePolarField (vLaw p) (ωLaw p) p

/-- Defining equality for `unicyclePolarClosedLoopField`. -/
theorem unicyclePolarClosedLoopField_def (vLaw ωLaw : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    unicyclePolarClosedLoopField vLaw ωLaw p = unicyclePolarField (vLaw p) (ωLaw p) p := rfl

@[simp, grind =]
theorem unicyclePolarClosedLoopField_apply (vLaw ωLaw : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    unicyclePolarClosedLoopField vLaw ωLaw p = unicyclePolarField (vLaw p) (ωLaw p) p := rfl

/-- Modular forward velocity feedback law `(ρ, δ, γ) ↦ k₁ ρ cos γ`. -/
noncomputable def forwardVelLaw (k₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k₁ * p.1 * Real.cos p.2.2

/-- Defining equality for `forwardVelLaw`. -/
theorem forwardVelLaw_def (k₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    forwardVelLaw k₁ p = k₁ * p.1 * Real.cos p.2.2 := rfl

@[simp, grind =]
theorem forwardVelLaw_apply (k₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    forwardVelLaw k₁ p = k₁ * p.1 * Real.cos p.2.2 := rfl

/-- Modular steering cancellation feedback law `(ρ, δ, γ) ↦ (k₁ / 2) sin (2 γ) + ωTilde p`. -/
noncomputable def steeringCancelLaw (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (k₁ / 2) * Real.sin (2 * p.2.2) + ωTilde p

/-- Defining equality for `steeringCancelLaw`. -/
theorem steeringCancelLaw_def (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    steeringCancelLaw k₁ ωTilde p = (k₁ / 2) * Real.sin (2 * p.2.2) + ωTilde p := rfl

@[simp, grind =]
theorem steeringCancelLaw_apply (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    steeringCancelLaw k₁ ωTilde p = (k₁ / 2) * Real.sin (2 * p.2.2) + ωTilde p := rfl

/-- Reduced modular strict-feedforward vector field
`(ρ, δ, γ) ↦ (-k₁ ρ cos² γ, (k₁ / 2) sin (2 γ), -ωTilde p)`. -/
noncomputable def reducedModularField (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-k₁ * p.1 * (Real.cos p.2.2) ^ 2, (k₁ / 2) * Real.sin (2 * p.2.2), -ωTilde p)

/-- Defining equality for `reducedModularField`. -/
theorem reducedModularField_def (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    reducedModularField k₁ ωTilde p =
      (-k₁ * p.1 * (Real.cos p.2.2) ^ 2, (k₁ / 2) * Real.sin (2 * p.2.2), -ωTilde p) := rfl

@[simp, grind =]
theorem reducedModularField_apply (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    reducedModularField k₁ ωTilde p =
      (-k₁ * p.1 * (Real.cos p.2.2) ^ 2, (k₁ / 2) * Real.sin (2 * p.2.2), -ωTilde p) := rfl

/-- On `{p | p.1 ≠ 0}`, substituting `forwardVelLaw k₁` and `steeringCancelLaw k₁ ωTilde` into
`unicyclePolarClosedLoopField` yields `reducedModularField k₁ ωTilde`. -/
theorem unicyclePolarClosedLoopField_modular_eq (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p.1 ≠ 0) :
    unicyclePolarClosedLoopField (forwardVelLaw k₁) (steeringCancelLaw k₁ ωTilde) p =
      reducedModularField k₁ ωTilde p := by
  simp only [unicyclePolarClosedLoopField_apply, unicyclePolarField_apply, forwardVelLaw_apply,
    steeringCancelLaw_apply, reducedModularField_apply, Real.sin_two_mul]
  ext <;> field_simp
  ring

/-- Setwise `EqOn` form of `unicyclePolarClosedLoopField_modular_eq` on any subset where
`p.1 ≠ 0`. -/
theorem unicyclePolarClosedLoopField_modular_eqOn (k₁ : ℝ) (ωTilde : (ℝ × ℝ × ℝ) → ℝ)
    {Q : Set (ℝ × ℝ × ℝ)} (hQ : ∀ p ∈ Q, p.1 ≠ 0) :
    EqOn (unicyclePolarClosedLoopField (forwardVelLaw k₁) (steeringCancelLaw k₁ ωTilde))
      (reducedModularField k₁ ωTilde) Q :=
  fun p hp ↦ unicyclePolarClosedLoopField_modular_eq k₁ ωTilde (hQ p hp)

end KinematicsFields

/-! ## 2. Polar Coordinate Transformation and ODE Equivalence -/

section PolarTransform

/-- Two-argument arctangent `atan2 y x` defined via `Complex.arg (x + y * I)`. -/
noncomputable def atan2 (y x : ℝ) : ℝ :=
  Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Defining equality for `atan2`. -/
theorem atan2_def (y x : ℝ) :
    atan2 y x = Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) := rfl

@[simp, grind =]
theorem atan2_apply (y x : ℝ) :
    atan2 y x = Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) := rfl

/-- Polar coordinate transformation `(x, y, θ) ↦ (√(x² + y²), atan2 y x + π, atan2 y x + π - θ)`. -/
noncomputable def cartesianToPolar (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), atan2 p.2.1 p.1 + Real.pi,
    atan2 p.2.1 p.1 + Real.pi - p.2.2)

/-- Defining equality for `cartesianToPolar`. -/
theorem cartesianToPolar_def (p : ℝ × ℝ × ℝ) :
    cartesianToPolar p = (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), atan2 p.2.1 p.1 + Real.pi,
      atan2 p.2.1 p.1 + Real.pi - p.2.2) := rfl

@[simp, grind =]
theorem cartesianToPolar_apply (p : ℝ × ℝ × ℝ) :
    cartesianToPolar p = (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), atan2 p.2.1 p.1 + Real.pi,
      atan2 p.2.1 p.1 + Real.pi - p.2.2) := rfl

/-- Inverse polar-to-Cartesian coordinate map `(ρ, δ, γ) ↦ (-ρ cos δ, -ρ sin δ, δ - γ)`. -/
noncomputable def polarToCartesian (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.1 * Real.cos p.2.1, -p.1 * Real.sin p.2.1, p.2.1 - p.2.2)

/-- Defining equality for `polarToCartesian`. -/
theorem polarToCartesian_def (p : ℝ × ℝ × ℝ) :
    polarToCartesian p = (-p.1 * Real.cos p.2.1, -p.1 * Real.sin p.2.1, p.2.1 - p.2.2) := rfl

@[simp, grind =]
theorem polarToCartesian_apply (p : ℝ × ℝ × ℝ) :
    polarToCartesian p = (-p.1 * Real.cos p.2.1, -p.1 * Real.sin p.2.1, p.2.1 - p.2.2) := rfl

private lemma norm_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]

/-- Global left-inverse identity `polarToCartesian (cartesianToPolar (x, y, θ)) = (x, y, θ)`
for all `(x, y, θ) ∈ ℝ × ℝ × ℝ`, including the origin and the negative `x`-axis branch cut. -/
theorem polarToCartesian_cartesianToPolar (x y θ : ℝ) :
    polarToCartesian (cartesianToPolar (x, y, θ)) = (x, y, θ) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hnorm : Real.sqrt (x ^ 2 + y ^ 2) = ‖z‖ := (norm_ofReal_add_ofReal_mul_I x y).symm
  have hre : z.re = x := by simp [z]
  have him : z.im = y := by simp [z]
  simp only [polarToCartesian_apply, cartesianToPolar_apply, atan2_apply,
    Real.cos_add_pi, Real.sin_add_pi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change -Real.sqrt (x ^ 2 + y ^ 2) * (-Real.cos (Complex.arg z)) = x
    rw [hnorm, neg_mul_neg, Complex.norm_mul_cos_arg, hre]
  · change -Real.sqrt (x ^ 2 + y ^ 2) * (-Real.sin (Complex.arg z)) = y
    rw [hnorm, neg_mul_neg, Complex.norm_mul_sin_arg, him]
  · ring

/-- Pointwise form of `polarToCartesian_cartesianToPolar` for any `p : ℝ × ℝ × ℝ`. -/
theorem polarToCartesian_cartesianToPolar_pt (p : ℝ × ℝ × ℝ) :
    polarToCartesian (cartesianToPolar p) = p := by
  rcases p with ⟨x, y, θ⟩
  exact polarToCartesian_cartesianToPolar x y θ

/-- The planar squared radius of `polarToCartesian p` equals `p.1 ^ 2`. -/
theorem polarToCartesian_sq_add_sq (p : ℝ × ℝ × ℝ) :
    (polarToCartesian p).1 ^ 2 + (polarToCartesian p).2.1 ^ 2 = p.1 ^ 2 := by
  simp only [polarToCartesian_apply]
  calc (-p.1 * Real.cos p.2.1) ^ 2 + (-p.1 * Real.sin p.2.1) ^ 2
      = p.1 ^ 2 * (Real.cos p.2.1 ^ 2 + Real.sin p.2.1 ^ 2) := by ring
    _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = p.1 ^ 2 := mul_one _

/-- When `0 < p.1`, the planar position `(x, y)` of `polarToCartesian p` satisfies
`0 < x ^ 2 + y ^ 2`. -/
theorem polarToCartesian_fst_pos {p : ℝ × ℝ × ℝ} (hp : 0 < p.1) :
    0 < (polarToCartesian p).1 ^ 2 + (polarToCartesian p).2.1 ^ 2 := by
  rw [polarToCartesian_sq_add_sq]
  exact sq_pos_of_pos hp

/-- When `0 < x ^ 2 + y ^ 2`, the radial coordinate `(cartesianToPolar (x, y, θ)).1` is positive. -/
theorem cartesianToPolar_fst_pos {x y θ : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    0 < (cartesianToPolar (x, y, θ)).1 := by
  simpa only [cartesianToPolar_apply] using Real.sqrt_pos.mpr hxy

private lemma hasDerivWithinAt_polarToCartesian_general {p : ℝ → ℝ × ℝ × ℝ} {dρ dδ dγ : ℝ}
    {I : Set ℝ} {t : ℝ} (hp : HasDerivWithinAt p (dρ, dδ, dγ) I t) :
    HasDerivWithinAt (polarToCartesian ∘ p)
      (-dρ * Real.cos (p t).2.1 + (p t).1 * Real.sin (p t).2.1 * dδ,
        -dρ * Real.sin (p t).2.1 - (p t).1 * Real.cos (p t).2.1 * dδ,
        dδ - dγ) I t := by
  have hρ : HasDerivWithinAt (fun s ↦ (p s).1) dρ I t := hp.fst
  have hδ : HasDerivWithinAt (fun s ↦ (p s).2.1) dδ I t := hp.snd.fst
  have hγ : HasDerivWithinAt (fun s ↦ (p s).2.2) dγ I t := hp.snd.snd
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (p s).2.1) (-Real.sin (p t).2.1 * dδ) I t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (p t).2.1).comp_hasDerivWithinAt t hδ
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (p s).2.1) (Real.cos (p t).2.1 * dδ) I t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (p t).2.1).comp_hasDerivWithinAt t hδ
  have hneg_ρ : HasDerivWithinAt (fun s ↦ -(p s).1) (-dρ) I t := by
    convert (hasDerivWithinAt_const t I (-1 : ℝ)).mul hρ using 1
    · ext s; simp only [Pi.mul_apply]; ring
    · ring
  have hx : HasDerivWithinAt (fun s ↦ -(p s).1 * Real.cos (p s).2.1)
      (-dρ * Real.cos (p t).2.1 + (p t).1 * Real.sin (p t).2.1 * dδ) I t := by
    convert hneg_ρ.mul hcos using 1
    ring
  have hy : HasDerivWithinAt (fun s ↦ -(p s).1 * Real.sin (p s).2.1)
      (-dρ * Real.sin (p t).2.1 - (p t).1 * Real.cos (p t).2.1 * dδ) I t := by
    convert hneg_ρ.mul hsin using 1
    ring
  have hθ : HasDerivWithinAt (fun s ↦ (p s).2.1 - (p s).2.2) (dδ - dγ) I t := hδ.sub hγ
  exact hx.prodMk (hy.prodMk hθ)

/-- **Polar-to-Cartesian ODE equivalence (`HasDerivWithinAt`)**: if `p` differentiates along
`unicyclePolarField (v t) (ω t)` within `I` at `t` and `(p t).1 ≠ 0`, then `polarToCartesian ∘ p`
differentiates along `unicycleCartesianField (v t) (ω t)` within `I` at `t`. -/
theorem hasDerivWithinAt_polarToCartesian {p : ℝ → ℝ × ℝ × ℝ} {v ω : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p (unicyclePolarField (v t) (ω t) (p t)) I t)
    (hρ : (p t).1 ≠ 0) :
    HasDerivWithinAt (polarToCartesian ∘ p)
      (unicycleCartesianField (v t) (ω t) (polarToCartesian (p t))) I t := by
  have hgen := hasDerivWithinAt_polarToCartesian_general hp
  convert hgen using 1
  simp only [unicycleCartesianField_apply, polarToCartesian_apply,
    Real.cos_sub, Real.sin_sub]
  ext <;> field_simp
  ring

/-- **Polar-to-Cartesian ODE equivalence (`HasDerivAt`)**: if `p` has derivative
`unicyclePolarField (v t) (ω t) (p t)` at `t` and `(p t).1 ≠ 0`, then `polarToCartesian ∘ p`
has derivative `unicycleCartesianField (v t) (ω t) (polarToCartesian (p t))` at `t`. -/
theorem hasDerivAt_polarToCartesian {p : ℝ → ℝ × ℝ × ℝ} {v ω : ℝ → ℝ} {t : ℝ}
    (hp : HasDerivAt p (unicyclePolarField (v t) (ω t) (p t)) t)
    (hρ : (p t).1 ≠ 0) :
    HasDerivAt (polarToCartesian ∘ p)
      (unicycleCartesianField (v t) (ω t) (polarToCartesian (p t))) t := by
  rw [← hasDerivWithinAt_univ] at hp ⊢
  exact hasDerivWithinAt_polarToCartesian hp hρ

end PolarTransform

/-! ## 3. Polar State Spaces, State-Space Metrics, and Topological Equivalence -/

section StateSpacesAndMetrics

/-- Open polar state space `𝒮 := {(ρ, δ, γ) | ρ > 0}`. -/
def stateSpaceS : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1}

/-- Defining equality for `stateSpaceS`. -/
theorem stateSpaceS_def : stateSpaceS = {p : ℝ × ℝ × ℝ | 0 < p.1} := rfl

@[simp, grind =]
theorem mem_stateSpaceS_iff {p : ℝ × ℝ × ℝ} : p ∈ stateSpaceS ↔ 0 < p.1 := Iff.rfl

/-- Closed radial half-space `Σ := {(ρ, δ, γ) | ρ ≥ 0}` used in CLF definitions on `𝒮`. -/
def sigmaSpace : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1}

/-- Defining equality for `sigmaSpace`. -/
theorem sigmaSpace_def : sigmaSpace = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} := rfl

@[simp, grind =]
theorem mem_sigmaSpace_iff {p : ℝ × ℝ × ℝ} : p ∈ sigmaSpace ↔ 0 ≤ p.1 := Iff.rfl

/-- Restricted open polar state space `𝒮₁ := {(ρ, δ, γ) | ρ > 0 ∧ |γ| < π}`. -/
def stateSpaceS1 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ |p.2.2| < Real.pi}

/-- Defining equality for `stateSpaceS1`. -/
theorem stateSpaceS1_def : stateSpaceS1 = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ |p.2.2| < Real.pi} := rfl

@[simp, grind =]
theorem mem_stateSpaceS1_iff {p : ℝ × ℝ × ℝ} :
    p ∈ stateSpaceS1 ↔ 0 < p.1 ∧ |p.2.2| < Real.pi := Iff.rfl

/-- Half-closed domain `Σ₁ := {(ρ, δ, γ) | ρ ≥ 0 ∧ |γ| < π}` used in CLF definitions on `𝒮₁`. -/
def sigmaSpace1 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ |p.2.2| < Real.pi}

/-- Defining equality for `sigmaSpace1`. -/
theorem sigmaSpace1_def : sigmaSpace1 = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ |p.2.2| < Real.pi} := rfl

@[simp, grind =]
theorem mem_sigmaSpace1_iff {p : ℝ × ℝ × ℝ} :
    p ∈ sigmaSpace1 ↔ 0 ≤ p.1 ∧ |p.2.2| < Real.pi := Iff.rfl

/-- Open forward-cone polar state space `𝒮_{1/2} := {(ρ, δ, γ) | ρ > 0 ∧ |γ| < π / 2}`. -/
def stateSpaceSHalf : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ |p.2.2| < Real.pi / 2}

/-- Defining equality for `stateSpaceSHalf`. -/
theorem stateSpaceSHalf_def :
    stateSpaceSHalf = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ |p.2.2| < Real.pi / 2} := rfl

@[simp, grind =]
theorem mem_stateSpaceSHalf_iff {p : ℝ × ℝ × ℝ} :
    p ∈ stateSpaceSHalf ↔ 0 < p.1 ∧ |p.2.2| < Real.pi / 2 := Iff.rfl

/-- `stateSpaceSHalf ⊆ stateSpaceS1`. -/
theorem stateSpaceSHalf_subset_stateSpaceS1 : stateSpaceSHalf ⊆ stateSpaceS1 :=
  fun _ hp ↦ ⟨hp.1, hp.2.trans (half_lt_self Real.pi_pos)⟩

/-- `stateSpaceS1 ⊆ stateSpaceS`. -/
theorem stateSpaceS1_subset_stateSpaceS : stateSpaceS1 ⊆ stateSpaceS :=
  fun _ hp ↦ hp.1

/-- `stateSpaceS ⊆ sigmaSpace`. -/
theorem stateSpaceS_subset_sigmaSpace : stateSpaceS ⊆ sigmaSpace :=
  fun _ hp ↦ (mem_stateSpaceS_iff.mp hp).le

/-- `stateSpaceS1 ⊆ sigmaSpace1`. -/
theorem stateSpaceS1_subset_sigmaSpace1 : stateSpaceS1 ⊆ sigmaSpace1 :=
  fun _ hp ↦ ⟨hp.1.le, hp.2⟩

/-- `sigmaSpace1 ⊆ sigmaSpace`. -/
theorem sigmaSpace1_subset_sigmaSpace : sigmaSpace1 ⊆ sigmaSpace :=
  fun _ hp ↦ hp.1

/-- `stateSpaceS` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_stateSpaceS : IsOpen stateSpaceS :=
  isOpen_lt continuous_const continuous_fst

/-- `stateSpaceS1` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_stateSpaceS1 : IsOpen stateSpaceS1 :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)

/-- `stateSpaceSHalf` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_stateSpaceSHalf : IsOpen stateSpaceSHalf :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)

/-- State-space metric (origin-distance norm) on `𝒮` and `Σ`:
`|(ρ, δ, γ)|_𝒮 := ρ + |δ| + |γ|`. -/
def metricS (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 + |p.2.1| + |p.2.2|

/-- Defining equality for `metricS`. -/
theorem metricS_def (p : ℝ × ℝ × ℝ) : metricS p = p.1 + |p.2.1| + |p.2.2| := rfl

@[simp, grind =]
theorem metricS_apply (p : ℝ × ℝ × ℝ) : metricS p = p.1 + |p.2.1| + |p.2.2| := rfl

/-- State-space metric (origin-distance norm) on `𝒮₁` and `Σ₁`:
`|(ρ, δ, γ)|_{𝒮₁} := ρ + |δ| + 2 tan(|γ| / 2)`. -/
noncomputable def metricS1 (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 + |p.2.1| + 2 * Real.tan (|p.2.2| / 2)

/-- Defining equality for `metricS1`. -/
theorem metricS1_def (p : ℝ × ℝ × ℝ) :
    metricS1 p = p.1 + |p.2.1| + 2 * Real.tan (|p.2.2| / 2) := rfl

@[simp, grind =]
theorem metricS1_apply (p : ℝ × ℝ × ℝ) :
    metricS1 p = p.1 + |p.2.1| + 2 * Real.tan (|p.2.2| / 2) := rfl

/-- Point-to-point `ℓ¹` metric on `𝒮` and `Σ`:
`d_𝒮(p, q) := |p.ρ - q.ρ| + |p.δ - q.δ| + |p.γ - q.γ|`. -/
def distS (p q : ℝ × ℝ × ℝ) : ℝ :=
  |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|

/-- Defining equality for `distS`. -/
theorem distS_def (p q : ℝ × ℝ × ℝ) :
    distS p q = |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| := rfl

@[simp, grind =]
theorem distS_apply (p q : ℝ × ℝ × ℝ) :
    distS p q = |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| := rfl

/-- Point-to-point warped metric on `𝒮₁` and `Σ₁`:
`d_{𝒮₁}(p, q) := |p.ρ - q.ρ| + |p.δ - q.δ| + 2 |tan(p.γ / 2) - tan(q.γ / 2)|`. -/
noncomputable def distS1 (p q : ℝ × ℝ × ℝ) : ℝ :=
  |p.1 - q.1| + |p.2.1 - q.2.1| + 2 * |Real.tan (p.2.2 / 2) - Real.tan (q.2.2 / 2)|

/-- Defining equality for `distS1`. -/
theorem distS1_def (p q : ℝ × ℝ × ℝ) :
    distS1 p q =
      |p.1 - q.1| + |p.2.1 - q.2.1| + 2 * |Real.tan (p.2.2 / 2) - Real.tan (q.2.2 / 2)| := rfl

@[simp, grind =]
theorem distS1_apply (p q : ℝ × ℝ × ℝ) :
    distS1 p q =
      |p.1 - q.1| + |p.2.1 - q.2.1| + 2 * |Real.tan (p.2.2 / 2) - Real.tan (q.2.2 / 2)| := rfl

private lemma tan_nonneg_of_nonneg_of_lt_pi_div_two {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x < Real.pi / 2) : 0 ≤ Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxpi⟩
  exact div_nonneg hsin hcos.le

private lemma three_nonneg_sum_eq_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- `metricS` is nonnegative on `sigmaSpace`. -/
theorem metricS_nonneg {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace) : 0 ≤ metricS p := by
  have hρ : 0 ≤ p.1 := hp
  simp only [metricS_apply]
  positivity

/-- `metricS1` is nonnegative on `sigmaSpace1`. -/
theorem metricS1_nonneg {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) : 0 ≤ metricS1 p := by
  have hρ : 0 ≤ p.1 := hp.1
  have htan : 0 ≤ Real.tan (|p.2.2| / 2) :=
    tan_nonneg_of_nonneg_of_lt_pi_div_two (div_nonneg (abs_nonneg _) zero_le_two)
      (div_lt_div_of_pos_right hp.2 zero_lt_two)
  simp only [metricS1_apply]
  linarith [abs_nonneg p.2.1]

/-- On `sigmaSpace`, `metricS p = 0` if and only if `p = (0, 0, 0)`. -/
theorem metricS_eq_zero_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace) :
    metricS p = 0 ↔ p = (0, 0, 0) := by
  have hρ : 0 ≤ p.1 := hp
  constructor
  · intro hm
    simp only [metricS_apply] at hm
    obtain ⟨hp1, h2, h3⟩ := three_nonneg_sum_eq_zero hρ (abs_nonneg p.2.1) (abs_nonneg p.2.2) hm
    exact Prod.ext hp1 (Prod.ext (abs_eq_zero.mp h2) (abs_eq_zero.mp h3))
  · rintro rfl
    simp

/-- On `sigmaSpace1`, `metricS1 p = 0` if and only if `p = (0, 0, 0)`. -/
theorem metricS1_eq_zero_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    metricS1 p = 0 ↔ p = (0, 0, 0) := by
  have hρ : 0 ≤ p.1 := hp.1
  have hlt : |p.2.2| / 2 < Real.pi / 2 := div_lt_div_of_pos_right hp.2 zero_lt_two
  have htan : 0 ≤ Real.tan (|p.2.2| / 2) :=
    tan_nonneg_of_nonneg_of_lt_pi_div_two (div_nonneg (abs_nonneg _) zero_le_two) hlt
  constructor
  · intro hm
    simp only [metricS1_apply] at hm
    obtain ⟨hp1, h2, h3⟩ :=
      three_nonneg_sum_eq_zero hρ (abs_nonneg p.2.1) (mul_nonneg zero_le_two htan) hm
    have hp21 : p.2.1 = 0 := abs_eq_zero.mp h2
    have htan0 : Real.tan (|p.2.2| / 2) = 0 := (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have hcos_pos : 0 < Real.cos (|p.2.2| / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg p.2.2], hlt⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan0
    have hsin0 : Real.sin (|p.2.2| / 2) = 0 := htan0.resolve_right hcos_pos.ne'
    have habs_div : |p.2.2| / 2 = 0 := by
      have h1 : |p.2.2| / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, abs_nonneg p.2.2], hlt.le⟩
      have h2 : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact Real.strictMonoOn_sin.injOn h1 h2 (hsin0.trans Real.sin_zero.symm)
    have hp22 : p.2.2 = 0 := abs_eq_zero.mp (by linarith)
    exact Prod.ext hp1 (Prod.ext hp21 hp22)
  · rintro rfl
    simp

/-- On `sigmaSpace`, `metricS p = distS p (0, 0, 0)`. -/
theorem metricS_eq_distS_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace) :
    metricS p = distS p (0, 0, 0) := by
  have hρ : 0 ≤ p.1 := hp
  simp only [metricS_apply, distS_apply, sub_zero, abs_of_nonneg hρ]

/-- On `sigmaSpace1`, `metricS1 p = distS1 p (0, 0, 0)`. -/
theorem metricS1_eq_distS1_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    metricS1 p = distS1 p (0, 0, 0) := by
  simp only [metricS1_apply, distS1_apply, sub_zero, zero_div, Real.tan_zero,
    abs_of_nonneg hp.1]
  congr 1
  rcases le_total 0 p.2.2 with hnonneg | hnonpos
  · have hp2 : |p.2.2| < Real.pi := hp.2
    rw [abs_of_nonneg hnonneg] at hp2
    have hlt : p.2.2 / 2 < Real.pi / 2 := div_lt_div_of_pos_right hp2 zero_lt_two
    rw [abs_of_nonneg hnonneg,
      abs_of_nonneg (tan_nonneg_of_nonneg_of_lt_pi_div_two (div_nonneg hnonneg zero_le_two) hlt)]
  · have hneg_nonneg : 0 ≤ -p.2.2 := neg_nonneg.mpr hnonpos
    have hp2 : |p.2.2| < Real.pi := hp.2
    rw [abs_of_nonpos hnonpos] at hp2
    have hlt : -p.2.2 / 2 < Real.pi / 2 := div_lt_div_of_pos_right hp2 zero_lt_two
    have htan : 0 ≤ Real.tan (-p.2.2 / 2) :=
      tan_nonneg_of_nonneg_of_lt_pi_div_two (div_nonneg hneg_nonneg zero_le_two) hlt
    rw [show -p.2.2 / 2 = -(p.2.2 / 2) by ring, Real.tan_neg, neg_nonneg] at htan
    rw [abs_of_nonpos hnonpos, show -p.2.2 / 2 = -(p.2.2 / 2) by ring, Real.tan_neg,
      abs_of_nonpos htan]

/-- `distS` is nonnegative everywhere. -/
theorem distS_nonneg (p q : ℝ × ℝ × ℝ) : 0 ≤ distS p q := by
  simp only [distS_apply]
  positivity

/-- `distS p p = 0`. -/
theorem distS_self (p : ℝ × ℝ × ℝ) : distS p p = 0 := by
  simp [distS_apply]

/-- Symmetry of `distS`. -/
theorem distS_comm (p q : ℝ × ℝ × ℝ) : distS p q = distS q p := by
  simp only [distS_apply, abs_sub_comm]

/-- Triangle inequality for `distS`. -/
theorem distS_triangle (p q r : ℝ × ℝ × ℝ) : distS p r ≤ distS p q + distS q r := by
  simp only [distS_apply]
  linarith [abs_sub_le p.1 q.1 r.1, abs_sub_le p.2.1 q.2.1 r.2.1, abs_sub_le p.2.2 q.2.2 r.2.2]

/-- `distS p q = 0 ↔ p = q` on `ℝ × ℝ × ℝ`. -/
theorem distS_eq_zero_iff (p q : ℝ × ℝ × ℝ) : distS p q = 0 ↔ p = q := by
  constructor
  · intro h
    simp only [distS_apply] at h
    obtain ⟨h1, h2, h3⟩ := three_nonneg_sum_eq_zero
      (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2.1 - q.2.1)) (abs_nonneg (p.2.2 - q.2.2)) h
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1))
      (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h2)) (sub_eq_zero.mp (abs_eq_zero.mp h3)))
  · rintro rfl
    exact distS_self p

/-- `distS1` is nonnegative everywhere. -/
theorem distS1_nonneg (p q : ℝ × ℝ × ℝ) : 0 ≤ distS1 p q := by
  simp only [distS1_apply]
  positivity

/-- `distS1 p p = 0`. -/
theorem distS1_self (p : ℝ × ℝ × ℝ) : distS1 p p = 0 := by
  simp [distS1_apply]

/-- Symmetry of `distS1`. -/
theorem distS1_comm (p q : ℝ × ℝ × ℝ) : distS1 p q = distS1 q p := by
  simp only [distS1_apply, abs_sub_comm]

/-- Triangle inequality for `distS1`. -/
theorem distS1_triangle (p q r : ℝ × ℝ × ℝ) : distS1 p r ≤ distS1 p q + distS1 q r := by
  simp only [distS1_apply]
  linarith [abs_sub_le p.1 q.1 r.1, abs_sub_le p.2.1 q.2.1 r.2.1,
    abs_sub_le (Real.tan (p.2.2 / 2)) (Real.tan (q.2.2 / 2)) (Real.tan (r.2.2 / 2))]

/-- Definiteness of `distS1` on `sigmaSpace1`: `distS1 p q = 0 ↔ p = q`. -/
theorem distS1_eq_zero_iff {p q : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) (hq : q ∈ sigmaSpace1) :
    distS1 p q = 0 ↔ p = q := by
  constructor
  · intro h
    simp only [distS1_apply] at h
    obtain ⟨h1, h2, h3⟩ := three_nonneg_sum_eq_zero
      (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2.1 - q.2.1))
      (mul_nonneg zero_le_two (abs_nonneg (Real.tan (p.2.2 / 2) - Real.tan (q.2.2 / 2)))) h
    have htan : Real.tan (p.2.2 / 2) = Real.tan (q.2.2 / 2) :=
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left two_ne_zero))
    have hp_mem : p.2.2 / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rcases abs_lt.mp hp.2 with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hq_mem : q.2.2 / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rcases abs_lt.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hgamma : p.2.2 = q.2.2 := by
      have hdiv := Real.strictMonoOn_tan.injOn hp_mem hq_mem htan
      linarith
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1))
      (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h2)) hgamma)
  · rintro rfl
    exact distS1_self p

private lemma abs_cos_add_abs_sin_le_sqrt_two (δ : ℝ) :
    |Real.cos δ| + |Real.sin δ| ≤ Real.sqrt 2 := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (|Real.cos δ| + |Real.sin δ|) ^ 2
      = |Real.cos δ| ^ 2 + |Real.sin δ| ^ 2 + 2 * |Real.cos δ| * |Real.sin δ| := by ring
    _ ≤ |Real.cos δ| ^ 2 + |Real.sin δ| ^ 2 + (|Real.cos δ| ^ 2 + |Real.sin δ| ^ 2) := by
        linarith [sq_nonneg (|Real.cos δ| - |Real.sin δ|)]
    _ = 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2) := by
        rw [sq_abs, sq_abs]; ring
    _ = 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

/-- Cartesian `ℓ¹` norm bound in terms of `metricS`: for `0 ≤ p.1`, letting
`(x, y, θ) = polarToCartesian p`, `|x| + |y| + |θ| ≤ √2 * metricS p`. -/
theorem abs_add_abs_add_abs_polarToCartesian_le {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.1) :
    |(polarToCartesian p).1| + |(polarToCartesian p).2.1| + |(polarToCartesian p).2.2| ≤
      Real.sqrt 2 * metricS p := by
  simp only [polarToCartesian_apply, metricS_apply, abs_neg, abs_mul, abs_of_nonneg hp]
  have hxy : p.1 * |Real.cos p.2.1| + p.1 * |Real.sin p.2.1| ≤ Real.sqrt 2 * p.1 := by
    rw [← mul_add, mul_comm p.1]
    exact mul_le_mul_of_nonneg_right (abs_cos_add_abs_sin_le_sqrt_two p.2.1) hp
  have hθ : |p.2.1 - p.2.2| ≤ Real.sqrt 2 * (|p.2.1| + |p.2.2|) := by
    have htri : |p.2.1 - p.2.2| ≤ |p.2.1| + |p.2.2| := abs_sub p.2.1 p.2.2
    have hmul : |p.2.1| + |p.2.2| ≤ Real.sqrt 2 * (|p.2.1| + |p.2.2|) :=
      le_mul_of_one_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) one_le_sqrt_two
    exact htri.trans hmul
  linarith

/-- Upper bound on `metricS (cartesianToPolar (x, y, θ))` in terms of Cartesian coordinates and
the polar angle `atan2 y x + π`. -/
theorem metricS_cartesianToPolar_le (x y θ : ℝ) :
    metricS (cartesianToPolar (x, y, θ)) ≤
      |x| + |y| + |θ| + 2 * |atan2 y x + Real.pi| := by
  simp only [metricS_apply, cartesianToPolar_apply]
  have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg x) (abs_nonneg y), ?_⟩
    rw [← sq_abs x, ← sq_abs y]
    nlinarith [abs_nonneg x, abs_nonneg y]
  have hγ : |atan2 y x + Real.pi - θ| ≤ |atan2 y x + Real.pi| + |θ| :=
    abs_sub (atan2 y x + Real.pi) θ
  linarith

/-- Two-times linear upper bound on `metricS (cartesianToPolar (x, y, θ))` used in the Cartesian
class-`𝒦ℒ` attractivity estimate. -/
theorem metricS_cartesianToPolar_le_two_mul (x y θ : ℝ) :
    metricS (cartesianToPolar (x, y, θ)) ≤
      2 * (|x| + |y| + |θ| + |atan2 y x + Real.pi|) := by
  linarith [metricS_cartesianToPolar_le x y θ, abs_nonneg x, abs_nonneg y, abs_nonneg θ]

private lemma dist_le_distS (p q : ℝ × ℝ × ℝ) : dist p q ≤ distS p q := by
  simp only [Prod.dist_eq, Real.dist_eq, distS_apply]
  have h1 : |p.1 - q.1| ≤ |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| := by
    linarith [abs_nonneg (p.2.1 - q.2.1), abs_nonneg (p.2.2 - q.2.2)]
  have h2 : |p.2.1 - q.2.1| ≤ |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| := by
    linarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2.2 - q.2.2)]
  have h3 : |p.2.2 - q.2.2| ≤ |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| := by
    linarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2.1 - q.2.1)]
  exact max_le h1 (max_le h2 h3)

private lemma distS_le_three_mul_dist (p q : ℝ × ℝ × ℝ) : distS p q ≤ 3 * dist p q := by
  simp only [Prod.dist_eq, Real.dist_eq, distS_apply]
  have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    le_max_left _ _
  have h2 : |p.2.1 - q.2.1| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |p.2.2 - q.2.2| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- Subspace continuity of `f : (ℝ × ℝ × ℝ) → ℝ` on any set `Q` is equivalent to `ε`-`δ`
continuity with respect to `distS`. -/
theorem continuousOn_iff_distS (f : (ℝ × ℝ × ℝ) → ℝ) (Q : Set (ℝ × ℝ × ℝ)) :
    ContinuousOn f Q ↔
      ∀ p ∈ Q, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ Q, distS p q < δ → |f q - f p| < ε := by
  rw [Metric.continuousOn_iff]
  constructor
  · intro h p hp ε hε
    obtain ⟨δ, hδ, hball⟩ := h p hp ε hε
    exact ⟨δ, hδ, fun q hq hlt ↦ hball q hq ((dist_le_distS q p).trans_lt (distS_comm p q ▸ hlt))⟩
  · intro h p hp ε hε
    obtain ⟨δ, hδ, hball⟩ := h p hp ε hε
    refine ⟨δ / 3, div_pos hδ (by norm_num), fun q hq hlt ↦ hball q hq ?_⟩
    rw [distS_comm]
    have hmul : 3 * dist q p < δ := by linarith
    exact (distS_le_three_mul_dist q p).trans_lt hmul

/-- Continuity of `f` on `stateSpaceS` with respect to `distS` coincides with subspace
continuity on `stateSpaceS ⊆ ℝ × ℝ × ℝ`. -/
theorem continuousOn_iff_metric_distS (f : (ℝ × ℝ × ℝ) → ℝ) :
    ContinuousOn f stateSpaceS ↔
      ∀ p ∈ stateSpaceS, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ q ∈ stateSpaceS, distS p q < δ → |f q - f p| < ε :=
  continuousOn_iff_distS f stateSpaceS

private noncomputable def warpS1 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 2 * Real.tan (p.2.2 / 2))

private noncomputable def unwarpS1 (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r.1, r.2.1, 2 * Real.arctan (r.2.2 / 2))

private lemma unwarpS1_warpS1 {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaSpace1) :
    unwarpS1 (warpS1 p) = p := by
  rcases abs_lt.mp hp.2 with ⟨hlo, hhi⟩
  simp only [warpS1, unwarpS1,
    show 2 * Real.tan (p.2.2 / 2) / 2 = Real.tan (p.2.2 / 2) by ring]
  rw [Real.arctan_tan (by linarith) (by linarith)]
  ext <;> simp
  ring

private lemma distS_warpS1 (p q : ℝ × ℝ × ℝ) : distS (warpS1 p) (warpS1 q) = distS1 p q := by
  simp only [distS_apply, distS1_apply, warpS1, ← mul_sub, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

private lemma continuousOn_warpS1 : ContinuousOn warpS1 sigmaSpace1 := by
  have hfst : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hsnd : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hhalf : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / 2) :=
    (continuous_snd.comp continuous_snd).div_const 2
  have hcos : ∀ p ∈ sigmaSpace1, Real.cos (p.2.2 / 2) ≠ 0 := fun p hp ↦ by
    rcases abs_lt.mp hp.2 with ⟨hlo, hhi⟩
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hdiv : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ Real.sin (p.2.2 / 2) / Real.cos (p.2.2 / 2)) sigmaSpace1 :=
    (Real.continuous_sin.comp hhalf).continuousOn.div
      (Real.continuous_cos.comp hhalf).continuousOn hcos
  have htan : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 2 * Real.tan (p.2.2 / 2)) sigmaSpace1 :=
    ContinuousOn.const_mul (hdiv.congr fun p _ ↦ Real.tan_eq_sin_div_cos (p.2.2 / 2)) 2
  exact hfst.continuousOn.prodMk (hsnd.continuousOn.prodMk htan)

private lemma continuous_unwarpS1 : Continuous unwarpS1 :=
  (continuous_fst : Continuous fun r : ℝ × ℝ × ℝ ↦ r.1).prodMk
    (((continuous_fst.comp continuous_snd : Continuous fun r : ℝ × ℝ × ℝ ↦ r.2.1)).prodMk
      ((Real.continuous_arctan.comp
        ((continuous_snd.comp continuous_snd : Continuous fun r : ℝ × ℝ × ℝ ↦ r.2.2).div_const
          2)).const_mul 2))

/-- Subspace continuity of `f : (ℝ × ℝ × ℝ) → ℝ` on any subset `Q ⊆ sigmaSpace1` is equivalent
to `ε`-`δ` continuity with respect to `distS1`. -/
theorem continuousOn_iff_distS1_of_subset (f : (ℝ × ℝ × ℝ) → ℝ) {Q : Set (ℝ × ℝ × ℝ)}
    (hQ : Q ⊆ sigmaSpace1) :
    ContinuousOn f Q ↔
      ∀ p ∈ Q, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ Q, distS1 p q < δ → |f q - f p| < ε := by
  constructor
  · intro hf p hp ε hε
    have hcomp : ContinuousOn (f ∘ unwarpS1) (warpS1 '' Q) :=
      hf.comp continuous_unwarpS1.continuousOn fun _ ⟨q, hq, hr⟩ ↦ by
        rw [← hr, unwarpS1_warpS1 (hQ hq)]; exact hq
    obtain ⟨δ, hδ, hball⟩ :=
      (continuousOn_iff_distS (f ∘ unwarpS1) (warpS1 '' Q)).mp hcomp
        (warpS1 p) (mem_image_of_mem warpS1 hp) ε hε
    refine ⟨δ, hδ, fun q hq hlt ↦ ?_⟩
    have h1 := hball (warpS1 q) (mem_image_of_mem warpS1 hq) ((distS_warpS1 p q).symm ▸ hlt)
    simpa only [Function.comp_def, unwarpS1_warpS1 (hQ hp), unwarpS1_warpS1 (hQ hq)] using h1
  · intro h
    have hwarp : ContinuousOn warpS1 Q := continuousOn_warpS1.mono hQ
    rw [Metric.continuousOn_iff] at hwarp
    refine (continuousOn_iff_distS f Q).mpr fun p hp ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hball1⟩ := h p hp ε hε
    obtain ⟨δ₂, hδ₂, hball2⟩ := hwarp p hp (δ₁ / 3) (div_pos hδ₁ (by norm_num))
    refine ⟨δ₂, hδ₂, fun q hq hlt ↦ hball1 q hq ?_⟩
    rw [← distS_warpS1 p q, distS_comm]
    have h3 : 3 * dist (warpS1 q) (warpS1 p) < δ₁ := by
      linarith [hball2 q hq ((dist_le_distS q p).trans_lt (distS_comm p q ▸ hlt))]
    exact (distS_le_three_mul_dist (warpS1 q) (warpS1 p)).trans_lt h3

/-- Continuity of `f` on `stateSpaceS1` with respect to `distS1` coincides with subspace
continuity on `stateSpaceS1 ⊆ ℝ × ℝ × ℝ`. -/
theorem continuousOn_iff_metric_distS1 (f : (ℝ × ℝ × ℝ) → ℝ) :
    ContinuousOn f stateSpaceS1 ↔
      ∀ p ∈ stateSpaceS1, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ q ∈ stateSpaceS1, distS1 p q < δ → |f q - f p| < ε :=
  continuousOn_iff_distS1_of_subset f stateSpaceS1_subset_sigmaSpace1

end StateSpacesAndMetrics

/-! ## 4. Benchmark Coordinate Evaluations -/

section Benchmarks

private lemma atan2_one_one : atan2 1 1 = Real.pi / 4 := by
  let z : ℂ := ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt 2 := by
    rw [norm_ofReal_add_ofReal_mul_I]
    norm_num
  have hsin : Real.sin (Complex.arg z) = Real.sin (Real.pi / 4) := by
    have h1 := Complex.norm_mul_sin_arg z
    have him : z.im = 1 := by simp [z]
    rw [hnorm, him] at h1
    rw [Real.sin_pi_div_four]
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsin_eq : Real.sin (Complex.arg z) = 1 / Real.sqrt 2 := by
      rw [eq_div_iff hsqrt_ne, mul_comm]
      exact h1
    rw [hsin_eq]
    field_simp [hsqrt_ne]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg z) := by
    have h1 := Complex.norm_mul_cos_arg z
    have hre : z.re = 1 := by simp [z]
    rw [hnorm, hre] at h1
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    nlinarith
  have hmem : Complex.arg z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases Complex.arg_mem_Ioc z with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hlt : Real.pi / 2 < -Complex.arg z := by linarith
      have hlt2 : -Complex.arg z < Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hlt hlt2
      rw [Real.cos_neg] at hneg
      linarith
    · by_contra hnot
      push Not at hnot
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hnot
        (lt_of_le_of_lt hhi (by linarith [Real.pi_pos]))
      linarith
  have hpi4_mem : Real.pi / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact Real.strictMonoOn_sin.injOn hmem hpi4_mem hsin

/-- Benchmark evaluation of `cartesianToPolar` at `(1, 1, π / 4)`. -/
theorem cartesianToPolar_one_one_pi_div_four :
    cartesianToPolar (1, 1, Real.pi / 4) = (Real.sqrt 2, 5 * Real.pi / 4, Real.pi) := by
  simp only [cartesianToPolar_apply, atan2_one_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · norm_num
  · ring
  · ring

/-- Benchmark evaluation of `cartesianToPolar` at `(-2, 0, 0)` on the negative `x`-axis branch
cut `{x < 0, y = 0}`. -/
theorem cartesianToPolar_neg_two_zero_zero :
    cartesianToPolar (-2, 0, 0) = (2, 2 * Real.pi, 2 * Real.pi) := by
  have hatan : atan2 0 (-2) = Real.pi := by
    simp only [atan2_apply, Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.arg_ofReal_of_neg (by norm_num)
  simp only [cartesianToPolar_apply, hatan]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [show ((-2 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  · ring
  · ring

/-- Benchmark evaluation of `cartesianToPolar` at `(2, 0, π)` landing in `stateSpaceSHalf`. -/
theorem cartesianToPolar_two_zero_pi_mem_stateSpaceSHalf :
    cartesianToPolar (2, 0, Real.pi) = (2, Real.pi, 0) ∧
      cartesianToPolar (2, 0, Real.pi) ∈ stateSpaceSHalf := by
  have hatan : atan2 0 2 = 0 := by
    simp only [atan2_apply, Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  have heq : cartesianToPolar (2, 0, Real.pi) = (2, Real.pi, 0) := by
    simp only [cartesianToPolar_apply, hatan]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [show ((2 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    · ring
    · ring
  refine ⟨heq, ?_⟩
  rw [heq, mem_stateSpaceSHalf_iff]
  exact ⟨by norm_num, by simpa using half_pos Real.pi_pos⟩

end Benchmarks

end Papers.arxiv_2509_25579
