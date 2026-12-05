module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00304.PolarHomeomorphisms
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Gradient Descent Dynamics, Stagnation, and Adaptive Remedies

This module formalizes the polar coordinate gradient descent analysis, radial stagnation and
angular freezing under non-negativity projection, learning-rate and momentum sensitivity,
geometric reconnection recovery, and dynamically scaled radial learning rates under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2502_00304.hasDerivAt_polar_radial` and
  `Papers.arxiv_2502_00304.hasDerivAt_polar_angular`: chain-rule radial and angular partial
  derivatives of $f(r \cos\theta, r \sin\theta)$ (`polarCoord2D`) for any objective $f$ with
  Euclidean gradient $\mathbf{g}$ at `polarCoord2D r θ`.
- `Papers.arxiv_2502_00304.polarRadialStep`, `Papers.arxiv_2502_00304.polarAngularStep`,
  `Papers.arxiv_2502_00304.polarGradientStep`, and
  `Papers.arxiv_2502_00304.polarGradientOrbit`: projected polar gradient descent updates and
  iterated trajectories.
- `Papers.arxiv_2502_00304.polarAngularStep_freeze_of_radial_zero`,
  `Papers.arxiv_2502_00304.polarGradientOrbit_stagnates_at_origin`, and
  `Papers.arxiv_2502_00304.shiftedQuadratic_polar_stagnation`: radial truncation, angular
  freezing, permanent multi-step stagnation, and a concrete quadratic objective whose strict
  global minimizer at $(r^*, \theta^*) = (1, \pi)$ is unreachable from $(0, 0)$ without
  reconnection.
- `Papers.arxiv_2502_00304.polarRadialStep_pos_of_lt_div`,
  `Papers.arxiv_2502_00304.exists_grad_norm_eq_polarRadialStep_zero`, and
  `Papers.arxiv_2502_00304.momentumAngularStep_ne_self_at_critical`: sharp radial truncation
  threshold $\eta = r_t / B$ under gradient norm bound $\|\nabla f\| \le B$ and momentum-driven
  angular overshoot at zero-gradient critical points.
- `Papers.arxiv_2502_00304.polarRadialStep_dynamicLR_pos` and
  `Papers.arxiv_2502_00304.dynamicLR_trajectory_pos`: exact single-step contraction bound and
  all-time positivity $r_t \ge (1 - \alpha B)^t r_0 > 0$ under dynamically scaled radial step
  sizes $\eta_t = \alpha r_t$ with $0 \le \alpha < 1 / B$.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`):
  - Section 3.3, Eq. (10) (`r \mapsto |r|, \theta \mapsto
    \theta + \pi`): `shiftedQuadratic_reconnection_reaches_minimizer` (building on
    `polarCoord2D_abs_add_pi_of_neg` in `PolarHomeomorphisms`).
  - Appendix C, Remark C.1:
    `hasDerivAt_polar_radial`, `hasDerivAt_polar_angular`, `polarRadialStep_nonneg`,
    `polarRadialStep_eq_zero_iff`, `polarAngularStep_freeze_of_radial_zero`,
    `polarGradientOrbit_stagnates_at_origin`, `shiftedQuadratic_polar_stagnation`.
  - Appendix C, Remark C.2: `abs_radialDirectionalDeriv_le_norm`,
    `polarRadialStep_pos_of_lt_div`, `exists_grad_norm_eq_polarRadialStep_zero`,
    `momentumAngularStep`, `momentumAngularStep_ne_self_at_critical`.
  - Appendix C, Remark C.3: `polarRadialStep_dynamicLR_eq`,
    `polarRadialStep_dynamicLR_ge`, `polarRadialStep_dynamicLR_pos`,
    `dynamicLR_trajectory_pos`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_00304

/-! ### Polar-Coordinate Chain-Rule Gradient Decomposition -/

section PolarChainRule

private lemma polarCoord2D_eq_linear_comb (r θ : ℝ) :
    polarCoord2D r θ =
      (r * Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) +
        (r * Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Radial line derivative of `polarCoord2D` with respect to `r`. -/
theorem hasDerivAt_polarCoord2D_radial (r θ : ℝ) :
    HasDerivAt (fun r' ↦ polarCoord2D r' θ) (unitDir2D θ) r := by
  have hfun : (fun r' ↦ polarCoord2D r' θ) = fun r' : ℝ ↦ r' • unitDir2D θ :=
    funext fun r' ↦ polarCoord2D_apply r' θ
  rw [hfun]
  simpa using (hasDerivAt_id r).smul_const (unitDir2D θ)

/-- Angular derivative of `polarCoord2D` with respect to `θ`. -/
theorem hasDerivAt_polarCoord2D_angular (r θ : ℝ) :
    HasDerivAt (fun θ' ↦ polarCoord2D r θ')
      ((-r * Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
        (r * Real.cos θ) • EuclideanSpace.single 1 (1 : ℝ)) θ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h0 : HasDerivAt (fun θ' : ℝ ↦ (r * Real.cos θ') • e0) ((-r * Real.sin θ) • e0) θ := by
    have hc : HasDerivAt (fun θ' : ℝ ↦ r * Real.cos θ') (r * -Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).const_mul r
    have hmul : r * -Real.sin θ = -r * Real.sin θ := by ring
    rw [hmul] at hc
    exact hc.smul_const e0
  have h1 : HasDerivAt (fun θ' : ℝ ↦ (r * Real.sin θ') • e1) ((r * Real.cos θ) • e1) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).smul_const e1
  have hfun : (fun θ' ↦ polarCoord2D r θ') =
      fun θ' : ℝ ↦ (r * Real.cos θ') • e0 + (r * Real.sin θ') • e1 :=
    funext fun θ' ↦ polarCoord2D_eq_linear_comb r θ'
  rw [hfun]
  exact h0.add h1

/-- Exact chain-rule radial partial derivative: if `f` has gradient `g` at `polarCoord2D r θ`,
then `∂/∂r f(r cos θ, r sin θ) = cos θ * g 0 + sin θ * g 1`. -/
theorem hasDerivAt_polar_radial {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hg : HasGradientAt f g (polarCoord2D r θ)) :
    HasDerivAt (fun r' ↦ f (polarCoord2D r' θ))
      (Real.cos θ * g 0 + Real.sin θ * g 1) r := by
  have hcomp : HasDerivAt (fun r' ↦ f (polarCoord2D r' θ))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g (unitDir2D θ)) r :=
    HasFDerivAt.comp_hasDerivAt r hg.hasFDerivAt (hasDerivAt_polarCoord2D_radial r θ)
  have hinner : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g (unitDir2D θ) =
      Real.cos θ * g 0 + Real.sin θ * g 1 := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, unitDir2D_apply_zero, unitDir2D_apply_one]
  rwa [hinner] at hcomp

/-- Exact chain-rule angular partial derivative: if `f` has gradient `g` at
`polarCoord2D r θ`, then `∂/∂θ f(r cos θ, r sin θ) = r * (-sin θ * g 0 + cos θ * g 1)`. -/
theorem hasDerivAt_polar_angular {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hg : HasGradientAt f g (polarCoord2D r θ)) :
    HasDerivAt (fun θ' ↦ f (polarCoord2D r θ'))
      (r * (-Real.sin θ * g 0 + Real.cos θ * g 1)) θ := by
  let w : EuclideanSpace ℝ (Fin 2) :=
    (-r * Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
      (r * Real.cos θ) • EuclideanSpace.single 1 (1 : ℝ)
  have hcomp : HasDerivAt (fun θ' ↦ f (polarCoord2D r θ'))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g w) θ :=
    HasFDerivAt.comp_hasDerivAt θ hg.hasFDerivAt (hasDerivAt_polarCoord2D_angular r θ)
  have hinner : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g w =
      r * (-Real.sin θ * g 0 + Real.cos θ * g 1) := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [w, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    norm_num
    ring
  rwa [hinner] at hcomp

/-- Cauchy-Schwarz bound on the radial directional derivative:
`|cos θ * g 0 + sin θ * g 1| ≤ ‖g‖`. -/
theorem abs_radialDirectionalDeriv_le_norm (g : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    |Real.cos θ * g 0 + Real.sin θ * g 1| ≤ ‖g‖ := by
  have hinner : inner ℝ (unitDir2D θ) g = Real.cos θ * g 0 + Real.sin θ * g 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, unitDir2D_apply_zero, unitDir2D_apply_one,
      mul_comm]
  rw [← hinner]
  calc |inner ℝ (unitDir2D θ) g|
      ≤ ‖unitDir2D θ‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ = ‖g‖ := by simp

end PolarChainRule

/-! ### Projected Polar Gradient Descent, Radial Stagnation, and Angular Freezing -/

section RadialStagnation

/-- Projected radial gradient descent update enforcing `r_{t+1} ≥ 0`:
`r_{t+1} = max 0 (r - η * (cos θ * g 0 + sin θ * g 1))`. -/
noncomputable def polarRadialStep (g : EuclideanSpace ℝ (Fin 2)) (η r θ : ℝ) : ℝ :=
  max 0 (r - η * (Real.cos θ * g 0 + Real.sin θ * g 1))

/-- Definitional unfolding of `polarRadialStep`. -/
theorem polarRadialStep_def :
    polarRadialStep = fun g η r θ ↦ max 0 (r - η * (Real.cos θ * g 0 + Real.sin θ * g 1)) :=
  (rfl)

/-- Evaluation formula for `polarRadialStep`. -/
@[simp, grind =]
theorem polarRadialStep_apply (g : EuclideanSpace ℝ (Fin 2)) (η r θ : ℝ) :
    polarRadialStep g η r θ = max 0 (r - η * (Real.cos θ * g 0 + Real.sin θ * g 1)) :=
  (rfl)

/-- Polar angular gradient descent update evaluated with the updated radius `rNext`:
`θ_{t+1} = θ + η * rNext * (sin θ * g 0 - cos θ * g 1)`. -/
noncomputable def polarAngularStep (g : EuclideanSpace ℝ (Fin 2)) (η rNext θ : ℝ) : ℝ :=
  θ + η * rNext * (Real.sin θ * g 0 - Real.cos θ * g 1)

/-- Definitional unfolding of `polarAngularStep`. -/
theorem polarAngularStep_def :
    polarAngularStep = fun g η rNext θ ↦
      θ + η * rNext * (Real.sin θ * g 0 - Real.cos θ * g 1) :=
  (rfl)

/-- Evaluation formula for `polarAngularStep`. -/
@[simp, grind =]
theorem polarAngularStep_apply (g : EuclideanSpace ℝ (Fin 2)) (η rNext θ : ℝ) :
    polarAngularStep g η rNext θ = θ + η * rNext * (Real.sin θ * g 0 - Real.cos θ * g 1) :=
  (rfl)

/-- Sign identity linking `polarAngularStep` to negative gradient descent `-η ∂f/∂θ`. -/
theorem polarAngularStep_eq_sub_angularDeriv (g : EuclideanSpace ℝ (Fin 2)) (η rNext θ : ℝ) :
    polarAngularStep g η rNext θ =
      θ - η * (rNext * (-Real.sin θ * g 0 + Real.cos θ * g 1)) := by
  simp only [polarAngularStep_apply]
  ring

/-- The projected radial update `polarRadialStep` is always nonnegative. -/
theorem polarRadialStep_nonneg (g : EuclideanSpace ℝ (Fin 2)) (η r θ : ℝ) :
    0 ≤ polarRadialStep g η r θ := by
  rw [polarRadialStep_apply]
  exact le_max_left 0 _

/-- Necessary and sufficient condition for radial truncation `polarRadialStep g η r θ = 0`. -/
@[grind =]
theorem polarRadialStep_eq_zero_iff (g : EuclideanSpace ℝ (Fin 2)) (η r θ : ℝ) :
    polarRadialStep g η r θ = 0 ↔ r ≤ η * (Real.cos θ * g 0 + Real.sin θ * g 1) := by
  rw [polarRadialStep_apply, max_eq_left_iff, sub_nonpos]

/-- When `rNext = 0`, the angular update makes zero progress (`θ_{t+1} = θ`). -/
@[grind =]
theorem polarAngularStep_zero_rNext (g : EuclideanSpace ℝ (Fin 2)) (η θ : ℝ) :
    polarAngularStep g η 0 θ = θ := by
  simp

/-- Angular freezing under radial truncation: whenever `polarRadialStep g η r θ = 0`, the
subsequent angular update freezes at `θ`. -/
theorem polarAngularStep_freeze_of_radial_zero {g : EuclideanSpace ℝ (Fin 2)} {η r θ : ℝ}
    (hr : polarRadialStep g η r θ = 0) :
    polarAngularStep g η (polarRadialStep g η r θ) θ = θ := by
  rw [hr, polarAngularStep_zero_rNext]

/-- Origin stagnation criterion: at `r = 0`, any nonnegative scaled radial gradient keeps both
`r_{t+1} = 0` and `θ_{t+1} = θ`. -/
theorem polarStep_stagnates_at_origin {g : EuclideanSpace ℝ (Fin 2)} {η θ : ℝ}
    (hgrad : 0 ≤ η * (Real.cos θ * g 0 + Real.sin θ * g 1)) :
    polarRadialStep g η 0 θ = 0 ∧
      polarAngularStep g η (polarRadialStep g η 0 θ) θ = θ := by
  have hr : polarRadialStep g η 0 θ = 0 := (polarRadialStep_eq_zero_iff g η 0 θ).mpr hgrad
  exact ⟨hr, polarAngularStep_freeze_of_radial_zero hr⟩

/-- Combined one-step projected polar gradient descent map `(r_t, θ_t) ↦ (r_{t+1}, θ_{t+1})` for a
Cartesian gradient field `gradF`. -/
noncomputable def polarGradientStep
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let g := gradF (polarCoord2D p.1 p.2)
  let rNext := polarRadialStep g η p.1 p.2
  (rNext, polarAngularStep g η rNext p.2)

/-- Definitional unfolding of `polarGradientStep`. -/
theorem polarGradientStep_def :
    polarGradientStep = fun gradF η p ↦
      (polarRadialStep (gradF (polarCoord2D p.1 p.2)) η p.1 p.2,
        polarAngularStep (gradF (polarCoord2D p.1 p.2)) η
          (polarRadialStep (gradF (polarCoord2D p.1 p.2)) η p.1 p.2) p.2) :=
  (rfl)

/-- Evaluation formula for `polarGradientStep`. -/
@[simp, grind =]
theorem polarGradientStep_apply
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (p : ℝ × ℝ) :
    polarGradientStep gradF η p =
      (polarRadialStep (gradF (polarCoord2D p.1 p.2)) η p.1 p.2,
        polarAngularStep (gradF (polarCoord2D p.1 p.2)) η
          (polarRadialStep (gradF (polarCoord2D p.1 p.2)) η p.1 p.2) p.2) :=
  (rfl)

/-- Iterated trajectory `(r_t, θ_t)` of projected polar gradient descent from initial state
`p₀ = (r₀, θ₀)`. -/
noncomputable def polarGradientOrbit
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (p₀ : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => p₀
  | t + 1 => polarGradientStep gradF η (polarGradientOrbit gradF η p₀ t)

/-- Base step of `polarGradientOrbit`. -/
@[simp, grind =]
theorem polarGradientOrbit_zero
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (p₀ : ℝ × ℝ) :
    polarGradientOrbit gradF η p₀ 0 = p₀ :=
  (rfl)

/-- Successor step of `polarGradientOrbit`. -/
@[simp, grind =]
theorem polarGradientOrbit_succ
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (η : ℝ) (p₀ : ℝ × ℝ) (t : ℕ) :
    polarGradientOrbit gradF η p₀ (t + 1) =
      polarGradientStep gradF η (polarGradientOrbit gradF η p₀ t) :=
  (rfl)

/-- Permanent multi-step stagnation at the origin: if `0 ≤ η` and the outward radial derivative at
`(0, θ₀)` is nonnegative, then every iterate `t : ℕ` of projected polar gradient descent remains
stuck at `(0, θ₀)`. -/
theorem polarGradientOrbit_stagnates_at_origin
    (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {η θ₀ : ℝ} (hη : 0 ≤ η)
    (hgrad : 0 ≤ Real.cos θ₀ * (gradF 0) 0 + Real.sin θ₀ * (gradF 0) 1) :
    ∀ t : ℕ, polarGradientOrbit gradF η (0, θ₀) t = (0, θ₀) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [polarGradientOrbit_succ, ih, polarGradientStep_apply]
    simp only [polarCoord2D_zero_left]
    have hstep := polarStep_stagnates_at_origin (mul_nonneg hη hgrad)
    exact Prod.ext hstep.1 hstep.2

/-- Shifted strongly convex quadratic witness `f(x, y) = ((x + 1)^2 + y^2) / 2` whose unique
global minimum lies at `(-1, 0) = polarCoord2D 1 π`. -/
noncomputable def shiftedQuadraticObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 + 1) ^ 2 + x 1 ^ 2) / 2

/-- Definitional unfolding of `shiftedQuadraticObj`. -/
theorem shiftedQuadraticObj_def :
    shiftedQuadraticObj = fun x ↦ ((x 0 + 1) ^ 2 + x 1 ^ 2) / 2 :=
  (rfl)

/-- Evaluation formula for `shiftedQuadraticObj`. -/
@[simp, grind =]
theorem shiftedQuadraticObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedQuadraticObj x = ((x 0 + 1) ^ 2 + x 1 ^ 2) / 2 :=
  (rfl)

/-- Exact Euclidean gradient `(x + 1, y)` of `shiftedQuadraticObj`. -/
noncomputable def shiftedQuadraticGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x 0 + 1) • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional unfolding of `shiftedQuadraticGrad`. -/
theorem shiftedQuadraticGrad_def :
    shiftedQuadraticGrad = fun x ↦
      (x 0 + 1) • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) :=
  (rfl)

/-- First coordinate of `shiftedQuadraticGrad x`. -/
@[simp, grind =]
theorem shiftedQuadraticGrad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedQuadraticGrad x 0 = x 0 + 1 := by
  simp [shiftedQuadraticGrad_def]

/-- Second coordinate of `shiftedQuadraticGrad x`. -/
@[simp, grind =]
theorem shiftedQuadraticGrad_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedQuadraticGrad x 1 = x 1 := by
  simp [shiftedQuadraticGrad_def]

/-- `shiftedQuadraticGrad x` is the genuine Euclidean gradient of `shiftedQuadraticObj` at every
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_shiftedQuadraticObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt shiftedQuadraticObj (shiftedQuadraticGrad x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : EuclideanSpace ℝ (Fin 2),
      shiftedQuadraticObj (x + h) - shiftedQuadraticObj x - inner ℝ (shiftedQuadraticGrad x) h =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro h
    rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_eq]
    have hsq : 0 ≤ ∑ i : Fin 2, ‖h i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hsq, Fin.sum_univ_two]
    simp only [shiftedQuadraticObj_apply, shiftedQuadraticGrad_apply_zero,
      shiftedQuadraticGrad_apply_one, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (mul_pos two_pos hc_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [hrem h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

/-- Concrete witness of global suboptimality under polar stagnation: `shiftedQuadraticObj` has its
strict global minimum `0` at `polarCoord2D 1 (0 + π) = (-1, 0)`, yet from `(r₀, θ₀) = (0, 0)`
with any `η > 0`, projected polar gradient descent stays permanently frozen at `(0, 0)` with
strictly suboptimal objective value `1 / 2`. -/
theorem shiftedQuadratic_polar_stagnation {η : ℝ} (hη : 0 < η) :
    (∀ x, HasGradientAt shiftedQuadraticObj (shiftedQuadraticGrad x) x) ∧
      shiftedQuadraticObj (polarCoord2D 1 (0 + Real.pi)) = 0 ∧
      (∀ x ≠ polarCoord2D 1 (0 + Real.pi), 0 < shiftedQuadraticObj x) ∧
      (∀ t : ℕ, polarGradientOrbit shiftedQuadraticGrad η (0, 0) t = (0, 0)) ∧
      shiftedQuadraticObj (polarCoord2D 0 0) = 1 / 2 := by
  refine ⟨hasGradientAt_shiftedQuadraticObj, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    have hnot : ¬ (x 0 + 1 = 0 ∧ x 1 = 0) := by
      rintro ⟨hx0, hx1⟩
      apply hx
      ext i
      fin_cases i
      · simp
        linarith
      · simp [hx1]
    rw [shiftedQuadraticObj_apply]
    rcases not_and_or.mp hnot with hx0 | hx1
    · have hpos : 0 < (x 0 + 1) ^ 2 := sq_pos_of_ne_zero hx0
      have hnn : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
      linarith
    · have hnn : 0 ≤ (x 0 + 1) ^ 2 := sq_nonneg (x 0 + 1)
      have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      linarith
  · refine polarGradientOrbit_stagnates_at_origin shiftedQuadraticGrad hη.le ?_
    simp
  · simp

/-- By contrast, applying the antipodal geometric reconnection `(r_raw, θ) ↦ (|r_raw|, θ + π)` to
the unprojected radial step `r_raw = 0 - η * (∂f/∂r)(0, 0) = -η < 0` from `(0, 0)` immediately
crosses the origin into the optimal ray `θ = π` and reaches the exact global minimizer at `η = 1`.
-/
theorem shiftedQuadratic_reconnection_reaches_minimizer :
    let g := shiftedQuadraticGrad (polarCoord2D 0 0)
    let rRaw := 0 - (1 : ℝ) * (Real.cos 0 * g 0 + Real.sin 0 * g 1)
    rRaw < 0 ∧ shiftedQuadraticObj (polarCoord2D |rRaw| (0 + Real.pi)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp
  · simp

end RadialStagnation

/-! ### Learning-Rate Threshold, Momentum Inertia, and Dynamic Radial Scaling -/

section LearningRateAndMomentum

/-- Forward non-truncation bound: if `‖g‖ ≤ B` (`0 < B`) and `0 ≤ η < r / B`, then the radial
update stays strictly positive (`0 < polarRadialStep g η r θ`) without truncation. -/
theorem polarRadialStep_pos_of_lt_div {g : EuclideanSpace ℝ (Fin 2)} {B η r θ : ℝ}
    (hg : ‖g‖ ≤ B) (hB : 0 < B) (hη₀ : 0 ≤ η) (hη : η < r / B) :
    0 < polarRadialStep g η r θ ∧
      polarRadialStep g η r θ = r - η * (Real.cos θ * g 0 + Real.sin θ * g 1) := by
  have hdir : Real.cos θ * g 0 + Real.sin θ * g 1 ≤ B :=
    (le_abs_self _).trans ((abs_radialDirectionalDeriv_le_norm g θ).trans hg)
  have hmul_le : η * (Real.cos θ * g 0 + Real.sin θ * g 1) ≤ η * B :=
    mul_le_mul_of_nonneg_left hdir hη₀
  have hmul_lt : η * B < r := (lt_div_iff₀ hB).mp hη
  have hsub_pos : 0 < r - η * (Real.cos θ * g 0 + Real.sin θ * g 1) := by linarith
  rw [polarRadialStep_apply]
  exact ⟨lt_max_of_lt_right hsub_pos, max_eq_right hsub_pos.le⟩

/-- Converse worst-case radial truncation above `r / B`: whenever `0 < B` and `r / B < η`, there
exists a gradient vector `g` with `‖g‖ = B` (namely `B • (cos θ, sin θ)`) for which the
unprojected radial step is strictly negative, `polarRadialStep g η r θ = 0`, and the angular
update freezes at `θ`. -/
theorem exists_grad_norm_eq_polarRadialStep_zero {B η r θ : ℝ}
    (hB : 0 < B) (hη : r / B < η) :
    ∃ g : EuclideanSpace ℝ (Fin 2),
      ‖g‖ = B ∧
        r < η * (Real.cos θ * g 0 + Real.sin θ * g 1) ∧
        polarRadialStep g η r θ = 0 ∧
        polarAngularStep g η (polarRadialStep g η r θ) θ = θ := by
  have hrad : Real.cos θ * polarCoord2D B θ 0 + Real.sin θ * polarCoord2D B θ 1 = B := by
    simp only [polarCoord2D_apply_zero, polarCoord2D_apply_one]
    calc Real.cos θ * (B * Real.cos θ) + Real.sin θ * (B * Real.sin θ)
        = B * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = B := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hlt :
      r < η * (Real.cos θ * polarCoord2D B θ 0 + Real.sin θ * polarCoord2D B θ 1) := by
    rw [hrad]
    exact (div_lt_iff₀ hB).mp hη
  have hzero : polarRadialStep (polarCoord2D B θ) η r θ = 0 :=
    (polarRadialStep_eq_zero_iff _ η r θ).mpr hlt.le
  exact ⟨polarCoord2D B θ, by rw [norm_polarCoord2D, abs_of_pos hB], hlt, hzero,
    polarAngularStep_freeze_of_radial_zero hzero⟩

/-- Heavy-ball momentum angular update retaining past angular velocity `m` with momentum factor
`β`: `θ_{t+1} = θ - η * (β * m + rNext * (-sin θ * g 0 + cos θ * g 1))`. -/
noncomputable def momentumAngularStep (g : EuclideanSpace ℝ (Fin 2)) (η β m rNext θ : ℝ) : ℝ :=
  θ - η * (β * m + rNext * (-Real.sin θ * g 0 + Real.cos θ * g 1))

/-- Definitional unfolding of `momentumAngularStep`. -/
theorem momentumAngularStep_def :
    momentumAngularStep = fun g η β m rNext θ ↦
      θ - η * (β * m + rNext * (-Real.sin θ * g 0 + Real.cos θ * g 1)) :=
  (rfl)

/-- Evaluation formula for `momentumAngularStep`. -/
@[simp, grind =]
theorem momentumAngularStep_apply (g : EuclideanSpace ℝ (Fin 2)) (η β m rNext θ : ℝ) :
    momentumAngularStep g η β m rNext θ =
      θ - η * (β * m + rNext * (-Real.sin θ * g 0 + Real.cos θ * g 1)) :=
  (rfl)

/-- With zero accumulated angular velocity (`m = 0`), `momentumAngularStep` reduces to
`polarAngularStep`. -/
@[grind =]
theorem momentumAngularStep_zero_momentum (g : EuclideanSpace ℝ (Fin 2)) (η β rNext θ : ℝ) :
    momentumAngularStep g η β 0 rNext θ = polarAngularStep g η rNext θ := by
  simp only [momentumAngularStep_apply, polarAngularStep_apply]
  ring

/-- Momentum-driven angular overshoot: at a zero-gradient critical point (`g = 0`), any nonzero
past angular velocity `m ≠ 0` with `η ≠ 0` and `β ≠ 0` forces `θ_{t+1} ≠ θ`. -/
theorem momentumAngularStep_ne_self_at_critical {η β m rNext θ : ℝ}
    (hη : η ≠ 0) (hβ : β ≠ 0) (hm : m ≠ 0) :
    momentumAngularStep 0 η β m rNext θ ≠ θ := by
  intro heq
  rw [momentumAngularStep_apply] at heq
  simp only [PiLp.zero_apply, mul_zero, add_zero, sub_eq_self] at heq
  exact mul_ne_zero hη (mul_ne_zero hβ hm) heq

/-- Exact closed-form radial update under dynamic learning rate `η = α * r`: when `‖g‖ ≤ B`,
`0 < B`, `0 ≤ r`, and `0 ≤ α < 1 / B`, projection onto `[0, ∞)` is inactive and
`polarRadialStep g (α * r) r θ = r * (1 - α * (cos θ * g 0 + sin θ * g 1))`. -/
theorem polarRadialStep_dynamicLR_eq {g : EuclideanSpace ℝ (Fin 2)} {B α r θ : ℝ}
    (hg : ‖g‖ ≤ B) (hB : 0 < B) (hr : 0 ≤ r) (hα₀ : 0 ≤ α) (hα : α < 1 / B) :
    polarRadialStep g (α * r) r θ =
      r * (1 - α * (Real.cos θ * g 0 + Real.sin θ * g 1)) := by
  have hdir : Real.cos θ * g 0 + Real.sin θ * g 1 ≤ B :=
    (le_abs_self _).trans ((abs_radialDirectionalDeriv_le_norm g θ).trans hg)
  have hαB : α * B < 1 := (lt_div_iff₀ hB).mp hα
  have hprod : α * (Real.cos θ * g 0 + Real.sin θ * g 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdir hα₀).trans hαB.le
  have hfac_nonneg : 0 ≤ 1 - α * (Real.cos θ * g 0 + Real.sin θ * g 1) := sub_nonneg.mpr hprod
  have hrew : r - (α * r) * (Real.cos θ * g 0 + Real.sin θ * g 1) =
      r * (1 - α * (Real.cos θ * g 0 + Real.sin θ * g 1)) := by ring
  rw [polarRadialStep_apply, hrew]
  exact max_eq_right (mul_nonneg hr hfac_nonneg)

/-- Two-sided multiplicative step bounds for the dynamic radial learning rate `η = α * r`. -/
theorem polarRadialStep_dynamicLR_bounds {g : EuclideanSpace ℝ (Fin 2)} {B α r θ : ℝ}
    (hg : ‖g‖ ≤ B) (hB : 0 < B) (hr : 0 ≤ r) (hα₀ : 0 ≤ α) (hα : α < 1 / B) :
    r * (1 - α * B) ≤ polarRadialStep g (α * r) r θ ∧
      polarRadialStep g (α * r) r θ ≤ r * (1 + α * B) := by
  rw [polarRadialStep_dynamicLR_eq hg hB hr hα₀ hα]
  have habs : |Real.cos θ * g 0 + Real.sin θ * g 1| ≤ B :=
    (abs_radialDirectionalDeriv_le_norm g θ).trans hg
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  constructor
  · exact mul_le_mul_of_nonneg_left (by nlinarith) hr
  · exact mul_le_mul_of_nonneg_left (by nlinarith) hr

/-- Lower contraction bound `r * (1 - α * B) ≤ polarRadialStep g (α * r) r θ`. -/
theorem polarRadialStep_dynamicLR_ge {g : EuclideanSpace ℝ (Fin 2)} {B α r θ : ℝ}
    (hg : ‖g‖ ≤ B) (hB : 0 < B) (hr : 0 ≤ r) (hα₀ : 0 ≤ α) (hα : α < 1 / B) :
    r * (1 - α * B) ≤ polarRadialStep g (α * r) r θ :=
  (polarRadialStep_dynamicLR_bounds hg hB hr hα₀ hα).1

/-- Strict single-step positivity under dynamic learning rate `η = α * r`: whenever `0 < r` and
`0 ≤ α < 1 / B`, `0 < polarRadialStep g (α * r) r θ`. -/
theorem polarRadialStep_dynamicLR_pos {g : EuclideanSpace ℝ (Fin 2)} {B α r θ : ℝ}
    (hg : ‖g‖ ≤ B) (hB : 0 < B) (hr : 0 < r) (hα₀ : 0 ≤ α) (hα : α < 1 / B) :
    0 < polarRadialStep g (α * r) r θ := by
  have hαB : α * B < 1 := (lt_div_iff₀ hB).mp hα
  have hpos : 0 < r * (1 - α * B) := mul_pos hr (sub_pos.mpr hαB)
  exact hpos.trans_le (polarRadialStep_dynamicLR_ge hg hB hr.le hα₀ hα)

/-- All-time positivity and exponential floor for any trajectory driven by dynamic radial learning
rate `η_t = α * r_t`: if `‖g t‖ ≤ B`, `0 < B`, `0 ≤ α < 1 / B`, and `0 < r 0`, then every iterate
satisfies `(1 - α * B)^t * r 0 ≤ r t` and `0 < r t` (radial truncation never occurs). -/
theorem dynamicLR_trajectory_pos {r θ : ℕ → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin 2)} {B α : ℝ}
    (hstep : ∀ t, r (t + 1) = polarRadialStep (g t) (α * r t) (r t) (θ t))
    (hg : ∀ t, ‖g t‖ ≤ B) (hB : 0 < B) (hα₀ : 0 ≤ α) (hα : α < 1 / B) (hr₀ : 0 < r 0) :
    ∀ t : ℕ, (1 - α * B) ^ t * r 0 ≤ r t ∧ r t ≤ (1 + α * B) ^ t * r 0 ∧ 0 < r t := by
  have h1m_pos : 0 < 1 - α * B := sub_pos.mpr ((lt_div_iff₀ hB).mp hα)
  have h1p_nonneg : 0 ≤ 1 + α * B := by positivity
  intro t
  induction t with
  | zero =>
    simp [hr₀]
  | succ t ih =>
    obtain ⟨hlow_t, hhigh_t, hpos_t⟩ := ih
    obtain ⟨hstep_low, hstep_high⟩ :=
      polarRadialStep_dynamicLR_bounds (hg t) hB hpos_t.le hα₀ hα
    rw [hstep t]
    have hlow_succ :
        (1 - α * B) ^ (t + 1) * r 0 ≤ polarRadialStep (g t) (α * r t) (r t) (θ t) := by
      calc (1 - α * B) ^ (t + 1) * r 0
          = ((1 - α * B) ^ t * r 0) * (1 - α * B) := by ring
        _ ≤ r t * (1 - α * B) := mul_le_mul_of_nonneg_right hlow_t h1m_pos.le
        _ ≤ polarRadialStep (g t) (α * r t) (r t) (θ t) := hstep_low
    have hhigh_succ :
        polarRadialStep (g t) (α * r t) (r t) (θ t) ≤ (1 + α * B) ^ (t + 1) * r 0 := by
      calc polarRadialStep (g t) (α * r t) (r t) (θ t)
          ≤ r t * (1 + α * B) := hstep_high
        _ ≤ ((1 + α * B) ^ t * r 0) * (1 + α * B) :=
            mul_le_mul_of_nonneg_right hhigh_t h1p_nonneg
        _ = (1 + α * B) ^ (t + 1) * r 0 := by ring
    exact ⟨hlow_succ, hhigh_succ, (mul_pos (pow_pos h1m_pos _) hr₀).trans_le hlow_succ⟩

end LearningRateAndMomentum

end Papers.arxiv_2502_00304
