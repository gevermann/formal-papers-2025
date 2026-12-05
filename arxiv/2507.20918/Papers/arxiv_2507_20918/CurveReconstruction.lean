module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20918.WaveKinematics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Curve Reconstruction from Tangent Angle and Coordinate-Free Model Equivalences

Formalizes the reconstruction of vertically traveling flame-front curves `(x(σ), y(σ, t))` from
the tangent-angle profile `θ(σ)` and vertical wave speed `β`, their spatial/temporal kinematics
and periodicity properties, and the algebraic equivalences between the coordinate-free normal-
velocity equations and their recastings in Sections 1–4 of Sultan Aitzhan, Benjamin F. Akers,
and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Curve reconstruction and periodicity**: `curveArclengthElem`, `curveLength`,
  `reconstructX`, `reconstructY`, `reconstructX_add_two_pi`,
  `intervalIntegral_sin_comp_eq_zero_of_odd`, `reconstructY_add_two_pi`,
  `reconstructY_add_two_pi_of_odd`, `hasDerivAt_reconstructX`, `hasDerivAt_reconstructY`,
  `hasDerivAt_reconstruct_pair`, `reconstruct_arclength_sq`, `hasDerivAt_reconstructX_time`,
  `hasDerivAt_reconstructY_time`, `hasDerivAt_reconstruct_time`.
- **Coordinate-free normal-velocity residuals and PDE equivalences**: `linNormalVelRHS`,
  `nonlinNormalVelRHS`, `nonlinRecastRHS`, `nonlinRecastRHS_sub_nonlinNormalVelRHS`,
  `nonlinRecastRHS_ne_nonlinNormalVelRHS_witness`, `hasDerivAt_arclengthCurvature_second`,
  `linNormalVelRHS_eq_standingLinModel`, `linNormalVelRHS_eq_standingLinModel_of_mul_eq`,
  `nonlinNormalVelRHS_eq_standingNonLinModel`,
  `nonlinNormalVelRHS_eq_standingNonLinModel_of_mul_eq`,
  `nonlinRecastRHS_eq_nonlinModelRecast`, `nonlinRecastRHS_eq_nonlinModelRecast_of_mul_eq`,
  `flatState_benchmark`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 1: `\eqref{LinModel}` (`linNormalVelRHS`), `\eqref{NonLinModel}`
    (`nonlinNormalVelRHS`).
  - Section 2 (`\label{formulationSection}`): `\eqref{periodicity}` (`reconstructX_add_two_pi`,
    `reconstructY_add_two_pi`, `reconstructY_add_two_pi_of_odd`), `\eqref{lengthFormula}`
    (`curveArclengthElem`, `curveLength`, `curveLength_eq_four_pi_sq_div`), and reconstructed
    traveling-curve kinematics (`hasDerivAt_reconstruct_pair`, `reconstruct_arclength_sq`,
    `hasDerivAt_reconstruct_time`).
  - Section 3 and Section 4 bridges: `\eqref{NonLinModelRecast}` (`nonlinRecastRHS`,
    `nonlinRecastRHS_eq_nonlinModelRecast`), `\eqref{StandingLinModel}`
    (`linNormalVelRHS_eq_standingLinModel`), and `\eqref{StandingNonLinModel}`
    (`nonlinNormalVelRHS_eq_standingNonLinModel`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2507_20918

/-! ### 1. Curve Reconstruction and Spatial/Temporal Kinematics -/

/-- Normalized arclength element `s_σ = 2π / ∫₀^{2π} cos(θ(τ)) dτ` determined by a tangent angle
profile `θ`. -/
@[expose]
noncomputable def curveArclengthElem (θ : ℝ → ℝ) : ℝ :=
  2 * Real.pi / ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ τ)

/-- Definitional unfolding of `curveArclengthElem`. -/
theorem curveArclengthElem_def (θ : ℝ → ℝ) :
    curveArclengthElem θ = 2 * Real.pi / ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ τ) := rfl

/-- If `∫₀^{2π} cos(θ(τ)) dτ ≠ 0`, then `curveArclengthElem θ ≠ 0`. -/
theorem curveArclengthElem_ne_zero_of_integral_ne_zero {θ : ℝ → ℝ}
    (hcos : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ τ) ≠ 0) :
    curveArclengthElem θ ≠ 0 := by
  rw [curveArclengthElem_def]
  exact div_ne_zero Real.two_pi_pos.ne' hcos

/-- Curve length `L = 2π s_σ = 4π² / ∫₀^{2π} cos(θ(τ)) dτ` over one period. -/
@[expose]
noncomputable def curveLength (θ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * curveArclengthElem θ

/-- Definitional unfolding of `curveLength`. -/
theorem curveLength_def (θ : ℝ → ℝ) :
    curveLength θ = 2 * Real.pi * curveArclengthElem θ := rfl

/-- Explicit `4π² / ∫₀^{2π} cos(θ(τ)) dτ` form of `curveLength`. -/
theorem curveLength_eq_four_pi_sq_div (θ : ℝ → ℝ) :
    curveLength θ = 4 * Real.pi ^ 2 / ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ τ) := by
  rw [curveLength_def, curveArclengthElem_def]
  ring

@[simp, grind =]
theorem curveLength_div_two_pi (θ : ℝ → ℝ) :
    curveLength θ / (2 * Real.pi) = curveArclengthElem θ := by
  rw [curveLength_def, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Total period length equals the integral of the constant arclength element over `[0, 2π]`. -/
theorem curveLength_eq_integral_const (θ : ℝ → ℝ) :
    curveLength θ = ∫ _ in (0 : ℝ)..(2 * Real.pi), curveArclengthElem θ := by
  rw [curveLength_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Horizontal curve coordinate `x(σ) = s_σ ∫₀^σ cos(θ(τ)) dτ` reconstructed from `θ`. -/
@[expose]
noncomputable def reconstructX (θ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  curveArclengthElem θ * ∫ τ in (0 : ℝ)..σ, Real.cos (θ τ)

/-- Definitional unfolding of `reconstructX`. -/
theorem reconstructX_def (θ : ℝ → ℝ) (σ : ℝ) :
    reconstructX θ σ = curveArclengthElem θ * ∫ τ in (0 : ℝ)..σ, Real.cos (θ τ) := rfl

@[simp, grind =]
theorem reconstructX_zero (θ : ℝ → ℝ) : reconstructX θ 0 = 0 := by
  simp [reconstructX_def]

/-- Vertical curve coordinate `y(σ, t) = s_σ ∫₀^σ sin(θ(τ)) dτ - β t` reconstructed from `θ` and
vertical wave speed `β`. -/
@[expose]
noncomputable def reconstructY (θ : ℝ → ℝ) (β σ t : ℝ) : ℝ :=
  curveArclengthElem θ * (∫ τ in (0 : ℝ)..σ, Real.sin (θ τ)) - β * t

/-- Definitional unfolding of `reconstructY`. -/
theorem reconstructY_def (θ : ℝ → ℝ) (β σ t : ℝ) :
    reconstructY θ β σ t =
      curveArclengthElem θ * (∫ τ in (0 : ℝ)..σ, Real.sin (θ τ)) - β * t := rfl

@[simp, grind =]
theorem reconstructY_zero (θ : ℝ → ℝ) (β t : ℝ) : reconstructY θ β 0 t = -(β * t) := by
  simp [reconstructY_def]

/-- Horizontal quasi-periodicity: for continuous `2π`-periodic `θ` with
`∫₀^{2π} cos(θ(τ)) dτ ≠ 0`, `reconstructX θ (σ + 2π) = reconstructX θ σ + 2π`. -/
theorem reconstructX_add_two_pi {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_per : Function.Periodic θ (2 * Real.pi))
    (hcos : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ τ) ≠ 0) (σ : ℝ) :
    reconstructX θ (σ + 2 * Real.pi) = reconstructX θ σ + 2 * Real.pi := by
  have hf_per : Function.Periodic (fun τ ↦ Real.cos (θ τ)) (2 * Real.pi) :=
    fun τ ↦ congrArg Real.cos (hθ_per τ)
  have hf_int : ∀ t₁ t₂, IntervalIntegrable (fun τ ↦ Real.cos (θ τ)) volume t₁ t₂ :=
    fun t₁ t₂ ↦ (Real.continuous_cos.comp hθ_cont).intervalIntegrable t₁ t₂
  rw [reconstructX_def, reconstructX_def, hf_per.intervalIntegral_add_eq_add 0 σ hf_int,
    zero_add, mul_add, curveArclengthElem_def, div_mul_cancel₀ _ hcos]

/-- For a `2π`-periodic odd function `θ`, the integral `∫₀^{2π} sin(θ(τ)) dτ` vanishes. -/
theorem intervalIntegral_sin_comp_eq_zero_of_odd {θ : ℝ → ℝ}
    (hθ_per : Function.Periodic θ (2 * Real.pi)) (hθ_odd : Function.Odd θ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ τ) = 0 := by
  have hf_per : Function.Periodic (fun τ ↦ Real.sin (θ τ)) (2 * Real.pi) :=
    fun τ ↦ congrArg Real.sin (hθ_per τ)
  have hshift : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ τ) =
      ∫ τ in (-Real.pi)..Real.pi, Real.sin (θ τ) := by
    simpa [zero_add, show (-Real.pi + 2 * Real.pi) = Real.pi by ring] using
      hf_per.intervalIntegral_add_eq 0 (-Real.pi)
  have hneg : ∫ τ in (-Real.pi)..Real.pi, Real.sin (θ τ) =
      -(∫ τ in (-Real.pi)..Real.pi, Real.sin (θ τ)) := by
    calc ∫ τ in (-Real.pi)..Real.pi, Real.sin (θ τ)
        = ∫ τ in (-Real.pi)..Real.pi, -Real.sin (θ (-τ)) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [hθ_odd τ, Real.sin_neg, neg_neg]
      _ = -(∫ τ in (-Real.pi)..Real.pi, Real.sin (θ (-τ))) :=
          intervalIntegral.integral_neg
      _ = -(∫ τ in (-Real.pi)..Real.pi, Real.sin (θ τ)) := by
          rw [intervalIntegral.integral_comp_neg (f := fun τ ↦ Real.sin (θ τ))]
          simp
  rw [hshift]
  linarith

/-- Vertical periodicity: when `θ` is continuous and `2π`-periodic with
`∫₀^{2π} sin(θ(τ)) dτ = 0`, `reconstructY θ β (σ + 2π) t = reconstructY θ β σ t`. -/
theorem reconstructY_add_two_pi {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_per : Function.Periodic θ (2 * Real.pi))
    (hsin : ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ τ) = 0) (β σ t : ℝ) :
    reconstructY θ β (σ + 2 * Real.pi) t = reconstructY θ β σ t := by
  have hf_per : Function.Periodic (fun τ ↦ Real.sin (θ τ)) (2 * Real.pi) :=
    fun τ ↦ congrArg Real.sin (hθ_per τ)
  have hf_int : ∀ t₁ t₂, IntervalIntegrable (fun τ ↦ Real.sin (θ τ)) volume t₁ t₂ :=
    fun t₁ t₂ ↦ (Real.continuous_sin.comp hθ_cont).intervalIntegrable t₁ t₂
  rw [reconstructY_def, reconstructY_def, hf_per.intervalIntegral_add_eq_add 0 σ hf_int,
    zero_add, hsin, add_zero]

/-- Vertical periodicity specialized to odd `2π`-periodic continuous `θ`. -/
theorem reconstructY_add_two_pi_of_odd {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_per : Function.Periodic θ (2 * Real.pi)) (hθ_odd : Function.Odd θ) (β σ t : ℝ) :
    reconstructY θ β (σ + 2 * Real.pi) t = reconstructY θ β σ t :=
  reconstructY_add_two_pi hθ_cont hθ_per
    (intervalIntegral_sin_comp_eq_zero_of_odd hθ_per hθ_odd) β σ t

/-- Exact spatial derivative of `reconstructX θ`:
`x_σ(σ) = curveArclengthElem θ * cos(θ(σ))`. -/
theorem hasDerivAt_reconstructX {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (σ : ℝ) :
    HasDerivAt (reconstructX θ) (curveArclengthElem θ * Real.cos (θ σ)) σ := by
  have hc : Continuous (fun τ ↦ Real.cos (θ τ)) := Real.continuous_cos.comp hθ_cont
  have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 σ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 σ)) hc.continuousAt
  exact hint.const_mul (curveArclengthElem θ)

/-- Exact spatial derivative of `reconstructY θ β · t`:
`y_σ(σ, t) = curveArclengthElem θ * sin(θ(σ))`. -/
theorem hasDerivAt_reconstructY {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (β σ t : ℝ) :
    HasDerivAt (fun u ↦ reconstructY θ β u t) (curveArclengthElem θ * Real.sin (θ σ)) σ := by
  have hs : Continuous (fun τ ↦ Real.sin (θ τ)) := Real.continuous_sin.comp hθ_cont
  have hint := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 σ)
    (hs.stronglyMeasurableAtFilter volume (𝓝 σ)) hs.continuousAt
  exact (hint.const_mul (curveArclengthElem θ)).sub_const (β * t)

/-- Pointwise spatial `deriv` of `reconstructX θ`. -/
theorem deriv_reconstructX {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (σ : ℝ) :
    deriv (reconstructX θ) σ = curveArclengthElem θ * Real.cos (θ σ) :=
  (hasDerivAt_reconstructX hθ_cont σ).deriv

/-- Pointwise spatial `deriv` of `reconstructY θ β · t`. -/
theorem deriv_reconstructY {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (β σ t : ℝ) :
    deriv (fun u ↦ reconstructY θ β u t) σ = curveArclengthElem θ * Real.sin (θ σ) :=
  (hasDerivAt_reconstructY hθ_cont β σ t).deriv

/-- Exact spatial vector derivative of the reconstructed curve `(x(σ), y(σ, t))`:
`(x_σ, y_σ) = s_σ • unitTangent (θ σ)`. -/
theorem hasDerivAt_reconstruct_pair {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (β σ t : ℝ) :
    HasDerivAt (fun u ↦ (reconstructX θ u, reconstructY θ β u t))
      (curveArclengthElem θ • unitTangent (θ σ)) σ := by
  have hp := (hasDerivAt_reconstructX hθ_cont σ).prodMk (hasDerivAt_reconstructY hθ_cont β σ t)
  refine hp.congr_deriv ?_
  ext <;> simp

/-- Normalized arclength identity `x_σ^2 + y_σ^2 = (curveArclengthElem θ)^2` for the
reconstructed curve. -/
theorem reconstruct_arclength_sq {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (β σ t : ℝ) :
    deriv (reconstructX θ) σ ^ 2 + deriv (fun u ↦ reconstructY θ β u t) σ ^ 2 =
      curveArclengthElem θ ^ 2 := by
  rw [deriv_reconstructX hθ_cont σ, deriv_reconstructY hθ_cont β σ t]
  linear_combination (curveArclengthElem θ ^ 2) * Real.cos_sq_add_sin_sq (θ σ)

/-- Exact time derivative of `reconstructX θ σ` is `0`. -/
theorem hasDerivAt_reconstructX_time (θ : ℝ → ℝ) (σ t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ reconstructX θ σ) 0 t :=
  hasDerivAt_const t (reconstructX θ σ)

/-- Exact time derivative of `reconstructY θ β σ ·` is `-β`. -/
theorem hasDerivAt_reconstructY_time (θ : ℝ → ℝ) (β σ t : ℝ) :
    HasDerivAt (fun τ ↦ reconstructY θ β σ τ) (-β) t := by
  have hd : HasDerivAt (fun τ ↦ curveArclengthElem θ *
      (∫ u in (0 : ℝ)..σ, Real.sin (θ u)) - β * τ) (0 - β * 1) t :=
    (hasDerivAt_const t _).sub ((hasDerivAt_id t).const_mul β)
  simpa only [reconstructY_def, zero_sub, mul_one] using hd

/-- Exact time velocity decomposition of the reconstructed curve:
`(x_t, y_t) = (-β cos θ) • unitNormal θ + (-β sin θ) • unitTangent θ = (0, -β)`. -/
theorem hasDerivAt_reconstruct_time (θ : ℝ → ℝ) (β σ t : ℝ) :
    HasDerivAt (fun τ ↦ (reconstructX θ σ, reconstructY θ β σ τ))
      ((-β * Real.cos (θ σ)) • unitNormal (θ σ) +
        (-β * Real.sin (θ σ)) • unitTangent (θ σ)) t := by
  have hdec : (-β * Real.cos (θ σ)) • unitNormal (θ σ) +
      (-β * Real.sin (θ σ)) • unitTangent (θ σ) = (0, -β) :=
    (verticallyTraveling_velocity_iff (θ σ) β _ _).2 ⟨rfl, rfl⟩
  rw [hdec]
  exact (hasDerivAt_reconstructX_time θ σ t).prodMk (hasDerivAt_reconstructY_time θ β σ t)

/-! ### 2. Coordinate-Free Normal-Velocity Residuals and PDE Equivalences -/

/-- Pointwise linear coordinate-free normal-velocity right-hand side:
`1 + (α - 1) κ + 4 κ_{ss}`. -/
@[expose]
def linNormalVelRHS (α κ κss : ℝ) : ℝ :=
  1 + (α - 1) * κ + 4 * κss

/-- Definitional unfolding of `linNormalVelRHS`. -/
theorem linNormalVelRHS_def (α κ κss : ℝ) :
    linNormalVelRHS α κ κss = 1 + (α - 1) * κ + 4 * κss := rfl

@[simp, grind =]
theorem linNormalVelRHS_zero (α : ℝ) : linNormalVelRHS α 0 0 = 1 := by
  simp [linNormalVelRHS_def]

/-- Pointwise nonlinear coordinate-free normal-velocity right-hand side with quadratic curvature
coefficient `1 + α / 2`:
`1 + (α - 1) κ + α² (α + 3) κ_{ss} + (1 + α / 2) κ² + (2 α + 5 α² - α³ / 3) κ³`. -/
@[expose]
noncomputable def nonlinNormalVelRHS (α κ κss : ℝ) : ℝ :=
  1 + (α - 1) * κ + α ^ 2 * (α + 3) * κss + (1 + α / 2) * κ ^ 2 +
    (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ ^ 3

/-- Definitional unfolding of `nonlinNormalVelRHS`. -/
theorem nonlinNormalVelRHS_def (α κ κss : ℝ) :
    nonlinNormalVelRHS α κ κss =
      1 + (α - 1) * κ + α ^ 2 * (α + 3) * κss + (1 + α / 2) * κ ^ 2 +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ ^ 3 := rfl

@[simp, grind =]
theorem nonlinNormalVelRHS_zero (α : ℝ) : nonlinNormalVelRHS α 0 0 = 1 := by
  simp [nonlinNormalVelRHS_def]

/-- Pointwise `(1 + α² / 2)` variant of the nonlinear normal-velocity residual:
`1 + (α - 1) κ + (1 + α² / 2) κ² + (2 α + 5 α² - α³ / 3) κ³ + α² (α + 3) κ_{ss}`. -/
@[expose]
noncomputable def nonlinRecastRHS (α κ κss : ℝ) : ℝ :=
  1 + (α - 1) * κ + (1 + α ^ 2 / 2) * κ ^ 2 +
    (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ ^ 3 + α ^ 2 * (α + 3) * κss

/-- Definitional unfolding of `nonlinRecastRHS`. -/
theorem nonlinRecastRHS_def (α κ κss : ℝ) :
    nonlinRecastRHS α κ κss =
      1 + (α - 1) * κ + (1 + α ^ 2 / 2) * κ ^ 2 +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ ^ 3 + α ^ 2 * (α + 3) * κss := rfl

@[simp, grind =]
theorem nonlinRecastRHS_zero (α : ℝ) : nonlinRecastRHS α 0 0 = 1 := by
  simp [nonlinRecastRHS_def]

/-- Exact difference between `nonlinRecastRHS` (with coefficient `1 + α² / 2`) and
`nonlinNormalVelRHS` (with coefficient `1 + α / 2`). -/
theorem nonlinRecastRHS_sub_nonlinNormalVelRHS (α κ κss : ℝ) :
    nonlinRecastRHS α κ κss - nonlinNormalVelRHS α κ κss = (α ^ 2 - α) / 2 * κ ^ 2 := by
  rw [nonlinRecastRHS_def, nonlinNormalVelRHS_def]
  ring

/-- Concrete witness separating `nonlinRecastRHS` from `nonlinNormalVelRHS` (`α = 2, κ = 1`). -/
theorem nonlinRecastRHS_ne_nonlinNormalVelRHS_witness :
    nonlinRecastRHS 2 1 0 ≠ nonlinNormalVelRHS 2 1 0 := by
  rw [nonlinRecastRHS_def, nonlinNormalVelRHS_def]
  norm_num

/-- Arclength differentiation chain rule `d/ds = (1 / s_σ) d/dσ`: when `s_σ` is constant in `σ`
and `κ = θ_σ / s_σ`, the second arclength derivative `κ_{ss}` equals `θ_{σσσ} / s_σ³`. -/
theorem hasDerivAt_arclengthCurvature_second
    {θ θ' θ'' : ℝ → ℝ} {sσ σ θ''' : ℝ}
    (hθ₁ : ∀ u, HasDerivAt θ (θ' u) u)
    (hθ₂ : ∀ u, HasDerivAt θ' (θ'' u) u)
    (hθ₃ : HasDerivAt θ'' θ''' σ) :
    let κ : ℝ → ℝ := fun u ↦ deriv θ u / sσ
    let κs : ℝ → ℝ := fun u ↦ deriv κ u / sσ
    let κss : ℝ → ℝ := fun u ↦ deriv κs u / sσ
    κ σ = θ' σ / sσ ∧ κss σ = θ''' / sσ ^ 3 := by
  intro κ κs κss
  have hκ_eq : κ = fun u ↦ θ' u / sσ := funext fun u ↦ by simp only [κ, (hθ₁ u).deriv]
  have hκ'_deriv : ∀ u, HasDerivAt κ (θ'' u / sσ) u := fun u ↦ by
    rw [hκ_eq]
    exact (hθ₂ u).div_const sσ
  have hκs_eq : κs = fun u ↦ θ'' u / sσ ^ 2 := funext fun u ↦ by
    simp only [κs, (hκ'_deriv u).deriv]
    ring
  have hκs'_deriv : HasDerivAt κs (θ''' / sσ ^ 2) σ := by
    rw [hκs_eq]
    exact hθ₃.div_const (sσ ^ 2)
  refine ⟨congrFun hκ_eq σ, ?_⟩
  simp only [κss, hκs'_deriv.deriv]
  ring

/-- Equivalence of the linear coordinate-free traveling wave equation `-U = linNormalVelRHS α κ κss`
(with `U = -β cos θ`, `κ = θ_σ / s_σ`, `κ_{ss} = θ_{σσσ} / s_σ³`, `s_σ = L / (2π)`) and the
normalized-arclength linear traveling-wave equation. -/
theorem linNormalVelRHS_eq_standingLinModel {α β L θ θσ θσσσ : ℝ} :
    (let sσ := L / (2 * Real.pi);
     let U := -β * Real.cos θ;
     -U = linNormalVelRHS α (θσ / sσ) (θσσσ / sσ ^ 3)) ↔
      β * Real.cos θ =
        1 + (α - 1) * (2 * Real.pi / L) * θσ + 4 * ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ := by
  simp only [linNormalVelRHS_def]
  have h1 : θσ / (L / (2 * Real.pi)) = (2 * Real.pi / L) * θσ := by
    rw [div_div_eq_mul_div]
    ring
  have h2 : θσσσ / (L / (2 * Real.pi)) ^ 3 = ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- Equivalence of `-U = linNormalVelRHS α κ κss` and the normalized-arclength linear equation
under `sσ ≠ 0` and clearing relations `sσ * κ = θσ`, `sσ^3 * κss = θσσσ`, `L = 2π sσ`. -/
theorem linNormalVelRHS_eq_standingLinModel_of_mul_eq
    {α β L sσ θ θσ θσσσ κ κss : ℝ}
    (hsσ : sσ ≠ 0) (hL : L = 2 * Real.pi * sσ)
    (hκ : sσ * κ = θσ) (hκss : sσ ^ 3 * κss = θσσσ) :
    -(-β * Real.cos θ) = linNormalVelRHS α κ κss ↔
      β * Real.cos θ =
        1 + (α - 1) * (2 * Real.pi / L) * θσ + 4 * ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ := by
  have hκ_eq : κ = θσ / sσ := (eq_div_iff hsσ).mpr (by linarith)
  have hκss_eq : κss = θσσσ / sσ ^ 3 := (eq_div_iff (pow_ne_zero 3 hsσ)).mpr (by linarith)
  have hsσ_eq : sσ = L / (2 * Real.pi) := by
    rw [hL, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  rw [hκ_eq, hκss_eq, hsσ_eq]
  exact linNormalVelRHS_eq_standingLinModel

/-- Equivalence of the nonlinear coordinate-free traveling wave equation
`-U = nonlinNormalVelRHS α κ κss` (with `U = -β cos θ`, `κ = θ_σ / s_σ`, `κ_{ss} = θ_{σσσ} / s_σ³`,
`s_σ = L / (2π)`) and the normalized-arclength nonlinear traveling-wave equation. -/
theorem nonlinNormalVelRHS_eq_standingNonLinModel {α β L θ θσ θσσσ : ℝ} :
    (let sσ := L / (2 * Real.pi);
     let κ := θσ / sσ;
     let U := -β * Real.cos θ;
     -U = nonlinNormalVelRHS α κ (θσσσ / sσ ^ 3)) ↔
      (let κ := θσ / (L / (2 * Real.pi));
       β * Real.cos θ =
         1 + (α - 1) * (2 * Real.pi / L) * θσ +
           α ^ 2 * (α + 3) * ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ +
           (1 + α / 2) * κ ^ 2 + (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * κ ^ 3) := by
  simp only [nonlinNormalVelRHS_def]
  have h1 : θσ / (L / (2 * Real.pi)) = (2 * Real.pi / L) * θσ := by
    rw [div_div_eq_mul_div]
    ring
  have h2 : θσσσ / (L / (2 * Real.pi)) ^ 3 = ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  constructor <;> intro h
  · linear_combination h + (α - 1) * h1 + α ^ 2 * (α + 3) * h2
  · linear_combination h - (α - 1) * h1 - α ^ 2 * (α + 3) * h2

/-- Equivalence of `-U = nonlinNormalVelRHS α κ κss` and the normalized-arclength nonlinear
equation under `sσ ≠ 0`, `L = 2π sσ`, `sσ * κ = θσ`, and `sσ^3 * κss = θσσσ`. -/
theorem nonlinNormalVelRHS_eq_standingNonLinModel_of_mul_eq
    {α β L sσ θ θσ θσσσ κ κss : ℝ}
    (hsσ : sσ ≠ 0) (hL : L = 2 * Real.pi * sσ)
    (hκ : sσ * κ = θσ) (hκss : sσ ^ 3 * κss = θσσσ) :
    -(-β * Real.cos θ) = nonlinNormalVelRHS α κ κss ↔
      β * Real.cos θ =
        1 + (α - 1) * (2 * Real.pi / L) * θσ +
          α ^ 2 * (α + 3) * ((2 * Real.pi) ^ 3 / L ^ 3) * θσσσ +
          (1 + α / 2) * (θσ / (L / (2 * Real.pi))) ^ 2 +
          (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (θσ / (L / (2 * Real.pi))) ^ 3 := by
  have hκ_eq : κ = θσ / sσ := (eq_div_iff hsσ).mpr (by linarith)
  have hκss_eq : κss = θσσσ / sσ ^ 3 := (eq_div_iff (pow_ne_zero 3 hsσ)).mpr (by linarith)
  have hsσ_eq : sσ = L / (2 * Real.pi) := by
    rw [hL, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  rw [hκ_eq, hκss_eq, hsσ_eq]
  exact nonlinNormalVelRHS_eq_standingNonLinModel

/-- Equivalence of `-U = nonlinRecastRHS α (θ_σ / s_σ) (θ_{σσσ} / s_σ³)` with its expanded
power-quotient form. -/
theorem nonlinRecastRHS_eq_nonlinModelRecast {α U sσ θσ θσσσ : ℝ} :
    -U = nonlinRecastRHS α (θσ / sσ) (θσσσ / sσ ^ 3) ↔
      -U = 1 + (α - 1) * (θσ / sσ) + (1 + α ^ 2 / 2) * (θσ ^ 2 / sσ ^ 2) +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (θσ ^ 3 / sσ ^ 3) +
        α ^ 2 * (α + 3) * (θσσσ / sσ ^ 3) := by
  rw [nonlinRecastRHS_def, div_pow, div_pow]

/-- Equivalence of `-U = nonlinRecastRHS α κ κss` and its expanded power-quotient form under
`sσ ≠ 0`, `sσ * κ = θσ`, and `sσ^3 * κss = θσσσ`. -/
theorem nonlinRecastRHS_eq_nonlinModelRecast_of_mul_eq
    {α U sσ θσ θσσσ κ κss : ℝ}
    (hsσ : sσ ≠ 0) (hκ : sσ * κ = θσ) (hκss : sσ ^ 3 * κss = θσσσ) :
    -U = nonlinRecastRHS α κ κss ↔
      -U = 1 + (α - 1) * (θσ / sσ) + (1 + α ^ 2 / 2) * (θσ ^ 2 / sσ ^ 2) +
        (2 * α + 5 * α ^ 2 - α ^ 3 / 3) * (θσ ^ 3 / sσ ^ 3) +
        α ^ 2 * (α + 3) * (θσσσ / sσ ^ 3) := by
  have hκ_eq : κ = θσ / sσ := (eq_div_iff hsσ).mpr (by linarith)
  have hκss_eq : κss = θσσσ / sσ ^ 3 := (eq_div_iff (pow_ne_zero 3 hsσ)).mpr (by linarith)
  rw [hκ_eq, hκss_eq]
  exact nonlinRecastRHS_eq_nonlinModelRecast

/-! ### 3. Benchmark Sanity Theorem on the Flat Traveling Flame Front `θ = 0, β = 1` -/

/-- On the flat state `θ = 0`, the normalized arclength element is `1`. -/
@[simp]
theorem flatState_curveArclengthElem : curveArclengthElem 0 = 1 := by
  rw [curveArclengthElem_def]
  simp only [Pi.zero_apply, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]
  exact div_self Real.two_pi_pos.ne'

/-- On the flat state `θ = 0`, the curve length over one period is `2 * π`. -/
@[simp]
theorem flatState_curveLength : curveLength 0 = 2 * Real.pi := by
  rw [curveLength_def, flatState_curveArclengthElem, mul_one]

/-- On the flat state `θ = 0`, `reconstructX 0 σ = σ`. -/
@[simp]
theorem flatState_reconstructX (σ : ℝ) : reconstructX 0 σ = σ := by
  simp [reconstructX_def]

/-- On the flat state `θ = 0, β = 1`, `reconstructY 0 1 σ t = -t`. -/
@[simp]
theorem flatState_reconstructY (σ t : ℝ) : reconstructY 0 1 σ t = -t := by
  simp [reconstructY_def]

/-- Concrete benchmark sanity theorem on the flat traveling flame front `θ = 0, β = 1`: verifies
non-vacuity of the length/arclength formulas, curve reconstruction, periodicity, velocity
decomposition, and all three coordinate-free traveling-wave equations for every `α : ℝ`. -/
theorem flatState_benchmark (α σ t : ℝ) :
    curveLength 0 = 2 * Real.pi ∧
      curveArclengthElem 0 = 1 ∧
      reconstructX 0 σ = σ ∧
      reconstructY 0 1 σ t = -t ∧
      reconstructX 0 (σ + 2 * Real.pi) = reconstructX 0 σ + 2 * Real.pi ∧
      reconstructY 0 1 (σ + 2 * Real.pi) t = reconstructY 0 1 σ t ∧
      (-1 * Real.cos ((0 : ℝ → ℝ) σ)) • unitNormal 0 +
          (-1 * Real.sin ((0 : ℝ → ℝ) σ)) • unitTangent 0 = (0, -1) ∧
      (1 : ℝ) * Real.cos 0 = linNormalVelRHS α 0 0 ∧
      (1 : ℝ) * Real.cos 0 = nonlinNormalVelRHS α 0 0 ∧
      (1 : ℝ) * Real.cos 0 = nonlinRecastRHS α 0 0 := by
  refine ⟨flatState_curveLength, flatState_curveArclengthElem, flatState_reconstructX σ,
    flatState_reconstructY σ t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact (verticallyTraveling_velocity_iff 0 1 (-1 * Real.cos 0) (-1 * Real.sin 0)).2 ⟨rfl, rfl⟩
  · simp
  · simp
  · simp

end Papers.arxiv_2507_20918
