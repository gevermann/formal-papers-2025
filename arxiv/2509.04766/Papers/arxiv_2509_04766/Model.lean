module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v1),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Coupled Ecohydrological--Fire Dynamics: Model, Equilibria, and Jacobians

This module formalizes the three-component vegetation--rainfall--bushfire reaction-diffusion
system, its spatially homogeneous ODE reduction, the plant-competition extension, the
strong-interaction segregated limit, the equilibria `E₀` and `E₁`, the stability indicator `Υ`,
and the Jacobian matrices at `E₀` and `E₁` from Section 1 and Section 2 of Dipierro and
Valdinoci (`arXiv:2509.04766v1`).

## Main declarations

* `ModelParams`, `stableSampleParams`, `unstableSampleParams`: positive structural and diffusion
  parameters `(α, β, γ, δ, ε, η, ζ, c, d)` and concrete regimes from the paper.
* `odeRHS`, `IsODESolution`: spatially homogeneous ODE system (`\eqref{ODE}`).
* `IsPDESolution`, `IsLinearizedPDESolution`: three-component reaction-diffusion PDE
  (`\eqref{0dojc320yjyouj-3erfg}`) and its linearization around `E₁` on `EuclideanSpace ℝ (Fin n)`.
* `IsCompetitionPDESolution`, `IsLinearizedCompetitionPDESolution`: reaction-diffusion PDE with
  plant competition `-ℓ v Δ v` (`\eqref{NUOVO}`) and its linearization around `E₁`.
* `IsSegregatedState`, `isSegregatedState_iff`: strong-interaction segregated limit
  (`\eqref{ODEREDS}`) and component-separation characterization.
* `wStar`, `vStar`, `fStar`, `E₀`, `E₁`, `eq_E₀_or_E₁_of_odeRHS_eq_zero`: trivial and
  coexistence equilibria, positivity, and classification of nonnegative equilibria.
* `upsilon`, `upsilon_eq_wStar_formula`: stability threshold `Υ` and its algebraic relation to
  `wStar`.
* `jacobianAt`, `jacobian_E₀`, `jacobian_E₁`, `hasFDerivAt_odeRHS`: Jacobian matrix of the ODE
  vector field, explicit forms at `E₀` and `E₁` (`\eqref{JE1}`), and exact Fréchet derivative.

## Source correspondence

- Source file: `FTuring-250804.tex` (`arXiv:2509.04766v1`).
- Equations `\eqref{0dojc320yjyouj-3erfg}`, `\eqref{ODE}`, `\eqref{ODEREDS}`, `\eqref{NUOVO}`,
  and `\eqref{JE1}`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Laplacian

namespace Papers.arxiv_2509_04766

/-! ### 1. Structural and Diffusion Parameters -/

/-- Structural and diffusion parameters of the coupled vegetation--rainfall--bushfire model:
fire growth rate `α > 0`, fire extinction rate `β > 0`, rainfall rate `γ > 0`, vegetation water
uptake rate `δ > 0`, water evaporation rate `ε > 0`, fire-induced vegetation loss rate `η > 0`,
water-driven vegetation growth rate `ζ > 0`, fire diffusion rate `c > 0`, and water diffusion
rate `d > 0`. -/
@[ext]
structure ModelParams where
  /-- Fire ignition/growth proportionality factor from vegetation (`α > 0`). -/
  α : ℝ
  /-- Fire extinction proportionality factor from water (`β > 0`). -/
  β : ℝ
  /-- Constant rainfall rate (`γ > 0`). -/
  γ : ℝ
  /-- Water uptake proportionality factor by vegetation (`δ > 0`). -/
  δ : ℝ
  /-- Water evaporation rate (`ε > 0`). -/
  ε : ℝ
  /-- Vegetation decay proportionality factor from fire (`η > 0`). -/
  η : ℝ
  /-- Vegetation growth proportionality factor from water (`ζ > 0`). -/
  ζ : ℝ
  /-- Fire diffusion coefficient (`c > 0`). -/
  c : ℝ
  /-- Water diffusion coefficient (`d > 0`). -/
  d : ℝ
  /-- Positivity of `α`. -/
  hα : 0 < α
  /-- Positivity of `β`. -/
  hβ : 0 < β
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `δ`. -/
  hδ : 0 < δ
  /-- Positivity of `ε`. -/
  hε : 0 < ε
  /-- Positivity of `η`. -/
  hη : 0 < η
  /-- Positivity of `ζ`. -/
  hζ : 0 < ζ
  /-- Positivity of `c`. -/
  hc : 0 < c
  /-- Positivity of `d`. -/
  hd : 0 < d

/-- Unit structural and diffusion parameters `α = β = γ = δ = ε = η = ζ = c = d = 1`
(stable ODE regime `Υ = 1 > 0`). -/
noncomputable def stableSampleParams : ModelParams where
  α := 1
  β := 1
  γ := 1
  δ := 1
  ε := 1
  η := 1
  ζ := 1
  c := 1
  d := 1
  hα := zero_lt_one
  hβ := zero_lt_one
  hγ := zero_lt_one
  hδ := zero_lt_one
  hε := zero_lt_one
  hη := zero_lt_one
  hζ := zero_lt_one
  hc := zero_lt_one
  hd := zero_lt_one

/-- Unstable ODE parameter regime `α = 2`, `β = γ = δ = η = ζ = c = d = 1`, `ε = 1 / 10`
(yielding `Υ < 0`). -/
noncomputable def unstableSampleParams : ModelParams where
  α := 2
  β := 1
  γ := 1
  δ := 1
  ε := 1 / 10
  η := 1
  ζ := 1
  c := 1
  d := 1
  hα := by norm_num
  hβ := zero_lt_one
  hγ := zero_lt_one
  hδ := zero_lt_one
  hε := by norm_num
  hη := zero_lt_one
  hζ := zero_lt_one
  hc := zero_lt_one
  hd := zero_lt_one

/-! ### 2. Equilibria `E₀`, `E₁`, and Stability Threshold `Υ` -/

namespace ModelParams

/-- Equilibrium water availability `w_⋆ = (√(α^2 ε^2 + 4 α β δ γ) - α ε) / (2 β δ)`. -/
noncomputable def wStar (p : ModelParams) : ℝ :=
  (Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ) - p.α * p.ε) / (2 * p.β * p.δ)

/-- Definitional unfolding of `ModelParams.wStar`. -/
theorem wStar_def (p : ModelParams) :
    p.wStar =
      (Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ) - p.α * p.ε) /
        (2 * p.β * p.δ) :=
  rfl

/-- Equilibrium vegetation density `v_⋆ = β w_⋆ / α`. -/
noncomputable def vStar (p : ModelParams) : ℝ :=
  p.β * p.wStar / p.α

/-- Definitional unfolding of `ModelParams.vStar`. -/
theorem vStar_def (p : ModelParams) : p.vStar = p.β * p.wStar / p.α := rfl

/-- Equilibrium fire intensity `f_⋆ = ζ w_⋆ / η`. -/
noncomputable def fStar (p : ModelParams) : ℝ :=
  p.ζ * p.wStar / p.η

/-- Definitional unfolding of `ModelParams.fStar`. -/
theorem fStar_def (p : ModelParams) : p.fStar = p.ζ * p.wStar / p.η := rfl

/-- Trivial (bare-ground, fire-free) equilibrium `E₀ = (0, 0, γ / ε)`. -/
noncomputable def E₀ (p : ModelParams) : Fin 3 → ℝ :=
  ![0, 0, p.γ / p.ε]

/-- Definitional unfolding of `ModelParams.E₀`. -/
theorem E₀_def (p : ModelParams) : p.E₀ = ![0, 0, p.γ / p.ε] := rfl

/-- Evaluation of `ModelParams.E₀` at index `0`. -/
@[simp, grind =]
theorem E₀_zero (p : ModelParams) : p.E₀ 0 = 0 := rfl

/-- Evaluation of `ModelParams.E₀` at index `1`. -/
@[simp, grind =]
theorem E₀_one (p : ModelParams) : p.E₀ 1 = 0 := rfl

/-- Evaluation of `ModelParams.E₀` at index `2`. -/
@[simp, grind =]
theorem E₀_two (p : ModelParams) : p.E₀ 2 = p.γ / p.ε := rfl

/-- Coexistence equilibrium `E₁ = (f_⋆, v_⋆, w_⋆)`. -/
noncomputable def E₁ (p : ModelParams) : Fin 3 → ℝ :=
  ![p.fStar, p.vStar, p.wStar]

/-- Definitional unfolding of `ModelParams.E₁`. -/
theorem E₁_def (p : ModelParams) : p.E₁ = ![p.fStar, p.vStar, p.wStar] := rfl

/-- Evaluation of `ModelParams.E₁` at index `0`. -/
@[simp, grind =]
theorem E₁_zero (p : ModelParams) : p.E₁ 0 = p.fStar := rfl

/-- Evaluation of `ModelParams.E₁` at index `1`. -/
@[simp, grind =]
theorem E₁_one (p : ModelParams) : p.E₁ 1 = p.vStar := rfl

/-- Evaluation of `ModelParams.E₁` at index `2`. -/
@[simp, grind =]
theorem E₁_two (p : ModelParams) : p.E₁ 2 = p.wStar := rfl

/-- The discriminant `α^2 ε^2 + 4 α β δ γ` is strictly positive. -/
theorem discr_pos (p : ModelParams) :
    0 < p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ := by
  have h1 : 0 < p.α ^ 2 * p.ε ^ 2 := mul_pos (sq_pos_of_pos p.hα) (sq_pos_of_pos p.hε)
  have h2 : 0 < 4 * p.α * p.β * p.δ * p.γ := by
    have := p.hα; have := p.hβ; have := p.hδ; have := p.hγ
    positivity
  linarith

/-- The coexistence water equilibrium `w_⋆` is strictly positive. -/
theorem wStar_pos (p : ModelParams) : 0 < p.wStar := by
  rw [wStar_def]
  have hdiscr : p.α ^ 2 * p.ε ^ 2 < p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ := by
    have := p.hα; have := p.hβ; have := p.hδ; have := p.hγ
    linarith [show 0 < 4 * p.α * p.β * p.δ * p.γ by positivity]
  have hsqrt : p.α * p.ε < Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ) := by
    have hsq : Real.sqrt (p.α ^ 2 * p.ε ^ 2) = p.α * p.ε := by
      rw [show p.α ^ 2 * p.ε ^ 2 = (p.α * p.ε) ^ 2 by ring]
      exact Real.sqrt_sq (mul_pos p.hα p.hε).le
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (by positivity) hdiscr
  have hden : 0 < 2 * p.β * p.δ := by
    have := p.hβ; have := p.hδ; positivity
  exact div_pos (sub_pos.mpr hsqrt) hden

/-- The coexistence vegetation equilibrium `v_⋆` is strictly positive. -/
theorem vStar_pos (p : ModelParams) : 0 < p.vStar := by
  rw [vStar_def]
  exact div_pos (mul_pos p.hβ p.wStar_pos) p.hα

/-- The coexistence fire equilibrium `f_⋆` is strictly positive. -/
theorem fStar_pos (p : ModelParams) : 0 < p.fStar := by
  rw [fStar_def]
  exact div_pos (mul_pos p.hζ p.wStar_pos) p.hη

/-- Quadratic equation satisfied by `w_⋆`: `β δ w_⋆^2 + α ε w_⋆ - α γ = 0`. -/
theorem wStar_quad_eq (p : ModelParams) :
    p.β * p.δ * p.wStar ^ 2 + p.α * p.ε * p.wStar - p.α * p.γ = 0 := by
  rw [wStar_def]
  set D := p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ
  have hD : 0 ≤ D := p.discr_pos.le
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hβ0 : p.β ≠ 0 := p.hβ.ne'
  have hδ0 : p.δ ≠ 0 := p.hδ.ne'
  field_simp [hβ0, hδ0]
  linear_combination hsq

/-- Balance identity `α v_⋆ = β w_⋆`. -/
theorem alpha_mul_vStar (p : ModelParams) : p.α * p.vStar = p.β * p.wStar := by
  rw [vStar_def, mul_div_cancel₀ _ p.hα.ne']

/-- Balance identity `η f_⋆ = ζ w_⋆`. -/
theorem eta_mul_fStar (p : ModelParams) : p.η * p.fStar = p.ζ * p.wStar := by
  rw [fStar_def, mul_div_cancel₀ _ p.hη.ne']

/-- Balance identity `γ - δ v_⋆ w_⋆ - ε w_⋆ = 0`. -/
theorem water_balance_E₁ (p : ModelParams) :
    p.γ - p.δ * p.vStar * p.wStar - p.ε * p.wStar = 0 := by
  rw [vStar_def]
  have hα0 : p.α ≠ 0 := p.hα.ne'
  have hq := p.wStar_quad_eq
  field_simp [hα0]
  linarith

/-- ODE linear stability threshold
`Υ = 2 β γ (δ - α) / (√(α^2 ε^2 + 4 α β γ δ) + α ε) + ε`. -/
noncomputable def upsilon (p : ModelParams) : ℝ :=
  2 * p.β * p.γ * (p.δ - p.α) /
      (Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ) + p.α * p.ε) + p.ε

/-- Definitional unfolding of `ModelParams.upsilon`. -/
theorem upsilon_def (p : ModelParams) :
    p.upsilon =
      2 * p.β * p.γ * (p.δ - p.α) /
          (Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ) + p.α * p.ε) + p.ε :=
  rfl

/-- Positivity of the denominator `√(α^2 ε^2 + 4 α β γ δ) + α ε` in `ModelParams.upsilon`. -/
theorem upsilon_denom_pos (p : ModelParams) :
    0 < Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ) + p.α * p.ε := by
  have h1 : 0 ≤ Real.sqrt (p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ) :=
    Real.sqrt_nonneg _
  have h2 : 0 < p.α * p.ε := mul_pos p.hα p.hε
  linarith

/-- Algebraic identity relating `w_⋆` and `Υ`:
`Υ = (δ / α - 1) * β * w_⋆ + ε` (equation `\eqref{0jdocwg-21rtghb:002}`). -/
theorem upsilon_eq_wStar_formula (p : ModelParams) :
    p.upsilon = (p.δ / p.α - 1) * p.β * p.wStar + p.ε := by
  rw [upsilon_def, wStar_def]
  set D := p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ
  have hD_eq : p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ = D := by dsimp [D]; ring
  rw [hD_eq]
  have hD_nonneg : 0 ≤ D := by
    have : 0 < p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.δ * p.γ := p.discr_pos
    linarith
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hden : Real.sqrt D + p.α * p.ε ≠ 0 := p.upsilon_denom_pos.ne'
  have hα0 : p.α ≠ 0 := p.hα.ne'
  have hβ0 : p.β ≠ 0 := p.hβ.ne'
  have hδ0 : p.δ ≠ 0 := p.hδ.ne'
  field_simp [hden, hα0, hβ0, hδ0]
  have hsq' : Real.sqrt D ^ 2 = p.α ^ 2 * p.ε ^ 2 + 4 * p.α * p.β * p.γ * p.δ := hsq
  linear_combination (p.α - p.δ) * hsq'

/-- For `stableSampleParams`, `Υ = 1 > 0`. -/
theorem upsilon_stableSampleParams : stableSampleParams.upsilon = 1 := by
  rw [upsilon_def]
  simp [stableSampleParams]

/-- For `unstableSampleParams`, `Υ < 0`. -/
theorem upsilon_unstableSampleParams_neg : unstableSampleParams.upsilon < 0 := by
  rw [upsilon_def]
  have hsqrt : Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hden_pos :
      0 < Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) + 2 * (1 / 10 : ℝ) := by
    have : 0 ≤ Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) := Real.sqrt_nonneg _
    linarith
  have hden_lt :
      Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) + 2 * (1 / 10 : ℝ) < 20 := by
    linarith
  have hpos_gt :
      (1 / 10 : ℝ) <
        (2 : ℝ) /
          (Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) + 2 * (1 / 10 : ℝ)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hfrac :
      (-2 : ℝ) / (Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) + 2 * (1 / 10 : ℝ)) =
        -((2 : ℝ) /
          (Real.sqrt (2 ^ 2 * (1 / 10 : ℝ) ^ 2 + 4 * 2 * 1 * 1 * 1) + 2 * (1 / 10 : ℝ))) := by
    ring
  dsimp [unstableSampleParams]
  linarith

end ModelParams

/-! ### 3. Spatially Homogeneous ODE, Reaction-Diffusion PDEs, and Segregated Limit -/

/-- Right-hand side of the spatially homogeneous ODE system (`\eqref{ODE}`) on `(f, v, w)`:
`ḟ = f (α v - β w)`, `v̇ = v (ζ w - η f)`, `ẇ = γ - δ v w - ε w`. -/
def odeRHS (p : ModelParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * (p.α * u 1 - p.β * u 2),
    u 1 * (p.ζ * u 2 - p.η * u 0),
    p.γ - p.δ * u 1 * u 2 - p.ε * u 2]

/-- Definitional unfolding of `odeRHS`. -/
theorem odeRHS_def (p : ModelParams) (u : Fin 3 → ℝ) :
    odeRHS p u =
      ![u 0 * (p.α * u 1 - p.β * u 2),
        u 1 * (p.ζ * u 2 - p.η * u 0),
        p.γ - p.δ * u 1 * u 2 - p.ε * u 2] :=
  rfl

/-- First component of `odeRHS`. -/
@[simp, grind =]
theorem odeRHS_zero (p : ModelParams) (u : Fin 3 → ℝ) :
    odeRHS p u 0 = u 0 * (p.α * u 1 - p.β * u 2) :=
  rfl

/-- Second component of `odeRHS`. -/
@[simp, grind =]
theorem odeRHS_one (p : ModelParams) (u : Fin 3 → ℝ) :
    odeRHS p u 1 = u 1 * (p.ζ * u 2 - p.η * u 0) :=
  rfl

/-- Third component of `odeRHS`. -/
@[simp, grind =]
theorem odeRHS_two (p : ModelParams) (u : Fin 3 → ℝ) :
    odeRHS p u 2 = p.γ - p.δ * u 1 * u 2 - p.ε * u 2 :=
  rfl

/-- A trajectory `u : ℝ → Fin 3 → ℝ` solves the homogeneous ODE system (`\eqref{ODE}`). -/
def IsODESolution (p : ModelParams) (u : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (odeRHS p (u t)) t

/-- Definitional unfolding of `IsODESolution`. -/
theorem isODESolution_def (p : ModelParams) (u : ℝ → Fin 3 → ℝ) :
    IsODESolution p u = ∀ t : ℝ, HasDerivAt u (odeRHS p (u t)) t :=
  rfl

/-- Characterization of `IsODESolution`. -/
@[grind =]
theorem isODESolution_iff (p : ModelParams) (u : ℝ → Fin 3 → ℝ) :
    IsODESolution p u ↔ ∀ t : ℝ, HasDerivAt u (odeRHS p (u t)) t :=
  Iff.rfl

/-- The trivial state `E₀` is an equilibrium of `odeRHS`. -/
theorem odeRHS_E₀ (p : ModelParams) : odeRHS p p.E₀ = 0 := by
  ext i
  fin_cases i
  · simp [odeRHS_zero]
  · simp [odeRHS_one]
  · simp [odeRHS_two, mul_div_cancel₀ _ p.hε.ne']

/-- The coexistence state `E₁` is an equilibrium of `odeRHS`. -/
theorem odeRHS_E₁ (p : ModelParams) : odeRHS p p.E₁ = 0 := by
  ext i
  fin_cases i
  · simp [odeRHS_zero, p.alpha_mul_vStar]
  · simp [odeRHS_one, p.eta_mul_fStar]
  · simp [odeRHS_two, p.water_balance_E₁]

/-- Classification of equilibria of `odeRHS` with nonnegative vegetation density:
every zero `u` of `odeRHS p` satisfying `0 ≤ u 1` equals either `E₀` or `E₁`. -/
theorem eq_E₀_or_E₁_of_odeRHS_eq_zero (p : ModelParams) {u : Fin 3 → ℝ}
    (hu : odeRHS p u = 0) (hv : 0 ≤ u 1) :
    u = p.E₀ ∨ u = p.E₁ := by
  have h0 : u 0 * (p.α * u 1 - p.β * u 2) = 0 := congrFun hu 0
  have h1 : u 1 * (p.ζ * u 2 - p.η * u 0) = 0 := congrFun hu 1
  have h2 : p.γ - p.δ * u 1 * u 2 - p.ε * u 2 = 0 := congrFun hu 2
  rcases mul_eq_zero.mp h0 with hf0 | hbal0
  · have hv0 : u 1 = 0 := by
      rcases mul_eq_zero.mp h1 with hv0 | hbal1
      · exact hv0
      · exfalso
        have hζw : p.ζ * u 2 = 0 := by
          have : p.ζ * u 2 - p.η * 0 = 0 := by rwa [hf0] at hbal1
          linarith
        have hw0 : u 2 = 0 := (mul_eq_zero.mp hζw).resolve_left p.hζ.ne'
        have hγ0 : p.γ = 0 := by
          have : p.γ - p.δ * u 1 * 0 - p.ε * 0 = 0 := by rwa [hw0] at h2
          linarith
        linarith [p.hγ]
    have hεw : p.ε * u 2 = p.γ := by
      have : p.γ - p.δ * 0 * u 2 - p.ε * u 2 = 0 := by rwa [hv0] at h2
      linarith
    have hw : u 2 = p.γ / p.ε := (eq_div_iff p.hε.ne').mpr (by linarith)
    left
    ext i
    fin_cases i <;> simp [hf0, hv0, hw]
  · have hv_ne : u 1 ≠ 0 := by
      intro hv0
      have hβw : p.β * u 2 = 0 := by
        have : p.α * 0 - p.β * u 2 = 0 := by rwa [hv0] at hbal0
        linarith
      have hw0 : u 2 = 0 := (mul_eq_zero.mp hβw).resolve_left p.hβ.ne'
      have hγ0 : p.γ = 0 := by
        have : p.γ - p.δ * 0 * 0 - p.ε * 0 = 0 := by rwa [hv0, hw0] at h2
        linarith
      linarith [p.hγ]
    have hbal1 : p.ζ * u 2 - p.η * u 0 = 0 := (mul_eq_zero.mp h1).resolve_left hv_ne
    have hv_eq : u 1 = p.β * u 2 / p.α := by
      rw [eq_div_iff p.hα.ne']
      linarith [hbal0]
    have hf_eq : u 0 = p.ζ * u 2 / p.η := by
      rw [eq_div_iff p.hη.ne']
      linarith [hbal1]
    have hw_pos : 0 < u 2 := by
      have hv_pos : 0 < u 1 := lt_of_le_of_ne hv (Ne.symm hv_ne)
      have hprod : 0 < p.β * u 2 := by linarith [mul_pos p.hα hv_pos, hbal0]
      exact pos_of_mul_pos_right hprod p.hβ.le
    have hquad : p.β * p.δ * u 2 ^ 2 + p.α * p.ε * u 2 - p.α * p.γ = 0 := by
      rw [hv_eq] at h2
      have hα0 : p.α ≠ 0 := p.hα.ne'
      field_simp [hα0] at h2
      linarith
    have hdiff : (u 2 - p.wStar) * (p.β * p.δ * (u 2 + p.wStar) + p.α * p.ε) = 0 := by
      linear_combination hquad - p.wStar_quad_eq
    have hpos_fac : 0 < p.β * p.δ * (u 2 + p.wStar) + p.α * p.ε := by
      have := p.hβ; have := p.hδ; have := p.hα; have := p.hε; have := p.wStar_pos
      positivity
    have hw_eq : u 2 = p.wStar := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos_fac.ne')
    right
    ext i
    fin_cases i
    · simp [hf_eq, hw_eq, ModelParams.fStar_def]
    · simp [hv_eq, hw_eq, ModelParams.vStar_def]
    · simp [hw_eq]

/-- Classical solution predicate for the three-component reaction-diffusion PDE system
(`\eqref{0dojc320yjyouj-3erfg}`) on `EuclideanSpace ℝ (Fin n)`:
`∂_t f = f(α v - β w) + c Δ f`, `∂_t v = v(ζ w - η f)`, `∂_t w = γ - δ v w - ε w + d Δ w`,
with `C²` spatial regularity on the diffused components `f` and `w`. -/
def IsPDESolution {n : ℕ} (p : ModelParams)
    (f v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt (f x) (f x t * (p.α * v x t - p.β * w x t) + p.c * Δ (fun y ↦ f y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ f y t) x ∧
    HasDerivAt (v x) (v x t * (p.ζ * w x t - p.η * f x t)) t ∧
    HasDerivAt (w x)
      (p.γ - p.δ * v x t * w x t - p.ε * w x t + p.d * Δ (fun y ↦ w y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ w y t) x

/-- Linearization of the reaction-diffusion PDE (`\eqref{0dojc320yjyouj-3erfg}`) around the
coexistence equilibrium `E₁ = (f_⋆, v_⋆, w_⋆)`:
`∂_t (f - f_⋆) = f_⋆(α(v - v_⋆) - β(w - w_⋆)) + c Δ f`,
`∂_t (v - v_⋆) = v_⋆(ζ(w - w_⋆) - η(f - f_⋆))`,
`∂_t (w - w_⋆) = -δ v_⋆(w - w_⋆) - δ w_⋆(v - v_⋆) - ε(w - w_⋆) + d Δ w`,
with `C²` spatial regularity on the diffused components `f` and `w`. -/
def IsLinearizedPDESolution {n : ℕ} (p : ModelParams)
    (f v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt (f x)
      (p.fStar * (p.α * (v x t - p.vStar) - p.β * (w x t - p.wStar)) +
        p.c * Δ (fun y ↦ f y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ f y t) x ∧
    HasDerivAt (v x)
      (p.vStar * (p.ζ * (w x t - p.wStar) - p.η * (f x t - p.fStar))) t ∧
    HasDerivAt (w x)
      (-p.δ * p.vStar * (w x t - p.wStar) - p.δ * p.wStar * (v x t - p.vStar) -
        p.ε * (w x t - p.wStar) + p.d * Δ (fun y ↦ w y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ w y t) x

/-- Classical solution predicate for the plant-competition reaction-diffusion PDE system
(`\eqref{NUOVO}`) with competition parameter `ℓ : ℝ`:
`∂_t v = v(ζ w - η f) - ℓ v Δ v`, with `C²` spatial regularity on `f`, `v`, and `w`. -/
def IsCompetitionPDESolution {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    (f v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt (f x) (f x t * (p.α * v x t - p.β * w x t) + p.c * Δ (fun y ↦ f y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ f y t) x ∧
    HasDerivAt (v x)
      (v x t * (p.ζ * w x t - p.η * f x t) - ℓ * v x t * Δ (fun y ↦ v y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
    HasDerivAt (w x)
      (p.γ - p.δ * v x t * w x t - p.ε * w x t + p.d * Δ (fun y ↦ w y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ w y t) x

/-- Linearization of the plant-competition PDE (`\eqref{NUOVO}`) around `E₁`:
`∂_t v = v_⋆(ζ(w - w_⋆) - η(f - f_⋆)) - ℓ v_⋆ Δ v`, with `C²` spatial regularity on `f`, `v`,
and `w`. -/
def IsLinearizedCompetitionPDESolution {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    (f v w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt (f x)
      (p.fStar * (p.α * (v x t - p.vStar) - p.β * (w x t - p.wStar)) +
        p.c * Δ (fun y ↦ f y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ f y t) x ∧
    HasDerivAt (v x)
      (p.vStar * (p.ζ * (w x t - p.wStar) - p.η * (f x t - p.fStar)) -
        ℓ * p.vStar * Δ (fun y ↦ v y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
    HasDerivAt (w x)
      (-p.δ * p.vStar * (w x t - p.wStar) - p.δ * p.wStar * (v x t - p.vStar) -
        p.ε * (w x t - p.wStar) + p.d * Δ (fun y ↦ w y t) x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ w y t) x

/-- The spatially homogeneous trivial equilibrium `E₀` is a classical solution of
`IsPDESolution`. -/
theorem isPDESolution_E₀ {n : ℕ} (p : ModelParams) :
    IsPDESolution (n := n) p (fun _ _ ↦ p.E₀ 0) (fun _ _ ↦ p.E₀ 1) (fun _ _ ↦ p.E₀ 2) := by
  intro x t
  refine ⟨?_, contDiffAt_const, ?_, ?_, contDiffAt_const⟩
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t (p.E₀ 0)
  · simpa using hasDerivAt_const t (p.E₀ 1)
  · simpa [InnerProductSpace.laplacian_const, mul_div_cancel₀ _ p.hε.ne'] using
      hasDerivAt_const t (p.E₀ 2)

/-- The spatially homogeneous coexistence equilibrium `E₁` is a classical solution of
`IsPDESolution`. -/
theorem isPDESolution_E₁ {n : ℕ} (p : ModelParams) :
    IsPDESolution (n := n) p (fun _ _ ↦ p.fStar) (fun _ _ ↦ p.vStar) (fun _ _ ↦ p.wStar) := by
  intro x t
  refine ⟨?_, contDiffAt_const, ?_, ?_, contDiffAt_const⟩
  · simpa [InnerProductSpace.laplacian_const, p.alpha_mul_vStar] using hasDerivAt_const t p.fStar
  · simpa [p.eta_mul_fStar] using hasDerivAt_const t p.vStar
  · simpa [InnerProductSpace.laplacian_const, p.water_balance_E₁] using hasDerivAt_const t p.wStar

/-- The constant state `E₁` is a classical solution of `IsLinearizedPDESolution`. -/
theorem isLinearizedPDESolution_E₁ {n : ℕ} (p : ModelParams) :
    IsLinearizedPDESolution (n := n) p
      (fun _ _ ↦ p.fStar) (fun _ _ ↦ p.vStar) (fun _ _ ↦ p.wStar) := by
  intro x t
  refine ⟨?_, contDiffAt_const, ?_, ?_, contDiffAt_const⟩
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t p.fStar
  · simpa using hasDerivAt_const t p.vStar
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t p.wStar

/-- The constant state `E₁` is a classical solution of `IsCompetitionPDESolution`. -/
theorem isCompetitionPDESolution_E₁ {n : ℕ} (p : ModelParams) (ℓ : ℝ) :
    IsCompetitionPDESolution (n := n) p ℓ
      (fun _ _ ↦ p.fStar) (fun _ _ ↦ p.vStar) (fun _ _ ↦ p.wStar) := by
  intro x t
  refine ⟨?_, contDiffAt_const, ?_, contDiffAt_const, ?_, contDiffAt_const⟩
  · simpa [InnerProductSpace.laplacian_const, p.alpha_mul_vStar] using hasDerivAt_const t p.fStar
  · simpa [InnerProductSpace.laplacian_const, p.eta_mul_fStar] using hasDerivAt_const t p.vStar
  · simpa [InnerProductSpace.laplacian_const, p.water_balance_E₁] using hasDerivAt_const t p.wStar

/-- The constant state `E₁` is a classical solution of `IsLinearizedCompetitionPDESolution`. -/
theorem isLinearizedCompetitionPDESolution_E₁ {n : ℕ} (p : ModelParams) (ℓ : ℝ) :
    IsLinearizedCompetitionPDESolution (n := n) p ℓ
      (fun _ _ ↦ p.fStar) (fun _ _ ↦ p.vStar) (fun _ _ ↦ p.wStar) := by
  intro x t
  refine ⟨?_, contDiffAt_const, ?_, contDiffAt_const, ?_, contDiffAt_const⟩
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t p.fStar
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t p.vStar
  · simpa [InnerProductSpace.laplacian_const] using hasDerivAt_const t p.wStar

/-- Strong-interaction segregated equilibrium condition (`\eqref{ODEREDS}`):
`f(v - w) = 0`, `v(w - f) = 0`, and `v w = 0`. -/
def IsSegregatedState (f v w : ℝ) : Prop :=
  f * (v - w) = 0 ∧ v * (w - f) = 0 ∧ v * w = 0

/-- Definitional unfolding of `IsSegregatedState`. -/
theorem isSegregatedState_def (f v w : ℝ) :
    IsSegregatedState f v w = (f * (v - w) = 0 ∧ v * (w - f) = 0 ∧ v * w = 0) :=
  rfl

/-- Characterization of `IsSegregatedState` (`\eqref{ODEREDS}`): at least two of the three
components `(f, v, w)` must vanish. -/
@[simp, grind =]
theorem isSegregatedState_iff (f v w : ℝ) :
    IsSegregatedState f v w ↔ (v = 0 ∧ w = 0) ∨ (f = 0 ∧ w = 0) ∨ (f = 0 ∧ v = 0) := by
  rw [isSegregatedState_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases mul_eq_zero.mp h3 with hv | hw
    · have hfw : f * w = 0 := by linear_combination -h1 + f * hv
      rcases mul_eq_zero.mp hfw with hf | hw2
      · exact Or.inr (Or.inr ⟨hf, hv⟩)
      · exact Or.inl ⟨hv, hw2⟩
    · have hvf : v * f = 0 := by linear_combination -h2 + v * hw
      rcases mul_eq_zero.mp hvf with hv2 | hf
      · exact Or.inl ⟨hv2, hw⟩
      · exact Or.inr (Or.inl ⟨hf, hw⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### 4. Jacobian Matrix of the Homogeneous ODE System -/

/-- Jacobian matrix `J(f, v, w)` of `odeRHS p` at `(f, v, w)` (Section 2). -/
def jacobianAt (p : ModelParams) (f v w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.α * v - p.β * w
    | 0, 1 => p.α * f
    | 0, 2 => -p.β * f
    | 1, 0 => -p.η * v
    | 1, 1 => p.ζ * w - p.η * f
    | 1, 2 => p.ζ * v
    | 2, 0 => 0
    | 2, 1 => -p.δ * w
    | 2, 2 => -p.δ * v - p.ε

/-- Definitional unfolding of `jacobianAt`. -/
theorem jacobianAt_def (p : ModelParams) (f v w : ℝ) :
    jacobianAt p f v w =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => p.α * v - p.β * w
        | 0, 1 => p.α * f
        | 0, 2 => -p.β * f
        | 1, 0 => -p.η * v
        | 1, 1 => p.ζ * w - p.η * f
        | 1, 2 => p.ζ * v
        | 2, 0 => 0
        | 2, 1 => -p.δ * w
        | 2, 2 => -p.δ * v - p.ε :=
  rfl

/-- `jacobianAt p (u 0) (u 1) (u 2)` is the exact Fréchet derivative of `odeRHS p` at `u`. -/
theorem hasFDerivAt_odeRHS (p : ModelParams) (u : Fin 3 → ℝ) :
    HasFDerivAt (odeRHS p)
      (LinearMap.toContinuousLinearMap (jacobianAt p (u 0) (u 1) (u 2)).mulVecLin) u := by
  let pr0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let pr1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let pr2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hc0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) pr0 u := pr0.hasFDerivAt
  have hc1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) pr1 u := pr1.hasFDerivAt
  have hc2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) pr2 u := pr2.hasFDerivAt
  have hd0 :
      HasFDerivAt (fun x : Fin 3 → ℝ ↦ odeRHS p x 0)
        (p.α • (u 0 • pr1 + u 1 • pr0) - p.β • (u 0 • pr2 + u 2 • pr0)) u := by
    convert ((hc0.mul hc1).const_mul p.α).sub ((hc0.mul hc2).const_mul p.β) using 1
    ext x
    simp [odeRHS_zero]
    ring
  have hd1 :
      HasFDerivAt (fun x : Fin 3 → ℝ ↦ odeRHS p x 1)
        (p.ζ • (u 1 • pr2 + u 2 • pr1) - p.η • (u 1 • pr0 + u 0 • pr1)) u := by
    convert ((hc1.mul hc2).const_mul p.ζ).sub ((hc1.mul hc0).const_mul p.η) using 1
    ext x
    simp [odeRHS_one]
    ring
  have hd2 :
      HasFDerivAt (fun x : Fin 3 → ℝ ↦ odeRHS p x 2)
        ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ) - p.δ • (u 1 • pr2 + u 2 • pr1) - p.ε • pr2) u := by
    convert ((hasFDerivAt_const p.γ u).sub ((hc1.mul hc2).const_mul p.δ)).sub
      (hc2.const_mul p.ε) using 1
    ext x
    simp [odeRHS_two]
    ring
  have hpi :
      HasFDerivAt (odeRHS p)
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => p.α • (u 0 • pr1 + u 1 • pr0) - p.β • (u 0 • pr2 + u 2 • pr0)
          | 1 => p.ζ • (u 1 • pr2 + u 2 • pr1) - p.η • (u 1 • pr0 + u 0 • pr1)
          | 2 => (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) - p.δ • (u 1 • pr2 + u 2 • pr1) - p.ε • pr2) u :=
    hasFDerivAt_pi.mpr fun i : Fin 3 ↦ by
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
  refine hpi.congr_fderiv ?_
  ext (h : Fin 3 → ℝ) (i : Fin 3)
  fin_cases i <;>
    simp [pr0, pr1, pr2, jacobianAt_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

namespace ModelParams

/-- Jacobian matrix `J(E₀)` of `odeRHS` at the trivial equilibrium `E₀ = (0, 0, γ / ε)`. -/
noncomputable def jacobian_E₀ (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  jacobianAt p (p.E₀ 0) (p.E₀ 1) (p.E₀ 2)

/-- Explicit formula for `J(E₀)` (Section 2). -/
theorem jacobian_E₀_eq (p : ModelParams) :
    p.jacobian_E₀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -p.β * p.γ / p.ε
        | 1, 1 => p.γ * p.ζ / p.ε
        | 2, 1 => -p.δ * p.γ / p.ε
        | 2, 2 => -p.ε
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian_E₀, jacobianAt_def, div_eq_mul_inv] <;>
    ring

/-- Jacobian matrix `J(E₁)` of `odeRHS` at the coexistence equilibrium `E₁ = (f_⋆, v_⋆, w_⋆)`. -/
noncomputable def jacobian_E₁ (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  jacobianAt p p.fStar p.vStar p.wStar

/-- Explicit formula for `J(E₁)` (`\eqref{JE1}`). -/
theorem jacobian_E₁_eq (p : ModelParams) :
    p.jacobian_E₁ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => p.α * p.fStar
        | 0, 2 => -p.β * p.fStar
        | 1, 0 => -p.η * p.vStar
        | 1, 2 => p.ζ * p.vStar
        | 2, 1 => -p.δ * p.wStar
        | 2, 2 => -p.δ * p.vStar - p.ε
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian_E₁, jacobianAt_def, p.alpha_mul_vStar, p.eta_mul_fStar]

end ModelParams

end Papers.arxiv_2509_04766
