module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, Michael Redle, Manuel
   Torrilhon, "Moment Approximations to Magnetic Rotating Shallow Flows", arXiv:2511.23153,
   https://arxiv.org/abs/2511.23153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertically Resolved Magnetic Rotating Shallow Water Reference Model

This module formalizes the derivation of the vertically resolved magnetic rotating shallow water
(MRSW) reference system from the incompressible ideal MHD equations via the vertical coordinate
mapping `z = ζ * h + Z`, together with:

1. Vertical coordinate transformation and differential operator mapping rules;
2. Depth-integrated mass balance and magnetic divergence-free equations;
3. Magneto-hydrostatic pressure simplification, vertical coupling operators `hω` and `hC`, and
   mapped horizontal momentum and Faraday equations (including the Faraday cancellation);
4. Integral vertical coupling representations `hOmegaInt` and `hCInt`, divergence relations,
   constant-profile reduction, vertical coupling integrals, and the sign-error counterexample for
   the integrated magnetic vertical coupling identity;
5. Evolution equation for the magnetic gradient `B = (hb)_y` in the 2-D reference system;
6. Dimensionless shallow-flow scaling, leading-order magneto-hydrostatic pressure integration,
   and the counterexample for the missing square root in the printed Froude number formula.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2511_23153

open MeasureTheory intervalIntegral

public section

/-! ### 1. Vertical coordinate mapping and differential operator rules -/

/-- The physical vertical coordinate `z = ζ * h + Z` for normalized height `ζ ∈ [0, 1]`, fluid
thickness `h`, and bottom topography `Z`. -/
def verticalCoord (h Z ζ : ℝ) : ℝ := ζ * h + Z

theorem verticalCoord_def : verticalCoord = fun h Z ζ ↦ ζ * h + Z := by rfl

@[simp]
theorem verticalCoord_apply (h Z ζ : ℝ) : verticalCoord h Z ζ = ζ * h + Z := by rfl

theorem verticalCoord_zero (h Z : ℝ) : verticalCoord h Z 0 = Z := by
  simp [verticalCoord_apply]

theorem verticalCoord_one (h Z : ℝ) : verticalCoord h Z 1 = h + Z := by
  simp [verticalCoord_apply]

/-- Mapping `ζ = (z - Z) / h` back through `verticalCoord` recovers `z` whenever `h ≠ 0`. -/
theorem verticalCoord_inv {h Z z : ℝ} (hh : h ≠ 0) : verticalCoord h Z ((z - Z) / h) = z := by
  rw [verticalCoord_apply, div_mul_cancel₀ _ hh, sub_add_cancel]

/-- Recovering the normalized vertical coordinate `ζ = (z - Z) / h` from `verticalCoord h Z ζ`. -/
theorem verticalCoord_left_inv {h Z ζ : ℝ} (hh : h ≠ 0) :
    (verticalCoord h Z ζ - Z) / h = ζ := by
  rw [verticalCoord_apply, add_sub_cancel_right, mul_div_cancel_right₀ _ hh]

/-- A field `ψ(s, z)` pulled back to the normalized vertical coordinate `ζ` along
`z = ζ * h(s) + Z(s)`. -/
def mappedField (ψ : ℝ → ℝ → ℝ) (h Z : ℝ → ℝ) (s ζ : ℝ) : ℝ :=
  ψ s (verticalCoord (h s) (Z s) ζ)

theorem mappedField_def :
    mappedField = fun ψ h Z s ζ ↦ ψ s (verticalCoord (h s) (Z s) ζ) := by rfl

@[simp]
theorem mappedField_apply (ψ : ℝ → ℝ → ℝ) (h Z : ℝ → ℝ) (s ζ : ℝ) :
    mappedField ψ h Z s ζ = ψ s (ζ * h s + Z s) := by rfl

/-- The `ζ`-derivative of the vertical coordinate map `ξ ↦ ξ * h + Z` is `h`. -/
theorem hasDerivAt_verticalCoord_zeta (h Z ζ : ℝ) :
    HasDerivAt (fun ξ ↦ verticalCoord h Z ξ) h ζ := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ ξ * h + Z) (1 * h) ζ :=
    ((hasDerivAt_id ζ).mul_const h).add_const Z
  rw [one_mul] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by simp [verticalCoord_apply])

/-- The `s`-derivative of `τ ↦ ζ * h(τ) + Z(τ)` is `ζ * h_s + Z_s`. -/
theorem hasDerivAt_verticalCoord_param {h Z : ℝ → ℝ} {s ζ h_s Z_s : ℝ}
    (hh : HasDerivAt h h_s s) (hZ : HasDerivAt Z Z_s s) :
    HasDerivAt (fun τ ↦ verticalCoord (h τ) (Z τ) ζ) (ζ * h_s + Z_s) s :=
  ((hh.const_mul ζ).add hZ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [verticalCoord_apply])

/-- Vertical differential operator rule `h * ψ_z = ψ̃_ζ` for a single-variable profile `ψ(z)`. -/
theorem hasDerivAt_mappedField_zeta {ψ : ℝ → ℝ} {h Z ζ ψ_z : ℝ}
    (hψ : HasDerivAt ψ ψ_z (verticalCoord h Z ζ)) :
    HasDerivAt (fun ξ ↦ ψ (verticalCoord h Z ξ)) (h * ψ_z) ζ := by
  have hc := hψ.comp ζ (hasDerivAt_verticalCoord_zeta h Z ζ)
  rw [mul_comm] at hc
  exact hc

/-- Vertical differential operator rule `h(s) * ψ_z = (mappedField ψ h Z s)_ζ`. -/
theorem deriv_mapped_vertical {ψ : ℝ → ℝ → ℝ} {h Z : ℝ → ℝ} {s ζ ψ_z : ℝ}
    (hψ : HasDerivAt (ψ s) ψ_z (verticalCoord (h s) (Z s) ζ)) :
    HasDerivAt (mappedField ψ h Z s) (h s * ψ_z) ζ :=
  hasDerivAt_mappedField_zeta hψ

/-- Product rule for the `s`-derivative of `h(s) * ψ̃(s, ζ)`. -/
theorem hasDerivAt_mul_mappedField {ψ : ℝ → ℝ → ℝ} {h Z : ℝ → ℝ} {s ζ h_s Z_s ψ_s ψ_z : ℝ}
    (hh : HasDerivAt h h_s s)
    (hψ_s : HasDerivAt (fun τ ↦ mappedField ψ h Z τ ζ) (ψ_s + (ζ * h_s + Z_s) * ψ_z) s) :
    HasDerivAt (fun τ ↦ h τ * mappedField ψ h Z τ ζ)
      (h_s * mappedField ψ h Z s ζ + h s * (ψ_s + (ζ * h_s + Z_s) * ψ_z)) s :=
  hh.mul hψ_s

/-- Product rule for the `ζ`-derivative of `(ζ * h_s + Z_s) * ψ̃(s, ζ)`. -/
theorem hasDerivAt_coordDeriv_mul_mappedField {ψ : ℝ → ℝ → ℝ} {h Z : ℝ → ℝ}
    {s ζ h_s Z_s ψ_z : ℝ} (hψ_z : HasDerivAt (mappedField ψ h Z s) (h s * ψ_z) ζ) :
    HasDerivAt (fun ξ ↦ (ξ * h_s + Z_s) * mappedField ψ h Z s ξ)
      (h_s * mappedField ψ h Z s ζ + (ζ * h_s + Z_s) * (h s * ψ_z)) ζ := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * h_s + Z_s) h_s ζ := by
    simpa using ((hasDerivAt_id ζ).mul_const h_s).add_const Z_s
  exact hlin.mul hψ_z

/-- Horizontal/temporal differential operator identity
`(h * ψ̃)_s - [(ζ * h + Z)_s * ψ̃]_ζ = h * ψ_s`, together with the `HasDerivAt` witnesses for each
term. -/
theorem mapped_operator_identity {ψ : ℝ → ℝ → ℝ} {h Z : ℝ → ℝ} {s ζ h_s Z_s ψ_s ψ_z : ℝ}
    (hh : HasDerivAt h h_s s) (hZ : HasDerivAt Z Z_s s)
    (hψ_s : HasDerivAt (fun τ ↦ mappedField ψ h Z τ ζ) (ψ_s + (ζ * h_s + Z_s) * ψ_z) s)
    (hψ_z : HasDerivAt (mappedField ψ h Z s) (h s * ψ_z) ζ) :
    HasDerivAt (fun τ ↦ verticalCoord (h τ) (Z τ) ζ) (ζ * h_s + Z_s) s ∧
    HasDerivAt (fun τ ↦ h τ * mappedField ψ h Z τ ζ)
      (h_s * mappedField ψ h Z s ζ + h s * (ψ_s + (ζ * h_s + Z_s) * ψ_z)) s ∧
    HasDerivAt (fun ξ ↦ (ξ * h_s + Z_s) * mappedField ψ h Z s ξ)
      (h_s * mappedField ψ h Z s ζ + (ζ * h_s + Z_s) * (h s * ψ_z)) ζ ∧
    (h_s * mappedField ψ h Z s ζ + h s * (ψ_s + (ζ * h_s + Z_s) * ψ_z)) -
      (h_s * mappedField ψ h Z s ζ + (ζ * h_s + Z_s) * (h s * ψ_z)) = h s * ψ_s := by
  refine ⟨hasDerivAt_verticalCoord_param hh hZ, hasDerivAt_mul_mappedField hh hψ_s,
    hasDerivAt_coordDeriv_mul_mappedField hψ_z, by ring⟩

/-! ### 2. Mass balance and magnetic divergence-free mapping -/

private theorem integral_mapped_div_aux {w u v w_z flux_z fx fy : ℝ → ℝ}
    {h_x Z_x h_y Z_y ζ : ℝ}
    (hw : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, HasDerivAt w (w_z ξ) ξ)
    (hflux : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ,
      HasDerivAt (fun τ ↦ (τ * h_x + Z_x) * u τ + (τ * h_y + Z_y) * v τ) (flux_z ξ) ξ)
    (hdiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, w_z ξ = flux_z ξ - fx ξ - fy ξ)
    (hfx : IntervalIntegrable fx volume 0 ζ)
    (hfy : IntervalIntegrable fy volume 0 ζ) :
    (w ζ - ((ζ * h_x + Z_x) * u ζ + (ζ * h_y + Z_y) * v ζ)) -
      (w 0 - (Z_x * u 0 + Z_y * v 0)) =
      -(∫ τ in (0 : ℝ)..ζ, fx τ) - (∫ τ in (0 : ℝ)..ζ, fy τ) := by
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ,
      HasDerivAt (fun τ ↦ w τ - ((τ * h_x + Z_x) * u τ + (τ * h_y + Z_y) * v τ))
        (-fx ξ - fy ξ) ξ := by
    intro ξ hξ
    have hsub := (hw ξ hξ).sub (hflux ξ hξ)
    have hval : w_z ξ - flux_z ξ = -fx ξ - fy ξ := by linarith [hdiv ξ hξ]
    rwa [hval] at hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfx.neg.sub hfy)
  have hsplit : (∫ ξ in (0 : ℝ)..ζ, (-fx ξ - fy ξ)) =
      -(∫ τ in (0 : ℝ)..ζ, fx τ) - (∫ τ in (0 : ℝ)..ζ, fy τ) := by
    rw [intervalIntegral.integral_sub (f := fun ξ ↦ -fx ξ) hfx.neg hfy,
      intervalIntegral.integral_neg]
  have h0 : (0 * h_x + Z_x) * u 0 + (0 * h_y + Z_y) * v 0 = Z_x * u 0 + Z_y * v 0 := by ring
  linarith

/-- Depth-averaged fluid height balance derived by integrating the mapped incompressibility
equation over `[0, 1]` and applying the kinematic free-surface and bottom boundary conditions. -/
theorem mapped_mass_balance {w_tilde u_tilde v_tilde w_zeta flux_zeta hux huy : ℝ → ℝ}
    {h_t Z_t h_x Z_x h_y Z_y : ℝ}
    (hw : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt w_tilde (w_zeta ζ) ζ)
    (hflux : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun ξ ↦ (ξ * h_x + Z_x) * u_tilde ξ + (ξ * h_y + Z_y) * v_tilde ξ)
        (flux_zeta ζ) ζ)
    (hdiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, w_zeta ζ = flux_zeta ζ - hux ζ - huy ζ)
    (hhux : IntervalIntegrable hux volume 0 1) (hhuy : IntervalIntegrable huy volume 0 1)
    (hbc1 : w_tilde 1 = h_t + Z_t + u_tilde 1 * (h_x + Z_x) + v_tilde 1 * (h_y + Z_y))
    (hbc0 : w_tilde 0 = Z_t + u_tilde 0 * Z_x + v_tilde 0 * Z_y) :
    h_t + (∫ ζ in (0 : ℝ)..1, hux ζ) + (∫ ζ in (0 : ℝ)..1, huy ζ) = 0 := by
  have hint := integral_mapped_div_aux hw hflux hdiv hhux hhuy
  linarith

/-- Depth-averaged magnetic divergence-free condition derived by integrating the mapped magnetic
divergence equation over `[0, 1]` and applying the zero outward normal boundary conditions. -/
theorem mapped_magnetic_div_free {c_tilde a_tilde b_tilde c_zeta flux_zeta hax hby : ℝ → ℝ}
    {h_x Z_x h_y Z_y : ℝ}
    (hc : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt c_tilde (c_zeta ζ) ζ)
    (hflux : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun ξ ↦ (ξ * h_x + Z_x) * a_tilde ξ + (ξ * h_y + Z_y) * b_tilde ξ)
        (flux_zeta ζ) ζ)
    (hdiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, c_zeta ζ = flux_zeta ζ - hax ζ - hby ζ)
    (hhax : IntervalIntegrable hax volume 0 1) (hhby : IntervalIntegrable hby volume 0 1)
    (hbc1 : c_tilde 1 = a_tilde 1 * (h_x + Z_x) + b_tilde 1 * (h_y + Z_y))
    (hbc0 : c_tilde 0 = a_tilde 0 * Z_x + b_tilde 0 * Z_y) :
    (∫ ζ in (0 : ℝ)..1, hax ζ) + (∫ ζ in (0 : ℝ)..1, hby ζ) = 0 := by
  have hint := integral_mapped_div_aux hc hflux hdiv hhax hhby
  linarith

/-! ### 3. Magneto-hydrostatic pressure, vertical coupling operators, momentum and Faraday -/

/-- The mapped magneto-hydrostatic total pressure `(1 / ρ) p̃ + (1 / 2) |b̃|² = (1 - ζ) g h`. -/
def mappedTotalPressure (g h ζ : ℝ) : ℝ := (1 - ζ) * g * h

theorem mappedTotalPressure_def :
    mappedTotalPressure = fun g h ζ ↦ (1 - ζ) * g * h := by rfl

@[simp]
theorem mappedTotalPressure_apply (g h ζ : ℝ) :
    mappedTotalPressure g h ζ = (1 - ζ) * g * h := by rfl

/-- Evaluating the magneto-hydrostatic pressure `(h + Z - z) g` at `z = ζ * h + Z` gives
`mappedTotalPressure g h ζ`. -/
theorem mappedTotalPressure_of_hydrostatic (g h Z ζ : ℝ) :
    (h + Z - verticalCoord h Z ζ) * g = mappedTotalPressure g h ζ := by
  simp only [verticalCoord_apply, mappedTotalPressure_apply]; ring

/-- Horizontal derivative of `h * mappedTotalPressure g h ζ`. -/
theorem hasDerivAt_mul_mappedTotalPressure {h : ℝ → ℝ} {g x ζ h_x : ℝ}
    (hh : HasDerivAt h h_x x) :
    HasDerivAt (fun τ ↦ h τ * mappedTotalPressure g (h τ) ζ)
      (2 * (1 - ζ) * g * h x * h_x) x := by
  have hsq := (hh.mul hh).const_mul ((1 - ζ) * g)
  have hval : ((1 - ζ) * g) * (h_x * h x + h x * h_x) = 2 * (1 - ζ) * g * h x * h_x := by ring
  rw [hval] at hsq
  exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
    simp only [mappedTotalPressure_apply, Pi.mul_apply]; ring)

/-- Vertical `ζ`-derivative of `mappedTotalPressure g (h x) ζ * (ζ * h_x + Z_x)`. -/
theorem hasDerivAt_mappedTotalPressure_mul_coordDeriv (g hx h_x Z_x ζ : ℝ) :
    HasDerivAt (fun ξ ↦ mappedTotalPressure g hx ξ * (ξ * h_x + Z_x))
      (-g * hx * (ζ * h_x + Z_x) + (1 - ζ) * g * hx * h_x) ζ := by
  have hp : HasDerivAt (fun ξ ↦ mappedTotalPressure g hx ξ) (-g * hx) ζ := by
    have h1 := ((hasDerivAt_const ζ (1 : ℝ)).sub (hasDerivAt_id ζ)).mul_const (g * hx)
    have hval : (0 - 1 : ℝ) * (g * hx) = -g * hx := by ring
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [mappedTotalPressure_apply, Pi.sub_apply, id_eq]; ring)
  have hc : HasDerivAt (fun ξ : ℝ ↦ ξ * h_x + Z_x) h_x ζ := by
    simpa using ((hasDerivAt_id ζ).mul_const h_x).add_const Z_x
  have hmul := hp.mul hc
  have hval : -g * hx * (ζ * h_x + Z_x) + mappedTotalPressure g hx ζ * h_x =
      -g * hx * (ζ * h_x + Z_x) + (1 - ζ) * g * hx * h_x := by
    simp only [mappedTotalPressure_apply]
  rwa [hval] at hmul

/-- Derivative of the shallow-water hydrostatic pressure flux `(1 / 2) * g * h ^ 2`. -/
theorem hasDerivAt_hydrostaticFlux {h : ℝ → ℝ} {g x h_x : ℝ} (hh : HasDerivAt h h_x x) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * g * (h τ) ^ 2) (g * h x * h_x) x := by
  have hsq := (hh.mul hh).const_mul ((1 / 2 : ℝ) * g)
  have hval : ((1 / 2 : ℝ) * g) * (h_x * h x + h x * h_x) = g * h x * h_x := by ring
  rw [hval] at hsq
  exact hsq.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp only [Pi.mul_apply]; ring)

/-- Magneto-hydrostatic pressure simplification:
`(h * ((1 - ζ) g h))_x - [((1 - ζ) g h) * (ζ h_x + Z_x)]_ζ = ((1 / 2) g h²)_x + g h Z_x`. -/
theorem mapped_pressure_simplification {h : ℝ → ℝ} {g x ζ h_x Z_x : ℝ}
    (hh : HasDerivAt h h_x x) :
    HasDerivAt (fun τ ↦ h τ * mappedTotalPressure g (h τ) ζ)
      (2 * (1 - ζ) * g * h x * h_x) x ∧
    HasDerivAt (fun ξ ↦ mappedTotalPressure g (h x) ξ * (ξ * h_x + Z_x))
      (-g * h x * (ζ * h_x + Z_x) + (1 - ζ) * g * h x * h_x) ζ ∧
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * g * (h τ) ^ 2) (g * h x * h_x) x ∧
    (2 * (1 - ζ) * g * h x * h_x) -
      (-g * h x * (ζ * h_x + Z_x) + (1 - ζ) * g * h x * h_x) =
      g * h x * h_x + g * h x * Z_x :=
  ⟨hasDerivAt_mul_mappedTotalPressure hh,
    hasDerivAt_mappedTotalPressure_mul_coordDeriv g (h x) h_x Z_x ζ,
    hasDerivAt_hydrostaticFlux hh, by ring⟩

/-- Pointwise velocity vertical coupling operator
`hω = w̃ - (ζ h + Z)_x ũ - (ζ h + Z)_y ṽ - (ζ h + Z)_t`. -/
def hOmegaDef (w u v z_x z_y z_t : ℝ) : ℝ := w - z_x * u - z_y * v - z_t

theorem hOmegaDef_def : hOmegaDef = fun w u v z_x z_y z_t ↦ w - z_x * u - z_y * v - z_t := by rfl

@[simp]
theorem hOmegaDef_apply (w u v z_x z_y z_t : ℝ) :
    hOmegaDef w u v z_x z_y z_t = w - z_x * u - z_y * v - z_t := by rfl

/-- Pointwise magnetic vertical coupling operator
`hC = c̃ - (ζ h + Z)_x ã - (ζ h + Z)_y b̃`. -/
def hCDef (c a b z_x z_y : ℝ) : ℝ := c - z_x * a - z_y * b

theorem hCDef_def : hCDef = fun c a b z_x z_y ↦ c - z_x * a - z_y * b := by rfl

@[simp]
theorem hCDef_apply (c a b z_x z_y : ℝ) :
    hCDef c a b z_x z_y = c - z_x * a - z_y * b := by rfl

/-- Regrouping of the vertical momentum flux bracket in terms of `hOmegaDef` and `hCDef`. -/
theorem momentum_vertical_regroup (u a w v c b z_x z_y z_t : ℝ) :
    u * (w - z_x * u - z_y * v - z_t) - a * (c - z_x * a - z_y * b) =
      u * hOmegaDef w u v z_x z_y z_t - a * hCDef c a b z_x z_y := by
  simp only [hOmegaDef_apply, hCDef_apply]

/-- Combining the mapped horizontal `x`-momentum balance with the hydrostatic pressure derivative
simplification yields the mapped `hu`-equation with bathymetry source `-g h Z_x`. -/
theorem mapped_momentum_x_regroup {h : ℝ → ℝ}
    {g x ζ h_x Z_x hu_t Fx Fy Px Pz Vz f v : ℝ} (hh : HasDerivAt h h_x x)
    (hPx : HasDerivAt (fun τ ↦ h τ * mappedTotalPressure g (h τ) ζ) Px x)
    (hPz : HasDerivAt (fun ξ ↦ mappedTotalPressure g (h x) ξ * (ξ * h_x + Z_x)) Pz ζ)
    (hmom : hu_t + (Fx + Px) + Fy + (Vz - Pz) = f * h x * v) :
    hu_t + (Fx + g * h x * h_x) + Fy + Vz = f * h x * v - g * h x * Z_x := by
  obtain ⟨hPx', hPz', _, hdiff⟩ := mapped_pressure_simplification (g := g) (ζ := ζ) (Z_x := Z_x) hh
  have h1 := hPx.unique hPx'
  have h2 := hPz.unique hPz'
  linarith

/-- Combining the mapped horizontal `y`-momentum balance with the hydrostatic pressure derivative
simplification yields the mapped `hv`-equation with bathymetry source `-g h Z_y`. -/
theorem mapped_momentum_y_regroup {h : ℝ → ℝ}
    {g y ζ h_y Z_y hv_t Fx Fy Py Pz Vz f u : ℝ} (hh : HasDerivAt h h_y y)
    (hPy : HasDerivAt (fun τ ↦ h τ * mappedTotalPressure g (h τ) ζ) Py y)
    (hPz : HasDerivAt (fun ξ ↦ mappedTotalPressure g (h y) ξ * (ξ * h_y + Z_y)) Pz ζ)
    (hmom : hv_t + Fx + (Fy + Py) + (Vz - Pz) = -f * h y * u) :
    hv_t + Fx + (Fy + g * h y * h_y) + Vz = -f * h y * u - g * h y * Z_y := by
  obtain ⟨hPy', hPz', _, hdiff⟩ := mapped_pressure_simplification (g := g) (ζ := ζ) (Z_x := Z_y) hh
  have h1 := hPy.unique hPy'
  have h2 := hPz.unique hPz'
  linarith

/-- Exact cancellation of `ã * (ζ h + Z)_x * ũ - ũ * (ζ h + Z)_x * ã = 0` in the vertical
coupling bracket of the mapped `x`-component of Faraday's equation. -/
theorem faraday_x_coupling_cancellation (a u w v c b z_x z_y z_t : ℝ) :
    a * (w - z_t - z_y * v) - u * (c - z_y * b) =
      a * (hOmegaDef w u v z_x z_y z_t + z_x * u) - u * (hCDef c a b z_x z_y + z_x * a) ∧
    a * (hOmegaDef w u v z_x z_y z_t + z_x * u) - u * (hCDef c a b z_x z_y + z_x * a) =
      a * hOmegaDef w u v z_x z_y z_t - u * hCDef c a b z_x z_y := by
  simp only [hOmegaDef_apply, hCDef_apply]; constructor <;> ring

/-- Exact cancellation of `b̃ * (ζ h + Z)_y * ṽ - ṽ * (ζ h + Z)_y * b̃ = 0` in the vertical
coupling bracket of the mapped `y`-component of Faraday's equation. -/
theorem faraday_y_coupling_cancellation (b v w u c a z_x z_y z_t : ℝ) :
    b * (w - z_t - z_x * u) - v * (c - z_x * a) =
      b * (hOmegaDef w u v z_x z_y z_t + z_y * v) - v * (hCDef c a b z_x z_y + z_y * b) ∧
    b * (hOmegaDef w u v z_x z_y z_t + z_y * v) - v * (hCDef c a b z_x z_y + z_y * b) =
      b * hOmegaDef w u v z_x z_y z_t - v * hCDef c a b z_x z_y := by
  simp only [hOmegaDef_apply, hCDef_apply]; constructor <;> ring

/-- Differential form of the Faraday `x`-coupling cancellation: the `ζ`-derivative of the raw
Faraday vertical bracket agrees identically with that of `a * hω - u * hC`. -/
theorem hasDerivAt_faraday_x_bracket {a u w v c b z_x z_y z_t : ℝ → ℝ} {ζ d : ℝ}
    (h : HasDerivAt (fun ξ ↦ a ξ * (w ξ - z_t ξ - z_y ξ * v ξ) - u ξ * (c ξ - z_y ξ * b ξ))
      d ζ) :
    HasDerivAt (fun ξ ↦ a ξ * hOmegaDef (w ξ) (u ξ) (v ξ) (z_x ξ) (z_y ξ) (z_t ξ) -
      u ξ * hCDef (c ξ) (a ξ) (b ξ) (z_x ξ) (z_y ξ)) d ζ :=
  h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by
    have hc := faraday_x_coupling_cancellation
      (a ξ) (u ξ) (w ξ) (v ξ) (c ξ) (b ξ) (z_x ξ) (z_y ξ) (z_t ξ)
    exact (hc.1.trans hc.2).symm)

/-! ### 4. Integral vertical coupling, divergence relations, and coupling integrals -/

/-- Integral form of the velocity vertical coupling operator `hω` with `w̃` eliminated. -/
noncomputable def hOmegaInt (hux huy : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  -(∫ τ in (0 : ℝ)..ζ, (hux τ - ∫ ξ in (0 : ℝ)..1, hux ξ)) -
    (∫ τ in (0 : ℝ)..ζ, (huy τ - ∫ ξ in (0 : ℝ)..1, huy ξ))

theorem hOmegaInt_def :
    hOmegaInt = fun hux huy ζ ↦
      -(∫ τ in (0 : ℝ)..ζ, (hux τ - ∫ ξ in (0 : ℝ)..1, hux ξ)) -
        (∫ τ in (0 : ℝ)..ζ, (huy τ - ∫ ξ in (0 : ℝ)..1, huy ξ)) := by rfl

@[simp]
theorem hOmegaInt_apply (hux huy : ℝ → ℝ) (ζ : ℝ) :
    hOmegaInt hux huy ζ =
      -(∫ τ in (0 : ℝ)..ζ, (hux τ - ∫ ξ in (0 : ℝ)..1, hux ξ)) -
        (∫ τ in (0 : ℝ)..ζ, (huy τ - ∫ ξ in (0 : ℝ)..1, huy ξ)) := by rfl

/-- Integral form of the magnetic vertical coupling operator `hC` with `c̃` eliminated. -/
noncomputable def hCInt (hax hby : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  -(∫ τ in (0 : ℝ)..ζ, hax τ) - (∫ τ in (0 : ℝ)..ζ, hby τ)

theorem hCInt_def :
    hCInt = fun hax hby ζ ↦ -(∫ τ in (0 : ℝ)..ζ, hax τ) - (∫ τ in (0 : ℝ)..ζ, hby τ) := by rfl

@[simp]
theorem hCInt_apply (hax hby : ℝ → ℝ) (ζ : ℝ) :
    hCInt hax hby ζ = -(∫ τ in (0 : ℝ)..ζ, hax τ) - (∫ τ in (0 : ℝ)..ζ, hby τ) := by rfl

/-- Elimination of `w̃` from `hω`: integrating the mapped mass balance from `0` to `ζ` with the
bottom kinematic boundary condition and depth-averaged height equation recovers `hOmegaInt`. -/
theorem hOmegaDef_eq_hOmegaInt {w_tilde u_tilde v_tilde w_zeta flux_zeta hux huy : ℝ → ℝ}
    {h_t Z_t h_x Z_x h_y Z_y ζ : ℝ}
    (hw : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, HasDerivAt w_tilde (w_zeta ξ) ξ)
    (hflux : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ,
      HasDerivAt (fun τ ↦ (τ * h_x + Z_x) * u_tilde τ + (τ * h_y + Z_y) * v_tilde τ)
        (flux_zeta ξ) ξ)
    (hdiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, w_zeta ξ = flux_zeta ξ - hux ξ - huy ξ)
    (hhux : IntervalIntegrable hux volume 0 ζ) (hhuy : IntervalIntegrable huy volume 0 ζ)
    (hbc0 : w_tilde 0 = Z_t + u_tilde 0 * Z_x + v_tilde 0 * Z_y)
    (hmass : h_t + (∫ ξ in (0 : ℝ)..1, hux ξ) + (∫ ξ in (0 : ℝ)..1, huy ξ) = 0) :
    hOmegaDef (w_tilde ζ) (u_tilde ζ) (v_tilde ζ) (ζ * h_x + Z_x) (ζ * h_y + Z_y)
        (ζ * h_t + Z_t) = hOmegaInt hux huy ζ := by
  have hint := integral_mapped_div_aux hw hflux hdiv hhux hhuy
  have hx_sub : ∫ τ in (0 : ℝ)..ζ, (hux τ - ∫ ξ in (0 : ℝ)..1, hux ξ) =
      (∫ τ in (0 : ℝ)..ζ, hux τ) - ζ * (∫ ξ in (0 : ℝ)..1, hux ξ) := by
    rw [intervalIntegral.integral_sub hhux intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hy_sub : ∫ τ in (0 : ℝ)..ζ, (huy τ - ∫ ξ in (0 : ℝ)..1, huy ξ) =
      (∫ τ in (0 : ℝ)..ζ, huy τ) - ζ * (∫ ξ in (0 : ℝ)..1, huy ξ) := by
    rw [intervalIntegral.integral_sub hhuy intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hOmegaDef_apply, hOmegaInt_apply, hx_sub, hy_sub]
  have hht : -ζ * h_t = ζ * (∫ ξ in (0 : ℝ)..1, hux ξ) + ζ * (∫ ξ in (0 : ℝ)..1, huy ξ) := by
    linear_combination -ζ * hmass
  linarith

/-- Elimination of `c̃` from `hC`: integrating the mapped magnetic divergence equation from `0` to
`ζ` with the bottom magnetic boundary condition recovers `hCInt`. -/
theorem hCDef_eq_hCInt {c_tilde a_tilde b_tilde c_zeta flux_zeta hax hby : ℝ → ℝ}
    {h_x Z_x h_y Z_y ζ : ℝ}
    (hc : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, HasDerivAt c_tilde (c_zeta ξ) ξ)
    (hflux : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ,
      HasDerivAt (fun τ ↦ (τ * h_x + Z_x) * a_tilde τ + (τ * h_y + Z_y) * b_tilde τ)
        (flux_zeta ξ) ξ)
    (hdiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) ζ, c_zeta ξ = flux_zeta ξ - hax ξ - hby ξ)
    (hhax : IntervalIntegrable hax volume 0 ζ) (hhby : IntervalIntegrable hby volume 0 ζ)
    (hbc0 : c_tilde 0 = a_tilde 0 * Z_x + b_tilde 0 * Z_y) :
    hCDef (c_tilde ζ) (a_tilde ζ) (b_tilde ζ) (ζ * h_x + Z_x) (ζ * h_y + Z_y) =
      hCInt hax hby ζ := by
  have hint := integral_mapped_div_aux hc hflux hdiv hhax hhby
  rw [hCDef_apply, hCInt_apply]
  linarith

theorem hOmegaInt_zero (hux huy : ℝ → ℝ) : hOmegaInt hux huy 0 = 0 := by
  simp [hOmegaInt_apply]

/-- The velocity vertical coupling `hOmegaInt` vanishes at the free surface `ζ = 1`. -/
theorem hOmegaInt_one {hux huy : ℝ → ℝ}
    (hhux : IntervalIntegrable hux volume 0 1) (hhuy : IntervalIntegrable huy volume 0 1) :
    hOmegaInt hux huy 1 = 0 := by
  rw [hOmegaInt_apply, intervalIntegral.integral_sub hhux intervalIntegrable_const,
    intervalIntegral.integral_sub hhuy intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp

theorem hCInt_zero (hax hby : ℝ → ℝ) : hCInt hax hby 0 = 0 := by
  simp [hCInt_apply]

/-- At `ζ = 1`, `hCInt` equals minus the depth-averaged magnetic divergence. -/
theorem hCInt_one (hax hby : ℝ → ℝ) :
    hCInt hax hby 1 = -((∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ)) := by
  rw [hCInt_apply]; ring

/-- Velocity vertical coupling divergence relation:
`(hω)_ζ = (h u_m)_x + (h v_m)_y - (h ũ)_x - (h ṽ)_y`. -/
theorem hasDerivAt_hOmegaInt {hux huy : ℝ → ℝ} {ζ : ℝ}
    (hhux_int : IntervalIntegrable hux volume 0 ζ)
    (hhuy_int : IntervalIntegrable huy volume 0 ζ)
    (hhux_meas : StronglyMeasurableAtFilter hux (nhds ζ) volume)
    (hhuy_meas : StronglyMeasurableAtFilter huy (nhds ζ) volume)
    (hhux_cont : ContinuousAt hux ζ) (hhuy_cont : ContinuousAt huy ζ) :
    HasDerivAt (hOmegaInt hux huy)
      ((∫ ξ in (0 : ℝ)..1, hux ξ) + (∫ ξ in (0 : ℝ)..1, huy ξ) - hux ζ - huy ζ) ζ := by
  have hx_meas : StronglyMeasurableAtFilter
      (fun τ ↦ hux τ - ∫ ξ in (0 : ℝ)..1, hux ξ) (nhds ζ) volume := by
    rcases hhux_meas with ⟨s, hs, hms⟩; exact ⟨s, hs, hms.sub aestronglyMeasurable_const⟩
  have hy_meas : StronglyMeasurableAtFilter
      (fun τ ↦ huy τ - ∫ ξ in (0 : ℝ)..1, huy ξ) (nhds ζ) volume := by
    rcases hhuy_meas with ⟨s, hs, hms⟩; exact ⟨s, hs, hms.sub aestronglyMeasurable_const⟩
  have hx := intervalIntegral.integral_hasDerivAt_right
    (hhux_int.sub intervalIntegrable_const) hx_meas (hhux_cont.sub continuousAt_const)
  have hy := intervalIntegral.integral_hasDerivAt_right
    (hhuy_int.sub intervalIntegrable_const) hy_meas (hhuy_cont.sub continuousAt_const)
  have hsub := hx.neg.sub hy
  have hval : -(hux ζ - ∫ ξ in (0 : ℝ)..1, hux ξ) - (huy ζ - ∫ ξ in (0 : ℝ)..1, huy ξ) =
      (∫ ξ in (0 : ℝ)..1, hux ξ) + (∫ ξ in (0 : ℝ)..1, huy ξ) - hux ζ - huy ζ := by ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp [hOmegaInt_apply])

/-- Magnetic vertical coupling divergence relation: `(hC)_ζ = -((h ã)_x + (h b̃)_y)`. -/
theorem hasDerivAt_hCInt {hax hby : ℝ → ℝ} {ζ : ℝ}
    (hhax_int : IntervalIntegrable hax volume 0 ζ)
    (hhby_int : IntervalIntegrable hby volume 0 ζ)
    (hhax_meas : StronglyMeasurableAtFilter hax (nhds ζ) volume)
    (hhby_meas : StronglyMeasurableAtFilter hby (nhds ζ) volume)
    (hhax_cont : ContinuousAt hax ζ) (hhby_cont : ContinuousAt hby ζ) :
    HasDerivAt (hCInt hax hby) (-(hax ζ + hby ζ)) ζ := by
  have hx := intervalIntegral.integral_hasDerivAt_right hhax_int hhax_meas hhax_cont
  have hy := intervalIntegral.integral_hasDerivAt_right hhby_int hhby_meas hhby_cont
  have hsub := hx.neg.sub hy
  have hval : -hax ζ - hby ζ = -(hax ζ + hby ζ) := by ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp [hCInt_apply])

/-- When the depth-averaged magnetic divergence vanishes, `hCInt` and `hOmegaInt` coincide. -/
theorem hCInt_eq_hOmegaInt_of_divFree {hax hby : ℝ → ℝ} {ζ : ℝ}
    (hhax : IntervalIntegrable hax volume 0 ζ) (hhby : IntervalIntegrable hby volume 0 ζ)
    (hdiv : (∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ) = 0) :
    hCInt hax hby ζ = hOmegaInt hax hby ζ := by
  rw [hCInt_apply, hOmegaInt_apply,
    intervalIntegral.integral_sub hhax intervalIntegrable_const,
    intervalIntegral.integral_sub hhby intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero]
  linear_combination -ζ * hdiv

/-- For vertically constant profiles, the velocity vertical coupling `hOmegaInt` vanishes
identically. -/
theorem hOmegaInt_const (cx cy ζ : ℝ) : hOmegaInt (fun _ ↦ cx) (fun _ ↦ cy) ζ = 0 := by
  simp [hOmegaInt_apply]

/-- For vertically constant magnetic profiles satisfying depth-averaged divergence-freeness,
`hCInt` vanishes identically. -/
theorem hCInt_const_of_divFree {cx cy : ℝ}
    (hdiv : (∫ _ in (0 : ℝ)..1, cx) + (∫ _ in (0 : ℝ)..1, cy) = 0) (ζ : ℝ) :
    hCInt (fun _ ↦ cx) (fun _ ↦ cy) ζ = 0 := by
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hdiv
  rw [hCInt_apply, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero]
  linear_combination -ζ * hdiv

private theorem integral_deriv_mul_aux {ψ ψ' g g' : ℝ → ℝ}
    (hψ : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' ζ) ζ)
    (hψ' : ContinuousOn ψ' (Set.uIcc 0 1))
    (hg : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' ζ) ζ)
    (hg' : ContinuousOn g' (Set.uIcc 0 1)) :
    ∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ ψ τ * g τ) ζ = ψ 1 * g 1 - ψ 0 * g 0 := by
  have hprod : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ ψ τ * g τ) (ψ' ζ * g ζ + ψ ζ * g' ζ) ζ :=
    fun ζ hζ ↦ (hψ ζ hζ).mul (hg ζ hζ)
  have hψ_cont : ContinuousOn ψ (Set.uIcc 0 1) :=
    fun ζ hζ ↦ (hψ ζ hζ).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.uIcc 0 1) :=
    fun ζ hζ ↦ (hg ζ hζ).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun ζ ↦ ψ' ζ * g ζ + ψ ζ * g' ζ) volume 0 1 :=
    ((hψ'.mul hg_cont).add (hψ_cont.mul hg')).intervalIntegrable
  rw [intervalIntegral.integral_congr fun ζ hζ ↦ (hprod ζ hζ).deriv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint]

/-- Vertical integral of `(ψ * hω)_ζ` over `[0, 1]` vanishes for any differentiable profile `ψ`. -/
theorem integral_deriv_mul_hOmegaInt {ψ ψ' hux huy : ℝ → ℝ}
    (hψ : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' ζ) ζ)
    (hψ' : ContinuousOn ψ' (Set.uIcc 0 1)) (hhux : Continuous hux) (hhuy : Continuous huy) :
    ∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ ψ τ * hOmegaInt hux huy τ) ζ = 0 := by
  rw [integral_deriv_mul_aux hψ hψ'
    (fun ζ _ ↦ hasDerivAt_hOmegaInt (hhux.intervalIntegrable 0 ζ) (hhuy.intervalIntegrable 0 ζ)
      (hhux.stronglyMeasurableAtFilter volume (nhds ζ))
      (hhuy.stronglyMeasurableAtFilter volume (nhds ζ)) hhux.continuousAt hhuy.continuousAt)
    ((continuousOn_const.sub hhux.continuousOn).sub hhuy.continuousOn),
    hOmegaInt_one (hhux.intervalIntegrable 0 1) (hhuy.intervalIntegrable 0 1), hOmegaInt_zero]
  ring

/-- Exact vertical integral of `(ψ * hC)_ζ` over `[0, 1]`, with the corrected leading minus sign:
`∫₀¹ (ψ * hC)_ζ dζ = -ψ(1) * ((h a_m)_x + (h b_m)_y)`. -/
theorem integral_deriv_mul_hCInt {ψ ψ' hax hby : ℝ → ℝ}
    (hψ : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' ζ) ζ)
    (hψ' : ContinuousOn ψ' (Set.uIcc 0 1)) (hhax : Continuous hax) (hhby : Continuous hby) :
    ∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ ψ τ * hCInt hax hby τ) ζ =
      -ψ 1 * ((∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ)) := by
  rw [integral_deriv_mul_aux hψ hψ'
    (fun ζ _ ↦ hasDerivAt_hCInt (hhax.intervalIntegrable 0 ζ) (hhby.intervalIntegrable 0 ζ)
      (hhax.stronglyMeasurableAtFilter volume (nhds ζ))
      (hhby.stronglyMeasurableAtFilter volume (nhds ζ)) hhax.continuousAt hhby.continuousAt)
    (hhax.continuousOn.add hhby.continuousOn).neg, hCInt_one, hCInt_zero]
  ring

/-- Counterexample showing the missing minus sign in the printed magnetic vertical coupling
integral identity: for `ψ ≡ 1`, `hax ≡ 1`, `hby ≡ 0`, the exact integral is `-1 ≠ 1`. -/
theorem counterexample_eq_int_coupling_sign :
    let ψ : ℝ → ℝ := fun _ ↦ 1
    let hax : ℝ → ℝ := fun _ ↦ 1
    let hby : ℝ → ℝ := fun _ ↦ 0
    (∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ ψ τ * hCInt hax hby τ) ζ) = -1 ∧
    ψ 1 * ((∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ)) = 1 ∧
    (∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ ψ τ * hCInt hax hby τ) ζ) ≠
      ψ 1 * ((∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ)) := by
  dsimp only
  have hval :
      (∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ (1 : ℝ) * hCInt (fun _ ↦ 1) (fun _ ↦ 0) τ) ζ) = -1 := by
    have h := integral_deriv_mul_hCInt
      (ψ := fun _ ↦ (1 : ℝ)) (ψ' := fun _ ↦ (0 : ℝ))
      (hax := fun _ ↦ (1 : ℝ)) (hby := fun _ ↦ (0 : ℝ))
      (fun ζ _ ↦ hasDerivAt_const ζ (1 : ℝ)) continuousOn_const continuous_const continuous_const
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, add_zero, mul_one] at h
    exact h
  have hrhs : (1 : ℝ) * ((∫ _ in (0 : ℝ)..1, (1 : ℝ)) + (∫ _ in (0 : ℝ)..1, (0 : ℝ))) = 1 := by
    simp
  refine ⟨hval, hrhs, ?_⟩
  rw [hval, hrhs]; norm_num

/-- Sign reconciliation in the depth-integrated momentum equation: moving `-∫₀¹ (a * hC)_ζ dζ`
from the left-hand side to the right-hand side produces `-a(1) * ((h a_m)_x + (h b_m)_y)`. -/
theorem momentum_magnetic_coupling_rhs_sign {a a' hax hby : ℝ → ℝ} {lhsOther rhsOther : ℝ}
    (ha : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt a (a' ζ) ζ)
    (ha' : ContinuousOn a' (Set.uIcc 0 1)) (hhax : Continuous hax) (hhby : Continuous hby)
    (heq : lhsOther - (∫ ζ in (0 : ℝ)..1, deriv (fun τ ↦ a τ * hCInt hax hby τ) ζ) = rhsOther) :
    lhsOther = rhsOther - a 1 * ((∫ ξ in (0 : ℝ)..1, hax ξ) + (∫ ξ in (0 : ℝ)..1, hby ξ)) := by
  have hint := integral_deriv_mul_hCInt ha ha' hhax hhby
  linarith

/-! ### 5. Evolution equation for `B = (hb)_y` in the 2-D reference system -/

/-- Cancellation of `-v * (hC)_ζ` in the 2-D reference `hb`-equation via the product rule for
`(v * hC)_ζ`. -/
theorem hb_equation_cancel_hC_zeta {v hC : ℝ → ℝ} {ζ v_z hC_z hb_t hb_y hbo_z : ℝ}
    (hv : HasDerivAt v v_z ζ) (hhC : HasDerivAt hC hC_z ζ)
    (heq : hb_t + (hbo_z - (v_z * hC ζ + v ζ * hC_z)) = -v ζ * (hb_y + hC_z)) :
    HasDerivAt (fun ξ ↦ v ξ * hC ξ) (v_z * hC ζ + v ζ * hC_z) ζ ∧
    hb_t + (v ζ * hb_y - hC ζ * v_z) + hbo_z = 0 :=
  ⟨hv.mul hhC, by linarith⟩

/-- Product rule `(hb * ω)_y = ω * B + hb * ω_y` where `B = (hb)_y`. -/
theorem hasDerivAt_hb_mul_omega_y {hb ω : ℝ → ℝ} {y B ω_y : ℝ}
    (hhb : HasDerivAt hb B y) (hω : HasDerivAt ω ω_y y) :
    HasDerivAt (fun y' ↦ hb y' * ω y') (ω y * B + hb y * ω_y) y := by
  have h := hhb.mul hω
  have hval : B * ω y + hb y * ω_y = ω y * B + hb y * ω_y := by ring
  rwa [hval] at h

/-- Derivation of the `B = (hb)_y` evolution equation
`B_t + (v B - hC v_ζ)_y + (ω B + hb ω_y)_ζ = 0` from the 2-D reference `hb`-equation by
canceling `v * (hC)_ζ` and differentiating in `y` with commuting mixed partials. -/
theorem magnetic_grad_evolution_eq
    {hb_t v B hC v_z hC_z hbo_z : ℝ → ℝ} {y B_t flux_y flux_z : ℝ}
    (hhb_eq : ∀ y',
      hb_t y' + (hbo_z y' - (v_z y' * hC y' + v y' * hC_z y')) = -v y' * (B y' + hC_z y'))
    (hBt : HasDerivAt hb_t B_t y)
    (hflux_y : HasDerivAt (fun y' ↦ v y' * B y' - hC y' * v_z y') flux_y y)
    (hflux_z : HasDerivAt hbo_z flux_z y) :
    B_t + flux_y + flux_z = 0 := by
  have hderiv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (B_t + flux_y + flux_z) y :=
    ((hBt.add hflux_y).add hflux_z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by simp only [Pi.add_apply]; linarith [hhb_eq y'])
  exact hderiv.unique (hasDerivAt_const y (0 : ℝ))

/-! ### 6. Dimensionless shallow-flow scaling and magneto-hydrostatic limit -/

/-- Shallow-water aspect ratio `ε = H / ℓ₀`. -/
noncomputable def aspectRatio (H ℓ₀ : ℝ) : ℝ := H / ℓ₀

theorem aspectRatio_def : aspectRatio = fun H ℓ₀ ↦ H / ℓ₀ := by rfl

@[simp]
theorem aspectRatio_apply (H ℓ₀ : ℝ) : aspectRatio H ℓ₀ = H / ℓ₀ := by rfl

/-- Froude number `Fr = u₀ / √(g H)`. -/
noncomputable def froudeNumber (u₀ g H : ℝ) : ℝ := u₀ / Real.sqrt (g * H)

theorem froudeNumber_def : froudeNumber = fun u₀ g H ↦ u₀ / Real.sqrt (g * H) := by rfl

@[simp]
theorem froudeNumber_apply (u₀ g H : ℝ) : froudeNumber u₀ g H = u₀ / Real.sqrt (g * H) := by rfl

/-- Rossby number `Ro = u₀ / (ℓ₀ * f)`. -/
noncomputable def rossbyNumber (u₀ ℓ₀ f : ℝ) : ℝ := u₀ / (ℓ₀ * f)

theorem rossbyNumber_def : rossbyNumber = fun u₀ ℓ₀ f ↦ u₀ / (ℓ₀ * f) := by rfl

@[simp]
theorem rossbyNumber_apply (u₀ ℓ₀ f : ℝ) : rossbyNumber u₀ ℓ₀ f = u₀ / (ℓ₀ * f) := by rfl

/-- Inverse squared Froude number `1 / Fr² = g H / u₀²`. -/
theorem inv_froudeNumber_sq {u₀ g H : ℝ} (hu₀ : 0 < u₀) (hg : 0 < g) (hH : 0 < H) :
    1 / (froudeNumber u₀ g H) ^ 2 = g * H / u₀ ^ 2 := by
  rw [froudeNumber_apply, div_pow, Real.sq_sqrt (mul_pos hg hH).le]
  have := hu₀.ne'; have := (mul_pos hg hH).ne'
  field_simp

/-- Inverse Rossby number `1 / Ro = f ℓ₀ / u₀`. -/
theorem inv_rossbyNumber {u₀ ℓ₀ f : ℝ} (hu₀ : 0 < u₀) (hℓ₀ : 0 < ℓ₀) (hf : 0 < f) :
    1 / rossbyNumber u₀ ℓ₀ f = f * ℓ₀ / u₀ := by
  rw [rossbyNumber_apply]
  have := hu₀.ne'; have := hℓ₀.ne'; have := hf.ne'
  field_simp

/-- Dimensionless scaling coefficients for the horizontal momentum equation under the shallow-flow
scaling `x = ℓ₀ x̂`, `z = H ẑ`, `t = (ℓ₀ / u₀) t̂`, `u = u₀ û`, `w = ε u₀ ŵ`, `p = ρ g H p̂`. -/
theorem horizontal_momentum_scaling_coeffs {ℓ₀ H u₀ g ρ f : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hH : 0 < H) (hu₀ : 0 < u₀) (hg : 0 < g) (hρ : 0 < ρ) (hf : 0 < f) :
    ((1 / ρ) * (ρ * g * H / ℓ₀)) / (u₀ ^ 2 / ℓ₀) = 1 / (froudeNumber u₀ g H) ^ 2 ∧
    (f * u₀) / (u₀ ^ 2 / ℓ₀) = 1 / rossbyNumber u₀ ℓ₀ f ∧
    (u₀ * (aspectRatio H ℓ₀ * u₀) / H) / (u₀ ^ 2 / ℓ₀) = 1 := by
  have := hℓ₀.ne'; have := hH.ne'; have := hu₀.ne'; have := hρ.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_froudeNumber_sq hu₀ hg hH]; field_simp
  · rw [inv_rossbyNumber hu₀ hℓ₀ hf]; field_simp
  · rw [aspectRatio_apply]; field_simp

/-- Dimensionless scaling of the vertical momentum `w`-equation: dividing by `u₀² / ℓ₀` multiplies
the convective left-hand side by `ε` and the vertical pressure-gravity right-hand side by
`-1 / ε`. -/
theorem vertical_momentum_scaling_coeffs {ℓ₀ H u₀ g ρ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hH : 0 < H) (hu₀ : 0 < u₀) (hg : 0 < g) (hρ : 0 < ρ)
    (w_t uw_x vw_y w2_z p_z b2_z : ℝ) :
    let ε := aspectRatio H ℓ₀
    let Fr := froudeNumber u₀ g H
    (((ε * u₀) * (u₀ / ℓ₀) * w_t + (u₀ * (ε * u₀) / ℓ₀) * uw_x +
        (u₀ * (ε * u₀) / ℓ₀) * vw_y + ((ε * u₀) ^ 2 / H) * w2_z) / (u₀ ^ 2 / ℓ₀) =
      ε * (w_t + uw_x + vw_y + w2_z)) ∧
    ((-((1 / ρ) * (ρ * g * H / H) * p_z + (u₀ ^ 2 / H) * b2_z) - g) / (u₀ ^ 2 / ℓ₀) =
      -(1 / ε) * ((1 / Fr ^ 2) * p_z + b2_z) - (1 / ε) * (1 / Fr ^ 2)) := by
  dsimp only
  have := hℓ₀.ne'; have := hH.ne'; have := hu₀.ne'; have := hρ.ne'
  constructor
  · rw [aspectRatio_apply]; field_simp
  · rw [inv_froudeNumber_sq hu₀ hg hH, aspectRatio_apply]; field_simp

/-- Leading-order (`ε → 0`) magneto-hydrostatic balance: integrating
`((1 / Fr²) p̂ + (1 / 2) |b̂|²)_ẑ = -1 / Fr²` downward from the free surface `ĥ + Ẑ` where the
total pressure vanishes yields `(1 / Fr²) p̂ + (1 / 2) |b̂|² = (1 / Fr²) (ĥ + Ẑ - ẑ)`. -/
theorem dimensionless_magnetohydrostatic_pressure {p_hat bSq : ℝ → ℝ} {Fr h_hat Z_hat z_hat : ℝ}
    (hderiv : ∀ ξ ∈ Set.uIcc z_hat (h_hat + Z_hat),
      HasDerivAt (fun τ ↦ (1 / Fr ^ 2) * p_hat τ + (1 / 2) * bSq τ) (-(1 / Fr ^ 2)) ξ)
    (hsurf : (1 / Fr ^ 2) * p_hat (h_hat + Z_hat) + (1 / 2) * bSq (h_hat + Z_hat) = 0) :
    (1 / Fr ^ 2) * p_hat z_hat + (1 / 2) * bSq z_hat =
      (1 / Fr ^ 2) * (h_hat + Z_hat - z_hat) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, hsurf] at hftc
  linarith

/-- Counterexample showing that the printed Froude number formula `Fr = u₀ / (g H)` (missing the
square root) disagrees with the dimensionless pressure coefficient `1 / Fr² = g H / u₀²` at
`u₀ = 1`, `g = 2`, `H = 2`, whereas `froudeNumber u₀ g H = u₀ / √(g H)` matches it exactly. -/
theorem counterexample_appendixA_froude_formula :
    let u₀ : ℝ := 1
    let g : ℝ := 2
    let H : ℝ := 2
    1 / (u₀ / (g * H)) ^ 2 = 16 ∧
    g * H / u₀ ^ 2 = 4 ∧
    1 / (u₀ / (g * H)) ^ 2 ≠ g * H / u₀ ^ 2 ∧
    1 / (froudeNumber u₀ g H) ^ 2 = g * H / u₀ ^ 2 := by
  dsimp only
  exact ⟨by norm_num, by norm_num, by norm_num,
    inv_froudeNumber_sq (by norm_num) (by norm_num) (by norm_num)⟩

end

end Papers.arxiv_2511_23153
