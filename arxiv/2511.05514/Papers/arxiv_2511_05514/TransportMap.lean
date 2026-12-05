module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05514.CollisionPseudoinverse
public import Papers.arxiv_2511_05514.StreamingProjection

import Mathlib.MeasureTheory.Group.Integral

/-!
# Composite Kinetic-to-Macroscopic Transport Map and Main Closure Theorem

Composite stress map `\mathcal{K} = \mathcal{M}_2^{\mathrm{dev}} \mathcal{R}_L`, heat-flux map
`\mathcal{K}_q = \mathcal{M}_3^{\mathrm{heat}} \mathcal{R}_L`, operator-norm bounds, pointwise
and `L²_x` closure theorems, necessity/converse refutation, parity and constitutive corollaries,
and joint non-vacuity (`arXiv:2511.05514`), under standard Lean axioms.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)
* `\label{eq:kinetic-stress-map-intro}`, `\label{eq:K-bound-final}`: `transportMapCLM`,
  `firstOrderCorrection`,
  `firstOrderDeviatoricStress`, `norm_transportMapCLM_le`, `norm_firstOrderDeviatoricStress_le`,
  `isSymm_transportMapCLM`, `trace_transportMapCLM`, `transportMapCLM_collProj`.
* Heat-flux (lines 800--807): `heatFluxTransportMapCLM`, `firstOrderHeatFlux`,
  `norm_heatFluxTransportMapCLM_le`, `norm_firstOrderHeatFlux_le`.
* `\label{thm:main}` (i)--(v), `\label{eq:main-pressure}`:
  `main_well_posed_response`, `main_bounded_transport_map`, `main_spatial_bounded_transport_map`,
  `main_pressure_decomposition`, `main_spatial_pressure_decomposition`, `main_necessity`,
  `main_no_converse`, `kinetic_to_macroscopic_transport_map`.
* `\label{cor:necessity}`, `\label{cor:constitutive}`: `necessity_of_first_order_correction`,
  `constitutive_closure_of_spectral_action`, `heat_flux_closure_of_spectral_action`,
  `constitutive_and_heat_flux_closure_of_parity`. Source discrepancies: none.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05514
open Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace LinearPMap Matrix.Norms.Frobenius

/-! ### 1. Composite Transport Map and Heat-Flux Transport Map -/

section CompositeMaps
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ)
  (hT : 0 < T) (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
    ↥(collisionInvariantSubspace R ρ u T)ᗮ)

/-- Composite kinetic-to-stress transport map `K = M₂^{dev} ∘ R_L`. -/
def transportMapCLM : WeightedVelL2 R ρ u T →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (deviatoricMomentCLM R ρ u T hR hρ hT).comp (kineticResponseCLM R ρ u T Linv)
/-- Defining composition formula for `transportMapCLM`. -/
theorem transportMapCLM_def : transportMapCLM R ρ u T hR hρ hT Linv =
    (deviatoricMomentCLM R ρ u T hR hρ hT).comp (kineticResponseCLM R ρ u T Linv) := by rfl
/-- Pointwise evaluation `transportMapCLM ... h = M₂^{dev} (R_L h)`. -/
theorem transportMapCLM_apply_eq (h : WeightedVelL2 R ρ u T) : transportMapCLM R ρ u T hR hρ hT
    Linv h = deviatoricMomentCLM R ρ u T hR hρ hT (kineticResponseCLM R ρ u T Linv h) := by rfl
/-- Simp-normal pointwise evaluation of `transportMapCLM`. -/
@[simp, grind =] theorem transportMapCLM_apply (h : WeightedVelL2 R ρ u T) :
    transportMapCLM R ρ u T hR hρ hT Linv h =
      deviatoricStress u (Linv (orthogCollProjCLM R ρ u T h) : WeightedVelL2 R ρ u T) := by
  simp only [transportMapCLM_apply_eq, deviatoricMomentCLM_apply, kineticResponseCLM_apply]

/-- Composite kinetic-to-heat-flux transport map `K_q = M₃^{heat} ∘ R_L`. -/
def heatFluxTransportMapCLM : WeightedVelL2 R ρ u T →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (heatFluxMomentCLM R ρ u T hR hρ hT).comp (kineticResponseCLM R ρ u T Linv)
/-- Defining composition formula for `heatFluxTransportMapCLM`. -/
theorem heatFluxTransportMapCLM_def : heatFluxTransportMapCLM R ρ u T hR hρ hT Linv =
    (heatFluxMomentCLM R ρ u T hR hρ hT).comp (kineticResponseCLM R ρ u T Linv) := by rfl
/-- Pointwise evaluation `heatFluxTransportMapCLM ... h = M₃^{heat} (R_L h)`. -/
theorem heatFluxTransportMapCLM_apply_eq (h : WeightedVelL2 R ρ u T) :
    heatFluxTransportMapCLM R ρ u T hR hρ hT Linv h =
      heatFluxMomentCLM R ρ u T hR hρ hT (kineticResponseCLM R ρ u T Linv h) := by rfl
/-- Simp-normal pointwise evaluation of `heatFluxTransportMapCLM`. -/
@[simp, grind =] theorem heatFluxTransportMapCLM_apply (h : WeightedVelL2 R ρ u T) :
    heatFluxTransportMapCLM R ρ u T hR hρ hT Linv h =
      heatFluxVector u (Linv (orthogCollProjCLM R ρ u T h) : WeightedVelL2 R ρ u T) := by
  simp only [heatFluxTransportMapCLM_apply_eq, heatFluxMomentCLM_apply, kineticResponseCLM_apply]

section ChapmanEnskogOutputs
variable (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
  (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

/-- First-order Chapman--Enskog kinetic correction `f^(1) = R_L[S f^(0)]`. -/
def firstOrderCorrection : WeightedVelL2 R ρ u T :=
  kineticResponseCLM R ρ u T Linv (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)
/-- Defining formula for `firstOrderCorrection`. -/
theorem firstOrderCorrection_def : firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T
    dρ du dT = kineticResponseCLM R ρ u T Linv
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) := by rfl
/-- Simp-normal evaluation of `firstOrderCorrection`. -/
@[simp] theorem firstOrderCorrection_eq : firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u
    dt_T dρ du dT = (Linv (orthogCollProjCLM R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT
      dt_ρ dt_u dt_T dρ du dT)) : WeightedVelL2 R ρ u T) := by
  rw [firstOrderCorrection_def, kineticResponseCLM_apply]

/-- First-order deviatoric stress tensor `τ^(1) = K[S f^(0)]`. -/
def firstOrderDeviatoricStress : Matrix (Fin d) (Fin d) ℝ := transportMapCLM R ρ u T hR hρ hT
  Linv (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)
/-- Defining formula for `firstOrderDeviatoricStress`. -/
theorem firstOrderDeviatoricStress_def : firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ
    dt_u dt_T dρ du dT = transportMapCLM R ρ u T hR hρ hT Linv
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) := by rfl
/-- Factorization `τ^(1) = M₂^{dev}[f^(1)]`. -/
theorem firstOrderDeviatoricStress_eq_moment_firstOrderCorrection : firstOrderDeviatoricStress R ρ
    u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT = deviatoricMomentCLM R ρ u T hR hρ hT
      (firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT) := by rfl

/-- First-order heat flux vector `q^(1) = K_q[S f^(0)]`. -/
def firstOrderHeatFlux : EuclideanSpace ℝ (Fin d) := heatFluxTransportMapCLM R ρ u T hR hρ hT
  Linv (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)
/-- Defining formula for `firstOrderHeatFlux`. -/
theorem firstOrderHeatFlux_def : firstOrderHeatFlux R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T
    dρ du dT = heatFluxTransportMapCLM R ρ u T hR hρ hT Linv
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) := by rfl
/-- Factorization `q^(1) = M₃^{heat}[f^(1)]`. -/
theorem firstOrderHeatFlux_eq_moment_firstOrderCorrection : firstOrderHeatFlux R ρ u T hR hρ hT
    Linv dt_ρ dt_u dt_T dρ du dT = heatFluxMomentCLM R ρ u T hR hρ hT
      (firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT) := by rfl
end ChapmanEnskogOutputs

/-- Composition operator-norm bound `‖K‖ ≤ C_M * C_inv` from explicit component bounds. -/
theorem norm_transportMapCLM_le_of_le {C_M C_inv : ℝ}
    (hM : ‖deviatoricMomentCLM R ρ u T hR hρ hT‖ ≤ C_M) (hinv : ‖Linv‖ ≤ C_inv) :
    ‖transportMapCLM R ρ u T hR hρ hT Linv‖ ≤ C_M * C_inv := by
  rw [transportMapCLM_def]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hM
    ((norm_kineticResponseCLM_le R ρ u T Linv).trans hinv) (norm_nonneg _)
    ((norm_nonneg _).trans hM))
/-- Explicit operator-norm bound `‖K‖ ≤ √((d - 1)(d + 2) ρ) (R T) ‖L⁻¹‖` (`1 ≤ d`). -/
theorem norm_transportMapCLM_le (hd : 1 ≤ d) : ‖transportMapCLM R ρ u T hR hρ hT Linv‖ ≤
    √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * ‖Linv‖ :=
  norm_transportMapCLM_le_of_le R ρ u T hR hρ hT Linv (norm_deviatoricMomentCLM_le hd hR hρ hT)
    le_rfl
/-- Pointwise bound `‖K h‖ ≤ C_M * C_inv * ‖h‖` from explicit component bounds. -/
theorem norm_transportMapCLM_apply_le_of_le {C_M C_inv : ℝ}
    (hM : ‖deviatoricMomentCLM R ρ u T hR hρ hT‖ ≤ C_M) (hinv : ‖Linv‖ ≤ C_inv)
    (h : WeightedVelL2 R ρ u T) : ‖transportMapCLM R ρ u T hR hρ hT Linv h‖ ≤ C_M * C_inv * ‖h‖ :=
  ((transportMapCLM R ρ u T hR hρ hT Linv).le_opNorm h).trans (mul_le_mul_of_nonneg_right
    (norm_transportMapCLM_le_of_le R ρ u T hR hρ hT Linv hM hinv) (norm_nonneg h))
/-- Explicit pointwise bound `‖K h‖ ≤ √((d - 1)(d + 2) ρ) (R T) ‖L⁻¹‖ ‖h‖` (`1 ≤ d`). -/
theorem norm_transportMapCLM_apply_le (hd : 1 ≤ d) (h : WeightedVelL2 R ρ u T) :
    ‖transportMapCLM R ρ u T hR hρ hT Linv h‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * ‖Linv‖ * ‖h‖ :=
  norm_transportMapCLM_apply_le_of_le R ρ u T hR hρ hT Linv
    (norm_deviatoricMomentCLM_le hd hR hρ hT) le_rfl h

section StressAndHeatBounds
variable {C_M C_Q C_inv C_S normX dt_ρ dt_T : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)}
  {dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- Abstract composite bound `‖τ^(1)‖ ≤ C_M * C_inv * C_S * normX`. -/
theorem norm_firstOrderDeviatoricStress_le_of_le
    (hM : ‖deviatoricMomentCLM R ρ u T hR hρ hT‖ ≤ C_M) (hinv : ‖Linv‖ ≤ C_inv)
    (hS : ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤ C_S * normX) :
    ‖firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
      C_M * C_inv * C_S * normX := by
  rw [firstOrderDeviatoricStress_def]; exact (norm_transportMapCLM_apply_le_of_le R ρ u T hR hρ hT
    Linv hM hinv _).trans ((mul_le_mul_of_nonneg_left hS (mul_nonneg ((norm_nonneg _).trans hM)
      ((norm_nonneg _).trans hinv))).trans_eq (by ring))
/-- Explicit composite bound `‖τ^(1)‖ ≤ C_M(d, ρ, R, T) * C_inv * C_S * normX` (`1 ≤ d`). -/
theorem norm_firstOrderDeviatoricStress_le (hd : 1 ≤ d) (hinv : ‖Linv‖ ≤ C_inv)
    (hS : ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤ C_S * normX) :
    ‖firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv * C_S * normX :=
  norm_firstOrderDeviatoricStress_le_of_le R ρ u T hR hρ hT Linv
    (norm_deviatoricMomentCLM_le hd hR hρ hT) hinv hS
/-- Pointwise stress bound `‖τ^(1)‖ ≤ C_M * C_inv * ‖S f^(0)‖` (`1 ≤ d`). -/
theorem norm_firstOrderDeviatoricStress_le_streaming (hd : 1 ≤ d) (hinv : ‖Linv‖ ≤ C_inv) :
    ‖firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv *
        ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ := by
  simpa only [mul_one] using norm_firstOrderDeviatoricStress_le R ρ u T hR hρ hT Linv hd hinv
    (C_S := 1) (one_mul _).ge
/-- Explicit gradient-norm stress bound using `norm_streamingMaxwellianLp_le` (`1 ≤ d`). -/
theorem norm_firstOrderDeviatoricStress_le_explicit (hd : 1 ≤ d) (hinv : ‖Linv‖ ≤ C_inv) :
    ‖firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv *
        ((|dt_ρ| + ‖dρ‖ * ‖u‖ + ρ * (d : ℝ) * ‖du‖) / √ρ +
          (ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) + R * T * ‖dρ‖ + ρ * R * ‖dT‖) / √(ρ * R * T) +
          √((d : ℝ) * ρ / 2) * ((|dt_T| + ‖dT‖ * ‖u‖ + 2 * T * ‖du‖) / T) +
          √(2 * ρ * (d : ℝ)) * ‖du‖ + √(((d : ℝ) + 2) * ρ * R / (2 * T)) * ‖dT‖) :=
  (norm_firstOrderDeviatoricStress_le_streaming R ρ u T hR hρ hT Linv hd hinv).trans
    (mul_le_mul_of_nonneg_left (norm_streamingMaxwellianLp_le hd hR hρ hT dt_ρ dt_u dt_T dρ du dT)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans hinv)))
/-- Composition operator-norm bound `‖K_q‖ ≤ C_Q * C_inv` from explicit component bounds. -/
theorem norm_heatFluxTransportMapCLM_le_of_le
    (hQ : ‖heatFluxMomentCLM R ρ u T hR hρ hT‖ ≤ C_Q) (hinv : ‖Linv‖ ≤ C_inv) :
    ‖heatFluxTransportMapCLM R ρ u T hR hρ hT Linv‖ ≤ C_Q * C_inv := by
  rw [heatFluxTransportMapCLM_def]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hQ ((norm_kineticResponseCLM_le R ρ u T Linv).trans hinv) (norm_nonneg _)
      ((norm_nonneg _).trans hQ))
/-- Explicit operator-norm bound on `heatFluxTransportMapCLM`. -/
theorem norm_heatFluxTransportMapCLM_le : ‖heatFluxTransportMapCLM R ρ u T hR hρ hT Linv‖ ≤
    √((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3) * ‖Linv‖ :=
  norm_heatFluxTransportMapCLM_le_of_le R ρ u T hR hρ hT Linv
    (norm_heatFluxMomentCLM_le hR hρ hT) le_rfl
/-- Explicit composite heat-flux bound. -/
theorem norm_firstOrderHeatFlux_le (hinv : ‖Linv‖ ≤ C_inv)
    (hS : ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤ C_S * normX) :
    ‖firstOrderHeatFlux R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
      √((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3) *
        C_inv * C_S * normX := by
  rw [firstOrderHeatFlux_def]; exact ((heatFluxTransportMapCLM R ρ u T hR hρ hT Linv).le_opNorm
    _).trans ((mul_le_mul (norm_heatFluxTransportMapCLM_le_of_le R ρ u T hR hρ hT Linv
      (norm_heatFluxMomentCLM_le hR hρ hT) hinv) hS (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans hinv))).trans_eq (by ring))
end StressAndHeatBounds

/-- `transportMapCLM R ρ u T hR hρ hT Linv h` is always a symmetric matrix. -/
theorem isSymm_transportMapCLM (h : WeightedVelL2 R ρ u T) :
    (transportMapCLM R ρ u T hR hρ hT Linv h).IsSymm := by
  rw [transportMapCLM_apply_eq, deviatoricMomentCLM_apply]; exact isSymm_deviatoricStress u _
/-- `transportMapCLM R ρ u T hR hρ hT Linv h` is traceless for `1 ≤ d`. -/
theorem trace_transportMapCLM (hd : 1 ≤ d) (h : WeightedVelL2 R ρ u T) :
    (transportMapCLM R ρ u T hR hρ hT Linv h).trace = 0 := by
  rw [transportMapCLM_apply_eq, deviatoricMomentCLM_apply]; exact trace_deviatoricStress hd u _
/-- `transportMapCLM` annihilates collision-invariant projections: `K (Π h) = 0`. -/
theorem transportMapCLM_collProj (h : WeightedVelL2 R ρ u T) :
    transportMapCLM R ρ u T hR hρ hT Linv (collProj R ρ u T h) = 0 := by
  rw [transportMapCLM_apply_eq, kineticResponseCLM_collProj, map_zero]
/-- Operator composition `(transportMapCLM ...).comp (collProj ...) = 0`. -/
theorem transportMapCLM_comp_collProj :
    (transportMapCLM R ρ u T hR hρ hT Linv).comp (collProj R ρ u T) = 0 :=
  ContinuousLinearMap.ext (transportMapCLM_collProj R ρ u T hR hρ hT Linv)
/-- `heatFluxTransportMapCLM` annihilates collision-invariant projections: `K_q (Π h) = 0`. -/
theorem heatFluxTransportMapCLM_collProj (h : WeightedVelL2 R ρ u T) :
    heatFluxTransportMapCLM R ρ u T hR hρ hT Linv (collProj R ρ u T h) = 0 := by
  rw [heatFluxTransportMapCLM_apply_eq, kineticResponseCLM_collProj, map_zero]
/-- Operator composition `(heatFluxTransportMapCLM ...).comp (collProj ...) = 0`. -/
theorem heatFluxTransportMapCLM_comp_collProj :
    (heatFluxTransportMapCLM R ρ u T hR hρ hT Linv).comp (collProj R ρ u T) = 0 :=
  ContinuousLinearMap.ext (heatFluxTransportMapCLM_collProj R ρ u T hR hρ hT Linv)
end CompositeMaps

/-! ### 2. Main Theorem: Bounded Kinetic-to-Stress Closure (Parts (i)--(v)) -/

section MainTheoremParts
section PointwiseMain
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
  (hT : 0 < T)

/-- **Main Theorem, Part (i) (Well-posed kinetic response)**: under Euler compatibility and
Fredholm solvability, `Π(S f^(0)) = 0` and `f^(1)` is the unique solution in `dom(L) ∩ N(L)ᗮ`
to `L g = S f^(0)`, given by `L⁻¹(S f^(0))`. -/
theorem main_well_posed_response (hd : 1 ≤ d)
    {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T}
    {Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ}
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) {dt_ρ dt_T : ℝ}
    {dt_u : EuclideanSpace ℝ (Fin d)} {dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) :
    let S := streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT
    let f1 := firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT
    collProj R ρ u T S = 0 ∧ (∃ hf1_dom : f1 ∈ L.domain,
      f1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L ⟨f1, hf1_dom⟩ = S) ∧
      (∀ g : L.domain, (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ →
        L g = S → (g : WeightedVelL2 R ρ u T) = f1) ∧ f1 = (Linv ⟨S,
          streamingMaxwellianLp_mem_orthog_of_euler hd hR hρ hT hEuler⟩ :
            WeightedVelL2 R ρ u T) :=
  have hProj := collProj_streamingMaxwellianLp_eq_zero_of_euler hd hR hρ hT hEuler
  ⟨hProj, ⟨hF.kineticResponseCLM_mem_domain _, kineticResponseCLM_apply_mem_orthog R ρ u T Linv _,
    hF.apply_kineticResponseCLM_of_collProj_eq_zero hProj⟩,
    fun g hg hLg ↦ hF.eq_kineticResponseCLM_of_apply_eq hProj g hg hLg,
    kineticResponseCLM_eq_linv_of_mem_orthog R ρ u T Linv
      (streamingMaxwellianLp_mem_orthog_of_euler hd hR hρ hT hEuler)⟩

/-- **Main Theorem, Part (ii) (Pointwise bounded transport map)**: explicit norm bounds on `K`
and `τ^(1)` under `‖Linv‖ ≤ C_inv`. -/
theorem main_bounded_transport_map (hd : 1 ≤ d)
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ)
    {C_inv : ℝ} (hinv : ‖Linv‖ ≤ C_inv) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖transportMapCLM R ρ u T hR hρ hT Linv‖ ≤
        √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv ∧
      ‖firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT‖ ≤
        √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv *
          ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ :=
  ⟨(norm_transportMapCLM_le R ρ u T hR hρ hT Linv hd).trans
      (mul_le_mul_of_nonneg_left hinv (by positivity)),
   norm_firstOrderDeviatoricStress_le_streaming R ρ u T hR hρ hT Linv hd hinv⟩

/-- Exact pressure-tensor decomposition for `f_ε = M + ε • f₁ + R_ε` (`f₁ ∈ N(L)ᗮ`). -/
theorem pressureMomentCLM_chapmanEnskog_eq {f1 : WeightedVelL2 R ρ u T}
    (hf1 : f1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ) (ε : ℝ) (R_eps : WeightedVelL2 R ρ u T) :
    pressureMomentCLM R ρ u T hR hρ hT (maxwellianLp R ρ u T hR hρ hT + ε • f1 + R_eps) =
      (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) + ε • deviatoricMomentCLM R ρ u T hR hρ hT f1 +
        pressureMomentCLM R ρ u T hR hρ hT R_eps := by
  rw [map_add, map_add, map_smul, pressureMomentCLM_maxwellianLp hR hρ hT,
    pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog hR hρ hT hf1]

/-- Exact deviatoric-stress decomposition for `f_ε = M + ε • f₁ + R_ε`. -/
theorem deviatoricMomentCLM_chapmanEnskog_eq (f1 : WeightedVelL2 R ρ u T) (ε : ℝ)
    (R_eps : WeightedVelL2 R ρ u T) :
    deviatoricMomentCLM R ρ u T hR hρ hT (maxwellianLp R ρ u T hR hρ hT + ε • f1 + R_eps) =
      ε • deviatoricMomentCLM R ρ u T hR hρ hT f1 +
        deviatoricMomentCLM R ρ u T hR hρ hT R_eps := by
  rw [map_add, map_add, map_smul, deviatoricMomentCLM_eq_zero_of_mem hR hρ hT
    (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT), zero_add]

/-- **Main Theorem, Part (iii) (Pointwise first-order constitutive decomposition)**: exact
pressure-tensor identity and `O(ε²)` error bounds for `pressureMomentCLM` and
`deviatoricMomentCLM`. -/
theorem main_pressure_decomposition (hd : 1 ≤ d)
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {ε C_R : ℝ}
    (R_eps : WeightedVelL2 R ρ u T) (hRem : ‖R_eps‖ ≤ C_R * ε ^ 2) :
    let S := streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT
    let f1 := firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT
    let f_eps := maxwellianLp R ρ u T hR hρ hT + ε • f1 + R_eps
    pressureMomentCLM R ρ u T hR hρ hT f_eps = (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • transportMapCLM R ρ u T hR hρ hT Linv S + pressureMomentCLM R ρ u T hR hρ hT R_eps ∧
      ‖pressureMomentCLM R ρ u T hR hρ hT f_eps - ((ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ε • transportMapCLM R ρ u T hR hρ hT Linv S)‖ ≤
        √((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T) * C_R * ε ^ 2 ∧
      ‖deviatoricMomentCLM R ρ u T hR hρ hT f_eps -
          ε • transportMapCLM R ρ u T hR hρ hT Linv S‖ ≤
        √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_R * ε ^ 2 := by
  intro S f1 f_eps
  have hP_eq : pressureMomentCLM R ρ u T hR hρ hT f_eps = (ρ * R * T) •
      (1 : Matrix (Fin d) (Fin d) ℝ) + ε • transportMapCLM R ρ u T hR hρ hT Linv S +
        pressureMomentCLM R ρ u T hR hρ hT R_eps := by
    dsimp only [f_eps, f1]; rw [firstOrderCorrection_def, pressureMomentCLM_chapmanEnskog_eq hR hρ
      hT (kineticResponseCLM_apply_mem_orthog R ρ u T Linv S) ε R_eps, ← transportMapCLM_apply_eq]
  refine ⟨hP_eq, ?_, ?_⟩
  · rw [hP_eq, add_sub_cancel_left]
    exact (((pressureMomentCLM R ρ u T hR hρ hT).le_opNorm R_eps).trans (mul_le_mul
      (norm_pressureMomentCLM_le hR hρ hT) hRem (norm_nonneg _) (by positivity))).trans_eq
      (by ring)
  · dsimp only [f_eps, f1]; rw [firstOrderCorrection_def, deviatoricMomentCLM_chapmanEnskog_eq,
      ← transportMapCLM_apply_eq, add_sub_cancel_left]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
    exact (((deviatoricMomentCLM R ρ u T hR hρ hT).le_opNorm R_eps).trans (mul_le_mul
      (norm_deviatoricMomentCLM_le hd hR hρ hT) hRem (norm_nonneg _) (by positivity))).trans_eq
      (by ring)

/-- **Main Theorem, Part (iv) (Necessity)**: vanishing `f^(1)` forces vanishing `τ^(1) = 0`. -/
theorem main_necessity (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
    (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∀ f1 : WeightedVelL2 R ρ u T, f1 = 0 → deviatoricMomentCLM R ρ u T hR hρ hT f1 = 0) ∧
      (firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT = 0 →
        firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT = 0) :=
  ⟨fun _ h ↦ by rw [h, map_zero],
   fun h ↦ by rw [firstOrderDeviatoricStress_eq_moment_firstOrderCorrection, h, map_zero]⟩
end PointwiseMain

section SpatialMain
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {R : ℝ} (hR : 0 < R)
  {ρ : Ω → ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ}
  {ρ_min ρ_max U_max T_min T_max : ℝ}

private lemma l2_sq_integrable_and_integral_le {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} {gnorm : Ω → ℝ} {C : ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg_int : Integrable (fun x ↦ gnorm x ^ 2) μ) (hpt : ∀ x : Ω, ‖f x‖ ≤ C * gnorm x) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ x, gnorm x ^ 2 ∂μ :=
  have hpt_sq (x : Ω) : ‖f x‖ ^ 2 ≤ C ^ 2 * gnorm x ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2).trans_eq (by ring)
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := (hg_int.const_mul (C ^ 2)).mono'
    (hf_meas.norm.pow 2) (Filter.Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt_sq x))
  ⟨hf_int, by rw [← integral_const_mul]; exact integral_mono hf_int (hg_int.const_mul _) hpt_sq⟩

/-- **Main Theorem, Part (ii) (Spatial `L²_x` bounded transport map)**: over `(Ω, μ)` with
uniform macroscopic bounds and `‖L_x⁻¹‖ ≤ C_inv`, `K_x[S_x]` is `L²_x`-integrable and bounded
by `C_M_max * C_inv * ‖S_field‖_{L²_x}`. -/
theorem main_spatial_bounded_transport_map (hd : 1 ≤ d)
    (hMac : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max)
    (Linv : ∀ x : Ω, ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ) {C_inv : ℝ}
    (hLinv : ∀ x : Ω, ‖Linv x‖ ≤ C_inv) (S_field : ∀ x : Ω, WeightedVelL2 R (ρ x) (u x) (T x))
    (hS_int : Integrable (fun x ↦ ‖S_field x‖ ^ 2) μ)
    (hK_meas : AEStronglyMeasurable (fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (Linv x) (S_field x)) μ) :
    let C_M_max := √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ_max) * (R * T_max)
    let K_field := fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (Linv x) (S_field x)
    Integrable (fun x ↦ ‖K_field x‖ ^ 2) μ ∧
      ∫ x, ‖K_field x‖ ^ 2 ∂μ ≤ (C_M_max * C_inv) ^ 2 * ∫ x, ‖S_field x‖ ^ 2 ∂μ ∧
      √(∫ x, ‖K_field x‖ ^ 2 ∂μ) ≤ C_M_max * C_inv * √(∫ x, ‖S_field x‖ ^ 2 ∂μ) := by
  intro C_M_max K_field
  have hMac' := (isUniformlyBoundedMacroscopic_iff ρ u T ρ_min ρ_max U_max T_min T_max).mp hMac
  have hρ_max := hMac'.1.le.trans hMac'.2.1; have hT_max := hMac'.2.2.2.1.le.trans hMac'.2.2.2.2.1
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hC_M_nn : 0 ≤ C_M_max := by dsimp [C_M_max]; positivity
  obtain ⟨hK_int, hint_le⟩ := l2_sq_integrable_and_integral_le μ hK_meas hS_int
    (gnorm := fun x ↦ ‖S_field x‖) fun x ↦ norm_transportMapCLM_apply_le_of_le R (ρ x) (u x)
      (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) (Linv x)
      (hMac.norm_deviatoricMomentCLM_le hd hR x) (hLinv x) (S_field x)
  refine ⟨hK_int, hint_le, ?_⟩
  by_cases hne : Nonempty Ω
  · obtain ⟨x₀⟩ := hne; exact (Real.sqrt_le_sqrt hint_le).trans_eq <| by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC_M_nn
        ((norm_nonneg (Linv x₀)).trans (hLinv x₀)))]
  · have : IsEmpty Ω := not_nonempty_iff.mp hne; simp [integral_of_isEmpty]

/-- **Main Theorem, Part (iii) (Spatial `L²_x` constitutive decomposition)**: under uniform
macroscopic bounds and `‖R_ε‖_{L²_x L²_v} ≤ C_R ε²`, `P = p I + ε M₂^{dev}[f₁] + O(ε²)` in
`L²_x(Ω, μ)`. -/
theorem main_spatial_pressure_decomposition
    (hMac : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max)
    (f1 : ∀ x : Ω, WeightedVelL2 R (ρ x) (u x) (T x))
    (hf1 : ∀ x : Ω, f1 x ∈ (collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ)
    {ε C_R : ℝ} (R_eps : ∀ x : Ω, WeightedVelL2 R (ρ x) (u x) (T x))
    (hRem_int : Integrable (fun x ↦ ‖R_eps x‖ ^ 2) μ)
    (hRem_norm : √(∫ x, ‖R_eps x‖ ^ 2 ∂μ) ≤ C_R * ε ^ 2)
    (hP_meas : AEStronglyMeasurable (fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (R_eps x)) μ) :
    let f_eps := fun x ↦ maxwellianLp R (ρ x) (u x) (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) +
      ε • f1 x + R_eps x
    let err := fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (f_eps x) - ((ρ x * R * T x) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • deviatoricMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) (f1 x))
    Integrable (fun x ↦ ‖err x‖ ^ 2) μ ∧ √(∫ x, ‖err x‖ ^ 2 ∂μ) ≤
      √((d : ℝ) * ((d : ℝ) + 2) * ρ_max) * (R * T_max) * C_R * ε ^ 2 := by
  intro f_eps err; let C_P_max := √((d : ℝ) * ((d : ℝ) + 2) * ρ_max) * (R * T_max)
  have hMac' := (isUniformlyBoundedMacroscopic_iff ρ u T ρ_min ρ_max U_max T_min T_max).mp hMac
  have hρ_max := hMac'.1.le.trans hMac'.2.1; have hT_max := hMac'.2.2.2.1.le.trans hMac'.2.2.2.2.1
  have hC_P_nn : 0 ≤ C_P_max := by dsimp [C_P_max]; positivity
  have herr_eq (x : Ω) : err x = pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (R_eps x) := by
    dsimp [err, f_eps]; rw [pressureMomentCLM_chapmanEnskog_eq hR (hMac.rho_pos x)
      (hMac.temp_pos x) (hf1 x) ε (R_eps x), add_sub_cancel_left]
  obtain ⟨herr_int, hint_le⟩ := l2_sq_integrable_and_integral_le μ
    (hP_meas.congr (Filter.Eventually.of_forall fun x ↦ (herr_eq x).symm)) hRem_int
    (gnorm := fun x ↦ ‖R_eps x‖) fun x ↦ by
      rw [herr_eq x]; exact ((pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
        (hMac.temp_pos x)).le_opNorm (R_eps x)).trans
        (mul_le_mul_of_nonneg_right (hMac.norm_pressureMomentCLM_le hR x) (norm_nonneg _))
  refine ⟨herr_int, (Real.sqrt_le_sqrt hint_le).trans ?_⟩
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_P_nn, mul_assoc C_P_max C_R (ε ^ 2)]
  exact mul_le_mul_of_nonneg_left hRem_norm hC_P_nn
end SpatialMain

section DomainSpecializations
/-- Periodic-box `\mathbb{T}^d` instantiation of parts (ii) and (iii) in `L²_x`. -/
theorem periodicBox_spatial_transport_closure {d : ℕ} {R : ℝ} (hR : 0 < R) (a b : Fin d → ℝ)
    {ρ : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)} {T : (Fin d → ℝ) → ℝ}
    {ρ_min ρ_max U_max T_min T_max : ℝ}
    (hMac : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max)
    (Linv : ∀ x, ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ)
    (S_field : ∀ x, WeightedVelL2 R (ρ x) (u x) (T x)) (hd : 1 ≤ d) {C_inv : ℝ}
    (hLinv : ∀ x, ‖Linv x‖ ≤ C_inv)
    (hS_int : Integrable (fun x ↦ ‖S_field x‖ ^ 2) (volume.restrict (PeriodicBox.boxDomain a b)))
    (hK_meas : AEStronglyMeasurable (fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (Linv x) (S_field x))
      (volume.restrict (PeriodicBox.boxDomain a b))) {ε C_R : ℝ}
    (R_eps : ∀ x, WeightedVelL2 R (ρ x) (u x) (T x))
    (hRem_int : Integrable (fun x ↦ ‖R_eps x‖ ^ 2) (volume.restrict (PeriodicBox.boxDomain a b)))
    (hRem_norm : √(∫ x, ‖R_eps x‖ ^ 2 ∂volume.restrict (PeriodicBox.boxDomain a b)) ≤ C_R * ε ^ 2)
    (hP_meas : AEStronglyMeasurable (fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (R_eps x))
      (volume.restrict (PeriodicBox.boxDomain a b))) :
    let μ := volume.restrict (PeriodicBox.boxDomain a b)
    let K_field := fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (Linv x) (S_field x)
    let f_eps := fun x ↦ maxwellianLp R (ρ x) (u x) (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) +
      ε • kineticResponseCLM R (ρ x) (u x) (T x) (Linv x) (S_field x) + R_eps x
    let err := fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (f_eps x) - ((ρ x * R * T x) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • K_field x)
    (Integrable (fun x ↦ ‖K_field x‖ ^ 2) μ ∧ √(∫ x, ‖K_field x‖ ^ 2 ∂μ) ≤ √(((d : ℝ) - 1) *
      ((d : ℝ) + 2) * ρ_max) * (R * T_max) * C_inv * √(∫ x, ‖S_field x‖ ^ 2 ∂μ)) ∧
    (Integrable (fun x ↦ ‖err x‖ ^ 2) μ ∧ √(∫ x, ‖err x‖ ^ 2 ∂μ) ≤ √((d : ℝ) * ((d : ℝ) + 2) *
      ρ_max) * (R * T_max) * C_R * ε ^ 2) :=
  have h1 := main_spatial_bounded_transport_map _ hR hd hMac Linv hLinv S_field hS_int hK_meas
  ⟨⟨h1.1, h1.2.2⟩, main_spatial_pressure_decomposition _ hR hMac (fun x ↦ kineticResponseCLM R
    (ρ x) (u x) (T x) (Linv x) (S_field x)) (fun x ↦ kineticResponseCLM_apply_mem_orthog R (ρ x)
    (u x) (T x) (Linv x) (S_field x)) R_eps hRem_int hRem_norm hP_meas⟩

/-- Whole-space `\mathbb{R}^d` instantiation of parts (ii) and (iii) in `L²_x`. -/
theorem wholeSpace_spatial_transport_closure {d : ℕ} {R : ℝ} (hR : 0 < R)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → ℝ} {ρ_min ρ_max U_max T_min T_max : ℝ}
    (hMac : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max)
    (Linv : ∀ x, ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ)
    (S_field : ∀ x, WeightedVelL2 R (ρ x) (u x) (T x)) (hd : 1 ≤ d) {C_inv : ℝ}
    (hLinv : ∀ x, ‖Linv x‖ ≤ C_inv) (hS_int : Integrable (fun x ↦ ‖S_field x‖ ^ 2) volume)
    (hK_meas : AEStronglyMeasurable (fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (Linv x) (S_field x)) volume) {ε C_R : ℝ}
    (R_eps : ∀ x, WeightedVelL2 R (ρ x) (u x) (T x))
    (hRem_int : Integrable (fun x ↦ ‖R_eps x‖ ^ 2) volume)
    (hRem_norm : √(∫ x, ‖R_eps x‖ ^ 2) ≤ C_R * ε ^ 2)
    (hP_meas : AEStronglyMeasurable (fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR
      (hMac.rho_pos x) (hMac.temp_pos x) (R_eps x)) volume) :
    let K_field := fun x ↦ transportMapCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (Linv x) (S_field x)
    let f_eps := fun x ↦ maxwellianLp R (ρ x) (u x) (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) +
      ε • kineticResponseCLM R (ρ x) (u x) (T x) (Linv x) (S_field x) + R_eps x
    let err := fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (f_eps x) - ((ρ x * R * T x) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • K_field x)
    (Integrable (fun x ↦ ‖K_field x‖ ^ 2) volume ∧ √(∫ x, ‖K_field x‖ ^ 2) ≤ √(((d : ℝ) - 1) *
      ((d : ℝ) + 2) * ρ_max) * (R * T_max) * C_inv * √(∫ x, ‖S_field x‖ ^ 2)) ∧
    (Integrable (fun x ↦ ‖err x‖ ^ 2) volume ∧ √(∫ x, ‖err x‖ ^ 2) ≤ √((d : ℝ) * ((d : ℝ) + 2) *
      ρ_max) * (R * T_max) * C_R * ε ^ 2) :=
  have h1 := main_spatial_bounded_transport_map _ hR hd hMac Linv hLinv S_field hS_int hK_meas
  ⟨⟨h1.1, h1.2.2⟩, main_spatial_pressure_decomposition _ hR hMac (fun x ↦ kineticResponseCLM R
    (ρ x) (u x) (T x) (Linv x) (S_field x)) (fun x ↦ kineticResponseCLM_apply_mem_orthog R (ρ x)
    (u x) (T x) (Linv x) (S_field x)) R_eps hRem_int hRem_norm hP_meas⟩
end DomainSpecializations

section NoConverse
private lemma spatialGradVec_smul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    spatialGradVec (c • f) = c • spatialGradVec f := by ext i; simp [spatialGradVec_apply]

private def negOrthProjOperator {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T :=
  (-(ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T)).toLinearMap.toPMap ⊤

private lemma isFredholmPseudoinverse_negOrthProjOperator {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    IsFredholmPseudoinverse R ρ u T (negOrthProjOperator R ρ u T)
      (-ContinuousLinearMap.id ℝ ↥(collisionInvariantSubspace R ρ u T)ᗮ) := by
  let L := negOrthProjOperator R ρ u T
  have hL (g : L.domain) : L g = -(g.1 - collProj R ρ u T g.1) := rfl
  refine (isFredholmPseudoinverse_iff R ρ u T L _).mpr ⟨?_, le_antisymm ?_ ?_, ?_, ?_⟩
  · ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ L.mem_ker_iff.mpr ⟨⟨x, Submodule.mem_top⟩, rfl, by
        rw [hL, (collProj_eq_self_iff hR hρ hT).mpr hx, sub_self, neg_zero]⟩⟩
    obtain ⟨g, rfl, hLg⟩ := L.mem_ker_iff.mp hx; rw [hL, neg_eq_zero, sub_eq_zero] at hLg
    exact (collProj_eq_self_iff hR hρ hT).mp hLg.symm
  · rintro _ ⟨g, rfl⟩; exact Submodule.neg_mem _ (sub_collProj_mem_orthogonal R ρ u T g.1)
  · exact fun h hh ↦ ⟨⟨-h, Submodule.mem_top⟩, by
      change -(-h - collProj R ρ u T (-h)) = h
      rw [map_neg, (collProj_eq_zero_iff R ρ u T).mpr hh, neg_zero, sub_zero, neg_neg]⟩
  · exact fun h ↦ ⟨Submodule.mem_top, by
      change -(-h.1 - collProj R ρ u T (-h.1)) = h.1
      rw [map_neg, (collProj_eq_zero_iff R ρ u T).mpr h.2, neg_zero, sub_zero, neg_neg]⟩
  · exact fun g hg _ ↦ Subtype.ext <| by
      change -(L g) = g.1; rw [hL, (collProj_eq_zero_iff R ρ u T).mpr hg, sub_zero, neg_neg]

/-- Unconditional nontriviality of `ker M₂^{dev} ∩ N(L)ᗮ` (`1 ≤ d`). -/
theorem main_no_converse_kernel {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ f1 : WeightedVelL2 R ρ u T, f1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧
      f1 ≠ 0 ∧ deviatoricMomentCLM R ρ u T hR hρ hT f1 = 0 :=
  have ⟨g, hg_ne, hg_orth, hg_dev⟩ :=
    exists_nonzero_mem_orthog_ker_deviatoricMomentCLM hd hR hρ hT
  ⟨g, hg_orth, hg_ne, hg_dev⟩

/-- **Main Theorem, Part (v) (No converse on the full transport map `K[S f^(0)]`)**:
vanishing `K[S f^(0)] = 0` under Euler compatibility and Fredholm solvability does NOT imply
`f^(1) = R_L[S f^(0)] = 0`. -/
theorem main_no_converse {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ¬ (∀ (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
        (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
          ↥(collisionInvariantSubspace R ρ u T)ᗮ), IsFredholmPseudoinverse R ρ u T L Linv →
        ∀ (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
          (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT →
          transportMapCLM R ρ u T hR hρ hT Linv
            (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) = 0 →
          kineticResponseCLM R ρ u T Linv
            (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) = 0) := by
  intro hall
  let L := negOrthProjOperator R ρ u T
  let Linv := -ContinuousLinearMap.id ℝ ↥(collisionInvariantSubspace R ρ u T)ᗮ
  let i₀ : Fin d := ⟨0, hd⟩; let dT := EuclideanSpace.proj (𝕜 := ℝ) i₀
  let dρ := -(ρ / T) • dT
  have hv0 : velocityGradMatrix (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] _) = 0 := by ext i j; simp
  have hEuler : IsCompressibleEulerAt R ρ u T (-dρ u) 0 (-dT u) dρ 0 dT := by
    rw [isCompressibleEulerAt_iff]
    refine ⟨by rw [eulerMassResidual_def, velocityDivergence_def, hv0]; simp, ?_,
      by rw [eulerTempResidual_def, velocityDivergence_def, hv0]; simp⟩
    rw [eulerMomentumResidual_def]; simp only [zero_apply, add_zero, smul_zero, zero_add]
    rw [show dρ = -(ρ / T) • dT from rfl, spatialGradVec_smul, smul_smul, ← add_smul,
      show (R * T) * -(ρ / T) + ρ * R = 0 by field_simp [hT.ne']; ring, zero_smul]
  have hS_eq : streamingMaxwellianLp R ρ u T hR hρ hT (-dρ u) 0 (-dT u) dρ 0 dT =
      thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT) := by
    rw [streamingMaxwellianLp_eq_burnett_add_sonine_of_euler hd hR hρ hT hEuler,
      show deviatoricStrain 0 = 0 from by ext i j; simp [velocityDivergence_def, hv0],
      shearBurnettLp_def]; simp
  have hR_eq : kineticResponseCLM R ρ u T Linv (streamingMaxwellianLp R ρ u T hR hρ hT (-dρ u) 0
      (-dT u) dρ 0 dT) = -thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT) := by
    rw [hS_eq, kineticResponseCLM_eq_linv_of_mem_orthog R ρ u T Linv
      (thermalSonineLp_mem_orthog hR hρ hT _)]; rfl
  have hf1_zero := hall L Linv (isFredholmPseudoinverse_negOrthProjOperator R ρ u T hR hρ hT)
    (-dρ u) 0 (-dT u) dρ dT 0 hEuler <| by
      rw [transportMapCLM_apply_eq, hR_eq, map_neg, deviatoricMomentCLM_thermalSonineLp, neg_zero]
  rw [hR_eq, neg_eq_zero] at hf1_zero
  have hsq := congrArg (‖·‖ ^ 2) hf1_zero
  rw [norm_sq_thermalSonineLp hR hρ hT, norm_zero, zero_pow two_ne_zero] at hsq
  have hle : (1 : ℝ) ≤ ‖spatialGradVec dT‖ := by
    simpa [spatialGradVec_apply, dT] using PiLp.norm_apply_le (spatialGradVec dT) i₀
  linarith [show 0 < (((d : ℝ) + 2) / (2 * T)) * ρ * R * ‖spatialGradVec dT‖ ^ 2 by positivity]
end NoConverse
end MainTheoremParts

/-! ### 3. Corollaries: Necessity, Parity Preservation, and Constitutive Recovery -/

section Corollaries
/-- **Deterministic necessity of `f^(1)`**: nonzero deviatoric stress forces nonzero `f^(1)`. -/
theorem necessity_of_first_order_correction {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
    (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∀ f1 : WeightedVelL2 R ρ u T, deviatoricMomentCLM R ρ u T hR hρ hT f1 ≠ 0 → f1 ≠ 0) ∧
      (firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT ≠ 0 →
        firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT ≠ 0) :=
  ⟨fun _ hne h0 ↦ hne (by rw [h0, map_zero]), fun hne h0 ↦
    hne (by rw [firstOrderDeviatoricStress_eq_moment_firstOrderCorrection, h0, map_zero])⟩

/-- Spatial non-vanishing of `f^(1)` whenever `τ^(1)` is nonzero at some point or in `L²_x`. -/
theorem exists_spatial_firstOrderCorrection_ne_zero_of_stress {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {R : ℝ} (hR : 0 < R) {ρ : Ω → ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ} (hρ : ∀ x, 0 < ρ x) (hT : ∀ x, 0 < T x)
    (Linv : ∀ x : Ω, ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ) (dt_ρ : Ω → ℝ)
    (dt_u : Ω → EuclideanSpace ℝ (Fin d)) (dt_T : Ω → ℝ)
    (dρ : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ((∃ x : Ω, firstOrderDeviatoricStress R (ρ x) (u x) (T x) hR (hρ x) (hT x) (Linv x)
        (dt_ρ x) (dt_u x) (dt_T x) (dρ x) (du x) (dT x) ≠ 0) →
      ∃ x : Ω, firstOrderCorrection R (ρ x) (u x) (T x) hR (hρ x) (hT x) (Linv x)
        (dt_ρ x) (dt_u x) (dt_T x) (dρ x) (du x) (dT x) ≠ 0) ∧
    (0 < ∫ x, ‖firstOrderDeviatoricStress R (ρ x) (u x) (T x) hR (hρ x) (hT x) (Linv x)
        (dt_ρ x) (dt_u x) (dt_T x) (dρ x) (du x) (dT x)‖ ^ 2 ∂μ →
      ∃ x : Ω, firstOrderCorrection R (ρ x) (u x) (T x) hR (hρ x) (hT x) (Linv x)
        (dt_ρ x) (dt_u x) (dt_T x) (dρ x) (du x) (dT x) ≠ 0) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (necessity_of_first_order_correction hR (hρ x) (hT x) (Linv x)
      (dt_ρ x) (dt_u x) (dt_T x) (dρ x) (du x) (dT x)).2 hx⟩, fun hint ↦ ?_⟩
  by_contra! hall
  simp_rw [firstOrderDeviatoricStress_eq_moment_firstOrderCorrection, hall, map_zero] at hint
  simp at hint

/-- Velocity reflection parity around `u`: `g` is even in `v - u` (`g(2u - v) = g(v)` a.e.). -/
def IsVelEvenCentered {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (g : WeightedVelL2 R ρ u T) : Prop := (fun v ↦ g ((2 : ℝ) • u - v)) =ᵐ[volume] g
/-- Defining characterization of `IsVelEvenCentered`. -/
@[simp, grind =] theorem isVelEvenCentered_iff {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (g : WeightedVelL2 R ρ u T) :
    IsVelEvenCentered u g ↔ (fun v ↦ g ((2 : ℝ) • u - v)) =ᵐ[volume] g := by rfl

/-- Velocity reflection parity around `u`: `g` is odd in `v - u` (`g(2u - v) = -g(v)` a.e.). -/
def IsVelOddCentered {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (g : WeightedVelL2 R ρ u T) : Prop := (fun v ↦ g ((2 : ℝ) • u - v)) =ᵐ[volume] fun v ↦ -g v
/-- Defining characterization of `IsVelOddCentered`. -/
@[simp, grind =] theorem isVelOddCentered_iff {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (g : WeightedVelL2 R ρ u T) :
    IsVelOddCentered u g ↔ (fun v ↦ g ((2 : ℝ) • u - v)) =ᵐ[volume] fun v ↦ -g v := by rfl

private lemma integral_eq_zero_of_velReflect_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : (fun v ↦ F ((2 : ℝ) • u - v)) =ᵐ[volume] fun v ↦ -F v) : ∫ v, F v = 0 := by
  have hcomp := integral_sub_left_eq_self F volume ((2 : ℝ) • u)
  have hneg : ∫ v, F ((2 : ℝ) • u - v) = -∫ v, F v := by rw [integral_congr_ae hodd, integral_neg]
  linarith

private lemma velReflect_coord {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ((2 : ℝ) • u - v) k - u k = -(v k - u k) := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Any Burnett shear mode `shearBurnettLp ... S` is `IsVelEvenCentered`. -/
theorem shearBurnettLp_isVelEvenCentered {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsVelEvenCentered u (shearBurnettLp R ρ u T hR hρ hT S) := by
  rw [isVelEvenCentered_iff]; have hcoe := coeFn_shearBurnettLp (u := u) hR hρ hT S
  filter_upwards [(Measure.measurePreserving_sub_left volume
    ((2 : ℝ) • u)).quasiMeasurePreserving.ae hcoe, hcoe] with v hv1 hv2
  have href : (2 : ℝ) • u - v - u = -(v - u) := by module
  rw [hv1, hv2]; simp only [maxwellianRT_apply, deviatoricQuadWeight_apply, href, norm_neg,
    velReflect_coord, neg_mul_neg]

/-- Any Sonine thermal mode `thermalSonineLp ... gT` is `IsVelOddCentered`. -/
theorem thermalSonineLp_isVelOddCentered {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    IsVelOddCentered u (thermalSonineLp R ρ u T hR hρ hT gT) := by
  rw [isVelOddCentered_iff]; have hcoe := coeFn_thermalSonineLp (u := u) hR hρ hT gT
  filter_upwards [(Measure.measurePreserving_sub_left volume
    ((2 : ℝ) • u)).quasiMeasurePreserving.ae hcoe, hcoe] with v hv1 hv2
  have href : (2 : ℝ) • u - v - u = -(v - u) := by module
  rw [hv1, hv2]; simp only [maxwellianRT_apply, sonineCoordWeight_apply, href, norm_neg,
    velReflect_coord, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Every even-in-`(v - u)` function has zero heat-flux third moment. -/
theorem heatFluxMomentCLM_eq_zero_of_isVelEvenCentered {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} (hg : IsVelEvenCentered u g) :
    heatFluxMomentCLM R ρ u T hR hρ hT g = 0 := by
  ext i; rw [heatFluxMomentCLM_apply, heatFluxVector_apply, PiLp.zero_apply]
  refine integral_eq_zero_of_velReflect_neg u ?_
  filter_upwards [(isVelEvenCentered_iff u g).mp hg] with v hv
  rw [show (2 : ℝ) • u - v - u = -(v - u) by module, norm_neg, velReflect_coord, hv]; ring

/-- Every odd-in-`(v - u)` function has zero deviatoric second moment. -/
theorem deviatoricMomentCLM_eq_zero_of_isVelOddCentered {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} (hg : IsVelOddCentered u g) :
    deviatoricMomentCLM R ρ u T hR hρ hT g = 0 := by
  rw [deviatoricMomentCLM_apply, deviatoricStress_def]
  suffices pressureTensor u g = 0 by rw [this, Elasticity.deviatoric_zero]
  ext i j; rw [pressureTensor_apply, Matrix.zero_apply]
  refine integral_eq_zero_of_velReflect_neg u ?_
  filter_upwards [(isVelOddCentered_iff u g).mp hg] with v hv
  rw [velReflect_coord u v i, velReflect_coord u v j, hv]; ring

section ConstitutiveCorollaries
variable {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R)
  (hρ : 0 < ρ) (hT : 0 < T) (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
    ↥(collisionInvariantSubspace R ρ u T)ᗮ) {dt_ρ dt_T : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)}
  {dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
include hd

/-- **Constitutive recovery (Newtonian viscous stress)**: `τ^(1) = (-2 ρ R T c_μ) • S` when
`R_L` scales the Burnett shear mode by `-c_μ` and annihilates the deviatoric Sonine moment. -/
theorem constitutive_closure_of_spectral_action
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) {c_mu : ℝ}
    (hBurnett : kineticResponseCLM R ρ u T Linv (shearBurnettLp R ρ u T hR hρ hT
      (deviatoricStrain du)) = (-c_mu) • shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du))
    (hSonine : deviatoricMomentCLM R ρ u T hR hρ hT (kineticResponseCLM R ρ u T Linv
      (thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT))) = 0) :
    firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT =
      (-2 * ρ * R * T * c_mu) • deviatoricStrain du := by
  rw [firstOrderDeviatoricStress_def, transportMapCLM_apply_eq,
    streamingMaxwellianLp_eq_burnett_add_sonine_of_euler hd hR hρ hT hEuler, map_add, map_add,
    hBurnett, map_smul, hSonine, add_zero, deviatoricMomentCLM_shearBurnettLp hd hR hρ hT
      (isSymm_deviatoricStrain du) (trace_deviatoricStrain hd du), smul_smul]; congr 1; ring

/-- **Constitutive recovery (Fourier heat flux)**: `q^(1) = (-((d+2)/2) ρ R² T c_κ) • ∇T` when
`R_L` scales the Sonine thermal mode by `-c_κ` and annihilates the Burnett heat flux. -/
theorem heat_flux_closure_of_spectral_action
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) {c_kappa : ℝ}
    (hSonine : kineticResponseCLM R ρ u T Linv (thermalSonineLp R ρ u T hR hρ hT
      (spatialGradVec dT)) = (-c_kappa) • thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT))
    (hBurnett : heatFluxMomentCLM R ρ u T hR hρ hT (kineticResponseCLM R ρ u T Linv
      (shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du))) = 0) :
    firstOrderHeatFlux R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT =
      (-(((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T * c_kappa)) • spatialGradVec dT := by
  rw [firstOrderHeatFlux_def, heatFluxTransportMapCLM_apply_eq,
    streamingMaxwellianLp_eq_burnett_add_sonine_of_euler hd hR hρ hT hEuler, map_add, map_add,
    hBurnett, zero_add, hSonine, map_smul,
    heatFluxMomentCLM_thermalSonineLp hR hρ hT (spatialGradVec dT), smul_smul]; congr 1; ring

/-- **Parity-preservation sufficient criterion**: if `kineticResponseCLM ... Linv` preserves even
and odd velocity parity around `u` and scales the Burnett and Sonine modes, both Newton's
viscous stress law and Fourier's heat-flux law hold simultaneously. -/
theorem constitutive_and_heat_flux_closure_of_parity
    (hEven : ∀ g, IsVelEvenCentered u g → IsVelEvenCentered u (kineticResponseCLM R ρ u T Linv g))
    (hOdd : ∀ g, IsVelOddCentered u g → IsVelOddCentered u (kineticResponseCLM R ρ u T Linv g))
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) {c_mu c_kappa : ℝ}
    (hBurnett : kineticResponseCLM R ρ u T Linv (shearBurnettLp R ρ u T hR hρ hT
      (deviatoricStrain du)) = (-c_mu) • shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du))
    (hSonine : kineticResponseCLM R ρ u T Linv (thermalSonineLp R ρ u T hR hρ hT
      (spatialGradVec dT)) = (-c_kappa) • thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT)) :
    firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT =
        (-2 * ρ * R * T * c_mu) • deviatoricStrain du ∧
      firstOrderHeatFlux R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT =
        (-(((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T * c_kappa)) • spatialGradVec dT :=
  ⟨constitutive_closure_of_spectral_action hd hR hρ hT Linv hEuler hBurnett
      (deviatoricMomentCLM_eq_zero_of_isVelOddCentered hR hρ hT
        (hOdd _ (thermalSonineLp_isVelOddCentered u hR hρ hT (spatialGradVec dT)))),
   heat_flux_closure_of_spectral_action hd hR hρ hT Linv hEuler hSonine
      (heatFluxMomentCLM_eq_zero_of_isVelEvenCentered hR hρ hT
        (hEven _ (shearBurnettLp_isVelEvenCentered u hR hρ hT (deviatoricStrain du))))⟩
end ConstitutiveCorollaries
end Corollaries

/-! ### 4. Bundled Main Theorem and Joint Non-Vacuity Witness -/

section BundledMainTheorem
/-- **Main Theorem (Kinetic-to-macroscopic transport map, parts (i)--(v))**: pointwise bundled
statement combining well-posedness and uniqueness of `f^(1)`, bounds on `K` and `τ^(1)`,
first-order pressure-tensor decomposition, necessity of `f^(1)`, and converse refutation. -/
theorem kinetic_to_macroscopic_transport_map {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T}
    {Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ}
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) {C_inv : ℝ} (hinv : ‖Linv‖ ≤ C_inv)
    {dt_ρ dt_T : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)} {dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) {C_S normX : ℝ}
    (hS : ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤ C_S * normX)
    {ε C_R : ℝ} (R_eps : WeightedVelL2 R ρ u T) (hRem : ‖R_eps‖ ≤ C_R * ε ^ 2) :
    let S := streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT
    let f1 := firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT
    let tau1 := firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT
    let f_eps := maxwellianLp R ρ u T hR hρ hT + ε • f1 + R_eps
    (collProj R ρ u T S = 0 ∧ (∃ hf1_dom : f1 ∈ L.domain,
      f1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L ⟨f1, hf1_dom⟩ = S) ∧
      (∀ g : L.domain, (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ →
        L g = S → (g : WeightedVelL2 R ρ u T) = f1) ∧ f1 = (Linv ⟨S,
          streamingMaxwellianLp_mem_orthog_of_euler hd hR hρ hT hEuler⟩ :
            WeightedVelL2 R ρ u T)) ∧
    (‖transportMapCLM R ρ u T hR hρ hT Linv‖ ≤
        √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv ∧
      ‖tau1‖ ≤ √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_inv * C_S * normX) ∧
    (pressureMomentCLM R ρ u T hR hρ hT f_eps = (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • tau1 + pressureMomentCLM R ρ u T hR hρ hT R_eps ∧
      ‖pressureMomentCLM R ρ u T hR hρ hT f_eps - ((ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ε • tau1)‖ ≤ √((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T) * C_R * ε ^ 2) ∧
    (f1 = 0 → tau1 = 0) ∧ ((∃ g : WeightedVelL2 R ρ u T, g ∈ (collisionInvariantSubspace R ρ u T)ᗮ
      ∧ g ≠ 0 ∧ deviatoricMomentCLM R ρ u T hR hρ hT g = 0) ∧ ¬ (∀ (L' : WeightedVelL2 R ρ u T
        →ₗ.[ℝ] WeightedVelL2 R ρ u T) (Linv' : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
          ↥(collisionInvariantSubspace R ρ u T)ᗮ), IsFredholmPseudoinverse R ρ u T L' Linv' →
        ∀ (dt_ρ' : ℝ) (dt_u' : EuclideanSpace ℝ (Fin d)) (dt_T' : ℝ)
          (dρ' dT' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (du' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          IsCompressibleEulerAt R ρ u T dt_ρ' dt_u' dt_T' dρ' du' dT' → transportMapCLM R ρ u T
            hR hρ hT Linv' (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ' dt_u' dt_T' dρ' du' dT')
            = 0 → kineticResponseCLM R ρ u T Linv'
              (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ' dt_u' dt_T' dρ' du' dT') = 0)) :=
  ⟨main_well_posed_response hR hρ hT hd hF hEuler,
   ⟨(main_bounded_transport_map hR hρ hT hd Linv hinv dt_ρ dt_u dt_T dρ du dT).1,
    norm_firstOrderDeviatoricStress_le R ρ u T hR hρ hT Linv hd hinv hS⟩,
   ⟨(main_pressure_decomposition hR hρ hT hd Linv dt_ρ dt_u dt_T dρ du dT R_eps hRem).1,
    (main_pressure_decomposition hR hρ hT hd Linv dt_ρ dt_u dt_T dρ du dT R_eps hRem).2.1⟩,
   (main_necessity hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT).2,
   ⟨main_no_converse_kernel hd hR hρ hT, main_no_converse hd hR hρ hT⟩⟩

/-- **Joint Non-Vacuity Witness (`d = 3`)**: explicit `(R, ρ, T, u, du, dt_u, L, Linv, R_ε)`
jointly satisfying all hypotheses of `kinetic_to_macroscopic_transport_map` with
`τ^(1) ≠ 0` and `f^(1) ≠ 0`. -/
theorem exists_joint_main_theorem_witness :
    ∃ (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
      (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
      (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ)
      (C_inv dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin 3)) (dt_T : ℝ)
      (dρ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (du : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (dT : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (C_S normX ε C_R : ℝ)
      (R_eps : WeightedVelL2 R ρ u T), IsFredholmPseudoinverse R ρ u T L Linv ∧ ‖Linv‖ ≤ C_inv ∧
        IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT ∧
        ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤ C_S * normX ∧
        ‖R_eps‖ ≤ C_R * ε ^ 2 ∧ R_eps ≠ 0 ∧
        firstOrderDeviatoricStress R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT ≠ 0 ∧
        firstOrderCorrection R ρ u T hR hρ hT Linv dt_ρ dt_u dt_T dρ du dT ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let du : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight e0
  let dt_u := -du u
  have hdiv : velocityDivergence du = 0 := by rw [velocityDivergence_def, Matrix.trace]; simp [du,
    e0, EuclideanSpace.proj, velocityGradMatrix_apply, Fin.sum_univ_three]
  have hEuler : IsCompressibleEulerAt 1 1 u 1 0 dt_u 0 0 du 0 := by
    rw [isCompressibleEulerAt_iff]; refine ⟨by rw [eulerMassResidual_def, hdiv]; simp,
      by rw [eulerMomentumResidual_def]; ext i; simp [dt_u, spatialGradVec_apply],
      by rw [eulerTempResidual_def, hdiv]; simp⟩
  let L := negOrthProjOperator 1 1 u 1
  let Linv := -ContinuousLinearMap.id ℝ ↥(collisionInvariantSubspace 1 1 u 1)ᗮ
  have hF := isFredholmPseudoinverse_negOrthProjOperator 1 1 u 1 one_pos one_pos one_pos
  let S_b := shearBurnettLp 1 1 u 1 one_pos one_pos one_pos (deviatoricStrain du)
  have hS_eq : streamingMaxwellianLp 1 1 u 1 one_pos one_pos one_pos 0 dt_u 0 0 du 0 = S_b := by
    rw [streamingMaxwellianLp_eq_burnett_add_sonine_of_euler (by omega) one_pos one_pos one_pos
      hEuler, show spatialGradVec 0 = 0 from by ext i; simp, thermalSonineLp_def]; simp; rfl
  have hBurnett_act : kineticResponseCLM 1 1 u 1 Linv S_b = (-1 : ℝ) • S_b := by
    rw [kineticResponseCLM_eq_linv_of_mem_orthog 1 1 u 1 Linv
      (shearBurnettLp_mem_orthog (u := u) one_pos one_pos one_pos _)]; simp [Linv]; rfl
  have htau : firstOrderDeviatoricStress 1 1 u 1 one_pos one_pos one_pos Linv 0 dt_u 0 0 du 0 =
      (-2 : ℝ) • deviatoricStrain du := by
    rw [firstOrderDeviatoricStress_def, transportMapCLM_apply_eq, hS_eq, hBurnett_act, map_smul,
      deviatoricMomentCLM_shearBurnettLp (by omega) one_pos one_pos one_pos
        (isSymm_deviatoricStrain du) (trace_deviatoricStrain (by omega) du), smul_smul]; norm_num
  have htau_ne : firstOrderDeviatoricStress 1 1 u 1 one_pos one_pos one_pos Linv 0 dt_u 0 0 du 0 ≠
      0 := by
    intro h0; have h01 := congrFun (congrFun h0 0) 1
    rw [htau, Matrix.smul_apply, smul_eq_mul, deviatoricStrain_apply, hdiv, Matrix.zero_apply]
      at h01
    simp [du, e0, EuclideanSpace.proj, velocityGradMatrix_apply] at h01
  have hf1_ne := (necessity_of_first_order_correction one_pos one_pos one_pos Linv 0 dt_u 0 0 du 0
    ).2 htau_ne
  let R_eps := firstOrderCorrection 1 1 u 1 one_pos one_pos one_pos Linv 0 dt_u 0 0 du 0
  exact ⟨1, 1, u, 1, one_pos, one_pos, one_pos, L, Linv, 1, 0, dt_u, 0, 0, du, 0, 1,
    ‖streamingMaxwellianLp 1 1 u 1 one_pos one_pos one_pos 0 dt_u 0 0 du 0‖, 1, ‖R_eps‖, R_eps,
    hF, (norm_neg _).trans_le ContinuousLinearMap.norm_id_le, hEuler,
    (by rw [one_mul]), (by rw [one_pow, mul_one]), hf1_ne, htau_ne, hf1_ne⟩
end BundledMainTheorem
end Papers.arxiv_2511_05514
