module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stray-Field Interaction Kernels for Ultrathin Ferromagnetic Multilayers

This module formalizes the micromagnetic parameter definitions, rescalings, algebraic
identities (`unit_sphere_out_of_plane_identity` and `surface_diff_product_identity`),
exact stray-field interaction kernels (`K_vv`, `K_vs`, `K_sv`, `K_ss`), their symmetries
and closed-form evaluations, exact radial and two-dimensional planar integrals, and
small-thickness asymptotic expansions as `δ → 0+` from N. J. Dubicki, V. V. Slastikov,
A. Bernand-Mantel, and C. B. Muratov (arXiv:2505.14649).

All results are proved under standard Lean axioms.

## Main declarations

* `totalAnisotropy`, `qualityFactor`, `dmiStrength`, `scaledDelta`, `scaledField`, `scaledDMI`,
  `qualityFactor_eq_sum`, `unit_sphere_out_of_plane_identity`, `surface_diff_product_identity`:
  model parameters, rescaling relations, and algebraic identities.
* `kernelVV`, `kernelVS`, `kernelSV`, `kernelSS`, `kernelVS_eq_kernelSV_neg`, `kernelVS_zero`,
  `kernelVS_eq_closed_form`, `kernelVV_eq_closed_form`: exact stray-field kernels, symmetries,
  and closed-form `Real.arsinh`/square-root evaluations.
* `integral_radial_kernelSS`, `integral_planar_kernelSS`, `integral_radial_kernelVS`,
  `integral_planar_kernelVS`: exact radial and two-dimensional planar kernel integrals.
* `kernelVV_asymptotic`, `kernelVS_asymptotic`, `kernelSS_asymptotic`: small-thickness
  asymptotic expansions as `δ → 0+`.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{eq:K}`, `\label{eq:scaledb}`:
    `totalAnisotropy`, `qualityFactor`, `dmiStrength`, `scaledDelta`, `scaledField`, `scaledDMI`,
    `qualityFactor_eq_sum`.
  - `\label{s:reduced}` (kernel definitions and closed forms): `kernelVV`, `kernelVS`, `kernelSV`,
    `kernelSS`, `kernelVS_eq_kernelSV_neg`, `kernelVS_zero`, `kernelVS_eq_closed_form`,
    `kernelVV_eq_closed_form`, `unit_sphere_out_of_plane_identity`,
    `surface_diff_product_identity`.
  - `\label{eq:intKss}`, `\label{eq:intKvs}`: `integral_radial_kernelSS`,
    `integral_planar_kernelSS`, `integral_radial_kernelVS`, `integral_planar_kernelVS`.
  - `\label{eq:Kvvs}`, `\label{eq:Kvs}` and $K_{ss}^u$ asymptotics: `kernelVV_asymptotic`,
    `kernelVS_asymptotic`, `kernelSS_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_14649

open MeasureTheory Real Set Filter Topology

/-! ## Model Parameters, Rescaling, and Algebraic Identities -/

/-- Total magnetocrystalline anisotropy constant combining bulk anisotropy `Ku` and top/bottom
interfacial anisotropies `KsPos`, `KsNeg` across a layer of thickness `d`. -/
noncomputable def totalAnisotropy (Ku KsPos KsNeg d : ℝ) : ℝ :=
  Ku + (KsPos + KsNeg) / d

/-- Definitional equation for `totalAnisotropy`. -/
theorem totalAnisotropy_def (Ku KsPos KsNeg d : ℝ) :
    totalAnisotropy Ku KsPos KsNeg d = Ku + (KsPos + KsNeg) / d := rfl

/-- Material quality factor `Q = K / Kd`, the ratio of total anisotropy to the dipolar energy
constant `Kd`. -/
noncomputable def qualityFactor (Ku KsPos KsNeg d Kd : ℝ) : ℝ :=
  totalAnisotropy Ku KsPos KsNeg d / Kd

/-- Definitional equation for `qualityFactor`. -/
theorem qualityFactor_def (Ku KsPos KsNeg d Kd : ℝ) :
    qualityFactor Ku KsPos KsNeg d Kd = totalAnisotropy Ku KsPos KsNeg d / Kd := rfl

/-- Effective dimensionless interfacial DMI strength `κ = κ⁺ - κ⁻`. -/
def dmiStrength (kappaPos kappaNeg : ℝ) : ℝ :=
  kappaPos - kappaNeg

/-- Definitional equation for `dmiStrength`. -/
theorem dmiStrength_def (kappaPos kappaNeg : ℝ) :
    dmiStrength kappaPos kappaNeg = kappaPos - kappaNeg := rfl

/-- Rescaled dimensionless layer thickness `δ̄ = δ / √(Q - 1)`. -/
noncomputable def scaledDelta (δ Q : ℝ) : ℝ :=
  δ / √(Q - 1)

/-- Definitional equation for `scaledDelta`. -/
theorem scaledDelta_def (δ Q : ℝ) :
    scaledDelta δ Q = δ / √(Q - 1) := rfl

/-- Rescaled external magnetic field `h̄ = h / (Q - 1)`. -/
noncomputable def scaledField (h Q : ℝ) : ℝ :=
  h / (Q - 1)

/-- Definitional equation for `scaledField`. -/
theorem scaledField_def (h Q : ℝ) :
    scaledField h Q = h / (Q - 1) := rfl

/-- Rescaled interfacial DMI strength `κ̄ = κ / √(Q - 1)`. -/
noncomputable def scaledDMI (κ Q : ℝ) : ℝ :=
  κ / √(Q - 1)

/-- Definitional equation for `scaledDMI`. -/
theorem scaledDMI_def (κ Q : ℝ) :
    scaledDMI κ Q = κ / √(Q - 1) := rfl

/-- Decomposition of the quality factor into bulk and top/bottom interfacial contributions
`Q = Q_u + Q_s⁺ + Q_s⁻`. -/
theorem qualityFactor_eq_sum {Ku KsPos KsNeg d Kd : ℝ} (hd : d ≠ 0) (hKd : Kd ≠ 0) :
    qualityFactor Ku KsPos KsNeg d Kd =
      Ku / Kd + KsPos / (d * Kd) + KsNeg / (d * Kd) := by
  simp only [qualityFactor_def, totalAnisotropy_def]
  field_simp
  ring

/-- Algebraic identity for a unit vector `v ∈ S²`, rewriting `2 (v_z + 1)` in terms of its
in-plane squared norm and out-of-plane deviation from `-ẑ`. -/
theorem unit_sphere_out_of_plane_identity {v : ℝ × ℝ × ℝ}
    (hv : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) :
    2 * (v.2.2 + 1) = (v.1 ^ 2 + v.2.1 ^ 2) + (v.2.2 + 1) ^ 2 := by
  nlinarith

/-- Polarization identity rewriting `(a - a')(b - b')` in terms of `a + 1`, `a' + 1`,
`b + 1`, and `b' + 1`. -/
theorem surface_diff_product_identity (a a' b b' : ℝ) :
    (a - a') * (b - b') =
      (a + 1) * (b + 1) + (a' + 1) * (b' + 1) -
        (a + 1) * (b' + 1) - (a' + 1) * (b + 1) := by
  ring

/-! ## Exact Stray-Field Interaction Kernels -/

/-- Volume-volume stray-field charge interaction kernel `K_vv^u(r)` for dimensionless layer
thickness `δ`, relative vertical offset `u`, and in-plane radial distance `r`. -/
noncomputable def kernelVV (δ u r : ℝ) : ℝ :=
  (1 / (4 * π)) *
    (∫ z in (0 : ℝ)..δ, ∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹)

/-- Definitional equation for `kernelVV`. -/
theorem kernelVV_def (δ u r : ℝ) :
    kernelVV δ u r =
      (1 / (4 * π)) *
        (∫ z in (0 : ℝ)..δ, ∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) :=
  rfl

/-- Volume-surface stray-field charge interaction kernel `K_vs^u(r)` for dimensionless layer
thickness `δ`, relative vertical offset `u`, and in-plane radial distance `r`. -/
noncomputable def kernelVS (δ u r : ℝ) : ℝ :=
  (1 / (4 * π)) * (∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (z - u * δ) ^ 2))⁻¹) -
    (1 / (4 * π)) * (∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (z - (1 + u) * δ) ^ 2))⁻¹)

/-- Definitional equation for `kernelVS`. -/
theorem kernelVS_def (δ u r : ℝ) :
    kernelVS δ u r =
      (1 / (4 * π)) * (∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (z - u * δ) ^ 2))⁻¹) -
        (1 / (4 * π)) * (∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (z - (1 + u) * δ) ^ 2))⁻¹) :=
  rfl

/-- Surface-volume stray-field charge interaction kernel `K_sv^u(r)` for dimensionless layer
thickness `δ`, relative vertical offset `u`, and in-plane radial distance `r`. -/
noncomputable def kernelSV (δ u r : ℝ) : ℝ :=
  (1 / (4 * π)) * (∫ z' in (0 : ℝ)..δ, (√(r ^ 2 + (z' + u * δ) ^ 2))⁻¹) -
    (1 / (4 * π)) * (∫ z' in (0 : ℝ)..δ, (√(r ^ 2 + (z' - (1 - u) * δ) ^ 2))⁻¹)

/-- Definitional equation for `kernelSV`. -/
theorem kernelSV_def (δ u r : ℝ) :
    kernelSV δ u r =
      (1 / (4 * π)) * (∫ z' in (0 : ℝ)..δ, (√(r ^ 2 + (z' + u * δ) ^ 2))⁻¹) -
        (1 / (4 * π)) * (∫ z' in (0 : ℝ)..δ, (√(r ^ 2 + (z' - (1 - u) * δ) ^ 2))⁻¹) :=
  rfl

/-- Surface-surface stray-field charge interaction kernel `K_ss^u(r)` for dimensionless layer
thickness `δ`, relative vertical offset `u`, and in-plane radial distance `r`. -/
noncomputable def kernelSS (δ u r : ℝ) : ℝ :=
  1 / (2 * π * √(r ^ 2 + u ^ 2 * δ ^ 2)) -
    1 / (4 * π * √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2)) -
    1 / (4 * π * √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2))

/-- Definitional equation for `kernelSS`. -/
theorem kernelSS_def (δ u r : ℝ) :
    kernelSS δ u r =
      1 / (2 * π * √(r ^ 2 + u ^ 2 * δ ^ 2)) -
        1 / (4 * π * √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2)) -
        1 / (4 * π * √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2)) :=
  rfl

/-! ## Symmetries and Closed-Form Evaluations -/

/-- Exact symmetry `K_vs^u(r) = K_sv^{-u}(r)` relating the volume-surface and surface-volume
interaction kernels. -/
theorem kernelVS_eq_kernelSV_neg (δ u r : ℝ) :
    kernelVS δ u r = kernelSV δ (-u) r := by
  simp only [kernelVS_def, kernelSV_def]
  have h1 : ∀ z : ℝ, z - u * δ = z + -u * δ := fun z ↦ by ring
  have h2 : ∀ z : ℝ, z - (1 + u) * δ = z - (1 - -u) * δ := fun z ↦ by ring
  simp_rw [h1, h2]

/-- For zero vertical offset (`u = 0`), the volume-surface interaction kernel vanishes
identically by mirror symmetry across the layer midplane. -/
theorem kernelVS_zero (δ r : ℝ) : kernelVS δ 0 r = 0 := by
  simp only [kernelVS_def, zero_mul, sub_zero, add_zero, one_mul]
  have h1 :
      (∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (z - δ) ^ 2))⁻¹) =
        ∫ z in (0 : ℝ)..δ, (√(r ^ 2 + (δ - z) ^ 2))⁻¹ := by
    congr 1; ext z; ring_nf
  rw [h1, intervalIntegral.integral_comp_sub_left (fun t ↦ (√(r ^ 2 + t ^ 2))⁻¹) δ]
  simp

/-- The surface-surface interaction kernel is even in the vertical offset `u`. -/
theorem kernelSS_neg_u (δ u r : ℝ) : kernelSS δ (-u) r = kernelSS δ u r := by
  simp only [kernelSS_def]
  rw [show (-u) ^ 2 * δ ^ 2 = u ^ 2 * δ ^ 2 by ring,
    show (-u - 1) ^ 2 * δ ^ 2 = (u + 1) ^ 2 * δ ^ 2 by ring,
    show (-u + 1) ^ 2 * δ ^ 2 = (u - 1) ^ 2 * δ ^ 2 by ring]
  ring

private lemma hasDerivAt_arsinh_div {r : ℝ} (hr : 0 < r) (a z : ℝ) :
    HasDerivAt (fun t ↦ Real.arsinh ((t - a) / r)) (√(r ^ 2 + (z - a) ^ 2))⁻¹ z := by
  have hlin : HasDerivAt (fun t ↦ (t - a) / r) (1 / r) z := by
    simpa using ((hasDerivAt_id z).sub_const a).div_const r
  refine hlin.arsinh.congr_deriv ?_
  rw [smul_eq_mul, one_div, ← mul_inv]
  congr 1
  rw [show r ^ 2 + (z - a) ^ 2 = (1 + ((z - a) / r) ^ 2) * r ^ 2 by field_simp [hr.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]

private lemma integral_inv_sqrt_sq_add_sub {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    (∫ z in a..b, (√(r ^ 2 + (z - c) ^ 2))⁻¹) =
      Real.arsinh ((b - c) / r) - Real.arsinh ((a - c) / r) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_arsinh_div hr c z) ?_
  exact (Continuous.inv₀ (by fun_prop)
    (fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable a b

/-- Closed-form evaluation of the volume-surface kernel `K_vs^u(r)` for `r > 0` in terms of
`Real.arsinh`. -/
theorem kernelVS_eq_closed_form {δ r : ℝ} (hr : 0 < r) (u : ℝ) :
    kernelVS δ u r =
      (1 / (4 * π)) *
        (2 * Real.arsinh (u * δ / r) -
          Real.arsinh ((u + 1) * δ / r) -
          Real.arsinh ((u - 1) * δ / r)) := by
  rw [kernelVS_def, integral_inv_sqrt_sq_add_sub hr 0 δ (u * δ),
    integral_inv_sqrt_sq_add_sub hr 0 δ ((1 + u) * δ),
    show (δ - u * δ) / r = -((u - 1) * δ / r) by ring,
    show (0 - u * δ) / r = -(u * δ / r) by ring,
    show (δ - (1 + u) * δ) / r = -(u * δ / r) by ring,
    show (0 - (1 + u) * δ) / r = -((u + 1) * δ / r) by ring,
    Real.arsinh_neg, Real.arsinh_neg, Real.arsinh_neg]
  ring

/-- The volume-surface interaction kernel is odd in the vertical offset `u` for `r > 0`. -/
theorem kernelVS_neg_u {δ r : ℝ} (hr : 0 < r) (u : ℝ) :
    kernelVS δ (-u) r = -kernelVS δ u r := by
  rw [kernelVS_eq_closed_form hr (-u), kernelVS_eq_closed_form hr u,
    show (-u) * δ / r = -(u * δ / r) by ring,
    show (-u + 1) * δ / r = -((u - 1) * δ / r) by ring,
    show (-u - 1) * δ / r = -((u + 1) * δ / r) by ring,
    Real.arsinh_neg, Real.arsinh_neg, Real.arsinh_neg]
  ring

private lemma hasDerivAt_vvPrimitive {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t ↦ t * Real.arsinh (t / r) - √(r ^ 2 + t ^ 2))
      (Real.arsinh (x / r)) x := by
  have h2 : HasDerivAt (fun t ↦ Real.arsinh (t / r)) (√(r ^ 2 + x ^ 2))⁻¹ x := by
    simpa [sub_zero] using hasDerivAt_arsinh_div hr 0 x
  have h4 : HasDerivAt (fun t ↦ r ^ 2 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (r ^ 2)
  have h5 : HasDerivAt (fun t ↦ √(r ^ 2 + t ^ 2))
      (1 / (2 * √(r ^ 2 + x ^ 2)) * (2 * x)) x :=
    (Real.hasDerivAt_sqrt (by positivity)).comp x h4
  refine (((hasDerivAt_id x).mul h2).sub h5).congr_deriv ?_
  have hpos : √(r ^ 2 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [id_eq]
  field_simp [hpos]
  ring

private lemma integral_arsinh_sub_div {r : ℝ} (hr : 0 < r) (c δ : ℝ) :
    (∫ z in (0 : ℝ)..δ, Real.arsinh ((c - z) / r)) =
      (c * Real.arsinh (c / r) - √(r ^ 2 + c ^ 2)) -
        ((c - δ) * Real.arsinh ((c - δ) / r) - √(r ^ 2 + (c - δ) ^ 2)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ Real.arsinh (t / r)) c, sub_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_vvPrimitive hr t)
    ((Continuous.arsinh (by fun_prop)).intervalIntegrable (c - δ) c)

/-- Closed-form evaluation of the volume-volume kernel `K_vv^u(r)` for `r > 0` in terms of
square roots and `Real.arsinh`. -/
theorem kernelVV_eq_closed_form {δ r : ℝ} (hr : 0 < r) (u : ℝ) :
    kernelVV δ u r =
      (1 / (4 * π)) *
        (2 * √(r ^ 2 + u ^ 2 * δ ^ 2) -
          √(r ^ 2 + (1 + u) ^ 2 * δ ^ 2) -
          √(r ^ 2 + (1 - u) ^ 2 * δ ^ 2) +
          (1 + u) * δ * Real.arsinh ((1 + u) * δ / r) +
          (1 - u) * δ * Real.arsinh ((1 - u) * δ / r) -
          2 * u * δ * Real.arsinh (u * δ / r)) := by
  rw [kernelVV_def]
  have hinner : ∀ z : ℝ,
      (∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) =
        Real.arsinh (((u + 1) * δ - z) / r) - Real.arsinh ((u * δ - z) / r) := fun z ↦ by
    simp_rw [show ∀ z' : ℝ, (z - z') ^ 2 = (z' - z) ^ 2 from fun z' ↦ by ring]
    exact integral_inv_sqrt_sq_add_sub hr (u * δ) ((u + 1) * δ) z
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub
      ((Continuous.arsinh (by fun_prop)).intervalIntegrable 0 δ)
      ((Continuous.arsinh (by fun_prop)).intervalIntegrable 0 δ),
    integral_arsinh_sub_div hr ((u + 1) * δ) δ,
    integral_arsinh_sub_div hr (u * δ) δ,
    show (u + 1) * δ - δ = u * δ by ring,
    show u * δ - δ = -((1 - u) * δ) by ring,
    show (u + 1) * δ = (1 + u) * δ by ring,
    show (-((1 - u) * δ)) / r = -((1 - u) * δ / r) by ring,
    Real.arsinh_neg,
    show r ^ 2 + (u * δ) ^ 2 = r ^ 2 + u ^ 2 * δ ^ 2 by ring,
    show r ^ 2 + ((1 + u) * δ) ^ 2 = r ^ 2 + (1 + u) ^ 2 * δ ^ 2 by ring,
    show r ^ 2 + (-((1 - u) * δ)) ^ 2 = r ^ 2 + (1 - u) ^ 2 * δ ^ 2 by ring]
  ring

/-- The volume-volume interaction kernel is even in the vertical offset `u` for `r > 0`. -/
theorem kernelVV_neg_u {δ r : ℝ} (hr : 0 < r) (u : ℝ) :
    kernelVV δ (-u) r = kernelVV δ u r := by
  rw [kernelVV_eq_closed_form hr (-u), kernelVV_eq_closed_form hr u,
    show (-u) ^ 2 * δ ^ 2 = u ^ 2 * δ ^ 2 by ring,
    show (1 + -u) ^ 2 * δ ^ 2 = (1 - u) ^ 2 * δ ^ 2 by ring,
    show (1 - -u) ^ 2 * δ ^ 2 = (1 + u) ^ 2 * δ ^ 2 by ring,
    show (1 + -u) * δ = (1 - u) * δ by ring,
    show (1 - -u) * δ = (1 + u) * δ by ring,
    show (-u) * δ / r = -(u * δ / r) by ring,
    Real.arsinh_neg]
  ring

/-! ## Elementary Bounds on `(√(1 + x))⁻¹` and `Real.arsinh` -/

private lemma abs_two_mul_sub_sub_le (x y z : ℝ) :
    |2 * x - y - z| ≤ 2 * |x| + |y| + |z| := by
  have h1 : |2 * x - y - z| ≤ |2 * x - y| + |z| := abs_sub _ _
  have h2 : |2 * x - y| ≤ |2 * x| + |y| := abs_sub _ _
  have h3 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos two_pos]
  linarith

private lemma inv_sqrt_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x / 2 ≤ (√(1 + x))⁻¹ ∧ (√(1 + x))⁻¹ ≤ 1 - x / 2 + (3 / 8) * x ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hsqrt : 0 < √(1 + x) := Real.sqrt_pos.mpr h1x
  have hsq : √(1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1x.le
  constructor
  · by_cases hx2 : 2 ≤ x
    · exact (by linarith : 1 - x / 2 ≤ 0).trans (inv_nonneg.mpr hsqrt.le)
    · push Not at hx2
      rw [← one_div, le_div_iff₀ hsqrt]
      have hpoly : (1 - x / 2) ^ 2 * (1 + x) ≤ 1 := by
        have hnn : 0 ≤ x ^ 2 * (3 - x) / 4 := by
          have : 0 < 3 - x := by linarith
          positivity
        nlinarith [show 1 - (1 - x / 2) ^ 2 * (1 + x) = x ^ 2 * (3 - x) / 4 by ring]
      have hu2 : ((1 - x / 2) * √(1 + x)) ^ 2 ≤ 1 := by
        rw [mul_pow, hsq]; exact hpoly
      nlinarith [mul_pos (by linarith : 0 < 1 - x / 2) hsqrt]
  · have hrhs : 0 < 1 - x / 2 + (3 / 8) * x ^ 2 := by
      nlinarith [sq_nonneg (x - 2 / 3),
        show 1 - x / 2 + (3 / 8) * x ^ 2 = (3 / 8) * (x - 2 / 3) ^ 2 + 5 / 6 by ring]
    rw [← one_div, div_le_iff₀ hsqrt]
    have hpoly : 1 ≤ (1 - x / 2 + (3 / 8) * x ^ 2) ^ 2 * (1 + x) := by
      have hnn : 0 ≤ x ^ 3 * (9 * (x - 5 / 6) ^ 2 + 135 / 4) / 64 := by positivity
      nlinarith [show (1 - x / 2 + (3 / 8) * x ^ 2) ^ 2 * (1 + x) - 1 =
        x ^ 3 * (9 * (x - 5 / 6) ^ 2 + 135 / 4) / 64 by ring]
    have hu2 : 1 ≤ ((1 - x / 2 + (3 / 8) * x ^ 2) * √(1 + x)) ^ 2 := by
      rw [mul_pow, hsq]; exact hpoly
    nlinarith [mul_pos hrhs hsqrt]

private lemma arsinh_bounds_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.arsinh t ∧
      Real.arsinh t ≤ t ∧
      Real.arsinh t ≤ t - t ^ 3 / 6 + (3 / 40) * t ^ 5 := by
  have h1_mono : Monotone (fun x ↦ x - Real.arsinh x) := by
    refine monotone_of_deriv_nonneg (by fun_prop) (fun x ↦ ?_)
    have hd : HasDerivAt (fun x ↦ x - Real.arsinh x) (1 - (√(1 + x ^ 2))⁻¹) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_arsinh x)
    rw [hd.deriv]
    have hge1 : 1 ≤ √(1 + x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
    linarith [inv_le_one_of_one_le₀ hge1]
  have h2_mono : Monotone (fun x ↦ Real.arsinh x - x + x ^ 3 / 6) := by
    refine monotone_of_deriv_nonneg (by fun_prop) (fun x ↦ ?_)
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 6
    have hd : HasDerivAt (fun x ↦ Real.arsinh x - x + x ^ 3 / 6)
        ((√(1 + x ^ 2))⁻¹ - 1 + 3 * x ^ 2 / 6) x :=
      ((Real.hasDerivAt_arsinh x).sub (hasDerivAt_id x)).add hp
    rw [hd.deriv]
    linarith [(inv_sqrt_one_add_bounds (sq_nonneg x)).1]
  have h3_mono : Monotone (fun x ↦ x - x ^ 3 / 6 + (3 / 40) * x ^ 5 - Real.arsinh x) := by
    refine monotone_of_deriv_nonneg (by fun_prop) (fun x ↦ ?_)
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 6
    have hp5 : HasDerivAt (fun x : ℝ ↦ (3 / 40 : ℝ) * x ^ 5)
        ((3 / 40) * (5 * x ^ 4)) x := by
      simpa using (hasDerivAt_pow 5 x).const_mul (3 / 40 : ℝ)
    have hd : HasDerivAt (fun x ↦ x - x ^ 3 / 6 + (3 / 40) * x ^ 5 - Real.arsinh x)
        (1 - 3 * x ^ 2 / 6 + (3 / 40) * (5 * x ^ 4) - (√(1 + x ^ 2))⁻¹) x :=
      (((hasDerivAt_id x).sub hp3).add hp5).sub (Real.hasDerivAt_arsinh x)
    rw [hd.deriv]
    have hb := (inv_sqrt_one_add_bounds (sq_nonneg x)).2
    rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at hb
    linarith
  have h1 := h1_mono ht
  have h2 := h2_mono ht
  have h3 := h3_mono ht
  simp only [Real.arsinh_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero,
    zero_pow (by norm_num : 5 ≠ 0), mul_zero] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma abs_arsinh_le (t : ℝ) : |Real.arsinh t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr ht), abs_of_nonneg ht]
    exact (arsinh_bounds_nonneg ht).2.1
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [← abs_neg (Real.arsinh t), ← Real.arsinh_neg, ← abs_neg t,
      abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hnt), abs_of_nonneg hnt]
    exact (arsinh_bounds_nonneg hnt).2.1

private lemma abs_arsinh_sub_self_le (t : ℝ) : |Real.arsinh t - t| ≤ |t| ^ 3 / 6 := by
  rcases le_total 0 t with ht | ht
  · have hb := arsinh_bounds_nonneg ht
    rw [abs_of_nonneg ht, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hb := arsinh_bounds_nonneg hnt
    rw [← abs_neg (Real.arsinh t - t), ← abs_neg t, abs_of_nonneg hnt,
      show -(Real.arsinh t - t) = Real.arsinh (-t) - (-t) by rw [Real.arsinh_neg]; ring, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma abs_arsinh_sub_cubic_le (t : ℝ) :
    |Real.arsinh t - (t - t ^ 3 / 6)| ≤ (3 / 40) * |t| ^ 5 := by
  rcases le_total 0 t with ht | ht
  · have hb := arsinh_bounds_nonneg ht
    rw [abs_of_nonneg ht, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hb := arsinh_bounds_nonneg hnt
    rw [← abs_neg (Real.arsinh t - (t - t ^ 3 / 6)), ← abs_neg t, abs_of_nonneg hnt,
      show -(Real.arsinh t - (t - t ^ 3 / 6)) =
        Real.arsinh (-t) - ((-t) - (-t) ^ 3 / 6) by rw [Real.arsinh_neg]; ring, abs_le]
    exact ⟨by linarith, by linarith⟩

/-! ## Exact Radial and Planar Two-Dimensional Integrals -/

private lemma integral_prod_radial (f : ℝ → ℝ) :
    (∫ x : ℝ × ℝ, f (√(x.1 ^ 2 + x.2 ^ 2))) =
      2 * π * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [← integral_comp_polarCoord_symm (fun x : ℝ × ℝ ↦ f (√(x.1 ^ 2 + x.2 ^ 2)))]
  have hcongr :
      (∫ p in polarCoord.target,
        p.1 • f (√((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * f p.1) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp ↦ ?_)
    have hr : 0 < p.1 := hp.1
    have hnorm : √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
      simp only [polarCoord_symm_apply]
      rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
            p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring,
        Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
    rw [hnorm, smul_eq_mul, mul_one]
  rw [hcongr, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun r ↦ r * f r) (fun _ ↦ (1 : ℝ))
      (Ioi (0 : ℝ)) (Ioo (-π) π)]
  have hθ : (∫ _ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hθ, mul_comm]

private lemma integral_euclideanTwo_radial (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖) =
      2 * π * ∫ r in Ioi (0 : ℝ), r * f r := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = √((e x).1 ^ 2 + (e x).2 ^ 2) := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [hmp.integral_comp' (fun p : ℝ × ℝ ↦ f (√(p.1 ^ 2 + p.2 ^ 2)))]
  exact integral_prod_radial f

private lemma abs_mul_inv_sqrt_sub_le (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    |r * ((√(r ^ 2 + a ^ 2))⁻¹ - (√(r ^ 2 + b ^ 2))⁻¹)| ≤ |b ^ 2 - a ^ 2| / (2 * r ^ 2) := by
  have hA : r ≤ √(r ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
  have hB : r ≤ √(r ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg b])
  have hApos : 0 < √(r ^ 2 + a ^ 2) := hr.trans_le hA
  have hBpos : 0 < √(r ^ 2 + b ^ 2) := hr.trans_le hB
  have hsum : 0 < √(r ^ 2 + b ^ 2) + √(r ^ 2 + a ^ 2) := by linarith
  have hident :
      r * ((√(r ^ 2 + a ^ 2))⁻¹ - (√(r ^ 2 + b ^ 2))⁻¹) =
        r * (b ^ 2 - a ^ 2) /
          (√(r ^ 2 + a ^ 2) * √(r ^ 2 + b ^ 2) * (√(r ^ 2 + b ^ 2) + √(r ^ 2 + a ^ 2))) := by
    have h1 : √(r ^ 2 + b ^ 2) ^ 2 = r ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : √(r ^ 2 + a ^ 2) ^ 2 = r ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hApos.ne', hBpos.ne', hsum.ne']
    nlinarith
  have hden_pos : 0 < √(r ^ 2 + a ^ 2) * √(r ^ 2 + b ^ 2) *
      (√(r ^ 2 + b ^ 2) + √(r ^ 2 + a ^ 2)) := by positivity
  rw [hident, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden_pos]
  have hden_ge : 2 * r ^ 3 ≤
      √(r ^ 2 + a ^ 2) * √(r ^ 2 + b ^ 2) * (√(r ^ 2 + b ^ 2) + √(r ^ 2 + a ^ 2)) := by
    nlinarith [show r ^ 2 ≤ √(r ^ 2 + a ^ 2) * √(r ^ 2 + b ^ 2) by nlinarith]
  calc r * |b ^ 2 - a ^ 2| /
        (√(r ^ 2 + a ^ 2) * √(r ^ 2 + b ^ 2) * (√(r ^ 2 + b ^ 2) + √(r ^ 2 + a ^ 2)))
      ≤ r * |b ^ 2 - a ^ 2| / (2 * r ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = |b ^ 2 - a ^ 2| / (2 * r ^ 2) := by field_simp [hr.ne']

/-- The radial integrand `r ↦ r * K_ss^u(r)` is Lebesgue integrable on `(0, ∞)` for every
thickness `δ` and offset `u`. -/
theorem integrableOn_mul_kernelSS (δ u : ℝ) :
    IntegrableOn (fun r ↦ r * kernelSS δ u r) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun r ↦ r * kernelSS δ u r) (Ioi (0 : ℝ)) := by
    simp only [kernelSS_def]
    refine continuousOn_id.mul ?_
    refine (ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_) <;>
      refine ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))) (fun r hr ↦ ?_)
    · have hr0 : 0 < r := hr
      have : 0 < √(r ^ 2 + u ^ 2 * δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    · have hr0 : 0 < r := hr
      have : 0 < √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    · have hr0 : 0 < r := hr
      have : 0 < √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
  have haesm : AEStronglyMeasurable (fun r ↦ r * kernelSS δ u r)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 1 / π) measure_Ioc_lt_top.ne).mono'
      (haesm.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hle1 : ∀ a : ℝ, r / √(r ^ 2 + a ^ 2) ≤ 1 := fun a ↦
      (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
        (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a]))
    have hnn : ∀ a : ℝ, 0 ≤ r / √(r ^ 2 + a ^ 2) := fun a ↦ by positivity
    have hrew : r * kernelSS δ u r =
        (1 / (4 * π)) *
          (2 * (r / √(r ^ 2 + (u * δ) ^ 2)) -
            r / √(r ^ 2 + ((u - 1) * δ) ^ 2) -
            r / √(r ^ 2 + ((u + 1) * δ) ^ 2)) := by
      simp only [kernelSS_def, mul_pow]; ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
    have htri :
        |2 * (r / √(r ^ 2 + (u * δ) ^ 2)) -
            r / √(r ^ 2 + ((u - 1) * δ) ^ 2) -
            r / √(r ^ 2 + ((u + 1) * δ) ^ 2)| ≤ 4 := by
      rw [abs_le]
      constructor <;>
        linarith [hle1 (u * δ), hle1 ((u - 1) * δ), hle1 ((u + 1) * δ),
          hnn (u * δ), hnn ((u - 1) * δ), hnn ((u + 1) * δ)]
    calc (1 / (4 * π)) * _ ≤ (1 / (4 * π)) * 4 :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 1 / π := by field_simp [Real.pi_pos.ne']
  · let C : ℝ := (1 / (4 * π)) *
      (|((u - 1) * δ) ^ 2 - (u * δ) ^ 2| / 2 + |((u + 1) * δ) ^ 2 - (u * δ) ^ 2| / 2)
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      C).mono' (haesm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hrew : r * kernelSS δ u r =
        (1 / (4 * π)) *
          (r * ((√(r ^ 2 + (u * δ) ^ 2))⁻¹ - (√(r ^ 2 + ((u - 1) * δ) ^ 2))⁻¹) +
            r * ((√(r ^ 2 + (u * δ) ^ 2))⁻¹ - (√(r ^ 2 + ((u + 1) * δ) ^ 2))⁻¹)) := by
      simp only [kernelSS_def, mul_pow]; ring
    have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
    calc (1 / (4 * π)) * _
        ≤ (1 / (4 * π)) *
            (|((u - 1) * δ) ^ 2 - (u * δ) ^ 2| / (2 * r ^ 2) +
              |((u + 1) * δ) ^ 2 - (u * δ) ^ 2| / (2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add (abs_mul_inv_sqrt_sub_le _ _ hr0)
              (abs_mul_inv_sqrt_sub_le _ _ hr0))) (by positivity)
      _ = C * r ^ (-2 : ℝ) := by simp only [C, hrpow]; ring

private lemma tendsto_sqrt_sub_sqrt (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ √(r ^ 2 + a ^ 2) - √(r ^ 2 + b ^ 2)) atTop (𝓝 0) := by
  have heq : ∀ᶠ r : ℝ in atTop,
      √(r ^ 2 + a ^ 2) - √(r ^ 2 + b ^ 2) =
        (a ^ 2 - b ^ 2) / (√(r ^ 2 + a ^ 2) + √(r ^ 2 + b ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpos : 0 < √(r ^ 2 + a ^ 2) + √(r ^ 2 + b ^ 2) :=
      add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    rw [eq_div_iff hpos.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + a ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + b ^ 2)]
  rw [tendsto_congr' heq]
  have hden : Tendsto (fun r : ℝ ↦ √(r ^ 2 + a ^ 2) + √(r ^ 2 + b ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have h1 : r ≤ √(r ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
    dsimp only [id_eq]
    linarith [Real.sqrt_nonneg (r ^ 2 + b ^ 2)]
  exact tendsto_const_nhds.div_atTop hden

/-- Exact radial integral of the surface-surface kernel `K_ss^u`. -/
theorem integral_radial_kernelSS {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    2 * π * ∫ r in Ioi (0 : ℝ), r * kernelSS δ u r =
      if |u| ≤ 1 then δ * (1 - |u|) else 0 := by
  let F : ℝ → ℝ := fun r ↦
    (1 / (4 * π)) *
      (2 * √(r ^ 2 + u ^ 2 * δ ^ 2) -
        √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2) -
        √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2))
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    (by dsimp only [F]; fun_prop : Continuous F).continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (r * kernelSS δ u r) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hd : ∀ c : ℝ,
        HasDerivAt (fun t ↦ √(t ^ 2 + c ^ 2)) (r / √(r ^ 2 + c ^ 2)) r := fun c ↦ by
      have hsq : HasDerivAt (fun t ↦ t ^ 2 + c ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (c ^ 2)
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp r hsq).congr_deriv ?_
      have hs : √(r ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs]
    have hd1 : HasDerivAt (fun t ↦ √(t ^ 2 + u ^ 2 * δ ^ 2))
        (r / √(r ^ 2 + u ^ 2 * δ ^ 2)) r := by simpa [mul_pow] using hd (u * δ)
    have hd2 : HasDerivAt (fun t ↦ √(t ^ 2 + (u - 1) ^ 2 * δ ^ 2))
        (r / √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2)) r := by simpa [mul_pow] using hd ((u - 1) * δ)
    have hd3 : HasDerivAt (fun t ↦ √(t ^ 2 + (u + 1) ^ 2 * δ ^ 2))
        (r / √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2)) r := by simpa [mul_pow] using hd ((u + 1) * δ)
    refine ((((hd1.const_mul 2).sub hd2).sub hd3).const_mul (1 / (4 * π))).congr_deriv ?_
    simp only [kernelSS_def]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hrew : F = fun r ↦
        (1 / (4 * π)) *
          ((√(r ^ 2 + (u * δ) ^ 2) - √(r ^ 2 + ((u - 1) * δ) ^ 2)) +
            (√(r ^ 2 + (u * δ) ^ 2) - √(r ^ 2 + ((u + 1) * δ) ^ 2))) := by
      ext r; dsimp only [F]; simp only [mul_pow]; ring
    rw [hrew]
    simpa using ((tendsto_sqrt_sub_sqrt (u * δ) ((u - 1) * δ)).add
      (tendsto_sqrt_sub_sqrt (u * δ) ((u + 1) * δ))).const_mul (1 / (4 * π))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_mul_kernelSS δ u) htend, zero_sub]
  have hF0 : F 0 = (δ / (4 * π)) * (2 * |u| - |u - 1| - |u + 1|) := by
    dsimp only [F]
    rw [show 0 ^ 2 + u ^ 2 * δ ^ 2 = (u * δ) ^ 2 by ring,
      show 0 ^ 2 + (u - 1) ^ 2 * δ ^ 2 = ((u - 1) * δ) ^ 2 by ring,
      show 0 ^ 2 + (u + 1) ^ 2 * δ ^ 2 = ((u + 1) * δ) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_of_pos hδ]
    ring
  rw [hF0, show 2 * π * -((δ / (4 * π)) * (2 * |u| - |u - 1| - |u + 1|)) =
    (δ / 2) * (|u - 1| + |u + 1| - 2 * |u|) by field_simp [Real.pi_pos.ne']; ring]
  split_ifs with hu
  · rw [abs_le] at hu
    rw [abs_of_nonpos (by linarith : u - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ u + 1)]
    ring
  · push Not at hu
    rcases lt_abs.mp hu with h1 | h1
    · rw [abs_of_pos (by linarith : 0 < u - 1), abs_of_pos (by linarith : 0 < u + 1),
        abs_of_pos (by linarith : 0 < u)]
      ring
    · rw [abs_of_neg (by linarith : u - 1 < 0), abs_of_neg (by linarith : u + 1 < 0),
        abs_of_neg (by linarith : u < 0)]
      ring

/-- Exact two-dimensional planar integral of `K_ss^u` over `ℝ × ℝ`. -/
theorem integral_planar_kernelSS_prod {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (∫ x : ℝ × ℝ, kernelSS δ u (√(x.1 ^ 2 + x.2 ^ 2))) =
      if |u| ≤ 1 then δ * (1 - |u|) else 0 := by
  rw [integral_prod_radial (kernelSS δ u), integral_radial_kernelSS hδ u]

/-- Exact two-dimensional planar integral of `K_ss^u(‖x‖)` over `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_planar_kernelSS {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), kernelSS δ u ‖x‖) =
      if |u| ≤ 1 then δ * (1 - |u|) else 0 := by
  rw [integral_euclideanTwo_radial (kernelSS δ u), integral_radial_kernelSS hδ u]

/-- The radial integrand `r ↦ r * K_vs^u(r)` is Lebesgue integrable on `(0, ∞)` for every
thickness `δ` and offset `u`. -/
theorem integrableOn_mul_kernelVS (δ u : ℝ) :
    IntegrableOn (fun r ↦ r * kernelVS δ u r) (Ioi (0 : ℝ)) := by
  let f : ℝ → ℝ := fun r ↦
    (1 / (4 * π)) *
      (2 * (r * Real.arsinh (u * δ / r)) -
        r * Real.arsinh ((u + 1) * δ / r) -
        r * Real.arsinh ((u - 1) * δ / r))
  have hEq : EqOn (fun r ↦ r * kernelVS δ u r) f (Ioi (0 : ℝ)) := by
    intro r hr
    dsimp only [f]
    rw [kernelVS_eq_closed_form hr u]
    ring
  rw [integrableOn_congr_fun hEq measurableSet_Ioi]
  have hcont : ContinuousOn f (Ioi (0 : ℝ)) := by
    dsimp only [f]
    refine continuousOn_const.mul ((ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_))
    · exact continuousOn_const.mul (continuousOn_id.mul
        (ContinuousOn.arsinh (continuousOn_const.div continuousOn_id (fun r hr ↦ hr.ne'))))
    · exact continuousOn_id.mul
        (ContinuousOn.arsinh (continuousOn_const.div continuousOn_id (fun r hr ↦ hr.ne')))
    · exact continuousOn_id.mul
        (ContinuousOn.arsinh (continuousOn_const.div continuousOn_id (fun r hr ↦ hr.ne')))
  have haesm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · let M : ℝ := (1 / (4 * π)) * (2 * |u * δ| + |(u + 1) * δ| + |(u - 1) * δ|)
    refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
      (haesm.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hterm : ∀ a : ℝ, |r * Real.arsinh (a / r)| ≤ |a| := fun a ↦ by
      rw [abs_mul, abs_of_pos hr0]
      calc r * |Real.arsinh (a / r)| ≤ r * |a / r| :=
            mul_le_mul_of_nonneg_left (abs_arsinh_le (a / r)) hr0.le
        _ = |a| := by rw [abs_div, abs_of_pos hr0, mul_div_cancel₀ _ hr0.ne']
    rw [Real.norm_eq_abs]
    dsimp only [f, M]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
    exact mul_le_mul_of_nonneg_left
      ((abs_two_mul_sub_sub_le _ _ _).trans
        (by linarith [hterm (u * δ), hterm ((u + 1) * δ), hterm ((u - 1) * δ)]))
      (by positivity)
  · let C : ℝ := (1 / (4 * π)) *
      (2 * |u * δ| ^ 3 / 6 + |(u + 1) * δ| ^ 3 / 6 + |(u - 1) * δ| ^ 3 / 6)
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      C).mono' (haesm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hrew : f r =
        (1 / (4 * π)) *
          (2 * (r * (Real.arsinh (u * δ / r) - u * δ / r)) -
            r * (Real.arsinh ((u + 1) * δ / r) - (u + 1) * δ / r) -
            r * (Real.arsinh ((u - 1) * δ / r) - (u - 1) * δ / r)) := by
      dsimp only [f]; field_simp [hr0.ne']; ring
    have hterm : ∀ a : ℝ, |r * (Real.arsinh (a / r) - a / r)| ≤ |a| ^ 3 / 6 * (r ^ 2)⁻¹ :=
      fun a ↦ by
        rw [abs_mul, abs_of_pos hr0]
        calc r * |Real.arsinh (a / r) - a / r|
            ≤ r * (|a / r| ^ 3 / 6) :=
              mul_le_mul_of_nonneg_left (abs_arsinh_sub_self_le (a / r)) hr0.le
          _ = |a| ^ 3 / 6 * (r ^ 2)⁻¹ := by
              rw [abs_div, abs_of_pos hr0]; field_simp [hr0.ne']
    have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π)),
      hrpow]
    calc (1 / (4 * π)) * _
        ≤ (1 / (4 * π)) *
            (2 * (|u * δ| ^ 3 / 6 * (r ^ 2)⁻¹) +
              |(u + 1) * δ| ^ 3 / 6 * (r ^ 2)⁻¹ +
              |(u - 1) * δ| ^ 3 / 6 * (r ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            ((abs_two_mul_sub_sub_le _ _ _).trans
              (by linarith [hterm (u * δ), hterm ((u + 1) * δ), hterm ((u - 1) * δ)]))
            (by positivity)
      _ = C * (r ^ 2)⁻¹ := by dsimp only [C]; ring

private noncomputable def vsAntiderivTerm (a r : ℝ) : ℝ :=
  (1 / 2) * r ^ 2 * Real.arsinh (a / r) + (a / 2) * √(r ^ 2 + a ^ 2)

private lemma hasDerivAt_vsAntiderivTerm (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vsAntiderivTerm a) (r * Real.arsinh (a / r)) r := by
  have h1 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * t ^ 2) r r := by
    convert (hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun t ↦ a / t) (-a / r ^ 2) r := by
    convert (hasDerivAt_inv hr.ne').const_mul a using 1
    · ext t; exact div_eq_mul_inv a t
    · ring
  have h3 : HasDerivAt (fun t ↦ Real.arsinh (a / t))
      ((√(1 + (a / r) ^ 2))⁻¹ * (-a / r ^ 2)) r := by
    simpa [smul_eq_mul] using h2.arsinh
  have h5 : HasDerivAt (fun t ↦ t ^ 2 + a ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)
  have h6 : HasDerivAt (fun t ↦ (a / 2) * √(t ^ 2 + a ^ 2))
      ((a / 2) * (1 / (2 * √(r ^ 2 + a ^ 2)) * (2 * r))) r :=
    ((Real.hasDerivAt_sqrt (by positivity)).comp r h5).const_mul (a / 2)
  refine ((h1.mul h3).add h6).congr_deriv ?_
  have hsqrt : √(r ^ 2 + a ^ 2) = r * √(1 + (a / r) ^ 2) := by
    rw [show r ^ 2 + a ^ 2 = r ^ 2 * (1 + (a / r) ^ 2) by field_simp [hr.ne'],
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hs1 : √(1 + (a / r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsqrt]
  field_simp [hr.ne', hs1]
  ring

private lemma continuousWithinAt_vsAntiderivTerm (a : ℝ) :
    ContinuousWithinAt (vsAntiderivTerm a) (Ici (0 : ℝ)) 0 := by
  have hlim1 : Tendsto (fun r : ℝ ↦ (1 / 2) * r ^ 2 * Real.arsinh (a / r))
      (𝓝[≥] 0) (𝓝 0) := by
    have hupper : Tendsto (fun r : ℝ ↦ (1 / 2) * |a| * r) (𝓝[≥] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul ((1 / 2 : ℝ) * |a|)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Real.norm_eq_abs]
    rcases hr.eq_or_lt with rfl | hr0
    · simp
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (sq_pos_of_pos hr0)]
      calc (1 / 2) * r ^ 2 * |Real.arsinh (a / r)|
          ≤ (1 / 2) * r ^ 2 * |a / r| :=
            mul_le_mul_of_nonneg_left (abs_arsinh_le (a / r)) (by positivity)
        _ = (1 / 2) * |a| * r := by
            rw [abs_div, abs_of_pos hr0]; field_simp [hr0.ne']
  have hlim2 : ContinuousWithinAt (fun r : ℝ ↦ (a / 2) * √(r ^ 2 + a ^ 2)) (Ici (0 : ℝ)) 0 :=
    (by fun_prop : Continuous fun r : ℝ ↦ (a / 2) * √(r ^ 2 + a ^ 2)).continuousWithinAt
  have hsum : Tendsto (vsAntiderivTerm a) (𝓝[≥] 0) (𝓝 (0 + (a / 2) * √(0 ^ 2 + a ^ 2))) :=
    hlim1.add hlim2
  have hval : vsAntiderivTerm a 0 = 0 + (a / 2) * √(0 ^ 2 + a ^ 2) := by
    simp [vsAntiderivTerm]
  rwa [ContinuousWithinAt, hval]

private lemma tendsto_vsAntiderivTerm_sub_linear (a : ℝ) :
    Tendsto (fun r : ℝ ↦ vsAntiderivTerm a r - a * r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (1 / 2) * r ^ 2 * (Real.arsinh (a / r) - a / r))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := |a| ^ 3 / 12)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (sq_pos_of_pos hr)]
    calc (1 / 2) * r ^ 2 * |Real.arsinh (a / r) - a / r|
        ≤ (1 / 2) * r ^ 2 * (|a / r| ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left (abs_arsinh_sub_self_le (a / r)) (by positivity)
      _ = |a| ^ 3 / 12 / r := by rw [abs_div, abs_of_pos hr]; field_simp [hr.ne']; ring
  have h2 : Tendsto (fun r : ℝ ↦ (a / 2) * (√(r ^ 2 + a ^ 2) - r)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun r : ℝ ↦ √(r ^ 2 + a ^ 2) - r) atTop (𝓝 0) := by
      refine (tendsto_sqrt_sub_sqrt a 0).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hr]
    simpa using hsqrt.const_mul (a / 2)
  have heq : ∀ᶠ r : ℝ in atTop,
      vsAntiderivTerm a r - a * r =
        (1 / 2) * r ^ 2 * (Real.arsinh (a / r) - a / r) +
          (a / 2) * (√(r ^ 2 + a ^ 2) - r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [vsAntiderivTerm]; field_simp [hr.ne']; ring
  rw [tendsto_congr' heq]
  simpa using h1.add h2

/-- Exact radial integral of the volume-surface kernel `K_vs^u` for `|u| > 1`. -/
theorem integral_radial_kernelVS {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 1 < |u|) :
    2 * π * ∫ r in Ioi (0 : ℝ), r * kernelVS δ u r = (δ ^ 2 / 2) * Real.sign u := by
  let G : ℝ → ℝ := fun r ↦
    (1 / (4 * π)) *
      (2 * vsAntiderivTerm (u * δ) r -
        vsAntiderivTerm ((u + 1) * δ) r -
        vsAntiderivTerm ((u - 1) * δ) r)
  have hcont : ContinuousWithinAt G (Ici (0 : ℝ)) 0 :=
    ((((continuousWithinAt_vsAntiderivTerm (u * δ)).const_mul 2).sub
      (continuousWithinAt_vsAntiderivTerm ((u + 1) * δ))).sub
      (continuousWithinAt_vsAntiderivTerm ((u - 1) * δ))).const_mul (1 / (4 * π))
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (r * kernelVS δ u r) r := fun r hr ↦ by
    refine (((((hasDerivAt_vsAntiderivTerm (u * δ) hr).const_mul 2).sub
      (hasDerivAt_vsAntiderivTerm ((u + 1) * δ) hr)).sub
      (hasDerivAt_vsAntiderivTerm ((u - 1) * δ) hr)).const_mul (1 / (4 * π))).congr_deriv ?_
    rw [kernelVS_eq_closed_form hr u]; ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hrew : G = fun r ↦
        (1 / (4 * π)) *
          (2 * (vsAntiderivTerm (u * δ) r - u * δ * r) -
            (vsAntiderivTerm ((u + 1) * δ) r - (u + 1) * δ * r) -
            (vsAntiderivTerm ((u - 1) * δ) r - (u - 1) * δ * r)) := by
      ext r; dsimp only [G]; ring
    rw [hrew]
    simpa using ((((tendsto_vsAntiderivTerm_sub_linear (u * δ)).const_mul 2).sub
      (tendsto_vsAntiderivTerm_sub_linear ((u + 1) * δ))).sub
      (tendsto_vsAntiderivTerm_sub_linear ((u - 1) * δ))).const_mul (1 / (4 * π))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_mul_kernelVS δ u) htend, zero_sub]
  have hG0 : G 0 = (δ ^ 2 / (8 * π)) *
      (2 * u * |u| - (u + 1) * |u + 1| - (u - 1) * |u - 1|) := by
    dsimp only [G, vsAntiderivTerm]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, div_zero, Real.arsinh_zero,
      zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hδ]
    ring
  rw [hG0, show 2 * π * -((δ ^ 2 / (8 * π)) *
      (2 * u * |u| - (u + 1) * |u + 1| - (u - 1) * |u - 1|)) =
    (δ ^ 2 / 4) * ((u + 1) * |u + 1| + (u - 1) * |u - 1| - 2 * u * |u|) by
      field_simp [Real.pi_pos.ne']; ring]
  rcases lt_abs.mp hu with h1 | h1
  · rw [Real.sign_of_pos (by linarith : 0 < u), abs_of_pos (by linarith : 0 < u),
      abs_of_pos (by linarith : 0 < u + 1), abs_of_pos (by linarith : 0 < u - 1)]
    ring
  · rw [Real.sign_of_neg (by linarith : u < 0), abs_of_neg (by linarith : u < 0),
      abs_of_neg (by linarith : u + 1 < 0), abs_of_neg (by linarith : u - 1 < 0)]
    ring

/-- Exact two-dimensional planar integral of `K_vs^u` over `ℝ × ℝ` for `|u| > 1`. -/
theorem integral_planar_kernelVS_prod {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 1 < |u|) :
    (∫ x : ℝ × ℝ, kernelVS δ u (√(x.1 ^ 2 + x.2 ^ 2))) = (δ ^ 2 / 2) * Real.sign u := by
  rw [integral_prod_radial (kernelVS δ u), integral_radial_kernelVS hδ hu]

/-- Exact two-dimensional planar integral of `K_vs^u(‖x‖)` over `EuclideanSpace ℝ (Fin 2)` for
`|u| > 1`. -/
theorem integral_planar_kernelVS {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 1 < |u|) :
    (∫ x : EuclideanSpace ℝ (Fin 2), kernelVS δ u ‖x‖) = (δ ^ 2 / 2) * Real.sign u := by
  rw [integral_euclideanTwo_radial (kernelVS δ u), integral_radial_kernelVS hδ hu]

/-! ## Small-Thickness Asymptotic Expansions -/

private lemma isLittleO_nhdsGT_zero_of_bound {f : ℝ → ℝ} {n k : ℕ} (hk : n < k)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ δ : ℝ, 0 < δ → |f δ| ≤ C * δ ^ k) :
    f =o[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < c / (C + 1)))]
    with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := (hδ.2.trans_le (min_le_left _ _)).le
  have hδc : δ ≤ c / (C + 1) := (hδ.2.trans_le (min_le_right _ _)).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hδ0 n)]
  calc |f δ| ≤ C * δ ^ k := hf δ hδ0
    _ ≤ C * δ ^ (n + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1 hk) hC
    _ = (C * δ) * δ ^ n := by rw [pow_succ]; ring
    _ ≤ c * δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ0.le n)
        calc C * δ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hδc hC
          _ ≤ (C + 1) * (c / (C + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = c := mul_div_cancel₀ c (by linarith)

/-- Small-`δ` asymptotic expansion `K_vv^u(r) = δ² / (4π r) + o(δ²)` as `δ → 0+` for fixed
offset `u` and radial distance `r > 0`. -/
theorem kernelVV_asymptotic (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun δ ↦ kernelVV δ u r - δ ^ 2 / (4 * π * r)) =o[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ 2) := by
  let C : ℝ := (1 / (4 * π)) * ((|u| + 1) ^ 2 / (2 * r ^ 3))
  refine isLittleO_nhdsGT_zero_of_bound (k := 4) (C := C) (by norm_num) (by positivity)
    (fun δ hδ ↦ ?_)
  have hconst :
      δ ^ 2 / (4 * π * r) =
        (1 / (4 * π)) * ∫ _ in (0 : ℝ)..δ, ∫ _ in (u * δ)..((u + 1) * δ), r⁻¹ := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [Real.pi_pos.ne', hr.ne']; ring
  have hpoint : ∀ t : ℝ, 0 ≤ r⁻¹ - (√(r ^ 2 + t ^ 2))⁻¹ ∧
      r⁻¹ - (√(r ^ 2 + t ^ 2))⁻¹ ≤ t ^ 2 / (2 * r ^ 3) := fun t ↦ by
    have hge : r ≤ √(r ^ 2 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
    have hspos : 0 < √(r ^ 2 + t ^ 2) := hr.trans_le hge
    have hsum : 0 < √(r ^ 2 + t ^ 2) + r := by linarith
    have hident :
        r⁻¹ - (√(r ^ 2 + t ^ 2))⁻¹ =
          t ^ 2 / (r * √(r ^ 2 + t ^ 2) * (√(r ^ 2 + t ^ 2) + r)) := by
      field_simp [hr.ne', hspos.ne', hsum.ne']
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + t ^ 2)]
    rw [hident]
    exact ⟨by positivity, div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (by nlinarith [show r ^ 2 ≤ r * √(r ^ 2 + t ^ 2) by nlinarith])⟩
  have hinner_bound : ∀ z ∈ Icc (0 : ℝ) δ,
      0 ≤ (∫ _ in (u * δ)..((u + 1) * δ), r⁻¹) -
          (∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) ∧
      (∫ _ in (u * δ)..((u + 1) * δ), r⁻¹) -
          (∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) ≤
        ((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 3 := fun z hz ↦ by
    have hle : u * δ ≤ (u + 1) * δ := by nlinarith
    have hint2 : IntervalIntegrable (fun z' : ℝ ↦ (√(r ^ 2 + (z - z') ^ 2))⁻¹)
        volume (u * δ) ((u + 1) * δ) :=
      (Continuous.inv₀ (by fun_prop)
        (fun z' ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint2]
    refine ⟨intervalIntegral.integral_nonneg hle (fun z' _ ↦ (hpoint (z - z')).1), ?_⟩
    have hdom := intervalIntegral.integral_mono_on hle (intervalIntegrable_const.sub hint2)
      intervalIntegrable_const (fun z' hz' ↦ (hpoint (z - z')).2.trans (by
        have habs : |z - z'| ≤ (|u| + 1) * δ := by
          rw [abs_le]
          constructor <;> nlinarith [hz.1, hz.2, hz'.1, hz'.2, neg_abs_le u, le_abs_self u]
        have hsq : (z - z') ^ 2 ≤ ((|u| + 1) * δ) ^ 2 := by
          rw [← sq_abs (z - z')]; exact sq_le_sq' (by linarith [abs_nonneg (z - z')]) habs
        calc (z - z') ^ 2 / (2 * r ^ 3)
            ≤ ((|u| + 1) * δ) ^ 2 / (2 * r ^ 3) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = ((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 2 := by ring))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hdom
    exact hdom.trans_eq (by ring)
  have hintB : IntervalIntegrable
      (fun z : ℝ ↦ ∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) volume 0 δ := by
    have heq : (fun z : ℝ ↦ ∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹) =
        fun z : ℝ ↦ Real.arsinh (((u + 1) * δ - z) / r) - Real.arsinh ((u * δ - z) / r) := by
      ext z
      simp_rw [show ∀ z' : ℝ, (z - z') ^ 2 = (z' - z) ^ 2 from fun z' ↦ by ring]
      exact integral_inv_sqrt_sq_add_sub hr (u * δ) ((u + 1) * δ) z
    rw [heq]
    exact ((Continuous.arsinh (by fun_prop)).sub
      (Continuous.arsinh (by fun_prop))).intervalIntegrable 0 δ
  have hdiff_nn : 0 ≤ δ ^ 2 / (4 * π * r) - kernelVV δ u r := by
    rw [hconst, kernelVV_def, ← mul_sub,
      ← intervalIntegral.integral_sub intervalIntegrable_const hintB]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hδ.le (fun z hz ↦ (hinner_bound z hz).1))
  rw [← abs_neg, neg_sub, abs_of_nonneg hdiff_nn, hconst, kernelVV_def, ← mul_sub,
    ← intervalIntegral.integral_sub intervalIntegrable_const hintB]
  have hdom := intervalIntegral.integral_mono_on hδ.le (intervalIntegrable_const.sub hintB)
    intervalIntegrable_const (fun z hz ↦ (hinner_bound z hz).2)
  have hdom' :
      (∫ z in (0 : ℝ)..δ,
        ((∫ _ in (u * δ)..((u + 1) * δ), r⁻¹) -
          (∫ z' in (u * δ)..((u + 1) * δ), (√(r ^ 2 + (z - z') ^ 2))⁻¹))) ≤
        ((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 4 := by
    calc _ ≤ ∫ _ in (0 : ℝ)..δ, ((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 3 := hdom
      _ = ((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (1 / (4 * π)) * _
      ≤ (1 / (4 * π)) * (((|u| + 1) ^ 2 / (2 * r ^ 3)) * δ ^ 4) :=
        mul_le_mul_of_nonneg_left hdom' (by positivity)
    _ = C * δ ^ 4 := by dsimp only [C]; ring

/-- Small-`δ` asymptotic expansion `K_vs^u(r) = u δ³ / (4π r³) + o(δ³)` as `δ → 0+` for fixed
offset `u` and radial distance `r > 0`. -/
theorem kernelVS_asymptotic (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun δ ↦ kernelVS δ u r - u * δ ^ 3 / (4 * π * r ^ 3)) =o[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
  let C : ℝ := (1 / (4 * π)) * (3 / 40) *
    ((2 * |u| ^ 5 + |u + 1| ^ 5 + |u - 1| ^ 5) / r ^ 5)
  refine isLittleO_nhdsGT_zero_of_bound (k := 5) (C := C) (by norm_num) (by positivity)
    (fun δ hδ ↦ ?_)
  rw [kernelVS_eq_closed_form hr u]
  let R : ℝ → ℝ := fun t ↦ Real.arsinh t - (t - t ^ 3 / 6)
  have hrew :
      (1 / (4 * π)) *
          (2 * Real.arsinh (u * δ / r) -
            Real.arsinh ((u + 1) * δ / r) -
            Real.arsinh ((u - 1) * δ / r)) -
        u * δ ^ 3 / (4 * π * r ^ 3) =
      (1 / (4 * π)) *
        (2 * R (u * δ / r) - R ((u + 1) * δ / r) - R ((u - 1) * δ / r)) := by
    dsimp only [R]; field_simp [Real.pi_pos.ne', hr.ne']; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
  have hterm : ∀ c : ℝ, |R (c * δ / r)| ≤ (3 / 40) * (|c| ^ 5 / r ^ 5) * δ ^ 5 := fun c ↦ by
    calc |R (c * δ / r)| ≤ (3 / 40) * |c * δ / r| ^ 5 := abs_arsinh_sub_cubic_le (c * δ / r)
      _ = (3 / 40) * (|c| ^ 5 / r ^ 5) * δ ^ 5 := by
          rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hr]; ring
  calc (1 / (4 * π)) * _
      ≤ (1 / (4 * π)) *
          (2 * ((3 / 40) * (|u| ^ 5 / r ^ 5) * δ ^ 5) +
            (3 / 40) * (|u + 1| ^ 5 / r ^ 5) * δ ^ 5 +
            (3 / 40) * (|u - 1| ^ 5 / r ^ 5) * δ ^ 5) :=
        mul_le_mul_of_nonneg_left
          ((abs_two_mul_sub_sub_le _ _ _).trans
            (by linarith [hterm u, hterm (u + 1), hterm (u - 1)]))
          (by positivity)
    _ = C * δ ^ 5 := by dsimp only [C]; ring

/-- Small-`δ` asymptotic expansion `K_ss^u(r) = δ² / (4π r³) + o(δ³)` as `δ → 0+` for fixed
offset `u` and radial distance `r > 0`. -/
theorem kernelSS_asymptotic (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun δ ↦ kernelSS δ u r - δ ^ 2 / (4 * π * r ^ 3)) =o[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
  let C : ℝ := (1 / (4 * π * r)) * (3 / 8) *
    ((2 * u ^ 4 + (u - 1) ^ 4 + (u + 1) ^ 4) / r ^ 4)
  refine isLittleO_nhdsGT_zero_of_bound (k := 4) (C := C) (by norm_num) (by positivity)
    (fun δ hδ ↦ ?_)
  let Q : ℝ → ℝ := fun x ↦ (√(1 + x))⁻¹ - (1 - x / 2)
  have hscale : ∀ c : ℝ, (√(r ^ 2 + c ^ 2 * δ ^ 2))⁻¹ =
      r⁻¹ * (√(1 + (c * δ / r) ^ 2))⁻¹ := fun c ↦ by
    rw [show r ^ 2 + c ^ 2 * δ ^ 2 = r ^ 2 * (1 + (c * δ / r) ^ 2) by field_simp [hr.ne'],
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_inv]
  have hrew : kernelSS δ u r - δ ^ 2 / (4 * π * r ^ 3) =
      (1 / (4 * π * r)) *
        (2 * Q ((u * δ / r) ^ 2) - Q (((u - 1) * δ / r) ^ 2) - Q (((u + 1) * δ / r) ^ 2)) := by
    simp only [kernelSS_def, one_div]
    rw [show (2 * π * √(r ^ 2 + u ^ 2 * δ ^ 2))⁻¹ =
          (2 * π)⁻¹ * (√(r ^ 2 + u ^ 2 * δ ^ 2))⁻¹ by ring,
      show (4 * π * √(r ^ 2 + (u - 1) ^ 2 * δ ^ 2))⁻¹ =
          (4 * π)⁻¹ * (√(r ^ 2 + (u - 1) ^ 2 * δ ^ 2))⁻¹ by ring,
      show (4 * π * √(r ^ 2 + (u + 1) ^ 2 * δ ^ 2))⁻¹ =
          (4 * π)⁻¹ * (√(r ^ 2 + (u + 1) ^ 2 * δ ^ 2))⁻¹ by ring,
      hscale u, hscale (u - 1), hscale (u + 1)]
    dsimp only [Q]; field_simp [Real.pi_pos.ne', hr.ne']; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π * r))]
  have hterm : ∀ c : ℝ, |Q ((c * δ / r) ^ 2)| ≤ (3 / 8) * (c ^ 4 / r ^ 4) * δ ^ 4 := fun c ↦ by
    have hb := inv_sqrt_one_add_bounds (sq_nonneg (c * δ / r))
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
    calc Q ((c * δ / r) ^ 2) ≤ (3 / 8) * ((c * δ / r) ^ 2) ^ 2 := by
          dsimp only [Q]; linarith [hb.2]
      _ = (3 / 8) * (c ^ 4 / r ^ 4) * δ ^ 4 := by ring
  calc (1 / (4 * π * r)) * _
      ≤ (1 / (4 * π * r)) *
          (2 * ((3 / 8) * (u ^ 4 / r ^ 4) * δ ^ 4) +
            (3 / 8) * ((u - 1) ^ 4 / r ^ 4) * δ ^ 4 +
            (3 / 8) * ((u + 1) ^ 4 / r ^ 4) * δ ^ 4) :=
        mul_le_mul_of_nonneg_left
          ((abs_two_mul_sub_sub_le _ _ _).trans
            (by linarith [hterm u, hterm (u - 1), hterm (u + 1)]))
          (by positivity)
    _ = C * δ ^ 4 := by dsimp only [C]; ring

end Papers.arxiv_2505_14649
