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

public import Papers.arxiv_2505_03430.Setup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zonal Exact Solutions on the Sphere (`Section 2`)

This module formalizes Section 2 of Sun-Chul Kim and Habin Yim, *Exact solutions of fluid
equations on a sphere* (`arXiv:2505.03430v1`), characterizing stationary solutions of the Euler
and Navier–Stokes vorticity-streamfunction equations depending solely on colatitude `θ`.

## Main declarations

* `Papers.arxiv_2505_03430.zonalVorticity`, `Papers.arxiv_2505_03430.basicVorticity`:
  two-parameter zonal vorticity family `ω(θ) = K₁ log(tan(θ / 2)) + K₂` and the Gauss-admissible
  basic vorticity `K₁ log(tan(θ / 2))` (`K₂ = 0`).
* `Papers.arxiv_2505_03430.colatLaplacian_zonalVorticity_eq_zero`,
  `Papers.arxiv_2505_03430.exists_zonalVorticity_of_colatLaplacian_eq_zero`: forward verification
  and complete ODE classification of `C²` zonal harmonic vorticities on `(0, π)`.
* `Papers.arxiv_2505_03430.colatSurfaceIntegral_zonalVorticity`,
  `Papers.arxiv_2505_03430.colatSurfaceIntegral_zonalVorticity_eq_zero_iff`: evaluation
  `∬_{S²} ω dA = 4 π K₂`, showing that the Gauss constraint selects `K₂ = 0`.
* `Papers.arxiv_2505_03430.northernHemisphere_surfaceIntegral_basicVorticity`,
  `Papers.arxiv_2505_03430.southernHemisphere_surfaceIntegral_basicVorticity`,
  `Papers.arxiv_2505_03430.northernHemisphere_surfaceIntegral_basicVorticity_ne_log_two`,
  `Papers.arxiv_2505_03430.northernHemisphere_coordIntegral_basicVorticity_ne_log_two`: exact
  hemisphere vorticity integrals `∓2π log 2` (and disproof of the `= log 2` display formula).
* `Papers.arxiv_2505_03430.basicAzimuthalSpeed`,
  `Papers.arxiv_2505_03430.basicStreamfunction`: exact closed-form azimuthal velocity
  profile `u_φ(θ) = -(sin θ)⁻¹ ∫_0^θ sin φ log(tan(φ / 2)) dφ` and associated zonal
  streamfunction `ψ(θ)`, together with pole continuity (`lim_{θ → 0⁺, π⁻} u_φ(θ) = 0`),
  equatorial reflection symmetry `u_φ(π - θ) = u_φ(θ)`, and strict unimodality at `θ = π / 2`
  (`u_φ(π / 2) = log 2`).

## Source correspondence

* `main.tex` (`arXiv:2505.03430v1`), Section 2, lines 133–164:
  - Zonal vorticity ODE `dω/dθ = K₁ / sin θ` and `ω(θ) = K₁ log(tan(θ / 2)) + K₂`:
    `zonalVorticity`, `hasDerivAt_zonalVorticity`, `colatLaplacian_zonalVorticity_eq_zero`,
    `exists_zonalVorticity_of_colatLaplacian_eq_zero`.
  - Gauss constraint `∬_Σ ω dA = 0` selecting `K₂ = 0`:
    `colatSurfaceIntegral_zonalVorticity`, `colatSurfaceIntegral_zonalVorticity_eq_zero_iff`,
    `basicVorticity`.
  - Streamfunction ODE `ψ'' + (cot θ) ψ' = -K₁ log(tan(θ / 2))` and azimuthal speed `u_φ`:
    `basicAzimuthalSpeed`, `basicAzimuthalSpeed_eq_integral`, `basicStreamfunction`,
    `basicStreamfunction_ode`, `isCommonEulerNavierStokesSolution_basic`.
  - Pole regularity, equatorial symmetry, and maximum at `θ = π / 2` for `K₁ = 1`:
    `tendsto_basicAzimuthalSpeed_zero`, `tendsto_basicAzimuthalSpeed_pi`,
    `continuousOn_basicAzimuthalSpeed`, `basicAzimuthalSpeed_pi_sub`,
    `basicAzimuthalSpeed_pi_div_two`, `strictMonoOn_basicAzimuthalSpeed_Icc_zero_pi_div_two`,
    `strictAntiOn_basicAzimuthalSpeed_Icc_pi_div_two_pi`,
    `basicAzimuthalSpeed_lt_log_two_of_ne_pi_div_two`.

## Formalization Notes

* In Section 2 (`main.tex` lines 156–158, `arXiv:2505.03430v1`), the northern and southern
  hemisphere integrals of the normalized basic vorticity `ω(θ) = log(tan(θ / 2))` (`K₁ = 1, K₂ = 0`)
  are stated as `∫_0^{2π} ∫_0^{π/2} ω dθ dφ = -∫_0^{2π} ∫_{π/2}^π ω dθ dφ = log 2`. Since
  `ω(θ) < 0` on `(0, π / 2)` and `ω(θ) > 0` on `(π / 2, π)`, the northern-hemisphere surface
  integral `∫_0^{2π} ∫_0^{π/2} ω(θ) sin θ dθ dφ` equals `-2π log 2` (and `+2π log 2` on the
  southern hemisphere), while the unweighted coordinate integral `∫_0^{2π} ∫_0^{π/2} ω(θ) dθ dφ`
  is strictly negative (`< 0 < log 2`). Both discrepancies are proved in
  `northernHemisphere_surfaceIntegral_basicVorticity_ne_log_two` and
  `northernHemisphere_coordIntegral_basicVorticity_ne_log_two`.
* In Section 2 (`main.tex` line 146, `arXiv:2505.03430v1`), the intermediate equation
  `∂_θ(sin θ ∂_θ ψ) = -K₁ log(tan(θ / 2))` omits the metric factor `sin θ` on the right-hand
  side (present in `ψ'' + (cot θ) ψ' = -K₁ log(tan(θ / 2))` on line 148 and in the integrated
  formula on line 151); the exact identity `∂_θ(sin θ ∂_θ ψ) = -K₁ sin θ log(tan(θ / 2))` is
  established in `deriv_sin_mul_deriv_basicStreamfunction`.
-/

@[expose] public section

open Filter Geometry.Sphere MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2505_03430

/-! ### Zonal Vorticity Family and ODE Classification -/

/-- Two-parameter zonal vorticity family `ω(θ) = K₁ log(tan(θ / 2)) + K₂` on `(0, π)`. -/
noncomputable def zonalVorticity (K₁ K₂ : ℝ) (θ : ℝ) : ℝ :=
  K₁ * Real.log (Real.tan (θ / 2)) + K₂

theorem zonalVorticity_def (K₁ K₂ : ℝ) (θ : ℝ) :
    zonalVorticity K₁ K₂ θ = K₁ * Real.log (Real.tan (θ / 2)) + K₂ := rfl

@[simp] theorem zonalVorticity_zero_left (K₂ θ : ℝ) :
    zonalVorticity 0 K₂ θ = K₂ := by
  simp [zonalVorticity_def]

@[simp] theorem zonalVorticity_pi_div_two (K₁ K₂ : ℝ) :
    zonalVorticity K₁ K₂ (Real.pi / 2) = K₂ := by
  have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp [zonalVorticity_def, h]

/-- Basic zonal vorticity `ω(θ) = K₁ log(tan(θ / 2))` selected by the Gauss constraint `K₂ = 0`. -/
noncomputable def basicVorticity (K₁ : ℝ) (θ : ℝ) : ℝ :=
  zonalVorticity K₁ 0 θ

theorem basicVorticity_def (K₁ : ℝ) (θ : ℝ) :
    basicVorticity K₁ θ = K₁ * Real.log (Real.tan (θ / 2)) := by
  simp [basicVorticity, zonalVorticity_def]

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma tan_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.tan (θ / 2) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_half_pos_of_mem_Ioo hθ) (cos_half_pos_of_mem_Ioo hθ)

/-- First derivative of `zonalVorticity K₁ K₂` on `θ ∈ (0, π)`:
`dω/dθ = K₁ / sin θ`. -/
theorem hasDerivAt_zonalVorticity (K₁ K₂ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (zonalVorticity K₁ K₂) (K₁ * (Real.sin θ)⁻¹) θ := by
  have hd_chi := hasDerivAt_mercatorChi hθ
  have heq : zonalVorticity K₁ K₂ = fun t ↦ K₁ * mercatorChi t + K₂ := by
    ext t; simp [zonalVorticity_def, mercatorChi_def]
  rw [heq]
  exact (hd_chi.const_mul K₁).add_const K₂

/-- Equatorial reflection property of `zonalVorticity`:
`zonalVorticity K₁ K₂ (π - θ) = -K₁ log(tan(θ / 2)) + K₂` for `θ ∈ (0, π)`. -/
theorem zonalVorticity_pi_sub (K₁ K₂ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    zonalVorticity K₁ K₂ (Real.pi - θ) = -(K₁ * Real.log (Real.tan (θ / 2))) + K₂ := by
  have hhalf : (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 := by ring
  have htan_pos : 0 < Real.tan (θ / 2) := tan_half_pos_of_mem_Ioo hθ
  rw [zonalVorticity_def, hhalf, Real.tan_pi_div_two_sub, Real.log_inv]
  ring

/-- Every zonal profile `zonalVorticity K₁ K₂` is harmonic for the spherical Laplace–Beltrami
operator on `θ ∈ (0, π)`. -/
theorem colatLaplacian_zonalVorticity_eq_zero (K₁ K₂ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    colatLaplacian (fun θ' _ ↦ zonalVorticity K₁ K₂ θ') θ φ = 0 := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hev : (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ zonalVorticity K₁ K₂ s) θ') =ᶠ[𝓝 θ]
      fun _ ↦ K₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with θ' hθ'
    have hs : Real.sin θ' ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne'
    rw [(hasDerivAt_zonalVorticity K₁ K₂ hθ').deriv]
    field_simp
  rw [colatLaplacian_def, hev.deriv_eq]
  simp

/-- Complete ODE classification of `C²` zonal harmonic functions on `(0, π)`: if `ω : ℝ → ℝ` is
`C²` on `Set.Ioo 0 Real.pi` and satisfies `colatLaplacian (fun θ' _ ↦ ω θ') θ 0 = 0` for all
`θ ∈ Set.Ioo 0 Real.pi`, then `ω θ = K₁ log(tan(θ / 2)) + K₂` on `Set.Ioo 0 Real.pi`. -/
theorem exists_zonalVorticity_of_colatLaplacian_eq_zero {ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 2 ω (Set.Ioo 0 Real.pi))
    (hlap : ∀ θ ∈ Set.Ioo 0 Real.pi, colatLaplacian (fun θ' _ ↦ ω θ') θ 0 = 0) :
    ∃ K₁ K₂ : ℝ, ∀ θ ∈ Set.Ioo 0 Real.pi, ω θ = zonalVorticity K₁ K₂ θ := by
  have hmem_pi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hdiff : DifferentiableOn ℝ ω (Set.Ioo 0 Real.pi) :=
    hω.differentiableOn two_ne_zero
  have hd_diff : DifferentiableOn ℝ (deriv ω) (Set.Ioo 0 Real.pi) := by
    have h1 := hω.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
    exact h1.differentiableOn one_ne_zero
  have hprod_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun t ↦ Real.sin t * deriv ω t) 0 θ := by
    intro θ hθ
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have h1 : DifferentiableAt ℝ (fun t ↦ Real.sin t * deriv ω t) θ :=
      Real.differentiableAt_sin.mul (hd_diff.differentiableAt (isOpen_Ioo.mem_nhds hθ))
    have h0 := hlap θ hθ
    simp only [colatLaplacian_def, deriv_const, mul_zero, add_zero, mul_eq_zero,
      inv_eq_zero] at h0
    have hd0 : deriv (fun t ↦ Real.sin t * deriv ω t) θ = 0 := h0.resolve_left hsin
    exact hd0 ▸ h1.hasDerivAt
  let K₁ : ℝ := Real.sin (Real.pi / 2) * deriv ω (Real.pi / 2)
  have hK₁ : ∀ θ ∈ Set.Ioo 0 Real.pi, Real.sin θ * deriv ω θ = K₁ := by
    intro θ hθ
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
      (fun t ht ↦ (hprod_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hprod_deriv t ht).deriv) hθ hmem_pi2
  let K₂ : ℝ := ω (Real.pi / 2)
  refine ⟨K₁, K₂, fun θ hθ ↦ ?_⟩
  have hdiff_sub : ∀ t ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun s ↦ ω s - zonalVorticity K₁ K₂ s) 0 t := by
    intro t ht
    have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have hω_at : HasDerivAt ω (deriv ω t) t :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hd_val : deriv ω t = K₁ * (Real.sin t)⁻¹ := by
      have hk := hK₁ t ht
      field_simp at hk ⊢
      linarith
    convert hω_at.sub (hasDerivAt_zonalVorticity K₁ K₂ ht) using 1
    rw [hd_val, sub_self]
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
    (fun t ht ↦ (hdiff_sub t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hdiff_sub t ht).deriv) hθ hmem_pi2
  have hval_pi2 : ω (Real.pi / 2) - zonalVorticity K₁ K₂ (Real.pi / 2) = 0 := by
    simp [K₂]
  linarith

/-! ### Exact Antiderivative, Gauss Constraint, and Hemisphere Integrals -/

/-- Explicit antiderivative
`H(θ) = (1 - cos θ) log(sin(θ / 2)) + (1 + cos θ) log(cos(θ / 2)) + log 2` of
`sin θ · log(tan(θ / 2))` on `(0, π)`, normalized so `H(π / 2) = 0`. -/
noncomputable def zonalSinLogPrimitive (θ : ℝ) : ℝ :=
  (1 - Real.cos θ) * Real.log (Real.sin (θ / 2)) +
    (1 + Real.cos θ) * Real.log (Real.cos (θ / 2)) + Real.log 2

theorem zonalSinLogPrimitive_def (θ : ℝ) :
    zonalSinLogPrimitive θ =
      (1 - Real.cos θ) * Real.log (Real.sin (θ / 2)) +
        (1 + Real.cos θ) * Real.log (Real.cos (θ / 2)) + Real.log 2 := rfl

@[simp] theorem zonalSinLogPrimitive_pi_div_two :
    zonalSinLogPrimitive (Real.pi / 2) = 0 := by
  have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [zonalSinLogPrimitive_def, h, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.log_div (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero,
    Real.log_sqrt (by norm_num)]
  ring

/-- Equatorial reflection symmetry of `zonalSinLogPrimitive` about `θ = π / 2`:
`H(π - θ) = H(θ)`. -/
theorem zonalSinLogPrimitive_pi_sub (θ : ℝ) :
    zonalSinLogPrimitive (Real.pi - θ) = zonalSinLogPrimitive θ := by
  have hhalf : (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 := by ring
  rw [zonalSinLogPrimitive_def, zonalSinLogPrimitive_def, hhalf, Real.cos_pi_sub,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  ring

/-- Derivative of `zonalSinLogPrimitive` on `θ ∈ (0, π)`:
`H'(θ) = sin θ · log(tan(θ / 2))`. -/
theorem hasDerivAt_zonalSinLogPrimitive {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt zonalSinLogPrimitive (Real.sin θ * Real.log (Real.tan (θ / 2))) θ := by
  have hs : 0 < Real.sin (θ / 2) := sin_half_pos_of_mem_Ioo hθ
  have hc : 0 < Real.cos (θ / 2) := cos_half_pos_of_mem_Ioo hθ
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const (2 : ℝ)⁻¹
  have hd_sin_h : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ / 2)).comp θ hhalf
  have hd_cos_h : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ / 2)).comp θ hhalf
  have hd_log_s : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin (t / 2)))
      ((Real.cos (θ / 2) * (1 / 2)) / Real.sin (θ / 2)) θ :=
    hd_sin_h.log hs.ne'
  have hd_log_c : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos (t / 2)))
      ((-Real.sin (θ / 2) * (1 / 2)) / Real.cos (θ / 2)) θ :=
    hd_cos_h.log hc.ne'
  have hd_one_sub : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin θ) θ := by
    convert (hasDerivAt_const θ 1).sub (Real.hasDerivAt_cos θ) using 1
    ring
  have hd_one_add : HasDerivAt (fun t : ℝ ↦ 1 + Real.cos t) (-Real.sin θ) θ := by
    convert (hasDerivAt_const θ 1).add (Real.hasDerivAt_cos θ) using 1
    ring
  have htot := ((hd_one_sub.mul hd_log_s).add (hd_one_add.mul hd_log_c)).add_const (Real.log 2)
  refine htot.congr_deriv ?_
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcos_θ : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  rw [Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne', hsin_θ, hcos_θ]
  generalize Real.log (Real.sin (θ / 2)) = L1
  generalize Real.log (Real.cos (θ / 2)) = L2
  field_simp [hs.ne', hc.ne']
  rw [div_eq_mul_one_div]
  have htrig : Real.sin (θ * (1 / 2)) ^ 2 + Real.cos (θ * (1 / 2)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ * (1 / 2))
  linear_combination (Real.sin (θ * (1 / 2)) ^ 2 - Real.cos (θ * (1 / 2)) ^ 2) * htrig

private lemma tendsto_sq_mul_log_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have h_le : ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ 2 - x ≤ x ^ 2 * Real.log x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    have hneg : 1 - x⁻¹ ≤ Real.log x := by linarith
    have hmul : x ^ 2 * (1 - x⁻¹) ≤ x ^ 2 * Real.log x :=
      mul_le_mul_of_nonneg_left hneg (sq_nonneg x)
    have hid : x ^ 2 * (1 - x⁻¹) = x ^ 2 - x := by field_simp
    linarith
  have h_ge : ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ 2 * Real.log x ≤ x ^ 2 * (x - 1) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (sq_nonneg x)
  have h_lo : Tendsto (fun x : ℝ ↦ x ^ 2 - x) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2 - x) (𝓝[>] 0) (𝓝 (0 ^ 2 - 0)) :=
      ((continuous_pow 2).sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have h_hi : Tendsto (fun x : ℝ ↦ x ^ 2 * (x - 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2 * (x - 1)) (𝓝[>] 0) (𝓝 (0 ^ 2 * (0 - 1))) :=
      ((continuous_pow 2).mul (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi h_le h_ge

private lemma tendsto_mul_log_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.sqrt_pos.mpr hx
  have hev : (fun x : ℝ ↦ 2 * (Real.sqrt x ^ 2 * Real.log (Real.sqrt x))) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ x * Real.log x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    conv_rhs => rw [← hsq, Real.log_pow]
    push_cast
    ring
  simpa using ((tendsto_sq_mul_log_self_nhdsGT_zero.comp hsqrt).const_mul 2).congr' hev

/-- Right-hand limit of `zonalSinLogPrimitive` at the north pole `θ = 0`:
`lim_{θ → 0⁺} H(θ) = log 2`. -/
theorem tendsto_zonalSinLogPrimitive_zero :
    Tendsto zonalSinLogPrimitive (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hsin_gt : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2)) (𝓝[>] 0) (𝓝 (Real.sin (0 / 2))) :=
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact sin_half_pos_of_mem_Ioo hθ
  have hterm₁ : Tendsto (fun θ : ℝ ↦ (1 - Real.cos θ) * Real.log (Real.sin (θ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun θ : ℝ ↦ (1 - Real.cos θ) * Real.log (Real.sin (θ / 2))) =
        fun θ : ℝ ↦ 2 * (Real.sin (θ / 2) ^ 2 * Real.log (Real.sin (θ / 2))) := by
      ext θ
      have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
          conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [h1]
      ring
    rw [heq]
    simpa using (tendsto_sq_mul_log_self_nhdsGT_zero.comp hsin_gt).const_mul 2
  have hterm₂ : Tendsto
      (fun θ : ℝ ↦ (1 + Real.cos θ) * Real.log (Real.cos (θ / 2)) + Real.log 2)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hcont : ContinuousAt
        (fun θ : ℝ ↦ (1 + Real.cos θ) * Real.log (Real.cos (θ / 2)) + Real.log 2) 0 := by
      refine ((continuous_const.add Real.continuous_cos).continuousAt.mul ?_).add
        continuous_const.continuousAt
      refine (Real.continuousAt_log ?_).comp
        (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
      norm_num
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto
      (fun θ : ℝ ↦ (1 - Real.cos θ) * Real.log (Real.sin (θ / 2)) +
        ((1 + Real.cos θ) * Real.log (Real.cos (θ / 2)) + Real.log 2))
      (𝓝[>] 0) (𝓝 (0 + Real.log 2)) := hterm₁.add hterm₂
  rw [zero_add] at hsum
  exact hsum.congr fun θ ↦ by dsimp [zonalSinLogPrimitive]; ring

/-- Left-hand limit of `zonalSinLogPrimitive` at the south pole `θ = π`:
`lim_{θ → π⁻} H(θ) = log 2`. -/
theorem tendsto_zonalSinLogPrimitive_pi :
    Tendsto zonalSinLogPrimitive (𝓝[<] Real.pi) (𝓝 (Real.log 2)) := by
  have href : Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝 (Real.pi - Real.pi)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < Real.pi)
      change 0 < Real.pi - θ
      linarith
  have heq : zonalSinLogPrimitive = fun θ : ℝ ↦ zonalSinLogPrimitive (Real.pi - θ) := by
    ext θ
    exact (zonalSinLogPrimitive_pi_sub θ).symm
  rw [heq]
  exact tendsto_zonalSinLogPrimitive_zero.comp href

private lemma norm_sin_mul_log_tan_half_le_four {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ‖Real.sin θ * Real.log (Real.tan (θ / 2))‖ ≤ 4 := by
  have hs : 0 < Real.sin (θ / 2) := sin_half_pos_of_mem_Ioo hθ
  have hc : 0 < Real.cos (θ / 2) := cos_half_pos_of_mem_Ioo hθ
  have h_elem : ∀ x : ℝ, 0 < x → x ≤ 1 → x * |Real.log x| ≤ 1 := by
    intro x hx hx1
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [abs_of_nonpos hlog_neg]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    have h1 : -Real.log x ≤ x⁻¹ - 1 := by linarith
    have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : x * (x⁻¹ - 1) = 1 - x := by field_simp
    linarith
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne', hsin_θ, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sin (θ / 2)), abs_of_pos hc]
  have habs : |Real.log (Real.sin (θ / 2)) - Real.log (Real.cos (θ / 2))| ≤
      |Real.log (Real.sin (θ / 2))| + |Real.log (Real.cos (θ / 2))| :=
    abs_sub _ _
  have hb₁ : Real.sin (θ / 2) * |Real.log (Real.sin (θ / 2))| ≤ 1 :=
    h_elem _ hs (Real.sin_le_one _)
  have hb₂ : Real.cos (θ / 2) * |Real.log (Real.cos (θ / 2))| ≤ 1 :=
    h_elem _ hc (Real.cos_le_one _)
  have hsc₁ : Real.cos (θ / 2) * (Real.sin (θ / 2) * |Real.log (Real.sin (θ / 2))|) ≤ 1 := by
    simpa using mul_le_mul (Real.cos_le_one _) hb₁ (by positivity) zero_le_one
  have hsc₂ : Real.sin (θ / 2) * (Real.cos (θ / 2) * |Real.log (Real.cos (θ / 2))|) ≤ 1 := by
    simpa using mul_le_mul (Real.sin_le_one _) hb₂ (by positivity) zero_le_one
  have hmul : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) *
      |Real.log (Real.sin (θ / 2)) - Real.log (Real.cos (θ / 2))| ≤
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) *
        (|Real.log (Real.sin (θ / 2))| + |Real.log (Real.cos (θ / 2))|) :=
    mul_le_mul_of_nonneg_left habs (by positivity)
  linarith

/-- `θ ↦ sin θ · log(tan(θ / 2))` is interval integrable on `[a, b]` for all `0 ≤ a ≤ b ≤ π`. -/
theorem intervalIntegrable_sin_mul_log_tan_half {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun θ ↦ Real.sin θ * Real.log (Real.tan (θ / 2))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
  have hae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo a b)),
      ‖Real.sin θ * Real.log (Real.tan (θ / 2))‖ ≤ 4 := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ ?_
    exact norm_sin_mul_log_tan_half_le_four (Set.Ioo_subset_Ioo ha hb hθ)
  have htan_meas : Measurable Real.tan := by
    rw [funext Real.tan_eq_sin_div_cos]
    exact Real.measurable_sin.div Real.measurable_cos
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.sin θ * Real.log (Real.tan (θ / 2))) volume :=
    (Real.measurable_sin.mul (Real.measurable_log.comp
      (htan_meas.comp (measurable_id.div_const 2)))).aestronglyMeasurable
  exact Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hmeas hae

/-- Fundamental-theorem-of-calculus evaluation on `[a, b] ⊆ (0, π)`:
`∫ θ in a..b, sin θ · log(tan(θ / 2)) = H(b) - H(a)`. -/
theorem integral_sin_mul_log_tan_half_eq_sub {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 Real.pi) (hb : b ∈ Set.Ioo 0 Real.pi) (hab : a ≤ b) :
    ∫ θ in a..b, Real.sin θ * Real.log (Real.tan (θ / 2)) =
      zonalSinLogPrimitive b - zonalSinLogPrimitive a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hasDerivAt_zonalSinLogPrimitive
      ⟨lt_of_lt_of_le ha.1 (Set.uIcc_of_le hab ▸ hθ).1,
        lt_of_le_of_lt (Set.uIcc_of_le hab ▸ hθ).2 hb.2⟩) ?_
  exact intervalIntegrable_sin_mul_log_tan_half ha.1.le hab hb.2.le

/-- Exact integral from the north pole `0` to any `θ ∈ (0, π)`:
`∫ φ in 0..θ, sin φ · log(tan(φ / 2)) = H(θ) - log 2`. -/
theorem integral_zero_sin_mul_log_tan_half {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∫ φ in (0 : ℝ)..θ, Real.sin φ * Real.log (Real.tan (φ / 2)) =
      zonalSinLogPrimitive θ - Real.log 2 := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * Real.log (Real.tan (φ / 2))
  have h_lim_int : Tendsto (fun ε : ℝ ↦ ∫ φ in ε..θ, f φ) (𝓝[>] 0)
      (𝓝 (∫ φ in (0 : ℝ)..θ, f φ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨min (δ / 8) (θ / 2), lt_min (by positivity) (half_pos hθ.1), fun ε hε_gt hdist ↦ ?_⟩
    have hε_pos : 0 < ε := hε_gt
    have hε_lt_half : ε < θ / 2 :=
      lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hdist) (min_le_right _ _)
    have hε_lt_δ : ε < δ / 8 :=
      lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hdist) (min_le_left _ _)
    have hsplit : (∫ φ in (0 : ℝ)..ε, f φ) + (∫ φ in ε..θ, f φ) = ∫ φ in (0 : ℝ)..θ, f φ :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_mul_log_tan_half le_rfl hε_pos.le (by linarith [hθ.2]))
        (intervalIntegrable_sin_mul_log_tan_half hε_pos.le (by linarith) hθ.2.le)
    have hbound : ‖∫ φ in (0 : ℝ)..ε, f φ‖ ≤ 4 * |ε - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
      rw [Set.uIoc_of_le hε_pos.le] at hφ
      exact norm_sin_mul_log_tan_half_le_four ⟨hφ.1, lt_of_le_of_lt hφ.2 (by linarith [hθ.2])⟩
    rw [Real.dist_eq]
    have heq_diff : (∫ φ in ε..θ, f φ) - (∫ φ in (0 : ℝ)..θ, f φ) = -(∫ φ in (0 : ℝ)..ε, f φ) := by
      linarith
    rw [heq_diff, abs_neg, ← Real.norm_eq_abs]
    rw [sub_zero, abs_of_pos hε_pos] at hbound
    linarith
  have h_lim_prim : Tendsto (fun ε : ℝ ↦ zonalSinLogPrimitive θ - zonalSinLogPrimitive ε)
      (𝓝[>] 0) (𝓝 (zonalSinLogPrimitive θ - Real.log 2)) :=
    tendsto_const_nhds.sub tendsto_zonalSinLogPrimitive_zero
  have hev : (fun ε : ℝ ↦ ∫ φ in ε..θ, f φ) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ zonalSinLogPrimitive θ - zonalSinLogPrimitive ε := by
    filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
    exact integral_sin_mul_log_tan_half_eq_sub ⟨hε.1, lt_trans hε.2 hθ.2⟩ hθ hε.2.le
  exact tendsto_nhds_unique h_lim_int (h_lim_prim.congr' hev.symm)

/-- Exact integral from `θ ∈ (0, π)` to the south pole `π`:
`∫ φ in θ..π, sin φ · log(tan(φ / 2)) = log 2 - H(θ)`. -/
theorem integral_sin_mul_log_tan_half_pi {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∫ φ in θ..Real.pi, Real.sin φ * Real.log (Real.tan (φ / 2)) =
      Real.log 2 - zonalSinLogPrimitive θ := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * Real.log (Real.tan (φ / 2))
  have h_lim_int : Tendsto (fun b : ℝ ↦ ∫ φ in θ..b, f φ) (𝓝[<] Real.pi)
      (𝓝 (∫ φ in θ..Real.pi, f φ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨min (δ / 8) ((Real.pi - θ) / 2), lt_min (by positivity) (by linarith [hθ.2]),
      fun b hb_lt hdist ↦ ?_⟩
    have hb_lt_π : b < Real.pi := hb_lt
    have hdist' : Real.pi - b < min (δ / 8) ((Real.pi - θ) / 2) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hb_lt_π)] at hdist
      exact hdist
    have hθ_lt_b : θ < b := by linarith [lt_of_lt_of_le hdist' (min_le_right _ _)]
    have hπ_sub_δ : Real.pi - b < δ / 8 := lt_of_lt_of_le hdist' (min_le_left _ _)
    have hsplit : (∫ φ in θ..b, f φ) + (∫ φ in b..Real.pi, f φ) = ∫ φ in θ..Real.pi, f φ :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_mul_log_tan_half hθ.1.le hθ_lt_b.le hb_lt_π.le)
        (intervalIntegrable_sin_mul_log_tan_half (by linarith [hθ.1]) hb_lt_π.le le_rfl)
    have hbound : ‖∫ φ in b..Real.pi, f φ‖ ≤ 4 * |Real.pi - b| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      rw [Set.uIoc_of_le hb_lt_π.le, ae_iff]
      refine measure_mono_null (fun φ hφ ↦ ?_) (measure_singleton Real.pi)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, not_forall, not_le] at hφ
      rcases hφ with ⟨⟨h1, h2⟩, hgt⟩
      by_contra hne
      have hle := norm_sin_mul_log_tan_half_le_four
        ⟨lt_trans (by linarith [hθ.1]) h1, lt_of_le_of_ne h2 hne⟩
      linarith
    rw [Real.dist_eq]
    have heq_diff : (∫ φ in θ..b, f φ) - (∫ φ in θ..Real.pi, f φ) = -(∫ φ in b..Real.pi, f φ) := by
      linarith
    rw [heq_diff, abs_neg, ← Real.norm_eq_abs]
    rw [abs_of_pos (sub_pos.mpr hb_lt_π)] at hbound
    linarith
  have h_lim_prim : Tendsto (fun b : ℝ ↦ zonalSinLogPrimitive b - zonalSinLogPrimitive θ)
      (𝓝[<] Real.pi) (𝓝 (Real.log 2 - zonalSinLogPrimitive θ)) :=
    tendsto_zonalSinLogPrimitive_pi.sub tendsto_const_nhds
  have hev : (fun b : ℝ ↦ ∫ φ in θ..b, f φ) =ᶠ[𝓝[<] Real.pi]
      fun b : ℝ ↦ zonalSinLogPrimitive b - zonalSinLogPrimitive θ := by
    filter_upwards [Ioo_mem_nhdsLT hθ.2] with b hb
    exact integral_sin_mul_log_tan_half_eq_sub hθ ⟨lt_trans hθ.1 hb.1, hb.2⟩ hb.1.le
  exact tendsto_nhds_unique h_lim_int (h_lim_prim.congr' hev.symm)

/-- Total colatitude surface integral of `zonalVorticity K₁ K₂` over `S²` equals `4 * π * K₂`. -/
theorem colatSurfaceIntegral_zonalVorticity (K₁ K₂ : ℝ) :
    colatSurfaceIntegral (fun θ _ ↦ zonalVorticity K₁ K₂ θ) = 4 * Real.pi * K₂ := by
  have hmem_pi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have htot_sin_log : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.log (Real.tan (θ / 2)) = 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_mul_log_tan_half le_rfl hmem_pi2.1.le hmem_pi2.2.le)
      (intervalIntegrable_sin_mul_log_tan_half hmem_pi2.1.le hmem_pi2.2.le le_rfl)
    rw [integral_zero_sin_mul_log_tan_half hmem_pi2, integral_sin_mul_log_tan_half_pi hmem_pi2,
      zonalSinLogPrimitive_pi_div_two] at hsplit
    linarith
  rw [colatSurfaceIntegral_def]
  have hinner :
      (fun θ ↦ (∫ _ in (0 : ℝ)..(2 * Real.pi), zonalVorticity K₁ K₂ θ) * Real.sin θ) =
        fun θ ↦ (2 * Real.pi * K₁) * (Real.sin θ * Real.log (Real.tan (θ / 2))) +
          (2 * Real.pi * K₂) * Real.sin θ := by
    ext θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, zonalVorticity_def]
    ring
  rw [hinner, intervalIntegral.integral_add
    ((intervalIntegrable_sin_mul_log_tan_half le_rfl Real.pi_pos.le le_rfl).const_mul _)
    ((Real.continuous_sin.intervalIntegrable 0 Real.pi).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, htot_sin_log,
    integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- The Gauss zero-total-vorticity constraint `colatSurfaceIntegral ω = 0` on the zonal family
`zonalVorticity K₁ K₂` holds if and only if `K₂ = 0`. -/
theorem colatSurfaceIntegral_zonalVorticity_eq_zero_iff (K₁ K₂ : ℝ) :
    colatSurfaceIntegral (fun θ _ ↦ zonalVorticity K₁ K₂ θ) = 0 ↔ K₂ = 0 := by
  rw [colatSurfaceIntegral_zonalVorticity]
  simp [Real.pi_ne_zero]

/-! ### Hemisphere Vorticity Integrals and Section 2 Discrepancy -/

/-- Exact northern-hemisphere surface integral of `basicVorticity 1` (`K₁ = 1, K₂ = 0`):
`∫_0^{π/2} (∫_0^{2π} ω(θ) dφ) sin θ dθ = -2π log 2`. -/
theorem northernHemisphere_surfaceIntegral_basicVorticity :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ) * Real.sin θ =
        -(2 * Real.pi * Real.log 2) := by
  have hmem_pi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hinner :
      (fun θ ↦ (∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ) * Real.sin θ) =
        fun θ ↦ (2 * Real.pi) * (Real.sin θ * Real.log (Real.tan (θ / 2))) := by
    ext θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, basicVorticity_def]
    ring
  rw [hinner, intervalIntegral.integral_const_mul, integral_zero_sin_mul_log_tan_half hmem_pi2,
    zonalSinLogPrimitive_pi_div_two]
  ring

/-- Exact southern-hemisphere surface integral of `basicVorticity 1` (`K₁ = 1, K₂ = 0`):
`∫_{π/2}^π (∫_0^{2π} ω(θ) dφ) sin θ dθ = 2π log 2`. -/
theorem southernHemisphere_surfaceIntegral_basicVorticity :
    ∫ θ in (Real.pi / 2)..Real.pi,
      (∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ) * Real.sin θ =
        2 * Real.pi * Real.log 2 := by
  have hmem_pi2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hinner :
      (fun θ ↦ (∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ) * Real.sin θ) =
        fun θ ↦ (2 * Real.pi) * (Real.sin θ * Real.log (Real.tan (θ / 2))) := by
    ext θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, basicVorticity_def]
    ring
  rw [hinner, intervalIntegral.integral_const_mul, integral_sin_mul_log_tan_half_pi hmem_pi2,
    zonalSinLogPrimitive_pi_div_two]
  ring

/-- Disproof of the `= log 2` hemisphere integral display formula (`main.tex` lines 156–158)
with the spherical area weight `sin θ dθ dφ`: the northern-hemisphere surface integral is
`-2π log 2 ≠ log 2`. -/
theorem northernHemisphere_surfaceIntegral_basicVorticity_ne_log_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ) * Real.sin θ ≠ Real.log 2 := by
  rw [northernHemisphere_surfaceIntegral_basicVorticity]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 2 * Real.pi * Real.log 2 := by positivity
  linarith

/-- Disproof of the `= log 2` hemisphere integral display formula (`main.tex` lines 156–158)
even for the unweighted coordinate integral `∫_0^{π/2} (∫_0^{2π} ω(θ) dφ) dθ`: since
`ω(θ) = log(tan(θ / 2)) ≤ 0` on `(0, π / 2)`, this integral is nonpositive whereas `log 2 > 0`. -/
theorem northernHemisphere_coordIntegral_basicVorticity_ne_log_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ ≠ Real.log 2 := by
  have hnonpos : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ∫ _ in (0 : ℝ)..(2 * Real.pi), basicVorticity 1 θ ≤ 0 := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine MeasureTheory.integral_nonpos_of_ae ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    dsimp only
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, basicVorticity_def, one_mul]
    have htan_pos : 0 < Real.tan (θ / 2) :=
      tan_half_pos_of_mem_Ioo ⟨hθ.1, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩
    have htan_le : Real.tan (θ / 2) ≤ 1 := by
      have hlt : θ / 2 ≤ Real.pi / 4 := by linarith [hθ.2]
      simpa [Real.tan_pi_div_four] using Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos htan_pos.le htan_le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ### Azimuthal Velocity Profile, Streamfunction ODE, Symmetry, and Unimodality -/

/-- Normalized basic azimuthal velocity profile `u_φ(θ)` (`K₁ = 1`) on `θ ∈ [0, π]`, defined by
`(log 2 - H(θ)) / sin θ = -(sin θ)⁻¹ ∫_0^θ sin φ log(tan(φ / 2)) dφ` for `θ ∈ (0, π)` and
extended continuously by `0` at the poles `θ = 0, π`. -/
noncomputable def basicAzimuthalSpeed (θ : ℝ) : ℝ :=
  if θ ∈ Set.Ioo 0 Real.pi then (Real.log 2 - zonalSinLogPrimitive θ) / Real.sin θ else 0

theorem basicAzimuthalSpeed_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    basicAzimuthalSpeed θ = (Real.log 2 - zonalSinLogPrimitive θ) / Real.sin θ := by
  simp [basicAzimuthalSpeed, hθ]

@[simp] theorem basicAzimuthalSpeed_zero : basicAzimuthalSpeed 0 = 0 := by
  simp [basicAzimuthalSpeed]

@[simp] theorem basicAzimuthalSpeed_pi : basicAzimuthalSpeed Real.pi = 0 := by
  simp [basicAzimuthalSpeed]

@[simp] theorem basicAzimuthalSpeed_pi_div_two :
    basicAzimuthalSpeed (Real.pi / 2) = Real.log 2 := by
  have hmem : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [basicAzimuthalSpeed_of_mem_Ioo hmem, zonalSinLogPrimitive_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Integral representation of `basicAzimuthalSpeed` (`main.tex` line 151 for `K₁ = 1`):
`u_φ(θ) = -(sin θ)⁻¹ ∫_0^θ sin φ log(tan(φ / 2)) dφ` for `θ ∈ (0, π)`. -/
theorem basicAzimuthalSpeed_eq_integral {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    basicAzimuthalSpeed θ =
      -(Real.sin θ)⁻¹ * ∫ φ in (0 : ℝ)..θ, Real.sin φ * Real.log (Real.tan (φ / 2)) := by
  rw [basicAzimuthalSpeed_of_mem_Ioo hθ, integral_zero_sin_mul_log_tan_half hθ]
  ring

/-- Equatorial reflection symmetry of `basicAzimuthalSpeed`:
`u_φ(π - θ) = u_φ(θ)` for all `θ : ℝ`. -/
theorem basicAzimuthalSpeed_pi_sub (θ : ℝ) :
    basicAzimuthalSpeed (Real.pi - θ) = basicAzimuthalSpeed θ := by
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · have hθ' : Real.pi - θ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [basicAzimuthalSpeed_of_mem_Ioo hθ', basicAzimuthalSpeed_of_mem_Ioo hθ,
      zonalSinLogPrimitive_pi_sub, Real.sin_pi_sub]
  · have hθ' : Real.pi - θ ∉ Set.Ioo 0 Real.pi := by
      intro hmem
      exact hθ ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    simp [basicAzimuthalSpeed, hθ, hθ']

/-- Smoothness (`C^2`) of `basicAzimuthalSpeed` on the open colatitude interval `(0, π)`. -/
theorem contDiffOn_basicAzimuthalSpeed :
    ContDiffOn ℝ 2 basicAzimuthalSpeed (Set.Ioo 0 Real.pi) := by
  have hcongr : Set.EqOn basicAzimuthalSpeed
      (fun θ ↦ (Real.log 2 - zonalSinLogPrimitive θ) / Real.sin θ) (Set.Ioo 0 Real.pi) :=
    fun _ hθ ↦ basicAzimuthalSpeed_of_mem_Ioo hθ
  refine ContDiffOn.congr ?_ hcongr
  refine ContDiffOn.div ?_ Real.contDiff_sin.contDiffOn
    fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine contDiffOn_const.sub ?_
  have hhalf : ContDiffOn ℝ 2 (fun θ : ℝ ↦ θ / 2) (Set.Ioo 0 Real.pi) :=
    (contDiff_id.div_const 2).contDiffOn
  have h1 : ContDiffOn ℝ 2 (fun θ : ℝ ↦ (1 - Real.cos θ) * Real.log (Real.sin (θ / 2)))
      (Set.Ioo 0 Real.pi) :=
    (contDiffOn_const.sub Real.contDiff_cos.contDiffOn).mul
      ((Real.contDiff_sin.contDiffOn.comp hhalf (mapsTo_univ _ _)).log
        fun θ hθ ↦ (sin_half_pos_of_mem_Ioo hθ).ne')
  have h2 : ContDiffOn ℝ 2 (fun θ : ℝ ↦ (1 + Real.cos θ) * Real.log (Real.cos (θ / 2)))
      (Set.Ioo 0 Real.pi) :=
    (contDiffOn_const.add Real.contDiff_cos.contDiffOn).mul
      ((Real.contDiff_cos.contDiffOn.comp hhalf (mapsTo_univ _ _)).log
        fun θ hθ ↦ (cos_half_pos_of_mem_Ioo hθ).ne')
  exact (h1.add h2).add contDiffOn_const

/-- Derivative identity `(sin θ · u_φ(θ))' = -sin θ · log(tan(θ / 2))` for `θ ∈ (0, π)`. -/
theorem hasDerivAt_sin_mul_basicAzimuthalSpeed {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t ↦ Real.sin t * basicAzimuthalSpeed t)
      (-(Real.sin θ * Real.log (Real.tan (θ / 2)))) θ := by
  have hev : (fun t ↦ Real.sin t * basicAzimuthalSpeed t) =ᶠ[𝓝 θ]
      fun t ↦ Real.log 2 - zonalSinLogPrimitive t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    rw [basicAzimuthalSpeed_of_mem_Ioo ht, mul_div_cancel₀ _ hsin]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert (hasDerivAt_const θ (Real.log 2)).sub (hasDerivAt_zonalSinLogPrimitive hθ) using 1
  ring

/-- Limit of `basicAzimuthalSpeed` at the north pole: `lim_{θ → 0⁺} u_φ(θ) = 0`. -/
theorem tendsto_basicAzimuthalSpeed_zero :
    Tendsto basicAzimuthalSpeed (𝓝[>] 0) (𝓝 0) := by
  have hsin_gt : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2)) (𝓝[>] 0) (𝓝 (Real.sin (0 / 2))) :=
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact sin_half_pos_of_mem_Ioo hθ
  have h_integrand : Tendsto (fun φ : ℝ ↦ Real.sin φ * Real.log (Real.tan (φ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun φ : ℝ ↦ (2 * Real.cos (φ / 2)) *
        (Real.sin (φ / 2) * Real.log (Real.sin (φ / 2)))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun φ : ℝ ↦ 2 * Real.cos (φ / 2)) (𝓝[>] 0) (𝓝 (2 * Real.cos (0 / 2))) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.div_const 2))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_mul_log_self_nhdsGT_zero
      simpa using hc.mul (hmul_log.comp hsin_gt)
    have ht2 : Tendsto (fun φ : ℝ ↦ Real.sin φ * Real.log (Real.cos (φ / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hs : Tendsto Real.sin (𝓝[>] 0) (𝓝 (Real.sin 0)) :=
        Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlc : ContinuousAt (fun φ : ℝ ↦ Real.log (Real.cos (φ / 2))) 0 :=
        (Real.continuousAt_log (by norm_num)).comp
          (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
      simpa using hs.mul (hlc.tendsto.mono_left nhdsWithin_le_nhds)
    have hev : (fun φ : ℝ ↦ (2 * Real.cos (φ / 2)) *
        (Real.sin (φ / 2) * Real.log (Real.sin (φ / 2))) -
          Real.sin φ * Real.log (Real.cos (φ / 2))) =ᶠ[𝓝[>] 0]
        fun φ : ℝ ↦ Real.sin φ * Real.log (Real.tan (φ / 2)) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ
      have hs : 0 < Real.sin (φ / 2) := sin_half_pos_of_mem_Ioo hφ
      have hc : 0 < Real.cos (φ / 2) := cos_half_pos_of_mem_Ioo hφ
      have hsin_φ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.sin_two_mul]
      rw [Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne', hsin_φ]
      ring
    simpa using (ht1.sub ht2).congr' hev
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_integrand (ε / 4) (by positivity)
  have hsin_slope : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [div_eq_inv_mul] using
      hd.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
  obtain ⟨δ₂, hδ₂, hbound₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsin_slope (1 / 2) (by norm_num)
  refine ⟨min (min δ₁ δ₂) (Real.pi / 2),
    lt_min (lt_min hδ₁ hδ₂) (half_pos Real.pi_pos), fun θ hθ_gt hdist ↦ ?_⟩
  have hθ_pos : 0 < θ := hθ_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos] at hdist
  have hθ_δ₁ : θ < δ₁ := lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_left _ _)) (min_le_left _ _)
  have hθ_δ₂ : θ < δ₂ := lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_left _ _)) (min_le_right _ _)
  have hθ_pi2 : θ < Real.pi / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hθ_ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_pos, lt_trans hθ_pi2 (by linarith [Real.pi_pos])⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2
  have hslope_dist : dist (Real.sin θ / θ) 1 < 1 / 2 :=
    hbound₂ hθ_pos (by simpa [Real.dist_eq, abs_of_pos hθ_pos] using hθ_δ₂)
  rw [Real.dist_eq, abs_lt] at hslope_dist
  have hθ_le_2sin : θ ≤ 2 * Real.sin θ := by
    have h1 : 1 / 2 < Real.sin θ / θ := by linarith [hslope_dist.1]
    have h2 : (1 / 2) * θ < (Real.sin θ / θ) * θ := mul_lt_mul_of_pos_right h1 hθ_pos
    rw [div_mul_cancel₀ _ hθ_pos.ne'] at h2
    linarith
  have hint_bound : ‖∫ φ in (0 : ℝ)..θ, Real.sin φ * Real.log (Real.tan (φ / 2))‖ ≤
      (ε / 4) * |θ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
    rw [Set.uIoc_of_le hθ_pos.le] at hφ
    have hb := hbound₁ hφ.1
      (by simpa [Real.dist_eq, abs_of_pos hφ.1] using lt_of_le_of_lt hφ.2 hθ_δ₁)
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hb
    exact hb.le
  rw [sub_zero, abs_of_pos hθ_pos] at hint_bound
  rw [Real.dist_eq, sub_zero, basicAzimuthalSpeed_eq_integral hθ_ioo, abs_mul, abs_neg,
    abs_inv, abs_of_pos hsin_pos, ← Real.norm_eq_abs]
  have hmul₁ : (Real.sin θ)⁻¹ *
      ‖∫ φ in (0 : ℝ)..θ, Real.sin φ * Real.log (Real.tan (φ / 2))‖ ≤
      (Real.sin θ)⁻¹ * ((ε / 4) * θ) :=
    mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hsin_pos.le)
  have hmul₂ : (Real.sin θ)⁻¹ * ((ε / 4) * θ) ≤ (Real.sin θ)⁻¹ * ((ε / 4) * (2 * Real.sin θ)) := by
    gcongr
  have hsimp : (Real.sin θ)⁻¹ * ((ε / 4) * (2 * Real.sin θ)) = ε / 2 := by
    field_simp
    ring
  linarith

/-- Limit of `basicAzimuthalSpeed` at the south pole: `lim_{θ → π⁻} u_φ(θ) = 0`. -/
theorem tendsto_basicAzimuthalSpeed_pi :
    Tendsto basicAzimuthalSpeed (𝓝[<] Real.pi) (𝓝 0) := by
  have href : Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun θ : ℝ ↦ Real.pi - θ) (𝓝[<] Real.pi) (𝓝 (Real.pi - Real.pi)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < Real.pi)
      change 0 < Real.pi - θ
      linarith
  have heq : basicAzimuthalSpeed = fun θ : ℝ ↦ basicAzimuthalSpeed (Real.pi - θ) := by
    ext θ; exact (basicAzimuthalSpeed_pi_sub θ).symm
  rw [heq]
  exact tendsto_basicAzimuthalSpeed_zero.comp href

/-- Continuity of `basicAzimuthalSpeed` on the closed interval `[0, π]` including both poles. -/
theorem continuousOn_basicAzimuthalSpeed :
    ContinuousOn basicAzimuthalSpeed (Set.Icc 0 Real.pi) := by
  intro θ hθ
  by_cases h0 : θ = 0
  · subst h0
    rw [ContinuousWithinAt, basicAzimuthalSpeed_zero, nhdsWithin_Icc_eq_nhdsGE Real.pi_pos,
      ← Set.insert_Ioi, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨by simpa using tendsto_pure_nhds basicAzimuthalSpeed 0,
      tendsto_basicAzimuthalSpeed_zero⟩
  · by_cases hπ : θ = Real.pi
    · subst hπ
      rw [ContinuousWithinAt, basicAzimuthalSpeed_pi, nhdsWithin_Icc_eq_nhdsLE Real.pi_pos,
        ← Set.insert_Iio, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨by simpa using tendsto_pure_nhds basicAzimuthalSpeed Real.pi,
        tendsto_basicAzimuthalSpeed_pi⟩
    · have hmem : θ ∈ Set.Ioo 0 Real.pi :=
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), lt_of_le_of_ne hθ.2 hπ⟩
      exact (contDiffOn_basicAzimuthalSpeed.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds hmem)).continuousWithinAt

/-- Zonal streamfunction `ψ(θ) = ∫_{π/2}^θ K₁ u_φ(t) dt` associated to `basicVorticity K₁`,
chosen so that `u_φ = -∂_θ ψ = K₁ · basicAzimuthalSpeed` and `-Δ_{S²} ψ = basicVorticity K₁`. -/
noncomputable def basicStreamfunction (K₁ : ℝ) (θ : ℝ) : ℝ :=
  ∫ t in (Real.pi / 2)..θ, K₁ * basicAzimuthalSpeed t

theorem basicStreamfunction_def (K₁ : ℝ) (θ : ℝ) :
    basicStreamfunction K₁ θ = ∫ t in (Real.pi / 2)..θ, K₁ * basicAzimuthalSpeed t := rfl

/-- First derivative of `basicStreamfunction K₁` on `θ ∈ (0, π)`:
`-∂_θ ψ(θ) = K₁ * basicAzimuthalSpeed θ`. -/
theorem hasDerivAt_basicStreamfunction (K₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (basicStreamfunction K₁) (K₁ * basicAzimuthalSpeed θ) θ := by
  have hcont : ContinuousOn (fun t ↦ K₁ * basicAzimuthalSpeed t) (Set.Icc 0 Real.pi) :=
    continuousOn_const.mul continuousOn_basicAzimuthalSpeed
  have hsub : Set.uIcc (Real.pi / 2) θ ⊆ Set.Icc 0 Real.pi :=
    Set.uIcc_subset_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hθ.1.le, hθ.2.le⟩
  have hint : IntervalIntegrable (fun t ↦ K₁ * basicAzimuthalSpeed t) volume (Real.pi / 2) θ :=
    (hcont.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
    (hcont.continuousAt (Icc_mem_nhds hθ.1 hθ.2))

/-- Corrected intermediate streamfunction ODE (`main.tex` line 146 with the metric factor `sin θ`):
`∂_θ(sin θ · ∂_θ ψ) = -K₁ sin θ · log(tan(θ / 2))` on `θ ∈ (0, π)`. -/
theorem deriv_sin_mul_deriv_basicStreamfunction (K₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (fun θ' ↦ Real.sin θ' * deriv (basicStreamfunction K₁) θ') θ =
      -K₁ * Real.sin θ * Real.log (Real.tan (θ / 2)) := by
  have hev : (fun θ' ↦ Real.sin θ' * deriv (basicStreamfunction K₁) θ') =ᶠ[𝓝 θ]
      fun θ' ↦ K₁ * (Real.sin θ' * basicAzimuthalSpeed θ') := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with θ' hθ'
    rw [(hasDerivAt_basicStreamfunction K₁ hθ').deriv]
    ring
  rw [hev.deriv_eq, deriv_const_mul_field, (hasDerivAt_sin_mul_basicAzimuthalSpeed hθ).deriv]
  ring

/-- Streamfunction ODE (`main.tex` line 148) and Poisson equation `-Δ_{S²} ψ = ω` on `θ ∈ (0, π)`:
`-colatLaplacian (fun θ' _ ↦ basicStreamfunction K₁ θ') θ φ = basicVorticity K₁ θ`. -/
theorem neg_colatLaplacian_basicStreamfunction (K₁ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    -colatLaplacian (fun θ' _ ↦ basicStreamfunction K₁ θ') θ φ = basicVorticity K₁ θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  simp [colatLaplacian_def, deriv_sin_mul_deriv_basicStreamfunction K₁ hθ, basicVorticity_def]
  field_simp

/-- Every zonal basic flow `(basicStreamfunction K₁, basicVorticity K₁)` is a simultaneous
stationary solution of the Euler and Navier–Stokes vorticity-stream equations on `S²`. -/
theorem isCommonEulerNavierStokesSolution_basic (K₁ : ℝ) :
    IsCommonEulerNavierStokesSolution
      (fun θ _ ↦ basicStreamfunction K₁ θ) (fun θ _ ↦ basicVorticity K₁ θ) := by
  intro θ hθ φ
  refine ⟨neg_colatLaplacian_basicStreamfunction K₁ hθ φ, ?_,
    colatLaplacian_zonalVorticity_eq_zero K₁ 0 hθ φ⟩
  simp [convectionJacobian_def]

/-! ### Strict Unimodality of `basicAzimuthalSpeed` with Maximum at `θ = π / 2` -/

private noncomputable def speedDerivNumer (θ : ℝ) : ℝ :=
  -(Real.sin θ ^ 2 * Real.log (Real.tan (θ / 2))) -
    Real.cos θ * (Real.log 2 - zonalSinLogPrimitive θ)

private lemma hasDerivAt_basicAzimuthalSpeed_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt basicAzimuthalSpeed (speedDerivNumer θ / Real.sin θ ^ 2) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hev : basicAzimuthalSpeed =ᶠ[𝓝 θ]
      fun t ↦ (Real.log 2 - zonalSinLogPrimitive t) / Real.sin t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact basicAzimuthalSpeed_of_mem_Ioo ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun t ↦ Real.log 2 - zonalSinLogPrimitive t)
      (-(Real.sin θ * Real.log (Real.tan (θ / 2)))) θ := by
    convert (hasDerivAt_const θ (Real.log 2)).sub (hasDerivAt_zonalSinLogPrimitive hθ) using 1
    ring
  refine (hnum.div (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
  dsimp [speedDerivNumer]
  ring

private lemma hasDerivAt_speedDerivNumer {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt speedDerivNumer
      (Real.sin θ * (-Real.log (Real.sin θ) - 1 + Real.log 2)) θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd_log_tan : HasDerivAt (fun t ↦ Real.log (Real.tan (t / 2))) (Real.sin θ)⁻¹ θ :=
    hasDerivAt_mercatorChi hθ
  have hd_sin_sq : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1
    push_cast
    ring
  have hd_term1 : HasDerivAt (fun t ↦ Real.sin t ^ 2 * Real.log (Real.tan (t / 2)))
      (2 * Real.sin θ * Real.cos θ * Real.log (Real.tan (θ / 2)) +
        Real.sin θ ^ 2 * (Real.sin θ)⁻¹) θ :=
    hd_sin_sq.mul hd_log_tan
  have hd_one_sub_H : HasDerivAt (fun t ↦ Real.log 2 - zonalSinLogPrimitive t)
      (-(Real.sin θ * Real.log (Real.tan (θ / 2)))) θ := by
    convert (hasDerivAt_const θ (Real.log 2)).sub (hasDerivAt_zonalSinLogPrimitive hθ) using 1
    ring
  have hd_term2 : HasDerivAt (fun t ↦ Real.cos t * (Real.log 2 - zonalSinLogPrimitive t))
      (-Real.sin θ * (Real.log 2 - zonalSinLogPrimitive θ) +
        Real.cos θ * (-(Real.sin θ * Real.log (Real.tan (θ / 2))))) θ :=
    (Real.hasDerivAt_cos θ).mul hd_one_sub_H
  refine (hd_term1.neg.sub hd_term2).congr_deriv ?_
  have hs : 0 < Real.sin (θ / 2) := sin_half_pos_of_mem_Ioo hθ
  have hc : 0 < Real.cos (θ / 2) := cos_half_pos_of_mem_Ioo hθ
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcos_θ : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  have hlog_sin : Real.log (Real.sin θ) =
      Real.log 2 + Real.log (Real.sin (θ / 2)) + Real.log (Real.cos (θ / 2)) := by
    rw [hsin_θ, Real.log_mul (mul_ne_zero two_ne_zero hs.ne') hc.ne',
      Real.log_mul two_ne_zero hs.ne']
  have hlog_tan : Real.log (Real.tan (θ / 2)) =
      Real.log (Real.sin (θ / 2)) - Real.log (Real.cos (θ / 2)) := by
    rw [Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne']
  dsimp [zonalSinLogPrimitive]
  rw [hlog_sin, hlog_tan]
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  field_simp [hsin_ne]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos_θ, hsin_sq]
  ring

private lemma tendsto_speedDerivNumer_zero :
    Tendsto speedDerivNumer (𝓝[>] 0) (𝓝 0) := by
  have htan_gt : Tendsto (fun θ : ℝ ↦ Real.tan (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun θ : ℝ ↦ Real.tan (θ / 2)) 0 :=
        (Real.continuousAt_tan.mpr (by norm_num)).comp (continuous_id.div_const 2).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact tan_half_pos_of_mem_Ioo hθ
  have hterm₁ : Tendsto (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.log (Real.tan (θ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have heq : ∀ᶠ θ : ℝ in 𝓝[>] 0,
        Real.sin θ ^ 2 * Real.log (Real.tan (θ / 2)) =
          (4 * Real.cos (θ / 2) ^ 4) *
            (Real.tan (θ / 2) ^ 2 * Real.log (Real.tan (θ / 2))) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      have hc : Real.cos (θ / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo hθ).ne'
      have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
      rw [Real.tan_eq_sin_div_cos, hsin_θ]
      field_simp
      ring
    have hcos_lim : Tendsto (fun θ : ℝ ↦ 4 * Real.cos (θ / 2) ^ 4) (𝓝[>] 0) (𝓝 4) := by
      have hcont : ContinuousAt (fun θ : ℝ ↦ 4 * Real.cos (θ / 2) ^ 4) 0 :=
        (continuous_const.mul
          ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 4)).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hcos_lim.mul (tendsto_sq_mul_log_self_nhdsGT_zero.comp htan_gt)
    rw [mul_zero] at hprod
    exact hprod.congr' (EventuallyEq.symm heq)
  have hterm₂ : Tendsto (fun θ : ℝ ↦ Real.cos θ * (Real.log 2 - zonalSinLogPrimitive θ))
      (𝓝[>] 0) (𝓝 0) := by
    have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 (Real.cos 0)) :=
      Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.cos_zero] at hcos
    have hsub : Tendsto (fun θ : ℝ ↦ Real.log 2 - zonalSinLogPrimitive θ)
        (𝓝[>] 0) (𝓝 (Real.log 2 - Real.log 2)) :=
      tendsto_const_nhds.sub tendsto_zonalSinLogPrimitive_zero
    rw [sub_self] at hsub
    simpa using hcos.mul hsub
  have htot := hterm₁.neg.sub hterm₂
  rw [neg_zero, sub_zero] at htot
  exact htot

private lemma speedDerivNumer_pi_div_two :
    speedDerivNumer (Real.pi / 2) = 0 := by
  have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp [speedDerivNumer, h]

private lemma speedDerivNumer_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < speedDerivNumer θ := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (Real.sin t) - 1 + Real.log 2
  have hg_anti : StrictAntiOn g (Set.Ioo 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    have hsin_a : 0 < Real.sin a :=
      Real.sin_pos_of_pos_of_lt_pi ha.1 (lt_trans ha.2 (by linarith [Real.pi_pos]))
    have hsin_lt : Real.sin a < Real.sin b :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos]) hb.2.le hab
    have hlog_lt : Real.log (Real.sin a) < Real.log (Real.sin b) :=
      Real.log_lt_log hsin_a hsin_lt
    dsimp [g]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc (Real.pi / 6) (Real.pi / 2)) := by
    refine (ContinuousOn.neg (ContinuousOn.log Real.continuous_sin.continuousOn fun t ht ↦ ?_)).sub
      continuousOn_const |>.add continuousOn_const
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le (by positivity) ht.1)
      (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))).ne'
  have hg_pi6 : 0 < g (Real.pi / 6) := by
    dsimp [g]
    rw [Real.sin_pi_div_six, one_div, Real.log_inv]
    have hhalf : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hpos := Real.exp_pos (1 / 2)
      rw [lt_inv_comm₀ (by positivity) hpos] at hhalf
      linarith
    have hexp : Real.exp 1 < 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith
  have hg_pi2 : g (Real.pi / 2) < 0 := by
    dsimp [g]
    rw [Real.sin_pi_div_two, Real.log_one]
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    linarith
  obtain ⟨θ_star, hθ_star_mem, hg_star⟩ :=
    intermediate_value_Icc' (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2) hg_cont
      ⟨hg_pi2.le, hg_pi6.le⟩
  have hθ_star_pos : 0 < θ_star := lt_of_lt_of_le (by positivity) hθ_star_mem.1
  have hθ_star_lt : θ_star < Real.pi / 2 := by
    by_contra hge
    have heq : θ_star = Real.pi / 2 := le_antisymm hθ_star_mem.2 (not_lt.mp hge)
    subst heq; linarith
  have hθ_star_ioo : θ_star ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hθ_star_pos, hθ_star_lt⟩
  have hN_anti : StrictAntiOn speedDerivNumer (Set.Icc θ_star (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ_star (Real.pi / 2)) ?_ fun t ht ↦ ?_
    · intro t ht
      exact (hasDerivAt_speedDerivNumer
        ⟨lt_of_lt_of_le hθ_star_pos ht.1,
          lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos])⟩).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_speedDerivNumer
        ⟨lt_trans hθ_star_pos ht.1, lt_trans ht.2 (by linarith [Real.pi_pos])⟩).deriv]
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi (lt_trans hθ_star_pos ht.1)
          (lt_trans ht.2 (by linarith [Real.pi_pos]))
      have hg_neg : g t < 0 := hg_star ▸ hg_anti hθ_star_ioo
        ⟨lt_trans hθ_star_pos ht.1, ht.2⟩ ht.1
      exact mul_neg_of_pos_of_neg hsin_pos hg_neg
  have hN_star_pos : 0 < speedDerivNumer θ_star := by
    rw [← speedDerivNumer_pi_div_two]
    exact hN_anti ⟨le_rfl, hθ_star_lt.le⟩ ⟨hθ_star_lt.le, le_rfl⟩ hθ_star_lt
  by_cases hge_star : θ_star ≤ θ
  · rcases eq_or_lt_of_le hge_star with rfl | hgt_star
    · exact hN_star_pos
    · rw [← speedDerivNumer_pi_div_two]
      exact hN_anti ⟨hgt_star.le, hθ.2.le⟩ ⟨hθ_star_lt.le, le_rfl⟩ hθ.2
  · have hlt_star : θ < θ_star := not_le.mp hge_star
    let N₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else speedDerivNumer t
    have hN₀_cont : ContinuousOn N₀ (Set.Icc 0 θ) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hlim : Tendsto N₀ (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_speedDerivNumer_zero.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          simp [N₀, hs.ne']
        rw [ContinuousWithinAt, show N₀ 0 = 0 by simp [N₀],
          nhdsWithin_Icc_eq_nhdsGE hθ.1, ← Set.insert_Ioi, nhdsWithin_insert]
        exact tendsto_sup.mpr ⟨by simpa [N₀] using tendsto_pure_nhds N₀ 0, hlim⟩
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have ht_mem : t ∈ Set.Ioo 0 Real.pi :=
          ⟨ht_pos, lt_of_le_of_lt (ht.2.trans hθ.2.le) (by linarith [Real.pi_pos])⟩
        have hev : N₀ =ᶠ[𝓝 t] speedDerivNumer := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
          simp [N₀, hs.1.ne']
        exact ((hasDerivAt_speedDerivNumer ht_mem).continuousAt.congr
          hev.symm).continuousWithinAt
    have hN₀_mono : StrictMonoOn N₀ (Set.Icc 0 θ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) hN₀_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Ioo 0 Real.pi :=
        ⟨ht.1, lt_trans (ht.2.trans hθ.2) (by linarith [Real.pi_pos])⟩
      have hev : N₀ =ᶠ[𝓝 t] speedDerivNumer := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
        simp [N₀, hs.1.ne']
      rw [hev.deriv_eq, (hasDerivAt_speedDerivNumer ht_mem).deriv]
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_mem.1 ht_mem.2
      have hg_t_pos : 0 < g t := hg_star ▸ hg_anti
        ⟨ht.1, lt_trans (lt_trans ht.2 hlt_star) hθ_star_ioo.2⟩ hθ_star_ioo
        (lt_trans ht.2 hlt_star)
      exact mul_pos hsin_pos hg_t_pos
    have hlt := hN₀_mono ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1
    simpa [N₀, hθ.1.ne'] using hlt

/-- `basicAzimuthalSpeed` is strictly increasing on the northern half-meridian `[0, π / 2]`. -/
theorem strictMonoOn_basicAzimuthalSpeed_Icc_zero_pi_div_two :
    StrictMonoOn basicAzimuthalSpeed (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuousOn_basicAzimuthalSpeed.mono
      (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hθ_pi : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, lt_trans hθ.2 (by linarith [Real.pi_pos])⟩
  rw [(hasDerivAt_basicAzimuthalSpeed_of_mem_Ioo hθ_pi).deriv]
  exact div_pos (speedDerivNumer_pos_of_mem_Ioo hθ)
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2))

/-- `basicAzimuthalSpeed` is strictly decreasing on the southern half-meridian `[π / 2, π]`. -/
theorem strictAntiOn_basicAzimuthalSpeed_Icc_pi_div_two_pi :
    StrictAntiOn basicAzimuthalSpeed (Set.Icc (Real.pi / 2) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 : Real.pi - θ₂ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  have h2 : Real.pi - θ₁ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
  rw [← basicAzimuthalSpeed_pi_sub θ₁, ← basicAzimuthalSpeed_pi_sub θ₂]
  exact strictMonoOn_basicAzimuthalSpeed_Icc_zero_pi_div_two h1 h2 (by linarith)

/-- Global unimodality on `[0, π]`: `basicAzimuthalSpeed` attains its unique strict global maximum
`log 2` at the equator `θ = π / 2`. -/
theorem basicAzimuthalSpeed_lt_log_two_of_ne_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hne : θ ≠ Real.pi / 2) :
    basicAzimuthalSpeed θ < basicAzimuthalSpeed (Real.pi / 2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_basicAzimuthalSpeed_Icc_zero_pi_div_two
      ⟨hθ.1, hlt.le⟩ ⟨by positivity, le_rfl⟩ hlt
  · exact strictAntiOn_basicAzimuthalSpeed_Icc_pi_div_two_pi
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hgt.le, hθ.2⟩ hgt

end Papers.arxiv_2505_03430
