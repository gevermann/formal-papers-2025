module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew D Irving, Ebrahim L Patel, "A
   Kinematic and Geometric Analysis of Trochoidal Waves", arXiv:2512.05353 (v1),
   https://arxiv.org/abs/2512.05353v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_05353.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frenet–Serret Acceleration Decomposition and Trochoidal Curvature (Section 4)

This module formalizes the intrinsic tangential/normal acceleration calculus and curvature analysis
of Gerstner surface orbits and trochoidal wave profiles from Section 4 of Irving and Patel
(`arXiv:2512.05353v1`), proved under standard Lean axioms on real inner product spaces and
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `hasDerivAt_norm_deriv`, `deriv_norm_deriv`, `accel_tangential_normal_decomp`,
  `accel_tangential_normal_decomp_principalNormal`, `inner_curveTangent_deriv_curveTangent`,
  `frenetCurvature_eq_norm_deriv_curveTangent_div`, `norm_deriv_curveTangent_sq_eq`,
  `frenetCurvature_sq_eq`: general Frenet–Serret tangential/normal acceleration decomposition and
  speed-acceleration curvature formulas.
- `particleAccel`, `norm_particleAccel`, `hasDerivAt_particleVelocity`, `deriv_particleVelocity`,
  `hasDerivAt_relVelocity`, `deriv_relVelocity`, `deriv_relVelocity_eq_deriv_particleVelocity`,
  `deriv_deriv_gerstnerSurfacePos`, `deriv_deriv_trochoidFromOrbit`,
  `deriv_deriv_trochoidCurve`: particle acceleration vector and second-derivative identities.
- `deriv_norm_deriv_gerstnerSurfacePos`, `norm_deriv_curveTangent_gerstnerSurfacePos`,
  `frenetCurvature_gerstnerSurfacePos`, `frenetCurvature_gerstnerSurfacePos_of_pos`: constant
  curvature $1 / |r|$ of the fixed-frame circular orbit.
- `inner_particleAccel_relVelocity`, `deriv_norm_deriv_trochoidFromOrbit`,
  `frenetCurvature_sq_trochoidFromOrbit`, `frenetCurvature_trochoidFromOrbit_at_cos_zero`,
  `frenetCurvature_trochoidFromOrbit_peak`, `frenetCurvature_trochoidFromOrbit_trough`,
  `trochoid_peak_curvature_gt_trough_curvature`, `frenetCurvature_sq_trochoidCurve`:
  trochoidal curvature formulas and proof that wave peaks are strictly sharper than troughs.
- `accel_components_fixed_vs_wave`, `accel_components_at_pi_div_four`: comparison of horizontal,
  vertical, tangential, and normal acceleration components between the fixed-frame circular orbit
  and the wave-frame trochoid (including specialization at $\theta = 2\pi / 8$).
- `peak_trough_curvature_ratio_eq`, `tendsto_peak_trough_curvature_ratio`: exact peak-to-trough
  curvature ratio $((1 + r G) / (1 - r G))^2$ and its small-steepness sine-wave limit $1$.

## Source correspondence

- `\label{Sderiv}` (`Gerstnerarx.tex:5009-5061`): `particleAccel`, `hasDerivAt_particleVelocity`,
  `hasDerivAt_relVelocity`, `deriv_relVelocity_eq_deriv_particleVelocity`.
- `\label{accelformula}`, `\label{accelannotate}` (`Gerstnerarx.tex:5268-5339, 13452-13486`):
  `accel_tangential_normal_decomp`, `accel_tangential_normal_decomp_principalNormal`.
- `\label{perp}` (`Gerstnerarx.tex:6125-6144`): `inner_curveTangent_deriv_curveTangent`.
- `\label{curvature}` (`Gerstnerarx.tex:6329-6407`): `norm_deriv_curveTangent_sq_eq`,
  `frenetCurvature_eq_norm_deriv_curveTangent_div`, `frenetCurvature_sq_eq`.
- Circular orbit curvature (`Gerstnerarx.tex:6636-6644`): `deriv_norm_deriv_gerstnerSurfacePos`,
  `norm_deriv_curveTangent_gerstnerSurfacePos`, `frenetCurvature_gerstnerSurfacePos`.
- `\label{kappa}` and peak/trough sharpness (`Gerstnerarx.tex:6667-6820, 7515-7529`):
  `inner_particleAccel_relVelocity`, `deriv_norm_deriv_trochoidFromOrbit`,
  `frenetCurvature_sq_trochoidFromOrbit`, `frenetCurvature_trochoidFromOrbit_at_cos_zero`,
  `frenetCurvature_trochoidFromOrbit_peak`, `frenetCurvature_trochoidFromOrbit_trough`,
  `trochoid_peak_curvature_gt_trough_curvature`.
- Figure 6 (`\label{accelcomp}`, `Gerstnerarx.tex:6823-6868`): `accel_components_fixed_vs_wave`,
  `accel_components_at_pi_div_four`.
- Small-steepness sine-wave limit (`Gerstnerarx.tex:7537-7552`): `peak_trough_curvature_ratio_eq`,
  `tendsto_peak_trough_curvature_ratio`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_05353

open Real InnerProductGeometry
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) (!₂[f', g']) t := by
  have heq : (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        g s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  exact ((hf.smul_const _).add (hg.smul_const _)).congr_deriv (by
    ext i
    fin_cases i <;> simp)

private lemma inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma cos_eq_zero_of_sin_sq_eq_one {θ : ℝ} (h : Real.sin θ ^ 2 = 1) :
    Real.cos θ = 0 := by
  have hsq : Real.cos θ ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq θ]
  exact sq_eq_zero_iff.mp hsq

private lemma one_div_sub_ne_zero {r G : ℝ} (hG : G ≠ 0) (hrG : r * G ≠ 1) : 1 / G - r ≠ 0 := by
  intro h
  apply hrG
  have hr_eq : r = 1 / G := by linarith
  rw [hr_eq]
  field_simp [hG]

private lemma deriv_gerstnerSurfacePos_ne_zero {r G ω b t : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    deriv (gerstnerSurfacePos r G ω b) t ≠ 0 := by
  rw [deriv_gerstnerSurfacePos, ← norm_ne_zero_iff, norm_particleVelocity]
  exact abs_ne_zero.mpr (mul_ne_zero hr hω)

/-! ### General Frenet–Serret and Intrinsic Acceleration Calculus -/

section IntrinsicAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time derivative of the speed $\|\gamma'(t)\|$ of a $C^2$ regular curve equals the inner
product $\langle \gamma''(t), T_\gamma(t)\rangle$. -/
theorem hasDerivAt_norm_deriv {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖deriv γ s‖) ⟪deriv (deriv γ) t, curveTangent γ t⟫_ℝ t := by
  have hd' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsqrt := hd'.norm_sq.sqrt (pow_ne_zero 2 hn0)
  have heq : (fun s ↦ √(‖deriv γ s‖ ^ 2)) = fun s ↦ ‖deriv γ s‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [curveTangent_def, real_inner_smul_right, real_inner_comm, inv_mul_eq_div]

/-- `deriv` form of `hasDerivAt_norm_deriv`. -/
theorem deriv_norm_deriv {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (fun s ↦ ‖deriv γ s‖) t = ⟪deriv (deriv γ) t, curveTangent γ t⟫_ℝ :=
  (hasDerivAt_norm_deriv hγ hreg).deriv

/-- Tangential–normal acceleration decomposition:
$\gamma''(t) = \frac{\mathrm{d}\|\gamma'\|}{\mathrm{d}t}(t)\, T_\gamma(t) +
\|\gamma'(t)\|\, T'_\gamma(t)$. -/
theorem accel_tangential_normal_decomp {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (deriv γ) t =
      deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t +
        ‖deriv γ t‖ • deriv (curveTangent γ) t := by
  have hd' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hnorm : HasDerivAt (fun s ↦ ‖deriv γ s‖) (deriv (fun s ↦ ‖deriv γ s‖) t) t :=
    (hasDerivAt_norm_deriv hγ hreg).differentiableAt.hasDerivAt
  have hT : HasDerivAt (curveTangent γ) (deriv (curveTangent γ) t) t :=
    (hasDerivAt_curveTangent_eq_curveNormalAccel hγ hreg).differentiableAt.hasDerivAt
  have hprod : (fun s ↦ ‖deriv γ s‖ • curveTangent γ s) = deriv γ := by
    refine funext fun s ↦ ?_
    rw [curveTangent_def]
    by_cases hs : deriv γ s = 0
    · simp [hs]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul]
  have hsmul := hnorm.smul hT
  change HasDerivAt (fun s ↦ ‖deriv γ s‖ • curveTangent γ s) _ t at hsmul
  rw [hprod] at hsmul
  exact hd'.unique (hsmul.congr_deriv (add_comm _ _))

/-- Principal-normal form of the tangential–normal acceleration decomposition:
$\gamma''(t) = \frac{\mathrm{d}\|\gamma'\|}{\mathrm{d}t}(t)\, T_\gamma(t) +
(\|\gamma'(t)\|^2 \kappa_\gamma(t))\, N_\gamma(t)$. -/
theorem accel_tangential_normal_decomp_principalNormal {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (deriv γ) t =
      deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t +
        (‖deriv γ t‖ ^ 2 * frenetCurvature γ t) • principalNormal γ t := by
  rw [accel_tangential_normal_decomp hγ hreg, deriv_curveTangent hγ hreg, smul_smul]
  ring_nf

/-- Orthogonality of the unit tangent and its time derivative:
$\langle T_\gamma(t), T'_\gamma(t)\rangle = 0$. -/
theorem inner_curveTangent_deriv_curveTangent {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    ⟪curveTangent γ t, deriv (curveTangent γ) t⟫_ℝ = 0 := by
  rw [deriv_curveTangent hγ hreg, real_inner_smul_right, inner_curveTangent_principalNormal,
    mul_zero]

/-- Curvature in terms of the rate of turning of the unit tangent:
$\kappa_\gamma(t) = \|T'_\gamma(t)\| / \|\gamma'(t)\|$. -/
theorem frenetCurvature_eq_norm_deriv_curveTangent_div {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    frenetCurvature γ t = ‖deriv (curveTangent γ) t‖ / ‖deriv γ t‖ := by
  rw [deriv_curveTangent_eq_curveNormalAccel hγ hreg, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, frenetCurvature_def]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp [hn0]

/-- Pythagorean relation for the turning rate of the unit tangent:
$\|T'_\gamma(t)\|^2 = \|\gamma'(t)\|^{-2} (\|\gamma''(t)\|^2 - (\|\gamma'\|'(t))^2)$. -/
theorem norm_deriv_curveTangent_sq_eq {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    ‖deriv (curveTangent γ) t‖ ^ 2 =
      (1 / ‖deriv γ t‖) ^ 2 *
        (‖deriv (deriv γ) t‖ ^ 2 - deriv (fun s ↦ ‖deriv γ s‖) t ^ 2) := by
  have hperp : ⟪deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t,
      ‖deriv γ t‖ • deriv (curveTangent γ) t⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_curveTangent_deriv_curveTangent hγ hreg, mul_zero, mul_zero]
  have hpyth : ‖deriv (deriv γ) t‖ ^ 2 =
      deriv (fun s ↦ ‖deriv γ s‖) t ^ 2 +
        ‖deriv γ t‖ ^ 2 * ‖deriv (curveTangent γ) t‖ ^ 2 := by
    conv_lhs => rw [accel_tangential_normal_decomp hγ hreg]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_curveTangent hreg, mul_one,
      mul_pow, sq_abs, sq_abs]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp [hn0]
  linarith

/-- Squared Frenet curvature formula in terms of acceleration and speed derivative:
$\kappa_\gamma(t)^2 = \|\gamma'(t)\|^{-4} (\|\gamma''(t)\|^2 - (\|\gamma'\|'(t))^2)$. -/
theorem frenetCurvature_sq_eq {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    frenetCurvature γ t ^ 2 =
      (1 / ‖deriv γ t‖ ^ 4) *
        (‖deriv (deriv γ) t‖ ^ 2 - deriv (fun s ↦ ‖deriv γ s‖) t ^ 2) := by
  rw [frenetCurvature_eq_norm_deriv_curveTangent_div hγ hreg, div_pow,
    norm_deriv_curveTangent_sq_eq hγ hreg]
  ring

end IntrinsicAcceleration

/-! ### Particle Acceleration and Second Derivatives -/

/-- Instantaneous centripetal acceleration vector
$\mathbf{a}(t) = (-r \omega^2 \cos \theta, -r \omega^2 \sin \theta)$ of a surface Gerstner
particle. -/
noncomputable def particleAccel (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-r * ω ^ 2 * Real.cos (gerstnerPhase ω G b t),
    -r * ω ^ 2 * Real.sin (gerstnerPhase ω G b t)]

/-- Definitional expansion of `particleAccel`. -/
theorem particleAccel_def (r G ω b t : ℝ) :
    particleAccel r G ω b t =
      !₂[-r * ω ^ 2 * Real.cos (gerstnerPhase ω G b t),
        -r * ω ^ 2 * Real.sin (gerstnerPhase ω G b t)] := by rfl

/-- Horizontal component of `particleAccel`. -/
@[simp, grind =]
theorem particleAccel_apply_zero (r G ω b t : ℝ) :
    particleAccel r G ω b t 0 = -r * ω ^ 2 * Real.cos (ω * t + G * b) := by
  simp [particleAccel_def, gerstnerPhase_apply]

/-- Vertical component of `particleAccel`. -/
@[simp, grind =]
theorem particleAccel_apply_one (r G ω b t : ℝ) :
    particleAccel r G ω b t 1 = -r * ω ^ 2 * Real.sin (ω * t + G * b) := by
  simp [particleAccel_def, gerstnerPhase_apply]

/-- Constant magnitude of the particle acceleration: `‖particleAccel r G ω b t‖ = |r| * ω ^ 2`. -/
theorem norm_particleAccel (r G ω b t : ℝ) :
    ‖particleAccel r G ω b t‖ = |r| * ω ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [particleAccel_apply_zero, particleAccel_apply_one, Real.norm_eq_abs, sq_abs]
  conv_rhs => rw [mul_pow, sq_abs]
  have hsc := Real.cos_sq_add_sin_sq (ω * t + G * b)
  linear_combination r ^ 2 * ω ^ 4 * hsc

/-- Time derivative of `particleVelocity` equals `particleAccel`. -/
theorem hasDerivAt_particleVelocity (r G ω b t : ℝ) :
    HasDerivAt (particleVelocity r G ω b) (particleAccel r G ω b t) t := by
  have heq : particleVelocity r G ω b =
      fun s ↦ !₂[-r * ω * Real.sin (ω * s + G * b), r * ω * Real.cos (ω * s + G * b)] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hθ : HasDerivAt (fun s ↦ ω * s + G * b) ω t := by
    have h := hasDerivAt_gerstnerPhase ω G b t
    have hp : gerstnerPhase ω G b = fun s ↦ ω * s + G * b :=
      funext (gerstnerPhase_apply ω G b)
    rwa [hp] at h
  have hx : HasDerivAt (fun s ↦ -r * ω * Real.sin (ω * s + G * b))
      (-r * ω ^ 2 * Real.cos (ω * t + G * b)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + G * b)).comp t hθ).const_mul (-r * ω)
    exact hs.congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ r * ω * Real.cos (ω * s + G * b))
      (-r * ω ^ 2 * Real.sin (ω * t + G * b)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + G * b)).comp t hθ).const_mul (r * ω)
    exact hc.congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by ext i; fin_cases i <;> simp)

/-- `deriv` form of `hasDerivAt_particleVelocity`. -/
theorem deriv_particleVelocity (r G ω b t : ℝ) :
    deriv (particleVelocity r G ω b) t = particleAccel r G ω b t :=
  (hasDerivAt_particleVelocity r G ω b t).deriv

/-- Time derivative of the relative velocity `relVelocity` equals `particleAccel`. -/
theorem hasDerivAt_relVelocity (r G ω b t : ℝ) :
    HasDerivAt (relVelocity r G ω b) (particleAccel r G ω b t) t := by
  have heq : relVelocity r G ω b =
      fun s ↦ particleVelocity r G ω b s - wavePhaseVelocity G ω :=
    funext (relVelocity_def r G ω b)
  rw [heq]
  simpa using (hasDerivAt_particleVelocity r G ω b t).sub_const (wavePhaseVelocity G ω)

/-- `deriv` form of `hasDerivAt_relVelocity`. -/
theorem deriv_relVelocity (r G ω b t : ℝ) :
    deriv (relVelocity r G ω b) t = particleAccel r G ω b t :=
  (hasDerivAt_relVelocity r G ω b t).deriv

/-- Equality of wave-frame and fixed-frame accelerations: `dR/dt = dD/dt`. -/
theorem deriv_relVelocity_eq_deriv_particleVelocity (r G ω b t : ℝ) :
    deriv (relVelocity r G ω b) t = deriv (particleVelocity r G ω b) t := by
  rw [deriv_relVelocity, deriv_particleVelocity]

/-- Second derivative of the fixed-frame circular surface orbit `gerstnerSurfacePos`. -/
theorem deriv_deriv_gerstnerSurfacePos (r G ω b t : ℝ) :
    deriv (deriv (gerstnerSurfacePos r G ω b)) t = particleAccel r G ω b t := by
  have h1 : deriv (gerstnerSurfacePos r G ω b) = particleVelocity r G ω b :=
    funext (deriv_gerstnerSurfacePos r G ω b)
  rw [h1, deriv_particleVelocity]

/-- Second derivative of the wave-frame trochoid `trochoidFromOrbit`. -/
theorem deriv_deriv_trochoidFromOrbit (r G ω b t : ℝ) :
    deriv (deriv (trochoidFromOrbit r G ω b)) t = particleAccel r G ω b t := by
  have h1 : deriv (trochoidFromOrbit r G ω b) = relVelocity r G ω b :=
    funext (deriv_trochoidFromOrbit r G ω b)
  rw [h1, deriv_relVelocity]

/-- Second derivative of the peak-centered trochoid `trochoidCurve`. -/
theorem deriv_deriv_trochoidCurve (r G ω b t : ℝ) :
    deriv (deriv (trochoidCurve r G ω b)) t =
      !₂[r * ω ^ 2 * Real.sin (ω * t), -r * ω ^ 2 * Real.cos (ω * t)] := by
  have h1 : deriv (trochoidCurve r G ω b) =
      fun s ↦ !₂[ω * (1 / G - r * Real.cos (ω * s)), -r * ω * Real.sin (ω * s)] :=
    funext (deriv_trochoidCurve r G ω b)
  rw [h1]
  have hωt : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hx : HasDerivAt (fun s ↦ ω * (1 / G - r * Real.cos (ω * s)))
      (r * ω ^ 2 * Real.sin (ω * t)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul (-r)
    have hsub := ((hasDerivAt_const t (1 / G)).add hc).const_mul ω
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp; ring
    · ring
  have hz : HasDerivAt (fun s ↦ -r * ω * Real.sin (ω * s))
      (-r * ω ^ 2 * Real.cos (ω * t)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul (-r * ω)
    exact hs.congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).deriv

/-! ### Circular Orbit Constant Curvature -/

/-- The fixed-frame circular orbit `gerstnerSurfacePos` has constant speed, so its speed
derivative vanishes identically. -/
theorem deriv_norm_deriv_gerstnerSurfacePos (r G ω b t : ℝ) :
    deriv (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) t = 0 := by
  have hconst : (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) = fun _ ↦ |r * ω| := by
    ext s
    rw [deriv_gerstnerSurfacePos, norm_particleVelocity]
  rw [hconst]
  exact deriv_const t |r * ω|

/-- Turning rate of the unit tangent along the fixed-frame circular orbit:
`‖deriv (curveTangent (gerstnerSurfacePos r G ω b)) t‖ = |ω|`. -/
theorem norm_deriv_curveTangent_gerstnerSurfacePos {r G ω b t : ℝ}
    (hr : r ≠ 0) (hω : ω ≠ 0) :
    ‖deriv (curveTangent (gerstnerSurfacePos r G ω b)) t‖ = |ω| := by
  have hγ : ContDiffAt ℝ 2 (gerstnerSurfacePos r G ω b) t :=
    (contDiff_gerstnerSurfacePos r G ω b).contDiffAt.of_le (by norm_num)
  have hreg := deriv_gerstnerSurfacePos_ne_zero (r := r) (G := G) (b := b) (t := t) hr hω
  have hsq := norm_deriv_curveTangent_sq_eq hγ hreg
  rw [deriv_norm_deriv_gerstnerSurfacePos, deriv_gerstnerSurfacePos, deriv_deriv_gerstnerSurfacePos,
    norm_particleVelocity, norm_particleAccel] at hsq
  have habs_sq : ‖deriv (curveTangent (gerstnerSurfacePos r G ω b)) t‖ ^ 2 = |ω| ^ 2 := by
    rw [hsq, abs_mul, div_pow, one_pow, mul_pow, mul_pow]
    simp only [sq_abs]
    field_simp [hr, hω]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp habs_sq

/-- Constant Frenet curvature $1 / |r|$ of the fixed-frame circular orbit `gerstnerSurfacePos`. -/
theorem frenetCurvature_gerstnerSurfacePos {r G ω b t : ℝ}
    (hr : r ≠ 0) (hω : ω ≠ 0) :
    frenetCurvature (gerstnerSurfacePos r G ω b) t = 1 / |r| := by
  have hγ : ContDiffAt ℝ 2 (gerstnerSurfacePos r G ω b) t :=
    (contDiff_gerstnerSurfacePos r G ω b).contDiffAt.of_le (by norm_num)
  have hreg := deriv_gerstnerSurfacePos_ne_zero (r := r) (G := G) (b := b) (t := t) hr hω
  rw [frenetCurvature_eq_norm_deriv_curveTangent_div hγ hreg,
    norm_deriv_curveTangent_gerstnerSurfacePos hr hω,
    deriv_gerstnerSurfacePos, norm_particleVelocity, abs_mul]
  have hω0 : |ω| ≠ 0 := abs_ne_zero.mpr hω
  field_simp [hω0]

/-- Constant Frenet curvature $1 / r$ of `gerstnerSurfacePos` when `0 < r` and `ω ≠ 0`. -/
theorem frenetCurvature_gerstnerSurfacePos_of_pos {r G ω b t : ℝ}
    (hr : 0 < r) (hω : ω ≠ 0) :
    frenetCurvature (gerstnerSurfacePos r G ω b) t = 1 / r := by
  rw [frenetCurvature_gerstnerSurfacePos hr.ne' hω, abs_of_pos hr]

/-! ### Trochoidal Curvature and Peak–Trough Comparison -/

/-- Inner product of `particleAccel` and `relVelocity`:
$\langle \mathbf{a}, \mathbf{R}\rangle = -r \omega^3 \cos(\omega t + G b) / G$. -/
theorem inner_particleAccel_relVelocity (r G ω b t : ℝ) :
    ⟪particleAccel r G ω b t, relVelocity r G ω b t⟫_ℝ =
      -r * ω ^ 3 * Real.cos (ω * t + G * b) / G := by
  rw [inner_vec2]
  simp only [particleAccel_apply_zero, particleAccel_apply_one,
    relVelocity_apply_zero, relVelocity_apply_one]
  ring

/-- Time derivative of the wave-frame speed `‖deriv (trochoidFromOrbit r G ω b) s‖` at a regular
point: `-(r * ω ^ 3 * cos(ω * t + G * b)) / (G * ‖relVelocity r G ω b t‖)`. -/
theorem deriv_norm_deriv_trochoidFromOrbit {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : relVelocity r G ω b t ≠ 0) :
    deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t =
      -(r * ω ^ 3 * Real.cos (ω * t + G * b)) / (G * ‖relVelocity r G ω b t‖) := by
  have hγ : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hreg' : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by
    rwa [deriv_trochoidFromOrbit]
  rw [deriv_norm_deriv hγ hreg', deriv_deriv_trochoidFromOrbit, curveTangent_def,
    deriv_trochoidFromOrbit, real_inner_smul_right, inner_particleAccel_relVelocity]
  have hn0 : ‖relVelocity r G ω b t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp [hG, hn0]

/-- General trochoidal squared-curvature formula:
$\kappa^2 = \frac{\omega^4}{\|\mathbf{R}\|^4}
\left(r^2 - \frac{r^2 \omega^2 \cos^2 \theta}{G^2 \|\mathbf{R}\|^2}\right)$. -/
theorem frenetCurvature_sq_trochoidFromOrbit {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : relVelocity r G ω b t ≠ 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t ^ 2 =
      (ω ^ 4 / ‖relVelocity r G ω b t‖ ^ 4) *
        (r ^ 2 - (r ^ 2 * ω ^ 2 * Real.cos (ω * t + G * b) ^ 2) /
          (G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2)) := by
  have hγ : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hreg' : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by
    rwa [deriv_trochoidFromOrbit]
  rw [frenetCurvature_sq_eq hγ hreg', deriv_trochoidFromOrbit, deriv_deriv_trochoidFromOrbit,
    deriv_norm_deriv_trochoidFromOrbit hG hreg, norm_particleAccel]
  have hn0 : ‖relVelocity r G ω b t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [mul_pow, sq_abs]
  field_simp [hG, hn0]

/-- At peaks and troughs (`cos (ω * t + G * b) = 0`), the trochoidal curvature simplifies to
`|r| * ω ^ 2 / ‖relVelocity r G ω b t‖ ^ 2`. -/
theorem frenetCurvature_trochoidFromOrbit_at_cos_zero {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : relVelocity r G ω b t ≠ 0)
    (hcos : Real.cos (ω * t + G * b) = 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t =
      |r| * ω ^ 2 / ‖relVelocity r G ω b t‖ ^ 2 := by
  have hsq : frenetCurvature (trochoidFromOrbit r G ω b) t ^ 2 =
      (|r| * ω ^ 2 / ‖relVelocity r G ω b t‖ ^ 2) ^ 2 := by
    rw [frenetCurvature_sq_trochoidFromOrbit hG hreg, hcos]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      sub_zero]
    rw [div_pow, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (frenetCurvature_nonneg _ _) (by positivity)).mp hsq

/-- Curvature at a trochoidal wave peak (`sin θ = 1`, `cos θ = 0`, `r * G ≠ 1`):
$\kappa = r / |1 / G - r|^2$. -/
theorem frenetCurvature_trochoidFromOrbit_peak {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hrG : r * G ≠ 1)
    (hsin : Real.sin (ω * t + G * b) = 1) (hcos : Real.cos (ω * t + G * b) = 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t = r / |1 / G - r| ^ 2 := by
  have hx0 : 1 / G - r ≠ 0 := one_div_sub_ne_zero hG.ne' hrG
  have hreg : relVelocity r G ω b t ≠ 0 := by
    intro h0
    have hz : relVelocity r G ω b t 0 = 0 := by simp [h0]
    rw [relVelocity_apply_zero, hsin, mul_one] at hz
    exact mul_ne_zero hω hx0 hz
  have hnorm_sq : ‖relVelocity r G ω b t‖ ^ 2 = ω ^ 2 * |1 / G - r| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [relVelocity_apply_zero, relVelocity_apply_one, hsin, hcos, mul_one, mul_zero,
      Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    ring
  rw [frenetCurvature_trochoidFromOrbit_at_cos_zero hG.ne' hreg hcos, hnorm_sq, abs_of_pos hr]
  have habs0 : |1 / G - r| ≠ 0 := abs_ne_zero.mpr hx0
  field_simp [hω, habs0]

/-- Curvature at a trochoidal wave trough (`sin θ = -1`, `cos θ = 0`):
$\kappa = r / |1 / G + r|^2$. -/
theorem frenetCurvature_trochoidFromOrbit_trough {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hsin : Real.sin (ω * t + G * b) = -1) (hcos : Real.cos (ω * t + G * b) = 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t = r / |1 / G + r| ^ 2 := by
  have hx0 : 1 / G + r ≠ 0 := by positivity
  have hreg : relVelocity r G ω b t ≠ 0 := by
    intro h0
    have hz : relVelocity r G ω b t 0 = 0 := by simp [h0]
    rw [relVelocity_apply_zero, hsin, mul_neg_one, sub_neg_eq_add] at hz
    exact mul_ne_zero hω hx0 hz
  have hnorm_sq : ‖relVelocity r G ω b t‖ ^ 2 = ω ^ 2 * |1 / G + r| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [relVelocity_apply_zero, relVelocity_apply_one, hsin, hcos, mul_neg_one,
      sub_neg_eq_add, mul_zero, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [frenetCurvature_trochoidFromOrbit_at_cos_zero hG.ne' hreg hcos, hnorm_sq, abs_of_pos hr]
  have habs0 : |1 / G + r| ≠ 0 := abs_ne_zero.mpr hx0
  field_simp [hω, habs0]

/-- Trochoidal wave peaks are strictly sharper (larger Frenet curvature) than troughs whenever
`0 < r`, `0 < G`, `ω ≠ 0`, and `r * G ≠ 1` (`Gerstnerarx.tex:6788-6820, 7515-7529`). -/
theorem trochoid_peak_curvature_gt_trough_curvature {r G ω b t_peak t_trough : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hrG : r * G ≠ 1)
    (hpeak : Real.sin (ω * t_peak + G * b) = 1)
    (htrough : Real.sin (ω * t_trough + G * b) = -1) :
    frenetCurvature (trochoidFromOrbit r G ω b) t_trough <
      frenetCurvature (trochoidFromOrbit r G ω b) t_peak := by
  have hcos_peak : Real.cos (ω * t_peak + G * b) = 0 :=
    cos_eq_zero_of_sin_sq_eq_one (by rw [hpeak, one_pow])
  have hcos_trough : Real.cos (ω * t_trough + G * b) = 0 :=
    cos_eq_zero_of_sin_sq_eq_one (by rw [htrough]; norm_num)
  rw [frenetCurvature_trochoidFromOrbit_peak hr hG hω hrG hpeak hcos_peak,
    frenetCurvature_trochoidFromOrbit_trough hr hG hω htrough hcos_trough]
  have hpos_peak : 0 < |1 / G - r| ^ 2 :=
    sq_pos_of_ne_zero (abs_ne_zero.mpr (one_div_sub_ne_zero hG.ne' hrG))
  have hlt_sq : |1 / G - r| ^ 2 < |1 / G + r| ^ 2 := by
    rw [sq_abs, sq_abs]
    have h4 : 0 < 4 * r / G := div_pos (by positivity) hG
    have hdiff : (1 / G + r) ^ 2 - (1 / G - r) ^ 2 = 4 * r / G := by ring
    linarith
  exact div_lt_div_of_pos_left hr hpos_peak hlt_sq

/-! ### Peak-Centered `trochoidCurve` Curvature -/

/-- When `G * b = π / 2`, the Frenet curvature of `trochoidCurve` coincides with that of
`trochoidFromOrbit`. -/
theorem frenetCurvature_trochoidCurve_eq_trochoidFromOrbit {r G ω b : ℝ}
    (hb : G * b = Real.pi / 2) (t : ℝ) :
    frenetCurvature (trochoidCurve r G ω b) t =
      frenetCurvature (trochoidFromOrbit r G ω b) t := by
  have heq : trochoidCurve r G ω b = trochoidFromOrbit r G ω b :=
    funext (trochoidCurve_eq_trochoidFromOrbit hb)
  rw [heq]

/-- Time derivative of the speed `‖deriv (trochoidCurve r G ω b) s‖` at a regular point:
`(r * ω ^ 3 * sin(ω * t)) / (G * ‖deriv (trochoidCurve r G ω b) t‖)`. -/
theorem deriv_norm_deriv_trochoidCurve {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : deriv (trochoidCurve r G ω b) t ≠ 0) :
    deriv (fun s ↦ ‖deriv (trochoidCurve r G ω b) s‖) t =
      (r * ω ^ 3 * Real.sin (ω * t)) / (G * ‖deriv (trochoidCurve r G ω b) t‖) := by
  have hγ : ContDiffAt ℝ 2 (trochoidCurve r G ω b) t :=
    (contDiff_trochoidCurve r G ω b).contDiffAt.of_le (by norm_num)
  rw [deriv_norm_deriv hγ hreg, deriv_deriv_trochoidCurve, curveTangent_def,
    real_inner_smul_right, inner_vec2]
  conv_lhs => rhs; rw [deriv_trochoidCurve]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hn0 : ‖deriv (trochoidCurve r G ω b) t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp [hG, hn0]
  ring

/-- Squared Frenet curvature of the peak-centered trochoid `trochoidCurve`:
$\kappa^2 = \frac{\omega^4}{\|\gamma'(t)\|^4}
\left(r^2 - \frac{r^2 \omega^2 \sin^2(\omega t)}{G^2 \|\gamma'(t)\|^2}\right)$. -/
theorem frenetCurvature_sq_trochoidCurve {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : deriv (trochoidCurve r G ω b) t ≠ 0) :
    frenetCurvature (trochoidCurve r G ω b) t ^ 2 =
      (ω ^ 4 / ‖deriv (trochoidCurve r G ω b) t‖ ^ 4) *
        (r ^ 2 - (r ^ 2 * ω ^ 2 * Real.sin (ω * t) ^ 2) /
          (G ^ 2 * ‖deriv (trochoidCurve r G ω b) t‖ ^ 2)) := by
  have hγ : ContDiffAt ℝ 2 (trochoidCurve r G ω b) t :=
    (contDiff_trochoidCurve r G ω b).contDiffAt.of_le (by norm_num)
  have hnorm_d2 : ‖deriv (deriv (trochoidCurve r G ω b)) t‖ = |r| * ω ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), deriv_deriv_trochoidCurve,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    conv_rhs => rw [mul_pow, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination r ^ 2 * ω ^ 4 * hsc
  rw [frenetCurvature_sq_eq hγ hreg, hnorm_d2, deriv_norm_deriv_trochoidCurve hG hreg]
  have hn0 : ‖deriv (trochoidCurve r G ω b) t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  conv_lhs => rw [mul_pow, sq_abs]
  field_simp [hG, hn0]

/-- Curvature of `trochoidCurve` at peaks and troughs (`sin (ω * t) = 0`):
`|r| * ω ^ 2 / ‖deriv (trochoidCurve r G ω b) t‖ ^ 2`. -/
theorem frenetCurvature_trochoidCurve_at_sin_zero {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : deriv (trochoidCurve r G ω b) t ≠ 0)
    (hsin : Real.sin (ω * t) = 0) :
    frenetCurvature (trochoidCurve r G ω b) t =
      |r| * ω ^ 2 / ‖deriv (trochoidCurve r G ω b) t‖ ^ 2 := by
  have hsq : frenetCurvature (trochoidCurve r G ω b) t ^ 2 =
      (|r| * ω ^ 2 / ‖deriv (trochoidCurve r G ω b) t‖ ^ 2) ^ 2 := by
    rw [frenetCurvature_sq_trochoidCurve hG hreg, hsin]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      sub_zero]
    rw [div_pow, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (frenetCurvature_nonneg _ _) (by positivity)).mp hsq

/-! ### Fixed-Frame vs. Wave-Frame Acceleration Components -/

private lemma accel_eq_tangential_add_curveNormalAccel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (deriv γ) t =
      deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t + curveNormalAccel γ t := by
  rw [accel_tangential_normal_decomp hγ hreg, deriv_curveTangent_eq_curveNormalAccel hγ hreg,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]

private lemma norm_accel_sq_eq_tangential_sq_add_normal_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    ‖deriv (deriv γ) t‖ ^ 2 =
      deriv (fun s ↦ ‖deriv γ s‖) t ^ 2 + ‖curveNormalAccel γ t‖ ^ 2 := by
  have hperp :
      ⟪deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t, curveNormalAccel γ t⟫_ℝ = 0 := by
    rw [curveTangent_def, smul_smul, real_inner_smul_left, inner_deriv_curveNormalAccel, mul_zero]
  conv_lhs => rw [accel_eq_tangential_add_curveNormalAccel hγ hreg]
  rw [norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    norm_curveTangent hreg, mul_one, sq_abs]

/-- Acceleration component comparison between the fixed-frame circular orbit `gerstnerSurfacePos`
and the wave-frame trochoid `trochoidFromOrbit`: at any regular point where
`cos(ω * t + G * b) ≠ 0`, the horizontal and vertical acceleration components agree, whereas the
tangential and normal acceleration vectors differ and the wave-frame normal acceleration has
strictly smaller magnitude than the fixed-frame centripetal acceleration. -/
theorem accel_components_fixed_vs_wave {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hcos : Real.cos (ω * t + G * b) ≠ 0) (hreg : relVelocity r G ω b t ≠ 0) :
    deriv (deriv (gerstnerSurfacePos r G ω b)) t 0 =
        deriv (deriv (trochoidFromOrbit r G ω b)) t 0 ∧
      deriv (deriv (gerstnerSurfacePos r G ω b)) t 1 =
        deriv (deriv (trochoidFromOrbit r G ω b)) t 1 ∧
      deriv (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) t •
          curveTangent (gerstnerSurfacePos r G ω b) t ≠
        deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t •
          curveTangent (trochoidFromOrbit r G ω b) t ∧
      curveNormalAccel (gerstnerSurfacePos r G ω b) t ≠
        curveNormalAccel (trochoidFromOrbit r G ω b) t ∧
      ‖curveNormalAccel (trochoidFromOrbit r G ω b) t‖ <
        ‖curveNormalAccel (gerstnerSurfacePos r G ω b) t‖ := by
  have hγD : ContDiffAt ℝ 2 (gerstnerSurfacePos r G ω b) t :=
    (contDiff_gerstnerSurfacePos r G ω b).contDiffAt.of_le (by norm_num)
  have hregD : deriv (gerstnerSurfacePos r G ω b) t ≠ 0 :=
    deriv_gerstnerSurfacePos_ne_zero hr.ne' hω
  have hγR : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hregR : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by
    rwa [deriv_trochoidFromOrbit]
  have hdtD : deriv (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) t = 0 :=
    deriv_norm_deriv_gerstnerSurfacePos r G ω b t
  have hdtR : deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t ≠ 0 := by
    rw [deriv_norm_deriv_trochoidFromOrbit hG.ne' hreg]
    exact div_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr.ne' (pow_ne_zero 3 hω)) hcos))
      (mul_ne_zero hG.ne' (norm_ne_zero_iff.mpr hreg))
  have htanR : curveTangent (trochoidFromOrbit r G ω b) t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hregR]; exact one_ne_zero)
  have hsqD := norm_accel_sq_eq_tangential_sq_add_normal_sq hγD hregD
  have hsqR := norm_accel_sq_eq_tangential_sq_add_normal_sq hγR hregR
  rw [deriv_deriv_gerstnerSurfacePos, hdtD, zero_pow two_ne_zero, zero_add] at hsqD
  rw [deriv_deriv_trochoidFromOrbit] at hsqR
  have hlt_sq : ‖curveNormalAccel (trochoidFromOrbit r G ω b) t‖ ^ 2 <
      ‖curveNormalAccel (gerstnerSurfacePos r G ω b) t‖ ^ 2 := by
    have hpos : 0 < deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t ^ 2 :=
      sq_pos_of_ne_zero hdtR
    linarith
  have hlt : ‖curveNormalAccel (trochoidFromOrbit r G ω b) t‖ <
      ‖curveNormalAccel (gerstnerSurfacePos r G ω b) t‖ := by
    nlinarith [norm_nonneg (curveNormalAccel (gerstnerSurfacePos r G ω b) t),
      norm_nonneg (curveNormalAccel (trochoidFromOrbit r G ω b) t)]
  refine ⟨?_, ?_, ?_, ?_, hlt⟩
  · rw [deriv_deriv_gerstnerSurfacePos, deriv_deriv_trochoidFromOrbit]
  · rw [deriv_deriv_gerstnerSurfacePos, deriv_deriv_trochoidFromOrbit]
  · rw [hdtD, zero_smul]
    exact Ne.symm (smul_ne_zero hdtR htanR)
  · intro heq
    exact hlt.ne (congrArg norm heq.symm)

/-- Specialization of `accel_components_fixed_vs_wave` to the phase $\theta = 2\pi / 8 = \pi / 4$
(valid for all `0 < r`, `0 < G`, `ω ≠ 0`, including the cycloidal case `r * G = 1`). -/
theorem accel_components_at_pi_div_four {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hθ : ω * t + G * b = 2 * Real.pi / 8) (hreg : relVelocity r G ω b t ≠ 0) :
    deriv (deriv (gerstnerSurfacePos r G ω b)) t 0 =
        deriv (deriv (trochoidFromOrbit r G ω b)) t 0 ∧
      deriv (deriv (gerstnerSurfacePos r G ω b)) t 1 =
        deriv (deriv (trochoidFromOrbit r G ω b)) t 1 ∧
      deriv (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) t •
          curveTangent (gerstnerSurfacePos r G ω b) t ≠
        deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t •
          curveTangent (trochoidFromOrbit r G ω b) t ∧
      curveNormalAccel (gerstnerSurfacePos r G ω b) t ≠
        curveNormalAccel (trochoidFromOrbit r G ω b) t ∧
      ‖curveNormalAccel (trochoidFromOrbit r G ω b) t‖ <
        ‖curveNormalAccel (gerstnerSurfacePos r G ω b) t‖ := by
  have hcos : Real.cos (ω * t + G * b) ≠ 0 := by
    have hangle : 2 * Real.pi / 8 = Real.pi / 4 := by ring
    rw [hθ, hangle, Real.cos_pi_div_four]
    positivity
  exact accel_components_fixed_vs_wave hr hG hω hcos hreg

/-! ### Small-Steepness Sine-Wave Limit -/

/-- Exact ratio of peak curvature to trough curvature of a non-breaking trochoidal wave
(`0 < r`, `0 < G`, `r * G < 1`):
$\kappa_{\mathrm{peak}} / \kappa_{\mathrm{trough}} = ((1 + r G) / (1 - r G))^2$. -/
theorem peak_trough_curvature_ratio_eq {r G ω b t_peak t_trough : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : ω ≠ 0)
    (hpeak : Real.sin (ω * t_peak + G * b) = 1)
    (htrough : Real.sin (ω * t_trough + G * b) = -1) :
    frenetCurvature (trochoidFromOrbit r G ω b) t_peak /
        frenetCurvature (trochoidFromOrbit r G ω b) t_trough =
      ((1 + r * G) / (1 - r * G)) ^ 2 := by
  have hcos_peak : Real.cos (ω * t_peak + G * b) = 0 :=
    cos_eq_zero_of_sin_sq_eq_one (by rw [hpeak, one_pow])
  have hcos_trough : Real.cos (ω * t_trough + G * b) = 0 :=
    cos_eq_zero_of_sin_sq_eq_one (by rw [htrough]; norm_num)
  rw [frenetCurvature_trochoidFromOrbit_peak hr hG hω hrG.ne hpeak hcos_peak,
    frenetCurvature_trochoidFromOrbit_trough hr hG hω htrough hcos_trough,
    sq_abs, sq_abs]
  have hsub1 : 1 - r * G ≠ 0 := by linarith
  have hsub2 : 1 / G - r ≠ 0 := one_div_sub_ne_zero hG.ne' hrG.ne
  have hadd : 1 / G + r ≠ 0 := by positivity
  field_simp [hr.ne', hG.ne', hsub1, hsub2, hadd]

/-- As the wave steepness $x = r G \to 0$, the peak-to-trough curvature ratio
$((1 + x) / (1 - x))^2$ tends to $1$, reflecting that small-steepness trochoidal waves
become symmetric like sine waves. -/
theorem tendsto_peak_trough_curvature_ratio :
    Filter.Tendsto (fun x : ℝ ↦ ((1 + x) / (1 - x)) ^ 2) (nhds 0) (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + x) (nhds 0) (nhds (1 + 0)) :=
    tendsto_const_nhds.add Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x : ℝ ↦ 1 - x) (nhds 0) (nhds (1 - 0)) :=
    tendsto_const_nhds.sub Filter.tendsto_id
  have hq : Filter.Tendsto (fun x : ℝ ↦ ((1 + x) / (1 - x)) ^ 2)
      (nhds 0) (nhds (((1 + 0) / (1 - 0)) ^ 2)) :=
    (h1.div h2 (by norm_num)).pow 2
  simpa using hq

end Papers.arxiv_2512_05353
