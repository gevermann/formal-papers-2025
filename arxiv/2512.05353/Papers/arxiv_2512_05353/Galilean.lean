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
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_05353.Basic
public import Papers.arxiv_2512_05353.Concavity
public import Papers.arxiv_2512_05353.Crossings
public import Papers.arxiv_2512_05353.Curvature
public import Papers.arxiv_2512_05353.Cycloids

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Galilean Transformations, Acceleration Compensation, and Wave Summary (Section 9, Table 2)

This module formalizes Section 9 (`Gerstnerarx.tex:14425-16846`) and Table 2 (`\label{table:props}`,
`Gerstnerarx.tex:13937-13985`) of Irving and Patel (`arXiv:2512.05353v1`) under standard Lean
axioms on real inner product spaces and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `galileanFrame`, `trochoidFromOrbit_eq_galileanFrame`, `hasDerivAt_galileanFrame`,
  `deriv_galileanFrame`, `galileo_accel_invariant`, `galileo_compensation_identity`: general
  Galilean frame shift, acceleration invariance, and normal–tangential
  compensation identity (`Gerstnerarx.tex:16831-16844`).
- `fixed_vs_wave_accel_decomp`, `extremum_curvature_speed_relation`,
  `extremum_speed_lt_iff_curvature_gt`, `trough_curvature_lt_orbit`,
  `peak_curvature_vs_orbit_iff`: Gerstner fixed-frame vs. wave-frame acceleration comparison,
  extremal speed–curvature equivalences, flatter
  wave troughs, and sharpness threshold `r * G > 1 / 2` at wave peaks.
- `exists_nonzero_speed_deriv_between_extrema`,
  `inflection_purely_normal_fixed_vs_tangential_wave`, `cusp_regular_in_fixed_frame`,
  `node_frenet_basis_both_branches`: mean-value speed variation between extrema (all wave regimes,
  including cycloids), purely normal vs. purely tangential acceleration at inflections, regularity
  vs. cusp singularity across frames, and well-defined Frenet bases on both branches at a prolate
  node.
- `table_props_curtate`, `table_props_cycloid`, `table_props_prolate`: complete formalization of
  all rows and columns of Table 2.

## Source correspondence

- `\label{dDdt&dRdt}` (`Gerstnerarx.tex:14579-14636`): `fixed_vs_wave_accel_decomp`.
- `\label{dDdt&dRdt2}` (`Gerstnerarx.tex:15308-15939`): `extremum_curvature_speed_relation`,
  `extremum_speed_lt_iff_curvature_gt` (`Gerstnerarx.tex:15787-15793`),
  `trough_curvature_lt_orbit`, `peak_curvature_vs_orbit_iff`.
- `Gerstnerarx.tex:16132-16512`: `exists_nonzero_speed_deriv_between_extrema`,
  `inflection_purely_normal_fixed_vs_tangential_wave`, `cusp_regular_in_fixed_frame`,
  `node_frenet_basis_both_branches`.
- `\label{galileo}` and compensation identity (`Gerstnerarx.tex:16597-16846`): `galileanFrame`,
  `hasDerivAt_galileanFrame`, `deriv_galileanFrame`, `galileo_accel_invariant`,
  `galileo_compensation_identity`.
- Table 2 (`\label{table:props}`, `Gerstnerarx.tex:13937-13985`): `table_props_curtate`,
  `table_props_cycloid`, `table_props_prolate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_05353

open Real InnerProductGeometry Filter
open scoped Topology InnerProductSpace

/-! ### General Galilean Transformations and Compensation Identity -/

section GeneralGalilean

/-- Trajectory of a curve `γ : ℝ → E` observed from an inertial frame moving at constant velocity
`v₀ : E`: `galileanFrame γ v₀ t = γ t - t • v₀`. -/
def galileanFrame {E : Type*} [Sub E] [SMul ℝ E] (γ : ℝ → E) (v₀ : E) (t : ℝ) : E :=
  γ t - t • v₀

/-- Definitional expansion of `galileanFrame`. -/
theorem galileanFrame_def {E : Type*} [Sub E] [SMul ℝ E] (γ : ℝ → E) (v₀ : E) (t : ℝ) :
    galileanFrame γ v₀ t = γ t - t • v₀ := by rfl

/-- Evaluation of `galileanFrame`. -/
@[simp, grind =]
theorem galileanFrame_apply {E : Type*} [Sub E] [SMul ℝ E] (γ : ℝ → E) (v₀ : E) (t : ℝ) :
    galileanFrame γ v₀ t = γ t - t • v₀ := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- $C^n$ regularity is preserved by any uniform Galilean frame shift. -/
theorem contDiffAt_galileanFrame {γ : ℝ → E} {v₀ : E} {t : ℝ} {n : WithTop ℕ∞}
    (hγ : ContDiffAt ℝ n γ t) : ContDiffAt ℝ n (galileanFrame γ v₀) t := by
  have heq : galileanFrame γ v₀ = fun s ↦ γ s - s • v₀ := funext (galileanFrame_apply γ v₀)
  rw [heq]
  exact hγ.sub (contDiffAt_id.smul contDiffAt_const)

/-- Derivative of a Galilean-shifted trajectory (`HasDerivAt` version): `γ'(t) - v₀`. -/
theorem hasDerivAt_galileanFrame {γ : ℝ → E} {γ' v₀ : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (galileanFrame γ v₀) (γ' - v₀) t := by
  have heq : galileanFrame γ v₀ = fun s ↦ γ s - s • v₀ := funext (galileanFrame_apply γ v₀)
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ s • v₀) ((1 : ℝ) • v₀) t := (hasDerivAt_id t).smul_const v₀
  have hsub : HasDerivAt (fun s ↦ γ s - s • v₀) (γ' - (1 : ℝ) • v₀) t := hγ.sub hlin
  simpa only [one_smul] using hsub

/-- `deriv` of a Galilean-shifted trajectory at a differentiable point `t`: `deriv γ t - v₀`. -/
theorem deriv_galileanFrame {γ : ℝ → E} {v₀ : E} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (galileanFrame γ v₀) t = deriv γ t - v₀ :=
  (hasDerivAt_galileanFrame hγ.hasDerivAt).deriv

/-- Galilean invariance of acceleration (`\label{galileo}`, `Gerstnerarx.tex:16630-16653`):
for any $C^2$ trajectory `γ` and constant observer velocities `f, g : E`, the second time
derivative in every Galilean frame equals the fixed-frame acceleration `deriv (deriv γ) t`. -/
theorem galileo_accel_invariant {γ : ℝ → E} {f g : E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (galileanFrame γ f)) t = deriv (deriv γ) t ∧
      deriv (deriv (galileanFrame γ f)) t = deriv (deriv (galileanFrame γ g)) t := by
  have hinv : ∀ v₀ : E, deriv (deriv (galileanFrame γ v₀)) t = deriv (deriv γ) t := by
    intro v₀
    have hev_c2 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 γ s := hγ.eventually (by norm_num)
    have hev_eq : deriv (galileanFrame γ v₀) =ᶠ[𝓝 t] fun s ↦ deriv γ s - v₀ := by
      filter_upwards [hev_c2] with s hs
      exact deriv_galileanFrame (hs.differentiableAt (by norm_num))
    have hdγ : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
      ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hd_sub : HasDerivAt (fun s ↦ deriv γ s - v₀) (deriv (deriv γ) t) t := by
      simpa using hdγ.sub_const v₀
    exact (hd_sub.congr_of_eventuallyEq hev_eq).deriv
  exact ⟨hinv f, (hinv f).trans (hinv g).symm⟩

end GeneralGalilean

section GalileanCompensation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Galilean normal–tangential acceleration compensation identity (`Gerstnerarx.tex:16831-16844`):
comparing frames moving at velocities `f` and `g`, any change in squared tangential acceleration is
compensated by the opposite change in squared normal acceleration:
`(d‖F'‖/dt)² - (d‖G'‖/dt)² = ‖G'‖⁴ κ_G² - ‖F'‖⁴ κ_F²`. -/
theorem galileo_compensation_identity {γ : ℝ → E} {f g : E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hf : deriv (galileanFrame γ f) t ≠ 0)
    (hg : deriv (galileanFrame γ g) t ≠ 0) :
    (deriv (fun s ↦ ‖deriv (galileanFrame γ f) s‖) t) ^ 2 -
        (deriv (fun s ↦ ‖deriv (galileanFrame γ g) s‖) t) ^ 2 =
      ‖deriv (galileanFrame γ g) t‖ ^ 4 * frenetCurvature (galileanFrame γ g) t ^ 2 -
        ‖deriv (galileanFrame γ f) t‖ ^ 4 * frenetCurvature (galileanFrame γ f) t ^ 2 := by
  have hcf : ContDiffAt ℝ 2 (galileanFrame γ f) t := contDiffAt_galileanFrame hγ
  have hcg : ContDiffAt ℝ 2 (galileanFrame γ g) t := contDiffAt_galileanFrame hγ
  have hkf := frenetCurvature_sq_eq hcf hf
  have hkg := frenetCurvature_sq_eq hcg hg
  have hnf0 : ‖deriv (galileanFrame γ f) t‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hng0 : ‖deriv (galileanFrame γ g) t‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hsf : ‖deriv (galileanFrame γ f) t‖ ^ 4 * frenetCurvature (galileanFrame γ f) t ^ 2 =
      ‖deriv (deriv (galileanFrame γ f)) t‖ ^ 2 -
        (deriv (fun s ↦ ‖deriv (galileanFrame γ f) s‖) t) ^ 2 := by
    rw [hkf]
    field_simp [hnf0]
  have hsg : ‖deriv (galileanFrame γ g) t‖ ^ 4 * frenetCurvature (galileanFrame γ g) t ^ 2 =
      ‖deriv (deriv (galileanFrame γ g)) t‖ ^ 2 -
        (deriv (fun s ↦ ‖deriv (galileanFrame γ g) s‖) t) ^ 2 := by
    rw [hkg]
    field_simp [hng0]
  have ha := (galileo_accel_invariant (f := f) (g := g) hγ).2
  rw [hsf, hsg, ha]
  ring

end GalileanCompensation

/-- The wave-frame trochoid `trochoidFromOrbit` is literally the Galilean shift of the circular
surface orbit `gerstnerSurfacePos` by `wavePhaseVelocity G ω`. -/
theorem trochoidFromOrbit_eq_galileanFrame (r G ω b : ℝ) :
    trochoidFromOrbit r G ω b =
      galileanFrame (gerstnerSurfacePos r G ω b) (wavePhaseVelocity G ω) := by
  ext t i
  rw [trochoidFromOrbit_def, galileanFrame_apply]

/-! ### Gerstner Intrinsic Decomposition Comparison -/

/-- Intrinsic acceleration comparison between the fixed frame and wave frame (`\label{dDdt&dRdt}`,
`Gerstnerarx.tex:14579-14636`): since fixed-frame circular speed is constant (`d‖D‖/dt = 0`),
`‖D‖ T_D' = (d‖R‖/dt) T_R + ‖R‖ T_R'`. -/
theorem fixed_vs_wave_accel_decomp {r G ω b t : ℝ} (hr : 0 < r) (hω : ω ≠ 0)
    (hreg : relVelocity r G ω b t ≠ 0) :
    ‖deriv (gerstnerSurfacePos r G ω b) t‖ • deriv (curveTangent (gerstnerSurfacePos r G ω b)) t =
      deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t •
          curveTangent (trochoidFromOrbit r G ω b) t +
        ‖deriv (trochoidFromOrbit r G ω b) t‖ •
          deriv (curveTangent (trochoidFromOrbit r G ω b)) t := by
  have hcD : ContDiffAt ℝ 2 (gerstnerSurfacePos r G ω b) t :=
    (contDiff_gerstnerSurfacePos r G ω b).contDiffAt.of_le (by norm_num)
  have hcR : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hregD : deriv (gerstnerSurfacePos r G ω b) t ≠ 0 := by
    rw [deriv_gerstnerSurfacePos, ← norm_ne_zero_iff, norm_particleVelocity]
    exact abs_ne_zero.mpr (mul_ne_zero hr.ne' hω)
  have hregR : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by rwa [deriv_trochoidFromOrbit]
  have hdecD := accel_tangential_normal_decomp hcD hregD
  have hdecR := accel_tangential_normal_decomp hcR hregR
  rw [deriv_norm_deriv_gerstnerSurfacePos, zero_smul, zero_add] at hdecD
  rw [← hdecD, ← hdecR, deriv_deriv_gerstnerSurfacePos, deriv_deriv_trochoidFromOrbit]

/-- Extremal curvature–speed balance at peaks and troughs (`\label{dDdt&dRdt2}`,
`Gerstnerarx.tex:15308-15372`): when `cos(ω t + G b) = 0`,
`‖D‖² κ_D = ‖R‖² κ_R` and `‖D‖ ‖T_D'‖ = ‖R‖ ‖T_R'‖`. -/
theorem extremum_curvature_speed_relation {r G ω b t : ℝ} (hr : 0 < r) (hG : G ≠ 0)
    (hω : ω ≠ 0) (hcos : Real.cos (ω * t + G * b) = 0) (hreg : relVelocity r G ω b t ≠ 0) :
    ‖particleVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t =
        ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t ∧
      ‖particleVelocity r G ω b t‖ * ‖deriv (curveTangent (gerstnerSurfacePos r G ω b)) t‖ =
        ‖relVelocity r G ω b t‖ * ‖deriv (curveTangent (trochoidFromOrbit r G ω b)) t‖ := by
  have hκ : ‖particleVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t =
      ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t := by
    rw [norm_particleVelocity, frenetCurvature_gerstnerSurfacePos_of_pos hr hω,
      frenetCurvature_trochoidFromOrbit_at_cos_zero hG hreg hcos, abs_mul, abs_of_pos hr]
    have hn0 : ‖relVelocity r G ω b t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    rw [mul_pow, sq_abs]
    field_simp [hr.ne', hn0]
  refine ⟨hκ, ?_⟩
  have hfixed : deriv (gerstnerSurfacePos r G ω b) t = particleVelocity r G ω b t :=
    deriv_gerstnerSurfacePos r G ω b t
  have hwave : deriv (trochoidFromOrbit r G ω b) t = relVelocity r G ω b t :=
    deriv_trochoidFromOrbit r G ω b t
  have hdec := fixed_vs_wave_accel_decomp hr hω hreg
  have hspd0 : deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t = 0 := by
    rw [deriv_norm_deriv_trochoidFromOrbit hG hreg, hcos, mul_zero, neg_zero, zero_div]
  rw [hspd0, zero_smul, zero_add, hfixed, hwave] at hdec
  have hnorm := congrArg norm hdec
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm] at hnorm
  exact hnorm

/-- Extremal speed–curvature equivalences (`Gerstnerarx.tex:15787-15793`): at any regular peak or
trough (`cos (ω t + G b) = 0`, `R(t) ≠ 0`), `‖D‖ < ‖R‖ ↔ κ_R < κ_D` and
`‖R‖ < ‖D‖ ↔ κ_D < κ_R`. -/
theorem extremum_speed_lt_iff_curvature_gt {r G ω b t : ℝ} (hr : 0 < r) (hG : G ≠ 0)
    (hω : ω ≠ 0) (hcos : Real.cos (ω * t + G * b) = 0) (hreg : relVelocity r G ω b t ≠ 0) :
    (‖particleVelocity r G ω b t‖ < ‖relVelocity r G ω b t‖ ↔
        frenetCurvature (trochoidFromOrbit r G ω b) t <
          frenetCurvature (gerstnerSurfacePos r G ω b) t) ∧
      (‖relVelocity r G ω b t‖ < ‖particleVelocity r G ω b t‖ ↔
        frenetCurvature (gerstnerSurfacePos r G ω b) t <
          frenetCurvature (trochoidFromOrbit r G ω b) t) := by
  have hbal := (extremum_curvature_speed_relation hr hG hω hcos hreg).1
  have hD_pos : 0 < ‖particleVelocity r G ω b t‖ := by
    rw [norm_particleVelocity]
    exact abs_pos.mpr (mul_ne_zero hr.ne' hω)
  have hR_pos : 0 < ‖relVelocity r G ω b t‖ := norm_pos_iff.mpr hreg
  have hκD_pos : 0 < frenetCurvature (gerstnerSurfacePos r G ω b) t := by
    rw [frenetCurvature_gerstnerSurfacePos_of_pos hr hω]
    exact one_div_pos.mpr hr
  constructor
  · constructor
    · intro hlt
      have hsq : ‖particleVelocity r G ω b t‖ ^ 2 < ‖relVelocity r G ω b t‖ ^ 2 := by nlinarith
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t := by
        nlinarith [hbal, hκD_pos, hsq]
      exact lt_of_mul_lt_mul_left hmul (sq_nonneg _)
    · intro hκ
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t :=
        mul_lt_mul_of_pos_left hκ (sq_pos_of_pos hR_pos)
      have hsq : ‖particleVelocity r G ω b t‖ ^ 2 < ‖relVelocity r G ω b t‖ ^ 2 := by
        nlinarith [hbal, hκD_pos, hmul]
      exact lt_of_pow_lt_pow_left₀ 2 hR_pos.le hsq
  · constructor
    · intro hlt
      have hsq : ‖relVelocity r G ω b t‖ ^ 2 < ‖particleVelocity r G ω b t‖ ^ 2 := by nlinarith
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t := by
        nlinarith [hbal, hκD_pos, hsq]
      exact lt_of_mul_lt_mul_left hmul (sq_nonneg _)
    · intro hκ
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t :=
        mul_lt_mul_of_pos_left hκ (sq_pos_of_pos hR_pos)
      have hsq : ‖relVelocity r G ω b t‖ ^ 2 < ‖particleVelocity r G ω b t‖ ^ 2 := by
        nlinarith [hbal, hκD_pos, hmul]
      exact lt_of_pow_lt_pow_left₀ 2 hD_pos.le hsq

/-- Wave troughs are always flatter than the particle's circular orbit
(`Gerstnerarx.tex:15779-15855`): at any trough (`sin θ = -1`), `‖D‖ < ‖R‖` and `κ_R < κ_D`. -/
theorem trough_curvature_lt_orbit {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hsin : Real.sin (ω * t + G * b) = -1) :
    ‖particleVelocity r G ω b t‖ < ‖relVelocity r G ω b t‖ ∧
      frenetCurvature (trochoidFromOrbit r G ω b) t <
        frenetCurvature (gerstnerSurfacePos r G ω b) t := by
  have hcos : Real.cos (ω * t + G * b) = 0 := by
    have hsq : Real.cos (ω * t + G * b) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t + G * b), show Real.sin (ω * t + G * b) ^ 2 = 1 by
        rw [hsin]; norm_num]
    exact sq_eq_zero_iff.mp hsq
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  have hR_norm : ‖relVelocity r G ω b t‖ = |ω| * (1 / G + r) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [relVelocity_apply_zero, relVelocity_apply_one, hsin, hcos, mul_neg_one,
      sub_neg_eq_add, mul_zero, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hD_norm : ‖particleVelocity r G ω b t‖ = |ω| * r := by
    rw [norm_particleVelocity, abs_mul, abs_of_pos hr, mul_comm]
  have hspd_lt : ‖particleVelocity r G ω b t‖ < ‖relVelocity r G ω b t‖ := by
    rw [hD_norm, hR_norm]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left r (one_div_pos.mpr hG)) hωpos
  refine ⟨hspd_lt, ?_⟩
  have hreg : relVelocity r G ω b t ≠ 0 := by
    rw [← norm_ne_zero_iff, hR_norm]
    exact mul_ne_zero hωpos.ne' (by positivity)
  have hbal := (extremum_curvature_speed_relation hr hG.ne' hω hcos hreg).1
  have hκD : 0 < frenetCurvature (gerstnerSurfacePos r G ω b) t := by
    rw [frenetCurvature_gerstnerSurfacePos_of_pos hr hω]
    exact one_div_pos.mpr hr
  have hsq : ‖particleVelocity r G ω b t‖ ^ 2 < ‖relVelocity r G ω b t‖ ^ 2 := by
    rw [hD_norm, hR_norm]
    nlinarith [hspd_lt, mul_pos hωpos hr]
  nlinarith

/-- Peak curvature vs. circular-orbit threshold (`Gerstnerarx.tex:15860-15939`): at any non-cusp
wave peak (`r * G ≠ 1`, `sin θ = 1`), `‖R‖ < ‖D‖ ↔ 1 / 2 < r * G` and
`κ_D < κ_R ↔ 1 / 2 < r * G`. -/
theorem peak_curvature_vs_orbit_iff {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hrG : r * G ≠ 1) (hsin : Real.sin (ω * t + G * b) = 1) :
    (‖relVelocity r G ω b t‖ < ‖particleVelocity r G ω b t‖ ↔ 1 / 2 < r * G) ∧
      (frenetCurvature (gerstnerSurfacePos r G ω b) t <
          frenetCurvature (trochoidFromOrbit r G ω b) t ↔ 1 / 2 < r * G) := by
  have hcos : Real.cos (ω * t + G * b) = 0 := by
    have hsq : Real.cos (ω * t + G * b) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t + G * b), show Real.sin (ω * t + G * b) ^ 2 = 1 by
        rw [hsin]; norm_num]
    exact sq_eq_zero_iff.mp hsq
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  have hR_norm : ‖relVelocity r G ω b t‖ = |ω| * |1 / G - r| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [relVelocity_apply_zero, relVelocity_apply_one, hsin, hcos, mul_one, mul_zero,
      Real.norm_eq_abs, mul_pow, sq_abs, abs_zero]
    ring
  have hD_norm : ‖particleVelocity r G ω b t‖ = |ω| * r := by
    rw [norm_particleVelocity, abs_mul, abs_of_pos hr, mul_comm]
  have hspd_iff : ‖relVelocity r G ω b t‖ < ‖particleVelocity r G ω b t‖ ↔ 1 / 2 < r * G := by
    rw [hR_norm, hD_norm, mul_lt_mul_iff_right₀ hωpos, abs_sub_lt_iff]
    constructor
    · rintro ⟨h1, _⟩
      have hr2 : 1 / G < 2 * r := by linarith
      have hrG2 : 1 < 2 * r * G := by
        have := mul_lt_mul_of_pos_right hr2 hG
        rw [div_mul_cancel₀ _ hG.ne'] at this
        linarith
      linarith
    · intro hhalf
      have hrG2 : 1 < 2 * (r * G) := by linarith
      have hr2 : 1 / G < 2 * r := (div_lt_iff₀ hG).mpr (by linarith)
      exact ⟨by linarith, by linarith [one_div_pos.mpr hG]⟩
  refine ⟨hspd_iff, ?_⟩
  have hsub0 : 1 / G - r ≠ 0 := by
    intro h0
    apply hrG
    have hr_eq : r = 1 / G := by linarith
    rw [hr_eq]
    field_simp [hG.ne']
  have hreg : relVelocity r G ω b t ≠ 0 := by
    rw [← norm_ne_zero_iff, hR_norm]
    exact mul_ne_zero hωpos.ne' (abs_ne_zero.mpr hsub0)
  have hbal := (extremum_curvature_speed_relation hr hG.ne' hω hcos hreg).1
  have hκD_pos : 0 < frenetCurvature (gerstnerSurfacePos r G ω b) t := by
    rw [frenetCurvature_gerstnerSurfacePos_of_pos hr hω]
    exact one_div_pos.mpr hr
  have hR_pos : 0 < ‖relVelocity r G ω b t‖ := norm_pos_iff.mpr hreg
  have hD_pos : 0 < ‖particleVelocity r G ω b t‖ := by rw [hD_norm]; positivity
  have hκ_iff : frenetCurvature (gerstnerSurfacePos r G ω b) t <
      frenetCurvature (trochoidFromOrbit r G ω b) t ↔
      ‖relVelocity r G ω b t‖ < ‖particleVelocity r G ω b t‖ := by
    constructor
    · intro hκ
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t :=
        mul_lt_mul_of_pos_left hκ (sq_pos_of_pos hR_pos)
      have hsq : ‖relVelocity r G ω b t‖ ^ 2 < ‖particleVelocity r G ω b t‖ ^ 2 := by
        nlinarith [hbal, hκD_pos, hmul]
      exact lt_of_pow_lt_pow_left₀ 2 hD_pos.le hsq
    · intro hlt
      have hsq : ‖relVelocity r G ω b t‖ ^ 2 < ‖particleVelocity r G ω b t‖ ^ 2 := by nlinarith
      have hmul : ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (gerstnerSurfacePos r G ω b) t <
          ‖relVelocity r G ω b t‖ ^ 2 * frenetCurvature (trochoidFromOrbit r G ω b) t := by
        nlinarith [sq_pos_of_pos hR_pos]
      exact lt_of_mul_lt_mul_left hmul (sq_nonneg _)
  exact hκ_iff.trans hspd_iff

/-! ### MVT Speed Variation, Inflection & Singularity Frame Shifts -/

/-- Mean-value speed variation (`Gerstnerarx.tex:16132-16183`): between any peak `t₁` and trough
`t₂` of any Gerstner wave (`r > 0`, `G > 0`, `ω ≠ 0`, including cycloids `r * G = 1`), there
exists `c` strictly between `t₁` and `t₂` with `d‖R‖/dt (c) ≠ 0`, whereas `d‖D‖/dt = 0`
identically in the fixed frame. -/
theorem exists_nonzero_speed_deriv_between_extrema {r G ω b t₁ t₂ : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0)
    (hpeak : Real.sin (ω * t₁ + G * b) = 1)
    (htrough : Real.sin (ω * t₂ + G * b) = -1) :
    (∃ c ∈ Set.Ioo (min t₁ t₂) (max t₁ t₂),
      deriv (fun s ↦ ‖relVelocity r G ω b s‖) c ≠ 0) ∧
      (∀ s : ℝ, deriv (fun u ↦ ‖particleVelocity r G ω b u‖) s = 0) := by
  have hne_t : t₁ ≠ t₂ := fun h ↦ by rw [h, htrough] at hpeak; norm_num at hpeak
  let spd : ℝ → ℝ := fun s ↦ ‖relVelocity r G ω b s‖
  have heq_spd : spd = fun u ↦ ‖deriv (trochoidFromOrbit r G ω b) u‖ := by
    ext u; simp [spd, deriv_trochoidFromOrbit]
  have hcont_spd : Continuous spd := by
    rw [heq_spd]
    exact ((contDiff_trochoidFromOrbit r G ω b).continuous_deriv (by simp)).norm
  have hhas_of_ne_one : ∀ s : ℝ, Real.sin (ω * s + G * b) ≠ 1 → HasDerivAt spd (deriv spd s) s := by
    intro s hsin_ne
    have hreg : relVelocity r G ω b s ≠ 0 := fun h0 ↦
      hsin_ne ((relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mp h0).2
    have hc2 : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) s :=
      (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
    have hreg' : deriv (trochoidFromOrbit r G ω b) s ≠ 0 := by
      rw [deriv_trochoidFromOrbit]; exact hreg
    have hd := hasDerivAt_norm_deriv hc2 hreg'
    rw [← heq_spd] at hd
    exact hd.differentiableAt.hasDerivAt
  have hpeak_lt_trough : ∀ u : ℝ, Real.sin (ω * u + G * b) = 1 → spd u < spd t₂ := by
    intro u hu
    have hcos1 : Real.cos (ω * u + G * b) = 0 := by
      have hsq : Real.cos (ω * u + G * b) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (ω * u + G * b),
          show Real.sin (ω * u + G * b) ^ 2 = 1 by rw [hu]; norm_num]
      exact sq_eq_zero_iff.mp hsq
    have hR1 : spd u = |ω| * |1 / G - r| := by
      dsimp only [spd]
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [relVelocity_apply_zero, relVelocity_apply_one, hu, hcos1, mul_one, mul_zero,
        Real.norm_eq_abs, mul_pow, sq_abs, abs_zero]
      ring
    have hcos2 : Real.cos (ω * t₂ + G * b) = 0 := by
      have hsq : Real.cos (ω * t₂ + G * b) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (ω * t₂ + G * b),
          show Real.sin (ω * t₂ + G * b) ^ 2 = 1 by rw [htrough]; norm_num]
      exact sq_eq_zero_iff.mp hsq
    have hR2 : spd t₂ = |ω| * (1 / G + r) := by
      dsimp only [spd]
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [relVelocity_apply_zero, relVelocity_apply_one, htrough, hcos2, mul_neg_one,
        sub_neg_eq_add, mul_zero, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hlt_abs : |1 / G - r| < 1 / G + r := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith [one_div_pos.mpr hG]
    rw [hR1, hR2]
    exact mul_lt_mul_of_pos_left hlt_abs (abs_pos.mpr hω)
  have hclosed_peak : IsClosed {s : ℝ | Real.sin (ω * s + G * b) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : ∃ a b', min t₁ t₂ ≤ a ∧ a < b' ∧ b' ≤ max t₁ t₂ ∧ spd a ≠ spd b' ∧
      ∀ s ∈ Set.Ioo a b', Real.sin (ω * s + G * b) ≠ 1 := by
    rcases lt_or_gt_of_ne hne_t with hlt | hgt
    · let S : Set ℝ := Set.Icc t₁ t₂ ∩ {s : ℝ | Real.sin (ω * s + G * b) = 1}
      have hS_comp : IsCompact S := isCompact_Icc.inter_right hclosed_peak
      have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, hlt.le⟩, hpeak⟩
      obtain ⟨u₁, hu₁S, hu₁_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
      have hu₁_ne : u₁ ≠ t₂ := fun h ↦ by
        have h1 : Real.sin (ω * u₁ + G * b) = 1 := hu₁S.2
        rw [h, htrough] at h1
        norm_num at h1
      have hu₁_lt : u₁ < t₂ := lt_of_le_of_ne hu₁S.1.2 hu₁_ne
      refine ⟨u₁, t₂, ?_, hu₁_lt, ?_, (hpeak_lt_trough u₁ hu₁S.2).ne, ?_⟩
      · rw [min_eq_left hlt.le]; exact hu₁S.1.1
      · rw [max_eq_right hlt.le]
      · intro s hs hsin1
        have hsS : s ∈ S := ⟨⟨hu₁S.1.1.trans hs.1.le, hs.2.le⟩, hsin1⟩
        exact hs.1.not_ge (hu₁_max hsS)
    · let S : Set ℝ := Set.Icc t₂ t₁ ∩ {s : ℝ | Real.sin (ω * s + G * b) = 1}
      have hS_comp : IsCompact S := isCompact_Icc.inter_right hclosed_peak
      have hS_ne : S.Nonempty := ⟨t₁, ⟨hgt.le, le_rfl⟩, hpeak⟩
      obtain ⟨u₁, hu₁S, hu₁_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
      have hu₁_ne : t₂ ≠ u₁ := fun h ↦ by
        have h1 : Real.sin (ω * u₁ + G * b) = 1 := hu₁S.2
        rw [← h, htrough] at h1
        norm_num at h1
      have hu₁_gt : t₂ < u₁ := lt_of_le_of_ne hu₁S.1.1 hu₁_ne
      refine ⟨t₂, u₁, ?_, hu₁_gt, ?_, (hpeak_lt_trough u₁ hu₁S.2).ne', ?_⟩
      · rw [min_eq_right hgt.le]
      · rw [max_eq_left hgt.le]; exact hu₁S.1.2
      · intro s hs hsin1
        have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans hu₁S.1.2⟩, hsin1⟩
        exact hs.2.not_ge (hu₁_min hsS)
  obtain ⟨a, b', ha_ge, hab, hb_le, hspd_ne, hno_peak⟩ := hsub
  obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope spd (deriv spd) hab
    hcont_spd.continuousOn (fun s hs ↦ hhas_of_ne_one s (hno_peak s hs))
  have hc_mem : c ∈ Set.Ioo (min t₁ t₂) (max t₁ t₂) :=
    ⟨ha_ge.trans_lt hcIoo.1, hcIoo.2.trans_le hb_le⟩
  have hc_ne : deriv spd c ≠ 0 := by
    rw [hslope]
    exact div_ne_zero (sub_ne_zero.mpr hspd_ne.symm) (sub_ne_zero.mpr hab.ne')
  refine ⟨⟨c, hc_mem, hc_ne⟩, fun s ↦ ?_⟩
  have heq : (fun u ↦ ‖particleVelocity r G ω b u‖) =
      fun u ↦ ‖deriv (gerstnerSurfacePos r G ω b) u‖ := by
    ext u; rw [deriv_gerstnerSurfacePos]
  rw [heq]
  exact deriv_norm_deriv_gerstnerSurfacePos r G ω b s

/-- Inflection acceleration contrast (`Gerstnerarx.tex:16315-16383`): at any curtate inflection
`sin (ω t + G b) = r * G` (`r * G < 1`), fixed-frame acceleration is purely normal (`d‖D‖/dt = 0`,
`a = ‖D‖ T_D'`), whereas wave-frame acceleration is purely tangential (`T_R' = 0`,
`a = (d‖R‖/dt) T_R`). -/
theorem inflection_purely_normal_fixed_vs_tangential_wave {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : ω ≠ 0)
    (hsin : Real.sin (ω * t + G * b) = r * G) :
    deriv (fun s ↦ ‖deriv (gerstnerSurfacePos r G ω b) s‖) t = 0 ∧
      deriv (deriv (gerstnerSurfacePos r G ω b)) t =
        ‖deriv (gerstnerSurfacePos r G ω b) t‖ •
          deriv (curveTangent (gerstnerSurfacePos r G ω b)) t ∧
      deriv (curveTangent (trochoidFromOrbit r G ω b)) t = 0 ∧
      deriv (deriv (trochoidFromOrbit r G ω b)) t =
        deriv (fun s ↦ ‖deriv (trochoidFromOrbit r G ω b) s‖) t •
          curveTangent (trochoidFromOrbit r G ω b) t := by
  have hcD : ContDiffAt ℝ 2 (gerstnerSurfacePos r G ω b) t :=
    (contDiff_gerstnerSurfacePos r G ω b).contDiffAt.of_le (by norm_num)
  have hcR : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hregD : deriv (gerstnerSurfacePos r G ω b) t ≠ 0 := by
    rw [deriv_gerstnerSurfacePos, ← norm_ne_zero_iff, norm_particleVelocity]
    exact abs_ne_zero.mpr (mul_ne_zero hr.ne' hω)
  have hregR : relVelocity r G ω b t ≠ 0 := fun h0 ↦
    hrG.ne ((relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mp h0).1
  have hregR' : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by rwa [deriv_trochoidFromOrbit]
  have hκ0 : frenetCurvature (trochoidFromOrbit r G ω b) t = 0 :=
    (frenetCurvature_trochoidFromOrbit_eq_zero_iff hr hG hω hregR).mpr hsin
  have hT'0 : deriv (curveTangent (trochoidFromOrbit r G ω b)) t = 0 :=
    (frenetCurvature_eq_zero_iff_deriv_curveTangent_eq_zero hregR).mp hκ0
  have hdecD := accel_tangential_normal_decomp hcD hregD
  rw [deriv_norm_deriv_gerstnerSurfacePos, zero_smul, zero_add] at hdecD
  have hdecR := accel_tangential_normal_decomp hcR hregR'
  rw [hT'0, smul_zero, add_zero] at hdecR
  exact ⟨deriv_norm_deriv_gerstnerSurfacePos r G ω b t, hdecD, hT'0, hdecR⟩

/-- Cusp frame singularity contrast (`Gerstnerarx.tex:16392-16493`): at a cycloidal peak
`r * G = 1`, `sin (ω t + G b) = 1`, the fixed-frame circular orbit is regular with constant
curvature `1 / r`, whereas the wave-frame trajectory has vanishing velocity and totalized
`curveTangent = 0` (even though its second derivative remains `particleAccel`). -/
theorem cusp_regular_in_fixed_frame {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G = 1) (hω : ω ≠ 0)
    (hsin : Real.sin (ω * t + G * b) = 1) :
    deriv (gerstnerSurfacePos r G ω b) t ≠ 0 ∧
      frenetCurvature (gerstnerSurfacePos r G ω b) t = 1 / r ∧
      deriv (trochoidFromOrbit r G ω b) t = 0 ∧
      curveTangent (trochoidFromOrbit r G ω b) t = 0 ∧
      deriv (deriv (trochoidFromOrbit r G ω b)) t =
        deriv (deriv (gerstnerSurfacePos r G ω b)) t := by
  have hregD : deriv (gerstnerSurfacePos r G ω b) t ≠ 0 := by
    rw [deriv_gerstnerSurfacePos, ← norm_ne_zero_iff, norm_particleVelocity]
    exact abs_ne_zero.mpr (mul_ne_zero hr.ne' hω)
  have hκD : frenetCurvature (gerstnerSurfacePos r G ω b) t = 1 / r :=
    frenetCurvature_gerstnerSurfacePos_of_pos hr hω
  have hR0 : deriv (trochoidFromOrbit r G ω b) t = 0 := by
    rw [deriv_trochoidFromOrbit]
    exact (relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mpr ⟨hrG, hsin⟩
  have hTR0 : curveTangent (trochoidFromOrbit r G ω b) t = 0 :=
    curveTangent_cycloid_cusp_eq_zero hr hG hω hrG hsin
  have ha : deriv (deriv (trochoidFromOrbit r G ω b)) t =
      deriv (deriv (gerstnerSurfacePos r G ω b)) t := by
    rw [deriv_deriv_trochoidFromOrbit, deriv_deriv_gerstnerSurfacePos]
  exact ⟨hregD, hκD, hR0, hTR0, ha⟩

/-- Frenet basis regularity on both branches at a prolate node (`Gerstnerarx.tex:16495-16512`):
at a node `f ∈ (0, π / ω)` where `γ(f) = γ(-f)`, both branches `t ∈ {f, -f}` have distinct
unit tangents, nonzero velocity and normal acceleration, orthonormal `(T(t), N(t))`, and valid
intrinsic acceleration decomposition. -/
theorem node_frenet_basis_both_branches {r G ω b f : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hf : f ∈ Set.Ioo 0 (Real.pi / ω))
    (hnode : trochoidCurve r G ω b f = trochoidCurve r G ω b (-f)) :
    let γ := trochoidCurve r G ω b
    curveTangent γ f ≠ curveTangent γ (-f) ∧
      (∀ t ∈ ({f, -f} : Set ℝ),
        deriv γ t ≠ 0 ∧
        curveNormalAccel γ t ≠ 0 ∧
        ‖curveTangent γ t‖ = 1 ∧
        ‖principalNormal γ t‖ = 1 ∧
        ⟪curveTangent γ t, principalNormal γ t⟫_ℝ = 0 ∧
        deriv (deriv γ) t =
          deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t +
            (‖deriv γ t‖ ^ 2 * frenetCurvature γ t) • principalNormal γ t) := by
  intro γ
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) :=
    (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω.ne' hf.1.ne').mp hnode
  obtain ⟨hreg_pos, hreg_neg, hT_ne, hκ_pos, hκ_neg, _, _⟩ :=
    node_transverse_tangents_and_nonzero_curvature hr hG hω hf hsinc
  refine ⟨hT_ne, fun t ht ↦ ?_⟩
  have hbranch : deriv γ t ≠ 0 ∧ 0 < frenetCurvature γ t := by
    rcases ht with rfl | rfl
    · exact ⟨hreg_pos, hκ_pos⟩
    · exact ⟨hreg_neg, hκ_neg⟩
  have hacc : curveNormalAccel γ t ≠ 0 := (frenetCurvature_pos_iff.mp hbranch.2).2
  have hc2 : ContDiffAt ℝ 2 γ t :=
    (contDiff_trochoidCurve r G ω b).contDiffAt.of_le (by norm_num)
  exact ⟨hbranch.1, hacc, norm_curveTangent hbranch.1, norm_principalNormal hacc,
    inner_curveTangent_principalNormal γ t,
    accel_tangential_normal_decomp_principalNormal hc2 hbranch.1⟩

/-! ### Unified Table 2 (`\label{table:props}`, `Gerstnerarx.tex:13937-13985`) -/

/-- Table 2, Column 1 (`r * G < 1`, curtate trochoid):
complete elliptic arc-length integral, inflection `p` at altitude `r^2 * G`, unique
unit tangent at `p` (`1` tangent), and vanishing tangent rotation rate `‖T'(p)‖ = 0`. -/
theorem table_props_curtate {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : 0 < ω) :
    let γ := trochoidCurve r G ω b
    let h := r * G
    let Q := 1 - 2 / h + 1 / h ^ 2
    let m := -(4 / h) / Q
    Manifold.curveArcLength γ 0 (2 * Real.pi / ω) =
        2 * r * Real.sqrt Q *
          ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (1 - m * Real.sin T ^ 2) ∧
      ∃ t ∈ Set.Ioo 0 (Real.pi / ω),
        γ t 1 = r ^ 2 * G ∧
        deriv γ t ≠ 0 ∧
        ‖curveTangent γ t‖ = 1 ∧
        (∀ t' : ℝ, γ t' = γ t → t' = t) ∧
        frenetCurvature γ t = 0 ∧
        ‖deriv (curveTangent γ) t‖ = 0 := by
  intro γ h Q m
  refine ⟨arcLength_trochoidCurve_eq_arclenellip hr hG hω hrG.ne, ?_⟩
  set t := Real.arccos (r * G) / ω
  have hrG_pos : 0 < r * G := mul_pos hr hG
  have harccos_pos : 0 < Real.arccos (r * G) := Real.arccos_pos.mpr hrG
  have harccos_lt : Real.arccos (r * G) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hrG_pos
  have ht_mem : t ∈ Set.Ioo 0 (Real.pi / ω) :=
    ⟨div_pos harccos_pos hω,
      div_lt_div_of_pos_right (harccos_lt.trans (by linarith [Real.pi_pos])) hω⟩
  have hcos : Real.cos (ω * t) = r * G := by
    rw [show ω * t = Real.arccos (r * G) by dsimp [t]; field_simp [hω.ne']]
    exact Real.cos_arccos (by linarith) hrG.le
  have hreg : deriv γ t ≠ 0 := by
    intro h0
    have h1 := (deriv_trochoidCurve_eq_zero_iff hr hG hω.ne').mp h0
    linarith [h1.1]
  have hnorm_sq : ‖deriv γ t‖ ^ 2 = ω ^ 2 * (1 / G ^ 2 - r ^ 2) := by
    rw [norm_deriv_trochoidCurve hω, mul_pow]
    have hrad : 0 ≤ r ^ 2 + 1 / G ^ 2 - 2 * r / G * Real.cos (ω * t) := by
      have hsq : 0 ≤ (1 / G - r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2 := by
        positivity
      have hsc := Real.sin_sq_add_cos_sq (ω * t)
      linarith [show (1 / G - r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2 =
          r ^ 2 + 1 / G ^ 2 - 2 * r / G * Real.cos (ω * t) by linear_combination r ^ 2 * hsc]
    rw [Real.sq_sqrt hrad, hcos]
    field_simp [hG.ne']
    ring
  have hnorm_pow4 : ‖deriv γ t‖ ^ 4 = (ω ^ 2 * (1 / G ^ 2 - r ^ 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnorm_sq]
  have hsin_sq : Real.sin (ω * t) ^ 2 = 1 - (r * G) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * t), show Real.cos (ω * t) ^ 2 = (r * G) ^ 2 by rw [hcos]]
  have hκ_sq : frenetCurvature γ t ^ 2 = 0 := by
    rw [frenetCurvature_sq_trochoidCurve hG.ne' hreg, hnorm_pow4, hnorm_sq, hsin_sq]
    have h1rG : 1 - (r * G) ^ 2 ≠ 0 := by nlinarith
    have h1Gr : 1 - G ^ 2 * r ^ 2 ≠ 0 := by nlinarith
    have hden1 : 1 / G ^ 2 - r ^ 2 ≠ 0 := by
      have heq : 1 / G ^ 2 - r ^ 2 = (1 - (r * G) ^ 2) / G ^ 2 := by field_simp [hG.ne']
      rw [heq]
      exact div_ne_zero h1rG (pow_ne_zero 2 hG.ne')
    field_simp [hω.ne', hG.ne', hden1, h1Gr]
    ring
  have hκ0 : frenetCurvature γ t = 0 := sq_eq_zero_iff.mp hκ_sq
  have hc2 : ContDiffAt ℝ 2 γ t := (contDiff_trochoidCurve r G ω b).contDiffAt.of_le (by norm_num)
  have hT'0 : ‖deriv (curveTangent γ) t‖ = 0 := by
    have heq := frenetCurvature_eq_norm_deriv_curveTangent_div hc2 hreg
    rw [hκ0] at heq
    have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    exact (div_eq_zero_iff.mp heq.symm).resolve_right hn0
  refine ⟨t, ht_mem, trochoidCurve_inflection_altitude_eq hcos, hreg, norm_curveTangent hreg,
    fun t' ht' ↦ trochoidCurve_injective_of_le_one hr hG hrG.le hω.ne' ht', hκ0, hT'0⟩

/-- Table 2, Column 2 (`r * G = 1`, cycloid):
arc length `8 * r`, cusp `p` at peak altitude `r` (`t = 0`), zero regular tangents at `p` (`0`
tangents), totalized `curveTangent = 0`, and non-differentiable `curveTangent` (`|dT/dt|` N/A). -/
theorem table_props_cycloid {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G = 1) (hω : 0 < ω) :
    let γ := trochoidCurve r G ω b
    Manifold.curveArcLength γ 0 (2 * Real.pi / ω) = 8 * r ∧
      γ 0 1 = r ∧
      deriv γ 0 = 0 ∧
      curveTangent γ 0 = 0 ∧
      (∀ t' : ℝ, γ t' = γ 0 → deriv γ t' = 0) ∧
      ¬ DifferentiableAt ℝ (curveTangent γ) 0 := by
  intro γ
  have hzero : deriv γ 0 = 0 :=
    (deriv_trochoidCurve_eq_zero_iff hr hG hω.ne').mpr ⟨hrG, by simp⟩
  have hT0 : curveTangent γ 0 = 0 :=
    curveTangent_trochoidCurve_cusp_eq_zero hr hG hω.ne' hrG (by simp)
  have hnot_cont : ¬ ContinuousAt (curveTangent γ) 0 := by
    intro hcont
    have htend1 : Tendsto (fun t ↦ curveTangent γ t 1) (𝓝[>] 0) (𝓝 (curveTangent γ 0 1)) := by
      have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
      exact ((hcoord.continuousAt.comp hcont).tendsto).mono_left nhdsWithin_le_nhds
    have hT0_1 : curveTangent γ 0 1 = 0 := by rw [hT0]; simp
    have hev : ∀ᶠ t in 𝓝[>] 0, curveTangent γ t 1 = -Real.cos (ω * t / 2) := by
      have hmem : Set.Ioo 0 (Real.pi / ω) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (div_pos Real.pi_pos hω)
      filter_upwards [hmem] with t ht
      have hhalf_mem : ω * t / 2 ∈ Set.Ioo 0 Real.pi := by
        refine ⟨div_pos (mul_pos hω ht.1) two_pos, ?_⟩
        have := (lt_div_iff₀' hω).mp ht.2
        linarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (ω * t / 2) := Real.sin_pos_of_mem_Ioo hhalf_mem
      have hnorm : ‖deriv γ t‖ = 2 * r * ω * Real.sin (ω * t / 2) := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, cycloid_deriv_trochoidCurve_eq hrG]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, mul_pow, sq_abs]
        have hcos_eq : 1 - Real.cos (ω * t) = 2 * Real.sin (ω * t / 2) ^ 2 := by
          have h2 := Real.cos_two_mul (ω * t / 2)
          rw [show 2 * (ω * t / 2) = ω * t by ring] at h2
          linarith [Real.sin_sq_add_cos_sq (ω * t / 2)]
        have hsin_eq : Real.sin (ω * t) = 2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2) := by
          simpa [show 2 * (ω * t / 2) = ω * t by ring] using Real.sin_two_mul (ω * t / 2)
        rw [hcos_eq, hsin_eq]
        have hsc := Real.sin_sq_add_cos_sq (ω * t / 2)
        linear_combination 4 * r ^ 2 * ω ^ 2 * Real.sin (ω * t / 2) ^ 2 * hsc
      rw [curveTangent_def, PiLp.smul_apply, smul_eq_mul, hnorm, cycloid_deriv_trochoidCurve_eq hrG]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsin_eq : Real.sin (ω * t) = 2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2) := by
        simpa [show 2 * (ω * t / 2) = ω * t by ring] using Real.sin_two_mul (ω * t / 2)
      rw [hsin_eq]
      field_simp [hr.ne', hω.ne', hsin_pos.ne']
    have htend_cos : Tendsto (fun t ↦ -Real.cos (ω * t / 2)) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
      have hc : Continuous (fun t ↦ -Real.cos (ω * t / 2)) := by continuity
      have ht : Tendsto (fun t ↦ -Real.cos (ω * t / 2)) (𝓝[>] 0)
          (𝓝 (-Real.cos (ω * 0 / 2))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ht
    have htend_m1 : Tendsto (fun t ↦ curveTangent γ t 1) (𝓝[>] 0) (𝓝 (-1 : ℝ)) :=
      htend_cos.congr' (hev.mono fun _ h ↦ h.symm)
    rw [hT0_1] at htend1
    have h0eq : (0 : ℝ) = -1 := tendsto_nhds_unique htend1 htend_m1
    norm_num at h0eq
  refine ⟨arcLength_cycloid hr hG hω hrG, by simp [γ], hzero, hT0, fun t' ht' ↦ ?_,
    fun hd ↦ hnot_cont hd.continuousAt⟩
  rw [trochoidCurve_injective_of_le_one hr hG hrG.le hω.ne' ht']
  exact hzero

/-- Table 2, Column 3 (`r * G > 1`, prolate trochoid):
complete elliptic arc-length integral, primary node `f ∈ (0, π / ω)` at altitude
`r * cos (A * r * G)` (with `A = sin (ω * f)` and `ω * f = A * r * G`), `2` distinct unit
tangents `T(f) ≠ T(-f)`, and non-vanishing tangent derivative `‖T'(±f)‖ ≠ 0`. -/
theorem table_props_prolate {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : 1 < r * G) (hω : 0 < ω) :
    let γ := trochoidCurve r G ω b
    let h := r * G
    let Q := 1 - 2 / h + 1 / h ^ 2
    let m := -(4 / h) / Q
    Manifold.curveArcLength γ 0 (2 * Real.pi / ω) =
        2 * r * Real.sqrt Q *
          ∫ T in (0 : ℝ)..Real.pi, Real.sqrt (1 - m * Real.sin T ^ 2) ∧
      ∃ f ∈ Set.Ioo 0 (Real.pi / ω),
        let A := Real.sin (ω * f)
        γ f = γ (-f) ∧
        ω * f = A * r * G ∧
        γ f 1 = r * Real.cos (A * r * G) ∧
        curveTangent γ f ≠ curveTangent γ (-f) ∧
        ‖curveTangent γ f‖ = 1 ∧
        ‖curveTangent γ (-f)‖ = 1 ∧
        ‖deriv (curveTangent γ) f‖ ≠ 0 ∧
        ‖deriv (curveTangent γ) (-f)‖ ≠ 0 := by
  intro γ h Q m
  refine ⟨arcLength_trochoidCurve_eq_arclenellip hr hG hω hrG.ne', ?_⟩
  obtain ⟨f, ⟨hfIoo, hnode⟩, _⟩ := existsUnique_node_Ioo (b := b) hr hG hrG hω
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) :=
    (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω.ne' hfIoo.1.ne').mp hnode
  have hωf0 : ω * f ≠ 0 := (mul_pos hω hfIoo.1).ne'
  have hωf_eq : ω * f = Real.sin (ω * f) * r * G := by
    rw [Real.sinc_of_ne_zero hωf0] at hsinc
    have hdiv := (div_eq_div_iff hωf0 (mul_pos hr hG).ne').mp hsinc
    linarith
  have hcoords := trochoidCurve_node_coords (b := b) hG.ne' hωf_eq rfl
  have hz : γ f 1 = r * Real.cos (Real.sin (ω * f) * r * G) := by
    dsimp only [γ]
    rw [hcoords.1]
    rfl
  obtain ⟨hreg_pos, hreg_neg, hT_ne, _, _, hT'_pos, hT'_neg⟩ :=
    node_transverse_tangents_and_nonzero_curvature hr hG hω hfIoo hsinc
  exact ⟨f, hfIoo, hnode, hωf_eq, hz, hT_ne, norm_curveTangent hreg_pos,
    norm_curveTangent hreg_neg, norm_ne_zero_iff.mpr hT'_pos, norm_ne_zero_iff.mpr hT'_neg⟩

end Papers.arxiv_2512_05353
