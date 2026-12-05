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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gerstner Trochoidal Wave Kinematics (Sections 2–3 and Wave-Frame Trajectories)

This module formalizes the Lagrangian particle kinematics, phase fronts, relative velocities, and
wave-frame trochoidal trajectories of Gerstner gravity waves from Sections 2–3 (and the trajectory
integrations of Section 6) of Irving and Patel (`arXiv:2512.05353v1`), proved under standard Lean
axioms on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `gerstnerPhase`, `gerstnerOrbitRadius`: phase $\theta(t) = \omega t + G u$ and depth-dependent
  radius $r = e^{mv}/m$.
- `gerstnerSurface`, `gerstnerSurface_y_zero_proj`, `gerstnerParticlePos`,
  `hasDerivAt_gerstnerParticlePos`, `deriv_gerstnerParticlePos`,
  `gerstnerParticlePos_counterclockwise`, `gerstnerSurfacePos`, `phillipsDotPos`,
  `phillipsLattice_card`, `hasDerivAt_phillipsDotPos`, `norm_deriv_phillipsDotPos`,
  `phillipsDotPos_wave_propagation`: 3D two-dimensional wave surface, planar circular particle
  orbit and counterclockwise rotation, surface cross-section (`v = 0`), and
  Phillips' 169-dot lattice kinematics and diagonal wave propagation.
- `phaseCenter`, `phaseFrontPos`, `gerstnerSurfacePos_eq_phaseFrontPos_iff_of_le_one`,
  `wavePhaseVelocity`: constant-phase fronts and phase velocity $\mathbf{P}$.
- `particleVelocity`, `relVelocity`, `relVelocity_x_pos_of_curtate`, `waveFramePos`,
  `trochoidFromOrbit`, `trochoidCurve`: fixed- and wave-frame velocities and integrated
  trochoidal curves.
- `horizSigns_opposite_all_theta_iff`, `norm_relVelocity_strictAnti_in_height`,
  `phillipsNeighborDistSq_peak_lt_trough`, `phillipsNeighborDistSq_peak_lt_trough_iff`,
  `phillipsNeighborDistSq_peak_gt_trough_counterexample`: horizontal sign-opposition criterion,
  speed-altitude anti-correlation, and adjacent-dot spacing characterization together with its
  `sin G ≤ 0` counterexample.

## Source correspondence

- `\label{gerstner2D}` (`Gerstnerarx.tex:585-647`): `gerstnerSurface`,
  `gerstnerSurface_crossSection_eq`, `gerstnerSurface_y_zero_proj`.
- `\label{xandy}` (`Gerstnerarx.tex:1191-1363`): `gerstnerOrbitRadius`, `gerstnerParticlePos`,
  `dist_gerstnerParticlePos_center`, `hasDerivAt_gerstnerParticlePos`,
  `deriv_gerstnerParticlePos`, `gerstnerParticlePos_counterclockwise`.
- `\label{phillips}` (`Gerstnerarx.tex:1419-2172`): `phillipsDotPos`, `phillipsLattice_card`,
  `phillipsDotPos_zero_eq`, `hasDerivAt_phillipsDotPos`, `norm_deriv_phillipsDotPos`,
  `phillipsDotPos_phase_diag`, `phillipsDotPos_wave_propagation`.
- `\label{frontX}`, `\label{pfrontvel}`
  (`Gerstnerarx.tex:2310-2607`): `phaseFrontPos`, `gerstnerSurfacePos_eq_phaseFrontPos_of_phase`,
  `gerstnerSurfacePos_eq_phaseFrontPos_iff_of_le_one`, `phaseFrontPos_line_eq`,
  `hasDerivAt_phaseFrontPos`, `wavePhaseVelocity`.
- `\label{instvel}` (`Gerstnerarx.tex:2941-3021`): `particleVelocity`,
  `hasDerivAt_gerstnerSurfacePos`, `particleVelocity_eq_coord_form`, `norm_particleVelocity`,
  `particleVelocity_at_peak`, `particleVelocity_at_trough`.
- `\label{relvel}`, Remark & Figure 4 (`Gerstnerarx.tex:3164-3674, 4644-4656`): `relVelocity`,
  `relVelocity_eq`, `horizSigns_opposite_iff`, `horizSigns_opposite_all_theta_iff`,
  `relVelocity_x_pos_of_curtate`.
- `\label{relspeed}` & Section 3 spacing (`Gerstnerarx.tex:3880-4553`): `norm_relVelocity`,
  `norm_relVelocity_strictAnti_in_height`, `trochoid_lower_half_wider_than_upper_half`,
  `phillipsNeighborDistSq_peak_lt_trough`, `phillipsNeighborDistSq_peak_lt_trough_iff`,
  `phillipsNeighborDistSq_peak_gt_trough_counterexample`.
- `\label{relvelint}`, `\label{beginatpeak}` & `Gerstnerarx.tex:11129`: `waveFramePos`,
  `hasDerivAt_waveFramePos`, `trochoidFromOrbit`, `trochoidCurve`,
  `trochoidCurve_eq_waveFramePos`, `trochoidCurve_zero_eq_fixed_add_shift`,
  `trochoidCurve_zero_ne_fixed_sub_shift_counterexample`.

## Formalization notes

- `Gerstnerarx.tex:4524-4553`: adjacent-dot peak vs. trough Euclidean closeness requires
  `0 < Real.sin G` (satisfied e.g. for `0 < G < π` in Figure 2, but false for `G = 3 * π / 2`).
- `Gerstnerarx.tex:11129`: prose Galilean coordinate formula writes `x - ω t / G` instead of
  `x + ω t / G`, whereas `\label{beginatpeak}` (`Gerstnerarx.tex:11108`) has `+ ω t / G`.
-/

public section

namespace Papers.arxiv_2512_05353

open Real

/-! ### Private Calculus Helpers for Planar Curves -/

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

private lemma contDiff_vec2 {f g : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma contDiff_phase_linear (ω a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ ω * t + a) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

private lemma hasDerivAt_phase_linear (ω a t : ℝ) :
    HasDerivAt (fun s ↦ ω * s + a) ω t := by
  have h1 : HasDerivAt (fun s ↦ ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
  simpa using h1.add_const a

/-! ### Section 2: Gerstner Particle Coordinates and Wave Surface -/

/-- Phase angle $\theta(t) = \omega t + G u$ of a Gerstner fluid particle with horizontal rest
coordinate $u$ at time $t$. -/
def gerstnerPhase (ω G u t : ℝ) : ℝ := ω * t + G * u

/-- Definitional expansion of `gerstnerPhase`. -/
theorem gerstnerPhase_def (ω G u t : ℝ) : gerstnerPhase ω G u t = ω * t + G * u := by rfl

/-- Evaluation of `gerstnerPhase`. -/
@[simp, grind =]
theorem gerstnerPhase_apply (ω G u t : ℝ) : gerstnerPhase ω G u t = ω * t + G * u := by rfl

/-- Derivative of `gerstnerPhase` with respect to time $t$. -/
theorem hasDerivAt_gerstnerPhase (ω G u t : ℝ) :
    HasDerivAt (gerstnerPhase ω G u) ω t :=
  hasDerivAt_phase_linear ω (G * u) t

/-- Depth-dependent circular orbit radius $r(v) = e^{m v} / m$ for a particle at rest altitude
$v \le 0$ and decay parameter $m > 0$. -/
noncomputable def gerstnerOrbitRadius (m v : ℝ) : ℝ := Real.exp (m * v) / m

/-- Definitional expansion of `gerstnerOrbitRadius`. -/
theorem gerstnerOrbitRadius_def (m v : ℝ) :
    gerstnerOrbitRadius m v = Real.exp (m * v) / m := by rfl

/-- Evaluation of `gerstnerOrbitRadius` at the free surface $v = 0$. -/
@[simp, grind =]
theorem gerstnerOrbitRadius_zero (m : ℝ) : gerstnerOrbitRadius m 0 = 1 / m := by
  simp [gerstnerOrbitRadius_def]

/-- Positivity of the orbital radius `gerstnerOrbitRadius m v` when $m > 0$. -/
theorem gerstnerOrbitRadius_pos {m : ℝ} (hm : 0 < m) (v : ℝ) : 0 < gerstnerOrbitRadius m v := by
  rw [gerstnerOrbitRadius_def]
  exact div_pos (Real.exp_pos _) hm

/-- Decay of orbital radius with depth: for $m > 0$ and $v \le 0$, $r(v) \le 1 / m$. -/
theorem gerstnerOrbitRadius_le_surface {m v : ℝ} (hm : 0 < m) (hv : v ≤ 0) :
    gerstnerOrbitRadius m v ≤ 1 / m := by
  rw [gerstnerOrbitRadius_def]
  have hmv : m * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hv
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hmv) hm.le

/-- Planar Lagrangian coordinates `(x, z)` in `EuclideanSpace ℝ (Fin 2)` of a Gerstner fluid
particle orbiting `(u, v)` with radius `r`, angular frequency `ω`, and wave number `G`:
`x = r cos(ω t + G u) + u` and `z = r sin(ω t + G u) + v`. -/
noncomputable def gerstnerParticlePos (r G ω u v t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos (gerstnerPhase ω G u t) + u, r * Real.sin (gerstnerPhase ω G u t) + v]

/-- Definitional expansion of `gerstnerParticlePos`. -/
theorem gerstnerParticlePos_def (r G ω u v t : ℝ) :
    gerstnerParticlePos r G ω u v t =
      !₂[r * Real.cos (gerstnerPhase ω G u t) + u,
        r * Real.sin (gerstnerPhase ω G u t) + v] := by rfl

/-- Horizontal coordinate of `gerstnerParticlePos`. -/
@[simp, grind =]
theorem gerstnerParticlePos_apply_zero (r G ω u v t : ℝ) :
    gerstnerParticlePos r G ω u v t 0 = r * Real.cos (ω * t + G * u) + u := by rfl

/-- Vertical coordinate of `gerstnerParticlePos`. -/
@[simp, grind =]
theorem gerstnerParticlePos_apply_one (r G ω u v t : ℝ) :
    gerstnerParticlePos r G ω u v t 1 = r * Real.sin (ω * t + G * u) + v := by rfl

/-- Every Gerstner fluid particle moves on the circle of radius $|r|$ centered at `(u, v)`. -/
theorem dist_gerstnerParticlePos_center (r G ω u v t : ℝ) :
    dist (gerstnerParticlePos r G ω u v t) !₂[u, v] = |r| := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, gerstnerParticlePos_apply_zero, gerstnerParticlePos_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  calc (r * Real.cos (ω * t + G * u) + u - u) ^ 2 + (r * Real.sin (ω * t + G * u) + v - v) ^ 2
      = r ^ 2 * (Real.cos (ω * t + G * u) ^ 2 + Real.sin (ω * t + G * u) ^ 2) := by ring
    _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = r ^ 2 := by rw [mul_one]

/-- Time derivative of the planar Gerstner fluid particle position `gerstnerParticlePos`. -/
theorem hasDerivAt_gerstnerParticlePos (r G ω u v t : ℝ) :
    HasDerivAt (gerstnerParticlePos r G ω u v)
      !₂[-r * ω * Real.sin (ω * t + G * u), r * ω * Real.cos (ω * t + G * u)] t := by
  have heq : gerstnerParticlePos r G ω u v =
      fun s ↦ !₂[r * Real.cos (ω * s + G * u) + u, r * Real.sin (ω * s + G * u) + v] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hθ := hasDerivAt_phase_linear ω (G * u) t
  have hx : HasDerivAt (fun s ↦ r * Real.cos (ω * s + G * u) + u)
      (-r * ω * Real.sin (ω * t + G * u)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + G * u)).comp t hθ).const_mul r
    exact (hc.add_const u).congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ r * Real.sin (ω * s + G * u) + v)
      (r * ω * Real.cos (ω * t + G * u)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + G * u)).comp t hθ).const_mul r
    exact (hs.add_const v).congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by ext i; fin_cases i <;> simp)

/-- `deriv` form of `hasDerivAt_gerstnerParticlePos`. -/
theorem deriv_gerstnerParticlePos (r G ω u v t : ℝ) :
    deriv (gerstnerParticlePos r G ω u v) t =
      !₂[-r * ω * Real.sin (ω * t + G * u), r * ω * Real.cos (ω * t + G * u)] :=
  (hasDerivAt_gerstnerParticlePos r G ω u v t).deriv

/-- For `r ≠ 0` and `0 < ω`, the planar Gerstner fluid particle orbits `(u, v)` counterclockwise
(positive signed angular momentum `(x - u) z' - (z - v) x' = r² ω > 0`). -/
theorem gerstnerParticlePos_counterclockwise {r G ω u v t : ℝ} (hr : r ≠ 0) (hω : 0 < ω) :
    0 < (gerstnerParticlePos r G ω u v t 0 - u) *
          deriv (fun s ↦ gerstnerParticlePos r G ω u v s 1) t -
        (gerstnerParticlePos r G ω u v t 1 - v) *
          deriv (fun s ↦ gerstnerParticlePos r G ω u v s 0) t := by
  have hθ := hasDerivAt_phase_linear ω (G * u) t
  have hx : HasDerivAt (fun s ↦ gerstnerParticlePos r G ω u v s 0)
      (-r * ω * Real.sin (ω * t + G * u)) t := by
    simp only [gerstnerParticlePos_apply_zero]
    have hc := ((Real.hasDerivAt_cos (ω * t + G * u)).comp t hθ).const_mul r
    exact (hc.add_const u).congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ gerstnerParticlePos r G ω u v s 1)
      (r * ω * Real.cos (ω * t + G * u)) t := by
    simp only [gerstnerParticlePos_apply_one]
    have hs := ((Real.hasDerivAt_sin (ω * t + G * u)).comp t hθ).const_mul r
    exact (hs.add_const v).congr_deriv (by ring)
  rw [hx.deriv, hz.deriv, gerstnerParticlePos_apply_zero, gerstnerParticlePos_apply_one]
  have hsc := Real.sin_sq_add_cos_sq (ω * t + G * u)
  have hval : (r * Real.cos (ω * t + G * u) + u - u) * (r * ω * Real.cos (ω * t + G * u)) -
      (r * Real.sin (ω * t + G * u) + v - v) * (-r * ω * Real.sin (ω * t + G * u)) =
      r ^ 2 * ω := by
    linear_combination r ^ 2 * ω * hsc
  rw [hval]
  exact mul_pos (sq_pos_of_ne_zero hr) hω

/-- Three-dimensional two-dimensional wave surface `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`
whose $y = \mathrm{const}$ cross-sections are identical copies of `gerstnerParticlePos`. -/
noncomputable def gerstnerSurface (r G ω u y v t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos (gerstnerPhase ω G u t) + u, y, r * Real.sin (gerstnerPhase ω G u t) + v]

/-- Definitional expansion of `gerstnerSurface`. -/
theorem gerstnerSurface_def (r G ω u y v t : ℝ) :
    gerstnerSurface r G ω u y v t =
      !₂[r * Real.cos (gerstnerPhase ω G u t) + u, y,
        r * Real.sin (gerstnerPhase ω G u t) + v] := by rfl

/-- First coordinate of `gerstnerSurface`. -/
@[simp, grind =]
theorem gerstnerSurface_apply_zero (r G ω u y v t : ℝ) :
    gerstnerSurface r G ω u y v t 0 = r * Real.cos (ω * t + G * u) + u := by rfl

/-- Second ($y$) coordinate of `gerstnerSurface`. -/
@[simp, grind =]
theorem gerstnerSurface_apply_one (r G ω u y v t : ℝ) :
    gerstnerSurface r G ω u y v t 1 = y := by rfl

/-- Third ($z$) coordinate of `gerstnerSurface`. -/
@[simp, grind =]
theorem gerstnerSurface_apply_two (r G ω u y v t : ℝ) :
    gerstnerSurface r G ω u y v t 2 = r * Real.sin (ω * t + G * u) + v := by rfl

/-- Any $y$-cross-section of `gerstnerSurface` equals the $y = 0$ cross-section translated by
`(0, y, 0)`. -/
theorem gerstnerSurface_crossSection_eq (r G ω u y v t : ℝ) :
    gerstnerSurface r G ω u y v t = gerstnerSurface r G ω u 0 v t + !₂[0, y, 0] := by
  ext i
  fin_cases i <;> simp

/-- Projecting the `y = 0` cross-section of `gerstnerSurface` onto its `(x, z)` coordinates
recovers the planar Gerstner particle position `gerstnerParticlePos`. -/
theorem gerstnerSurface_y_zero_proj (r G ω u v t : ℝ) :
    (!₂[gerstnerSurface r G ω u 0 v t 0, gerstnerSurface r G ω u 0 v t 2] :
        EuclideanSpace ℝ (Fin 2)) =
      gerstnerParticlePos r G ω u v t := by
  ext i
  fin_cases i <;> simp

/-- Surface-layer ($v = 0$) specialization of `gerstnerParticlePos` around center `(b, 0)`. -/
noncomputable def gerstnerSurfacePos (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  gerstnerParticlePos r G ω b 0 t

/-- Definitional expansion of `gerstnerSurfacePos`. -/
theorem gerstnerSurfacePos_def (r G ω b t : ℝ) :
    gerstnerSurfacePos r G ω b t = gerstnerParticlePos r G ω b 0 t := by rfl

/-- Horizontal coordinate of `gerstnerSurfacePos`. -/
@[simp, grind =]
theorem gerstnerSurfacePos_apply_zero (r G ω b t : ℝ) :
    gerstnerSurfacePos r G ω b t 0 = r * Real.cos (ω * t + G * b) + b := by rfl

/-- Vertical coordinate of `gerstnerSurfacePos`. -/
@[simp, grind =]
theorem gerstnerSurfacePos_apply_one (r G ω b t : ℝ) :
    gerstnerSurfacePos r G ω b t 1 = r * Real.sin (ω * t + G * b) := by
  simp [gerstnerSurfacePos_def]

/-- `gerstnerSurfacePos r G ω b` is $C^\infty$ in time $t$. -/
theorem contDiff_gerstnerSurfacePos (r G ω b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gerstnerSurfacePos r G ω b) := by
  have heq : gerstnerSurfacePos r G ω b =
      fun t ↦ !₂[r * Real.cos (ω * t + G * b) + b, r * Real.sin (ω * t + G * b)] := by
    ext t i
    fin_cases i <;> simp
  rw [heq]
  exact contDiff_vec2
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_phase_linear ω (G * b)))).add
      contDiff_const)
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_phase_linear ω (G * b))))

/-! ### Section 3: Phillips Dots, Constant-Phase Front, and Velocities -/

/-- Emma Phillips' lattice particle at integer grid indices `(u, v)` with orbit radius `1 / m` and
phase angle `ω * t + G * u + G * v`. -/
noncomputable def phillipsDotPos (m G ω : ℝ) (u v : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / m) * Real.cos (ω * t + G * u + G * v) + u,
    (1 / m) * Real.sin (ω * t + G * u + G * v) + v]

/-- Definitional expansion of `phillipsDotPos`. -/
theorem phillipsDotPos_def (m G ω : ℝ) (u v : ℤ) (t : ℝ) :
    phillipsDotPos m G ω u v t =
      !₂[(1 / m) * Real.cos (ω * t + G * u + G * v) + u,
        (1 / m) * Real.sin (ω * t + G * u + G * v) + v] := by rfl

/-- Horizontal coordinate of `phillipsDotPos`. -/
@[simp, grind =]
theorem phillipsDotPos_apply_zero (m G ω : ℝ) (u v : ℤ) (t : ℝ) :
    phillipsDotPos m G ω u v t 0 = (1 / m) * Real.cos (ω * t + G * u + G * v) + u := by rfl

/-- Vertical coordinate of `phillipsDotPos`. -/
@[simp, grind =]
theorem phillipsDotPos_apply_one (m G ω : ℝ) (u v : ℤ) (t : ℝ) :
    phillipsDotPos m G ω u v t 1 = (1 / m) * Real.sin (ω * t + G * u + G * v) + v := by rfl

/-- At `v = 0`, Phillips' lattice particle coincides with the surface Gerstner particle of radius
`1 / m` at `u`. -/
theorem phillipsDotPos_zero_eq (m G ω : ℝ) (u : ℤ) (t : ℝ) :
    phillipsDotPos m G ω u 0 t = gerstnerSurfacePos (1 / m) G ω u t := by
  ext i
  fin_cases i <;> simp

/-- In the 2D Phillips lattice, dots with phase `ω * t + G * u + G * v = c` lie on the diagonal
`u + v = (c - ω * t) / G`, which shifts in the direction of decreasing `u + v` (decreasing `x`
and `z`) as `t` increases for `ω > 0` and `G > 0` (Figure 3). -/
theorem phillipsDotPos_phase_diag {G ω c t : ℝ} {u v : ℤ}
    (hG : G ≠ 0) (hθ : ω * t + G * u + G * v = c) :
    (u : ℝ) + (v : ℝ) = (c - ω * t) / G := by
  field_simp [hG]
  linarith

/-- The Phillips square lattice `[-6, 6] ∩ ℤ` × `[-6, 6] ∩ ℤ` consists of `13 × 13 = 169` dots. -/
theorem phillipsLattice_card :
    Fintype.card (Set.Icc (-6 : ℤ) 6 × Set.Icc (-6 : ℤ) 6) = 169 := by
  rw [Fintype.card_prod]
  have h : Fintype.card (Set.Icc (-6 : ℤ) 6) = 13 := by
    have h1 : (Fintype.card (Set.Icc (-6 : ℤ) 6) : ℤ) = 6 + 1 - (-6) :=
      Int.card_fintype_Icc_of_le (-6) 6 (by omega)
    omega
  rw [h]

/-- Time derivative of a Phillips lattice particle `phillipsDotPos`. -/
theorem hasDerivAt_phillipsDotPos (m G ω : ℝ) (u v : ℤ) (t : ℝ) :
    HasDerivAt (phillipsDotPos m G ω u v)
      !₂[-(ω / m) * Real.sin (ω * t + G * u + G * v),
        (ω / m) * Real.cos (ω * t + G * u + G * v)] t := by
  have heq : phillipsDotPos m G ω u v =
      fun s ↦ !₂[(1 / m) * Real.cos (ω * s + (G * u + G * v)) + u,
        (1 / m) * Real.sin (ω * s + (G * u + G * v)) + v] := by
    ext s i
    fin_cases i <;> simp [add_assoc]
  rw [heq]
  have hθ := hasDerivAt_phase_linear ω (G * u + G * v) t
  have hx : HasDerivAt (fun s ↦ (1 / m) * Real.cos (ω * s + (G * u + G * v)) + u)
      (-(ω / m) * Real.sin (ω * t + G * u + G * v)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + (G * u + G * v))).comp t hθ).const_mul (1 / m)
    exact (hc.add_const (u : ℝ)).congr_deriv (by rw [← add_assoc]; ring)
  have hz : HasDerivAt (fun s ↦ (1 / m) * Real.sin (ω * s + (G * u + G * v)) + v)
      ((ω / m) * Real.cos (ω * t + G * u + G * v)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + (G * u + G * v))).comp t hθ).const_mul (1 / m)
    exact (hs.add_const (v : ℝ)).congr_deriv (by rw [← add_assoc]; ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by ext i; fin_cases i <;> simp)

/-- Every Phillips lattice particle moves at constant speed `|ω / m|`. -/
theorem norm_deriv_phillipsDotPos (m G ω : ℝ) (u v : ℤ) (t : ℝ) :
    ‖deriv (phillipsDotPos m G ω u v) t‖ = |ω / m| := by
  rw [(hasDerivAt_phillipsDotPos m G ω u v t).deriv]
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have hsc := Real.sin_sq_add_cos_sq (ω * t + G * u + G * v)
  linear_combination (ω / m) ^ 2 * hsc

/-- For `0 < G` and `0 < ω`, a constant-phase diagonal in the Phillips lattice moves strictly in
the direction of decreasing `u + v` as time increases; along any fixed row (`v₁ = v₂`) the
horizontal position strictly decreases, and along any fixed column (`u₁ = u₂`) the vertical
position strictly decreases. -/
theorem phillipsDotPos_wave_propagation {m G ω c t₁ t₂ : ℝ} {u₁ v₁ u₂ v₂ : ℤ}
    (hG : 0 < G) (hω : 0 < ω) (ht : t₁ < t₂)
    (hθ₁ : ω * t₁ + G * u₁ + G * v₁ = c) (hθ₂ : ω * t₂ + G * u₂ + G * v₂ = c) :
    (u₂ : ℝ) + v₂ < (u₁ : ℝ) + v₁ ∧
      (v₁ = v₂ → phillipsDotPos m G ω u₂ v₁ t₂ 0 < phillipsDotPos m G ω u₁ v₁ t₁ 0) ∧
      (u₁ = u₂ → phillipsDotPos m G ω u₁ v₂ t₂ 1 < phillipsDotPos m G ω u₁ v₁ t₁ 1) := by
  have hd₁ : (u₁ : ℝ) + v₁ = (c - ω * t₁) / G := phillipsDotPos_phase_diag hG.ne' hθ₁
  have hd₂ : (u₂ : ℝ) + v₂ = (c - ω * t₂) / G := phillipsDotPos_phase_diag hG.ne' hθ₂
  have hsum : (u₂ : ℝ) + v₂ < (u₁ : ℝ) + v₁ := by
    rw [hd₁, hd₂]
    exact div_lt_div_of_pos_right (by nlinarith) hG
  refine ⟨hsum, ?_, ?_⟩
  · intro hv
    subst hv
    simp only [phillipsDotPos_apply_zero, hθ₁, hθ₂]
    linarith
  · intro hu
    subst hu
    simp only [phillipsDotPos_apply_one, hθ₁, hθ₂]
    linarith

/-- Orbit center `b(t) = (c - ω t) / G` of the surface particle whose phase at time `t` equals
`c`. -/
noncomputable def phaseCenter (G ω c t : ℝ) : ℝ := (c - ω * t) / G

/-- Definitional expansion of `phaseCenter`. -/
theorem phaseCenter_def (G ω c t : ℝ) : phaseCenter G ω c t = (c - ω * t) / G := by rfl

/-- Evaluation of `phaseCenter`. -/
@[simp, grind =]
theorem phaseCenter_apply (G ω c t : ℝ) : phaseCenter G ω c t = (c - ω * t) / G := by rfl

/-- Position `(x, z)` of the constant-phase front point `P` where `θ = c` at time `t`:
`x = r cos c + (c - ω t) / G` and `z = r sin c`. -/
noncomputable def phaseFrontPos (r G ω c t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos c + phaseCenter G ω c t, r * Real.sin c]

/-- Definitional expansion of `phaseFrontPos`. -/
theorem phaseFrontPos_def (r G ω c t : ℝ) :
    phaseFrontPos r G ω c t =
      !₂[r * Real.cos c + phaseCenter G ω c t, r * Real.sin c] := by rfl

/-- Horizontal coordinate of `phaseFrontPos`. -/
@[simp, grind =]
theorem phaseFrontPos_apply_zero (r G ω c t : ℝ) :
    phaseFrontPos r G ω c t 0 = r * Real.cos c + (c - ω * t) / G := by rfl

/-- Vertical coordinate of `phaseFrontPos`. -/
@[simp, grind =]
theorem phaseFrontPos_apply_one (r G ω c t : ℝ) :
    phaseFrontPos r G ω c t 1 = r * Real.sin c := by rfl

/-- The particle orbiting `(b, 0)` coincides with the constant-phase point `P` at phase `c`
whenever `ω * t + G * b = c` and `G ≠ 0` (since then `b = phaseCenter G ω c t`). -/
theorem gerstnerSurfacePos_eq_phaseFrontPos_of_phase {r G ω b c t : ℝ}
    (hG : G ≠ 0) (hθ : gerstnerPhase ω G b t = c) :
    gerstnerSurfacePos r G ω b t = phaseFrontPos r G ω c t := by
  have hb : b = phaseCenter G ω c t := by
    rw [phaseCenter_apply, ← hθ, gerstnerPhase_apply]
    field_simp [hG]
    ring
  ext i
  fin_cases i
  · simp [hb, show ω * t + G * ((c - ω * t) / G) = c by field_simp [hG]; ring]
  · simp [show ω * t + G * b = c from hθ]

/-- In the non-self-intersecting regime `r * G ≤ 1` (with `0 < r` and `0 < G`), the surface
particle orbiting `(b, 0)` coincides with the constant-phase point `phaseFrontPos r G ω c t`
if and only if its phase equals `c`. -/
theorem gerstnerSurfacePos_eq_phaseFrontPos_iff_of_le_one {r G ω b c t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G ≤ 1) :
    gerstnerSurfacePos r G ω b t = phaseFrontPos r G ω c t ↔ gerstnerPhase ω G b t = c := by
  refine ⟨fun h ↦ ?_, gerstnerSurfacePos_eq_phaseFrontPos_of_phase hG.ne'⟩
  by_contra hne
  set θ := gerstnerPhase ω G b t
  have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp only [gerstnerSurfacePos_apply_zero, phaseFrontPos_apply_zero] at hx
  have hθc : θ - c = r * G * (Real.cos c - Real.cos θ) := by
    have hmul : G * (r * Real.cos θ + b) = G * (r * Real.cos c + (c - ω * t) / G) :=
      congr_arg (G * ·) hx
    have hdiv : G * ((c - ω * t) / G) = c - ω * t := mul_div_cancel₀ _ hG.ne'
    have hθdef : θ = ω * t + G * b := rfl
    linarith [mul_add G (r * Real.cos c) ((c - ω * t) / G), hmul, hdiv, hθdef]
  have hcos : Real.cos c - Real.cos θ =
      2 * Real.sin ((c + θ) / 2) * Real.sin ((θ - c) / 2) := by
    have hsub := Real.cos_sub_cos c θ
    have hneg : (c - θ) / 2 = -((θ - c) / 2) := by ring
    rw [hneg, Real.sin_neg] at hsub
    linarith
  have hhalf_ne : (θ - c) / 2 ≠ 0 := by
    intro h0
    apply hne
    linarith
  have hsin_lt : |Real.sin ((θ - c) / 2)| < |(θ - c) / 2| := Real.abs_sin_lt_abs hhalf_ne
  have hsin_le : |Real.sin ((c + θ) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hrG_nonneg : 0 ≤ r * G := by positivity
  have habs : |θ - c| =
      (r * G) * 2 * |Real.sin ((c + θ) / 2)| * |Real.sin ((θ - c) / 2)| := by
    conv_lhs => rw [hθc, hcos]
    simp only [abs_mul, abs_of_nonneg hrG_nonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hle1 : (r * G) * |Real.sin ((c + θ) / 2)| ≤ 1 := by
    calc (r * G) * |Real.sin ((c + θ) / 2)| ≤ (r * G) * 1 :=
          mul_le_mul_of_nonneg_left hsin_le hrG_nonneg
      _ = r * G := mul_one _
      _ ≤ 1 := hrG
  have hlt : |θ - c| < |θ - c| := by
    have h2 : 2 * |(θ - c) / 2| = |θ - c| := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    calc |θ - c|
        = 2 * ((r * G) * |Real.sin ((c + θ) / 2)|) * |Real.sin ((θ - c) / 2)| := by
          linarith [habs]
      _ ≤ 2 * 1 * |Real.sin ((θ - c) / 2)| := by
          have hsn : 0 ≤ |Real.sin ((θ - c) / 2)| := abs_nonneg _
          nlinarith
      _ < 2 * |(θ - c) / 2| := by linarith
      _ = |θ - c| := h2
  exact lt_irrefl _ hlt

/-- The constant-phase front `P` satisfies `G * z + G * x = G * r * cos c + G * r * sin c + c - ω t`
whenever `G ≠ 0`. -/
theorem phaseFrontPos_line_eq {r G ω c t : ℝ} (hG : G ≠ 0) :
    G * phaseFrontPos r G ω c t 1 + G * phaseFrontPos r G ω c t 0 =
      G * r * Real.cos c + G * r * Real.sin c + c - ω * t := by
  simp only [phaseFrontPos_apply_zero, phaseFrontPos_apply_one]
  field_simp [hG]
  ring

/-- Wave phase velocity vector `P = (-ω / G, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wavePhaseVelocity (G ω : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-ω / G, 0]

/-- Definitional expansion of `wavePhaseVelocity`. -/
theorem wavePhaseVelocity_def (G ω : ℝ) :
    wavePhaseVelocity G ω = !₂[-ω / G, 0] := by rfl

/-- Horizontal component of `wavePhaseVelocity`. -/
@[simp, grind =]
theorem wavePhaseVelocity_apply_zero (G ω : ℝ) :
    wavePhaseVelocity G ω 0 = -ω / G := by rfl

/-- Vertical component of `wavePhaseVelocity`. -/
@[simp, grind =]
theorem wavePhaseVelocity_apply_one (G ω : ℝ) :
    wavePhaseVelocity G ω 1 = 0 := by rfl

/-- Speed of the constant-phase front: `‖P‖ = |ω / G|`. -/
theorem norm_wavePhaseVelocity (G ω : ℝ) : ‖wavePhaseVelocity G ω‖ = |ω / G| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, div_pow]

/-- Time derivative of the constant-phase front position `phaseFrontPos`:
`dP/dt = (-ω / G, 0) = wavePhaseVelocity G ω` (independent of `c`), and `dx/dt + dz/dt = -ω / G`. -/
theorem hasDerivAt_phaseFrontPos (r G ω c t : ℝ) :
    HasDerivAt (phaseFrontPos r G ω c) (wavePhaseVelocity G ω) t := by
  have heq : phaseFrontPos r G ω c =
      fun s ↦ !₂[r * Real.cos c + (c - ω * s) / G, r * Real.sin c] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hx : HasDerivAt (fun s ↦ r * Real.cos c + (c - ω * s) / G) (-ω / G) t := by
    have h1 : HasDerivAt (fun s ↦ c - ω * s) (0 - ω * 1) t :=
      (hasDerivAt_const t c).sub ((hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun s ↦ (c - ω * s) / G) ((0 - ω * 1) / G) t := h1.div_const G
    exact (h2.const_add (r * Real.cos c)).congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx (hasDerivAt_const t (r * Real.sin c))).congr_deriv (by
    ext i; fin_cases i <;> simp)

/-- Instantaneous velocity vector `D = (-r ω sin θ, r ω cos θ)` of a surface fluid particle in
the fixed reference frame. -/
noncomputable def particleVelocity (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-r * ω * Real.sin (gerstnerPhase ω G b t), r * ω * Real.cos (gerstnerPhase ω G b t)]

/-- Definitional expansion of `particleVelocity`. -/
theorem particleVelocity_def (r G ω b t : ℝ) :
    particleVelocity r G ω b t =
      !₂[-r * ω * Real.sin (gerstnerPhase ω G b t),
        r * ω * Real.cos (gerstnerPhase ω G b t)] := by rfl

/-- Horizontal component of `particleVelocity`. -/
@[simp, grind =]
theorem particleVelocity_apply_zero (r G ω b t : ℝ) :
    particleVelocity r G ω b t 0 = -r * ω * Real.sin (ω * t + G * b) := by rfl

/-- Vertical component of `particleVelocity`. -/
@[simp, grind =]
theorem particleVelocity_apply_one (r G ω b t : ℝ) :
    particleVelocity r G ω b t 1 = r * ω * Real.cos (ω * t + G * b) := by rfl

/-- `particleVelocity` is the exact time derivative of `gerstnerSurfacePos`. -/
theorem hasDerivAt_gerstnerSurfacePos (r G ω b t : ℝ) :
    HasDerivAt (gerstnerSurfacePos r G ω b) (particleVelocity r G ω b t) t := by
  have heq : gerstnerSurfacePos r G ω b =
      fun s ↦ !₂[r * Real.cos (ω * s + G * b) + b, r * Real.sin (ω * s + G * b)] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hθ := hasDerivAt_phase_linear ω (G * b) t
  have hx : HasDerivAt (fun s ↦ r * Real.cos (ω * s + G * b) + b)
      (-r * ω * Real.sin (ω * t + G * b)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + G * b)).comp t hθ).const_mul r
    exact (hc.add_const b).congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ r * Real.sin (ω * s + G * b))
      (r * ω * Real.cos (ω * t + G * b)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + G * b)).comp t hθ).const_mul r
    exact hs.congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by ext i; fin_cases i <;> simp)

/-- `deriv` form of `hasDerivAt_gerstnerSurfacePos`. -/
theorem deriv_gerstnerSurfacePos (r G ω b t : ℝ) :
    deriv (gerstnerSurfacePos r G ω b) t = particleVelocity r G ω b t :=
  (hasDerivAt_gerstnerSurfacePos r G ω b t).deriv

/-- Coordinate form of `particleVelocity`: `D = (-ω z, ω (x - b))`. -/
theorem particleVelocity_eq_coord_form (r G ω b t : ℝ) :
    particleVelocity r G ω b t =
      !₂[-ω * gerstnerSurfacePos r G ω b t 1, ω * (gerstnerSurfacePos r G ω b t 0 - b)] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Constant particle speed in the fixed frame: `‖D‖ = |r * ω|`. -/
theorem norm_particleVelocity (r G ω b t : ℝ) :
    ‖particleVelocity r G ω b t‖ = |r * ω| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [particleVelocity_apply_zero, particleVelocity_apply_one, Real.norm_eq_abs, sq_abs]
  calc (-r * ω * Real.sin (ω * t + G * b)) ^ 2 + (r * ω * Real.cos (ω * t + G * b)) ^ 2
      = (r * ω) ^ 2 * (Real.sin (ω * t + G * b) ^ 2 + Real.cos (ω * t + G * b) ^ 2) := by ring
    _ = (r * ω) ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = (r * ω) ^ 2 := by rw [mul_one]

/-- At a wave peak (`sin θ = 1`, `cos θ = 0`), `D = (-r ω, 0)` (moving in the wave direction). -/
theorem particleVelocity_at_peak {r G ω b t : ℝ} (hsin : Real.sin (ω * t + G * b) = 1)
    (hcos : Real.cos (ω * t + G * b) = 0) :
    particleVelocity r G ω b t = !₂[-r * ω, 0] := by
  ext i
  fin_cases i <;> simp [hsin, hcos]

/-- At a wave trough (`sin θ = -1`, `cos θ = 0`), `D = (r ω, 0)` (moving against the wave). -/
theorem particleVelocity_at_trough {r G ω b t : ℝ} (hsin : Real.sin (ω * t + G * b) = -1)
    (hcos : Real.cos (ω * t + G * b) = 0) :
    particleVelocity r G ω b t = !₂[r * ω, 0] := by
  ext i
  fin_cases i <;> simp [hsin, hcos]

/-- Wave-frame relative velocity `R = D - P`. -/
noncomputable def relVelocity (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  particleVelocity r G ω b t - wavePhaseVelocity G ω

/-- Definitional expansion of `relVelocity`. -/
theorem relVelocity_def (r G ω b t : ℝ) :
    relVelocity r G ω b t = particleVelocity r G ω b t - wavePhaseVelocity G ω := by rfl

/-- Explicit component form of `relVelocity`:
`R = (ω (1/G - r sin θ), ω (r cos θ))`. -/
@[simp, grind =]
theorem relVelocity_apply_zero (r G ω b t : ℝ) :
    relVelocity r G ω b t 0 = ω * (1 / G - r * Real.sin (ω * t + G * b)) := by
  rw [relVelocity_def]
  simp only [PiLp.sub_apply, particleVelocity_apply_zero, wavePhaseVelocity_apply_zero]
  ring

/-- Vertical component of `relVelocity`. -/
@[simp, grind =]
theorem relVelocity_apply_one (r G ω b t : ℝ) :
    relVelocity r G ω b t 1 = ω * (r * Real.cos (ω * t + G * b)) := by
  rw [relVelocity_def]
  simp only [PiLp.sub_apply, particleVelocity_apply_one, wavePhaseVelocity_apply_one]
  ring

/-- Explicit vector formula for `relVelocity` matching `\label{relvel}`. -/
theorem relVelocity_eq (r G ω b t : ℝ) :
    relVelocity r G ω b t =
      !₂[ω * (1 / G - r * Real.sin (ω * t + G * b)), ω * (r * Real.cos (ω * t + G * b))] := by
  ext i
  fin_cases i <;> simp

/-- For `0 < G` and `ω ≠ 0`, the horizontal components of `R` and `P` have opposite signs (`< 0`
product) at time `t` if and only if `1 / G - r * sin θ > 0`. -/
theorem horizSigns_opposite_iff {r G ω b t : ℝ} (hG : 0 < G) (hω : ω ≠ 0) :
    relVelocity r G ω b t 0 * wavePhaseVelocity G ω 0 < 0 ↔
      0 < 1 / G - r * Real.sin (ω * t + G * b) := by
  rw [relVelocity_apply_zero, wavePhaseVelocity_apply_zero]
  have hfac : (ω * (1 / G - r * Real.sin (ω * t + G * b))) * (-ω / G) =
      -(ω ^ 2 / G) * (1 / G - r * Real.sin (ω * t + G * b)) := by ring
  rw [hfac]
  have hpos : 0 < ω ^ 2 / G := div_pos (sq_pos_of_ne_zero hω) hG
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Remark (`Gerstnerarx.tex:3603-3674`): for `0 < r`, `0 < G`, `ω ≠ 0`, `R` flows strictly
opposite to `P` horizontally for all `t` (equivalently all phases) if and only if `r * G < 1`. -/
theorem horizSigns_opposite_all_theta_iff {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    (∀ t : ℝ, relVelocity r G ω b t 0 * wavePhaseVelocity G ω 0 < 0) ↔ r * G < 1 := by
  simp_rw [horizSigns_opposite_iff hG hω]
  constructor
  · intro h
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ω * t + G * b = Real.pi / 2 :=
      ⟨(Real.pi / 2 - G * b) / ω, by field_simp [hω]; ring⟩
    have hpt := h t
    rw [ht, Real.sin_pi_div_two, mul_one] at hpt
    exact (lt_div_iff₀ hG).mp (sub_pos.mp hpt)
  · intro hrG t
    have hlt : r * Real.sin (ω * t + G * b) < 1 / G := by
      have h1 : r * Real.sin (ω * t + G * b) ≤ r :=
        mul_le_of_le_one_right hr.le (Real.sin_le_one _)
      exact lt_of_le_of_lt h1 ((lt_div_iff₀ hG).mpr hrG)
    exact sub_pos.mpr hlt

/-- In the stable curtate regime (`0 < r`, `0 < G`, `0 < ω`, `r * G < 1`), the horizontal
component of the wave-frame relative velocity `R` is strictly positive at every time `t`. -/
theorem relVelocity_x_pos_of_curtate {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) (hrG : r * G < 1) :
    0 < relVelocity r G ω b t 0 := by
  have h : 0 < 1 / G - r * Real.sin (ω * t + G * b) :=
    (horizSigns_opposite_iff hG hω.ne').mp
      ((horizSigns_opposite_all_theta_iff (b := b) hr hG hω.ne').mpr hrG t)
  rw [relVelocity_apply_zero]
  exact mul_pos hω h

/-- Wave-frame relative speed:
`‖R‖ = |ω| * √(1 / G^2 - (2 / G) * r * sin θ + r^2)`. -/
theorem norm_relVelocity (r G ω b t : ℝ) :
    ‖relVelocity r G ω b t‖ =
      |ω| * Real.sqrt (1 / G ^ 2 - (2 / G) * r * Real.sin (ω * t + G * b) + r ^ 2) := by
  have hsq : (1 / G - r * Real.sin (ω * t + G * b)) ^ 2 +
      (r * Real.cos (ω * t + G * b)) ^ 2 =
      1 / G ^ 2 - (2 / G) * r * Real.sin (ω * t + G * b) + r ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
    linear_combination r ^ 2 * hsc
  have hrad : 0 ≤ 1 / G ^ 2 - (2 / G) * r * Real.sin (ω * t + G * b) + r ^ 2 := by
    rw [← hsq]
    positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, sq_abs, Real.sq_sqrt hrad]
  simp only [relVelocity_apply_zero, relVelocity_apply_one, Real.norm_eq_abs, sq_abs]
  have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
  linear_combination ω ^ 2 * r ^ 2 * hsc

/-- Negative correlation between wave-frame speed and vertical coordinate `z = r * sin θ`:
for `0 < G` and `ω ≠ 0`, a higher particle (`z₁ < z₂`) has strictly smaller relative speed. -/
theorem norm_relVelocity_strictAnti_in_height {r G ω b t₁ t₂ : ℝ}
    (hG : 0 < G) (hω : ω ≠ 0)
    (hz : gerstnerSurfacePos r G ω b t₁ 1 < gerstnerSurfacePos r G ω b t₂ 1) :
    ‖relVelocity r G ω b t₂‖ < ‖relVelocity r G ω b t₁‖ := by
  rw [norm_relVelocity, norm_relVelocity]
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hωpos
  · have hnonneg : 0 ≤ (1 / G - r * Real.sin (ω * t₂ + G * b)) ^ 2 +
        (r * Real.cos (ω * t₂ + G * b)) ^ 2 := by positivity
    have hsc := Real.sin_sq_add_cos_sq (ω * t₂ + G * b)
    linarith [hnonneg, show (1 / G - r * Real.sin (ω * t₂ + G * b)) ^ 2 +
        (r * Real.cos (ω * t₂ + G * b)) ^ 2 =
        1 / G ^ 2 - (2 / G) * r * Real.sin (ω * t₂ + G * b) + r ^ 2 by
      linear_combination r ^ 2 * hsc]
  · simp only [gerstnerSurfacePos_apply_one] at hz
    have h2G : 0 < 2 / G := div_pos zero_lt_two hG
    nlinarith

/-! ### Wave-Frame Integrated Trajectories -/

/-- General integrated trajectory in the wave frame starting at `(x₀, z₀)`
at `t = 0`:
`C₁ = x₀ - r cos(G b)`, `C₂ = z₀ - r sin(G b)`. -/
noncomputable def waveFramePos (r G ω x₀ z₀ b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos (ω * t + G * b) + (ω / G) * t + (x₀ - r * Real.cos (G * b)),
    r * Real.sin (ω * t + G * b) + (z₀ - r * Real.sin (G * b))]

/-- Definitional expansion of `waveFramePos`. -/
theorem waveFramePos_def (r G ω x₀ z₀ b t : ℝ) :
    waveFramePos r G ω x₀ z₀ b t =
      !₂[r * Real.cos (ω * t + G * b) + (ω / G) * t + (x₀ - r * Real.cos (G * b)),
        r * Real.sin (ω * t + G * b) + (z₀ - r * Real.sin (G * b))] := by rfl

/-- Horizontal coordinate of `waveFramePos`. -/
@[simp, grind =]
theorem waveFramePos_apply_zero (r G ω x₀ z₀ b t : ℝ) :
    waveFramePos r G ω x₀ z₀ b t 0 =
      r * Real.cos (ω * t + G * b) + (ω / G) * t + (x₀ - r * Real.cos (G * b)) := by rfl

/-- Vertical coordinate of `waveFramePos`. -/
@[simp, grind =]
theorem waveFramePos_apply_one (r G ω x₀ z₀ b t : ℝ) :
    waveFramePos r G ω x₀ z₀ b t 1 =
      r * Real.sin (ω * t + G * b) + (z₀ - r * Real.sin (G * b)) := by rfl

/-- At `t = 0`, `waveFramePos` evaluates to `(x₀, z₀)`. -/
@[simp, grind =]
theorem waveFramePos_at_zero (r G ω x₀ z₀ b : ℝ) :
    waveFramePos r G ω x₀ z₀ b 0 = !₂[x₀, z₀] := by
  ext i
  fin_cases i <;> simp

/-- `waveFramePos` differentiates to `relVelocity`. -/
theorem hasDerivAt_waveFramePos (r G ω x₀ z₀ b t : ℝ) :
    HasDerivAt (waveFramePos r G ω x₀ z₀ b) (relVelocity r G ω b t) t := by
  have heq : waveFramePos r G ω x₀ z₀ b =
      fun s ↦ !₂[r * Real.cos (ω * s + G * b) + (ω / G) * s + (x₀ - r * Real.cos (G * b)),
        r * Real.sin (ω * s + G * b) + (z₀ - r * Real.sin (G * b))] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hθ := hasDerivAt_phase_linear ω (G * b) t
  have hx1 : HasDerivAt (fun s ↦ r * Real.cos (ω * s + G * b))
      (-r * ω * Real.sin (ω * t + G * b)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + G * b)).comp t hθ).const_mul r
    exact hc.congr_deriv (by ring)
  have hx2 : HasDerivAt (fun s ↦ (ω / G) * s) (ω / G) t :=
    ((hasDerivAt_id t).const_mul (ω / G)).congr_deriv (by ring)
  have hx : HasDerivAt
      (fun s ↦ r * Real.cos (ω * s + G * b) + (ω / G) * s + (x₀ - r * Real.cos (G * b)))
      (ω * (1 / G - r * Real.sin (ω * t + G * b))) t :=
    ((hx1.add hx2).add_const (x₀ - r * Real.cos (G * b))).congr_deriv (by ring)
  have hz : HasDerivAt
      (fun s ↦ r * Real.sin (ω * s + G * b) + (z₀ - r * Real.sin (G * b)))
      (ω * (r * Real.cos (ω * t + G * b))) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + G * b)).comp t hθ).const_mul r
    exact (hs.add_const (z₀ - r * Real.sin (G * b))).congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by rw [relVelocity_eq])

/-- Galilean-shifted trajectory directly obtained from the surface orbit `gerstnerSurfacePos`:
`γ_R(t) = γ_D(t) - t • P`. -/
noncomputable def trochoidFromOrbit (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  gerstnerSurfacePos r G ω b t - t • wavePhaseVelocity G ω

/-- Definitional expansion of `trochoidFromOrbit`. -/
theorem trochoidFromOrbit_def (r G ω b t : ℝ) :
    trochoidFromOrbit r G ω b t =
      gerstnerSurfacePos r G ω b t - t • wavePhaseVelocity G ω := by rfl

/-- Horizontal coordinate of `trochoidFromOrbit`. -/
@[simp, grind =]
theorem trochoidFromOrbit_apply_zero (r G ω b t : ℝ) :
    trochoidFromOrbit r G ω b t 0 = r * Real.cos (ω * t + G * b) + (ω / G) * t + b := by
  rw [trochoidFromOrbit_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gerstnerSurfacePos_apply_zero,
    wavePhaseVelocity_apply_zero]
  ring

/-- Vertical coordinate of `trochoidFromOrbit`. -/
@[simp, grind =]
theorem trochoidFromOrbit_apply_one (r G ω b t : ℝ) :
    trochoidFromOrbit r G ω b t 1 = r * Real.sin (ω * t + G * b) := by
  rw [trochoidFromOrbit_def]
  simp

/-- `trochoidFromOrbit r G ω b` is $C^\infty$ in $t$. -/
theorem contDiff_trochoidFromOrbit (r G ω b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trochoidFromOrbit r G ω b) := by
  have heq : trochoidFromOrbit r G ω b =
      fun t ↦ gerstnerSurfacePos r G ω b t - t • wavePhaseVelocity G ω :=
    funext (trochoidFromOrbit_def r G ω b)
  rw [heq]
  exact (contDiff_gerstnerSurfacePos r G ω b).sub (contDiff_id.smul contDiff_const)

/-- `trochoidFromOrbit` has derivative `relVelocity`. -/
theorem hasDerivAt_trochoidFromOrbit (r G ω b t : ℝ) :
    HasDerivAt (trochoidFromOrbit r G ω b) (relVelocity r G ω b t) t := by
  have heq : trochoidFromOrbit r G ω b =
      waveFramePos r G ω (r * Real.cos (G * b) + b) (r * Real.sin (G * b)) b := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  exact hasDerivAt_waveFramePos r G ω (r * Real.cos (G * b) + b) (r * Real.sin (G * b)) b t

/-- `deriv` form of `hasDerivAt_trochoidFromOrbit`. -/
theorem deriv_trochoidFromOrbit (r G ω b t : ℝ) :
    deriv (trochoidFromOrbit r G ω b) t = relVelocity r G ω b t :=
  (hasDerivAt_trochoidFromOrbit r G ω b t).deriv

/-- Peak-centered trochoid parametrization:
`χ(t) = -r sin(ω t) + (ω / G) t + b`, `z(t) = r cos(ω t)` (corresponding to `G * b = π / 2`). -/
noncomputable def trochoidCurve (r G ω b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-r * Real.sin (ω * t) + (ω / G) * t + b, r * Real.cos (ω * t)]

/-- Definitional expansion of `trochoidCurve`. -/
theorem trochoidCurve_def (r G ω b t : ℝ) :
    trochoidCurve r G ω b t =
      !₂[-r * Real.sin (ω * t) + (ω / G) * t + b, r * Real.cos (ω * t)] := by rfl

/-- Horizontal coordinate of `trochoidCurve`. -/
@[simp, grind =]
theorem trochoidCurve_apply_zero (r G ω b t : ℝ) :
    trochoidCurve r G ω b t 0 = -r * Real.sin (ω * t) + (ω / G) * t + b := by rfl

/-- Vertical coordinate of `trochoidCurve`. -/
@[simp, grind =]
theorem trochoidCurve_apply_one (r G ω b t : ℝ) :
    trochoidCurve r G ω b t 1 = r * Real.cos (ω * t) := by rfl

/-- `trochoidCurve r G ω b` is $C^\infty$ in $t$. -/
theorem contDiff_trochoidCurve (r G ω b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trochoidCurve r G ω b) := by
  have heq : trochoidCurve r G ω b =
      fun t ↦ !₂[-r * Real.sin (ω * t) + (ω / G) * t + b, r * Real.cos (ω * t)] := by
    ext t i
    fin_cases i <;> simp
  rw [heq]
  exact contDiff_vec2
    (((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul contDiff_id)).add contDiff_const)
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- When `G * b = π / 2` (or `π / 2 + 2 k π`), `trochoidCurve` coincides with `trochoidFromOrbit`
and with `waveFramePos r G ω b r b`. -/
theorem trochoidCurve_eq_trochoidFromOrbit {r G ω b : ℝ} (hb : G * b = Real.pi / 2) (t : ℝ) :
    trochoidCurve r G ω b t = trochoidFromOrbit r G ω b t := by
  ext i
  fin_cases i
  · simp [hb, Real.cos_add_pi_div_two]
  · simp [hb, Real.sin_add_pi_div_two]

/-- Coincidence of `trochoidCurve` with `waveFramePos r G ω b r b` when `G * b = π / 2`. -/
theorem trochoidCurve_eq_waveFramePos {r G ω b : ℝ} (hb : G * b = Real.pi / 2) (t : ℝ) :
    trochoidCurve r G ω b t = waveFramePos r G ω b r b t := by
  ext i
  fin_cases i
  · simp [hb, Real.cos_add_pi_div_two]
  · simp [hb, Real.sin_add_pi_div_two]

/-- Derivative of `trochoidCurve`: `trochoidCurve' t = relVelocity r G ω b t` whenever
`G * b = π / 2`. -/
theorem hasDerivAt_trochoidCurve {r G ω b : ℝ} (hb : G * b = Real.pi / 2) (t : ℝ) :
    HasDerivAt (trochoidCurve r G ω b) (relVelocity r G ω b t) t := by
  have heq : trochoidCurve r G ω b = trochoidFromOrbit r G ω b :=
    funext (trochoidCurve_eq_trochoidFromOrbit hb)
  rw [heq]
  exact hasDerivAt_trochoidFromOrbit r G ω b t

/-- `deriv` of `trochoidCurve` directly in terms of `ω * t`:
`γ'(t) = (ω (1 / G - r cos(ω t)), -r ω sin(ω t))`. -/
theorem hasDerivAt_trochoidCurve_direct (r G ω b t : ℝ) :
    HasDerivAt (trochoidCurve r G ω b)
      !₂[ω * (1 / G - r * Real.cos (ω * t)), -r * ω * Real.sin (ω * t)] t := by
  have heq : trochoidCurve r G ω b =
      fun s ↦ !₂[-r * Real.sin (ω * s) + (ω / G) * s + b, r * Real.cos (ω * s)] := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  have hωt : HasDerivAt (fun s ↦ ω * s) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
  have hx : HasDerivAt (fun s ↦ -r * Real.sin (ω * s) + (ω / G) * s + b)
      (ω * (1 / G - r * Real.cos (ω * t))) t := by
    have h1 := ((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul (-r)
    have h2 : HasDerivAt (fun s ↦ (ω / G) * s) (ω / G) t :=
      ((hasDerivAt_id t).const_mul (ω / G)).congr_deriv (by ring)
    exact ((h1.add h2).add_const b).congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ r * Real.cos (ω * s)) (-r * ω * Real.sin (ω * t)) t := by
    have h1 := ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul r
    exact h1.congr_deriv (by ring)
  exact (hasDerivAt_vec2 hx hz).congr_deriv (by ext i; fin_cases i <;> simp)

/-- Direct `deriv` formula for `trochoidCurve`. -/
theorem deriv_trochoidCurve (r G ω b t : ℝ) :
    deriv (trochoidCurve r G ω b) t =
      !₂[ω * (1 / G - r * Real.cos (ω * t)), -r * ω * Real.sin (ω * t)] :=
  (hasDerivAt_trochoidCurve_direct r G ω b t).deriv

/-- Galilean shift relation (`Gerstnerarx.tex:11129` repair): when `G * b = π / 2`, the
wave-frame horizontal coordinate `χ` equals `x + ω * t / G`, not `x - ω * t / G`. -/
theorem trochoidCurve_zero_eq_fixed_add_shift {r G ω b : ℝ} (hb : G * b = Real.pi / 2) (t : ℝ) :
    trochoidCurve r G ω b t 0 = gerstnerSurfacePos r G ω b t 0 + ω * t / G := by
  rw [trochoidCurve_eq_trochoidFromOrbit hb, trochoidFromOrbit_apply_zero,
    gerstnerSurfacePos_apply_zero]
  ring

/-- Counterexample showing the prose sign slip `χ = x - ω t / G` (`Gerstnerarx.tex:11129`) fails
under standing parameters `r = 1/2, G = 1, ω = 1, b = π/2, t = 1`. -/
theorem trochoidCurve_zero_ne_fixed_sub_shift_counterexample :
    trochoidCurve (1 / 2) 1 1 (Real.pi / 2) 1 0 ≠
      gerstnerSurfacePos (1 / 2) 1 1 (Real.pi / 2) 1 0 - 1 * 1 / 1 := by
  rw [trochoidCurve_zero_eq_fixed_add_shift (by norm_num : (1 : ℝ) * (Real.pi / 2) = Real.pi / 2)]
  intro h
  linarith

/-! ### Section 3: Lower Half Width and Adjacent-Dot Clustering -/

/-- When `0 < r`, `0 < G`, `r * G < 1`, and `0 < ω`, the horizontal displacement over the upper
half-cycle `[-π / (2 * ω), π / (2 * ω)]` is positive and strictly smaller than that over the lower
half-cycle `[π / (2 * ω), 3 * π / (2 * ω)]`: the lower half of a stable trochoidal wave is
strictly wider than its upper half (`Gerstnerarx.tex:3880-3947`). -/
theorem trochoid_lower_half_wider_than_upper_half {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : 0 < ω) :
    0 < trochoidCurve r G ω b (Real.pi / (2 * ω)) 0 -
        trochoidCurve r G ω b (-Real.pi / (2 * ω)) 0 ∧
      trochoidCurve r G ω b (Real.pi / (2 * ω)) 0 -
          trochoidCurve r G ω b (-Real.pi / (2 * ω)) 0 <
        trochoidCurve r G ω b (3 * Real.pi / (2 * ω)) 0 -
          trochoidCurve r G ω b (Real.pi / (2 * ω)) 0 := by
  have h1 : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω.ne']
  have h2 : ω * (-Real.pi / (2 * ω)) = -(Real.pi / 2) := by field_simp [hω.ne']
  have h3 : ω * (3 * Real.pi / (2 * ω)) = 3 * Real.pi / 2 := by field_simp [hω.ne']
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hpi1 : ω / G * (3 * Real.pi / (2 * ω)) - ω / G * (Real.pi / (2 * ω)) = Real.pi / G := by
    field_simp [hω.ne', hG.ne']
    ring
  have hpi2 : ω / G * (Real.pi / (2 * ω)) - ω / G * (-Real.pi / (2 * ω)) = Real.pi / G := by
    field_simp [hω.ne', hG.ne']
    ring
  simp only [trochoidCurve_apply_zero, h1, h2, h3, Real.sin_pi_div_two, Real.sin_neg, hsin3]
  have hupper : -r * 1 + ω / G * (Real.pi / (2 * ω)) + b -
      (-r * -1 + ω / G * (-Real.pi / (2 * ω)) + b) = Real.pi / G - 2 * r := by
    linarith [hpi2]
  have hlower : -r * -1 + ω / G * (3 * Real.pi / (2 * ω)) + b -
      (-r * 1 + ω / G * (Real.pi / (2 * ω)) + b) = Real.pi / G + 2 * r := by
    linarith [hpi1]
  rw [hupper, hlower]
  have hpi_gt_two : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hr_lt : r < 1 / G := (lt_div_iff₀ hG).mpr hrG
  have h2r_lt : 2 * r < Real.pi / G := by
    have h2G : (2 : ℝ) / G < Real.pi / G := div_lt_div_of_pos_right hpi_gt_two hG
    have h2rG : 2 * r < 2 / G := by
      have : 2 * (1 / G) = 2 / G := by ring
      linarith
    exact h2rG.trans h2G
  exact ⟨sub_pos.mpr h2r_lt, by linarith⟩

/-- Squared Euclidean distance between the Phillips surface particle orbiting `(b, 0)` and the
adjacent particle orbiting `(b + δ, 0)` (for `δ = ±1` in Section 3). -/
noncomputable def surfacePairDistSq (r G ω b δ t : ℝ) : ℝ :=
  dist (gerstnerSurfacePos r G ω b t) (gerstnerSurfacePos r G ω (b + δ) t) ^ 2

/-- Closed-form identity for `surfacePairDistSq`:
`‖p_{b+δ}(t) - p_b(t)‖² = δ² - 4 r δ sin(θ + G δ / 2) sin(G δ / 2) + 4 r² sin²(G δ / 2)`. -/
theorem surfacePairDistSq_eq (r G ω b δ t : ℝ) :
    surfacePairDistSq r G ω b δ t =
      δ ^ 2 - 4 * r * δ * Real.sin (ω * t + G * b + G * δ / 2) * Real.sin (G * δ / 2) +
        4 * r ^ 2 * Real.sin (G * δ / 2) ^ 2 := by
  rw [surfacePairDistSq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, gerstnerSurfacePos_apply_zero, gerstnerSurfacePos_apply_one,
    Real.norm_eq_abs, sq_abs]
  set θ := ω * t + G * b
  have harg : ω * t + G * (b + δ) = θ + G * δ := by ring
  rw [harg]
  have hcos : Real.cos θ - Real.cos (θ + G * δ) =
      2 * Real.sin (θ + G * δ / 2) * Real.sin (G * δ / 2) := by
    have h := Real.cos_sub_cos θ (θ + G * δ)
    have h1 : (θ + (θ + G * δ)) / 2 = θ + G * δ / 2 := by ring
    have h2 : (θ - (θ + G * δ)) / 2 = -(G * δ / 2) := by ring
    rw [h1, h2, Real.sin_neg] at h
    linarith
  have hsin : Real.sin θ - Real.sin (θ + G * δ) =
      -2 * Real.cos (θ + G * δ / 2) * Real.sin (G * δ / 2) := by
    have h := Real.sin_sub_sin θ (θ + G * δ)
    have h1 : (θ - (θ + G * δ)) / 2 = -(G * δ / 2) := by ring
    have h2 : (θ + (θ + G * δ)) / 2 = θ + G * δ / 2 := by ring
    rw [h1, h2, Real.sin_neg] at h
    linarith
  have hx : (r * Real.cos θ + b) - (r * Real.cos (θ + G * δ) + (b + δ)) =
      2 * r * Real.sin (θ + G * δ / 2) * Real.sin (G * δ / 2) - δ := by
    calc (r * Real.cos θ + b) - (r * Real.cos (θ + G * δ) + (b + δ))
        = r * (Real.cos θ - Real.cos (θ + G * δ)) - δ := by ring
      _ = 2 * r * Real.sin (θ + G * δ / 2) * Real.sin (G * δ / 2) - δ := by rw [hcos]; ring
  have hz : r * Real.sin θ - r * Real.sin (θ + G * δ) =
      -2 * r * Real.cos (θ + G * δ / 2) * Real.sin (G * δ / 2) := by
    calc r * Real.sin θ - r * Real.sin (θ + G * δ)
        = r * (Real.sin θ - Real.sin (θ + G * δ)) := by ring
      _ = -2 * r * Real.cos (θ + G * δ / 2) * Real.sin (G * δ / 2) := by rw [hsin]; ring
  rw [hx, hz]
  have hsc := Real.sin_sq_add_cos_sq (θ + G * δ / 2)
  linear_combination 4 * r ^ 2 * Real.sin (G * δ / 2) ^ 2 * hsc

/-- Repair of `Gerstnerarx.tex:4524-4553`: when `0 < r` and `0 < Real.sin G` (e.g. `0 < G < π`,
sampling more than two dots per wavelength as in Figure 2), dot `D` at peak phase `θ ≡ π / 2`
is strictly closer to both neighbours orbiting `(b ± 1, 0)` than at trough phase `θ ≡ 3π / 2`. -/
theorem phillipsNeighborDistSq_peak_lt_trough {r G ω b t₁ t₂ : ℝ} {q₁ q₂ : ℤ}
    (hr : 0 < r) (hsinG : 0 < Real.sin G)
    (ht₁ : ω * t₁ + G * b = Real.pi / 2 + 2 * Real.pi * q₁)
    (ht₂ : ω * t₂ + G * b = 3 * Real.pi / 2 + 2 * Real.pi * q₂) :
    (surfacePairDistSq r G ω b 1 t₁ < surfacePairDistSq r G ω b 1 t₂) ∧
      (surfacePairDistSq r G ω b (-1) t₁ < surfacePairDistSq r G ω b (-1) t₂) := by
  have hsin_eq : ∀ s : ℝ, Real.sin (Real.pi / 2 + 2 * Real.pi * q₁ + s) = Real.cos s := by
    intro s
    have hper : Real.pi / 2 + 2 * Real.pi * q₁ + s = (Real.pi / 2 + s) + q₁ * (2 * Real.pi) := by
      ring
    rw [hper, Real.sin_add_int_mul_two_pi, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  have hsin_eq2 : ∀ s : ℝ, Real.sin (3 * Real.pi / 2 + 2 * Real.pi * q₂ + s) = -Real.cos s := by
    intro s
    have hper : 3 * Real.pi / 2 + 2 * Real.pi * q₂ + s =
        ((Real.pi / 2 + s) + Real.pi) + q₂ * (2 * Real.pi) := by ring
    rw [hper, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2),
      Real.sin_add_pi_div_two]
  have hsin2 : 2 * Real.sin (G / 2) * Real.cos (G / 2) = Real.sin G := by
    simpa [Real.sin_two_mul, show (2 : ℝ) * (G / 2) = G by ring] using
      (Real.sin_two_mul (G / 2)).symm
  constructor
  · rw [surfacePairDistSq_eq, surfacePairDistSq_eq, ht₁, ht₂]
    have hG1 : G * 1 / 2 = G / 2 := by ring
    rw [hG1, hsin_eq (G / 2), hsin_eq2 (G / 2)]
    linarith [mul_pos (by positivity : (0 : ℝ) < 4 * r) hsinG,
      show (1 ^ 2 - 4 * r * 1 * (-Real.cos (G / 2)) * Real.sin (G / 2) +
          4 * r ^ 2 * Real.sin (G / 2) ^ 2) -
        (1 ^ 2 - 4 * r * 1 * Real.cos (G / 2) * Real.sin (G / 2) +
          4 * r ^ 2 * Real.sin (G / 2) ^ 2) = 4 * r * Real.sin G by
      linear_combination 4 * r * hsin2]
  · rw [surfacePairDistSq_eq, surfacePairDistSq_eq, ht₁, ht₂]
    have hG2 : G * (-1) / 2 = -(G / 2) := by ring
    rw [hG2, hsin_eq (-(G / 2)), hsin_eq2 (-(G / 2)), Real.sin_neg, Real.cos_neg]
    linarith [mul_pos (by positivity : (0 : ℝ) < 4 * r) hsinG,
      show ((-1) ^ 2 - 4 * r * (-1) * (-Real.cos (G / 2)) * (-Real.sin (G / 2)) +
          4 * r ^ 2 * (-Real.sin (G / 2)) ^ 2) -
        ((-1) ^ 2 - 4 * r * (-1) * Real.cos (G / 2) * (-Real.sin (G / 2)) +
          4 * r ^ 2 * (-Real.sin (G / 2)) ^ 2) = 4 * r * Real.sin G by
      linear_combination 4 * r * hsin2]

/-- Sharp iff characterization of adjacent-dot peak vs. trough closeness: for `0 < r`, dot `D` at
peak phase `θ ≡ π / 2` is strictly closer to both neighbours `(b ± 1, 0)` than at trough phase
`θ ≡ 3π / 2` if and only if `0 < Real.sin G`. -/
theorem phillipsNeighborDistSq_peak_lt_trough_iff {r G ω b t₁ t₂ : ℝ} {q₁ q₂ : ℤ}
    (hr : 0 < r)
    (ht₁ : ω * t₁ + G * b = Real.pi / 2 + 2 * Real.pi * q₁)
    (ht₂ : ω * t₂ + G * b = 3 * Real.pi / 2 + 2 * Real.pi * q₂) :
    (surfacePairDistSq r G ω b 1 t₁ < surfacePairDistSq r G ω b 1 t₂ ∧
      surfacePairDistSq r G ω b (-1) t₁ < surfacePairDistSq r G ω b (-1) t₂) ↔
      0 < Real.sin G := by
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun hsinG ↦ phillipsNeighborDistSq_peak_lt_trough hr hsinG ht₁ ht₂⟩
  have hsin_eq : Real.sin (Real.pi / 2 + 2 * Real.pi * q₁ + G / 2) = Real.cos (G / 2) := by
    have hper : Real.pi / 2 + 2 * Real.pi * q₁ + G / 2 =
        (Real.pi / 2 + G / 2) + q₁ * (2 * Real.pi) := by ring
    rw [hper, Real.sin_add_int_mul_two_pi, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  have hsin_eq2 : Real.sin (3 * Real.pi / 2 + 2 * Real.pi * q₂ + G / 2) = -Real.cos (G / 2) := by
    have hper : 3 * Real.pi / 2 + 2 * Real.pi * q₂ + G / 2 =
        ((Real.pi / 2 + G / 2) + Real.pi) + q₂ * (2 * Real.pi) := by ring
    rw [hper, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2),
      Real.sin_add_pi_div_two]
  have hsin2 : 2 * Real.sin (G / 2) * Real.cos (G / 2) = Real.sin G := by
    simpa [Real.sin_two_mul, show (2 : ℝ) * (G / 2) = G by ring] using
      (Real.sin_two_mul (G / 2)).symm
  rw [surfacePairDistSq_eq, surfacePairDistSq_eq, ht₁, ht₂] at h1
  have hG1 : G * 1 / 2 = G / 2 := by ring
  rw [hG1, hsin_eq, hsin_eq2] at h1
  have hdiff : 0 < 4 * r * Real.sin G := by
    linarith [h1,
      show (1 ^ 2 - 4 * r * 1 * (-Real.cos (G / 2)) * Real.sin (G / 2) +
          4 * r ^ 2 * Real.sin (G / 2) ^ 2) -
        (1 ^ 2 - 4 * r * 1 * Real.cos (G / 2) * Real.sin (G / 2) +
          4 * r ^ 2 * Real.sin (G / 2) ^ 2) = 4 * r * Real.sin G by
      linear_combination 4 * r * hsin2]
  nlinarith

/-- Counterexample showing `Gerstnerarx.tex:4524-4553` can fail when `Real.sin G < 0` even in
the stable curtate regime `r * G < 1`: for `r = 1 / 10`, `G = 3 * π / 2`, `ω = 1`, `b = 0`,
`r * G = 3 * π / 20 < 1`, yet at `θ = π / 2` dot `D` is strictly farther from `(±1, 0)` than
at `θ = 3 * π / 2`. -/
theorem phillipsNeighborDistSq_peak_gt_trough_counterexample :
    let r : ℝ := 1 / 10
    let G : ℝ := 3 * Real.pi / 2
    r * G < 1 ∧
      surfacePairDistSq r G 1 0 1 (3 * Real.pi / 2) <
        surfacePairDistSq r G 1 0 1 (Real.pi / 2) := by
  intro r G
  refine ⟨?_, ?_⟩
  · have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [r, G]
    linarith
  · rw [surfacePairDistSq_eq, surfacePairDistSq_eq]
    have h1 : 1 * (Real.pi / 2) + G * 0 + G * 1 / 2 = 5 * Real.pi / 4 := by
      dsimp only [G]; ring
    have h2 : 1 * (3 * Real.pi / 2) + G * 0 + G * 1 / 2 = 9 * Real.pi / 4 := by
      dsimp only [G]; ring
    have hG2 : G * 1 / 2 = 3 * Real.pi / 4 := by dsimp only [G]; ring
    rw [h1, h2, hG2]
    have hs5 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_four]
    have hs9 : Real.sin (9 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (9 * Real.pi / 4 : ℝ) = Real.pi / 4 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_div_four]
    have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    rw [hs5, hs9, hs3]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp only [r]
    nlinarith [hsq]

end Papers.arxiv_2512_05353
