module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H.
   Bell, Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for
   Autonomous Vehicles", arXiv:2508.06404, https://arxiv.org/abs/2508.06404v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdullah Zareh Andaryan, Michael G. H. Bell,
Mohsen Ramezani, Glenn Geers, "V*: An Efficient Motion Planning Algorithm for Autonomous
Vehicles", arXiv:2508.06404 (v1), https://arxiv.org/abs/2508.06404v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2508_06404/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core State-Space and Safety-Zone Definitions for V*

This module defines the shared Euclidean planar vector constructor, the five-dimensional
space-time-velocity lattice state `(x, y, θ, v, t)` with stationary waiting transitions, static
circular and moving elliptical obstacle safety zones, and velocity-bounded step predicates for
the V* motion planning algorithm of Andaryan, Bell, Ramezani, and Geers (`arXiv:2508.06404v1`).

## Main declarations

* `Papers.arxiv_2508_06404.planarVec`: planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2508_06404.VStarNode`: a node `(x, y, θ, v, t)` in the discrete
  space-time-velocity lattice.
* `Papers.arxiv_2508_06404.VStarNode.IsStationary`,
  `Papers.arxiv_2508_06404.VStarNode.waitStep`,
  `Papers.arxiv_2508_06404.VStarNode.waitStep_ne_of_ne`: zero-velocity stationary states and
  waiting transitions with distinctness across arrival times.
* `Papers.arxiv_2508_06404.safetyFocalExtensionLinear`,
  `Papers.arxiv_2508_06404.safetyFocalExtensionKinematic`,
  `Papers.arxiv_2508_06404.safetyFocalExtensionLinear_ne_kinematic`,
  `Papers.arxiv_2508_06404.inCircularSafetyZone`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone_of_inCircularSafetyZone_left`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone_of_inCircularSafetyZone_right`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone_of_dist_le_segment`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone_endpoints`,
  `Papers.arxiv_2508_06404.inEllipticalSafetyZone_self_zero_iff`: static circular and moving
  elliptical obstacle safety zones, capsule and boundary-clearance containments, stationary
  reduction, and the linear-versus-kinematic focal-extension discrepancy.
* `Papers.arxiv_2508_06404.IsVelocityBoundedStep`: single-step velocity-bounded space-time
  transition predicate.

## Source correspondence

* Space-time-velocity state representation `(x, y, θ, v, t)` and stationary waiting nodes
  `(x, y, θ, 0, t)`: `main.tex` lines 165, 173, 363–396, 693–696 (`VStarNode`,
  `VStarNode.IsStationary`, `VStarNode.waitStep`, `VStarNode.waitStep_ne_of_ne`).
* Static circular and moving elliptical obstacle safety zones (`main.tex` lines 328–337,
  Figure `\label{safety}`): `safetyFocalExtensionLinear`, `safetyFocalExtensionKinematic`,
  `safetyFocalExtensionLinear_ne_kinematic`, `inCircularSafetyZone`, `inEllipticalSafetyZone`,
  `inEllipticalSafetyZone_of_inCircularSafetyZone_left`,
  `inEllipticalSafetyZone_of_inCircularSafetyZone_right`,
  `inEllipticalSafetyZone_of_dist_le_segment`, `inEllipticalSafetyZone_endpoints`,
  `inEllipticalSafetyZone_self_zero_iff`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_06404

/-! ### 1. Planar Euclidean Vectors -/

/-- Planar vector `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional expansion of `planarVec`. -/
theorem planarVec_def (x y : ℝ) :
    planarVec x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by
  rfl

@[simp, grind =]
theorem planarVec_ofLp_zero (x y : ℝ) : (planarVec x y).ofLp 0 = x := by
  rfl

@[simp, grind =]
theorem planarVec_ofLp_one (x y : ℝ) : (planarVec x y).ofLp 1 = y := by
  rfl

@[simp, grind =]
theorem planarVec_zero_zero : planarVec 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem planarVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ + planarVec x₂ y₂ = planarVec (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem planarVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ - planarVec x₂ y₂ = planarVec (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem smul_planarVec (c x y : ℝ) :
    c • planarVec x y = planarVec (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem planarVec_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarVec x₁ y₁ = planarVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The Euclidean norm of `planarVec x y` is `√(x² + y²)`. -/
@[simp, grind =]
theorem norm_planarVec (x y : ℝ) : ‖planarVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Euclidean distance between `planarVec x₁ y₁` and `planarVec x₂ y₂` is
`√((x₁ - x₂)² + (y₁ - y₂)²)`. -/
@[simp, grind =]
theorem dist_planarVec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarVec x₁ y₁) (planarVec x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, planarVec_sub, norm_planarVec]

/-! ### 2. Space-Time-Velocity State Lattice and Stationary Waiting Actions -/

/-- A node `(x, y, θ, v, t)` in the V* space-time-velocity lattice, encoding 2D spatial position
`pos`, heading angle `heading`, forward speed `speed`, and arrival time `time`. -/
@[ext]
structure VStarNode where
  /-- Spatial position `(x, y)` in the Euclidean plane `ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Vehicle heading angle `θ` (in radians). -/
  heading : ℝ
  /-- Forward speed `v`. -/
  speed : ℝ
  /-- Discrete arrival time `t`. -/
  time : ℝ

namespace VStarNode

/-- A V* lattice node is stationary when its forward speed is zero (`v = 0`). -/
def IsStationary (n : VStarNode) : Prop :=
  n.speed = 0

/-- Definitional expansion of `VStarNode.IsStationary`. -/
theorem isStationary_def (n : VStarNode) : n.IsStationary = (n.speed = 0) := by
  rfl

@[simp, grind =]
theorem isStationary_iff (n : VStarNode) : n.IsStationary ↔ n.speed = 0 := by
  rfl

/-- A stationary waiting transition holding spatial position and heading fixed with zero speed
while advancing time by `τ`. -/
def waitStep (n : VStarNode) (τ : ℝ) : VStarNode :=
  { n with speed := 0, time := n.time + τ }

/-- Definitional expansion of `VStarNode.waitStep`. -/
theorem waitStep_def (n : VStarNode) (τ : ℝ) :
    n.waitStep τ = { n with speed := 0, time := n.time + τ } := by
  rfl

@[simp, grind =]
theorem waitStep_pos (n : VStarNode) (τ : ℝ) : (n.waitStep τ).pos = n.pos := by
  rfl

@[simp, grind =]
theorem waitStep_heading (n : VStarNode) (τ : ℝ) : (n.waitStep τ).heading = n.heading := by
  rfl

@[simp, grind =]
theorem waitStep_speed (n : VStarNode) (τ : ℝ) : (n.waitStep τ).speed = 0 := by
  rfl

@[simp, grind =]
theorem waitStep_time (n : VStarNode) (τ : ℝ) : (n.waitStep τ).time = n.time + τ := by
  rfl

/-- Any node obtained by a stationary waiting transition `waitStep` has zero speed. -/
theorem isStationary_waitStep (n : VStarNode) (τ : ℝ) : (n.waitStep τ).IsStationary := by
  simp [isStationary_iff]

/-- Stationary waiting states at the same spatial location and heading with distinct time offsets
`τ₁ ≠ τ₂` are distinct nodes in the V* space-time-velocity lattice. -/
theorem waitStep_ne_of_time_ne (n : VStarNode) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≠ τ₂) :
    n.waitStep τ₁ ≠ n.waitStep τ₂ := by
  intro hEq
  have hTime : (n.waitStep τ₁).time = (n.waitStep τ₂).time := congrArg VStarNode.time hEq
  simp only [waitStep_time, add_right_inj] at hTime
  exact hτ hTime

/-- For step duration `τ > 0` and distinct step counts `k₁ ≠ k₂` in `ℕ`, the stationary waiting
states `(x, y, θ, 0, t + k₁ τ)` and `(x, y, θ, 0, t + k₂ τ)` at the same spatial location and
heading are distinct states in the V* lattice. -/
theorem waitStep_ne_of_ne (n : VStarNode) {τ : ℝ} (hτ : 0 < τ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    n.waitStep ((k₁ : ℝ) * τ) ≠ n.waitStep ((k₂ : ℝ) * τ) := by
  apply waitStep_ne_of_time_ne
  intro hMul
  exact hk (Nat.cast_injective (mul_right_cancel₀ (ne_of_gt hτ) hMul))

/-- The map assigning each discrete waiting step count `k ∈ ℕ` to the stationary waiting state
at arrival time `t + k τ` is injective for `τ > 0`. -/
theorem waitStep_injective_of_pos (n : VStarNode) {τ : ℝ} (hτ : 0 < τ) :
    Function.Injective (fun k : ℕ ↦ n.waitStep ((k : ℝ) * τ)) := by
  intro k₁ k₂ hEq
  by_contra hk
  exact waitStep_ne_of_ne n hτ hk hEq

end VStarNode

/-! ### 3. Static and Moving Obstacle Safety Zones -/

/-- Linear focal extension `s⁺ = v_o / (2 |b|)` of a moving obstacle's elliptical safety zone
as written in the methodology text, where `v_o` is the obstacle speed and `b` is the comfort
deceleration factor. -/
noncomputable def safetyFocalExtensionLinear (v_o b : ℝ) : ℝ :=
  v_o / (2 * |b|)

/-- Definitional expansion of `safetyFocalExtensionLinear`. -/
theorem safetyFocalExtensionLinear_def (v_o b : ℝ) :
    safetyFocalExtensionLinear v_o b = v_o / (2 * |b|) := by
  rfl

@[simp, grind =]
theorem safetyFocalExtensionLinear_zero (b : ℝ) :
    safetyFocalExtensionLinear 0 b = 0 := by
  simp [safetyFocalExtensionLinear_def]

/-- For `v_o ≥ 0` and `b ≠ 0`, `safetyFocalExtensionLinear v_o b ≥ 0`. -/
theorem safetyFocalExtensionLinear_nonneg {v_o b : ℝ} (hv : 0 ≤ v_o) (hb : b ≠ 0) :
    0 ≤ safetyFocalExtensionLinear v_o b := by
  rw [safetyFocalExtensionLinear_def]
  exact div_nonneg hv (mul_nonneg (by norm_num) (abs_pos.mpr hb).le)

/-- Kinematic stopping-distance focal extension `s⁺ = v_o² / (2 |b|)` of a moving obstacle's
elliptical safety zone as depicted in the safety-zone diagram, where `v_o` is the obstacle speed
and `b` is the comfort deceleration factor. -/
noncomputable def safetyFocalExtensionKinematic (v_o b : ℝ) : ℝ :=
  v_o ^ 2 / (2 * |b|)

/-- Definitional expansion of `safetyFocalExtensionKinematic`. -/
theorem safetyFocalExtensionKinematic_def (v_o b : ℝ) :
    safetyFocalExtensionKinematic v_o b = v_o ^ 2 / (2 * |b|) := by
  rfl

@[simp, grind =]
theorem safetyFocalExtensionKinematic_zero (b : ℝ) :
    safetyFocalExtensionKinematic 0 b = 0 := by
  simp [safetyFocalExtensionKinematic_def]

/-- For any speed `v_o` and nonzero deceleration `b ≠ 0`,
`safetyFocalExtensionKinematic v_o b ≥ 0`. -/
theorem safetyFocalExtensionKinematic_nonneg (v_o : ℝ) {b : ℝ} (hb : b ≠ 0) :
    0 ≤ safetyFocalExtensionKinematic v_o b := by
  rw [safetyFocalExtensionKinematic_def]
  exact div_nonneg (sq_nonneg v_o) (mul_nonneg (by norm_num) (abs_pos.mpr hb).le)

/-- For any obstacle speed `v_o ∉ {0, 1}` and nonzero comfort deceleration `b ≠ 0`, the linear
focal extension `v_o / (2 |b|)` written in the methodology text differs strictly from the
kinematic stopping-distance extension `v_o² / (2 |b|)` depicted in the safety-zone diagram. -/
theorem safetyFocalExtensionLinear_ne_kinematic {v_o b : ℝ}
    (hv0 : v_o ≠ 0) (hv1 : v_o ≠ 1) (hb : b ≠ 0) :
    safetyFocalExtensionLinear v_o b ≠ safetyFocalExtensionKinematic v_o b := by
  rw [safetyFocalExtensionLinear_def, safetyFocalExtensionKinematic_def]
  have hden : (2 : ℝ) * |b| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hb)
  intro hEq
  have hsq : v_o = v_o ^ 2 := (div_left_inj₀ hden).mp hEq
  have hfac : v_o * (v_o - 1) = 0 := by
    calc v_o * (v_o - 1) = v_o ^ 2 - v_o := by ring
      _ = 0 := sub_eq_zero.mpr hsq.symm
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact hv0 rfl
  · exact hv1 (sub_eq_zero.mp h1)

/-- The static circular safety zone of radius `s` centered at an obstacle position `center`. -/
def inCircularSafetyZone (center : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  dist p center ≤ s

/-- Definitional expansion of `inCircularSafetyZone`. -/
theorem inCircularSafetyZone_def (center : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inCircularSafetyZone center s p = (dist p center ≤ s) := by
  rfl

@[simp, grind =]
theorem inCircularSafetyZone_iff (center : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inCircularSafetyZone center s p ↔ dist p center ≤ s := by
  rfl

/-- The moving elliptical safety zone with foci `f₁, f₂`, base safety radius `s`, and focal
extension `s⁺`, consisting of points `p` whose sum of Euclidean distances to `f₁` and `f₂` is at
most the major-axis length `2 s + s⁺`. -/
def inEllipticalSafetyZone (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) (s sPlus : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  dist p f₁ + dist p f₂ ≤ 2 * s + sPlus

/-- Definitional expansion of `inEllipticalSafetyZone`. -/
theorem inEllipticalSafetyZone_def (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) (s sPlus : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inEllipticalSafetyZone f₁ f₂ s sPlus p = (dist p f₁ + dist p f₂ ≤ 2 * s + sPlus) := by
  rfl

@[simp, grind =]
theorem inEllipticalSafetyZone_iff (f₁ f₂ : EuclideanSpace ℝ (Fin 2)) (s sPlus : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inEllipticalSafetyZone f₁ f₂ s sPlus p ↔ dist p f₁ + dist p f₂ ≤ 2 * s + sPlus := by
  rfl

/-- When the focal separation satisfies `dist f₁ f₂ ≤ s⁺`, every point in the static circular
safety zone of radius `s` around `f₁` lies inside the moving elliptical safety zone. -/
theorem inEllipticalSafetyZone_of_inCircularSafetyZone_left
    {f₁ f₂ p : EuclideanSpace ℝ (Fin 2)} {s sPlus : ℝ}
    (hf : dist f₁ f₂ ≤ sPlus) (hp : inCircularSafetyZone f₁ s p) :
    inEllipticalSafetyZone f₁ f₂ s sPlus p := by
  rw [inEllipticalSafetyZone_iff]
  rw [inCircularSafetyZone_iff] at hp
  have hTri : dist p f₂ ≤ dist p f₁ + dist f₁ f₂ := dist_triangle p f₁ f₂
  linarith

/-- When the focal separation satisfies `dist f₁ f₂ ≤ s⁺`, every point in the static circular
safety zone of radius `s` around `f₂` lies inside the moving elliptical safety zone. -/
theorem inEllipticalSafetyZone_of_inCircularSafetyZone_right
    {f₁ f₂ p : EuclideanSpace ℝ (Fin 2)} {s sPlus : ℝ}
    (hf : dist f₁ f₂ ≤ sPlus) (hp : inCircularSafetyZone f₂ s p) :
    inEllipticalSafetyZone f₁ f₂ s sPlus p := by
  rw [inEllipticalSafetyZone_iff]
  rw [inCircularSafetyZone_iff] at hp
  have hTri : dist p f₁ ≤ dist p f₂ + dist f₂ f₁ := dist_triangle p f₂ f₁
  rw [dist_comm f₂ f₁] at hTri
  linarith

/-- When the focal separation satisfies `dist f₁ f₂ ≤ s⁺`, every point `p` within distance `s` of
any point `q` on the closed focal segment `[f₁, f₂]` lies inside the moving elliptical safety
zone, so the ellipse contains the clearance-`s` capsule around `[f₁, f₂]`. -/
theorem inEllipticalSafetyZone_of_dist_le_segment
    {f₁ f₂ p q : EuclideanSpace ℝ (Fin 2)} {s sPlus : ℝ}
    (hq : q ∈ segment ℝ f₁ f₂) (hf : dist f₁ f₂ ≤ sPlus) (hpq : dist p q ≤ s) :
    inEllipticalSafetyZone f₁ f₂ s sPlus p := by
  rw [inEllipticalSafetyZone_iff]
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  have hq₁ : dist (a • f₁ + b • f₂) f₁ = b * dist f₁ f₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : a • f₁ + b • f₂ - f₁ = b • (f₂ - f₁) := by
      calc a • f₁ + b • f₂ - f₁
          = a • f₁ + b • f₂ - (a + b) • f₁ := by rw [hab, one_smul]
        _ = b • (f₂ - f₁) := by rw [add_smul, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev]
  have hq₂ : dist (a • f₁ + b • f₂) f₂ = a * dist f₁ f₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : a • f₁ + b • f₂ - f₂ = a • (f₁ - f₂) := by
      calc a • f₁ + b • f₂ - f₂
          = a • f₁ + b • f₂ - (a + b) • f₂ := by rw [hab, one_smul]
        _ = a • (f₁ - f₂) := by rw [add_smul, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ha]
  have hTri₁ : dist p f₁ ≤ dist p (a • f₁ + b • f₂) + dist (a • f₁ + b • f₂) f₁ :=
    dist_triangle p (a • f₁ + b • f₂) f₁
  have hTri₂ : dist p f₂ ≤ dist p (a • f₁ + b • f₂) + dist (a • f₁ + b • f₂) f₂ :=
    dist_triangle p (a • f₁ + b • f₂) f₂
  rw [hq₁] at hTri₁
  rw [hq₂] at hTri₂
  have hsum : b * dist f₁ f₂ + a * dist f₁ f₂ = dist f₁ f₂ := by
    rw [← add_mul, add_comm, hab, one_mul]
  linarith

/-- For a unit direction vector `u` (`‖u‖ = 1`), base safety radius `s ≥ 0`, and focal extension
`s⁺ ≥ 0`, both the rear boundary point `f₁ - s • u` and the front boundary point
`f₁ + (s⁺ + s) • u` lie in the moving elliptical safety zone with foci `f₁` and `f₁ + s⁺ • u`. -/
theorem inEllipticalSafetyZone_endpoints
    {f₁ u : EuclideanSpace ℝ (Fin 2)} {s sPlus : ℝ}
    (hu : ‖u‖ = 1) (hs : 0 ≤ s) (hsPlus : 0 ≤ sPlus) :
    inEllipticalSafetyZone f₁ (f₁ + sPlus • u) s sPlus (f₁ - s • u) ∧
      inEllipticalSafetyZone f₁ (f₁ + sPlus • u) s sPlus (f₁ + (sPlus + s) • u) := by
  constructor
  · rw [inEllipticalSafetyZone_iff, dist_eq_norm, dist_eq_norm]
    have h1 : f₁ - s • u - f₁ = -(s • u) := by abel
    have h2 : f₁ - s • u - (f₁ + sPlus • u) = -((s + sPlus) • u) := by
      rw [add_smul]; abel
    rw [h1, h2, norm_neg, norm_neg, norm_smul, norm_smul, hu, mul_one, mul_one,
      Real.norm_of_nonneg hs, Real.norm_of_nonneg (add_nonneg hs hsPlus)]
    linarith
  · rw [inEllipticalSafetyZone_iff, dist_eq_norm, dist_eq_norm]
    have h1 : f₁ + (sPlus + s) • u - f₁ = (sPlus + s) • u := by abel
    have h2 : f₁ + (sPlus + s) • u - (f₁ + sPlus • u) = s • u := by
      rw [add_smul]; abel
    rw [h1, h2, norm_smul, norm_smul, hu, mul_one, mul_one,
      Real.norm_of_nonneg (add_nonneg hsPlus hs), Real.norm_of_nonneg hs]
    linarith

/-- When an obstacle is stationary so that the two foci coincide at `center` and the focal
extension vanishes (`s⁺ = 0`), the elliptical safety zone reduces identically to the circular
safety zone of radius `s`. -/
theorem inEllipticalSafetyZone_self_zero_iff (center : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inEllipticalSafetyZone center center s 0 p ↔ inCircularSafetyZone center s p := by
  simp only [inEllipticalSafetyZone_iff, inCircularSafetyZone_iff, add_zero]
  constructor <;> intro h <;> linarith

/-- When an obstacle has zero speed (`v_o = 0`), the elliptical safety zone with second focus
`center + s⁺ u` along any direction vector `u` and linear focal extension `s⁺` coincides with
the static circular safety zone of radius `s`. -/
theorem inEllipticalSafetyZone_stationary_linear_iff (center u : EuclideanSpace ℝ (Fin 2))
    (s b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inEllipticalSafetyZone center (center + safetyFocalExtensionLinear 0 b • u)
      s (safetyFocalExtensionLinear 0 b) p ↔
      inCircularSafetyZone center s p := by
  rw [safetyFocalExtensionLinear_zero, zero_smul, add_zero, inEllipticalSafetyZone_self_zero_iff]

/-- When an obstacle has zero speed (`v_o = 0`), the elliptical safety zone with second focus
`center + s⁺ u` along any direction vector `u` and kinematic focal extension `s⁺` coincides with
the static circular safety zone of radius `s`. -/
theorem inEllipticalSafetyZone_stationary_kinematic_iff (center u : EuclideanSpace ℝ (Fin 2))
    (s b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inEllipticalSafetyZone center (center + safetyFocalExtensionKinematic 0 b • u)
      s (safetyFocalExtensionKinematic 0 b) p ↔
      inCircularSafetyZone center s p := by
  rw [safetyFocalExtensionKinematic_zero, zero_smul, add_zero, inEllipticalSafetyZone_self_zero_iff]

/-! ### 4. Velocity-Bounded Transitions -/

/-- A single-step transition from `n` to `n'` in the V* space-time-velocity lattice with time
step `τ` is velocity-bounded when the spatial displacement is at most `v_max τ` and time
advances by `τ`. -/
def IsVelocityBoundedStep (vMax τ : ℝ) (n n' : VStarNode) : Prop :=
  dist n.pos n'.pos ≤ vMax * τ ∧ n'.time = n.time + τ

/-- Definitional expansion of `IsVelocityBoundedStep`. -/
theorem isVelocityBoundedStep_def (vMax τ : ℝ) (n n' : VStarNode) :
    IsVelocityBoundedStep vMax τ n n' =
      (dist n.pos n'.pos ≤ vMax * τ ∧ n'.time = n.time + τ) := by
  rfl

@[simp, grind =]
theorem isVelocityBoundedStep_iff (vMax τ : ℝ) (n n' : VStarNode) :
    IsVelocityBoundedStep vMax τ n n' ↔
      dist n.pos n'.pos ≤ vMax * τ ∧ n'.time = n.time + τ := by
  rfl

/-- Every stationary waiting transition `n.waitStep τ` is a velocity-bounded step in the V*
lattice whenever `v_max ≥ 0` and `τ ≥ 0`. -/
theorem isVelocityBoundedStep_waitStep (n : VStarNode) {vMax τ : ℝ}
    (hv : 0 ≤ vMax) (hτ : 0 ≤ τ) :
    IsVelocityBoundedStep vMax τ n (n.waitStep τ) := by
  refine ⟨?_, by simp⟩
  simp only [VStarNode.waitStep_pos, dist_self]
  exact mul_nonneg hv hτ

end Papers.arxiv_2508_06404

end
