module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "The cycloid as
   brachistochrone: A one-page proof, from first principles, without calculus", arXiv:2507.22548
   (v1), https://arxiv.org/abs/2507.22548v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometry of the Inverted Cycloid, Normal Chords, and Orthogonal Cycloidal Cylinders

Formalizes the geometric constructions and kinematic orthogonality arguments of Putland's
elementary proof of the brachistochrone property (`arXiv:2507.22548v1`).

## Main declarations

- `Papers.arxiv_2507_22548.invertedCycloid`: Inverted cycloid $OPB$ traced by a circle
  of radius $a$ rolling without slip along the horizontal generating line $y = 0$.
- `Papers.arxiv_2507_22548.rollingVelocity`: Instantaneous rigid-body velocity field of the
  rolling circle, vanishing at the top contact point $D$ and orthogonal to the chord $PD$.
- `Papers.arxiv_2507_22548.normal_chord_orthogonal`: Orthogonality of the normal chord $PD$ to
  the tangent vector of the inverted cycloid at $P$.
- `Papers.arxiv_2507_22548.normalCycloid` and `Papers.arxiv_2507_22548.cycloidalCylinder`:
  Family of bottom-rolling normal cycloids $HPF$ and their $z$-extruded cycloidal cylinders.
- `Papers.arxiv_2507_22548.normal_cycloids_orthogonal`: Orthogonal intersection of $OPB$ and
  $HPF$ at every generating angle $\theta \in \mathbb{R}$.
- `Papers.arxiv_2507_22548.existsUnique_invertedCycloid_through`: Existence and uniqueness of the
  inverted cycloid arch from the origin $O$ through a target point $Z = (x_Z, y_Z)$ with
  $x_Z > 0$ and $y_Z \le 0$.

## Source correspondence

- `brach2.tex` lines 44–89 and diagram `fbrach.pdf` (`fbrach.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22548

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a point in `Plane` from Cartesian coordinates $(x, y)$. -/
@[expose] noncomputable def vec2 (x y : ℝ) : Plane := !₂[x, y]

/-- Construct a point in `Space3` from Cartesian coordinates $(x, y, z)$. -/
@[expose] noncomputable def vec3 (x y z : ℝ) : Space3 := !₂[x, y, z]

@[simp]
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

@[simp]
lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma space3_ext {p q : Space3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The origin $O = (0, 0)$ where the generating point starts at rolling angle $\theta = 0$. -/
noncomputable def origin2 : Plane := vec2 0 0

@[simp]
lemma origin2_zero : origin2 0 = 0 := by simp [origin2]

@[simp]
lemma origin2_one : origin2 1 = 0 := by simp [origin2]

/-- Center $C(\theta) = (a\theta, -a)$ of the generating circle of radius $a$ hanging below the
$x$-axis after rolling through angle $\theta$. -/
noncomputable def circleCenter (a θ : ℝ) : Plane := vec2 (a * θ) (-a)

/-- Contact point $D(\theta) = (a\theta, 0)$ of the generating circle with the top generating line
$y = 0$. -/
noncomputable def topContact (a θ : ℝ) : Plane := vec2 (a * θ) 0

/-- Bottom point $G(\theta) = (a\theta, -2a)$ of the generating circle, where the congruent
circle touches the bottom line $AB$ ($y = -2a$). -/
noncomputable def bottomContact (a θ : ℝ) : Plane := vec2 (a * θ) (-2 * a)

/-- Inverted cycloid $OPB$ traced by a point $P(\theta)$ on a circle of radius $a$ rolling without
slip along the $x$-axis ($y = 0$) from $O = (0, 0)$:
$P(\theta) = (a(\theta - \sin\theta), -a(1 - \cos\theta))$. -/
noncomputable def invertedCycloid (a θ : ℝ) : Plane :=
  vec2 (a * (θ - Real.sin θ)) (-a * (1 - Real.cos θ))

/-- Derivative $P'(\theta) = (a(1 - \cos\theta), -a\sin\theta)$ of `invertedCycloid a` with
respect to the rolling angle $\theta$. -/
noncomputable def invertedCycloidDeriv (a θ : ℝ) : Plane :=
  vec2 (a * (1 - Real.cos θ)) (-a * Real.sin θ)

/-- Counter-clockwise quarter-turn $(x, y) \mapsto (-y, x)$ in `Plane`, matching the
counter-clockwise angular orientation of $\theta$ from $CD$ to $CP$ as the circle rolls
rightward along $y = 0$. -/
noncomputable def rot90CCW (v : Plane) : Plane := vec2 (-v 1) (v 0)

/-- Instantaneous velocity of a point $X \in \mathbb{R}^2$ rigidly attached to the generating
circle of radius $a$ rolling without slip along $y = 0$ at angle $\theta$ and angular speed
$d\theta$. -/
noncomputable def rollingVelocity (a θ dθ : ℝ) (X : Plane) : Plane :=
  vec2 (a * dθ) 0 + dθ • rot90CCW (X - circleCenter a θ)

/-- Bottom-rolling (upright) cycloid $HPF$ traced by a point on a congruent circle of radius $a$
rolling without slip along the bottom line $y = -2a$ starting from cusp $H = (s, -2a)$ at
angle $\psi = 0$. -/
noncomputable def normalCycloid (a s ψ : ℝ) : Plane :=
  vec2 (s + a * (ψ - Real.sin ψ)) (-a * (1 + Real.cos ψ))

/-- Tangent vector $\partial_\psi (\mathrm{normalCycloid}\; a\; s\; \psi) =
(a(1 - \cos\psi), a\sin\psi)$ along the normal cycloid $HPF$. -/
noncomputable def normalCycloidDeriv (a ψ : ℝ) : Plane :=
  vec2 (a * (1 - Real.cos ψ)) (a * Real.sin ψ)

/-- Cycloidal cylinder in $\mathbb{R}^3$ generated by translating the normal cycloid $HPF$ in the
$z$-direction normal to the $xy$-plane. -/
noncomputable def cycloidalCylinder (a s ψ z : ℝ) : Space3 :=
  vec3 (s + a * (ψ - Real.sin ψ)) (-a * (1 + Real.cos ψ)) z

/-- The inverted cycloid $OPB$ embedded in the $xy$-plane $z = 0$ of $\mathbb{R}^3$. -/
noncomputable def invertedCycloid3D (a θ : ℝ) : Space3 :=
  vec3 (a * (θ - Real.sin θ)) (-a * (1 - Real.cos θ)) 0

/-- Chord angle $\phi = \angle PDC = (\pi - \theta) / 2$ between the chord $PD$ and the
vertical radius $CD$. -/
noncomputable def chordAngle (θ : ℝ) : ℝ := (Real.pi - θ) / 2

/-- Unit wave-normal vector $(\cos\phi, -\sin\phi)$ pointing along the normal chord $PG$ of the
traveling cycloid $HPF$. -/
noncomputable def waveNormalUnit (ϕ : ℝ) : Plane := vec2 (Real.cos ϕ) (-Real.sin ϕ)

@[simp]
lemma invertedCycloid_zero_coord (a θ : ℝ) :
    invertedCycloid a θ 0 = a * (θ - Real.sin θ) := by simp [invertedCycloid]

@[simp]
lemma invertedCycloid_one_coord (a θ : ℝ) :
    invertedCycloid a θ 1 = -a * (1 - Real.cos θ) := by simp [invertedCycloid]

@[simp]
lemma invertedCycloidDeriv_zero_coord (a θ : ℝ) :
    invertedCycloidDeriv a θ 0 = a * (1 - Real.cos θ) := by simp [invertedCycloidDeriv]

@[simp]
lemma invertedCycloidDeriv_one_coord (a θ : ℝ) :
    invertedCycloidDeriv a θ 1 = -a * Real.sin θ := by simp [invertedCycloidDeriv]

@[simp]
lemma normalCycloid_zero_coord (a s ψ : ℝ) :
    normalCycloid a s ψ 0 = s + a * (ψ - Real.sin ψ) := by simp [normalCycloid]

@[simp]
lemma normalCycloid_one_coord (a s ψ : ℝ) :
    normalCycloid a s ψ 1 = -a * (1 + Real.cos ψ) := by simp [normalCycloid]

@[simp]
lemma normalCycloidDeriv_zero_coord (a ψ : ℝ) :
    normalCycloidDeriv a ψ 0 = a * (1 - Real.cos ψ) := by simp [normalCycloidDeriv]

@[simp]
lemma normalCycloidDeriv_one_coord (a ψ : ℝ) :
    normalCycloidDeriv a ψ 1 = a * Real.sin ψ := by simp [normalCycloidDeriv]

@[simp]
lemma waveNormalUnit_zero_coord (ϕ : ℝ) : waveNormalUnit ϕ 0 = Real.cos ϕ := by
  simp [waveNormalUnit]

@[simp]
lemma waveNormalUnit_one_coord (ϕ : ℝ) : waveNormalUnit ϕ 1 = -Real.sin ϕ := by
  simp [waveNormalUnit]

/-- At $\theta = 0$, the inverted cycloid starts at the origin $O = (0, 0)$. -/
theorem invertedCycloid_at_zero (a : ℝ) : invertedCycloid a 0 = origin2 := by
  apply plane_ext <;> simp [invertedCycloid]

/-- At $\theta = \pi$, the inverted cycloid reaches its lowest vertex $B = (a\pi, -2a)$ on the
bottom line $y = -2a$. -/
theorem invertedCycloid_at_pi (a : ℝ) :
    invertedCycloid a Real.pi = vec2 (a * Real.pi) (-2 * a) := by
  apply plane_ext
  · simp [invertedCycloid]
  · simp [invertedCycloid]; ring

/-- At $\psi = 0$, the bottom-rolling cycloid starts at the cusp $H = (s, -2a)$ on $y = -2a$. -/
theorem normalCycloid_at_zero (a s : ℝ) : normalCycloid a s 0 = vec2 s (-2 * a) := by
  apply plane_ext
  · simp [normalCycloid]
  · simp [normalCycloid]; ring

/-- At $\psi = \pi$, the bottom-rolling cycloid reaches its peak $F = (s + a\pi, 0)$ on $y = 0$. -/
theorem normalCycloid_at_pi (a s : ℝ) :
    normalCycloid a s Real.pi = vec2 (s + a * Real.pi) 0 := by
  apply plane_ext <;> simp [normalCycloid]

/-- The generating point $P(\theta)$ lies at distance $a$ from the circle center $C(\theta)$. -/
theorem norm_invertedCycloid_sub_circleCenter {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    ‖invertedCycloid a θ - circleCenter a θ‖ = a := by
  have hsq : ‖invertedCycloid a θ - circleCenter a θ‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      invertedCycloid_zero_coord, invertedCycloid_one_coord, circleCenter, vec2_zero, vec2_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination a ^ 2 * hsc
  nlinarith [norm_nonneg (invertedCycloid a θ - circleCenter a θ)]

/-- The vertical chord $DG$ is a diameter of length $2a$ of the generating circle. -/
theorem norm_topContact_sub_bottomContact {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    ‖topContact a θ - bottomContact a θ‖ = 2 * a := by
  have hsq : ‖topContact a θ - bottomContact a θ‖ ^ 2 = (2 * a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      topContact, bottomContact, vec2_zero, vec2_one]
    ring
  nlinarith [norm_nonneg (topContact a θ - bottomContact a θ)]

/-- Thales' theorem on the generating circle: because $DG$ is a diameter and $P$ lies on the
circle, the chords $PD$ and $PG$ meet at a right angle ($\angle DPG = \pi/2$). -/
theorem thales_semicircle_orthogonal (a θ : ℝ) :
    inner ℝ (invertedCycloid a θ - topContact a θ)
      (invertedCycloid a θ - bottomContact a θ) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    invertedCycloid_zero_coord, invertedCycloid_one_coord, topContact, bottomContact,
    vec2_zero, vec2_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination a ^ 2 * hsc

/-- Differentiability of the inverted cycloid $P(\theta)$ with derivative
`invertedCycloidDeriv a θ`. -/
theorem hasDerivAt_invertedCycloid (a θ : ℝ) :
    HasDerivAt (invertedCycloid a) (invertedCycloidDeriv a θ) θ := by
  have h0 : HasDerivAt (fun t ↦ a * (t - Real.sin t)) (a * (1 - Real.cos θ)) θ := by
    simpa using ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).const_mul a
  have h1 : HasDerivAt (fun t ↦ -a * (1 - Real.cos t)) (-a * Real.sin θ) θ := by
    have hc : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - Real.cos t) (0 - (-Real.sin θ)) θ :=
      (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)
    convert hc.const_mul (-a) using 1
    ring
  have hcomb := (h0.smul_const (vec2 1 0)).add (h1.smul_const (vec2 0 1))
  convert hcomb using 1
  · ext t : 1
    apply plane_ext <;> simp [invertedCycloid]
  · apply plane_ext <;> simp [invertedCycloidDeriv]

/-- Differentiability of the normal cycloid $HPF$ with derivative `normalCycloidDeriv a ψ`. -/
theorem hasDerivAt_normalCycloid (a s ψ : ℝ) :
    HasDerivAt (normalCycloid a s) (normalCycloidDeriv a ψ) ψ := by
  have h0 : HasDerivAt (fun t ↦ s + a * (t - Real.sin t)) (0 + a * (1 - Real.cos ψ)) ψ :=
    (hasDerivAt_const ψ s).add
      (((hasDerivAt_id ψ).sub (Real.hasDerivAt_sin ψ)).const_mul a)
  have h1 : HasDerivAt (fun t ↦ -a * (1 + Real.cos t)) (a * Real.sin ψ) ψ := by
    have hc : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + Real.cos t) (0 + (-Real.sin ψ)) ψ :=
      (hasDerivAt_const ψ (1 : ℝ)).add (Real.hasDerivAt_cos ψ)
    convert hc.const_mul (-a) using 1
    ring
  have hcomb := (h0.smul_const (vec2 1 0)).add (h1.smul_const (vec2 0 1))
  convert hcomb using 1
  · ext t : 1
    apply plane_ext <;> simp [normalCycloid]
  · apply plane_ext <;> simp [normalCycloidDeriv]

/-- Instantaneous center of rotation: the point $D(\theta)$ of contact with the generating line
$y = 0$ has zero instantaneous velocity. -/
theorem rollingVelocity_topContact_eq_zero (a θ dθ : ℝ) :
    rollingVelocity a θ dθ (topContact a θ) = 0 := by
  apply plane_ext
  · simp [rollingVelocity, rot90CCW, topContact, circleCenter]; ring
  · simp [rollingVelocity, rot90CCW, topContact, circleCenter]

/-- Every point $X$ on the rolling circle moves instantaneously as a pure rotation around the
contact point $D(\theta)$. -/
theorem rollingVelocity_eq_rot_about_topContact (a θ dθ : ℝ) (X : Plane) :
    rollingVelocity a θ dθ X = dθ • rot90CCW (X - topContact a θ) := by
  apply plane_ext
  · simp [rollingVelocity, rot90CCW, topContact, circleCenter]; ring
  · simp [rollingVelocity, rot90CCW, topContact, circleCenter]

/-- At unit angular speed $d\theta = 1$, the rigid rolling velocity of $P(\theta)$ equals the
tangent derivative $P'(\theta)$ of the inverted cycloid. -/
theorem rollingVelocity_invertedCycloid (a θ : ℝ) :
    rollingVelocity a θ 1 (invertedCycloid a θ) = invertedCycloidDeriv a θ := by
  apply plane_ext
  · simp [rollingVelocity, rot90CCW, invertedCycloid, circleCenter, invertedCycloidDeriv]
  · simp [rollingVelocity, rot90CCW, invertedCycloid, circleCenter, invertedCycloidDeriv]; ring

/-- **Normal chord theorem**: the chord $PD$ from the contact point $D(\theta)$ to the generating
point $P(\theta)$ is orthogonal to the tangent vector $P'(\theta)$ of the inverted cycloid $OPB$. -/
theorem normal_chord_orthogonal (a θ : ℝ) :
    inner ℝ (invertedCycloidDeriv a θ) (invertedCycloid a θ - topContact a θ) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    invertedCycloidDeriv_zero_coord, invertedCycloidDeriv_one_coord,
    invertedCycloid_zero_coord, invertedCycloid_one_coord, topContact, vec2_zero, vec2_one]
  ring

/-- The chord $PG$ from the bottom contact point $G = (s + a\psi, -2a)$ to a point on the
bottom-rolling cycloid $HPF$ is orthogonal to the tangent vector of $HPF$. -/
theorem normalCycloid_chord_orthogonal (a s ψ : ℝ) :
    inner ℝ (normalCycloidDeriv a ψ)
      (normalCycloid a s ψ - vec2 (s + a * ψ) (-2 * a)) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    normalCycloidDeriv_zero_coord, normalCycloidDeriv_one_coord,
    normalCycloid_zero_coord, normalCycloid_one_coord, vec2_zero, vec2_one]
  ring

/-- For every $\theta \in \mathbb{R}$ (including $\theta > \pi$ past the lowest point $B$), the
bottom-rolling cycloid $HPF$ with cusp $s(\theta) = a(2\theta - \pi)$ and parameter
$\psi(\theta) = \pi - \theta$ passes through $P(\theta)$ on the inverted cycloid $OPB$. -/
theorem normalCycloid_intersects_invertedCycloid (a θ : ℝ) :
    normalCycloid a (a * (2 * θ - Real.pi)) (Real.pi - θ) = invertedCycloid a θ := by
  apply plane_ext
  · simp only [normalCycloid_zero_coord, invertedCycloid_zero_coord, Real.sin_pi_sub]
    ring
  · simp only [normalCycloid_one_coord, invertedCycloid_one_coord, Real.cos_pi_sub]
    ring

/-- **Orthogonal trajectory theorem (plane cycloids)**: at every point $P(\theta)$ of the
inverted cycloid $OPB$, the tangent vector to $OPB$ is orthogonal to the tangent vector of the
intersecting bottom-rolling cycloid $HPF$. -/
theorem normal_cycloids_orthogonal (a θ : ℝ) :
    inner ℝ (invertedCycloidDeriv a θ) (normalCycloidDeriv a (Real.pi - θ)) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    invertedCycloidDeriv_zero_coord, invertedCycloidDeriv_one_coord,
    normalCycloidDeriv_zero_coord, normalCycloidDeriv_one_coord,
    Real.sin_pi_sub, Real.cos_pi_sub]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination -a ^ 2 * hsc

/-- The inverted cycloid in the $xy$-plane $z = 0$ intersects the cycloidal cylinder generated by
translating $HPF$ in the $z$-direction. -/
theorem invertedCycloid3D_on_cycloidalCylinder (a θ : ℝ) :
    cycloidalCylinder a (a * (2 * θ - Real.pi)) (Real.pi - θ) 0 = invertedCycloid3D a θ := by
  apply space3_ext
  · simp only [cycloidalCylinder, invertedCycloid3D, vec3_zero, Real.sin_pi_sub]
    ring
  · simp only [cycloidalCylinder, invertedCycloid3D, vec3_one, Real.cos_pi_sub]
    ring
  · simp [cycloidalCylinder, invertedCycloid3D]

/-- **Orthogonal trajectory theorem (cycloidal cylinders)**: the tangent vector to the inverted
cycloid $OPB$ in $\mathbb{R}^3$ is orthogonal to both tangent generators ($\partial_\psi$ and
$\partial_z$) of the intersecting cycloidal cylinder. -/
theorem invertedCycloid3D_orthogonal_cycloidalCylinder (a θ : ℝ) :
    inner ℝ (vec3 (a * (1 - Real.cos θ)) (-a * Real.sin θ) 0)
      (vec3 (a * (1 - Real.cos (Real.pi - θ))) (a * Real.sin (Real.pi - θ)) 0) = 0 ∧
    inner ℝ (vec3 (a * (1 - Real.cos θ)) (-a * Real.sin θ) 0) (vec3 0 0 1) = 0 := by
  constructor
  · rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, vec3_zero, vec3_one, vec3_two,
      Real.sin_pi_sub, Real.cos_pi_sub]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination -a ^ 2 * hsc
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three]

/-- The wave-normal vector $(\cos\phi, -\sin\phi)$ has unit Euclidean norm. -/
theorem norm_waveNormalUnit (ϕ : ℝ) : ‖waveNormalUnit ϕ‖ = 1 := by
  have hsq : ‖waveNormalUnit ϕ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      waveNormalUnit_zero_coord, waveNormalUnit_one_coord]
    have hsc := Real.cos_sq_add_sin_sq ϕ
    linarith
  nlinarith [norm_nonneg (waveNormalUnit ϕ)]

/-- Trigonometric identities relating $\phi = (\pi - \theta) / 2$ to $\theta$. -/
lemma sin_chordAngle (θ : ℝ) : Real.sin (chordAngle θ) = Real.cos (θ / 2) := by
  have h : chordAngle θ = Real.pi / 2 - θ / 2 := by unfold chordAngle; ring
  rw [h, Real.sin_pi_div_two_sub]

lemma cos_chordAngle (θ : ℝ) : Real.cos (chordAngle θ) = Real.sin (θ / 2) := by
  have h : chordAngle θ = Real.pi / 2 - θ / 2 := by unfold chordAngle; ring
  rw [h, Real.cos_pi_div_two_sub]

/-- Along the chord $PG$, the vector $G(\theta) - P(\theta)$ equals
$(2a\sin\phi)\,\hat{n}_{PG}$ where $\phi = (\pi - \theta)/2$. -/
theorem bottomContact_sub_invertedCycloid_eq (a θ : ℝ) :
    bottomContact a θ - invertedCycloid a θ =
      (2 * a * Real.sin (chordAngle θ)) • waveNormalUnit (chordAngle θ) := by
  have hθ2 : 2 * (θ / 2) = θ := by ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h1 := Real.sin_two_mul (θ / 2)
    rw [hθ2] at h1
    exact h1
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [hθ2] at h1
    exact h1
  apply plane_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bottomContact, vec2_zero,
      invertedCycloid_zero_coord, waveNormalUnit_zero_coord, cos_chordAngle, sin_chordAngle]
    rw [hsin]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bottomContact, vec2_one,
      invertedCycloid_one_coord, waveNormalUnit_one_coord, sin_chordAngle]
    rw [hcos]
    ring

/-- Length of the normal chord $PD$ for $\theta \in [0, 2\pi]$: $\mathrm{DP} = 2a\cos\phi$. -/
theorem norm_invertedCycloid_sub_topContact {a θ : ℝ} (ha : 0 ≤ a)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    ‖invertedCycloid a θ - topContact a θ‖ = 2 * a * Real.cos (chordAngle θ) := by
  rw [cos_chordAngle]
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hθ2_eq : 2 * (θ / 2) = θ := by ring
  have hsq : ‖invertedCycloid a θ - topContact a θ‖ ^ 2 = (2 * a * Real.sin (θ / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      invertedCycloid_zero_coord, invertedCycloid_one_coord, topContact, vec2_zero, vec2_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2' := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hθ2_eq] at h1
      linarith
    calc (a * (θ - Real.sin θ) - a * θ) ^ 2 + (-a * (1 - Real.cos θ) - 0) ^ 2
        = a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1 - 2 * Real.cos θ) := by ring
      _ = a ^ 2 * (2 - 2 * Real.cos θ) := by linear_combination a ^ 2 * hsc
      _ = (2 * a * Real.sin (θ / 2)) ^ 2 := by rw [hcos]; ring
  have hrhs : 0 ≤ 2 * a * Real.sin (θ / 2) := by positivity
  nlinarith [norm_nonneg (invertedCycloid a θ - topContact a θ)]

private lemma one_sub_cos_pos {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    0 < 1 - Real.cos θ := by
  have hθ2_eq : 2 * (θ / 2) = θ := by ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2' := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hθ2_eq] at h1
    linarith
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hcos]
  nlinarith [sq_pos_of_pos hsin]

private lemma cycloid_ratio_aux_deriv {xZ yZ : ℝ} (hx : 0 < xZ) (hy : yZ < 0) :
    ∃ θ₀ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      (∀ θ ∈ Set.Ioo (0 : ℝ) θ₀,
        (-yZ) * (1 - Real.cos θ) - xZ * Real.sin θ < 0) ∧
      (∀ θ ∈ Set.Ioo θ₀ (2 * Real.pi),
        0 < (-yZ) * (1 - Real.cos θ) - xZ * Real.sin θ) := by
  let h : ℝ → ℝ := fun θ ↦ (-yZ) * Real.sin (θ / 2) - xZ * Real.cos (θ / 2)
  have hh_cont : Continuous h := by fun_prop
  have hh0 : h 0 < 0 := by simp [h]; linarith
  have hh2 : 0 < h (2 * Real.pi) := by
    have hpi : 2 * Real.pi / 2 = Real.pi := by ring
    simp [h, hpi]
    linarith
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hh_cont.continuousOn
      ⟨le_of_lt hh0, le_of_lt hh2⟩
  have hθ₀_pos : 0 < θ₀ := by
    rcases eq_or_lt_of_le hθ₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    rcases eq_or_lt_of_le hθ₀_mem.2 with heq | hlt
    · rw [heq] at hθ₀_eq; linarith
    · exact hlt
  have h_eq_form : ∀ θ, (-yZ) * (1 - Real.cos θ) - xZ * Real.sin θ =
      2 * Real.sin (θ / 2) * h θ := by
    intro θ
    have hθ2_eq : 2 * (θ / 2) = θ := by ring
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h1 := Real.sin_two_mul (θ / 2)
      rw [hθ2_eq] at h1
      exact h1
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2' := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hθ2_eq] at h1
      linarith
    simp only [h]
    rw [hsin, hcos]
    ring
  have h_identity : (-yZ) * Real.sin (θ₀ / 2) = xZ * Real.cos (θ₀ / 2) := by
    simp only [h] at hθ₀_eq
    linarith
  have hcos_pos : 0 < Real.cos (θ₀ / 2) := by
    have hsin_pos : 0 < Real.sin (θ₀ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith
  have hdiff_id : ∀ θ, Real.cos (θ₀ / 2) * h θ = (-yZ) * Real.sin ((θ - θ₀) / 2) := by
    intro θ
    have hsub : Real.sin ((θ - θ₀) / 2) =
        Real.sin (θ / 2) * Real.cos (θ₀ / 2) - Real.cos (θ / 2) * Real.sin (θ₀ / 2) := by
      have harg : (θ - θ₀) / 2 = θ / 2 - θ₀ / 2 := by ring
      rw [harg, Real.sin_sub]
    simp only [h]
    rw [hsub]
    linear_combination Real.cos (θ / 2) * h_identity
  refine ⟨θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, ?_, ?_⟩
  · intro θ hθ
    rw [h_eq_form]
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have hh_neg : h θ < 0 := by
      have hsin_neg : Real.sin ((θ - θ₀) / 2) < 0 := by
        have harg : Real.sin ((θ - θ₀) / 2) = -Real.sin ((θ₀ - θ) / 2) := by
          have : (θ - θ₀) / 2 = -((θ₀ - θ) / 2) := by ring
          rw [this, Real.sin_neg]
        rw [harg]
        have hpos' : 0 < Real.sin ((θ₀ - θ) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
        linarith
      have hprod_neg : (-yZ) * Real.sin ((θ - θ₀) / 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hsin_neg
      have hdiff := hdiff_id θ
      nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) hh_neg
  · intro θ hθ
    rw [h_eq_form]
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have hh_pos : 0 < h θ := by
      have hsin_pos' : 0 < Real.sin ((θ - θ₀) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      have hprod_pos : 0 < (-yZ) * Real.sin ((θ - θ₀) / 2) := by
        have hy_pos : 0 < -yZ := by linarith
        positivity
      have hdiff := hdiff_id θ
      nlinarith
    positivity

/-- **Existence and uniqueness of the inverted cycloid through $Z$**: given a target point
$Z = (x_Z, y_Z)$ with $x_Z > 0$ and $y_Z \le 0$, there exists a unique pair $(a, \theta_Z)$ with
$a > 0$ and $0 < \theta_Z \le 2\pi$ such that the inverted cycloid of radius $a$ starting at $O$
passes through $Z$ at angle $\theta_Z$. -/
theorem existsUnique_invertedCycloid_through {xZ yZ : ℝ} (hx : 0 < xZ) (hy : yZ ≤ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 2 * Real.pi ∧
      invertedCycloid p.1 p.2 = vec2 xZ yZ := by
  rcases eq_or_lt_of_le hy with rfl | hy_lt
  · refine ⟨(xZ / (2 * Real.pi), 2 * Real.pi), ?_, ?_⟩
    · refine ⟨by positivity, by positivity, le_rfl, ?_⟩
      apply plane_ext
      · simp only [invertedCycloid_zero_coord, Real.sin_two_pi, sub_zero, vec2_zero]
        field_simp
      · simp
    · rintro ⟨a, θ⟩ ⟨ha, hθ0, hθ2, heq⟩
      have hy_eq : -a * (1 - Real.cos θ) = 0 := by
        simpa [invertedCycloid] using congr_arg (fun v : Plane ↦ v 1) heq
      have hx_eq : a * (θ - Real.sin θ) = xZ := by
        simpa [invertedCycloid] using congr_arg (fun v : Plane ↦ v 0) heq
      have hcos1 : Real.cos θ = 1 := by
        have : 1 - Real.cos θ = 0 := by
          rcases mul_eq_zero.mp hy_eq with h1 | h2
          · linarith
          · exact h2
        linarith
      have hθ_eq : θ = 2 * Real.pi := by
        rcases lt_or_eq_of_le hθ2 with hlt | heq2
        · exfalso
          linarith [one_sub_cos_pos hθ0 hlt]
        · exact heq2
      subst hθ_eq
      simp only [Real.sin_two_pi, sub_zero] at hx_eq
      ext
      · dsimp
        field_simp at hx_eq ⊢
        linarith
      · rfl
  · let g : ℝ → ℝ := fun θ ↦ (-yZ) * (θ - Real.sin θ) - xZ * (1 - Real.cos θ)
    have hg_deriv : ∀ θ, HasDerivAt g ((-yZ) * (1 - Real.cos θ) - xZ * Real.sin θ) θ := by
      intro θ
      have h1 : HasDerivAt (fun t ↦ (-yZ) * (t - Real.sin t)) ((-yZ) * (1 - Real.cos θ)) θ := by
        simpa using ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).const_mul (-yZ)
      have h2 : HasDerivAt (fun t ↦ xZ * (1 - Real.cos t)) (xZ * Real.sin θ) θ := by
        have hc : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - Real.cos t) (0 - (-Real.sin θ)) θ :=
          (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)
        convert hc.const_mul xZ using 1
        ring
      exact h1.sub h2
    have hg_cont : Continuous g := by fun_prop
    obtain ⟨θ₀, hθ₀_mem, hg_dec, hg_inc⟩ := cycloid_ratio_aux_deriv hx hy_lt
    have hg0 : g 0 = 0 := by simp [g]
    have h_anti : StrictAntiOn g (Set.Icc 0 θ₀) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 θ₀) hg_cont.continuousOn
        (fun x hx_in ↦ by
          rw [interior_Icc] at hx_in
          rw [(hg_deriv x).deriv]
          exact hg_dec x hx_in)
    have hg_θ₀_neg : g θ₀ < 0 := by
      have hlt := h_anti ⟨le_refl 0, le_of_lt hθ₀_mem.1⟩
        ⟨le_of_lt hθ₀_mem.1, le_refl θ₀⟩ hθ₀_mem.1
      linarith
    have hg_2pi_pos : 0 < g (2 * Real.pi) := by
      simp only [g, Real.sin_two_pi, sub_zero, Real.cos_two_pi, sub_self, mul_zero]
      have : 0 < -yZ := by linarith
      positivity
    obtain ⟨θZ, hθZ_mem, hg_θZ⟩ :=
      intermediate_value_Icc (le_of_lt hθ₀_mem.2) hg_cont.continuousOn
        ⟨le_of_lt hg_θ₀_neg, le_of_lt hg_2pi_pos⟩
    have hθZ_gt : θ₀ < θZ := by
      rcases eq_or_lt_of_le hθZ_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hθZ_lt : θZ < 2 * Real.pi := by
      rcases eq_or_lt_of_le hθZ_mem.2 with heq | hlt
      · rw [heq] at hg_θZ; linarith
      · exact hlt
    have hdenom : 0 < 1 - Real.cos θZ :=
      one_sub_cos_pos (lt_trans hθ₀_mem.1 hθZ_gt) hθZ_lt
    let aZ : ℝ := (-yZ) / (1 - Real.cos θZ)
    have haZ_pos : 0 < aZ := div_pos (by linarith) hdenom
    refine ⟨(aZ, θZ), ?_, ?_⟩
    · refine ⟨haZ_pos, lt_trans hθ₀_mem.1 hθZ_gt, le_of_lt hθZ_lt, ?_⟩
      apply plane_ext
      · simp only [invertedCycloid_zero_coord, vec2_zero, aZ]
        have hrel : (-yZ) * (θZ - Real.sin θZ) = xZ * (1 - Real.cos θZ) := by
          simp only [g] at hg_θZ; linarith
        rw [div_mul_eq_mul_div, hrel, mul_div_cancel_right₀ _ (ne_of_gt hdenom)]
      · simp only [invertedCycloid_one_coord, vec2_one, aZ]
        have hne : 1 - Real.cos θZ ≠ 0 := ne_of_gt hdenom
        field_simp
    · rintro ⟨a, θ⟩ ⟨ha, hθ0, hθ2, heq⟩
      have hx_eq : a * (θ - Real.sin θ) = xZ := by
        simpa [invertedCycloid] using congr_arg (fun v : Plane ↦ v 0) heq
      have hy_eq : -a * (1 - Real.cos θ) = yZ := by
        simpa [invertedCycloid] using congr_arg (fun v : Plane ↦ v 1) heq
      have hθ_lt2 : θ < 2 * Real.pi := by
        rcases lt_or_eq_of_le hθ2 with hlt | rfl
        · exact hlt
        · simp at hy_eq; linarith
      have hg_θ : g θ = 0 := by
        simp only [g]
        linear_combination (θ - Real.sin θ) * hy_eq + (1 - Real.cos θ) * hx_eq
      have hθ_gt_θ₀ : θ₀ < θ := by
        by_contra hle
        push Not at hle
        have hlt_zero : g θ < 0 := by
          have hlt0 := h_anti ⟨le_refl 0, le_of_lt hθ₀_mem.1⟩ ⟨le_of_lt hθ0, hle⟩ hθ0
          dsimp only at hlt0
          linarith
        linarith
      have hθ_eq : θ = θZ := by
        have hmono := strictMonoOn_of_deriv_pos (convex_Icc θ₀ (2 * Real.pi)) hg_cont.continuousOn
          (fun x hx_in ↦ by
            rw [interior_Icc] at hx_in
            rw [(hg_deriv x).deriv]
            exact hg_inc x hx_in)
        rcases lt_trichotomy θ θZ with hlt | heq | hgt
        · exfalso
          have := hmono ⟨le_of_lt hθ_gt_θ₀, le_of_lt hθ_lt2⟩
            ⟨le_of_lt hθZ_gt, le_of_lt hθZ_lt⟩ hlt
          linarith
        · exact heq
        · exfalso
          have := hmono ⟨le_of_lt hθZ_gt, le_of_lt hθZ_lt⟩
            ⟨le_of_lt hθ_gt_θ₀, le_of_lt hθ_lt2⟩ hgt
          linarith
      subst hθ_eq
      ext
      · dsimp [aZ]
        rw [eq_div_iff (ne_of_gt hdenom)]
        linarith
      · rfl

end Papers.arxiv_2507_22548
