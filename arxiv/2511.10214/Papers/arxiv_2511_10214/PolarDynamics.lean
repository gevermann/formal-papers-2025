module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, "Control strategies for
   magnetized plasma: a polar coordinates framework", arXiv:2511.10214 (v2),
   https://arxiv.org/abs/2511.10214. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Coordinate Kinematics, Lorentz Force, and PIC Time Discretization

Formalizes the two-dimensional polar-coordinate transformation, velocity frame conversion,
characteristic ordinary differential equations for magnetized electrons under a self-consistent
electric field and external axial magnetic field, and the first-order semi-implicit and explicit
Particle-In-Cell (PIC) time steps of Section 2 and Section 3.1 of
F. Ferrarese, *Control strategies for magnetized plasma: a polar coordinates framework*,
`arXiv:2511.10214v2`.

## Main declarations

* `polarPos`: Polar-to-Cartesian position map `(r, θ) ↦ (r cos θ, r sin θ)` (`eq:polar_coords`),
  identified with `polarCoord.symm`.
* `polarVel`: Polar-to-Cartesian velocity frame map
  `(θ, v_r, v_θ) ↦ (v_r cos θ - v_θ sin θ, v_r sin θ + v_θ cos θ)` (`eq:polar_coords_velocity`).
* `polarVel_sq_norm`: Isometry of the orthogonal polar velocity frame
  (`v_x^2 + v_y^2 = v_r^2 + v_θ^2`).
* `hasDerivAt_polarPos`: Time-derivative kinematic identity connecting `(ṙ, r θ̇)` to `(ẋ, ẏ)`.
* `polarCharacteristicRHS`: Right-hand side of the polar Vlasov characteristic system
  (`eq:char_curves_polar`) and equivalence with the Cartesian Lorentz force (`polarVel_lorentz_eq`).
* `semiImplicitPICStep` and `explicitPredictiveStep`: Discrete time-stepping schemes
  (`eq:PIC_scheme` and `eq:explicit_dinamics`) with affine control dependence
  (`explicitVrStep_affine`, `explicitRStep_affine`).

## Source correspondence

* `eq:polar_coords` (`book_chapter_plasmi.tex:153-155`): `polarPos`, `polarPos_eq_polarCoord_symm`.
* `eq:polar_coords_velocity` (`book_chapter_plasmi.tex:157-162`): `polarVel`, `polarVel_sq_norm`.
* `eq:char_curves_polar` (`book_chapter_plasmi.tex:224-231`): `polarCharacteristicRHS`,
  `polarVel_lorentz_eq`.
* `eq:PIC_scheme` (`book_chapter_plasmi.tex:236-243`): `semiImplicitPICStep`.
* `eq:explicit_dinamics` (`book_chapter_plasmi.tex:282-289`): `explicitPredictiveStep`,
  `explicitPredictiveStep_vel_eq_euler`, `explicitVrStep_affine`, `explicitRStep_affine`.

## Formalization notes

1. In `eq:vlasov_poisson` (`book_chapter_plasmi.tex:172-176`) and `eq:explicit_dinamics`
   (`book_chapter_plasmi.tex:287`), the angular Coriolis velocity-drift term is printed with a
   positive sign (`+v_θ v_r / r`), whereas the characteristic equations `eq:char_curves_polar`
   (`book_chapter_plasmi.tex:228-229`) and semi-implicit PIC scheme `eq:PIC_scheme`
   (`book_chapter_plasmi.tex:241`) use the true opposite signs `+v_θ^2 / r` and `-v_r v_θ / r`
   derived from differentiating `polarVel`.
2. In `eq:explicit_dinamics` (`book_chapter_plasmi.tex:286-287`), the forward Euler step for
   the magnetic force terms `± v B` from `eq:char_curves_polar` omits the time-step factor `h`
   (writing `v_{θ_m}^n B_k` and `-v_{r_m}^n B_k` instead of `h v_{θ_m}^n B_k` and
   `-h v_{r_m}^n B_k`), and line 287 omits the particle subscript `m` on `v_r^n`; restoring `h`
   and the `-` Coriolis sign makes `explicitPredictiveStep` match the consistent forward Euler
   discretization of `eq:char_curves_polar` and yields the `O(h)` / `O(h^2)` denominator scaling
   in Propositions 1 and 2.
-/

public section

namespace Papers.arxiv_2511_10214

/-- Polar-to-Cartesian position map `(r, θ) ↦ (r cos θ, r sin θ)` (`eq:polar_coords`). -/
noncomputable def polarPos (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos p.2, p.1 * Real.sin p.2)

theorem polarPos_def (p : ℝ × ℝ) :
    polarPos p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  rfl

@[simp]
theorem polarPos_fst (r θ : ℝ) : (polarPos (r, θ)).1 = r * Real.cos θ := by
  rfl

@[simp]
theorem polarPos_snd (r θ : ℝ) : (polarPos (r, θ)).2 = r * Real.sin θ := by
  rfl

/-- Agreement of `polarPos` with Mathlib's `polarCoord.symm`. -/
theorem polarPos_eq_polarCoord_symm (p : ℝ × ℝ) : polarPos p = polarCoord.symm p := by
  simp [polarPos, polarCoord]

/-- Squared Euclidean radius in Cartesian coordinates equals `r^2`. -/
theorem polarPos_sq_norm (r θ : ℝ) :
    (polarPos (r, θ)).1 ^ 2 + (polarPos (r, θ)).2 ^ 2 = r ^ 2 := by
  simp only [polarPos_fst, polarPos_snd]
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Polar-to-Cartesian velocity frame transformation at angle `θ` (`eq:polar_coords_velocity`):
`(v_r, v_θ) ↦ (v_r cos θ - v_θ sin θ, v_r sin θ + v_θ cos θ)`. -/
noncomputable def polarVel (θ vr vθ : ℝ) : ℝ × ℝ :=
  (vr * Real.cos θ - vθ * Real.sin θ, vr * Real.sin θ + vθ * Real.cos θ)

theorem polarVel_def (θ vr vθ : ℝ) :
    polarVel θ vr vθ = (vr * Real.cos θ - vθ * Real.sin θ, vr * Real.sin θ + vθ * Real.cos θ) := by
  rfl

@[simp]
theorem polarVel_fst (θ vr vθ : ℝ) :
    (polarVel θ vr vθ).1 = vr * Real.cos θ - vθ * Real.sin θ := by
  rfl

@[simp]
theorem polarVel_snd (θ vr vθ : ℝ) :
    (polarVel θ vr vθ).2 = vr * Real.sin θ + vθ * Real.cos θ := by
  rfl

/-- Squared speed invariance under the polar velocity frame map:
`v_x^2 + v_y^2 = v_r^2 + v_θ^2`. -/
theorem polarVel_sq_norm (θ vr vθ : ℝ) :
    (polarVel θ vr vθ).1 ^ 2 + (polarVel θ vr vθ).2 ^ 2 = vr ^ 2 + vθ ^ 2 := by
  simp only [polarVel_fst, polarVel_snd]
  calc
    (vr * Real.cos θ - vθ * Real.sin θ) ^ 2 + (vr * Real.sin θ + vθ * Real.cos θ) ^ 2
        = (vr ^ 2 + vθ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = vr ^ 2 + vθ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Inverse recovery of the radial velocity `v_r` from Cartesian velocity `(v_x, v_y)`. -/
theorem polarVel_inv_radial (θ vr vθ : ℝ) :
    (polarVel θ vr vθ).1 * Real.cos θ + (polarVel θ vr vθ).2 * Real.sin θ = vr := by
  simp only [polarVel_fst, polarVel_snd]
  calc
    (vr * Real.cos θ - vθ * Real.sin θ) * Real.cos θ +
        (vr * Real.sin θ + vθ * Real.cos θ) * Real.sin θ
        = vr * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = vr := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Inverse recovery of the angular velocity `v_θ` from Cartesian velocity `(v_x, v_y)`. -/
theorem polarVel_inv_angular (θ vr vθ : ℝ) :
    -(polarVel θ vr vθ).1 * Real.sin θ + (polarVel θ vr vθ).2 * Real.cos θ = vθ := by
  simp only [polarVel_fst, polarVel_snd]
  calc
    -(vr * Real.cos θ - vθ * Real.sin θ) * Real.sin θ +
        (vr * Real.sin θ + vθ * Real.cos θ) * Real.cos θ
        = vθ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = vθ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Kinematic chain rule along a differentiable trajectory `t ↦ (r(t), θ(t))`:
the Cartesian velocity `(ẋ(t), ẏ(t))` equals `polarVel (θ t) r' (r t * θ')`. -/
theorem hasDerivAt_polarPos {r θ : ℝ → ℝ} {t r' θ' : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarPos (r s, θ s)) (polarVel (θ t) r' (r t * θ')) t := by
  have hx : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t)) t := by
    have h1 := hr.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ)
    have h2 : r' * (Real.cos ∘ θ) t + r t * (-Real.sin (θ t) * θ') =
        r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t) := by
      dsimp [Function.comp]
      ring
    rwa [h2] at h1
  have hy : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
      (r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) t := by
    have h1 := hr.mul ((Real.hasDerivAt_sin (θ t)).comp t hθ)
    have h2 : r' * (Real.sin ∘ θ) t + r t * (Real.cos (θ t) * θ') =
        r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t) := by
      dsimp [Function.comp]
      ring
    rwa [h2] at h1
  exact hx.prodMk hy

/-- Polar phase-space state `(r, θ, v_r, v_θ)` of a single charged particle. -/
@[ext]
structure PolarParticle where
  /-- Radial coordinate `r`. -/
  r : ℝ
  /-- Angular coordinate `θ`. -/
  θ : ℝ
  /-- Radial velocity `v_r = ṙ`. -/
  vr : ℝ
  /-- Angular velocity `v_θ = r θ̇`. -/
  vθ : ℝ

/-- Right-hand side of the polar Vlasov characteristic ODE system (`eq:char_curves_polar`)
for electric field `(E_r, E_θ)` and axial magnetic field `B` (`𝐁 = (0, 0, B)`). -/
noncomputable def polarCharacteristicRHS (Er Eθ B : ℝ) (p : PolarParticle) : PolarParticle where
  r := p.vr
  θ := p.vθ / p.r
  vr := Er + p.vθ * (B + p.vθ / p.r)
  vθ := Eθ - p.vr * (B + p.vθ / p.r)

theorem polarCharacteristicRHS_def (Er Eθ B : ℝ) (p : PolarParticle) :
    polarCharacteristicRHS Er Eθ B p =
      ⟨p.vr, p.vθ / p.r, Er + p.vθ * (B + p.vθ / p.r), Eθ - p.vr * (B + p.vθ / p.r)⟩ := by
  rfl

/-- Exact equivalence between the polar characteristic acceleration (`eq:char_curves_polar`)
and the planar Cartesian Lorentz force `𝐄 + 𝐯 × 𝐁` for `𝐁 = (0, 0, B)`:
rotating the polar acceleration `(v̇_r, v̇_θ)` by `θ` and subtracting the Coriolis/centrifugal
terms yields `(E_x + v_y B, E_y - v_x B)`. -/
theorem polarVel_lorentz_eq (r θ vr vθ Er Eθ B : ℝ) :
    let rhs := polarCharacteristicRHS Er Eθ B ⟨r, θ, vr, vθ⟩
    let v := polarVel θ vr vθ
    let E := polarVel θ Er Eθ
    (polarVel θ (rhs.vr - vθ ^ 2 / r) (rhs.vθ + vr * vθ / r)) =
      (E.1 + v.2 * B, E.2 - v.1 * B) := by
  dsimp only [polarCharacteristicRHS, polarVel]
  ext <;> ring

/-- First-order semi-implicit Particle-In-Cell (PIC) time step (`eq:PIC_scheme`)
with step size `h`, electric field `(E_r, E_θ)`, and magnetic field `B`. -/
noncomputable def semiImplicitPICStep (h Er Eθ B : ℝ) (p : PolarParticle) : PolarParticle :=
  let ω := B + p.vθ / p.r
  let denom := 1 + (h * ω) ^ 2
  let vr1 := (p.vr + h * Er + h * ω * (p.vθ + h * Eθ)) / denom
  let vθ1 := (p.vθ + h * Eθ - h * ω * (p.vr + h * Er)) / denom
  let r1 := p.r + h * vr1
  let θ1 := p.θ + h * (vθ1 / r1)
  ⟨r1, θ1, vr1, vθ1⟩

/-- Verification that `semiImplicitPICStep` satisfies the coupled implicit velocity relations
of `eq:PIC_scheme` whenever `1 + (h (B + v_θ^n / r^n))^2 ≠ 0` (which holds unconditionally
over `ℝ` since `(h ω)^2 ≥ 0`). -/
theorem semiImplicitPICStep_satisfies_scheme (h Er Eθ B : ℝ) (p : PolarParticle) :
    let p1 := semiImplicitPICStep h Er Eθ B p
    let ω := B + p.vθ / p.r
    p1.r = p.r + h * p1.vr ∧
      p1.θ = p.θ + h * (p1.vθ / p1.r) ∧
      p1.vr = p.vr + h * (Er + p1.vθ * ω) ∧
      p1.vθ = p.vθ + h * (Eθ - p1.vr * ω) := by
  dsimp only [semiImplicitPICStep]
  have hden : 1 + (h * (B + p.vθ / p.r)) ^ 2 ≠ 0 := by positivity
  refine ⟨rfl, rfl, ?_, ?_⟩
  · field_simp [hden]
    ring
  · field_simp [hden]
    ring

/-- One-step predictive discretized dynamics (`eq:explicit_dinamics`) with consistent Euler time
step `h` on the magnetic Lorentz force terms and consistent `-h (v_θ v_r / r)` Coriolis sign from
`eq:char_curves_polar` (`book_chapter_plasmi.tex:229`), used to derive the instantaneous feedback
controls in Section 3.1 and Section 3.2. -/
noncomputable def explicitPredictiveStep (h Er Eθ B : ℝ) (p : PolarParticle) : PolarParticle :=
  let vr1 := p.vr + h * (p.vθ ^ 2 / p.r) + h * p.vθ * B + h * Er
  let vθ1 := p.vθ - h * (p.vθ * p.vr / p.r) - h * p.vr * B + h * Eθ
  let r1 := p.r + h * vr1
  let θ1 := p.θ + h * (vθ1 / r1)
  ⟨r1, θ1, vr1, vθ1⟩

/-- Consistency of `explicitPredictiveStep` with the forward Euler velocity update of
`polarCharacteristicRHS` (`eq:char_curves_polar`). -/
theorem explicitPredictiveStep_vel_eq_euler (h Er Eθ B : ℝ) (p : PolarParticle) :
    let p1 := explicitPredictiveStep h Er Eθ B p
    let rhs := polarCharacteristicRHS Er Eθ B p
    p1.vr = p.vr + h * rhs.vr ∧ p1.vθ = p.vθ + h * rhs.vθ := by
  dsimp only [explicitPredictiveStep, polarCharacteristicRHS]
  constructor <;> ring

/-- Uncontrolled one-step radial velocity drift `a_i` in `eq:explicit_dinamics`. -/
noncomputable def explicitVrDrift (h Er : ℝ) (p : PolarParticle) : ℝ :=
  p.vr + h * (p.vθ ^ 2 / p.r) + h * Er

theorem explicitVrDrift_def (h Er : ℝ) (p : PolarParticle) :
    explicitVrDrift h Er p = p.vr + h * (p.vθ ^ 2 / p.r) + h * Er := by
  rfl

/-- Exact affine dependence of the predicted radial velocity `v_r^{n+1}` on the scalar
magnetic control `B`: `v_r^{n+1}(B) = a + h v_θ^n B`. -/
theorem explicitVrStep_affine (h Er Eθ B : ℝ) (p : PolarParticle) :
    (explicitPredictiveStep h Er Eθ B p).vr = explicitVrDrift h Er p + h * p.vθ * B := by
  simp only [explicitPredictiveStep, explicitVrDrift]
  ring

/-- Exact affine dependence of the predicted radial position `r^{n+1}` on the scalar
magnetic control `B`: `r^{n+1}(B) = (r^n + h a) + (h^2 v_θ^n) B`. -/
theorem explicitRStep_affine (h Er Eθ B : ℝ) (p : PolarParticle) :
    (explicitPredictiveStep h Er Eθ B p).r =
      p.r + h * explicitVrDrift h Er p + h ^ 2 * p.vθ * B := by
  simp only [explicitPredictiveStep, explicitVrDrift]
  ring

/-- Uniqueness of the semi-implicit PIC update (`eq:PIC_scheme`): any state `q` satisfying the
coupled implicit velocity and position equations equals `semiImplicitPICStep h Er Eθ B p`. -/
theorem semiImplicitPICStep_unique (h Er Eθ B : ℝ) (p q : PolarParticle)
    (hr : q.r = p.r + h * q.vr)
    (hθ : q.θ = p.θ + h * (q.vθ / q.r))
    (hvr : q.vr = p.vr + h * (Er + q.vθ * (B + p.vθ / p.r)))
    (hvθ : q.vθ = p.vθ + h * (Eθ - q.vr * (B + p.vθ / p.r))) :
    q = semiImplicitPICStep h Er Eθ B p := by
  let ω := B + p.vθ / p.r
  have hden : 1 + (h * ω) ^ 2 ≠ 0 := by positivity
  have hvr_eq : q.vr = (p.vr + h * Er + h * ω * (p.vθ + h * Eθ)) / (1 + (h * ω) ^ 2) := by
    rw [eq_div_iff hden]
    linear_combination hvr + h * ω * hvθ
  have hvθ_eq : q.vθ = (p.vθ + h * Eθ - h * ω * (p.vr + h * Er)) / (1 + (h * ω) ^ 2) := by
    rw [eq_div_iff hden]
    linear_combination hvθ - h * ω * hvr
  ext
  · dsimp only [semiImplicitPICStep]
    rw [hr, hvr_eq]
  · dsimp only [semiImplicitPICStep]
    rw [hθ, hr, hvr_eq, hvθ_eq]
  · exact hvr_eq
  · exact hvθ_eq

/-- Initial spatial density for the Diocotron instability benchmark (`eq:rho0`):
`ρ_0(r, θ) = (1 / (2 π)) (1 + α cos(k θ)) exp(-4 (r - 6.5)^2)`. -/
noncomputable def diocotronInitialSpatialDensity (α : ℝ) (k : ℕ) (r θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + α * Real.cos ((k : ℝ) * θ)) * Real.exp (-4 * (r - 13 / 2) ^ 2)

theorem diocotronInitialSpatialDensity_def (α : ℝ) (k : ℕ) (r θ : ℝ) :
    diocotronInitialSpatialDensity α k r θ =
      (1 / (2 * Real.pi)) * (1 + α * Real.cos ((k : ℝ) * θ)) *
        Real.exp (-4 * (r - 13 / 2) ^ 2) := by
  rfl

/-- Nonnegativity of `diocotronInitialSpatialDensity` whenever `|α| ≤ 1`. -/
theorem diocotronInitialSpatialDensity_nonneg {α : ℝ} (hα : |α| ≤ 1) (k : ℕ) (r θ : ℝ) :
    0 ≤ diocotronInitialSpatialDensity α k r θ := by
  unfold diocotronInitialSpatialDensity
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcos : -1 ≤ α * Real.cos ((k : ℝ) * θ) := by
    have h1 : |α * Real.cos ((k : ℝ) * θ)| ≤ 1 := by
      rw [abs_mul]
      calc
        |α| * |Real.cos ((k : ℝ) * θ)| ≤ 1 * 1 :=
          mul_le_mul hα (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (abs_le.mp h1).1
  have hfac : 0 ≤ 1 + α * Real.cos ((k : ℝ) * θ) := by linarith
  positivity

/-- `2π`-periodicity in the angular coordinate `θ` of `diocotronInitialSpatialDensity` for any
integer mode `k : ℕ`. -/
theorem diocotronInitialSpatialDensity_periodic (α : ℝ) (k : ℕ) (r θ : ℝ) :
    diocotronInitialSpatialDensity α k r (θ + 2 * Real.pi) =
      diocotronInitialSpatialDensity α k r θ := by
  unfold diocotronInitialSpatialDensity
  have harg : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Initial phase-space density for the Diocotron instability benchmark (`eq:diocotron`):
`f_0(r, θ, v_r, v_θ) = ρ_0(r, θ) exp(-(v_r^2 + v_θ^2) / 2)`. -/
noncomputable def diocotronInitialDensity (α : ℝ) (k : ℕ) (p : PolarParticle) : ℝ :=
  diocotronInitialSpatialDensity α k p.r p.θ * Real.exp (-(p.vr ^ 2 + p.vθ ^ 2) / 2)

/-- Nonnegativity of `diocotronInitialDensity` whenever `|α| ≤ 1`. -/
theorem diocotronInitialDensity_nonneg {α : ℝ} (hα : |α| ≤ 1) (k : ℕ) (p : PolarParticle) :
    0 ≤ diocotronInitialDensity α k p := by
  unfold diocotronInitialDensity
  exact mul_nonneg (diocotronInitialSpatialDensity_nonneg hα k p.r p.θ) (Real.exp_pos _).le

attribute [nolint defsWithUnderscore]
  polarPos polarVel PolarParticle.r PolarParticle.θ PolarParticle.vr PolarParticle.vθ
  polarCharacteristicRHS semiImplicitPICStep explicitPredictiveStep explicitVrDrift
  diocotronInitialSpatialDensity diocotronInitialDensity

end Papers.arxiv_2511_10214
end
