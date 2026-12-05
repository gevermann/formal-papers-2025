module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Geometric and Deterministic Propagation Definitions for Mega-Constellations

This module defines the 3D spherical coordinate frames, circular prograde LEO orbital
geometry, user-satellite central and elevation angles, visibility cap, deterministic
signal propagation functions (channel gain, propagation delay, local direction angle,
tangential velocity, and Doppler shift), and azimuthal cap-slice kernels studied in
Sections I–IV of `arXiv:2507.20255v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.20255».sphericalRadialUnit`, `sphericalAzimuthUnit`,
  `sphericalPolarUnit`, `localSphericalMatrix`, `sphericalPoint`: 3D spherical and
  rotated local basis vectors.
* `Papers.«arxiv-2507.20255».polarInclination`, `circularOrbitPoint`, `userPosition`,
  `lineOfSight`, `centralAngle`, `elevationDistance`, `maxCentralAngle`, `visibleCap`,
  `minCentralAngle`: LEO constellation and visibility-cap geometry.
* `Papers.«arxiv-2507.20255».channelGain`, `channelGainInv`, `propDelay`, `propDelayInv`,
  `directionAngle`, `satelliteVelocity`, `dopplerShift`, `carrierDopplerShift`:
  deterministic gain, propagation delay, and Doppler shift functions.
* `Papers.«arxiv-2507.20255».capArcLengthInner`, `capArcLength`,
  `capArcLengthCosDeriv`: azimuthal cap arc-length and derivative kernels.

## Source correspondence

* `main.tex` (`arXiv:2507.20255v1`):
  - Local spherical frame: lines 135–157.
  - LEO constellation, central angle, elevation angle, and `\label{eq:vis_cap}`:
    lines 178–254.
  - Signal propagation functions (`\label{prop:pl}`, `\label{prop:delay}`,
    `\label{thm:doppler}`, `\label{eq:doppler_shift}`): lines 260–307, 662–694.
  - Azimuthal cap arc-length kernels (`\label{thm:p_cap}`, Lemma 1, Appendix B):
    lines 339–342, 395–399, 700–706.

## Formalization notes

* In `capArcLength`, the polar-angle cutoffs use the evaluated cap radius `σ` and lower
  bound `|ϕu - σ|` rather than `σ₁` and `max 0 (σ₁ - ϕu)`; see `CapProbability.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_20255

open Real

/-! ### Coordinate systems and LEO constellation geometry -/

/-- Radial unit vector `\hat{r}` at azimuthal angle `θ` and polar angle `ϕ` in 3D
Euclidean space. -/
noncomputable def sphericalRadialUnit (θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ]

theorem sphericalRadialUnit_def :
    sphericalRadialUnit = fun θ ϕ ↦
      !₂[Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ] := by rfl

@[simp]
theorem sphericalRadialUnit_apply (θ ϕ : ℝ) :
    sphericalRadialUnit θ ϕ =
      !₂[Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ] := by rfl

/-- Azimuthal unit vector `\hat{θ}` tangent to the longitude circle at azimuthal angle
`θ`. -/
noncomputable def sphericalAzimuthUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin θ, Real.cos θ, 0]

theorem sphericalAzimuthUnit_def :
    sphericalAzimuthUnit = fun θ ↦ !₂[-Real.sin θ, Real.cos θ, 0] := by rfl

@[simp]
theorem sphericalAzimuthUnit_apply (θ : ℝ) :
    sphericalAzimuthUnit θ = !₂[-Real.sin θ, Real.cos θ, 0] := by rfl

/-- Polar unit vector `\hat{ϕ}` tangent to the meridian at azimuthal angle `θ` and polar
angle `ϕ`. -/
noncomputable def sphericalPolarUnit (θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ]

theorem sphericalPolarUnit_def :
    sphericalPolarUnit = fun θ ϕ ↦
      !₂[Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ] := by rfl

@[simp]
theorem sphericalPolarUnit_apply (θ ϕ : ℝ) :
    sphericalPolarUnit θ ϕ =
      !₂[Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ] := by rfl

/-- Orthogonal `3 × 3` matrix transforming Cartesian unit vectors to the rotated local
spherical basis `(\hat{r}, \hat{θ}, \hat{ϕ})`. -/
noncomputable def localSphericalMatrix (θ ϕ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ],
    ![-Real.sin θ, Real.cos θ, 0],
    ![Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ] ]

theorem localSphericalMatrix_def :
    localSphericalMatrix = fun θ ϕ ↦
      Matrix.of ![![Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ],
        ![-Real.sin θ, Real.cos θ, 0],
        ![Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ] ] := by rfl

@[simp]
theorem localSphericalMatrix_apply (θ ϕ : ℝ) (i j : Fin 3) :
    localSphericalMatrix θ ϕ i j =
      ![![Real.sin ϕ * Real.cos θ, Real.sin ϕ * Real.sin θ, Real.cos ϕ],
        ![-Real.sin θ, Real.cos θ, 0],
        ![Real.cos ϕ * Real.cos θ, Real.cos ϕ * Real.sin θ, -Real.sin ϕ] ] i j := by rfl

/-- Point in 3D Euclidean space with spherical coordinates `(R, θ, ϕ)`. -/
noncomputable def sphericalPoint (R θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  R • sphericalRadialUnit θ ϕ

theorem sphericalPoint_def :
    sphericalPoint = fun R θ ϕ ↦ R • sphericalRadialUnit θ ϕ := by rfl

@[simp]
theorem sphericalPoint_apply (R θ ϕ : ℝ) :
    sphericalPoint R θ ϕ = R • sphericalRadialUnit θ ϕ := by rfl

/-- Polar inclination angle `\overline{b} = π / 2 - b` corresponding to orbital
inclination `b`. -/
noncomputable def polarInclination (b : ℝ) : ℝ :=
  Real.pi / 2 - b

theorem polarInclination_def : polarInclination = fun b ↦ Real.pi / 2 - b := by rfl

@[simp]
theorem polarInclination_apply (b : ℝ) : polarInclination b = Real.pi / 2 - b := by rfl

/-- Position on a circular prograde orbit of radius `R`, ascending-node longitude `θ₀`,
inclination `b`, and argument of latitude `ω`. -/
noncomputable def circularOrbitPoint (R θ₀ b ω : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R * (Real.cos θ₀ * Real.cos ω - Real.sin θ₀ * Real.cos b * Real.sin ω),
    R * (Real.sin θ₀ * Real.cos ω + Real.cos θ₀ * Real.cos b * Real.sin ω),
    R * (Real.sin b * Real.sin ω)]

theorem circularOrbitPoint_def :
    circularOrbitPoint = fun R θ₀ b ω ↦
      !₂[R * (Real.cos θ₀ * Real.cos ω - Real.sin θ₀ * Real.cos b * Real.sin ω),
        R * (Real.sin θ₀ * Real.cos ω + Real.cos θ₀ * Real.cos b * Real.sin ω),
        R * (Real.sin b * Real.sin ω)] := by rfl

@[simp]
theorem circularOrbitPoint_apply (R θ₀ b ω : ℝ) :
    circularOrbitPoint R θ₀ b ω =
      !₂[R * (Real.cos θ₀ * Real.cos ω - Real.sin θ₀ * Real.cos b * Real.sin ω),
        R * (Real.sin θ₀ * Real.cos ω + Real.cos θ₀ * Real.cos b * Real.sin ω),
        R * (Real.sin b * Real.sin ω)] := by rfl

/-- Stationary user position on the `y`-`z` plane (`θ_u = π / 2`) at Earth radius `r` and
polar angle `ϕu`. -/
noncomputable def userPosition (r ϕu : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sphericalPoint r (Real.pi / 2) ϕu

theorem userPosition_def :
    userPosition = fun r ϕu ↦ sphericalPoint r (Real.pi / 2) ϕu := by rfl

@[simp]
theorem userPosition_apply (r ϕu : ℝ) :
    userPosition r ϕu = sphericalPoint r (Real.pi / 2) ϕu := by rfl

/-- Line-of-sight vector `d = s - u` from the user at `(r, π / 2, ϕu)` to a satellite at
`(R, θ, ϕ)`. -/
noncomputable def lineOfSight (r R ϕu θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sphericalPoint R θ ϕ - userPosition r ϕu

theorem lineOfSight_def :
    lineOfSight = fun r R ϕu θ ϕ ↦ sphericalPoint R θ ϕ - userPosition r ϕu := by rfl

@[simp]
theorem lineOfSight_apply (r R ϕu θ ϕ : ℝ) :
    lineOfSight r R ϕu θ ϕ = sphericalPoint R θ ϕ - userPosition r ϕu := by rfl

/-- User-satellite central angle `σ(θ, ϕ)` for a user at `(r, π / 2, ϕu)` and satellite
angular coordinates `(θ, ϕ)`. -/
noncomputable def centralAngle (ϕu θ ϕ : ℝ) : ℝ :=
  Real.arccos (Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ)

theorem centralAngle_def :
    centralAngle = fun ϕu θ ϕ ↦
      Real.arccos (Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ) := by rfl

@[simp]
theorem centralAngle_apply (ϕu θ ϕ : ℝ) :
    centralAngle ϕu θ ϕ =
      Real.arccos (Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ) := by rfl

/-- User-satellite Euclidean distance expressed as a function of the topocentric
elevation angle `ψ`. -/
noncomputable def elevationDistance (r R ψ : ℝ) : ℝ :=
  r * (√((R / r) ^ 2 - Real.cos ψ ^ 2) - Real.sin ψ)

theorem elevationDistance_def :
    elevationDistance = fun r R ψ ↦
      r * (√((R / r) ^ 2 - Real.cos ψ ^ 2) - Real.sin ψ) := by rfl

@[simp]
theorem elevationDistance_apply (r R ψ : ℝ) :
    elevationDistance r R ψ = r * (√((R / r) ^ 2 - Real.cos ψ ^ 2) - Real.sin ψ) := by rfl

/-- Maximum user-satellite central angle `σ₁(ψmin)` corresponding to minimum elevation
angle `ψmin`. -/
noncomputable def maxCentralAngle (r R ψmin : ℝ) : ℝ :=
  Real.arccos ((r ^ 2 + R ^ 2 - elevationDistance r R ψmin ^ 2) / (2 * r * R))

theorem maxCentralAngle_def :
    maxCentralAngle = fun r R ψmin ↦
      Real.arccos ((r ^ 2 + R ^ 2 - elevationDistance r R ψmin ^ 2) / (2 * r * R)) := by rfl

@[simp]
theorem maxCentralAngle_apply (r R ψmin : ℝ) :
    maxCentralAngle r R ψmin =
      Real.arccos ((r ^ 2 + R ^ 2 - elevationDistance r R ψmin ^ 2) / (2 * r * R)) := by rfl

/-- Visible spherical cap `{ (θ, ϕ) ∈ [0, 2π] × [\overline{b}, π - \overline{b}] |
σ(θ, ϕ) ≤ σ₁ }` sliced by orbital inclination `b`. -/
noncomputable def visibleCap (b ϕu σ₁ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi ∧
    polarInclination b ≤ p.2 ∧ p.2 ≤ Real.pi - polarInclination b ∧
    centralAngle ϕu p.1 p.2 ≤ σ₁}

theorem visibleCap_def (b ϕu σ₁ : ℝ) :
    visibleCap b ϕu σ₁ =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi ∧
        polarInclination b ≤ p.2 ∧ p.2 ≤ Real.pi - polarInclination b ∧
        centralAngle ϕu p.1 p.2 ≤ σ₁} := by rfl

@[simp]
theorem mem_visibleCap_iff {b ϕu σ₁ : ℝ} {p : ℝ × ℝ} :
    p ∈ visibleCap b ϕu σ₁ ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi ∧
        polarInclination b ≤ p.2 ∧ p.2 ≤ Real.pi - polarInclination b ∧
        centralAngle ϕu p.1 p.2 ≤ σ₁ := by rfl

/-- Minimum central angle `σmin = max 0 (\overline{b} - ϕu)` achieved on a nonempty
visible cap for northern-hemisphere user polar angle `ϕu`. -/
noncomputable def minCentralAngle (b ϕu : ℝ) : ℝ :=
  max 0 (polarInclination b - ϕu)

theorem minCentralAngle_def :
    minCentralAngle = fun b ϕu ↦ max 0 (polarInclination b - ϕu) := by rfl

@[simp]
theorem minCentralAngle_apply (b ϕu : ℝ) :
    minCentralAngle b ϕu = max 0 (polarInclination b - ϕu) := by rfl

/-! ### Deterministic signal propagation functions -/

/-- Satellite channel power gain `G(σ) = (r^2 + R^2 - 2 r R \cos σ)⁻¹` at central angle
`σ`. -/
noncomputable def channelGain (r R σ : ℝ) : ℝ :=
  (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ)⁻¹

theorem channelGain_def :
    channelGain = fun r R σ ↦ (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ)⁻¹ := by rfl

@[simp]
theorem channelGain_apply (r R σ : ℝ) :
    channelGain r R σ = (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ)⁻¹ := by rfl

/-- Inverse channel gain function `G⁻¹(g) = \arccos((g (r^2 + R^2) - 1) / (2 g r R))`. -/
noncomputable def channelGainInv (r R g : ℝ) : ℝ :=
  Real.arccos ((g * (r ^ 2 + R ^ 2) - 1) / (2 * g * r * R))

theorem channelGainInv_def :
    channelGainInv = fun r R g ↦
      Real.arccos ((g * (r ^ 2 + R ^ 2) - 1) / (2 * g * r * R)) := by rfl

@[simp]
theorem channelGainInv_apply (r R g : ℝ) :
    channelGainInv r R g =
      Real.arccos ((g * (r ^ 2 + R ^ 2) - 1) / (2 * g * r * R)) := by rfl

/-- Propagation delay `T(σ) = c⁻¹ \sqrt{r^2 + R^2 - 2 r R \cos σ}` at central angle `σ`
for speed of light `c`. -/
noncomputable def propDelay (r R c σ : ℝ) : ℝ :=
  c⁻¹ * √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ)

theorem propDelay_def :
    propDelay = fun r R c σ ↦ c⁻¹ * √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ) := by rfl

@[simp]
theorem propDelay_apply (r R c σ : ℝ) :
    propDelay r R c σ = c⁻¹ * √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ) := by rfl

/-- Inverse propagation delay function
`T⁻¹(τ) = \arccos((r^2 + R^2 - c^2 τ^2) / (2 r R))`. -/
noncomputable def propDelayInv (r R c τ : ℝ) : ℝ :=
  Real.arccos ((r ^ 2 + R ^ 2 - c ^ 2 * τ ^ 2) / (2 * r * R))

theorem propDelayInv_def :
    propDelayInv = fun r R c τ ↦
      Real.arccos ((r ^ 2 + R ^ 2 - c ^ 2 * τ ^ 2) / (2 * r * R)) := by rfl

@[simp]
theorem propDelayInv_apply (r R c τ : ℝ) :
    propDelayInv r R c τ =
      Real.arccos ((r ^ 2 + R ^ 2 - c ^ 2 * τ ^ 2) / (2 * r * R)) := by rfl

/-- Local orbital direction angle `β_a(ϕ) = a \arccos(\cos b / \sin ϕ)` for orbital
inclination `b` and ascending/descending indicator `a ∈ {1, -1}`. -/
noncomputable def directionAngle (b a ϕ : ℝ) : ℝ :=
  a * Real.arccos (Real.cos b / Real.sin ϕ)

theorem directionAngle_def :
    directionAngle = fun b a ϕ ↦ a * Real.arccos (Real.cos b / Real.sin ϕ) := by rfl

@[simp]
theorem directionAngle_apply (b a ϕ : ℝ) :
    directionAngle b a ϕ = a * Real.arccos (Real.cos b / Real.sin ϕ) := by rfl

/-- Tangential 3D velocity vector `v (\cos β \hat{θ} - \sin β \hat{ϕ})` of a satellite
moving at speed `v` with local direction angle `β` at `(R, θ, ϕ)`. -/
noncomputable def satelliteVelocity (v θ ϕ β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  v • (Real.cos β • sphericalAzimuthUnit θ - Real.sin β • sphericalPolarUnit θ ϕ)

theorem satelliteVelocity_def :
    satelliteVelocity = fun v θ ϕ β ↦
      v • (Real.cos β • sphericalAzimuthUnit θ - Real.sin β • sphericalPolarUnit θ ϕ) := by rfl

@[simp]
theorem satelliteVelocity_apply (v θ ϕ β : ℝ) :
    satelliteVelocity v θ ϕ β =
      v • (Real.cos β • sphericalAzimuthUnit θ - Real.sin β • sphericalPolarUnit θ ϕ) := by rfl

/-- Normalised Doppler shift `V_a(θ, ϕ)` of a satellite at `(R, θ, ϕ)` with speed `v`,
orbital inclination `b`, and direction mark `a` relative to a user at `(r, π / 2, ϕu)`. -/
noncomputable def dopplerShift (r R v b ϕu a θ ϕ : ℝ) : ℝ :=
  (v * r / ‖lineOfSight r R ϕu θ ϕ‖) *
    (-Real.cos (directionAngle b a ϕ) * Real.cos θ * Real.sin ϕu -
      Real.sin (directionAngle b a ϕ) *
        (Real.sin ϕ * Real.cos ϕu - Real.cos ϕ * Real.sin θ * Real.sin ϕu))

theorem dopplerShift_def :
    dopplerShift = fun r R v b ϕu a θ ϕ ↦
      (v * r / ‖lineOfSight r R ϕu θ ϕ‖) *
        (-Real.cos (directionAngle b a ϕ) * Real.cos θ * Real.sin ϕu -
          Real.sin (directionAngle b a ϕ) *
            (Real.sin ϕ * Real.cos ϕu - Real.cos ϕ * Real.sin θ * Real.sin ϕu)) := by rfl

@[simp]
theorem dopplerShift_apply (r R v b ϕu a θ ϕ : ℝ) :
    dopplerShift r R v b ϕu a θ ϕ =
      (v * r / ‖lineOfSight r R ϕu θ ϕ‖) *
        (-Real.cos (directionAngle b a ϕ) * Real.cos θ * Real.sin ϕu -
          Real.sin (directionAngle b a ϕ) *
            (Real.sin ϕ * Real.cos ϕu - Real.cos ϕ * Real.sin θ * Real.sin ϕu)) := by rfl

/-- Unnormalised Doppler frequency shift `(fc / c) V_a(θ, ϕ)` at carrier frequency `fc`
and speed of light `c`. -/
noncomputable def carrierDopplerShift (fc c r R v b ϕu a θ ϕ : ℝ) : ℝ :=
  (fc / c) * dopplerShift r R v b ϕu a θ ϕ

theorem carrierDopplerShift_def :
    carrierDopplerShift = fun fc c r R v b ϕu a θ ϕ ↦
      (fc / c) * dopplerShift r R v b ϕu a θ ϕ := by rfl

@[simp]
theorem carrierDopplerShift_apply (fc c r R v b ϕu a θ ϕ : ℝ) :
    carrierDopplerShift fc c r R v b ϕu a θ ϕ =
      (fc / c) * dopplerShift r R v b ϕu a θ ϕ := by rfl

/-! ### Azimuthal cap-slice arc-length kernels -/

/-- Azimuthal arc-length expression
`L₁(ϕ; σ) = π + 2 \arcsin(\csc ϕ (\cot ϕu \cos ϕ - \cos σ \csc ϕu))` for latitude
circles intersecting the cap boundary. -/
noncomputable def capArcLengthInner (ϕu σ ϕ : ℝ) : ℝ :=
  Real.pi + 2 * Real.arcsin
    ((Real.sin ϕ)⁻¹ *
      ((Real.cos ϕu / Real.sin ϕu) * Real.cos ϕ - Real.cos σ * (Real.sin ϕu)⁻¹))

theorem capArcLengthInner_def :
    capArcLengthInner = fun ϕu σ ϕ ↦
      Real.pi + 2 * Real.arcsin
        ((Real.sin ϕ)⁻¹ *
          ((Real.cos ϕu / Real.sin ϕu) * Real.cos ϕ - Real.cos σ * (Real.sin ϕu)⁻¹)) := by rfl

@[simp]
theorem capArcLengthInner_apply (ϕu σ ϕ : ℝ) :
    capArcLengthInner ϕu σ ϕ =
      Real.pi + 2 * Real.arcsin
        ((Real.sin ϕ)⁻¹ *
          ((Real.cos ϕu / Real.sin ϕu) * Real.cos ϕ - Real.cos σ * (Real.sin ϕu)⁻¹)) := by rfl

/-- Piecewise azimuthal arc length `L(ϕ; σ)` of `{θ ∈ [0, 2π] | σ(θ, ϕ) ≤ σ}` on a
non-sliced sphere at polar angle `ϕ`. -/
noncomputable def capArcLength (ϕu σ ϕ : ℝ) : ℝ :=
  if 0 ≤ ϕ ∧ ϕ ≤ max 0 (σ - ϕu) then 2 * Real.pi
  else if |ϕu - σ| < ϕ ∧ ϕ < ϕu + σ then capArcLengthInner ϕu σ ϕ
  else 0

theorem capArcLength_def :
    capArcLength = fun ϕu σ ϕ ↦
      if 0 ≤ ϕ ∧ ϕ ≤ max 0 (σ - ϕu) then 2 * Real.pi
      else if |ϕu - σ| < ϕ ∧ ϕ < ϕu + σ then capArcLengthInner ϕu σ ϕ
      else 0 := by rfl

@[simp]
theorem capArcLength_apply (ϕu σ ϕ : ℝ) :
    capArcLength ϕu σ ϕ =
      if 0 ≤ ϕ ∧ ϕ ≤ max 0 (σ - ϕu) then 2 * Real.pi
      else if |ϕu - σ| < ϕ ∧ ϕ < ϕu + σ then capArcLengthInner ϕu σ ϕ
      else 0 := by rfl

/-- Partial derivative kernel `L'(ϕ; σ)` with respect to `u = \cos σ`. -/
noncomputable def capArcLengthCosDeriv (ϕu u ϕ : ℝ) : ℝ :=
  -(2 * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) /
    √(1 - ((Real.cos ϕu / Real.sin ϕu) * (Real.cos ϕ / Real.sin ϕ) -
      u * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) ^ 2)

theorem capArcLengthCosDeriv_def :
    capArcLengthCosDeriv = fun ϕu u ϕ ↦
      -(2 * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) /
        √(1 - ((Real.cos ϕu / Real.sin ϕu) * (Real.cos ϕ / Real.sin ϕ) -
          u * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) ^ 2) := by rfl

@[simp]
theorem capArcLengthCosDeriv_apply (ϕu u ϕ : ℝ) :
    capArcLengthCosDeriv ϕu u ϕ =
      -(2 * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) /
        √(1 - ((Real.cos ϕu / Real.sin ϕu) * (Real.cos ϕ / Real.sin ϕ) -
          u * (Real.sin ϕu)⁻¹ * (Real.sin ϕ)⁻¹) ^ 2) := by rfl

end Papers.arxiv_2507_20255
