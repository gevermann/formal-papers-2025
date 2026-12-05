module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic

/-!
# Core Definitions for JPTA Satellite Acquisition (`arXiv:2512.22828v1`, Sections II & V)

This module defines the physical link parameters, planar satellite-user-Earth triangle geometry,
field of view, angle-dependent Doppler model, frequency-dependent uniform linear array steering,
joint phase-time array (JPTA) receive beamformer, continuous-time passband and discrete-time
baseband received signals, and concrete LEO benchmark instances from Sections II and V of Park,
Roberts, and Shin (`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.SatelliteLink`: Physical and array parameters of the JPTA LEO
  satellite acquisition link, with concrete Section V instance `simLink`.
- `Papers.arxiv_2512_22828.fov`, `Papers.arxiv_2512_22828.fov_def`,
  `Papers.arxiv_2512_22828.mem_fov_iff`: Angular field of view `[-π / 2 + β, π / 2 - β]`.
- `Papers.arxiv_2512_22828.dopplerCoeff`, `Papers.arxiv_2512_22828.dopplerFreq`: Horizon
  Doppler scale factor `α` and angle-dependent Doppler frequency `f_D(θ) = -α sin θ`.
- `Papers.arxiv_2512_22828.SatelliteGeometry`,
  `Papers.arxiv_2512_22828.leoThirtyDegGeometry`: Planar Euclidean satellite-user-Earth triangle
  carrier in `EuclideanSpace ℝ (Fin 2)` and concrete `30°` off-boresight LEO instance.
- `Papers.arxiv_2512_22828.arrayResponse`, `Papers.arxiv_2512_22828.channelVec`,
  `Papers.arxiv_2512_22828.jptaBeamformer`, `Papers.arxiv_2512_22828.receivedPassband`,
  `Papers.arxiv_2512_22828.effectiveChannel`, `Papers.arxiv_2512_22828.receivedBaseband`:
  Frequency-dependent ULA steering, JPTA phase-time weights, passband reception, effective scalar
  channel, and sampled baseband reception.

## Source correspondence

- Section II, field of view `\boldsymbol{\Psi}`: `SatelliteLink`, `fov`, `fov_def`, `mem_fov_iff`.
- Section II, Eqs. (1)–(3): `arrayResponse`, `channelVec`,
  `jptaBeamformer`, `receivedPassband`, `effectiveChannel`, `receivedBaseband`, and their `_def` /
  `@[simp]` API lemmas.
- Subsection II-A, Eqs. (4)–(7): `dopplerCoeff`, `dopplerFreq`,
  `SatelliteGeometry`, `leoThirtyDegGeometry`.
- Section V simulation configuration: `simLink`.

## Formalization Notes

None in this definitions module; see `Papers.arxiv_2512_22828.SystemModel` and
`README.md#formalization-notes` for Subsection II-A sign conventions.
-/

@[expose] public section

namespace Papers.arxiv_2512_22828

noncomputable section

/-- Physical and array parameters of a joint phase-time array (JPTA) LEO satellite link. -/
@[ext]
structure SatelliteLink where
  /-- Number of uniform linear array antenna elements. -/
  N : ℕ
  /-- Number of discrete-time baseband samples per acquisition time slot. -/
  L : ℕ
  /-- Array center frequency (Hz). -/
  f_c : ℝ
  /-- Single-tone pilot frequency (Hz). -/
  f_p : ℝ
  /-- Baseband sampling frequency (Hz). -/
  f_s : ℝ
  /-- Speed of light in vacuum (m/s). -/
  c : ℝ
  /-- Mean Earth radius (m). -/
  r_E : ℝ
  /-- Satellite orbital altitude above Earth's surface (m). -/
  a_sat : ℝ
  /-- Satellite orbital speed (m/s). -/
  v_sat : ℝ
  /-- Minimum elevation angle (rad) restricting the field of view. -/
  beta : ℝ
  /-- Positivity of the antenna array size. -/
  N_pos : 0 < N
  /-- Positivity of the baseband sample count. -/
  L_pos : 0 < L
  /-- Positivity of the array center frequency. -/
  f_c_pos : 0 < f_c
  /-- Positivity of the pilot frequency. -/
  f_p_pos : 0 < f_p
  /-- Positivity of the sampling frequency. -/
  f_s_pos : 0 < f_s
  /-- Positivity of the speed of light. -/
  c_pos : 0 < c
  /-- Positivity of Earth's radius. -/
  r_E_pos : 0 < r_E
  /-- Positivity of the satellite orbital altitude. -/
  a_sat_pos : 0 < a_sat
  /-- Positivity of the satellite orbital speed. -/
  v_sat_pos : 0 < v_sat
  /-- Nonnegativity of the minimum elevation angle. -/
  beta_nonneg : 0 ≤ beta
  /-- Upper bound ensuring the minimum elevation angle is below zenith. -/
  beta_lt_half_pi : beta < Real.pi / 2

/-- Angular field of view `[-π / 2 + β, π / 2 - β]` determined by minimum elevation `β`. -/
def fov (beta : ℝ) : Set ℝ :=
  Set.Icc (-Real.pi / 2 + beta) (Real.pi / 2 - beta)

/-- Definitional unfolding of `fov`. -/
theorem fov_def (beta : ℝ) :
    fov beta = Set.Icc (-Real.pi / 2 + beta) (Real.pi / 2 - beta) :=
  rfl

/-- Characterization of membership in `fov beta`. -/
@[simp, grind =]
theorem mem_fov_iff {beta θ : ℝ} :
    θ ∈ fov beta ↔ -Real.pi / 2 + beta ≤ θ ∧ θ ≤ Real.pi / 2 - beta :=
  Set.mem_Icc

/-- Maximum Doppler shift scale factor `α = f_p v_sat r_E / (c (r_E + a_sat))` (Hz). -/
def dopplerCoeff (p : SatelliteLink) : ℝ :=
  p.f_p * p.v_sat * p.r_E / (p.c * (p.r_E + p.a_sat))

/-- Definitional unfolding of `dopplerCoeff`. -/
theorem dopplerCoeff_def (p : SatelliteLink) :
    dopplerCoeff p = p.f_p * p.v_sat * p.r_E / (p.c * (p.r_E + p.a_sat)) :=
  rfl

/-- Angle-dependent Doppler frequency `f_D(θ) = -α sin θ` (Hz) for off-boresight angle `θ`. -/
def dopplerFreq (p : SatelliteLink) (θ : ℝ) : ℝ :=
  -dopplerCoeff p * Real.sin θ

/-- Definitional unfolding of `dopplerFreq`. -/
theorem dopplerFreq_def (p : SatelliteLink) (θ : ℝ) :
    dopplerFreq p θ = -dopplerCoeff p * Real.sin θ :=
  rfl

/-- Doppler frequency vanishes at boresight `θ = 0`. -/
@[simp]
theorem dopplerFreq_zero (p : SatelliteLink) : dopplerFreq p 0 = 0 := by
  simp [dopplerFreq]

/-- Doppler frequency is an odd function of off-boresight angle `θ`. -/
@[simp]
theorem dopplerFreq_neg (p : SatelliteLink) (θ : ℝ) :
    dopplerFreq p (-θ) = -dopplerFreq p θ := by
  simp [dopplerFreq, Real.sin_neg]

/-- Planar Euclidean satellite-user-Earth triangle geometry in `ℝ²`.
Earth's center `O` is placed at the origin, the user `U` sits at `(0, r_E)` with zenith
pointing along `(0, 1)`, and the satellite `S` sits at orbital radius `r_E + a_sat` at central
angle `ψ` clockwise from zenith, viewed from `U` at off-boresight angle `θ` and slant range `d`.
-/
@[ext]
structure SatelliteGeometry where
  /-- Earth center in the orbital plane. -/
  O : EuclideanSpace ℝ (Fin 2)
  /-- User terminal position on Earth's surface along the zenith axis. -/
  U : EuclideanSpace ℝ (Fin 2)
  /-- Satellite position in circular orbit of radius `r_E + a_sat`. -/
  S : EuclideanSpace ℝ (Fin 2)
  /-- Earth radius (m). -/
  r_E : ℝ
  /-- Satellite altitude above Earth's surface (m). -/
  a_sat : ℝ
  /-- Geocentric central angle between user zenith and satellite (rad). -/
  ψ : ℝ
  /-- Off-boresight angle of the satellite relative to user zenith (rad). -/
  θ : ℝ
  /-- Slant range from user terminal to satellite (m). -/
  d : ℝ
  /-- Positivity of Earth's radius. -/
  r_E_pos : 0 < r_E
  /-- Positivity of the satellite orbital altitude. -/
  a_sat_pos : 0 < a_sat
  /-- Earth center is fixed at the origin. -/
  O_eq : O = 0
  /-- User coordinates `(0, r_E)` along the zenith axis. -/
  U_eq : U = !₂[0, r_E]
  /-- Satellite coordinates `((r_E + a_sat) sin ψ, (r_E + a_sat) cos ψ)`. -/
  S_eq : S = !₂[(r_E + a_sat) * Real.sin ψ, (r_E + a_sat) * Real.cos ψ]
  /-- Horizontal projection identity `sin θ = (r_E + a_sat) sin ψ / d`. -/
  sin_theta_eq : Real.sin θ = (r_E + a_sat) * Real.sin ψ / d
  /-- Vertical projection identity `cos θ = ((r_E + a_sat) cos ψ - r_E) / d`. -/
  cos_theta_eq : Real.cos θ = ((r_E + a_sat) * Real.cos ψ - r_E) / d
  /-- Positivity of the slant range. -/
  d_pos : 0 < d

/-- Concrete non-degenerate LEO triangle witness at `30°` (`π / 6` rad) off-boresight with
`r_E = 6371` km and `a_sat = 500` km. -/
def leoThirtyDegGeometry : SatelliteGeometry :=
  let rE : ℝ := 6371e3
  let aSat : ℝ := 500e3
  let rad : ℝ := rE ^ 2 * (3 / 4) + 2 * rE * aSat + aSat ^ 2
  let dVal : ℝ := -rE * (Real.sqrt 3 / 2) + Real.sqrt rad
  let x : ℝ := dVal * (1 / 2) / (rE + aSat)
  let y : ℝ := (rE + dVal * (Real.sqrt 3 / 2)) / (rE + aSat)
  let psi : ℝ := Real.arcsin x
  have hrE_pos : 0 < rE := by dsimp [rE]; norm_num
  have haSat_pos : 0 < aSat := by dsimp [aSat]; norm_num
  have hrad_pos : 0 < rad := by dsimp [rad]; positivity
  have hd_pos : 0 < dVal := by
    have hlt : (rE * (Real.sqrt 3 / 2)) ^ 2 < rad := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp [rad, rE, aSat]
      nlinarith
    have hsqrt := Real.lt_sqrt_of_sq_lt hlt
    dsimp [dVal]
    linarith
  have hd_add_sq : (dVal + rE * (Real.sqrt 3 / 2)) ^ 2 = rad := by
    have heq : dVal + rE * (Real.sqrt 3 / 2) = Real.sqrt rad := by
      dsimp [dVal]
      ring
    rw [heq, Real.sq_sqrt hrad_pos.le]
  have hxy_sq : x ^ 2 + y ^ 2 = 1 := by
    have hden : rE + aSat ≠ 0 := by dsimp [rE, aSat]; norm_num
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [x, y]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
    have hrad_val : rad = rE ^ 2 * (3 / 4) + 2 * rE * aSat + aSat ^ 2 := rfl
    nlinarith [hd_add_sq, hrad_val, hsq3]
  have hx_le_one : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hneg_one_le_x : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hy_pos : 0 < y := by
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hnum : 0 < rE + dVal * (Real.sqrt 3 / 2) := by positivity
    have hden : 0 < rE + aSat := by positivity
    exact div_pos hnum hden
  have hsin_psi : Real.sin psi = x := Real.sin_arcsin hneg_one_le_x hx_le_one
  have hcos_psi : Real.cos psi = y := by
    rw [show psi = Real.arcsin x from rfl, Real.cos_arcsin]
    have h1x : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [h1x, Real.sqrt_sq hy_pos.le]
  { O := 0
    U := !₂[0, rE]
    S := !₂[(rE + aSat) * Real.sin psi, (rE + aSat) * Real.cos psi]
    r_E := rE
    a_sat := aSat
    ψ := psi
    θ := Real.pi / 6
    d := dVal
    r_E_pos := hrE_pos
    a_sat_pos := haSat_pos
    O_eq := rfl
    U_eq := rfl
    S_eq := rfl
    sin_theta_eq := by
      rw [Real.sin_pi_div_six, hsin_psi]
      have hden : rE + aSat ≠ 0 := by dsimp [rE, aSat]; norm_num
      dsimp [x]
      field_simp [hden]
    cos_theta_eq := by
      rw [Real.cos_pi_div_six, hcos_psi]
      have hden : rE + aSat ≠ 0 := by dsimp [rE, aSat]; norm_num
      dsimp [y]
      field_simp [hden]
      ring
    d_pos := hd_pos }

/-- Inhabitation of `SatelliteGeometry` via `leoThirtyDegGeometry`. -/
instance instInhabitedSatelliteGeometry : Inhabited SatelliteGeometry :=
  ⟨leoThirtyDegGeometry⟩

@[simp]
theorem leoThirtyDegGeometry_r_E : leoThirtyDegGeometry.r_E = 6371e3 := rfl

@[simp]
theorem leoThirtyDegGeometry_a_sat : leoThirtyDegGeometry.a_sat = 500e3 := rfl

@[simp]
theorem leoThirtyDegGeometry_theta : leoThirtyDegGeometry.θ = Real.pi / 6 := rfl

/-- Frequency-dependent uniform linear array steering vector `a(f, θ) ∈ ℂ^N` whose `n`-th
entry is `exp(-j π (f / f_c) n sin θ)`. -/
def arrayResponse (N : ℕ) (f_c f θ : ℝ) : Fin N → ℂ :=
  fun (n : Fin N) ↦
    Complex.exp (-Complex.I * Real.pi * (f / f_c) * ((n : ℕ) : ℝ) * Real.sin θ)

/-- Definitional unfolding of `arrayResponse`. -/
theorem arrayResponse_def (N : ℕ) (f_c f θ : ℝ) :
    arrayResponse N f_c f θ =
      fun (n : Fin N) ↦
        Complex.exp (-Complex.I * Real.pi * (f / f_c) * ((n : ℕ) : ℝ) * Real.sin θ) :=
  rfl

/-- Element-wise evaluation of `arrayResponse`. -/
@[simp, grind =]
theorem arrayResponse_apply (N : ℕ) (f_c f θ : ℝ) (n : Fin N) :
    arrayResponse N f_c f θ n =
      Complex.exp (-Complex.I * Real.pi * (f / f_c) * ((n : ℕ) : ℝ) * Real.sin θ) :=
  rfl

/-- Flat-fading channel vector `h_k = g_k(f_p + f_D(θ)) a(f_p + f_D(θ), θ)` for a satellite at
off-boresight angle `θ` with complex channel gain function `g_k`. -/
def channelVec (p : SatelliteLink) (g_k : ℝ → ℂ) (θ : ℝ) : Fin p.N → ℂ :=
  g_k (p.f_p + dopplerFreq p θ) •
    arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ

/-- Definitional unfolding of `channelVec`. -/
theorem channelVec_def (p : SatelliteLink) (g_k : ℝ → ℂ) (θ : ℝ) :
    channelVec p g_k θ =
      g_k (p.f_p + dopplerFreq p θ) •
        arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ :=
  rfl

/-- Element-wise evaluation of `channelVec`. -/
@[simp, grind =]
theorem channelVec_apply (p : SatelliteLink) (g_k : ℝ → ℂ) (θ : ℝ) (n : Fin p.N) :
    channelVec p g_k θ n =
      g_k (p.f_p + dopplerFreq p θ) *
        arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ n :=
  rfl

/-- Frequency-dependent JPTA receive beamformer `w(f, τ, φ) ∈ ℂ^N` with progressive time delay
`τ` and progressive phase shift `φ`, whose `n`-th entry is `exp(-j n (φ - 2π f τ))`. -/
def jptaBeamformer (N : ℕ) (f τ φ : ℝ) : Fin N → ℂ :=
  fun (n : Fin N) ↦
    Complex.exp (-Complex.I * ((n : ℕ) : ℝ) * (φ - 2 * Real.pi * f * τ))

/-- Definitional unfolding of `jptaBeamformer`. -/
theorem jptaBeamformer_def (N : ℕ) (f τ φ : ℝ) :
    jptaBeamformer N f τ φ =
      fun (n : Fin N) ↦
        Complex.exp (-Complex.I * ((n : ℕ) : ℝ) * (φ - 2 * Real.pi * f * τ)) :=
  rfl

/-- Element-wise evaluation of `jptaBeamformer`. -/
@[simp, grind =]
theorem jptaBeamformer_apply (N : ℕ) (f τ φ : ℝ) (n : Fin N) :
    jptaBeamformer N f τ φ n =
      Complex.exp (-Complex.I * ((n : ℕ) : ℝ) * (φ - 2 * Real.pi * f * τ)) :=
  rfl

/-- Continuous-time received passband signal at antenna element `n` and time `t` from `K`
satellites transmitting pilot symbols `x` at angles `θ` with channel gains `g` and passband
additive noise `z_PB`. -/
def receivedPassband (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (z_PB : ℝ → Fin p.N → ℝ)
    (t : ℝ) (n : Fin p.N) : ℝ :=
  Complex.re (∑ k : Fin K, channelVec p (g k) (θ k) n * x k *
    Complex.exp (Complex.I * 2 * Real.pi * (p.f_p + dopplerFreq p (θ k)) * t)) +
    z_PB t n

/-- Definitional unfolding of `receivedPassband`. -/
theorem receivedPassband_def (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (z_PB : ℝ → Fin p.N → ℝ)
    (t : ℝ) (n : Fin p.N) :
    receivedPassband p g θ x z_PB t n =
      Complex.re (∑ k : Fin K, channelVec p (g k) (θ k) n * x k *
        Complex.exp (Complex.I * 2 * Real.pi * (p.f_p + dopplerFreq p (θ k)) * t)) +
        z_PB t n :=
  rfl

/-- Effective scalar channel `g_k(f_p + f_D(θ)) · w(f_p + f_D(θ), τ, φ)^H a(f_p + f_D(θ), θ)`
after JPTA receive beamforming. -/
def effectiveChannel (p : SatelliteLink) (g_k : ℝ → ℂ) (θ τ φ : ℝ) : ℂ :=
  g_k (p.f_p + dopplerFreq p θ) *
    (star (jptaBeamformer p.N (p.f_p + dopplerFreq p θ) τ φ) ⬝ᵥ
      arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ)

/-- Definitional unfolding of `effectiveChannel`. -/
theorem effectiveChannel_def (p : SatelliteLink) (g_k : ℝ → ℂ) (θ τ φ : ℝ) :
    effectiveChannel p g_k θ τ φ =
      g_k (p.f_p + dopplerFreq p θ) *
        (star (jptaBeamformer p.N (p.f_p + dopplerFreq p θ) τ φ) ⬝ᵥ
          arrayResponse p.N p.f_c (p.f_p + dopplerFreq p θ) θ) :=
  rfl

/-- Discrete-time received complex baseband signal `y[ℓ]` after JPTA beamforming,
down-conversion to `f_p`, and sampling at rate `f_s`. -/
def receivedBaseband (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ)
    (z : Fin p.L → ℂ) (ℓ : Fin p.L) : ℂ :=
  ∑ k : Fin K, effectiveChannel p (g k) (θ k) τ φ * x k *
    Complex.exp
      (Complex.I * 2 * Real.pi * (dopplerFreq p (θ k) / p.f_s) * (ℓ : ℕ)) +
    z ℓ

/-- Definitional unfolding of `receivedBaseband`. -/
theorem receivedBaseband_def (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ)
    (z : Fin p.L → ℂ) (ℓ : Fin p.L) :
    receivedBaseband p g θ x τ φ z ℓ =
      ∑ k : Fin K, effectiveChannel p (g k) (θ k) τ φ * x k *
        Complex.exp
          (Complex.I * 2 * Real.pi * (dopplerFreq p (θ k) / p.f_s) * (ℓ : ℕ)) +
        z ℓ :=
  rfl

/-- Benchmark LEO satellite link configuration (`N = 64`, `L = 64`, `f_c = f_p = 20` GHz,
`f_s = 1` MHz, `a_sat = 500` km, `β = 10°`, `r_E = 6371` km, `c = 3 × 10^8` m/s,
`v_sat = 7617` m/s). -/
def simLink : SatelliteLink where
  N := 64
  L := 64
  f_c := 20e9
  f_p := 20e9
  f_s := 1e6
  c := 3e8
  r_E := 6371e3
  a_sat := 500e3
  v_sat := 7617
  beta := 10 * Real.pi / 180
  N_pos := by norm_num
  L_pos := by norm_num
  f_c_pos := by norm_num
  f_p_pos := by norm_num
  f_s_pos := by norm_num
  c_pos := by norm_num
  r_E_pos := by norm_num
  a_sat_pos := by norm_num
  v_sat_pos := by norm_num
  beta_nonneg := by positivity
  beta_lt_half_pi := by linarith [Real.pi_pos]

/-- Inhabitation of `SatelliteLink` via `simLink`. -/
instance instInhabitedSatelliteLink : Inhabited SatelliteLink :=
  ⟨simLink⟩

@[simp] theorem simLink_N : simLink.N = 64 := rfl
@[simp] theorem simLink_L : simLink.L = 64 := rfl
@[simp] theorem simLink_f_c : simLink.f_c = 20e9 := rfl
@[simp] theorem simLink_f_p : simLink.f_p = 20e9 := rfl
@[simp] theorem simLink_f_s : simLink.f_s = 1e6 := rfl
@[simp] theorem simLink_c : simLink.c = 3e8 := rfl
@[simp] theorem simLink_r_E : simLink.r_E = 6371e3 := rfl
@[simp] theorem simLink_a_sat : simLink.a_sat = 500e3 := rfl
@[simp] theorem simLink_v_sat : simLink.v_sat = 7617 := rfl
@[simp] theorem simLink_beta : simLink.beta = 10 * Real.pi / 180 := rfl

end

end Papers.arxiv_2512_22828

end
