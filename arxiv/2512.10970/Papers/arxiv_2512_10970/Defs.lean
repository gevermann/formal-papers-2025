module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulei Wang, Yalin Liu, Yaru Fu, Yuanwei
   Liu, "Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter
   Communication", arXiv:2512.10970 (v1), https://arxiv.org/abs/2512.10970v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# System, Channel, and Detection Definitions for PA-Assisted Covert Backscatter Communication

This module formalizes the three-dimensional spatial geometry, waveguide and free-space complex
channel models, backscatter power transfer, achievable uplink transmission rate, log-uniform noise
uncertainty measure at the eavesdropper (Eve), binary hypothesis detection error probabilities,
and bounded location/CSI uncertainty models from Sections II and III of Yulei Wang, Yalin Liu,
Yaru Fu, and Yuanwei Liu, *"Uplink Rate Maximization for Pinching Antenna- Assisted Covert
Backscatter Communication"*, `arXiv:2512.10970v1`.

## Main declarations

- `Papers.arxiv_2512_10970.point3D`: canonical 3D Euclidean point constructor in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2512_10970.RoomGeometry`: indoor rectangular service room dimensions `(L, D, H)`
  and ceiling waveguide transverse coordinates `(y_w^t, y_w^r)`.
- `Papers.arxiv_2512_10970.tpaPoint`, `rpaPoint`, `tpaFeedPoint`, `rpaFeedPoint`, `floorPoint`:
  3D coordinates of the transmit/receive pinching antennas, waveguide feed points, and floor nodes.
- `Papers.arxiv_2512_10970.guidedWavelength`, `refPathLoss`, `downlinkChannel`, `uplinkChannel`,
  `bdToEveLargeScale`, `bdToEveChannel`: complex channel coefficients with waveguide and
  free-space phase shifts and distance-dependent path loss.
- `Papers.arxiv_2512_10970.harvestedPower`, `receivedSignalPower`, `uplinkSNR`, `uplinkRate`:
  harvested RF power at the backscatter device (BD), backscattered power and SNR at the receive
  pinching antenna (RPA), and Shannon uplink transmission rate.
- `Papers.arxiv_2512_10970.eveNullSignalPower`, `eveAltSignalPower`, `noiseLower`, `noiseUpper`,
  `noiseUncertaintyDensity`, `noiseUncertaintyMeasure`: Eve's received signal powers under `ℋ₀`
  and `ℋ₁` and the log-uniform noise-power distribution induced by uniform dB uncertainty.
- `Papers.arxiv_2512_10970.falseAlarmProb`, `missDetectionProb`, `totalDEP`: false-alarm,
  miss-detection, and total detection error probabilities at Eve under `noiseUncertaintyMeasure`.
- `Papers.arxiv_2512_10970.locationUncertaintySet`, `csiUncertaintySet`,
  `worstCaseLargeScale`, `worstCaseChannelSq`, `sourceWorstCaseCSI`, `worstCaseMinDEP`:
  RPA-perspective bounded location/CSI uncertainty sets and worst-case detection error lower bound.

## Source correspondence

- Section II-A (`\label{Sec-Sys}`, lines 148–154): 3D indoor service room `𝒜`, ceiling waveguides,
  feed points, and floor node coordinates.
- Section II-B (`\label{Subsec-PA}`, equations (1)–(2), lines 156–173): complex channel models
  `h_{f_T}^i`, `h_b^{f_R}`, and `h_b^e = l_b^e g_b^e`.
- Section II-C (`\label{Eq-phase2}`, lines 185–220):
  harvested power `P_b`, received power `P_a`, SNR `γ_a`, rate `R_b`, and Eve's observation `y_e`.
- Section III-A (`\label{Eq-Eve-Power2}`, lines 227–266):
  noise uncertainty PDF `f_{σ_e^2}` and detection error probabilities `𝒫_f`, `𝒫_m`, `𝒫_total`.
- Section III-B (`\label{Eq-Pro-total-error}`, lines 276–290): bounded location uncertainty ball
  `Θ`, bounded CSI error, and worst-case minimum DEP `𝒫̌_total^*`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies analyzed in downstream modules
(`Detection.lean` and `Optimization.lean`), including the backscattering efficiency factor `ζ` in
`Δ₂ - Δ₁` versus Lemma 1 / equation (9), and the multiplicative `(1 + δ) |g̃_b^e|` versus additive
`|g̃_b^e| + δ` CSI error bound in Section III-B.
-/

public section

namespace Papers.arxiv_2512_10970

open MeasureTheory Real Set
open scoped ENNReal

/-! ### Three-Dimensional Spatial Geometry (Section II-A) -/

/-- A point `(x, y, z)` in three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def point3D (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, y, z]

@[simp]
lemma point3D_zero (x y z : ℝ) : point3D x y z 0 = x := by rfl

@[simp]
lemma point3D_one (x y z : ℝ) : point3D x y z 1 = y := by rfl

@[simp]
lemma point3D_two (x y z : ℝ) : point3D x y z 2 = z := by rfl

lemma dist_sq_point3D (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (point3D x₁ y₁ z₁) (point3D x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  · positivity

lemma dist_point3D (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (point3D x₁ y₁ z₁) (point3D x₂ y₂ z₂) =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_point3D]

/-- Dimensions `(L, D, H)` of the rectangular indoor service room `𝒜` and transverse coordinates
`(y_w^t, y_w^r)` of the transmit and receive ceiling waveguides (Section II-A). -/
@[ext]
structure RoomGeometry where
  /-- Length `L` of the room and ceiling waveguides along the x-axis (`L > 0`). -/
  length : ℝ
  /-- Width `D` of the room along the y-axis (`D > 0`). -/
  width : ℝ
  /-- Ceiling height `H` above the floor (`H > 0`). -/
  height : ℝ
  /-- Fixed y-coordinate `y_w^t` of the transmit waveguide `w_T`. -/
  yTransmit : ℝ
  /-- Fixed y-coordinate `y_w^r` of the receive waveguide `w_R`. -/
  yReceive : ℝ
  /-- Positive room length. -/
  length_pos : 0 < length
  /-- Positive room width. -/
  width_pos : 0 < width
  /-- Positive ceiling height. -/
  height_pos : 0 < height
  /-- Transmit waveguide lies within the room width `[-D/2, D/2]`. -/
  yTransmit_mem : yTransmit ∈ Icc (-width / 2) (width / 2)
  /-- Receive waveguide lies within the room width `[-D/2, D/2]`. -/
  yReceive_mem : yReceive ∈ Icc (-width / 2) (width / 2)

/-- Three-dimensional position `p_T = (x_p^t, y_w^t, H)` of the transmit pinching antenna (TPA). -/
noncomputable def tpaPoint (room : RoomGeometry) (x_t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D x_t room.yTransmit room.height

/-- Three-dimensional position `f_T = (0, y_w^t, H)` of the transmit waveguide feed point. -/
noncomputable def tpaFeedPoint (room : RoomGeometry) : EuclideanSpace ℝ (Fin 3) :=
  point3D 0 room.yTransmit room.height

/-- Three-dimensional position `p_R = (x_p^r, y_w^r, H)` of the receive pinching antenna (RPA). -/
noncomputable def rpaPoint (room : RoomGeometry) (x_r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D x_r room.yReceive room.height

/-- Three-dimensional position `f_R = (0, y_w^r, H)` of the receive waveguide feed point. -/
noncomputable def rpaFeedPoint (room : RoomGeometry) : EuclideanSpace ℝ (Fin 3) :=
  point3D 0 room.yReceive room.height

/-- Three-dimensional position `(x, y, 0)` of a node (BD or Eve) on the floor `z = 0`. -/
noncomputable def floorPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D x y 0

/-- Membership predicate for a floor point `(x, y, 0)` inside the service room floor
`[0, L] × [-D/2, D/2]`. -/
def IsInRoomFloor (room : RoomGeometry) (x y : ℝ) : Prop :=
  x ∈ Icc 0 room.length ∧ y ∈ Icc (-room.width / 2) (room.width / 2)

@[simp]
lemma isInRoomFloor_iff (room : RoomGeometry) (x y : ℝ) :
    IsInRoomFloor room x y ↔
      x ∈ Icc 0 room.length ∧ y ∈ Icc (-room.width / 2) (room.width / 2) := by rfl

lemma dist_sq_tpa_floor (room : RoomGeometry) (x_t x y : ℝ) :
    dist (tpaPoint room x_t) (floorPoint x y) ^ 2 =
      (x_t - x) ^ 2 + (room.yTransmit - y) ^ 2 + room.height ^ 2 := by
  simpa [tpaPoint, floorPoint] using
    dist_sq_point3D x_t room.yTransmit room.height x y 0

lemma dist_sq_floor_rpa (room : RoomGeometry) (x y x_r : ℝ) :
    dist (floorPoint x y) (rpaPoint room x_r) ^ 2 =
      (x_r - x) ^ 2 + (room.yReceive - y) ^ 2 + room.height ^ 2 := by
  rw [dist_comm]
  simpa [rpaPoint, floorPoint] using
    dist_sq_point3D x_r room.yReceive room.height x y 0

lemma dist_tpa_floor_pos (room : RoomGeometry) (x_t x y : ℝ) :
    0 < dist (tpaPoint room x_t) (floorPoint x y) := by
  have hsq : 0 < dist (tpaPoint room x_t) (floorPoint x y) ^ 2 := by
    rw [dist_sq_tpa_floor]
    have hH : 0 < room.height ^ 2 := sq_pos_of_pos room.height_pos
    nlinarith [sq_nonneg (x_t - x), sq_nonneg (room.yTransmit - y)]
  exact lt_of_le_of_ne dist_nonneg (fun h ↦ by simp [← h] at hsq)

lemma dist_floor_rpa_pos (room : RoomGeometry) (x y x_r : ℝ) :
    0 < dist (floorPoint x y) (rpaPoint room x_r) := by
  have hsq : 0 < dist (floorPoint x y) (rpaPoint room x_r) ^ 2 := by
    rw [dist_sq_floor_rpa]
    have hH : 0 < room.height ^ 2 := sq_pos_of_pos room.height_pos
    nlinarith [sq_nonneg (x_r - x), sq_nonneg (room.yReceive - y)]
  exact lt_of_le_of_ne dist_nonneg (fun h ↦ by simp [← h] at hsq)

/-! ### Channel and Transmission Models (Sections II-B and II-C) -/

/-- Guided wavelength `λ_g = λ / n_eff` inside the dielectric waveguide (Section II-B). -/
noncomputable def guidedWavelength (lam n_eff : ℝ) : ℝ :=
  lam / n_eff

@[simp]
lemma guidedWavelength_apply (lam n_eff : ℝ) :
    guidedWavelength lam n_eff = lam / n_eff := by rfl

/-- Free-space reference path loss `η = λ² / (16 π²)` at 1 meter (Section II-B). -/
noncomputable def refPathLoss (lam : ℝ) : ℝ :=
  lam ^ 2 / (16 * Real.pi ^ 2)

@[simp]
lemma refPathLoss_apply (lam : ℝ) :
    refPathLoss lam = lam ^ 2 / (16 * Real.pi ^ 2) := by rfl

lemma refPathLoss_pos {lam : ℝ} (hlam : 0 < lam) : 0 < refPathLoss lam := by
  rw [refPathLoss]
  positivity

/-- Unit-modulus complex phase shift `exp(-j 2π d / λ_eff)` over propagation distance `d` at
wavelength `λ_eff`. -/
noncomputable def phaseFactor (lam_eff d : ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi / lam_eff * d) : ℝ) : ℂ) * Complex.I)

@[simp]
lemma norm_phaseFactor (lam_eff d : ℝ) : ‖phaseFactor lam_eff d‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Downlink complex channel coefficient `h_{f_T}^i` from the transmit feed point `f_T` through
TPA `p_T` to a receiver point `p_i` (equation (1)). -/
noncomputable def downlinkChannel (lam n_eff : ℝ)
    (f_T p_T p_i : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  phaseFactor (guidedWavelength lam n_eff) (dist f_T p_T) *
    phaseFactor lam (dist p_T p_i) *
    ((√(refPathLoss lam) * (dist p_T p_i)⁻¹ : ℝ) : ℂ)

/-- Uplink complex channel coefficient `h_b^{f_R}` from the BD `p_b` through RPA `p_R` to the
receive feed point `f_R` (equation (2)). -/
noncomputable def uplinkChannel (lam n_eff : ℝ)
    (p_b p_R f_R : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((√(refPathLoss lam) * (dist p_b p_R)⁻¹ : ℝ) : ℂ) *
    phaseFactor lam (dist p_b p_R) *
    phaseFactor (guidedWavelength lam n_eff) (dist p_R f_R)

lemma norm_sq_downlinkChannel {lam : ℝ} (hlam : 0 ≤ refPathLoss lam) (n_eff : ℝ)
    (f_T p_T p_i : EuclideanSpace ℝ (Fin 3)) :
    ‖downlinkChannel lam n_eff f_T p_T p_i‖ ^ 2 =
      refPathLoss lam * (dist p_T p_i) ^ (-2 : ℤ) := by
  rw [downlinkChannel, norm_mul, norm_mul, norm_phaseFactor, norm_phaseFactor, one_mul, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam, zpow_neg, zpow_two]
  ring

lemma norm_sq_uplinkChannel {lam : ℝ} (hlam : 0 ≤ refPathLoss lam) (n_eff : ℝ)
    (p_b p_R f_R : EuclideanSpace ℝ (Fin 3)) :
    ‖uplinkChannel lam n_eff p_b p_R f_R‖ ^ 2 =
      refPathLoss lam * (dist p_b p_R) ^ (-2 : ℤ) := by
  rw [uplinkChannel, norm_mul, norm_mul, norm_phaseFactor, norm_phaseFactor, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam, zpow_neg, zpow_two]
  ring

/-- Large-scale fading amplitude `l_b^e = √(η · ‖b - e‖^{-α})` on the ground BD-to-Eve link
(Section II-B). -/
noncomputable def bdToEveLargeScale (eta alpha : ℝ)
    (p_b p_e : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(eta * (dist p_b p_e) ^ (-alpha))

/-- Complex BD-to-Eve channel `h_b^e = l_b^e g_b^e` combining large-scale path loss and
small-scale multipath fading `g_b^e : ℂ` (Section II-B). -/
noncomputable def bdToEveChannel (eta alpha : ℝ)
    (p_b p_e : EuclideanSpace ℝ (Fin 3)) (g_be : ℂ) : ℂ :=
  (bdToEveLargeScale eta alpha p_b p_e : ℂ) * g_be

lemma norm_sq_bdToEveChannel {eta alpha : ℝ} (heta : 0 ≤ eta)
    {p_b p_e : EuclideanSpace ℝ (Fin 3)} (hd : 0 < dist p_b p_e) (g_be : ℂ) :
    ‖bdToEveChannel eta alpha p_b p_e g_be‖ ^ 2 =
      eta * (dist p_b p_e) ^ (-alpha) * ‖g_be‖ ^ 2 := by
  have hrpow : 0 ≤ eta * (dist p_b p_e) ^ (-alpha) :=
    mul_nonneg heta (Real.rpow_nonneg hd.le _)
  rw [bdToEveChannel, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    bdToEveLargeScale, Real.sq_sqrt hrpow]

/-- Harvested RF power `P_b = P_0 ‖h_{f_T}^b‖²` at the passive BD
(equation (3)). -/
noncomputable def harvestedPower (P_0 : ℝ) (h_fTb : ℂ) : ℝ :=
  P_0 * ‖h_fTb‖ ^ 2

@[simp]
lemma harvestedPower_apply (P_0 : ℝ) (h_fTb : ℂ) :
    harvestedPower P_0 h_fTb = P_0 * ‖h_fTb‖ ^ 2 := by rfl

/-- Equation (3): waveguide and free-space phases have unit modulus, so
`P_b = P_0 η (d_{p_T}^b)^{-2}`. -/
theorem harvestedPower_eq (P_0 lam n_eff : ℝ) (hlam : 0 ≤ refPathLoss lam)
    (f_T p_T p_b : EuclideanSpace ℝ (Fin 3)) :
    harvestedPower P_0 (downlinkChannel lam n_eff f_T p_T p_b) =
      P_0 * refPathLoss lam / (dist p_T p_b) ^ 2 := by
  rw [harvestedPower, norm_sq_downlinkChannel hlam, zpow_neg, zpow_two]
  ring

/-- Received backscattered signal power `P_a = ζ κ P_b ‖h_b^{f_R}‖²` at the RPA
(equation (4)). -/
noncomputable def receivedSignalPower (zeta kappa P_b : ℝ) (h_bfR : ℂ) : ℝ :=
  zeta * kappa * P_b * ‖h_bfR‖ ^ 2

@[simp]
lemma receivedSignalPower_apply (zeta kappa P_b : ℝ) (h_bfR : ℂ) :
    receivedSignalPower zeta kappa P_b h_bfR = zeta * kappa * P_b * ‖h_bfR‖ ^ 2 := by rfl

/-- Equation (4): closed-form received backscattered signal power
`P_a = ζ κ P_0 η² (d_{p_T}^b d_b^{p_R})^{-2}`. -/
theorem receivedSignalPower_eq (zeta kappa P_0 lam n_eff : ℝ) (hlam : 0 ≤ refPathLoss lam)
    (f_T p_T p_b p_R f_R : EuclideanSpace ℝ (Fin 3)) :
    receivedSignalPower zeta kappa
        (harvestedPower P_0 (downlinkChannel lam n_eff f_T p_T p_b))
        (uplinkChannel lam n_eff p_b p_R f_R) =
      zeta * kappa * P_0 * refPathLoss lam ^ 2 /
        (dist p_T p_b * dist p_b p_R) ^ 2 := by
  rw [receivedSignalPower, harvestedPower_eq _ _ _ hlam, norm_sq_uplinkChannel hlam,
    zpow_neg, zpow_two]
  ring

/-- Uplink signal-to-noise ratio `γ_a = P_a / σ_p²` at the RPA (Section II-C). -/
noncomputable def uplinkSNR (P_a sigma_p_sq : ℝ) : ℝ :=
  P_a / sigma_p_sq

@[simp]
lemma uplinkSNR_apply (P_a sigma_p_sq : ℝ) :
    uplinkSNR P_a sigma_p_sq = P_a / sigma_p_sq := by rfl

/-- Achievable uplink backscatter transmission rate `R_b = B log₂(1 + γ_a)` (Section II-C). -/
noncomputable def uplinkRate (B gamma_a : ℝ) : ℝ :=
  B * Real.logb 2 (1 + gamma_a)

@[simp]
lemma uplinkRate_apply (B gamma_a : ℝ) :
    uplinkRate B gamma_a = B * Real.logb 2 (1 + gamma_a) := by rfl

/-! ### Eve's Radiometer Model and Log-Uniform Noise Uncertainty (Section III-A) -/

/-- Direct TPA-to-Eve signal power `Δ₁ = P_0 η (d_{p_T}^e)^{-2}` under null hypothesis `ℋ₀`
(equation (6)). -/
noncomputable def eveNullSignalPower (P_0 eta d_pTe : ℝ) : ℝ :=
  P_0 * eta / d_pTe ^ 2

@[simp]
lemma eveNullSignalPower_apply (P_0 eta d_pTe : ℝ) :
    eveNullSignalPower P_0 eta d_pTe = P_0 * eta / d_pTe ^ 2 := by rfl

/-- Combined TPA-to-Eve plus BD-to-Eve signal power `Δ₂ = Δ₁ + ζ κ P_0 ‖h_{f_T}^b‖² ‖h_b^e‖²`
under alternative hypothesis `ℋ₁` (equation (6)). -/
noncomputable def eveAltSignalPower (P_0 eta d_pTe zeta kappa d_pTb h_be_sq : ℝ) : ℝ :=
  eveNullSignalPower P_0 eta d_pTe + zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq

@[simp]
lemma eveAltSignalPower_apply (P_0 eta d_pTe zeta kappa d_pTb h_be_sq : ℝ) :
    eveAltSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq =
      eveNullSignalPower P_0 eta d_pTe + zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq := by rfl

/-- Lower bound `x̌ = σ̃_e² / ϱ` of Eve's uncertain noise power interval (Section III-A). -/
noncomputable def noiseLower (sigma_tilde_sq varrho : ℝ) : ℝ :=
  sigma_tilde_sq / varrho

@[simp]
lemma noiseLower_apply (sigma_tilde_sq varrho : ℝ) :
    noiseLower sigma_tilde_sq varrho = sigma_tilde_sq / varrho := by rfl

/-- Upper bound `x̂ = ϱ σ̃_e²` of Eve's uncertain noise power interval (Section III-A). -/
noncomputable def noiseUpper (sigma_tilde_sq varrho : ℝ) : ℝ :=
  varrho * sigma_tilde_sq

@[simp]
lemma noiseUpper_apply (sigma_tilde_sq varrho : ℝ) :
    noiseUpper sigma_tilde_sq varrho = varrho * sigma_tilde_sq := by rfl

lemma noiseLower_pos {sigma_tilde_sq varrho : ℝ} (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    0 < noiseLower sigma_tilde_sq varrho := by
  rw [noiseLower]
  positivity

lemma noiseLower_lt_noiseUpper {sigma_tilde_sq varrho : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    noiseLower sigma_tilde_sq varrho < noiseUpper sigma_tilde_sq varrho := by
  rw [noiseLower, noiseUpper, div_lt_iff₀ (by linarith)]
  have hv2 : 1 < varrho * varrho := by nlinarith
  nlinarith

/-- Probability density function `f_{σ_e²}(x) = 1 / (2 x ln ϱ)` on `[x̌, x̂]` (and `0` outside)
of Eve's uncertain noise power `σ_e²`, induced by a uniform distribution in the dB domain
`[σ̃_{e,dB}² - ϱ_dB, σ̃_{e,dB}² + ϱ_dB]` (Section III-A). -/
noncomputable def noiseUncertaintyDensity (sigma_tilde_sq varrho x : ℝ) : ℝ :=
  if x ∈ Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) then
    1 / (2 * x * Real.log varrho)
  else
    0

lemma noiseUncertaintyDensity_def (sigma_tilde_sq varrho x : ℝ) :
    noiseUncertaintyDensity sigma_tilde_sq varrho x =
      if x ∈ Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) then
        1 / (2 * x * Real.log varrho)
      else
        0 := by rfl

/-- Canonical probability measure on `ℝ` with Lebesgue density `noiseUncertaintyDensity`
representing the distribution of Eve's uncertain noise power `σ_e²` (Section III-A). -/
noncomputable def noiseUncertaintyMeasure (sigma_tilde_sq varrho : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (noiseUncertaintyDensity sigma_tilde_sq varrho x))

lemma noiseUncertaintyMeasure_def (sigma_tilde_sq varrho : ℝ) :
    noiseUncertaintyMeasure sigma_tilde_sq varrho =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (noiseUncertaintyDensity sigma_tilde_sq varrho x)) := by rfl

/-- False-alarm probability `𝒫_f = ℙ(Δ₁ + σ_e² ≥ Γ_th)` at Eve under `noiseUncertaintyMeasure`
(equation (7)). -/
noncomputable def falseAlarmProb (sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ) : ℝ :=
  (noiseUncertaintyMeasure sigma_tilde_sq varrho {x : ℝ | Gamma_th ≤ Delta_1 + x}).toReal

lemma falseAlarmProb_def (sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ) :
    falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th =
      (noiseUncertaintyMeasure sigma_tilde_sq varrho {x : ℝ | Gamma_th ≤ Delta_1 + x}).toReal := by
  rfl

/-- Miss-detection probability `𝒫_m = ℙ(Δ₂ + σ_e² ≤ Γ_th)` at Eve under `noiseUncertaintyMeasure`
(equation (8)). -/
noncomputable def missDetectionProb (sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ) : ℝ :=
  (noiseUncertaintyMeasure sigma_tilde_sq varrho {x : ℝ | Delta_2 + x ≤ Gamma_th}).toReal

lemma missDetectionProb_def (sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ) :
    missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th =
      (noiseUncertaintyMeasure sigma_tilde_sq varrho {x : ℝ | Delta_2 + x ≤ Gamma_th}).toReal := by
  rfl

/-- Total detection error probability `𝒫_total = 𝒫_f + 𝒫_m` at Eve (Section III-A). -/
noncomputable def totalDEP (sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th : ℝ) : ℝ :=
  falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th +
    missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th

@[simp]
lemma totalDEP_apply (sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th : ℝ) :
    totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th =
      falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th +
        missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th := by rfl

/-- Closed-form minimum total detection error probability formula
`𝒫_total^* = (2 ln ϱ)⁻¹ ln(x̂ / (x̌ + δΔ))` where `δΔ = Δ₂ - Δ₁` (Lemma 1). -/
noncomputable def minTotalDEPFormula (sigma_tilde_sq varrho deltaDelta : ℝ) : ℝ :=
  1 / (2 * Real.log varrho) *
    Real.log (noiseUpper sigma_tilde_sq varrho /
      (noiseLower sigma_tilde_sq varrho + deltaDelta))

@[simp]
lemma minTotalDEPFormula_apply (sigma_tilde_sq varrho deltaDelta : ℝ) :
    minTotalDEPFormula sigma_tilde_sq varrho deltaDelta =
      1 / (2 * Real.log varrho) *
        Real.log (noiseUpper sigma_tilde_sq varrho /
          (noiseLower sigma_tilde_sq varrho + deltaDelta)) := by rfl

/-! ### Bounded Location and CSI Uncertainty from RPA's Perspective (Section III-B) -/

/-- Bounded location estimation uncertainty ball `Θ = {e : ‖e - ẽ‖ ≤ χ}` around the estimated
eavesdropper position `ẽ` (Section III-B). -/
noncomputable def locationUncertaintySet (e_tilde : EuclideanSpace ℝ (Fin 3)) (chi : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall e_tilde chi

@[simp]
lemma mem_locationUncertaintySet_iff (e e_tilde : EuclideanSpace ℝ (Fin 3)) (chi : ℝ) :
    e ∈ locationUncertaintySet e_tilde chi ↔ dist e e_tilde ≤ chi :=
  Metric.mem_closedBall

/-- Bounded small-scale CSI estimation uncertainty disk `{g : ‖g - g̃_b^e‖ ≤ δ}` around the
estimated BD-to-Eve small-scale fading coefficient `g̃_b^e` (Section III-B). -/
noncomputable def csiUncertaintySet (g_tilde : ℂ) (delta : ℝ) : Set ℂ :=
  Metric.closedBall g_tilde delta

@[simp]
lemma mem_csiUncertaintySet_iff (g g_tilde : ℂ) (delta : ℝ) :
    g ∈ csiUncertaintySet g_tilde delta ↔ ‖g - g_tilde‖ ≤ delta := by
  rw [csiUncertaintySet, Metric.mem_closedBall, dist_eq_norm]

/-- Worst-case BD-to-Eve large-scale fading amplitude
`l̂_b^e = √(η (‖b - ẽ‖ - χ)^{-α})` attained at the closest boundary point of `Θ` toward `b`
(Section III-B). -/
noncomputable def worstCaseLargeScale (eta alpha chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(eta * (dist p_b e_tilde - chi) ^ (-alpha))

@[simp]
lemma worstCaseLargeScale_apply (eta alpha chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) :
    worstCaseLargeScale eta alpha chi p_b e_tilde =
      √(eta * (dist p_b e_tilde - chi) ^ (-alpha)) := by rfl

@[simp]
lemma bdToEveLargeScale_apply (eta alpha : ℝ)
    (p_b p_e : EuclideanSpace ℝ (Fin 3)) :
    bdToEveLargeScale eta alpha p_b p_e =
      √(eta * (dist p_b p_e) ^ (-alpha)) := by rfl

/-- Closest boundary point `e* = ẽ + (χ / ‖b - ẽ‖) (b - ẽ)` of the location uncertainty ball `Θ`
along the segment from `ẽ` toward `b` (Section III-B, line 289). -/
noncomputable def closestUncertaintyPoint (chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  e_tilde + (chi / ‖p_b - e_tilde‖) • (p_b - e_tilde)

lemma closestUncertaintyPoint_def (chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) :
    closestUncertaintyPoint chi p_b e_tilde =
      e_tilde + (chi / ‖p_b - e_tilde‖) • (p_b - e_tilde) := by rfl

/-- True supremum `|g̃_b^e| + δ` of `‖g_b^e‖` over the additive CSI uncertainty ball
`‖g_b^e - g̃_b^e‖ ≤ δ` (compare with the source's multiplicative expression `(1 + δ) g̃_b^e` in
line 287; see `README.md#formalization-notes`). -/
noncomputable def additiveWorstCaseCSI (g_tilde : ℂ) (delta : ℝ) : ℝ :=
  ‖g_tilde‖ + delta

@[simp]
lemma additiveWorstCaseCSI_apply (g_tilde : ℂ) (delta : ℝ) :
    additiveWorstCaseCSI g_tilde delta = ‖g_tilde‖ + delta := by rfl

/-- Source's multiplicative worst-case small-scale CSI expression `ĝ_b^e = (1 + δ) g̃_b^e`
written on line 287 of Section III-B. -/
noncomputable def sourceWorstCaseCSI (g_tilde : ℂ) (delta : ℝ) : ℂ :=
  ((1 + delta : ℝ) : ℂ) * g_tilde

@[simp]
lemma sourceWorstCaseCSI_apply (g_tilde : ℂ) (delta : ℝ) :
    sourceWorstCaseCSI g_tilde delta = ((1 + delta : ℝ) : ℂ) * g_tilde := by rfl

/-- Squared worst-case BD-to-Eve channel gain `|ĥ_b^e|² = (l̂_b^e)² · g_max²` parameterized by a
worst-case small-scale amplitude `g_max` (Section III-B). -/
noncomputable def worstCaseChannelSq (eta alpha chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) (g_max : ℝ) : ℝ :=
  worstCaseLargeScale eta alpha chi p_b e_tilde ^ 2 * g_max ^ 2

@[simp]
lemma worstCaseChannelSq_apply (eta alpha chi : ℝ)
    (p_b e_tilde : EuclideanSpace ℝ (Fin 3)) (g_max : ℝ) :
    worstCaseChannelSq eta alpha chi p_b e_tilde g_max =
      worstCaseLargeScale eta alpha chi p_b e_tilde ^ 2 * g_max ^ 2 := by rfl

/-- Worst-case minimum detection error lower bound `𝒫̌_total^*` from the RPA's perspective
(equation (9)), parameterized by backscattering efficiency `ζ`
(setting `ζ = 1` recovers the literal equation (9) formula). -/
noncomputable def worstCaseMinDEP (sigma_tilde_sq varrho zeta kappa P_0 h_fTb_sq h_hat_be_sq : ℝ) :
    ℝ :=
  minTotalDEPFormula sigma_tilde_sq varrho (zeta * kappa * P_0 * h_fTb_sq * h_hat_be_sq)

@[simp]
lemma worstCaseMinDEP_apply (sigma_tilde_sq varrho zeta kappa P_0 h_fTb_sq h_hat_be_sq : ℝ) :
    worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0 h_fTb_sq h_hat_be_sq =
      minTotalDEPFormula sigma_tilde_sq varrho
        (zeta * kappa * P_0 * h_fTb_sq * h_hat_be_sq) := by rfl

end Papers.arxiv_2512_10970

end
