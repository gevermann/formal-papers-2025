module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huimin Hu, Ruihong Jiang, Yanqing Xu,
Jiarui Ma, Fang Fang, "Average AoI in Pinching Antenna-assisted WPCNs with Probabilistic
LoS Blockage", arXiv:2511.05947 (v1), https://arxiv.org/abs/2511.05947.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Pinching-Antenna WPCN Geometry, Probabilistic LoS Channel, EH, and Throughput

This module formalizes the three-dimensional Euclidean waveguide geometry, probabilistic
line-of-sight (LoS) blockage channel model, linear energy-harvesting model and full-charge
threshold, and single-slot uplink transmission success probability for the pinching-antenna
(PA)-assisted wireless powered communication network (WPCN) in `arXiv:2511.05947v1` (§II.A–§II.C
and §IV).

## Main declarations

* `Papers.arxiv_2511_05947.feedPoint`, `Papers.arxiv_2511_05947.paLocation`,
  `Papers.arxiv_2511_05947.iotLocation`, and `Papers.arxiv_2511_05947.paIotDist`: 3D
  coordinates of the waveguide feed point, pinching antenna, and IoT device in
  `EuclideanSpace ℝ (Fin 3)`, together with the closed-form Euclidean distance
  `Papers.arxiv_2511_05947.paIotDist_eq_sqrt`, its square
  `Papers.arxiv_2511_05947.paIotDist_sq`, and strict distance minimization at
  `Papers.arxiv_2511_05947.closestWaveguidePos`.
* `Papers.arxiv_2511_05947.losProb`, `Papers.arxiv_2511_05947.antennaGainFactor`,
  `Papers.arxiv_2511_05947.losChannelPowerGain`, `Papers.arxiv_2511_05947.nlosChannelPowerGain`,
  `Papers.arxiv_2511_05947.channelCoeff`, and `Papers.arxiv_2511_05947.channelPowerGain`:
  exponential LoS existence probability, free-space directional channel power gain, and
  Bernoulli-gated channel model.
* `Papers.arxiv_2511_05947.harvestedEnergy`, `Papers.arxiv_2511_05947.losHarvestedEnergy`,
  `Papers.arxiv_2511_05947.IsFullChargeSlot`, and `Papers.arxiv_2511_05947.requiredLosSlots`:
  linear energy harvesting per time slot, full-charge slot condition, and required LoS charging
  slot count `⌈B_max * d(x_p)^2 / (η_eh * P_w * η * Δ_T)⌉₊`, together with the Bernoulli
  characterization `Papers.arxiv_2511_05947.isFullChargeSlot_bernoulli_iff`.
* `Papers.arxiv_2511_05947.achievableThroughput`, `Papers.arxiv_2511_05947.rateThreshold`,
  `Papers.arxiv_2511_05947.maxEffectiveDist`, `Papers.arxiv_2511_05947.txSuccessProb`,
  `Papers.arxiv_2511_05947.achievableThroughput_one_ge_iff_paIotDist_le`, and
  `Papers.arxiv_2511_05947.measureReal_achievableThroughput_ge_eq_txSuccessProb`: Shannon
  achievable throughput, effective transmission range threshold, closed-form transmission success
  probability, and its monotonicity in blockage density `β` and PA-to-device distance.

## Source correspondence

* §II.A (`AoI_PA_WPCN.tex:123-135`): `feedPoint`, `paLocation`, `iotLocation`,
  `closestWaveguidePos`, `paIotDist_closestWaveguidePos_le`,
  `paIotDist_closestWaveguidePos_lt_of_ne`.
* §II.B, Eq. (1) (`AoI_PA_WPCN.tex:141-144`): `losProb`, `losProb_pos`, `losProb_le_one`,
  `losProb_lt_one`, `losProb_antitone_beta`, `losProb_le_of_dist_le`, `losProb_lt_of_dist_lt`.
* §II.B, Eq. (2) (`AoI_PA_WPCN.tex:146-149`): `paIotDist`, `paIotDist_eq_sqrt`, `paIotDist_sq`.
* §II.B, Eq. (3) (`AoI_PA_WPCN.tex:152-155`): `antennaGainFactor`, `losChannelPowerGain`,
  `nlosChannelPowerGain`.
* §II.B, Eq. (4) (`AoI_PA_WPCN.tex:162-165`): `channelCoeff`, `channelPowerGain`,
  `channelCoeff_sq_eq_channelPowerGain`, `channelPowerGain_eq_mul_of_bernoulli`.
* §II.C, Eq. (5) (`AoI_PA_WPCN.tex:179-182`): `harvestedEnergy`, `losHarvestedEnergy`,
  `losHarvestedEnergy_eq_div`.
* §II.C, Eq. (6) (`AoI_PA_WPCN.tex:188-191`): `IsFullChargeSlot`, `requiredLosSlots`,
  `requiredLosSlots_eq_ceil_div_losHarvestedEnergy`, `isFullChargeSlot_bernoulli_iff`.
* §II.C, Eq. (7) (`AoI_PA_WPCN.tex:208-211`): `achievableThroughput`, `achievableThroughput_zero`,
  `achievableThroughput_one`.
* §II.C, Theorem 1 and Eqs. (8)–(9) (`AoI_PA_WPCN.tex:214-248`):
  `rateThreshold`, `maxEffectiveDist`, `maxEffectiveDist_mono_B_max`, `txSuccessProb`,
  `txSuccessProb_eq_zero_iff`, `achievableThroughput_one_ge_iff_paIotDist_le`,
  `measureReal_achievableThroughput_ge_eq_txSuccessProb`.
* §IV, Fig. 3 monotonicity observations (`AoI_PA_WPCN.tex:319-321,413-416`):
  `txSuccessProb_pos_iff`, `txSuccessProb_antitone_beta`, `txSuccessProb_le_of_dist_le`,
  `txSuccessProb_le_closestWaveguidePos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory Real Set

/-! ### 1. 3D Euclidean Geometry of the Waveguide, PA, and IoT Device -/

/-- Three-dimensional position $L_{\mathrm{FP}} = (0, 0, h_w)$ of the waveguide feed point in
`EuclideanSpace ℝ (Fin 3)` at height $h_w$. -/
@[nolint defsWithUnderscore]
def feedPoint (h_w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, h_w]

/-- Unfolding definition of `feedPoint`. -/
theorem feedPoint_def (h_w : ℝ) : feedPoint h_w = WithLp.toLp 2 ![0, 0, h_w] := by
  rfl

/-- Three-dimensional position $L_{\mathrm{PA}} = (x_p, 0, h_w)$ of the pinching antenna along the
waveguide aligned with the $x$-axis at height $h_w$. -/
@[nolint defsWithUnderscore]
def paLocation (x_p h_w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_p, 0, h_w]

/-- Unfolding definition of `paLocation`. -/
theorem paLocation_def (x_p h_w : ℝ) : paLocation x_p h_w = WithLp.toLp 2 ![x_p, 0, h_w] := by
  rfl

/-- Three-dimensional position $L_{\mathrm{IoTD}} = (x_u, y_u, 0)$ of the IoT device on the ground
plane $z = 0$. -/
@[nolint defsWithUnderscore]
def iotLocation (x_u y_u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_u, y_u, 0]

/-- Unfolding definition of `iotLocation`. -/
theorem iotLocation_def (x_u y_u : ℝ) : iotLocation x_u y_u = WithLp.toLp 2 ![x_u, y_u, 0] := by
  rfl

/-- Euclidean distance $d(x_p) = \|L_{\mathrm{PA}} - L_{\mathrm{IoTD}}\|_2$ between the pinching
antenna at $(x_p, 0, h_w)$ and the IoT device at $(x_u, y_u, 0)$. -/
@[nolint defsWithUnderscore]
def paIotDist (x_p x_u y_u h_w : ℝ) : ℝ :=
  dist (paLocation x_p h_w) (iotLocation x_u y_u)

/-- Unfolding definition of `paIotDist`. -/
theorem paIotDist_def (x_p x_u y_u h_w : ℝ) :
    paIotDist x_p x_u y_u h_w = dist (paLocation x_p h_w) (iotLocation x_u y_u) := by
  rfl

/-- Closed-form Euclidean distance $d(x_p) = \sqrt{(x_p - x_u)^2 + y_u^2 + h_w^2}$ between the
pinching antenna and the IoT device. -/
theorem paIotDist_eq_sqrt (x_p x_u y_u h_w : ℝ) :
    paIotDist x_p x_u y_u h_w = √((x_p - x_u) ^ 2 + y_u ^ 2 + h_w ^ 2) := by
  rw [paIotDist, paLocation, iotLocation, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.dist_eq, sq_abs, zero_sub,
    neg_sq, sub_zero]

/-- Squared Euclidean distance $d(x_p)^2 = (x_p - x_u)^2 + y_u^2 + h_w^2$ between the pinching
antenna and the IoT device. -/
@[simp, grind =]
theorem paIotDist_sq (x_p x_u y_u h_w : ℝ) :
    paIotDist x_p x_u y_u h_w ^ 2 = (x_p - x_u) ^ 2 + y_u ^ 2 + h_w ^ 2 := by
  rw [paIotDist_eq_sqrt, Real.sq_sqrt (by positivity)]

/-- The PA-to-IoT Euclidean distance is nonnegative. -/
theorem paIotDist_nonneg (x_p x_u y_u h_w : ℝ) :
    0 ≤ paIotDist x_p x_u y_u h_w :=
  dist_nonneg

/-- When the waveguide height $h_w$ is nonzero, the squared PA-to-IoT distance is strictly
positive. -/
theorem paIotDist_sq_pos_of_height_ne_zero {h_w : ℝ} (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    0 < paIotDist x_p x_u y_u h_w ^ 2 := by
  rw [paIotDist_sq]
  have hh2 : 0 < h_w ^ 2 := sq_pos_of_ne_zero hh
  have hx2 : 0 ≤ (x_p - x_u) ^ 2 := sq_nonneg _
  have hy2 : 0 ≤ y_u ^ 2 := sq_nonneg _
  linarith

/-- When the waveguide height $h_w$ is nonzero, the PA-to-IoT Euclidean distance is strictly
positive. -/
theorem paIotDist_pos_of_height_ne_zero {h_w : ℝ} (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    0 < paIotDist x_p x_u y_u h_w := by
  rw [paIotDist_eq_sqrt]
  exact Real.sqrt_pos.mpr (by
    rw [← paIotDist_sq]
    exact paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u)

/-- Placing the pinching antenna directly above the IoT device's $x$-coordinate minimizes the
unconstrained Euclidean distance $d(x_p)$. -/
theorem paIotDist_user_le (x_p x_u y_u h_w : ℝ) :
    paIotDist x_u x_u y_u h_w ≤ paIotDist x_p x_u y_u h_w := by
  rw [paIotDist_eq_sqrt, paIotDist_eq_sqrt]
  apply Real.sqrt_le_sqrt
  have hx2 : 0 ≤ (x_p - x_u) ^ 2 := sq_nonneg _
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith

/-- Any pinching antenna position $x_p \ne x_u$ yields a strictly larger Euclidean distance to the
IoT device than $x_p = x_u$. -/
theorem paIotDist_user_lt_of_ne {x_p x_u : ℝ} (hne : x_p ≠ x_u) (y_u h_w : ℝ) :
    paIotDist x_u x_u y_u h_w < paIotDist x_p x_u y_u h_w := by
  rw [paIotDist_eq_sqrt, paIotDist_eq_sqrt]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hx2 : 0 < (x_p - x_u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith

/-- Projection of the IoT device's $x$-coordinate $x_u$ onto the waveguide interval $[0, L]$,
defined as $\max(0, \min(L, x_u))$. -/
@[nolint defsWithUnderscore]
def closestWaveguidePos (L x_u : ℝ) : ℝ :=
  max 0 (min L x_u)

/-- Unfolding definition of `closestWaveguidePos`. -/
theorem closestWaveguidePos_def (L x_u : ℝ) :
    closestWaveguidePos L x_u = max 0 (min L x_u) := by
  rfl

/-- For a waveguide of nonnegative length $L \ge 0$, `closestWaveguidePos L x_u` lies in $[0, L]$.
-/
theorem closestWaveguidePos_mem_Icc {L : ℝ} (hL : 0 ≤ L) (x_u : ℝ) :
    closestWaveguidePos L x_u ∈ Set.Icc 0 L := by
  refine ⟨le_max_left 0 _, max_le hL (min_le_left L x_u)⟩

/-- When $x_u \in [0, L]$, the projected waveguide position equals $x_u$. -/
@[simp, grind =]
theorem closestWaveguidePos_eq_self {L x_u : ℝ} (hx : x_u ∈ Set.Icc 0 L) :
    closestWaveguidePos L x_u = x_u := by
  rw [closestWaveguidePos, min_eq_right hx.2, max_eq_right hx.1]

/-- For every pinching antenna position $x_p \in [0, L]$, the projected position
`closestWaveguidePos L x_u` minimizes the Euclidean distance to the IoT device along $[0, L]$. -/
theorem paIotDist_closestWaveguidePos_le {L x_p x_u : ℝ} (hx : x_p ∈ Set.Icc 0 L) (y_u h_w : ℝ) :
    paIotDist (closestWaveguidePos L x_u) x_u y_u h_w ≤ paIotDist x_p x_u y_u h_w := by
  rw [paIotDist_eq_sqrt, paIotDist_eq_sqrt]
  apply Real.sqrt_le_sqrt
  have hsq : (closestWaveguidePos L x_u - x_u) ^ 2 ≤ (x_p - x_u) ^ 2 := by
    rw [sq_le_sq]
    have hL : 0 ≤ L := le_trans hx.1 hx.2
    by_cases h1 : x_u < 0
    · have hc : closestWaveguidePos L x_u = 0 := by
        rw [closestWaveguidePos, min_eq_right (le_trans (le_of_lt h1) hL),
          max_eq_left (le_of_lt h1)]
      rw [hc, zero_sub, abs_neg, abs_of_neg h1, abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
    · push Not at h1
      by_cases h2 : x_u ≤ L
      · rw [closestWaveguidePos_eq_self ⟨h1, h2⟩, sub_self, abs_zero]
        exact abs_nonneg _
      · push Not at h2
        have hc : closestWaveguidePos L x_u = L := by
          rw [closestWaveguidePos, min_eq_left (le_of_lt h2), max_eq_right hL]
        rw [hc, abs_of_neg (by linarith), abs_of_neg (by linarith [hx.2])]
        linarith [hx.2]
  linarith

/-- Any pinching antenna position $x_p \in [0, L]$ distinct from `closestWaveguidePos L x_u` has
strictly larger Euclidean distance to the IoT device. -/
theorem paIotDist_closestWaveguidePos_lt_of_ne {L x_p x_u : ℝ} (hx : x_p ∈ Set.Icc 0 L)
    (hne : x_p ≠ closestWaveguidePos L x_u) (y_u h_w : ℝ) :
    paIotDist (closestWaveguidePos L x_u) x_u y_u h_w < paIotDist x_p x_u y_u h_w := by
  rw [paIotDist_eq_sqrt, paIotDist_eq_sqrt]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hsq : (closestWaveguidePos L x_u - x_u) ^ 2 < (x_p - x_u) ^ 2 := by
    rw [sq_lt_sq]
    have hL : 0 ≤ L := le_trans hx.1 hx.2
    by_cases h1 : x_u < 0
    · have hc : closestWaveguidePos L x_u = 0 := by
        rw [closestWaveguidePos, min_eq_right (le_trans (le_of_lt h1) hL),
          max_eq_left (le_of_lt h1)]
      have hpos : 0 < x_p := lt_of_le_of_ne hx.1 (by rwa [hc, ne_comm] at hne)
      rw [hc, zero_sub, abs_neg, abs_of_neg h1, abs_of_pos (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : x_u ≤ L
      · have hc : closestWaveguidePos L x_u = x_u := closestWaveguidePos_eq_self ⟨h1, h2⟩
        rw [hc, sub_self, abs_zero, abs_pos]
        exact sub_ne_zero.mpr (by rwa [hc] at hne)
      · push Not at h2
        have hc : closestWaveguidePos L x_u = L := by
          rw [closestWaveguidePos, min_eq_left (le_of_lt h2), max_eq_right hL]
        have hlt : x_p < L := lt_of_le_of_ne hx.2 (by rwa [hc] at hne)
        rw [hc, abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
  linarith

/-! ### 2. Probabilistic LoS Blockage and Channel Gain -/

/-- Probability $\Pr(\gamma(t) = 1) = e^{-\beta d(x_p)^2}$ that a direct line-of-sight (LoS) link
exists between the pinching antenna and the IoT device under blockage density parameter $\beta$. -/
@[nolint defsWithUnderscore]
def losProb (β x_p x_u y_u h_w : ℝ) : ℝ :=
  Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2)

/-- Unfolding definition of `losProb`. -/
theorem losProb_def (β x_p x_u y_u h_w : ℝ) :
    losProb β x_p x_u y_u h_w = Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2) := by
  rfl

/-- The LoS existence probability is strictly positive for all real parameters. -/
theorem losProb_pos (β x_p x_u y_u h_w : ℝ) :
    0 < losProb β x_p x_u y_u h_w :=
  Real.exp_pos _

/-- For nonnegative blockage density $\beta \ge 0$, the LoS existence probability is at most $1$. -/
theorem losProb_le_one {β : ℝ} (hβ : 0 ≤ β) (x_p x_u y_u h_w : ℝ) :
    losProb β x_p x_u y_u h_w ≤ 1 := by
  rw [losProb, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rw [paIotDist_sq]
  nlinarith [sq_nonneg (x_p - x_u), sq_nonneg y_u, sq_nonneg h_w]

/-- For strictly positive blockage density $\beta > 0$ and nonzero waveguide height $h_w \ne 0$,
the LoS existence probability is strictly less than $1$. -/
theorem losProb_lt_one {β h_w : ℝ} (hβ : 0 < β) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    losProb β x_p x_u y_u h_w < 1 := by
  rw [losProb, Real.exp_lt_one_iff]
  have hd : 0 < paIotDist x_p x_u y_u h_w ^ 2 := paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u
  nlinarith

/-- Increasing the blockage density parameter $\beta$ decreases the LoS existence probability. -/
theorem losProb_antitone_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x_p x_u y_u h_w : ℝ) :
    losProb β₂ x_p x_u y_u h_w ≤ losProb β₁ x_p x_u y_u h_w := by
  rw [losProb, losProb]
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ paIotDist x_p x_u y_u h_w ^ 2 := sq_nonneg _
  nlinarith

/-- For nonnegative blockage density $\beta \ge 0$, a closer pinching antenna position yields a
higher LoS existence probability. -/
theorem losProb_le_of_dist_le {β x_p₁ x_p₂ x_u y_u h_w : ℝ} (hβ : 0 ≤ β)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w) :
    losProb β x_p₂ x_u y_u h_w ≤ losProb β x_p₁ x_u y_u h_w := by
  rw [losProb, losProb]
  apply Real.exp_le_exp.mpr
  have hsq : paIotDist x_p₁ x_u y_u h_w ^ 2 ≤ paIotDist x_p₂ x_u y_u h_w ^ 2 :=
    pow_le_pow_left₀ (paIotDist_nonneg _ _ _ _) hd 2
  nlinarith

/-- For strictly positive blockage density $\beta > 0$, a strictly closer pinching antenna position
yields a strictly higher LoS existence probability. -/
theorem losProb_lt_of_dist_lt {β x_p₁ x_p₂ x_u y_u h_w : ℝ} (hβ : 0 < β)
    (hd : paIotDist x_p₁ x_u y_u h_w < paIotDist x_p₂ x_u y_u h_w) :
    losProb β x_p₂ x_u y_u h_w < losProb β x_p₁ x_u y_u h_w := by
  rw [losProb, losProb]
  apply Real.exp_lt_exp.mpr
  have hsq : paIotDist x_p₁ x_u y_u h_w ^ 2 < paIotDist x_p₂ x_u y_u h_w ^ 2 :=
    pow_lt_pow_left₀ hd (paIotDist_nonneg _ _ _ _) (by norm_num)
  nlinarith

/-- Free-space antenna gain constant $\eta = \left(\frac{c}{4\pi f_c}\right)^2$ parameterized by
the speed of light $c$ and carrier frequency $f_c$. -/
@[nolint defsWithUnderscore]
def antennaGainFactor (c f_c : ℝ) : ℝ :=
  (c / (4 * Real.pi * f_c)) ^ 2

/-- Unfolding definition of `antennaGainFactor`. -/
theorem antennaGainFactor_def (c f_c : ℝ) :
    antennaGainFactor c f_c = (c / (4 * Real.pi * f_c)) ^ 2 := by
  rfl

/-- For nonzero speed of light $c \ne 0$ and nonzero carrier frequency $f_c \ne 0$, the free-space
antenna gain factor $\eta$ is strictly positive. -/
theorem antennaGainFactor_pos {c f_c : ℝ} (hc : c ≠ 0) (hf : f_c ≠ 0) :
    0 < antennaGainFactor c f_c := by
  rw [antennaGainFactor]
  apply sq_pos_of_ne_zero
  exact div_ne_zero hc (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hf)

/-- Free-space directional LoS channel power gain $|h_{\mathrm{LoS}}(t, x_p)|^2 = \eta / d(x_p)^2$.
-/
@[nolint defsWithUnderscore]
def losChannelPowerGain (η x_p x_u y_u h_w : ℝ) : ℝ :=
  η / paIotDist x_p x_u y_u h_w ^ 2

/-- Unfolding definition of `losChannelPowerGain`. -/
theorem losChannelPowerGain_def (η x_p x_u y_u h_w : ℝ) :
    losChannelPowerGain η x_p x_u y_u h_w = η / paIotDist x_p x_u y_u h_w ^ 2 := by
  rfl

/-- For strictly positive gain constant $\eta > 0$ and nonzero waveguide height $h_w \ne 0$, the
LoS channel power gain is strictly positive. -/
theorem losChannelPowerGain_pos {η h_w : ℝ} (hη : 0 < η) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    0 < losChannelPowerGain η x_p x_u y_u h_w :=
  div_pos hη (paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u)

/-- Non-line-of-sight (NLoS) channel power gain $|h_{\mathrm{NLoS}}(t, x_p)|^2 = 0$, neglected
relative to the directional LoS path. -/
@[nolint defsWithUnderscore]
def nlosChannelPowerGain : ℝ :=
  0

/-- Unfolding definition of `nlosChannelPowerGain`. -/
theorem nlosChannelPowerGain_def : nlosChannelPowerGain = 0 := by
  rfl

/-- Channel coefficient $h(t, x_p) = \gamma(t) h_{\mathrm{LoS}}(t, x_p)$ under probabilistic LoS
blockage indicator $\gamma(t)$. -/
@[nolint defsWithUnderscore]
def channelCoeff (γ h_los : ℝ) : ℝ :=
  γ * h_los

/-- Unfolding definition of `channelCoeff`. -/
theorem channelCoeff_def (γ h_los : ℝ) : channelCoeff γ h_los = γ * h_los := by
  rfl

/-- Channel power gain $|h(t, x_p)|^2 = \gamma(t)^2 |h_{\mathrm{LoS}}(t, x_p)|^2$ under LoS
indicator $\gamma(t)$. -/
@[nolint defsWithUnderscore]
def channelPowerGain (γ η x_p x_u y_u h_w : ℝ) : ℝ :=
  γ ^ 2 * losChannelPowerGain η x_p x_u y_u h_w

/-- Unfolding definition of `channelPowerGain`. -/
theorem channelPowerGain_def (γ η x_p x_u y_u h_w : ℝ) :
    channelPowerGain γ η x_p x_u y_u h_w = γ ^ 2 * losChannelPowerGain η x_p x_u y_u h_w := by
  rfl

/-- Under an NLoS slot ($\gamma = 0$), the channel power gain vanishes. -/
@[simp, grind =]
theorem channelPowerGain_zero (η x_p x_u y_u h_w : ℝ) :
    channelPowerGain 0 η x_p x_u y_u h_w = 0 := by
  simp [channelPowerGain]

/-- Under an LoS slot ($\gamma = 1$), the channel power gain equals the LoS channel power gain. -/
@[simp, grind =]
theorem channelPowerGain_one (η x_p x_u y_u h_w : ℝ) :
    channelPowerGain 1 η x_p x_u y_u h_w = losChannelPowerGain η x_p x_u y_u h_w := by
  simp [channelPowerGain]

/-- When $h_{\mathrm{LoS}}^2 = |h_{\mathrm{LoS}}(t, x_p)|^2$, squaring `channelCoeff γ h_los`
recovers `channelPowerGain`. -/
theorem channelCoeff_sq_eq_channelPowerGain {γ h_los η x_p x_u y_u h_w : ℝ}
    (hh : h_los ^ 2 = losChannelPowerGain η x_p x_u y_u h_w) :
    channelCoeff γ h_los ^ 2 = channelPowerGain γ η x_p x_u y_u h_w := by
  rw [channelCoeff, channelPowerGain, mul_pow, hh]

/-- For a Bernoulli indicator $\gamma \in \{0, 1\}$, squaring $\gamma$ is idempotent so the channel
power gain equals $\gamma |h_{\mathrm{LoS}}(t, x_p)|^2$. -/
theorem channelPowerGain_eq_mul_of_bernoulli {γ : ℝ} (hγ : γ = 0 ∨ γ = 1)
    (η x_p x_u y_u h_w : ℝ) :
    channelPowerGain γ η x_p x_u y_u h_w = γ * losChannelPowerGain η x_p x_u y_u h_w := by
  rcases hγ with rfl | rfl <;> simp

/-! ### 3. Linear Energy Harvesting Model and Full-Charge Slot Condition -/

/-- Harvested energy $E(t, x_p) = \eta_{\mathrm{eh}} P_w |h(t, x_p)|^2 \Delta_T$ of the IoT device
in a single time slot under the linear energy harvesting model. -/
@[nolint defsWithUnderscore]
def harvestedEnergy (η_eh P_w Δ_T γ η x_p x_u y_u h_w : ℝ) : ℝ :=
  η_eh * P_w * channelPowerGain γ η x_p x_u y_u h_w * Δ_T

/-- Unfolding definition of `harvestedEnergy`. -/
theorem harvestedEnergy_def (η_eh P_w Δ_T γ η x_p x_u y_u h_w : ℝ) :
    harvestedEnergy η_eh P_w Δ_T γ η x_p x_u y_u h_w =
      η_eh * P_w * channelPowerGain γ η x_p x_u y_u h_w * Δ_T := by
  rfl

/-- Harvested energy $E_{\mathrm{LoS}}(x_p) = \eta_{\mathrm{eh}} P_w |h_{\mathrm{LoS}}(t, x_p)|^2
\Delta_T$ of the IoT device in an unblocked LoS time slot. -/
@[nolint defsWithUnderscore]
def losHarvestedEnergy (η_eh P_w Δ_T η x_p x_u y_u h_w : ℝ) : ℝ :=
  η_eh * P_w * losChannelPowerGain η x_p x_u y_u h_w * Δ_T

/-- Unfolding definition of `losHarvestedEnergy`. -/
theorem losHarvestedEnergy_def (η_eh P_w Δ_T η x_p x_u y_u h_w : ℝ) :
    losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w =
      η_eh * P_w * losChannelPowerGain η x_p x_u y_u h_w * Δ_T := by
  rfl

/-- In an NLoS time slot ($\gamma = 0$), zero energy is harvested. -/
@[simp, grind =]
theorem harvestedEnergy_zero (η_eh P_w Δ_T η x_p x_u y_u h_w : ℝ) :
    harvestedEnergy η_eh P_w Δ_T 0 η x_p x_u y_u h_w = 0 := by
  simp [harvestedEnergy]

/-- In an LoS time slot ($\gamma = 1$), the harvested energy equals `losHarvestedEnergy`. -/
@[simp, grind =]
theorem harvestedEnergy_one (η_eh P_w Δ_T η x_p x_u y_u h_w : ℝ) :
    harvestedEnergy η_eh P_w Δ_T 1 η x_p x_u y_u h_w =
      losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w := by
  simp [harvestedEnergy, losHarvestedEnergy]

/-- Closed-form expression $E_{\mathrm{LoS}}(x_p) = (\eta_{\mathrm{eh}} P_w \eta \Delta_T) /
d(x_p)^2$ for the per-slot LoS harvested energy. -/
theorem losHarvestedEnergy_eq_div (η_eh P_w Δ_T η x_p x_u y_u h_w : ℝ) :
    losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w =
      η_eh * P_w * η * Δ_T / paIotDist x_p x_u y_u h_w ^ 2 := by
  rw [losHarvestedEnergy, losChannelPowerGain]
  ring

/-- For positive physical parameters $\eta_{\mathrm{eh}}, P_w, \Delta_T, \eta > 0$ and nonzero
waveguide height $h_w \ne 0$, the LoS harvested energy per slot is strictly positive. -/
theorem losHarvestedEnergy_pos {η_eh P_w Δ_T η h_w : ℝ} (hη_eh : 0 < η_eh) (hP : 0 < P_w)
    (hΔ : 0 < Δ_T) (hη : 0 < η) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    0 < losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w := by
  rw [losHarvestedEnergy]
  have hgain : 0 < losChannelPowerGain η x_p x_u y_u h_w :=
    losChannelPowerGain_pos hη hh x_p x_u y_u
  positivity

/-- Full-charge slot predicate: slot $k$ is the exact slot at which the cumulative harvested energy
reaches or exceeds capacitor capacity $B_{\max}$, i.e.
$\sum_{i=1}^{k-1} E(i) < B_{\max} \le \sum_{i=1}^{k} E(i)$. -/
@[nolint defsWithUnderscore]
def IsFullChargeSlot (E : ℕ → ℝ) (B_max : ℝ) (k : ℕ) : Prop :=
  (∑ i ∈ Finset.Ico 1 k, E i) < B_max ∧ B_max ≤ ∑ i ∈ Finset.Icc 1 k, E i

/-- Equivalence characterization of `IsFullChargeSlot`. -/
@[simp, grind =]
theorem isFullChargeSlot_iff (E : ℕ → ℝ) (B_max : ℝ) (k : ℕ) :
    IsFullChargeSlot E B_max k ↔
      (∑ i ∈ Finset.Ico 1 k, E i) < B_max ∧ B_max ≤ ∑ i ∈ Finset.Icc 1 k, E i := by
  rfl

/-- Number of LoS charging time slots $K(x_p) = \lceil B_{\max} d(x_p)^2 / (\eta_{\mathrm{eh}} P_w
\eta \Delta_T) \rceil$ needed to fully charge a capacitor of capacity $B_{\max}$. -/
@[nolint defsWithUnderscore]
def requiredLosSlots (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) : ℕ :=
  ⌈B_max * paIotDist x_p x_u y_u h_w ^ 2 / (η_eh * P_w * η * Δ_T)⌉₊

/-- Unfolding definition of `requiredLosSlots`. -/
theorem requiredLosSlots_def (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w =
      ⌈B_max * paIotDist x_p x_u y_u h_w ^ 2 / (η_eh * P_w * η * Δ_T)⌉₊ := by
  rfl

/-- For nonzero waveguide height $h_w \ne 0$, the required LoS slot count equals the ceiling of
the ratio $B_{\max} / E_{\mathrm{LoS}}(x_p)$. -/
theorem requiredLosSlots_eq_ceil_div_losHarvestedEnergy {h_w : ℝ} (hh : h_w ≠ 0)
    (B_max η_eh P_w η Δ_T x_p x_u y_u : ℝ) :
    requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w =
      ⌈B_max / losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w⌉₊ := by
  rw [requiredLosSlots, losHarvestedEnergy_eq_div]
  have hd : paIotDist x_p x_u y_u h_w ^ 2 ≠ 0 :=
    (paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u).ne'
  congr 1
  rw [div_div_eq_mul_div]

/-- For strictly positive physical parameters and nonzero waveguide height $h_w \ne 0$, at least
one LoS charging slot is required to charge the capacitor. -/
theorem requiredLosSlots_pos {B_max η_eh P_w η Δ_T h_w : ℝ} (hB : 0 < B_max) (hη_eh : 0 < η_eh)
    (hP : 0 < P_w) (hη : 0 < η) (hΔ : 0 < Δ_T) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    0 < requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w := by
  rw [requiredLosSlots_eq_ceil_div_losHarvestedEnergy hh]
  exact Nat.ceil_pos.mpr (div_pos hB (losHarvestedEnergy_pos hη_eh hP hΔ hη hh x_p x_u y_u))

/-- For a Bernoulli LoS harvesting process $E(i) = \gamma(i) E_{\mathrm{LoS}}$ with
$\gamma(i) \in \{0, 1\}$, $B_{\max} > 0$, $E_{\mathrm{LoS}} > 0$, and slot index $k \ge 1$, the
capacitor reaches full charge at slot $k$ if and only if strictly $K - 1$ LoS slots occurred in
$\{1, \dots, k - 1\}$ and slot $k$ is an LoS slot ($\gamma(k) = 1$), where
$K = \lceil B_{\max} / E_{\mathrm{LoS}} \rceil$. -/
theorem isFullChargeSlot_bernoulli_iff {γ : ℕ → ℝ} (hγ : ∀ i, γ i = 0 ∨ γ i = 1)
    {B_max E_los : ℝ} (hB : 0 < B_max) (hE : 0 < E_los) {k : ℕ} (hk : 1 ≤ k) :
    IsFullChargeSlot (fun i ↦ γ i * E_los) B_max k ↔
      (∑ i ∈ Finset.Ico 1 k, γ i) = ((⌈B_max / E_los⌉₊ - 1 : ℕ) : ℝ) ∧ γ k = 1 := by
  have hKpos : 1 ≤ ⌈B_max / E_los⌉₊ := Nat.ceil_pos.mpr (div_pos hB hE)
  have hsum_nat : ∀ s : Finset ℕ, ∃ n : ℕ, (∑ i ∈ s, γ i) = (n : ℝ) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨n, hn⟩
      rcases hγ a with h0 | h1
      · exact ⟨n, by simp [Finset.sum_insert ha, h0, hn]⟩
      · exact ⟨n + 1, by simp [Finset.sum_insert ha, h1, hn, add_comm]⟩
  obtain ⟨m, hm⟩ := hsum_nat (Finset.Ico 1 k)
  have hIcc_eq : ∑ i ∈ Finset.Icc 1 k, γ i = (∑ i ∈ Finset.Ico 1 k, γ i) + γ k := by
    have hsplit : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  rw [IsFullChargeSlot, ← Finset.sum_mul, ← Finset.sum_mul, hIcc_eq, hm]
  constructor
  · rintro ⟨hlt, hge⟩
    have hlt_div : (m : ℝ) < B_max / E_los := (lt_div_iff₀ hE).mpr hlt
    have hm_lt : m < ⌈B_max / E_los⌉₊ := by
      by_contra h
      push Not at h
      have h1 : B_max / E_los ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h)
      linarith
    rcases hγ k with h0 | h1
    · exfalso
      rw [h0, add_zero] at hge
      linarith
    · rw [h1] at hge
      have hge_div : B_max / E_los ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_le_iff₀ hE).mpr hge
      have hK_le : ⌈B_max / E_los⌉₊ ≤ m + 1 := Nat.ceil_le.mpr hge_div
      have hm_eq : m = ⌈B_max / E_los⌉₊ - 1 := by omega
      exact ⟨by rw [hm_eq], h1⟩
  · rintro ⟨hm_eq, hk1⟩
    have hm_nat : m = ⌈B_max / E_los⌉₊ - 1 := Nat.cast_injective hm_eq
    have hlt_div : (m : ℝ) < B_max / E_los := by
      rw [hm_nat]
      by_contra h
      push Not at h
      have hle : ⌈B_max / E_los⌉₊ ≤ ⌈B_max / E_los⌉₊ - 1 := Nat.ceil_le.mpr h
      omega
    have hge_div : B_max / E_los ≤ (m : ℝ) + 1 := by
      rw [hm_nat]
      have hcast : ((⌈B_max / E_los⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈B_max / E_los⌉₊ : ℝ) := by
        rw [Nat.cast_sub hKpos, Nat.cast_one, sub_add_cancel]
      rw [hcast]
      exact Nat.le_ceil _
    rw [hk1]
    exact ⟨(lt_div_iff₀ hE).mp hlt_div, (div_le_iff₀ hE).mp hge_div⟩

/-! ### 4. Communication Model and Transmission Success Probability -/

/-- Achievable uplink throughput
$R(t, x_p) = B \Delta_T \log_2\left(1 + \frac{B_{\max} |h(t, x_p)|^2}{\Delta_T \sigma^2}\right)$
in time slot $t$. -/
@[nolint defsWithUnderscore]
def achievableThroughput (B Δ_T B_max σ_sq γ η x_p x_u y_u h_w : ℝ) : ℝ :=
  B * Δ_T * Real.logb 2 (1 + B_max * channelPowerGain γ η x_p x_u y_u h_w / (Δ_T * σ_sq))

/-- Unfolding definition of `achievableThroughput`. -/
theorem achievableThroughput_def (B Δ_T B_max σ_sq γ η x_p x_u y_u h_w : ℝ) :
    achievableThroughput B Δ_T B_max σ_sq γ η x_p x_u y_u h_w =
      B * Δ_T * Real.logb 2 (1 + B_max * channelPowerGain γ η x_p x_u y_u h_w / (Δ_T * σ_sq)) := by
  rfl

/-- Under an NLoS link ($\gamma = 0$), the achievable throughput is zero. -/
@[simp, grind =]
theorem achievableThroughput_zero (B Δ_T B_max σ_sq η x_p x_u y_u h_w : ℝ) :
    achievableThroughput B Δ_T B_max σ_sq 0 η x_p x_u y_u h_w = 0 := by
  simp [achievableThroughput]

/-- Under an LoS link ($\gamma = 1$), the achievable throughput simplifies by substituting the
free-space LoS channel power gain $\eta / d(x_p)^2$. -/
theorem achievableThroughput_one (B Δ_T B_max σ_sq η x_p x_u y_u h_w : ℝ) :
    achievableThroughput B Δ_T B_max σ_sq 1 η x_p x_u y_u h_w =
      B * Δ_T * Real.logb 2
        (1 + B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2)) := by
  rw [achievableThroughput, channelPowerGain_one, losChannelPowerGain]
  congr 2
  ring

/-- Normalized target spectral efficiency threshold $\theta = D / (B \Delta_T)$ for transmitting a
packet of size $D$ over bandwidth $B$ and slot duration $\Delta_T$. -/
@[nolint defsWithUnderscore]
def rateThreshold (D B Δ_T : ℝ) : ℝ :=
  D / (B * Δ_T)

/-- Unfolding definition of `rateThreshold`. -/
theorem rateThreshold_def (D B Δ_T : ℝ) :
    rateThreshold D B Δ_T = D / (B * Δ_T) := by
  rfl

/-- Maximum effective PA-to-IoT distance
$d_{\max} = \sqrt{\frac{B_{\max} \eta}{(2^\theta - 1) \Delta_T \sigma^2}}$ within which an LoS
transmission satisfies the packet throughput requirement $R \ge D$. -/
@[nolint defsWithUnderscore]
def maxEffectiveDist (B_max η D B Δ_T σ_sq : ℝ) : ℝ :=
  √(B_max * η / ((2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq))

/-- Unfolding definition of `maxEffectiveDist`. -/
theorem maxEffectiveDist_def (B_max η D B Δ_T σ_sq : ℝ) :
    maxEffectiveDist B_max η D B Δ_T σ_sq =
      √(B_max * η / ((2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq)) := by
  rfl

/-- Closed-form probability of successful packet transmission
$p_{\mathrm{s}}(x_p) = e^{-\beta d(x_p)^2} \cdot \mathbb{I}(d(x_p) \le d_{\max})$ in a single
time slot. -/
@[nolint defsWithUnderscore]
def txSuccessProb (β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
    losProb β x_p x_u y_u h_w
  else 0

/-- Unfolding definition of `txSuccessProb`. -/
theorem txSuccessProb_def (β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w =
      if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
        losProb β x_p x_u y_u h_w
      else 0 := by
  rfl

/-- Under positive system parameters and nonzero waveguide height $h_w \ne 0$, the LoS achievable
throughput meets or exceeds packet size $D$ if and only if the PA-to-IoT distance does not exceed
`maxEffectiveDist`. -/
theorem achievableThroughput_one_ge_iff_paIotDist_le
    {B Δ_T D B_max η σ_sq h_w : ℝ} (hB : 0 < B) (hΔ : 0 < Δ_T) (hD : 0 < D) (hBmax : 0 < B_max)
    (hη : 0 < η) (hσ : 0 < σ_sq) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ) :
    D ≤ achievableThroughput B Δ_T B_max σ_sq 1 η x_p x_u y_u h_w ↔
      paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq := by
  have hBΔ : 0 < B * Δ_T := mul_pos hB hΔ
  have hθ : 0 < rateThreshold D B Δ_T := div_pos hD hBΔ
  have h2θ_gt : 1 < (2 : ℝ) ^ rateThreshold D B Δ_T := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ
  have h2θ_sub : 0 < (2 : ℝ) ^ rateThreshold D B Δ_T - 1 := sub_pos.mpr h2θ_gt
  have hd_pos : 0 < paIotDist x_p x_u y_u h_w := paIotDist_pos_of_height_ne_zero hh x_p x_u y_u
  have hd2_pos : 0 < paIotDist x_p x_u y_u h_w ^ 2 :=
    paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u
  have harg_pos : 0 < 1 + B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2) := by
    positivity
  have hden_pos : 0 < (2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq := by positivity
  have hrad_nonneg : 0 ≤ B_max * η / ((2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq) := by
    positivity
  rw [achievableThroughput_one]
  calc
    D ≤ B * Δ_T * Real.logb 2 (1 + B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2))
        ↔ rateThreshold D B Δ_T ≤
            Real.logb 2 (1 + B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2)) := by
          rw [rateThreshold, div_le_iff₀ hBΔ, mul_comm]
    _ ↔ (2 : ℝ) ^ rateThreshold D B Δ_T ≤
          1 + B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2) := by
          exact Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) harg_pos
    _ ↔ (2 : ℝ) ^ rateThreshold D B Δ_T - 1 ≤
          B_max * η / (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2) := by
          constructor <;> intro h <;> linarith
    _ ↔ (2 ^ rateThreshold D B Δ_T - 1) * (Δ_T * σ_sq * paIotDist x_p x_u y_u h_w ^ 2) ≤
          B_max * η := by
          rw [le_div_iff₀ (by positivity)]
    _ ↔ paIotDist x_p x_u y_u h_w ^ 2 ≤
          B_max * η / ((2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq) := by
          rw [le_div_iff₀ hden_pos]
          constructor <;> intro h <;> nlinarith
    _ ↔ paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq := by
          rw [maxEffectiveDist, Real.le_sqrt (paIotDist_nonneg _ _ _ _) hrad_nonneg]

/-- On any probability space with a Bernoulli LoS indicator $\gamma : \Omega \to \{0, 1\}$ having
$\mu_{\mathbb{R}}(\{\omega \mid \gamma(\omega) = 1\}) = e^{-\beta d(x_p)^2}$, the single-slot
packet transmission success probability $\mu_{\mathbb{R}}(\{\omega \mid R(\omega, x_p) \ge D\})$
equals `txSuccessProb`. -/
theorem measureReal_achievableThroughput_ge_eq_txSuccessProb
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {γ : Ω → ℝ} (hγ : ∀ ω, γ ω = 0 ∨ γ ω = 1)
    {β B Δ_T D B_max η σ_sq h_w : ℝ} (hB : 0 < B) (hΔ : 0 < Δ_T) (hD : 0 < D) (hBmax : 0 < B_max)
    (hη : 0 < η) (hσ : 0 < σ_sq) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ)
    (hlos : μ.real {ω | γ ω = 1} = losProb β x_p x_u y_u h_w) :
    μ.real {ω | D ≤ achievableThroughput B Δ_T B_max σ_sq (γ ω) η x_p x_u y_u h_w} =
      txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [txSuccessProb]
  split_ifs with hdist
  · have hset :
        {ω | D ≤ achievableThroughput B Δ_T B_max σ_sq (γ ω) η x_p x_u y_u h_w} =
          {ω | γ ω = 1} := by
      ext ω
      simp only [mem_ofPred_eq]
      rcases hγ ω with h0 | h1
      · rw [h0, achievableThroughput_zero]
        exact ⟨fun h ↦ absurd h (not_le.mpr hD), fun h ↦ by norm_num at h⟩
      · rw [h1]
        exact ⟨fun _ ↦ rfl, fun _ ↦
          (achievableThroughput_one_ge_iff_paIotDist_le hB hΔ hD hBmax hη hσ hh x_p x_u y_u).mpr
            hdist⟩
    rw [hset, hlos]
  · have hset :
        {ω | D ≤ achievableThroughput B Δ_T B_max σ_sq (γ ω) η x_p x_u y_u h_w} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rcases hγ ω with h0 | h1
      · rw [h0, achievableThroughput_zero]
        exact not_le.mpr hD
      · rw [h1,
          achievableThroughput_one_ge_iff_paIotDist_le hB hΔ hD hBmax hη hσ hh x_p x_u y_u]
        exact hdist
    rw [hset, measureReal_empty]

/-- The transmission success probability is nonnegative. -/
theorem txSuccessProb_nonneg (β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    0 ≤ txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [txSuccessProb]
  split_ifs
  · exact le_of_lt (losProb_pos _ _ _ _ _)
  · exact le_rfl

/-- For nonnegative blockage density $\beta \ge 0$, the transmission success probability is at most
$1$. -/
theorem txSuccessProb_le_one {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ≤ 1 := by
  rw [txSuccessProb]
  split_ifs
  · exact losProb_le_one hβ _ _ _ _
  · norm_num

/-- Increasing the capacitor capacity $B_{\max}$ weakly increases the maximum effective
transmission distance `maxEffectiveDist` under positive communication parameters. -/
theorem maxEffectiveDist_mono_B_max {B_max₁ B_max₂ η D B Δ_T σ_sq : ℝ}
    (hBmax : B_max₁ ≤ B_max₂) (hη : 0 ≤ η) (hD : 0 < D) (hB : 0 < B) (hΔ : 0 < Δ_T)
    (hσ : 0 < σ_sq) :
    maxEffectiveDist B_max₁ η D B Δ_T σ_sq ≤ maxEffectiveDist B_max₂ η D B Δ_T σ_sq := by
  have hθ : 0 < rateThreshold D B Δ_T := div_pos hD (mul_pos hB hΔ)
  have h2θ : 1 < (2 : ℝ) ^ rateThreshold D B Δ_T := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ
  have hden : 0 ≤ (2 ^ rateThreshold D B Δ_T - 1) * Δ_T * σ_sq := by
    have : 0 < (2 : ℝ) ^ rateThreshold D B Δ_T - 1 := sub_pos.mpr h2θ
    positivity
  rw [maxEffectiveDist, maxEffectiveDist]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBmax hη) hden)

/-- The transmission success probability vanishes if and only if the PA-to-IoT distance strictly
exceeds the effective transmission range `maxEffectiveDist`. -/
theorem txSuccessProb_eq_zero_iff (β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w = 0 ↔
      maxEffectiveDist B_max η D B Δ_T σ_sq < paIotDist x_p x_u y_u h_w := by
  rw [txSuccessProb]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (losProb_pos _ _ _ _ _).ne', fun hlt ↦ absurd h (not_le.mpr hlt)⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- The transmission success probability is strictly positive if and only if the PA-to-IoT distance
lies within the effective transmission range `maxEffectiveDist`. -/
theorem txSuccessProb_pos_iff (β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    0 < txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ↔
      paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq := by
  rw [txSuccessProb]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ losProb_pos _ _ _ _ _⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hle ↦ absurd hle h⟩

/-- Increasing the blockage density parameter $\beta$ decreases the transmission success
probability. -/
theorem txSuccessProb_antitone_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    txSuccessProb β₂ B_max η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      txSuccessProb β₁ B_max η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [txSuccessProb, txSuccessProb]
  split_ifs
  · exact losProb_antitone_beta hβ _ _ _ _
  · exact le_rfl

/-- For nonnegative blockage density $\beta \ge 0$, a pinching antenna position closer to the IoT
device achieves at least as high a transmission success probability. -/
theorem txSuccessProb_le_of_dist_le {β x_p₁ x_p₂ x_u y_u h_w : ℝ} (hβ : 0 ≤ β)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w)
    (B_max η D B Δ_T σ_sq : ℝ) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p₂ x_u y_u h_w ≤
      txSuccessProb β B_max η D B Δ_T σ_sq x_p₁ x_u y_u h_w := by
  rw [txSuccessProb, txSuccessProb]
  split_ifs with h2 h1 h1
  · exact losProb_le_of_dist_le hβ hd
  · exact absurd (le_trans hd h2) h1
  · exact le_of_lt (losProb_pos _ _ _ _ _)
  · exact le_rfl

/-- For nonnegative blockage density $\beta \ge 0$, the projected waveguide position
`closestWaveguidePos L x_u` maximizes the transmission success probability over all
$x_p \in [0, L]$. -/
theorem txSuccessProb_le_closestWaveguidePos {β L x_p x_u : ℝ} (hβ : 0 ≤ β)
    (hx : x_p ∈ Set.Icc 0 L) (B_max η D B Δ_T σ_sq y_u h_w : ℝ) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      txSuccessProb β B_max η D B Δ_T σ_sq (closestWaveguidePos L x_u) x_u y_u h_w :=
  txSuccessProb_le_of_dist_le hβ (paIotDist_closestWaveguidePos_le hx y_u h_w) B_max η D B Δ_T σ_sq

end Papers.arxiv_2511_05947

end
