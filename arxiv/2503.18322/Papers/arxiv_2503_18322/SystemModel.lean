module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamah S. Badarneh, Hugerles S. Silva,
   Meysam Ghanbari, Yazan H. Al-Badarneh, Tamer M. Khattab, Mazen O. Hasna, Khalid A. Qaraqe,
   "Secrecy Analysis of Pinching-Antenna Systems", arXiv:2503.18322 (v2),
   https://arxiv.org/abs/2503.18322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Pinching-Antenna Wiretap System Model, SNR CDF, and SNR PDF

This module formalizes Section II (`sec2`) of Badarneh et al.,
*Secrecy Analysis of Pinching-Antenna Systems* (`arXiv:2503.18322v2`),
covering the 3D geometry of a lossless dielectric waveguide with a single pinching
antenna, the free-space and guided-wave complex channel coefficients, the
instantaneous SNR under pinching-antenna alignment, the SNR cumulative distribution
function (CDF), the SNR probability density function (PDF) corollary, and exact
change-of-variables integration bridges on `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2503.18322».bsPosition`, `feedPosition`, `pinchingPosition`,
  `userPosition`: 3D Euclidean positions in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2503.18322».airChannelCoeff`, `waveguidePhaseShift`,
  `receivedSignal`: wireless and waveguide channel coefficients and received signal
  model.
* `Papers.«arxiv-2503.18322».alignedSnr`, `snrMin`, `snrMax`: instantaneous SNR
  under longitudinal pinching-antenna alignment and its support bounds.
* `Papers.«arxiv-2503.18322».snrCdf`, `isCdf_snrCdf`,
  `uniformMeasure_alignedSnr_Iic`: closed-form SNR CDF, proof that it satisfies
  `ProbabilityTheory.IsCdf`, and pushforward law identity from
  `TauCeti.Probability.uniformMeasure`.
* `Papers.«arxiv-2503.18322».snrPdf`, `hasDerivAt_snrCdf`,
  `setIntegral_Ioo_mul_snrPdf`, `setIntegral_Ioi_mul_snrPdf`: closed-form SNR PDF,
  derivative relation to `snrCdf`, and smooth change-of-variables integration
  bridges.

## Source correspondence

* `PinchingSecrecy.tex`, Section II (`sec2`), equations (1)–(6) (`\label{pdfi}`,
  `\label{cdfi}`), and the PDF Corollary.
-/

public section

namespace Papers.arxiv_2503_18322

open MeasureTheory ProbabilityTheory Real

/-! ### 1. Three-Dimensional Geometry and Waveguide Parameters -/

/-- Base station position at the origin `(0, 0, 0)` in `ℝ³`. -/
noncomputable def bsPosition : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 0]

/-- Waveguide feeding point position `ψ₀ = (0, 0, h)` at height `h`. -/
noncomputable def feedPosition (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, h]

/-- Pinching-antenna position `ψ_p = (x_p, 0, h)` along the waveguide parallel
to the `x`-axis at height `h`. -/
noncomputable def pinchingPosition (x_p h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_p, 0, h]

/-- Planar user position `ψ_{x_i} = (x_i, y_i, 0)` in the `x`–`y` ground plane. -/
noncomputable def userPosition (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, 0]

@[simp]
theorem bsPosition_apply (i : Fin 3) : bsPosition i = 0 := by
  fin_cases i <;> simp [bsPosition]

@[simp]
theorem feedPosition_apply_zero (h : ℝ) : feedPosition h 0 = 0 := by
  simp [feedPosition]

@[simp]
theorem feedPosition_apply_one (h : ℝ) : feedPosition h 1 = 0 := by
  simp [feedPosition]

@[simp]
theorem feedPosition_apply_two (h : ℝ) : feedPosition h 2 = h := by
  simp [feedPosition]

@[simp]
theorem pinchingPosition_apply_zero (x_p h : ℝ) : pinchingPosition x_p h 0 = x_p := by
  simp [pinchingPosition]

@[simp]
theorem pinchingPosition_apply_one (x_p h : ℝ) : pinchingPosition x_p h 1 = 0 := by
  simp [pinchingPosition]

@[simp]
theorem pinchingPosition_apply_two (x_p h : ℝ) : pinchingPosition x_p h 2 = h := by
  simp [pinchingPosition]

@[simp]
theorem userPosition_apply_zero (x y : ℝ) : userPosition x y 0 = x := by
  simp [userPosition]

@[simp]
theorem userPosition_apply_one (x y : ℝ) : userPosition x y 1 = y := by
  simp [userPosition]

@[simp]
theorem userPosition_apply_two (x y : ℝ) : userPosition x y 2 = 0 := by
  simp [userPosition]

/-- Squared Euclidean distance between a ground-plane user `(x, y, 0)` and a
pinching antenna `(x_p, 0, h)`. -/
theorem normSq_userPosition_sub_pinchingPosition (x y x_p h : ℝ) :
    ‖userPosition x y - pinchingPosition x_p h‖ ^ 2 = (x - x_p) ^ 2 + y ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, userPosition_apply_zero, pinchingPosition_apply_zero,
    userPosition_apply_one, pinchingPosition_apply_one, sub_zero,
    userPosition_apply_two, pinchingPosition_apply_two, zero_sub,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Euclidean distance between a ground-plane user `(x, y, 0)` and a pinching
antenna `(x_p, 0, h)`. -/
theorem norm_userPosition_sub_pinchingPosition (x y x_p h : ℝ) :
    ‖userPosition x y - pinchingPosition x_p h‖ =
      Real.sqrt ((x - x_p) ^ 2 + y ^ 2 + h ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, userPosition_apply_zero, pinchingPosition_apply_zero,
    userPosition_apply_one, pinchingPosition_apply_one, sub_zero,
    userPosition_apply_two, pinchingPosition_apply_two, zero_sub,
    Real.norm_eq_abs, sq_abs]
  ring_nf

/-- Squared Euclidean distance when the pinching antenna is longitudinally aligned
with the user (`x_p = x`). -/
theorem normSq_aligned_userPosition_sub_pinchingPosition (x y h : ℝ) :
    ‖userPosition x y - pinchingPosition x h‖ ^ 2 = y ^ 2 + h ^ 2 := by
  rw [normSq_userPosition_sub_pinchingPosition]
  ring

/-- Euclidean distance from the waveguide feeding point `(0, 0, h)` to the
pinching antenna `(x_p, 0, h)`. -/
theorem norm_pinchingPosition_sub_feedPosition (x_p h : ℝ) :
    ‖pinchingPosition x_p h - feedPosition h‖ = |x_p| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, pinchingPosition_apply_zero, feedPosition_apply_zero, sub_zero,
    pinchingPosition_apply_one, feedPosition_apply_one, sub_self,
    pinchingPosition_apply_two, feedPosition_apply_two, Real.norm_eq_abs, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]

/-- Free-space carrier wavelength `λ = c / f₀`. -/
noncomputable def freeSpaceWavelength (c f₀ : ℝ) : ℝ := c / f₀

/-- Guided wavelength `λ_g = λ / n_eff` inside a dielectric waveguide with
effective refractive index `n_eff`. -/
noncomputable def guidedWavelength (c f₀ nEff : ℝ) : ℝ := freeSpaceWavelength c f₀ / nEff

/-- Reference free-space path loss `η = λ² / (16 π²)` at `1` m distance. -/
noncomputable def refPathLoss (lam : ℝ) : ℝ := lam ^ 2 / (16 * Real.pi ^ 2)

/-- Average transmit SNR `γ̄ = P_t / σ²`. -/
noncomputable def avgSnr (P_t σSq : ℝ) : ℝ := P_t / σSq

theorem freeSpaceWavelength_pos {c f₀ : ℝ} (hc : 0 < c) (hf : 0 < f₀) :
    0 < freeSpaceWavelength c f₀ :=
  div_pos hc hf

theorem guidedWavelength_pos {c f₀ nEff : ℝ} (hc : 0 < c) (hf : 0 < f₀) (hn : 0 < nEff) :
    0 < guidedWavelength c f₀ nEff :=
  div_pos (freeSpaceWavelength_pos hc hf) hn

theorem refPathLoss_pos {lam : ℝ} (hlam : 0 < lam) : 0 < refPathLoss lam := by
  unfold refPathLoss
  positivity

theorem avgSnr_pos {P_t σSq : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq) : 0 < avgSnr P_t σSq :=
  div_pos hP hσ

/-! ### 2. Complex Channel Coefficients and Received Signal Model -/

/-- Free-space complex channel coefficient `h_i` between the pinching antenna
at `ψ_p` and destination `ψ_x` (`PinchingSecrecy.tex`, eq. (3)). -/
noncomputable def airChannelCoeff (η lam : ℝ) (ψ_x ψ_p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.sqrt η / ‖ψ_x - ψ_p‖ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * ‖ψ_x - ψ_p‖ : ℝ) : ℂ))

/-- Waveguide phase-shift factor `h_p` from the feeding point `ψ₀` to the
pinching antenna `ψ_p` (`PinchingSecrecy.tex`, eq. (4)). -/
noncomputable def waveguidePhaseShift (lamG : ℝ) (ψ_p ψ₀ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (-Complex.I * ((2 * Real.pi / lamG * ‖ψ_p - ψ₀‖ : ℝ) : ℂ))

/-- Baseband received signal `z_i = √P_t · h_i · h_p · s + n_i`
(`PinchingSecrecy.tex`, eqs. (1)–(2)). -/
noncomputable def receivedSignal (P_t : ℝ) (h_i h_p s n : ℂ) : ℂ :=
  ((Real.sqrt P_t : ℝ) : ℂ) * h_i * h_p * s + n

/-- On a lossless dielectric waveguide, `h_p` has unit modulus `‖h_p‖ = 1`. -/
@[simp]
theorem norm_waveguidePhaseShift (lamG : ℝ) (ψ_p ψ₀ : EuclideanSpace ℝ (Fin 3)) :
    ‖waveguidePhaseShift lamG ψ_p ψ₀‖ = 1 := by
  unfold waveguidePhaseShift
  have harg : -Complex.I * ((2 * Real.pi / lamG * ‖ψ_p - ψ₀‖ : ℝ) : ℂ) =
      ((-(2 * Real.pi / lamG * ‖ψ_p - ψ₀‖) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Squared channel gain `‖h_i‖² = η / ‖ψ_x - ψ_p‖²` when `0 ≤ η`. -/
theorem normSq_airChannelCoeff {η : ℝ} (hη : 0 ≤ η) (lam : ℝ)
    (ψ_x ψ_p : EuclideanSpace ℝ (Fin 3)) :
    ‖airChannelCoeff η lam ψ_x ψ_p‖ ^ 2 = η / ‖ψ_x - ψ_p‖ ^ 2 := by
  unfold airChannelCoeff
  have harg : -Complex.I * ((2 * Real.pi / lam * ‖ψ_x - ψ_p‖ : ℝ) : ℂ) =
      ((-(2 * Real.pi / lam * ‖ψ_x - ψ_p‖) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg η) (norm_nonneg _)),
    div_pow, Real.sq_sqrt hη]

/-- Instantaneous SNR `P_t · ‖h_i · h_p‖² / σ²` equals `η · (P_t / σ²) / ‖ψ_x - ψ_p‖²`. -/
theorem instSnr_of_channelCoeffs (P_t σSq : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (lam lamG : ℝ) (ψ_x ψ_p ψ₀ : EuclideanSpace ℝ (Fin 3)) :
    P_t * ‖airChannelCoeff η lam ψ_x ψ_p * waveguidePhaseShift lamG ψ_p ψ₀‖ ^ 2 / σSq =
      η * avgSnr P_t σSq / ‖ψ_x - ψ_p‖ ^ 2 := by
  rw [norm_mul, norm_waveguidePhaseShift, mul_one, normSq_airChannelCoeff hη lam ψ_x ψ_p]
  unfold avgSnr
  ring

/-! ### 3. Aligned Pinching-Antenna SNR, Support Bounds, CDF, and PDF -/

/-- Instantaneous SNR `Γ_i(y) = η γ̄_i / (y² + h²)` under longitudinal pinching-antenna
alignment `x_p = x_i` (`PinchingSecrecy.tex`, Section II). -/
noncomputable def alignedSnr (η γBar h y : ℝ) : ℝ :=
  η * γBar / (y ^ 2 + h ^ 2)

/-- Lower support endpoint `η γ̄_i / (h² + D_{y_i}² / 4)` of `Γ_i`. -/
noncomputable def snrMin (η γBar h D_y : ℝ) : ℝ :=
  η * γBar / (h ^ 2 + D_y ^ 2 / 4)

/-- Upper support endpoint `η γ̄_i / h²` of `Γ_i`. -/
noncomputable def snrMax (η γBar h : ℝ) : ℝ :=
  η * γBar / h ^ 2

theorem alignedSnr_def (η γBar h y : ℝ) :
    alignedSnr η γBar h y = η * γBar / (y ^ 2 + h ^ 2) := by
  simp [alignedSnr]

theorem snrMin_def (η γBar h D_y : ℝ) :
    snrMin η γBar h D_y = η * γBar / (h ^ 2 + D_y ^ 2 / 4) := by
  simp [snrMin]

theorem snrMax_def (η γBar h : ℝ) :
    snrMax η γBar h = η * γBar / h ^ 2 := by
  simp [snrMax]

theorem snrMin_pos {η γBar h D_y : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h) :
    0 < snrMin η γBar h D_y := by
  unfold snrMin
  have hden : 0 < h ^ 2 + D_y ^ 2 / 4 := by positivity
  exact div_pos (mul_pos hη hγ) hden

theorem snrMax_pos {η γBar h : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h) :
    0 < snrMax η γBar h := by
  unfold snrMax
  exact div_pos (mul_pos hη hγ) (sq_pos_of_pos hh)

theorem snrMin_lt_snrMax {η γBar h D_y : ℝ} (hη : 0 < η) (hγ : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    snrMin η γBar h D_y < snrMax η γBar h := by
  unfold snrMin snrMax
  apply div_lt_div_of_pos_left (mul_pos hη hγ) (sq_pos_of_pos hh)
  nlinarith [sq_pos_of_pos hD]

theorem alignedSnr_pos {η γBar h : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h) (y : ℝ) :
    0 < alignedSnr η γBar h y := by
  unfold alignedSnr
  have hden : 0 < y ^ 2 + h ^ 2 := by positivity
  exact div_pos (mul_pos hη hγ) hden

theorem alignedSnr_eq_snrMax {η γBar h : ℝ} :
    alignedSnr η γBar h 0 = snrMax η γBar h := by
  unfold alignedSnr snrMax
  ring_nf

theorem alignedSnr_eq_snrMin {η γBar h D_y : ℝ} :
    alignedSnr η γBar h (D_y / 2) = snrMin η γBar h D_y := by
  unfold alignedSnr snrMin
  ring_nf

theorem alignedSnr_mem_Icc {η γBar h D_y y : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h)
    (hy₁ : -D_y / 2 ≤ y) (hy₂ : y ≤ D_y / 2) :
    alignedSnr η γBar h y ∈ Set.Icc (snrMin η γBar h D_y) (snrMax η γBar h) := by
  have hy_sq : y ^ 2 ≤ D_y ^ 2 / 4 := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold snrMin alignedSnr
    exact div_le_div_of_nonneg_left (mul_nonneg hη.le hγ.le) (by positivity) (by linarith)
  · unfold alignedSnr snrMax
    exact div_le_div_of_nonneg_left (mul_nonneg hη.le hγ.le) (sq_pos_of_pos hh) (by nlinarith)

theorem alignedSnr_mem_Ioo {η γBar h D_y y : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h)
    (hy₀ : 0 < y) (hy₁ : y < D_y / 2) :
    alignedSnr η γBar h y ∈ Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h) := by
  have hy_sq : y ^ 2 < D_y ^ 2 / 4 := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold snrMin alignedSnr
    exact div_lt_div_of_pos_left (mul_pos hη hγ) (by positivity) (by linarith)
  · unfold alignedSnr snrMax
    exact div_lt_div_of_pos_left (mul_pos hη hγ) (sq_pos_of_pos hh) (by nlinarith)

theorem strictAntiOn_alignedSnr {η γBar h : ℝ} (hη : 0 < η) (hγ : 0 < γBar) (hh : 0 < h) :
    StrictAntiOn (alignedSnr η γBar h) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  unfold alignedSnr
  apply div_lt_div_of_pos_left (mul_pos hη hγ) (by positivity)
  nlinarith [Set.mem_Ici.mp hy₁]

theorem hasDerivAt_alignedSnr {η γBar h : ℝ} (hh : 0 < h) (y : ℝ) :
    HasDerivAt (alignedSnr η γBar h)
      (-(2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2) y := by
  have hden : y ^ 2 + h ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun _ : ℝ ↦ η * γBar) 0 y := hasDerivAt_const y (η * γBar)
  have hbot : HasDerivAt (fun t : ℝ ↦ t ^ 2 + h ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).add_const (h ^ 2))
  have hdiv : HasDerivAt (fun t : ℝ ↦ (η * γBar) / (t ^ 2 + h ^ 2))
      ((0 * (y ^ 2 + h ^ 2) - η * γBar * (2 * y)) / (y ^ 2 + h ^ 2) ^ 2) y :=
    hnum.div hbot hden
  have heq : (fun t : ℝ ↦ (η * γBar) / (t ^ 2 + h ^ 2)) = alignedSnr η γBar h := by
    ext t
    simp [alignedSnr]
  rw [heq] at hdiv
  convert hdiv using 1
  ring

/-- Closed-form cumulative distribution function `F_{Γ_i}(γ)` of the instantaneous SNR
(`PinchingSecrecy.tex`, eq. (6), `\label{cdfi}`). -/
noncomputable def snrCdf (η γBar h D_y γ : ℝ) : ℝ :=
  if snrMax η γBar h ≤ γ then 1
  else if γ ≤ snrMin η γBar h D_y then 0
  else 1 - (2 / D_y) * Real.sqrt (η * γBar / γ - h ^ 2)

/-- Closed-form probability density function `f_{Γ_i}(γ)` of the instantaneous SNR
(`PinchingSecrecy.tex`, eq. (5), `\label{pdfi}`). -/
noncomputable def snrPdf (η γBar h D_y γ : ℝ) : ℝ :=
  if snrMin η γBar h D_y ≤ γ ∧ γ ≤ snrMax η γBar h then
    (1 / D_y) * (η * γBar / (γ ^ 2 * Real.sqrt (η * γBar / γ - h ^ 2)))
  else 0

theorem snrCdf_of_ge_snrMax {η γBar h D_y γ : ℝ} (hγ : snrMax η γBar h ≤ γ) :
    snrCdf η γBar h D_y γ = 1 := by
  simp [snrCdf, hγ]

theorem snrCdf_of_le_snrMin {η γBar h D_y γ : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) (hγ : γ ≤ snrMin η γBar h D_y) :
    snrCdf η γBar h D_y γ = 0 := by
  have hlt : ¬ (snrMax η γBar h ≤ γ) :=
    not_le.mpr (lt_of_le_of_lt hγ (snrMin_lt_snrMax hη hγBar hh hD))
  simp [snrCdf, hlt, hγ]

theorem snrCdf_of_mem_Icc {η γBar h D_y γ : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y)
    (hγ₁ : snrMin η γBar h D_y ≤ γ) (hγ₂ : γ ≤ snrMax η γBar h) :
    snrCdf η γBar h D_y γ = 1 - (2 / D_y) * Real.sqrt (η * γBar / γ - h ^ 2) := by
  unfold snrCdf
  split_ifs with hmax hmin
  · have heq : γ = snrMax η γBar h := le_antisymm hγ₂ hmax
    subst heq
    have hzero : η * γBar / snrMax η γBar h - h ^ 2 = 0 := by
      unfold snrMax
      field_simp [hh.ne']
      ring
    rw [hzero, Real.sqrt_zero, mul_zero, sub_zero]
  · have heq : γ = snrMin η γBar h D_y := le_antisymm hmin hγ₁
    subst heq
    have hrad : η * γBar / snrMin η γBar h D_y - h ^ 2 = (D_y / 2) ^ 2 := by
      unfold snrMin
      have hden : h ^ 2 + D_y ^ 2 / 4 ≠ 0 := by positivity
      field_simp [hη.ne', hγBar.ne', hden]
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp [hD.ne']
    ring
  · rfl

theorem snrCdf_nonneg {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) (γ : ℝ) :
    0 ≤ snrCdf η γBar h D_y γ := by
  rcases le_or_gt γ (snrMin η γBar h D_y) with hle | hgt
  · rw [snrCdf_of_le_snrMin hη hγBar hh hD hle]
  · rcases le_or_gt (snrMax η γBar h) γ with hge | hlt
    · rw [snrCdf_of_ge_snrMax hge]
      exact zero_le_one
    · rw [snrCdf_of_mem_Icc hη hγBar hh hD hgt.le hlt.le]
      have hγ_pos : 0 < γ := lt_trans (snrMin_pos hη hγBar hh) hgt
      have hrad : η * γBar / γ - h ^ 2 ≤ (D_y / 2) ^ 2 := by
        have hmin : η * γBar / γ ≤ h ^ 2 + D_y ^ 2 / 4 := by
          rw [div_le_iff₀ hγ_pos]
          have := (div_lt_iff₀ (by positivity : 0 < h ^ 2 + D_y ^ 2 / 4)).mp hgt
          linarith
        linarith
      have hsqrt : Real.sqrt (η * γBar / γ - h ^ 2) ≤ D_y / 2 := by
        calc
          Real.sqrt (η * γBar / γ - h ^ 2) ≤ Real.sqrt ((D_y / 2) ^ 2) :=
            Real.sqrt_le_sqrt hrad
          _ = D_y / 2 := Real.sqrt_sq (by positivity)
      have : (2 / D_y) * Real.sqrt (η * γBar / γ - h ^ 2) ≤ 1 := by
        calc
          (2 / D_y) * Real.sqrt (η * γBar / γ - h ^ 2) ≤ (2 / D_y) * (D_y / 2) := by
            gcongr
          _ = 1 := by field_simp [hD.ne']
      linarith

theorem snrCdf_le_one {η γBar h D_y : ℝ} (hD : 0 < D_y) (γ : ℝ) :
    snrCdf η γBar h D_y γ ≤ 1 := by
  unfold snrCdf
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · have : 0 ≤ (2 / D_y) * Real.sqrt (η * γBar / γ - h ^ 2) := by positivity
    linarith

theorem monotone_snrCdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    Monotone (snrCdf η γBar h D_y) := by
  intro γ₁ γ₂ hle
  rcases le_or_gt γ₁ (snrMin η γBar h D_y) with h₁ | h₁
  · rw [snrCdf_of_le_snrMin hη hγBar hh hD h₁]
    exact snrCdf_nonneg hη hγBar hh hD γ₂
  · rcases le_or_gt (snrMax η γBar h) γ₂ with h₂ | h₂
    · rw [snrCdf_of_ge_snrMax h₂]
      exact snrCdf_le_one hD γ₁
    · have h₁_max : γ₁ ≤ snrMax η γBar h := le_trans hle h₂.le
      have h₂_min : snrMin η γBar h D_y ≤ γ₂ := le_trans h₁.le hle
      rw [snrCdf_of_mem_Icc hη hγBar hh hD h₁.le h₁_max,
        snrCdf_of_mem_Icc hη hγBar hh hD h₂_min h₂.le]
      have hγ₁_pos : 0 < γ₁ := lt_trans (snrMin_pos hη hγBar hh) h₁
      have hdiv : η * γBar / γ₂ ≤ η * γBar / γ₁ :=
        div_le_div_of_nonneg_left (mul_nonneg hη.le hγBar.le) hγ₁_pos hle
      have hsqrt : Real.sqrt (η * γBar / γ₂ - h ^ 2) ≤ Real.sqrt (η * γBar / γ₁ - h ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have : (2 / D_y) * Real.sqrt (η * γBar / γ₂ - h ^ 2) ≤
          (2 / D_y) * Real.sqrt (η * γBar / γ₁ - h ^ 2) := by
        gcongr
      linarith

theorem continuous_snrCdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    Continuous (snrCdf η γBar h D_y) := by
  let a := snrMin η γBar h D_y
  let b := snrMax η γBar h
  have ha_pos : 0 < a := snrMin_pos hη hγBar hh
  let g : ℝ → ℝ := fun γ ↦ 1 - (2 / D_y) * Real.sqrt (max 0 (η * γBar / max γ a - h ^ 2))
  have hg_cont : Continuous g := by
    refine continuous_const.sub (continuous_const.mul (Real.continuous_sqrt.comp ?_))
    refine continuous_const.max ((continuous_const.div ?_ ?_).sub continuous_const)
    · exact continuous_id.max continuous_const
    · intro γ
      exact (lt_of_lt_of_le ha_pos (le_max_right γ a)).ne'
  have heq : snrCdf η γBar h D_y = g := by
    ext γ
    dsimp [g]
    rcases le_or_gt γ a with hle | hgt
    · rw [snrCdf_of_le_snrMin hη hγBar hh hD hle, max_eq_right hle]
      have hrad : η * γBar / a - h ^ 2 = (D_y / 2) ^ 2 := by
        dsimp [a, snrMin]
        have hden : h ^ 2 + D_y ^ 2 / 4 ≠ 0 := by positivity
        field_simp [hη.ne', hγBar.ne', hden]
        ring
      rw [hrad, max_eq_right (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [hD.ne']
      ring
    · rw [max_eq_left hgt.le]
      rcases le_or_gt b γ with hge | hlt
      · rw [snrCdf_of_ge_snrMax hge]
        have hnonpos : η * γBar / γ - h ^ 2 ≤ 0 := by
          have : η * γBar / γ ≤ h ^ 2 := by
            rw [div_le_iff₀ (lt_trans ha_pos hgt)]
            dsimp [b, snrMax] at hge
            have := (div_le_iff₀ (sq_pos_of_pos hh)).mp hge
            linarith
          linarith
        rw [max_eq_left hnonpos, Real.sqrt_zero, mul_zero, sub_zero]
      · rw [snrCdf_of_mem_Icc hη hγBar hh hD hgt.le hlt.le]
        have hnonneg : 0 ≤ η * γBar / γ - h ^ 2 := by
          have : h ^ 2 ≤ η * γBar / γ := by
            rw [le_div_iff₀ (lt_trans ha_pos hgt)]
            dsimp [b, snrMax] at hlt
            have := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hlt
            linarith
          linarith
        rw [max_eq_right hnonneg]
  rw [heq]
  exact hg_cont

/-- `snrCdf η γBar h D_y` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_snrCdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    ProbabilityTheory.IsCdf (snrCdf η γBar h D_y) := by
  have hcont := continuous_snrCdf hη hγBar hh hD
  refine ⟨monotone_snrCdf hη hγBar hh hD, fun x ↦ hcont.continuousAt.continuousWithinAt, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (snrMin η γBar h D_y)] with γ hγ
    exact (snrCdf_of_le_snrMin hη hγBar hh hD hγ).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (snrMax η γBar h)] with γ hγ
    exact (snrCdf_of_ge_snrMax hγ).symm

/-- Pushforward law of `alignedSnr η γBar h` under
`TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)` matches `snrCdf η γBar h D_y`
(`PinchingSecrecy.tex`, eq. (6)). -/
theorem uniformMeasure_alignedSnr_Iic {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) (γ : ℝ) :
    (TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)).map (alignedSnr η γBar h)
      (Set.Iic γ) = ENNReal.ofReal (snrCdf η γBar h D_y γ) := by
  have hab : -D_y / 2 < D_y / 2 := by linarith
  have hmeas : Measurable (alignedSnr η γBar h) := by
    unfold alignedSnr
    fun_prop
  rw [Measure.map_apply hmeas measurableSet_Iic, TauCeti.Probability.uniformMeasure_apply]
  have hsub : D_y / 2 - (-D_y / 2) = D_y := by ring
  rw [hsub]
  rcases le_or_gt (snrMax η γBar h) γ with hge | hlt
  · rw [snrCdf_of_ge_snrMax hge, ENNReal.ofReal_one]
    have hinter : alignedSnr η γBar h ⁻¹' Set.Iic γ ∩ Set.Ioc (-D_y / 2) (D_y / 2) =
        Set.Ioc (-D_y / 2) (D_y / 2) := by
      refine Set.inter_eq_right.mpr fun y _ ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Iic, alignedSnr, snrMax] at *
      exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hη.le hγBar.le) (sq_pos_of_pos hh)
        (by nlinarith)) hge
    rw [hinter, Real.volume_Ioc, hsub, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
  · rcases le_or_gt γ (snrMin η γBar h D_y) with hle | hgt
    · rw [snrCdf_of_le_snrMin hη hγBar hh hD hle, ENNReal.ofReal_zero]
      have hsub_sing : alignedSnr η γBar h ⁻¹' Set.Iic γ ∩ Set.Ioc (-D_y / 2) (D_y / 2) ⊆
          {D_y / 2} := by
        intro y hy
        simp only [Set.mem_singleton_iff]
        by_contra hne
        have hy_lt : y < D_y / 2 := lt_of_le_of_ne hy.2.2 hne
        have hsq : y ^ 2 < D_y ^ 2 / 4 := by nlinarith [hy.2.1]
        have hgt_min : snrMin η γBar h D_y < alignedSnr η γBar h y := by
          unfold snrMin alignedSnr
          apply div_lt_div_of_pos_left (mul_pos hη hγBar) (by positivity)
          linarith
        linarith [Set.mem_preimage.mp hy.1, Set.mem_Iic.mp (Set.mem_preimage.mp hy.1)]
      have hvol : volume (alignedSnr η γBar h ⁻¹' Set.Iic γ ∩ Set.Ioc (-D_y / 2) (D_y / 2)) = 0 :=
        measure_mono_null hsub_sing Real.volume_singleton
      rw [hvol, mul_zero]
    · rw [snrCdf_of_mem_Icc hη hγBar hh hD hgt.le hlt.le]
      have hγ_pos : 0 < γ := lt_trans (snrMin_pos hη hγBar hh) hgt
      have hrad_pos : 0 < η * γBar / γ - h ^ 2 := by
        have : h ^ 2 < η * γBar / γ := by
          rw [lt_div_iff₀ hγ_pos]
          have := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hlt
          linarith
        linarith
      let r := Real.sqrt (η * γBar / γ - h ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
      have hr_lt : r < D_y / 2 := by
        have hrad : η * γBar / γ - h ^ 2 < (D_y / 2) ^ 2 := by
          have := (div_lt_iff₀ (by positivity : 0 < h ^ 2 + D_y ^ 2 / 4)).mp hgt
          have : η * γBar / γ < h ^ 2 + D_y ^ 2 / 4 := by
            rw [div_lt_iff₀ hγ_pos]
            linarith
          linarith
        calc
          r < Real.sqrt ((D_y / 2) ^ 2) := Real.sqrt_lt_sqrt hrad_pos.le hrad
          _ = D_y / 2 := Real.sqrt_sq (by positivity)
      have hr_sq : r ^ 2 = η * γBar / γ - h ^ 2 := Real.sq_sqrt hrad_pos.le
      have hiff : ∀ y : ℝ, alignedSnr η γBar h y ≤ γ ↔ y ≤ -r ∨ r ≤ y := by
        intro y
        unfold alignedSnr
        rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hγ_pos]
        constructor
        · intro hy
          have hsq : r ^ 2 ≤ y ^ 2 := by linarith
          rcases le_or_gt 0 y with hy0 | hy0
          · right
            nlinarith
          · left
            nlinarith
        · rintro (hy | hy)
          · have hsq : r ^ 2 ≤ y ^ 2 := by nlinarith
            linarith
          · have hsq : r ^ 2 ≤ y ^ 2 := by nlinarith
            linarith
      have hinter : alignedSnr η γBar h ⁻¹' Set.Iic γ ∩ Set.Ioc (-D_y / 2) (D_y / 2) =
          Set.Ioc (-D_y / 2) (-r) ∪ Set.Icc r (D_y / 2) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_union,
          Set.mem_Icc, hiff y]
        constructor
        · rintro ⟨hy_or, hy1, hy2⟩
          rcases hy_or with hy_le | hy_ge
          · exact Or.inl ⟨hy1, hy_le⟩
          · exact Or.inr ⟨hy_ge, hy2⟩
        · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
          · exact ⟨Or.inl hy2, hy1, by linarith⟩
          · exact ⟨Or.inr hy1, by linarith, hy2⟩
      have hdisj : Disjoint (Set.Ioc (-D_y / 2) (-r)) (Set.Icc r (D_y / 2)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hinter, measure_union hdisj measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_inv_of_pos hD, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [r]
      field_simp [hD.ne']
      ring

/-- Derivative of `snrCdf η γBar h D_y` on `(snrMin, snrMax)` equals `snrPdf η γBar h D_y`
(`PinchingSecrecy.tex`, Section II Corollary, lines 160–180). -/
theorem hasDerivAt_snrCdf {η γBar h D_y γ : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y)
    (hγ : γ ∈ Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h)) :
    HasDerivAt (snrCdf η γBar h D_y) (snrPdf η γBar h D_y γ) γ := by
  have hγ_pos : 0 < γ := lt_trans (snrMin_pos hη hγBar hh) hγ.1
  have hrad_pos : 0 < η * γBar / γ - h ^ 2 := by
    have : h ^ 2 < η * γBar / γ := by
      rw [lt_div_iff₀ hγ_pos]
      have := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hγ.2
      linarith
    linarith
  have hd_inner : HasDerivAt (fun t : ℝ ↦ (η * γBar) / t - h ^ 2)
      ((0 * γ - η * γBar * 1) / γ ^ 2) γ :=
    ((hasDerivAt_const γ (η * γBar)).div (hasDerivAt_id γ) hγ_pos.ne').sub_const (h ^ 2)
  have hd_sqrt := hd_inner.rpow_const (p := (1 : ℝ) / 2) (Or.inl hrad_pos.ne')
  have hd_sqrt' : HasDerivAt (fun t : ℝ ↦ Real.sqrt (η * γBar / t - h ^ 2))
      (((0 * γ - η * γBar * 1) / γ ^ 2) * ((1 : ℝ) / 2) *
        (η * γBar / γ - h ^ 2) ^ ((1 : ℝ) / 2 - 1)) γ := by
    convert hd_sqrt using 1
    ext t
    rw [Real.sqrt_eq_rpow]
  have hd_g : HasDerivAt (fun t : ℝ ↦ 1 - (2 / D_y) * Real.sqrt (η * γBar / t - h ^ 2))
      (snrPdf η γBar h D_y γ) γ := by
    have hmem : snrMin η γBar h D_y ≤ γ ∧ γ ≤ snrMax η γBar h := ⟨hγ.1.le, hγ.2.le⟩
    simp only [snrPdf, hmem, and_self, ↓reduceIte]
    convert (hasDerivAt_const γ (1 : ℝ)).sub (hd_sqrt'.const_mul (2 / D_y)) using 1
    have hhalf : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
    rw [hhalf, Real.rpow_neg hrad_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_ne : Real.sqrt (η * γBar / γ - h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp [hD.ne', hγ_pos.ne', hsqrt_ne]
    ring
  refine hd_g.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hγ.1 hγ.2] with t ht
  exact snrCdf_of_mem_Icc hη hγBar hh hD ht.1.le ht.2.le

theorem snrPdf_nonneg {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hD : 0 < D_y) (γ : ℝ) :
    0 ≤ snrPdf η γBar h D_y γ := by
  unfold snrPdf
  split_ifs
  · positivity
  · exact le_rfl

theorem snrPdf_of_mem_Icc {η γBar h D_y γ : ℝ}
    (hγ₁ : snrMin η γBar h D_y ≤ γ) (hγ₂ : γ ≤ snrMax η γBar h) :
    snrPdf η γBar h D_y γ =
      (1 / D_y) * (η * γBar / (γ ^ 2 * Real.sqrt (η * γBar / γ - h ^ 2))) := by
  simp [snrPdf, hγ₁, hγ₂]

theorem snrPdf_of_notMem_Icc {η γBar h D_y γ : ℝ}
    (hγ : ¬ (snrMin η γBar h D_y ≤ γ ∧ γ ≤ snrMax η γBar h)) :
    snrPdf η γBar h D_y γ = 0 := by
  simp [snrPdf, hγ]

theorem measurable_snrPdf (η γBar h D_y : ℝ) :
    Measurable (snrPdf η γBar h D_y) := by
  unfold snrPdf
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_Ici.inter measurableSet_Iic
  · fun_prop

/-! ### 4. Smooth Change-of-Variables Integration Bridges -/

private theorem alignedSnr_image_Ioo {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    alignedSnr η γBar h '' Set.Ioo 0 (D_y / 2) =
      Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h) := by
  ext γ
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hy₀, hy₁⟩, rfl⟩
    exact alignedSnr_mem_Ioo hη hγBar hh hy₀ hy₁
  · rintro ⟨hγ₁, hγ₂⟩
    have hγ_pos : 0 < γ := lt_trans (snrMin_pos hη hγBar hh) hγ₁
    let y := Real.sqrt (η * γBar / γ - h ^ 2)
    have hrad_pos : 0 < η * γBar / γ - h ^ 2 := by
      have : h ^ 2 < η * γBar / γ := by
        rw [lt_div_iff₀ hγ_pos]
        have := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hγ₂
        linarith
      linarith
    refine ⟨y, ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩, ?_⟩
    · have hrad_lt : η * γBar / γ - h ^ 2 < (D_y / 2) ^ 2 := by
        have := (div_lt_iff₀ (by positivity : 0 < h ^ 2 + D_y ^ 2 / 4)).mp hγ₁
        have : η * γBar / γ < h ^ 2 + D_y ^ 2 / 4 := by
          rw [div_lt_iff₀ hγ_pos]
          linarith
        linarith
      calc
        y < Real.sqrt ((D_y / 2) ^ 2) := Real.sqrt_lt_sqrt (by linarith) hrad_lt
        _ = D_y / 2 := Real.sqrt_sq (by positivity)
    · have hy_sq : y ^ 2 = η * γBar / γ - h ^ 2 := Real.sq_sqrt hrad_pos.le
      unfold alignedSnr
      rw [hy_sq, sub_add_cancel]
      field_simp [hγ_pos.ne']

private theorem abs_deriv_mul_snrPdf_alignedSnr {η γBar h D_y y : ℝ}
    (hη : 0 < η) (hγBar : 0 < γBar) (hh : 0 < h) (hD : 0 < D_y)
    (hy₀ : 0 < y) (hy₁ : y < D_y / 2) :
    |-(2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2| *
      snrPdf η γBar h D_y (alignedSnr η γBar h y) = 2 / D_y := by
  have hmem := alignedSnr_mem_Ioo hη hγBar hh hy₀ hy₁
  rw [snrPdf_of_mem_Icc hmem.1.le hmem.2.le]
  have hden_pos : 0 < y ^ 2 + h ^ 2 := by positivity
  have hsqrt : Real.sqrt (η * γBar / alignedSnr η γBar h y - h ^ 2) = y := by
    have hrad : η * γBar / alignedSnr η γBar h y - h ^ 2 = y ^ 2 := by
      unfold alignedSnr
      field_simp [hη.ne', hγBar.ne', hden_pos.ne']
      ring
    rw [hrad, Real.sqrt_sq hy₀.le]
  have habs : |-(2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2| =
      (2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  rw [habs, hsqrt]
  unfold alignedSnr
  field_simp [hD.ne', hη.ne', hγBar.ne', hy₀.ne', hden_pos.ne']

/-- Exact change-of-variables identity reducing any expectation against `snrPdf` on
`(snrMin, snrMax)` to a smooth integral over `y ∈ (0, D_y / 2)` without endpoint
singularities. -/
theorem setIntegral_Ioo_mul_snrPdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) (g : ℝ → ℝ) :
    ∫ γ in Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h), g γ * snrPdf η γBar h D_y γ =
      (2 / D_y) * ∫ y in Set.Ioo 0 (D_y / 2), g (alignedSnr η γBar h y) := by
  let s := Set.Ioo (0 : ℝ) (D_y / 2)
  have hinj : Set.InjOn (alignedSnr η γBar h) s :=
    (strictAntiOn_alignedSnr hη hγBar hh).injOn.mono (fun _ hy ↦ hy.1.le)
  have hderiv : ∀ y ∈ s, HasDerivWithinAt (alignedSnr η γBar h)
      (-(2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2) s y :=
    fun y _ ↦ (hasDerivAt_alignedSnr hh y).hasDerivWithinAt
  rw [← alignedSnr_image_Ioo hη hγBar hh hD,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm _ (g _), mul_assoc,
    abs_deriv_mul_snrPdf_alignedSnr hη hγBar hh hD hy.1 hy.2, mul_comm]

/-- Reducing any integral against `snrPdf` over `(0, ∞)` to `(snrMin, snrMax)`. -/
theorem setIntegral_Ioi_mul_snrPdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (g : ℝ → ℝ) :
    ∫ γ in Set.Ioi 0, g γ * snrPdf η γBar h D_y γ =
      ∫ γ in Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h), g γ * snrPdf η γBar h D_y γ := by
  have hIcc : ∫ γ in Set.Ioi 0, g γ * snrPdf η γBar h D_y γ =
      ∫ γ in Set.Icc (snrMin η γBar h D_y) (snrMax η γBar h), g γ * snrPdf η γBar h D_y γ := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1
    ext γ
    by_cases hmem : snrMin η γBar h D_y ≤ γ ∧ γ ≤ snrMax η γBar h
    · have hpos : 0 < γ := lt_of_lt_of_le (snrMin_pos hη hγBar hh) hmem.1
      simp [hmem, hpos]
    · simp [hmem, snrPdf_of_notMem_Icc hmem]
  rw [hIcc, integral_Icc_eq_integral_Ioo]

/-- Integrability of `snrPdf` on `(snrMin, snrMax)`. -/
theorem integrableOn_Ioo_snrPdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    IntegrableOn (snrPdf η γBar h D_y) (Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h)) := by
  let s := Set.Ioo (0 : ℝ) (D_y / 2)
  have hinj : Set.InjOn (alignedSnr η γBar h) s :=
    (strictAntiOn_alignedSnr hη hγBar hh).injOn.mono (fun _ hy ↦ hy.1.le)
  have hderiv : ∀ y ∈ s, HasDerivWithinAt (alignedSnr η γBar h)
      (-(2 * η * γBar * y) / (y ^ 2 + h ^ 2) ^ 2) s y :=
    fun y _ ↦ (hasDerivAt_alignedSnr hh y).hasDerivWithinAt
  rw [← alignedSnr_image_Ioo hη hγBar hh hD,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (2 / D_y : ℝ)) s :=
    integrableOn_const (by simp [s])
  refine hconst.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul, abs_deriv_mul_snrPdf_alignedSnr hη hγBar hh hD hy.1 hy.2]

/-- Integrability of `snrPdf` on `(0, ∞)`. -/
theorem integrableOn_Ioi_snrPdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    IntegrableOn (snrPdf η γBar h D_y) (Set.Ioi 0) := by
  have hIcc : IntegrableOn (snrPdf η γBar h D_y)
      (Set.Icc (snrMin η γBar h D_y) (snrMax η γBar h)) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr (integrableOn_Ioo_snrPdf hη hγBar hh hD)
  have hind : Integrable ((Set.Icc (snrMin η γBar h D_y) (snrMax η γBar h)).indicator
      (snrPdf η γBar h D_y)) volume :=
    hIcc.integrable_indicator measurableSet_Icc
  have heq : (Set.Icc (snrMin η γBar h D_y) (snrMax η γBar h)).indicator (snrPdf η γBar h D_y) =
      snrPdf η γBar h D_y := by
    ext γ
    simp only [Set.indicator_apply, Set.mem_Icc]
    split_ifs with h1
    · rfl
    · exact (snrPdf_of_notMem_Icc h1).symm
  rw [heq] at hind
  exact hind.integrableOn

/-- Total probability identity `∫_{0}^{∞} f_{Γ_i}(γ) dγ = 1`. -/
theorem integral_snrPdf_eq_one {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) :
    ∫ γ in Set.Ioi 0, snrPdf η γBar h D_y γ = 1 := by
  have h1 := setIntegral_Ioi_mul_snrPdf (D_y := D_y) hη hγBar hh (fun _ ↦ (1 : ℝ))
  have h2 := setIntegral_Ioo_mul_snrPdf hη hγBar hh hD (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h1 h2
  rw [h1, h2, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp [hD.ne']

/-- Subinterval integral `∫_{(a, b)} f_{Γ_i}(γ) dγ = F_{Γ_i}(max a b) - F_{Γ_i}(a)`
for arbitrary endpoints `a, b : ℝ`. -/
theorem setIntegral_Ioo_snrPdf {η γBar h D_y : ℝ} (hη : 0 < η) (hγBar : 0 < γBar)
    (hh : 0 < h) (hD : 0 < D_y) (a b : ℝ) :
    ∫ γ in Set.Ioo a b, snrPdf η γBar h D_y γ =
      snrCdf η γBar h D_y (max a b) - snrCdf η γBar h D_y a := by
  rcases le_or_gt b a with hba | hab
  · rw [Set.Ioo_eq_empty_of_le hba, setIntegral_empty, max_eq_left hba, sub_self]
  · rw [max_eq_right hab.le]
    let g := (Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℝ))
    have hind : ∫ γ in Set.Ioo a b, snrPdf η γBar h D_y γ =
        ∫ γ in Set.Ioo (snrMin η γBar h D_y) (snrMax η γBar h), g γ * snrPdf η γBar h D_y γ := by
      have hsub := setIntegral_Ioi_mul_snrPdf (D_y := D_y) hη hγBar hh g
      rw [← hsub, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext γ
      by_cases hmem : snrMin η γBar h D_y ≤ γ ∧ γ ≤ snrMax η γBar h
      · have hpos : 0 < γ := lt_of_lt_of_le (snrMin_pos hη hγBar hh) hmem.1
        dsimp [g]
        simp [Set.indicator_apply, hpos]
      · simp [Set.indicator_apply, snrPdf_of_notMem_Icc hmem]
    rw [hind, setIntegral_Ioo_mul_snrPdf hη hγBar hh hD g]
    let yLo := (D_y / 2) * (1 - snrCdf η γBar h D_y b)
    let yHi := (D_y / 2) * (1 - snrCdf η γBar h D_y a)
    have hyLo_nonneg : 0 ≤ yLo :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (snrCdf_le_one hD b))
    have hyHi_le : yHi ≤ D_y / 2 := by
      have h0 := snrCdf_nonneg hη hγBar hh hD a
      have h1 : 1 - snrCdf η γBar h D_y a ≤ 1 := by linarith
      calc
        yHi = (D_y / 2) * (1 - snrCdf η γBar h D_y a) := rfl
        _ ≤ (D_y / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = D_y / 2 := mul_one _
    have hyLo_le_hyHi : yLo ≤ yHi := by
      have hm := monotone_snrCdf hη hγBar hh hD hab.le
      dsimp [yLo, yHi]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hset : ∀ᵐ y ∂volume, y ∈ Set.Ioo 0 (D_y / 2) →
        g (alignedSnr η γBar h y) = (Set.Ioo yLo yHi).indicator (fun _ : ℝ ↦ (1 : ℝ)) y := by
      have hae1 : ∀ᵐ y ∂volume, y ≠ yLo :=
        ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
      have hae2 : ∀ᵐ y ∂volume, y ≠ yHi :=
        ae_iff.mpr (by simp [ne_eq, Decidable.not_not])
      filter_upwards [hae1, hae2] with y hne1 hne2 hy
      dsimp [g]
      simp only [Set.indicator_apply, Set.mem_Ioo]
      have hmem := alignedSnr_mem_Ioo hη hγBar hh hy.1 hy.2
      have hc_eq : snrCdf η γBar h D_y (alignedSnr η γBar h y) = 1 - (2 / D_y) * y := by
        rw [snrCdf_of_mem_Icc hη hγBar hh hD hmem.1.le hmem.2.le]
        have hrad : η * γBar / alignedSnr η γBar h y - h ^ 2 = y ^ 2 := by
          unfold alignedSnr
          have hden : y ^ 2 + h ^ 2 ≠ 0 := by positivity
          field_simp [hη.ne', hγBar.ne', hden]
          ring
        rw [hrad, Real.sqrt_sq hy.1.le]
      have hlt_a : a < alignedSnr η γBar h y ↔ y < yHi := by
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          have hle_cdf := monotone_snrCdf hη hγBar hh hD hlt.le
          rw [hc_eq] at hle_cdf
          dsimp [yHi] at hge
          have hDne : D_y ≠ 0 := hD.ne'
          have h1 : (D_y / 2) * (1 - snrCdf η γBar h D_y a) < y := lt_of_le_of_ne hge hne2.symm
          have h2 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y a)) < (2 / D_y) * y :=
            mul_lt_mul_of_pos_left h1 (by positivity)
          have h3 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y a)) =
              1 - snrCdf η γBar h D_y a := by
            field_simp [hDne]
          linarith
        · intro hlt
          by_contra hle
          push Not at hle
          have hle_cdf := monotone_snrCdf hη hγBar hh hD hle
          rw [hc_eq] at hle_cdf
          dsimp [yHi] at hlt
          have hDne : D_y ≠ 0 := hD.ne'
          have h2 : (2 / D_y) * y < (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y a)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have h3 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y a)) =
              1 - snrCdf η γBar h D_y a := by
            field_simp [hDne]
          linarith
      have hlt_b : alignedSnr η γBar h y < b ↔ yLo < y := by
        constructor
        · intro hlt
          by_contra hle
          push Not at hle
          have hle_cdf := monotone_snrCdf hη hγBar hh hD hlt.le
          rw [hc_eq] at hle_cdf
          dsimp [yLo] at hle
          have hDne : D_y ≠ 0 := hD.ne'
          have h1 : y < (D_y / 2) * (1 - snrCdf η γBar h D_y b) := lt_of_le_of_ne hle hne1
          have h2 : (2 / D_y) * y < (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y b)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
          have h3 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y b)) =
              1 - snrCdf η γBar h D_y b := by
            field_simp [hDne]
          linarith
        · intro hlt
          by_contra hge
          push Not at hge
          have hle_cdf := monotone_snrCdf hη hγBar hh hD hge
          rw [hc_eq] at hle_cdf
          dsimp [yLo] at hlt
          have hDne : D_y ≠ 0 := hD.ne'
          have h2 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y b)) < (2 / D_y) * y :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have h3 : (2 / D_y) * ((D_y / 2) * (1 - snrCdf η γBar h D_y b)) =
              1 - snrCdf η γBar h D_y b := by
            field_simp [hDne]
          linarith
      by_cases hcond : a < alignedSnr η γBar h y ∧ alignedSnr η γBar h y < b
      · have hcond' : yLo < y ∧ y < yHi := ⟨hlt_b.mp hcond.2, hlt_a.mp hcond.1⟩
        simp [hcond, hcond']
      · have hcond' : ¬ (yLo < y ∧ y < yHi) := fun hc ↦ hcond ⟨hlt_a.mpr hc.2, hlt_b.mpr hc.1⟩
        simp [hcond, hcond']
    rw [setIntegral_congr_ae measurableSet_Ioo hset, setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioo 0 (D_y / 2) ∩ Set.Ioo yLo yHi = Set.Ioo yLo yHi :=
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hyLo_nonneg hyHi_le)
    rw [hinter, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    dsimp [yLo, yHi]
    field_simp [hD.ne']
    ring

end Papers.arxiv_2503_18322
