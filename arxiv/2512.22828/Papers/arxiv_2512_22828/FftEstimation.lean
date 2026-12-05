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

public import PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Subspace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2512_22828.RainbowBeamformer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Matrix Signal Model and FFT-Based One-Shot Estimation (`arXiv:2512.22828v1`, Section IV & IV-A)

This module formalizes the Vandermonde matrix signal model `y = F(Θ) s + z` (Eq. (18)), Nyquist
full-rank and Gram positive-definiteness guarantees, and the discrete Fourier transform (FFT) /
zero-padded peak-extraction estimator (Subsection IV-A, Eq. (19)) from Section IV of Park,
Roberts, and Shin (`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- **Matrix signal model (Section IV, Eq. (18))**: `dopplerNode`, `dopplerSteerVec`,
  `dopplerSteerMatrix`, `effectiveSignalVec`, `receivedBasebandVec`, `receivedBasebandVec_eq`,
  `dopplerNode_injOn_fov`, `dopplerNode_comp_injective`, `rank_dopplerSteerMatrix`,
  `mulVec_dopplerSteerMatrix_injective`, `posDef_conjTranspose_mul_dopplerSteerMatrix`,
  `isUnit_det_conjTranspose_mul_dopplerSteerMatrix`.
- **FFT-based estimation (Subsection IV-A, Eq. (19))**: `dftBin`, `zeroPadSignal`,
  `fftBinSpacing`, `fftBinSpacing_zeroPad_le`, `signedBinFreq`, `angleFromDoppler`,
  `angleFromDoppler_dopplerFreq`, `dopplerFreq_angleFromDoppler`, `angleFromDoppler_mem_fov`,
  `norm_geom_sum_eq_iff_eq_one`, `dftBin_zeroPad_noiseless_eq`, `dftBin_zeroPad_single_peak`,
  `fft_exact_angle_recovery`.

## Source correspondence

- Section IV, Eq. (18): `dopplerNode` through
  `isUnit_det_conjTranspose_mul_dopplerSteerMatrix`.
- Subsection IV-A, Eq. (19): `dftBin` through
  `fft_exact_angle_recovery`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2512_22828

noncomputable section

/-! ### 1. Matrix Signal Model (Section IV, Eq. 18) & Nyquist Vandermonde Structure -/

/-- Unit-circle complex exponential node `exp(j 2π f_D(θ) / f_s)` for off-boresight angle `θ`. -/
def dopplerNode (p : SatelliteLink) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * 2 * Real.pi * (dopplerFreq p θ / p.f_s))

/-- Definitional unfolding of `dopplerNode`. -/
theorem dopplerNode_def (p : SatelliteLink) (θ : ℝ) :
    dopplerNode p θ = Complex.exp (Complex.I * 2 * Real.pi * (dopplerFreq p θ / p.f_s)) := rfl

/-- Every Doppler node lies on the complex unit circle `‖dopplerNode p θ‖ = 1`. -/
@[simp]
theorem norm_dopplerNode (p : SatelliteLink) (θ : ℝ) : ‖dopplerNode p θ‖ = 1 := by
  have hexp : Complex.I * 2 * Real.pi * (dopplerFreq p θ / p.f_s) =
      ((2 * Real.pi * (dopplerFreq p θ / p.f_s) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [dopplerNode_def, hexp]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every Doppler node is nonzero in `ℂ`. -/
theorem dopplerNode_ne_zero (p : SatelliteLink) (θ : ℝ) : dopplerNode p θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Conjugate of a unit-circle Doppler node equals its multiplicative inverse. -/
theorem star_dopplerNode (p : SatelliteLink) (θ : ℝ) :
    star (dopplerNode p θ) = (dopplerNode p θ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hmul : star (dopplerNode p θ) * dopplerNode p θ = (‖dopplerNode p θ‖ : ℂ) ^ 2 := by
    simpa [RCLike.star_def] using RCLike.conj_mul (dopplerNode p θ)
  rw [hmul, norm_dopplerNode, Complex.ofReal_one, one_pow]

/-- Length-`L` complex-sinusoid Doppler steering vector `f(θ) = [1, z, ..., z^{L - 1}]^T`. -/
def dopplerSteerVec (p : SatelliteLink) (L : ℕ) (θ : ℝ) : Fin L → ℂ :=
  Matrix.vandermondeVec L (dopplerNode p θ)

/-- Definitional unfolding of `dopplerSteerVec`. -/
theorem dopplerSteerVec_def (p : SatelliteLink) (L : ℕ) (θ : ℝ) :
    dopplerSteerVec p L θ = Matrix.vandermondeVec L (dopplerNode p θ) := rfl

/-- Entrywise formula for the Doppler steering vector `dopplerSteerVec`. -/
@[simp, grind =]
theorem dopplerSteerVec_apply (p : SatelliteLink) (L : ℕ) (θ : ℝ) (ℓ : Fin L) :
    dopplerSteerVec p L θ ℓ =
      Complex.exp (Complex.I * 2 * Real.pi * (dopplerFreq p θ / p.f_s) * (ℓ : ℕ)) := by
  rw [dopplerSteerVec_def, Matrix.vandermondeVec_apply, dopplerNode_def, ← Complex.exp_nat_mul]
  congr 1; ring

/-- Every entry of `dopplerSteerVec p L θ` has unit modulus. -/
theorem norm_dopplerSteerVec_entry (p : SatelliteLink) (L : ℕ) (θ : ℝ) (ℓ : Fin L) :
    ‖dopplerSteerVec p L θ ℓ‖ = 1 := by
  rw [dopplerSteerVec_def, Matrix.vandermondeVec_apply, norm_pow, norm_dopplerNode, one_pow]

/-- Self-inner product `f(θ)^H f(θ) = L` of a length-`L` Doppler steering vector. -/
theorem star_dotProduct_dopplerSteerVec_self (p : SatelliteLink) (L : ℕ) (θ : ℝ) :
    star (dopplerSteerVec p L θ) ⬝ᵥ dopplerSteerVec p L θ = (L : ℂ) := by
  rw [dotProduct]; trans ∑ _ℓ : Fin L, (1 : ℂ)
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hmul : star (dopplerSteerVec p L θ ℓ) * dopplerSteerVec p L θ ℓ =
        (‖dopplerSteerVec p L θ ℓ‖ : ℂ) ^ 2 := by
      simpa [RCLike.star_def] using RCLike.conj_mul (dopplerSteerVec p L θ ℓ)
    rw [Pi.star_apply, hmul, norm_dopplerSteerVec_entry, Complex.ofReal_one, one_pow]
  · simp

/-- Rectangular `L × K` Doppler steering matrix `F(Θ) = [f(θ_1), ..., f(θ_K)]`. -/
def dopplerSteerMatrix (p : SatelliteLink) (L : ℕ) {K : ℕ} (θ : Fin K → ℝ) :
    Matrix (Fin L) (Fin K) ℂ :=
  Matrix.powerVandermonde L (fun k ↦ dopplerNode p (θ k))

/-- Definitional unfolding of `dopplerSteerMatrix`. -/
theorem dopplerSteerMatrix_def (p : SatelliteLink) (L : ℕ) {K : ℕ} (θ : Fin K → ℝ) :
    dopplerSteerMatrix p L θ = Matrix.powerVandermonde L (fun k ↦ dopplerNode p (θ k)) := rfl

/-- Entrywise evaluation of `dopplerSteerMatrix`. -/
@[simp, grind =]
theorem dopplerSteerMatrix_apply (p : SatelliteLink) (L : ℕ) {K : ℕ} (θ : Fin K → ℝ)
    (ℓ : Fin L) (k : Fin K) : dopplerSteerMatrix p L θ ℓ k = dopplerNode p (θ k) ^ (ℓ : ℕ) := rfl

/-- The `k`-th column of `dopplerSteerMatrix p L θ` equals `dopplerSteerVec p L (θ k)`. -/
@[simp]
theorem col_dopplerSteerMatrix (p : SatelliteLink) (L : ℕ) {K : ℕ} (θ : Fin K → ℝ) (k : Fin K) :
    (dopplerSteerMatrix p L θ).col k = dopplerSteerVec p L (θ k) := rfl

/-- Effective received pilot symbol vector `s = [g̃_1 x_1, ..., g̃_K x_K]^T ∈ ℂ^K`. -/
def effectiveSignalVec (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) : Fin K → ℂ :=
  fun k ↦ effectiveChannel p (g k) (θ k) τ φ * x k

/-- Definitional unfolding of `effectiveSignalVec`. -/
theorem effectiveSignalVec_def (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) :
    effectiveSignalVec p g θ x τ φ = fun k ↦ effectiveChannel p (g k) (θ k) τ φ * x k := rfl

/-- Entrywise evaluation of `effectiveSignalVec`. -/
@[simp, grind =]
theorem effectiveSignalVec_apply (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) (k : Fin K) :
    effectiveSignalVec p g θ x τ φ k = effectiveChannel p (g k) (θ k) τ φ * x k := rfl

/-- Discrete-time received baseband measurement vector `y = [y[0], ..., y[L - 1]]^T ∈ ℂ^L`. -/
def receivedBasebandVec (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) (z : Fin p.L → ℂ) : Fin p.L → ℂ :=
  fun ℓ ↦ receivedBaseband p g θ x τ φ z ℓ

/-- Definitional unfolding of `receivedBasebandVec`. -/
theorem receivedBasebandVec_def (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) (z : Fin p.L → ℂ) :
    receivedBasebandVec p g θ x τ φ z = fun ℓ ↦ receivedBaseband p g θ x τ φ z ℓ := rfl

/-- Entrywise evaluation of `receivedBasebandVec`. -/
@[simp, grind =]
theorem receivedBasebandVec_apply (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) (z : Fin p.L → ℂ) (ℓ : Fin p.L) :
    receivedBasebandVec p g θ x τ φ z ℓ = receivedBaseband p g θ x τ φ z ℓ := rfl

/-- Matrix-vector representation `y = F(Θ) s + z` of the received complex baseband signal. -/
theorem receivedBasebandVec_eq (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ : ℝ) (z : Fin p.L → ℂ) :
    receivedBasebandVec p g θ x τ φ z =
      (dopplerSteerMatrix p p.L θ).mulVec (effectiveSignalVec p g θ x τ φ) + z := by
  ext ℓ
  rw [receivedBasebandVec_apply, receivedBaseband_def, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dopplerSteerMatrix_apply, effectiveSignalVec_apply, dopplerNode_def, ← Complex.exp_nat_mul,
    mul_comm (Complex.exp _)]; congr 2; ring

private lemma int_eq_zero_of_exp_two_pi_div_eq_one {d : ℤ} {N : ℕ} (hN : 0 < N)
    (hd : |d| < (N : ℤ))
    (hexp : Complex.exp (Complex.I * 2 * Real.pi * (d : ℝ) / (N : ℝ)) = 1) : d = 0 := by
  rw [Complex.exp_eq_one_iff] at hexp; obtain ⟨q, hq⟩ := hexp
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal : (d : ℝ) / (N : ℝ) = (q : ℝ) := by
    exact_mod_cast (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) (by linear_combination hq) :
      ((d : ℝ) / (N : ℝ) : ℂ) = (q : ℂ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_abs : |(q : ℝ)| < 1 := by
    rw [← hreal, abs_div, abs_of_pos hN_pos, div_lt_one hN_pos]; exact_mod_cast hd
  obtain ⟨hq1, hq2⟩ := abs_lt.mp (by exact_mod_cast hq_abs : |q| < 1)
  have hq0 : q = 0 := by omega
  rw [hq0, Int.cast_zero, div_eq_zero_iff] at hreal; exact_mod_cast hreal.resolve_right hN_pos.ne'

/-- Under Nyquist sampling `2 α cos β < f_s`, `dopplerNode p` is injective on `fov p.beta`. -/
theorem dopplerNode_injOn_fov (p : SatelliteLink)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    Set.InjOn (dopplerNode p) (fov p.beta) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rw [dopplerNode_def, dopplerNode_def, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal : (dopplerFreq p θ₁ - dopplerFreq p θ₂) / p.f_s = (m : ℝ) := by
    exact_mod_cast (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) (by linear_combination hm) :
      ((dopplerFreq p θ₁ - dopplerFreq p θ₂) / p.f_s : ℂ) = (m : ℂ))
  have habs_diff : |dopplerFreq p θ₁ - dopplerFreq p θ₂| ≤ 2 * dopplerCoeff p * Real.cos p.beta :=
    (abs_sub _ _).trans (by linarith [abs_dopplerFreq_le p hθ₁, abs_dopplerFreq_le p hθ₂])
  have hm_abs : |(m : ℝ)| < 1 := by
    rw [← hreal, abs_div, abs_of_pos p.f_s_pos, div_lt_one p.f_s_pos]
    exact lt_of_le_of_lt habs_diff hnyq
  obtain ⟨hm1, hm2⟩ := abs_lt.mp (by exact_mod_cast hm_abs : |m| < 1)
  have hm_zero : m = 0 := by omega
  have hfreq_eq : dopplerFreq p θ₁ = dopplerFreq p θ₂ := by
    rw [hm_zero, Int.cast_zero, div_eq_zero_iff] at hreal
    exact sub_eq_zero.mp (hreal.resolve_right p.f_s_pos.ne')
  exact dopplerFreq_injOn_fov p hθ₁ hθ₂ hfreq_eq

/-- Under Nyquist sampling `2 α cos β < f_s`, an injective tuple `θ : Fin K → ℝ` in `fov p.beta`
maps to pairwise distinct unit-circle nodes `dopplerNode p (θ k)`. -/
theorem dopplerNode_comp_injective (p : SatelliteLink) {K : ℕ} {θ : Fin K → ℝ}
    (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    Function.Injective (fun k ↦ dopplerNode p (θ k)) :=
  fun k₁ k₂ h ↦ hθ_inj (dopplerNode_injOn_fov p hnyq (hθ_fov k₁) (hθ_fov k₂) h)

/-- Under Nyquist sampling `2 α cos β < f_s`, `dopplerSteerMatrix p L θ` has rank `K` for
`K ≤ L` and injective `θ` in `fov p.beta`. -/
theorem rank_dopplerSteerMatrix (p : SatelliteLink) {L K : ℕ} (hKL : K ≤ L) {θ : Fin K → ℝ}
    (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) : (dopplerSteerMatrix p L θ).rank = K :=
  Matrix.rank_powerVandermonde hKL (dopplerNode_comp_injective p hθ_fov hθ_inj hnyq)

/-- Under Nyquist sampling `2 α cos β < f_s`, `(dopplerSteerMatrix p L θ).mulVec` is injective
for `K ≤ L` and injective `θ` in `fov p.beta`. -/
theorem mulVec_dopplerSteerMatrix_injective (p : SatelliteLink) {L K : ℕ} (hKL : K ≤ L)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    Function.Injective (dopplerSteerMatrix p L θ).mulVec :=
  Matrix.mulVec_powerVandermonde_injective hKL (dopplerNode_comp_injective p hθ_fov hθ_inj hnyq)

/-- Under Nyquist sampling `2 α cos β < f_s`, `F(Θ)^H F(Θ)` is positive definite for `K ≤ L` and
injective `θ` in `fov p.beta`. -/
theorem posDef_conjTranspose_mul_dopplerSteerMatrix (p : SatelliteLink) {L K : ℕ} (hKL : K ≤ L)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    ((dopplerSteerMatrix p L θ)ᴴ * dopplerSteerMatrix p L θ).PosDef :=
  Matrix.posDef_conjTranspose_mul_powerVandermonde hKL
    (dopplerNode_comp_injective p hθ_fov hθ_inj hnyq)

/-- Under Nyquist sampling `2 α cos β < f_s`, `F(Θ)^H F(Θ)` has a unit determinant for `K ≤ L`
and injective `θ` in `fov p.beta`. -/
theorem isUnit_det_conjTranspose_mul_dopplerSteerMatrix (p : SatelliteLink) {L K : ℕ}
    (hKL : K ≤ L) {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta)
    (hθ_inj : Function.Injective θ) (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) :
    IsUnit ((dopplerSteerMatrix p L θ)ᴴ * dopplerSteerMatrix p L θ).det :=
  Matrix.isUnit_det_conjTranspose_mul_powerVandermonde hKL
    (dopplerNode_comp_injective p hθ_fov hθ_inj hnyq)

/-! ### 2. FFT-Based Estimation (Subsection IV-A, Eq. 19) -/

/-- Unnormalized `N_fft`-point discrete Fourier transform bin `m` of a signal `y`. -/
def dftBin (N_fft : ℕ) (y : Fin N_fft → ℂ) (m : Fin N_fft) : ℂ :=
  ∑ ℓ : Fin N_fft,
    y ℓ * Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ))

/-- Definitional unfolding of `dftBin`. -/
theorem dftBin_def (N_fft : ℕ) (y : Fin N_fft → ℂ) (m : Fin N_fft) :
    dftBin N_fft y m = ∑ ℓ : Fin N_fft,
      y ℓ * Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ)) :=
  rfl

/-- Zero-padding a length-`L` signal `y` to length `N_fft`. -/
def zeroPadSignal (L N_fft : ℕ) (y : Fin L → ℂ) : Fin N_fft → ℂ :=
  fun ℓ ↦ if h : ℓ.1 < L then y ⟨ℓ.1, h⟩ else 0

/-- Definitional unfolding of `zeroPadSignal`. -/
theorem zeroPadSignal_def (L N_fft : ℕ) (y : Fin L → ℂ) :
    zeroPadSignal L N_fft y = fun ℓ ↦ if h : ℓ.1 < L then y ⟨ℓ.1, h⟩ else 0 := rfl

/-- Evaluation of `zeroPadSignal L N_fft y` within the active support `ℓ < L`. -/
@[simp]
theorem zeroPadSignal_apply_of_lt {L N_fft : ℕ} (y : Fin L → ℂ) {ℓ : Fin N_fft} (h : ℓ.1 < L) :
    zeroPadSignal L N_fft y ℓ = y ⟨ℓ.1, h⟩ := dite_eq_left h

/-- Evaluation of `zeroPadSignal L N_fft y` in the zero-padded tail `L ≤ ℓ`. -/
@[simp]
theorem zeroPadSignal_apply_of_le {L N_fft : ℕ} (y : Fin L → ℂ) {ℓ : Fin N_fft} (h : L ≤ ℓ.1) :
    zeroPadSignal L N_fft y ℓ = 0 := dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Zero-padding to the original length `L` returns the original signal `y`. -/
@[simp]
theorem zeroPadSignal_self {L : ℕ} (y : Fin L → ℂ) : zeroPadSignal L L y = y := by
  ext ℓ; exact zeroPadSignal_apply_of_lt y ℓ.isLt

/-- Frequency spacing `f_s / N_fft` (Hz) between adjacent `N_fft`-point DFT bins. -/
def fftBinSpacing (f_s : ℝ) (N_fft : ℕ) : ℝ := f_s / (N_fft : ℝ)

/-- Definitional unfolding of `fftBinSpacing`. -/
theorem fftBinSpacing_def (f_s : ℝ) (N_fft : ℕ) : fftBinSpacing f_s N_fft = f_s / (N_fft : ℝ) := rfl

/-- Positivity of the DFT frequency bin spacing for `0 < f_s` and `0 < N_fft`. -/
theorem fftBinSpacing_pos {f_s : ℝ} {N_fft : ℕ} (hf : 0 < f_s) (hN : 0 < N_fft) :
    0 < fftBinSpacing f_s N_fft := div_pos hf (Nat.cast_pos.mpr hN)

/-- Zero-padding (`L ≤ N_fft`) reduces or preserves the DFT bin spacing: `f_s / N_fft ≤ f_s / L`. -/
theorem fftBinSpacing_zeroPad_le {f_s : ℝ} {L N_fft : ℕ} (hf : 0 < f_s) (hL : 0 < L)
    (hLN : L ≤ N_fft) : fftBinSpacing f_s N_fft ≤ fftBinSpacing f_s L :=
  div_le_div_of_nonneg_left hf.le (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hLN)

/-- Two-sided centered frequency (Hz) associated with `N_fft`-point DFT bin `m : Fin N_fft`. -/
def signedBinFreq (f_s : ℝ) (N_fft : ℕ) (m : Fin N_fft) : ℝ :=
  if 2 * m.1 < N_fft then (m : ℝ) * (f_s / (N_fft : ℝ))
  else ((m : ℝ) - (N_fft : ℝ)) * (f_s / (N_fft : ℝ))

/-- Definitional unfolding of `signedBinFreq`. -/
theorem signedBinFreq_def (f_s : ℝ) (N_fft : ℕ) (m : Fin N_fft) :
    signedBinFreq f_s N_fft m =
      if 2 * m.1 < N_fft then (m : ℝ) * (f_s / (N_fft : ℝ))
      else ((m : ℝ) - (N_fft : ℝ)) * (f_s / (N_fft : ℝ)) := rfl

/-- Every centered DFT bin frequency lies inside the Nyquist interval `[-f_s / 2, f_s / 2)`. -/
theorem signedBinFreq_mem_Ico {f_s : ℝ} (hf : 0 < f_s) {N_fft : ℕ} (m : Fin N_fft) :
    signedBinFreq f_s N_fft m ∈ Set.Ico (-f_s / 2) (f_s / 2) := by
  have hN_pos : (0 : ℝ) < (N_fft : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) m.isLt)
  have hm_lt : (m : ℝ) < (N_fft : ℝ) := Nat.cast_lt.mpr m.isLt
  rw [signedBinFreq_def, Set.mem_Ico]; split_ifs with h
  · have h2m : 2 * (m : ℝ) < (N_fft : ℝ) := by exact_mod_cast h
    refine ⟨by linarith [show (0 : ℝ) ≤ (m : ℝ) * (f_s / (N_fft : ℝ)) by positivity], ?_⟩
    rw [← mul_div_assoc, div_lt_div_iff₀ hN_pos zero_lt_two]; nlinarith
  · have h2m : (N_fft : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast not_lt.mp h
    refine ⟨?_, by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hm_lt) (div_pos hf hN_pos)]⟩
    rw [← mul_div_assoc, div_le_div_iff₀ zero_lt_two hN_pos]; nlinarith

/-- Distinct DFT bins map to distinct centered frequencies when `0 < f_s`. -/
theorem signedBinFreq_injective {f_s : ℝ} (hf : 0 < f_s) (N_fft : ℕ) :
    Function.Injective (signedBinFreq f_s N_fft) := by
  intro m₁ m₂ heq
  have hN_pos : (0 : ℝ) < (N_fft : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) m₁.isLt)
  have hstep : f_s / (N_fft : ℝ) ≠ 0 := (div_pos hf hN_pos).ne'
  rw [signedBinFreq_def, signedBinFreq_def] at heq; split_ifs at heq with h1 h2 h2
  · exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hstep heq)
  · have h0 : 0 ≤ (m₁ : ℝ) * (f_s / (N_fft : ℝ)) := by positivity
    have hlt : ((m₂ : ℝ) - (N_fft : ℝ)) * (f_s / (N_fft : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr m₂.isLt)) (div_pos hf hN_pos)
    linarith
  · have hlt : ((m₁ : ℝ) - (N_fft : ℝ)) * (f_s / (N_fft : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr m₁.isLt)) (div_pos hf hN_pos)
    have h0 : 0 ≤ (m₂ : ℝ) * (f_s / (N_fft : ℝ)) := by positivity
    linarith
  · exact Fin.ext (by exact_mod_cast sub_left_inj.mp (mul_right_cancel₀ hstep heq))

/-- Closed-form off-boresight angle estimator `θ̂ = -arcsin(f̂_D / α)` from a Doppler estimate. -/
def angleFromDoppler (p : SatelliteLink) (f_D_hat : ℝ) : ℝ :=
  -Real.arcsin (f_D_hat / dopplerCoeff p)

/-- Definitional unfolding of `angleFromDoppler`. -/
theorem angleFromDoppler_def (p : SatelliteLink) (f_D_hat : ℝ) :
    angleFromDoppler p f_D_hat = -Real.arcsin (f_D_hat / dopplerCoeff p) := rfl

/-- Exact angle recovery `angleFromDoppler p (dopplerFreq p θ) = θ` across `fov p.beta`. -/
theorem angleFromDoppler_dopplerFreq (p : SatelliteLink) {θ : ℝ} (hθ : θ ∈ fov p.beta) :
    angleFromDoppler p (dopplerFreq p θ) = θ := by
  rw [angleFromDoppler_def, dopplerFreq_def]
  have hα : dopplerCoeff p ≠ 0 := (dopplerCoeff_pos p).ne'
  have hdiv : -dopplerCoeff p * Real.sin θ / dopplerCoeff p = Real.sin (-θ) := by
    rw [Real.sin_neg]; field_simp
  have hneg_icc : -θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hmem := fov_subset_Icc p.beta_nonneg (neg_mem_fov_iff.mpr hθ)
    rwa [Set.mem_Icc, show -Real.pi / 2 = -(Real.pi / 2) by ring] at hmem
  rw [hdiv, Real.arcsin_sin hneg_icc.1 hneg_icc.2, neg_neg]

/-- Right-inverse identity `dopplerFreq p (angleFromDoppler p f_D_hat) = f_D_hat` whenever
`|f_D_hat| ≤ α cos β`. -/
theorem dopplerFreq_angleFromDoppler (p : SatelliteLink) {f_D_hat : ℝ}
    (hf : |f_D_hat| ≤ dopplerCoeff p * Real.cos p.beta) :
    dopplerFreq p (angleFromDoppler p f_D_hat) = f_D_hat := by
  have hα_pos : 0 < dopplerCoeff p := dopplerCoeff_pos p
  have habs_le : |f_D_hat| ≤ dopplerCoeff p :=
    le_trans hf (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one p.beta) hα_pos.le)
  have hdiv : |f_D_hat / dopplerCoeff p| ≤ 1 := by
    rw [abs_div, abs_of_pos hα_pos, div_le_one hα_pos]; exact habs_le
  have hbounds := abs_le.mp hdiv
  rw [dopplerFreq_def, angleFromDoppler_def, Real.sin_neg, Real.sin_arcsin hbounds.1 hbounds.2]
  have hα_ne : dopplerCoeff p ≠ 0 := hα_pos.ne'; field_simp

/-- Any Doppler estimate satisfying `|f_D_hat| ≤ α cos β` maps into `fov p.beta`. -/
theorem angleFromDoppler_mem_fov (p : SatelliteLink) {f_D_hat : ℝ}
    (hf : |f_D_hat| ≤ dopplerCoeff p * Real.cos p.beta) :
    angleFromDoppler p f_D_hat ∈ fov p.beta := by
  have hα_pos : 0 < dopplerCoeff p := dopplerCoeff_pos p
  have hdiv : |f_D_hat / dopplerCoeff p| ≤ Real.cos p.beta := by
    rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]; simpa [mul_comm] using hf
  have hbounds := abs_le.mp hdiv; have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : -(Real.pi / 2 - p.beta) ≤ Real.arcsin (f_D_hat / dopplerCoeff p) :=
    calc -(Real.pi / 2 - p.beta)
        = Real.arcsin (Real.sin (-(Real.pi / 2 - p.beta))) :=
          (Real.arcsin_sin (by linarith [p.beta_nonneg])
            (by linarith [p.beta_lt_half_pi, hpi])).symm
      _ ≤ Real.arcsin (f_D_hat / dopplerCoeff p) :=
          Real.arcsin_le_arcsin (by rw [Real.sin_neg, Real.sin_pi_div_two_sub]; exact hbounds.1)
  have hhigh : Real.arcsin (f_D_hat / dopplerCoeff p) ≤ Real.pi / 2 - p.beta :=
    calc Real.arcsin (f_D_hat / dopplerCoeff p)
        ≤ Real.arcsin (Real.sin (Real.pi / 2 - p.beta)) :=
          Real.arcsin_le_arcsin (by rw [Real.sin_pi_div_two_sub]; exact hbounds.2)
      _ = Real.pi / 2 - p.beta :=
          Real.arcsin_sin (by linarith [p.beta_lt_half_pi, hpi]) (by linarith [p.beta_nonneg])
  rw [mem_fov_iff, angleFromDoppler_def]; constructor <;> linarith

/-- Triangle-inequality equality characterization for geometric sums on the complex unit circle:
for `2 ≤ L` and `‖w‖ = 1`, `‖∑ ℓ : Fin L, w ^ ℓ‖ = L` holds if and only if `w = 1`. -/
theorem norm_geom_sum_eq_iff_eq_one {L : ℕ} (hL : 2 ≤ L) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖∑ ℓ : Fin L, w ^ (ℓ : ℕ)‖ = (L : ℝ) ↔ w = 1 := by
  refine ⟨fun hnorm ↦ ?_, fun hw1 ↦ ?_⟩
  · have hL_eq : L = 2 + (L - 2) := (Nat.add_sub_cancel' hL).symm
    have hsum_split :
        ∑ ℓ : Fin L, w ^ (ℓ : ℕ) = (1 + w) + ∑ ℓ : Fin (L - 2), w ^ (2 + (ℓ : ℕ)) := by
      have hcard : ∑ ℓ : Fin L, w ^ (ℓ : ℕ) = ∑ ℓ : Fin (2 + (L - 2)), w ^ (ℓ : ℕ) :=
        Fintype.sum_equiv (finCongr hL_eq) _ _ fun ℓ ↦ by simp
      rw [hcard, Fin.sum_univ_add, Fin.sum_univ_two]; simp
    have htail_le : ‖∑ ℓ : Fin (L - 2), w ^ (2 + (ℓ : ℕ))‖ ≤ ((L - 2 : ℕ) : ℝ) :=
      (norm_sum_le _ _).trans (by simp [hw])
    have htri : (L : ℝ) ≤ ‖1 + w‖ + ((L - 2 : ℕ) : ℝ) :=
      calc (L : ℝ) = ‖(1 + w) + ∑ ℓ : Fin (L - 2), w ^ (2 + (ℓ : ℕ))‖ := by rw [← hsum_split, hnorm]
        _ ≤ ‖1 + w‖ + ‖∑ ℓ : Fin (L - 2), w ^ (2 + (ℓ : ℕ))‖ := norm_add_le _ _
        _ ≤ ‖1 + w‖ + ((L - 2 : ℕ) : ℝ) := by gcongr
    have hL_real : (L : ℝ) = 2 + ((L - 2 : ℕ) : ℝ) := by exact_mod_cast hL_eq
    have h1w_ge : 2 ≤ ‖1 + w‖ := by linarith
    have hnormSq_w : w.re ^ 2 + w.im ^ 2 = 1 := by
      have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
      rw [Complex.normSq_apply] at hns; nlinarith
    have hnormSq_1w : 4 ≤ (1 + w.re) ^ 2 + w.im ^ 2 := by
      have hsq : 4 ≤ ‖1 + w‖ ^ 2 := by nlinarith
      have hns : Complex.normSq (1 + w) = ‖1 + w‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [Complex.normSq_apply] at hns
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im] at hns; nlinarith
    have hre_le : w.re ≤ 1 :=
      le_trans (le_abs_self _) (by simpa [hw] using Complex.abs_re_le_norm w)
    have hre_ge : 1 ≤ w.re := by nlinarith
    exact Complex.ext (le_antisymm hre_le hre_ge) (sq_eq_zero_iff.mp (by nlinarith))
  · subst hw1; simp

private lemma exp_signedBinFreq_mul_neg_bin {f_s : ℝ} (hf : 0 < f_s) {N_fft : ℕ}
    (m n : Fin N_fft) (ℓ : ℕ) :
    Complex.exp (Complex.I * 2 * Real.pi * (signedBinFreq f_s N_fft m / f_s) * ℓ) *
      Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * (ℓ : ℝ) / (N_fft : ℝ)) =
      Complex.exp
        (Complex.I * 2 * Real.pi * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℝ) / (N_fft : ℝ)) ^ ℓ := by
  have hN_ne : (N_fft : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) m.isLt).ne'
  have hf_ne : (f_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  rw [← Complex.exp_add, ← Complex.exp_nat_mul, signedBinFreq_def]; split_ifs
  · congr 1; push_cast; field_simp; ring
  · push_cast
    have hexp_eq :
        Complex.I * 2 * (Real.pi : ℂ) *
            (((m : ℂ) - (N_fft : ℂ)) * ((f_s : ℂ) / (N_fft : ℂ)) / (f_s : ℂ)) * (ℓ : ℂ) +
          -Complex.I * 2 * (Real.pi : ℂ) * (n : ℂ) * (ℓ : ℂ) / (N_fft : ℂ) =
        (ℓ : ℂ) * (Complex.I * 2 * (Real.pi : ℂ) * ((m : ℂ) - (n : ℂ)) / (N_fft : ℂ)) +
          ((-(ℓ : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp; ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact evaluation of the `N_fft`-point DFT on a zero-padded length-`L` signal (`L ≤ N_fft`). -/
theorem dftBin_zeroPad_eq {L N_fft : ℕ} (hLN : L ≤ N_fft) (y : Fin L → ℂ) (n : Fin N_fft) :
    dftBin N_fft (zeroPadSignal L N_fft y) n =
      ∑ ℓ : Fin L,
        y ℓ *
          Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ)) := by
  rw [dftBin_def]
  have hsplit :
      ∑ ℓ : Fin N_fft,
        zeroPadSignal L N_fft y ℓ *
          Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ)) =
      ∑ ℓ : Fin (L + (N_fft - L)),
        zeroPadSignal L N_fft y (Fin.cast (Nat.add_sub_cancel' hLN) ℓ) *
          Complex.exp
            (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ)) :=
    Fintype.sum_equiv (finCongr (Nat.add_sub_cancel' hLN).symm) _ _ fun ℓ ↦ by simp
  rw [hsplit, Fin.sum_univ_add]
  have htail :
      ∑ ℓ : Fin (N_fft - L),
        zeroPadSignal L N_fft y (Fin.cast (Nat.add_sub_cancel' hLN) (Fin.natAdd L ℓ)) *
          Complex.exp
            (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) *
              (((Fin.natAdd L ℓ : Fin (L + (N_fft - L))) : ℕ) : ℝ) / (N_fft : ℝ)) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [zeroPadSignal_apply_of_le y (by simp), zero_mul]
  rw [htail, add_zero]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [zeroPadSignal_apply_of_lt y (by simp)]; simp

/-- Exact DTFT geometric-sum evaluation of the zero-padded `N_fft`-point DFT (`L ≤ N_fft`) in the
noiseless multi-satellite regime `y = F(Θ) s`. -/
theorem dftBin_zeroPad_noiseless_sum (p : SatelliteLink) {L N_fft K : ℕ} (hLN : L ≤ N_fft)
    (θ : Fin K → ℝ) (s : Fin K → ℂ) (n : Fin N_fft) :
    dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) n =
      ∑ k : Fin K, s k *
        ∑ ℓ : Fin L,
          (dopplerNode p (θ k) *
            Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) / (N_fft : ℝ))) ^ (ℓ : ℕ) := by
  rw [dftBin_zeroPad_eq hLN]
  simp only [Matrix.mulVec, dotProduct, dopplerSteerMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((ℓ : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) / (N_fft : ℝ)) =
      -Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ) / (N_fft : ℝ) := by push_cast; ring
  rw [hexp]; ring

private lemma dftBin_zeroPad_bin_factor (p : SatelliteLink) {L N_fft : ℕ}
    (θ : ℝ) (m n : Fin N_fft) (hfreq : dopplerFreq p θ = signedBinFreq p.f_s N_fft m) :
    ∑ ℓ : Fin L,
        (dopplerNode p θ *
          Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) / (N_fft : ℝ))) ^ (ℓ : ℕ) =
      ∑ ℓ : Fin L,
        Complex.exp
          (Complex.I * 2 * Real.pi * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℝ) / (N_fft : ℝ)) ^
          (ℓ : ℕ) := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_pow, ← Complex.exp_nat_mul, dopplerNode_def, ← Complex.exp_nat_mul, hfreq]
  have hmul :
      Complex.exp
          (((ℓ : ℕ) : ℂ) * (Complex.I * 2 * Real.pi * (signedBinFreq p.f_s N_fft m / p.f_s))) *
        Complex.exp
          (((ℓ : ℕ) : ℂ) * (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) / (N_fft : ℝ))) =
      Complex.exp (Complex.I * 2 * Real.pi * (signedBinFreq p.f_s N_fft m / p.f_s) * ℓ) *
        Complex.exp (-Complex.I * 2 * Real.pi * ((n : ℕ) : ℝ) * (ℓ : ℝ) / (N_fft : ℝ)) := by
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hmul, exp_signedBinFreq_mul_neg_bin p.f_s_pos m n ℓ]

private lemma norm_exp_two_pi_div (d : ℤ) (N_fft : ℕ) :
    ‖Complex.exp (Complex.I * 2 * Real.pi * (d : ℝ) / (N_fft : ℝ))‖ = 1 := by
  have hexp : Complex.I * 2 * Real.pi * (d : ℝ) / (N_fft : ℝ) =
      ((2 * Real.pi * (d : ℝ) / (N_fft : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Single-satellite (`K = 1`) zero-padded DFT peak recovery (`0 < L ≤ N_fft`). -/
theorem dftBin_zeroPad_single_peak (p : SatelliteLink) {L N_fft : ℕ} (hLN : L ≤ N_fft)
    (θ : Fin 1 → ℝ) (s : Fin 1 → ℂ) (m₀ : Fin N_fft)
    (hfreq : dopplerFreq p (θ 0) = signedBinFreq p.f_s N_fft m₀) :
    dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) m₀ =
        (L : ℂ) * s 0 ∧
      (∀ n : Fin N_fft,
        ‖dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) n‖ ≤
          (L : ℝ) * ‖s 0‖) ∧
      (2 ≤ L → s 0 ≠ 0 → ∀ n : Fin N_fft,
        ‖dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) n‖ =
          (L : ℝ) * ‖s 0‖ ↔ n = m₀) := by
  let y := (dopplerSteerMatrix p L θ).mulVec s
  change dftBin N_fft (zeroPadSignal L N_fft y) m₀ = (L : ℂ) * s 0 ∧
    (∀ n : Fin N_fft, ‖dftBin N_fft (zeroPadSignal L N_fft y) n‖ ≤ (L : ℝ) * ‖s 0‖) ∧
    (2 ≤ L → s 0 ≠ 0 → ∀ n : Fin N_fft,
      ‖dftBin N_fft (zeroPadSignal L N_fft y) n‖ = (L : ℝ) * ‖s 0‖ ↔ n = m₀)
  let ωf : Fin N_fft → ℂ := fun n ↦ Complex.exp
    (Complex.I * 2 * Real.pi * (((m₀.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℝ) / (N_fft : ℝ))
  have hbin : ∀ n : Fin N_fft,
      dftBin N_fft (zeroPadSignal L N_fft y) n = s 0 * ∑ ℓ : Fin L, ωf n ^ (ℓ : ℕ) := fun n ↦ by
    rw [dftBin_zeroPad_noiseless_sum p hLN, Fin.sum_univ_one,
      dftBin_zeroPad_bin_factor p (θ 0) m₀ n hfreq]
  have hat_m0 : dftBin N_fft (zeroPadSignal L N_fft y) m₀ = (L : ℂ) * s 0 := by
    rw [hbin m₀]; simp [ωf, mul_comm]
  have hle_all : ∀ n : Fin N_fft, ‖dftBin N_fft (zeroPadSignal L N_fft y) n‖ ≤ (L : ℝ) * ‖s 0‖ := by
    intro n; rw [hbin n, norm_mul]
    have hsum_le : ‖∑ ℓ : Fin L, ωf n ^ (ℓ : ℕ)‖ ≤ (L : ℝ) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [norm_pow, norm_exp_two_pi_div ((m₀.1 : ℤ) - (n.1 : ℤ)) N_fft, one_pow]]; simp
    nlinarith [norm_nonneg (s 0)]
  refine ⟨hat_m0, hle_all, fun hL hs0 n ↦ ⟨fun hnorm ↦ ?_, fun hn ↦ ?_⟩⟩
  · rw [hbin n, norm_mul] at hnorm
    have hsum_norm : ‖∑ ℓ : Fin L, ωf n ^ (ℓ : ℕ)‖ = (L : ℝ) :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hs0) (by linarith)
    have hw1 := (norm_geom_sum_eq_iff_eq_one hL
      (norm_exp_two_pi_div ((m₀.1 : ℤ) - (n.1 : ℤ)) N_fft)).mp hsum_norm
    have hd_int : |(m₀.1 : ℤ) - (n.1 : ℤ)| < (N_fft : ℤ) := by rw [abs_lt]; omega
    have hd0 := int_eq_zero_of_exp_two_pi_div_eq_one (lt_of_le_of_lt (Nat.zero_le _) m₀.isLt)
      hd_int hw1
    exact Fin.ext (by omega)
  · subst hn; rw [hat_m0, norm_mul, Complex.norm_natCast, mul_comm]

/-- Exact DFT evaluation and off-peak vanishing on the `L`-point centered FFT grid (`N_fft = L`)
when `y = F(Θ) s` and `∀ k, f_D(θ_k) = signedBinFreq f_s N_fft (m k)` for injective `m`. -/
theorem dftBin_zeroPad_noiseless_eq (p : SatelliteLink) {L N_fft K : ℕ} (hL : 0 < L)
    (hN : N_fft = L) (θ : Fin K → ℝ) (s : Fin K → ℂ) (m : Fin K → Fin N_fft)
    (hm_inj : Function.Injective m)
    (hfreq : ∀ k : Fin K, dopplerFreq p (θ k) = signedBinFreq p.f_s N_fft (m k)) :
    (∀ k : Fin K,
      dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) (m k) =
        (L : ℂ) * s k) ∧
    (∀ n : Fin N_fft, n ∉ Set.range m →
      dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) n = 0) := by
  subst N_fft
  have horth : ∀ (a : Fin K) (b : Fin L),
      ∑ ℓ : Fin L, (dopplerNode p (θ a) *
        Complex.exp (-Complex.I * 2 * Real.pi * ((b : ℕ) : ℝ) / (L : ℝ))) ^ (ℓ : ℕ) =
        if m a = b then (L : ℂ) else 0 := by
    intro a b; rw [dftBin_zeroPad_bin_factor p (θ a) (m a) b (hfreq a)]
    split_ifs with hab
    · subst hab; simp
    · let ω : ℂ := Complex.exp
        (Complex.I * 2 * Real.pi * (((m a).1 : ℤ) - (b.1 : ℤ) : ℤ) / (L : ℝ))
      change ∑ ℓ : Fin L, ω ^ (ℓ : ℕ) = 0
      have hω_pow : ω ^ L = 1 := by
        rw [← Complex.exp_nat_mul]; have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
        have hexp :
            (L : ℂ) * (Complex.I * 2 * Real.pi * (((m a).1 : ℤ) - (b.1 : ℤ) : ℤ) / (L : ℝ)) =
              ((((m a).1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := fun h1 ↦ hab (Fin.ext (by
        have := int_eq_zero_of_exp_two_pi_div_eq_one hL (by rw [abs_lt]; omega) h1; omega))
      have hgeom : (∑ ℓ : Fin L, ω ^ (ℓ : ℕ)) * (ω - 1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, hω_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
  refine ⟨fun k ↦ ?_, fun n hn ↦ ?_⟩
  · rw [dftBin_zeroPad_noiseless_sum p le_rfl]
    simp_rw [horth _ (m k), hm_inj.eq_iff]; simp [mul_comm]
  · rw [dftBin_zeroPad_noiseless_sum p le_rfl]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [horth k n, ite_eq_right_iff.mpr fun h ↦ absurd ⟨k, h⟩ hn, mul_zero]

/-- Exact end-to-end angle recovery from centered FFT peak frequencies in the noiseless regime. -/
theorem fft_exact_angle_recovery (p : SatelliteLink) {L N_fft K : ℕ} (hL : 0 < L)
    (hN : N_fft = L) (θ : Fin K → ℝ) (hθ_fov : ∀ k, θ k ∈ fov p.beta)
    (s : Fin K → ℂ) (m : Fin K → Fin N_fft) (hm_inj : Function.Injective m)
    (hfreq : ∀ k : Fin K, dopplerFreq p (θ k) = signedBinFreq p.f_s N_fft (m k)) :
    (∀ k : Fin K,
      dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) (m k) =
        (L : ℂ) * s k) ∧
    (∀ n : Fin N_fft, n ∉ Set.range m →
      dftBin N_fft (zeroPadSignal L N_fft ((dopplerSteerMatrix p L θ).mulVec s)) n = 0) ∧
    (∀ k : Fin K, angleFromDoppler p (signedBinFreq p.f_s N_fft (m k)) = θ k) := by
  have hdft := dftBin_zeroPad_noiseless_eq p hL hN θ s m hm_inj hfreq
  exact ⟨hdft.1, hdft.2, fun k ↦ by rw [← hfreq k, angleFromDoppler_dopplerFreq p (hθ_fov k)]⟩

end

end Papers.arxiv_2512_22828

end
