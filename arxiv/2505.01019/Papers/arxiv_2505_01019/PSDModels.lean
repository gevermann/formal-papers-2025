module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Bridging Statistical
   Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework",
   arXiv:2505.01019 (v1), https://arxiv.org/abs/2505.01019v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01019.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Power Spectral Density Models, Zernike Spectral Weights, and Cutoff Decay

This module formalizes the analytical power spectral density (PSD) models, total roughness
variance relations, radially symmetric Zernike spectral weights, super-exponential modal cutoff
decay, and power-law discretization truncation scaling of Netzer Moriya's Ray Deflection Function
(RDF) framework (`arXiv:2505.01019v1`):

1. **Case I: Uniform Band-Limited PSD** (Sections 2.2.2 and 2.4.1):
   - exact two-dimensional spatial-frequency integral over $\mathbb{R}^2$:
     $$\int_{\mathbb{R}^2} \mathrm{uniformBandPSD}(P_0, f_{\min}, f_{\max})(f)\,\mathrm{d}f
       = P_0 \pi (f_{\max}^2 - f_{\min}^2)$$
     for $0 \le f_{\min} \le f_{\max}$ (`integral_uniformBandPSD`),
   - variance-to-amplitude inversion $P_0 = \frac{\sigma^2}{\pi (f_{\max}^2 - f_{\min}^2)}$ for
     $0 \le f_{\min} < f_{\max}$ (`uniformBandPSD_amplitude_of_variance`),
   - exact radially symmetric Zernike spectral weight reduction to $[f_{\min}, f_{\max}]$ for any
     $0 \le f_{\min} \le f_{\max}$ (`radialZernikeSpectralWeight_uniformBand`), and
   - narrow-band sandwich bounds and exact midpoint mean-value representation on
     $[f_c - \Delta f / 2, f_c + \Delta f / 2]$
     (`radialZernikeSpectralWeight_uniformBand_narrow_bound`,
     `exists_radialZernikeSpectralWeight_uniformBand_narrow_eq`).
2. **Case II: Isotropic Gaussian PSD and Super-Exponential Modal Cutoff** (Sections 2.2.3,
   2.4.2, 2.4.3, 4.3, and 5.2.3):
   - exact two-dimensional Gaussian PSD integral
     $$\int_{\mathbb{R}^2} P_0 \exp\!\left(-\frac{\|f\|^2}{2\sigma_f^2}\right)\mathrm{d}f
       = 2\pi \sigma_f^2 P_0$$
     (`integral_gaussianPSD`) and amplitude inversion $P_0 = \frac{\sigma_h^2}{2\pi \sigma_f^2}$
     (`gaussianPSD_amplitude_of_variance`),
   - correlation-length parameterizations $\sigma_f = 1 / (2\pi l_c)$,
     $\sigma_h^2 = \frac{P_0}{2\pi l_c^2}$, and $\sigma_\theta = \lambda \sigma_f =
     \frac{\lambda}{2\pi l_c}$ (`gaussianPSD_variance_of_corrLen`,
     `gaussianAngularStd_eq_lam_mul_freqStd`),
   - exact radially symmetric Gaussian spectral weight integral
     (`radialZernikeSpectralWeight_gaussian`),
   - sharp factorial moment bound (`radialZernikeSpectralWeight_gaussian_le_factorial`) and
     **rigorous super-exponential cutoff decay bounds**
     (`radialZernikeSpectralWeight_gaussian_le_superExp`,
     `radialZernikeSpectralWeight_gaussian_le_corrLen_cutoff`): for all $P_0 \ge 0$,
     $\sigma_f > 0$, $R > 0$, and $m \ge 1$,
     $$\omega_{2m, 0}
       \le \frac{2\pi^3 P_0 \sigma_f^2}{2m + 1}
           \left(\frac{e \pi^2 \sigma_f^2 R^2}{m}\right)^{2m}
       = \frac{\pi P_0}{2 (2m + 1) l_c^2}
         \left(\frac{e R^2}{4 m l_c^2}\right)^{2m},$$
     together with $\lim_{m \to \infty} \omega_{2m, 0} = 0$
     (`tendsto_radialZernikeSpectralWeight_gaussian_atTop`) and concrete mirror cutoff benchmarks
     ($R = 0.2\,\mathrm{m}, l_c = 10^{-3}\,\mathrm{m} \implies 2\pi R / l_c = 400\pi$ and
     normalized $2\pi R / l_c = 20$).
3. **Power-Law PSD High-Frequency Truncation Error** (Section 5.2.1):
   - exact evaluation for $\mathrm{PSD}(f_r) = C f_r^{-p}$ ($C \ge 0$, $p > 2$, $f_{\max} > 0$):
     $$\epsilon_{\mathrm{trunc}}
       = \sqrt{2\pi \int_{f_{\max}}^\infty C f_r^{-p} f_r\,\mathrm{d}f_r}
       = \sqrt{\frac{2\pi C}{p - 2}}\,f_{\max}^{1 - p / 2}$$
     (`truncationError_powerLaw`).

## Main declarations

- `Papers.arxiv_2505_01019.integral_uniformBandPSD`,
  `Papers.arxiv_2505_01019.uniformBandPSD_amplitude_of_variance`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_uniformBand`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_uniformBand_narrow_bound`,
  `Papers.arxiv_2505_01019.exists_radialZernikeSpectralWeight_uniformBand_narrow_eq`
- `Papers.arxiv_2505_01019.integral_gaussianPSD`,
  `Papers.arxiv_2505_01019.gaussianPSD_amplitude_of_variance`,
  `Papers.arxiv_2505_01019.gaussianPSD_variance_of_corrLen`,
  `Papers.arxiv_2505_01019.gaussianAngularStd_eq_lam_mul_freqStd`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_gaussian`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_gaussian_le_factorial`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_gaussian_le_superExp`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight_gaussian_le_corrLen_cutoff`,
  `Papers.arxiv_2505_01019.tendsto_radialZernikeSpectralWeight_gaussian_atTop`,
  `Papers.arxiv_2505_01019.gaussian_cutoff_parameter_mirror_benchmark`,
  `Papers.arxiv_2505_01019.gaussian_cutoff_parameter_normalized_benchmark`
- `Papers.arxiv_2505_01019.truncationError_powerLaw`

## Source correspondence

- `RDF_17_T.tex` (`arXiv:2505.01019v1`): Sections 2.2.2 (`322–340`), 2.2.3 (`370–404`),
  2.4.1 (`741–775`), 2.4.2 (`785–798`), 2.4.3 (`800–875`), 4.3 (`1135–1157`), and
  5.2.1–5.2.3 (`1231–1259`).

## Formalization Notes

- Sections 2.4.1–2.4.3 (`RDF_17_T.tex:764, 770, 811`) inherit the $(f_r R)^{-2n - 2}$ exponent from
  `RDF_17_T.tex:500`; all spectral-weight theorems in this module use the exact circular-aperture
  radial Zernike weight `radialZernikeSpectralWeight` with denominator $(f_r R)^2$, under which
  super-exponential modal decay for Gaussian PSDs holds rigorously with rate
  $\bigl(e \pi^2 \sigma_f^2 R^2 / m\bigr)^{2m} = \bigl(e R^2 / (4 m l_c^2)\bigr)^{2m}$.
-/

open MeasureTheory Set Filter Real
open scoped Interval Matrix Topology

public section

namespace Papers.arxiv_2505_01019

/-! ### Planar Polar-Coordinate Bridge on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBridge

private lemma norm_finTwo_eq_complex_norm (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = ‖(⟨x, y⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ← sq]

private lemma integral_euclideanFin2_eq_complex (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ f : EuclideanSpace ℝ (Fin 2), g f) = ∫ z : ℂ, g !₂[z.re, z.im] := by
  let e1 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he1_apply (p : ℝ × ℝ) : e1 p = !₂[p.1, p.2] := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have he2 : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  rw [← he1.integral_comp', ← he2.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [he1_apply, Complex.measurableEquivRealProd]

private lemma integral_euclideanFin2_eq_prod (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ f : EuclideanSpace ℝ (Fin 2), g f) = ∫ p : ℝ × ℝ, g !₂[p.1, p.2] := by
  let e1 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he1_apply (p : ℝ × ℝ) : e1 p = !₂[p.1, p.2] := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  rw [← he1.integral_comp']
  simp_rw [he1_apply]

private lemma besselJ_natCast_sq_le_pow_div_factorial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselJ (Nat.cast n) x ^ 2 ≤ ((x / 2) ^ n / (n.factorial : ℝ)) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases n with _ | n
    · simp
    · rw [Real.besselJ_zero,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
          zero_pow two_ne_zero]
      exact sq_nonneg _
  · have hγ := Real.abs_besselJ_le_div_Gamma (ν := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx_pos
    rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hγ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hγ 2

end PlanarBridge

/-! ### 1. Case I: Uniform Band-Limited PSD -/

section UniformBandPSD

/-- **Two-dimensional integral of the uniform band-limited PSD** (`RDF_17_T.tex:331–335`):
for $0 \le f_{\min} \le f_{\max}$, integrating `uniformBandPSD P₀ fmin fmax` over
$\mathbb{R}^2$ gives the annular area times $P_0$, namely
$P_0 \pi (f_{\max}^2 - f_{\min}^2)$. -/
theorem integral_uniformBandPSD (P₀ : ℝ) {fmin fmax : ℝ}
    (hfmin : 0 ≤ fmin) (hfmax : fmin ≤ fmax) :
    (∫ f : EuclideanSpace ℝ (Fin 2), uniformBandPSD P₀ fmin fmax f) =
      P₀ * Real.pi * (fmax ^ 2 - fmin ^ 2) := by
  rw [integral_euclideanFin2_eq_complex]
  let S : Set ℂ := {z : ℂ | fmin ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ fmax}
  have hS : MeasurableSet S := by
    have hn : Continuous (fun z : ℂ ↦ ‖z - 0‖) := by fun_prop
    exact (isClosed_le continuous_const hn).measurableSet.inter
      (isClosed_le hn continuous_const).measurableSet
  have heq : (fun z : ℂ ↦ uniformBandPSD P₀ fmin fmax !₂[z.re, z.im]) =
      S.indicator (fun _ : ℂ ↦ P₀) := by
    ext z
    rw [uniformBandPSD_apply]
    have hzn : ‖(!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ = ‖z - 0‖ := by
      rw [norm_finTwo_eq_complex_norm, sub_zero]
    simp [S, Set.indicator_apply, hzn]
  rw [heq, MeasureTheory.integral_indicator hS,
    TauCeti.integral_annulus_eq_integral_circleMap hfmin hfmax continuousOn_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
  have htwo_pi : (Real.pi + Real.pi) * P₀ = 2 * Real.pi * P₀ := by ring
  simp_rw [htwo_pi, intervalIntegral.integral_mul_const]
  rw [integral_id]
  ring

/-- **Amplitude of a uniform band-limited PSD from prescribed surface variance**
(`RDF_17_T.tex:338`): if $0 \le f_{\min} < f_{\max}$ and the integrated PSD equals $\sigma^2$,
then $P_0 = \frac{\sigma^2}{\pi (f_{\max}^2 - f_{\min}^2)}$. -/
theorem uniformBandPSD_amplitude_of_variance {P₀ fmin fmax σ : ℝ}
    (hfmin : 0 ≤ fmin) (hlt : fmin < fmax)
    (hvar : (∫ f : EuclideanSpace ℝ (Fin 2), uniformBandPSD P₀ fmin fmax f) = σ ^ 2) :
    P₀ = σ ^ 2 / (Real.pi * (fmax ^ 2 - fmin ^ 2)) := by
  rw [integral_uniformBandPSD P₀ hfmin hlt.le] at hvar
  have hdiff : 0 < fmax ^ 2 - fmin ^ 2 := by nlinarith
  have hdenom : Real.pi * (fmax ^ 2 - fmin ^ 2) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero hdiff.ne'
  rw [eq_div_iff hdenom]
  linarith

/-- **Radially symmetric Zernike spectral weight for a uniform band-limited PSD**
(`RDF_17_T.tex:758–765`, with exact aperture-diffraction denominator $(f_r R)^2$):
for $0 \le f_{\min} \le f_{\max}$ and $R \ne 0$,
$$\omega_{2m, 0} = \frac{2\pi (2m + 1) P_0}{R^2} \int_{f_{\min}}^{f_{\max}}
  \frac{J_{2m + 1}(2\pi f_r R)^2}{f_r}\,\mathrm{d}f_r.$$ -/
theorem radialZernikeSpectralWeight_uniformBand (P₀ : ℝ) {fmin fmax R : ℝ}
    (hfmin : 0 ≤ fmin) (hfmax : fmin ≤ fmax) (hR : R ≠ 0) (m : ℕ) :
    radialZernikeSpectralWeight (fun fr ↦ if fmin ≤ fr ∧ fr ≤ fmax then P₀ else 0) R m =
      (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) *
        ∫ fr in fmin..fmax,
          Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr := by
  rw [radialZernikeSpectralWeight_def]
  let g : ℝ → ℝ := fun fr ↦
    (P₀ / R ^ 2) * (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr)
  have heq : EqOn
      (fun fr : ℝ ↦ (if fmin ≤ fr ∧ fr ≤ fmax then P₀ else 0) *
        (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / (fr * R) ^ 2) * fr)
      ((Icc fmin fmax).indicator g) (Ioi (0 : ℝ)) := by
    intro fr hfr
    dsimp only
    have hfr_ne : fr ≠ 0 := (mem_Ioi.mp hfr).ne'
    by_cases hmem : fmin ≤ fr ∧ fr ≤ fmax
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, indicator_of_mem hmem]
      dsimp only [g]
      field_simp [hfr_ne, hR]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, zero_mul, zero_mul,
        indicator_of_notMem hmem]
  have hae : (Ioi (0 : ℝ) ∩ Icc fmin fmax : Set ℝ) =ᵐ[volume] Ioc fmin fmax := by
    rcases eq_or_lt_of_le hfmin with rfl | hfmin_pos
    · have h1 : Ioi (0 : ℝ) ∩ Icc (0 : ℝ) fmax = Ioc (0 : ℝ) fmax := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨hx, _, hxf⟩ ↦ ⟨hx, hxf⟩, fun ⟨hx, hxf⟩ ↦ ⟨hx, hx.le, hxf⟩⟩
      rw [h1]
    · have hsub : Icc fmin fmax ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le hfmin_pos hx.1
      rw [Set.inter_eq_right.mpr hsub]
      exact Ioc_ae_eq_Icc.symm
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Icc, setIntegral_congr_set hae,
    ← intervalIntegral.integral_of_le hfmax]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Narrow-band sandwich bounds for uniform-PSD radial Zernike weights**
(`RDF_17_T.tex:767–771`): on a band $[f_c - \Delta f / 2, f_c + \Delta f / 2]$ with
$P_0 \ge 0$, $\Delta f \ge 0$, $f_c - \Delta f / 2 > 0$, and $R \ne 0$, if $m_{\mathrm{lo}}$
and $m_{\mathrm{hi}}$ bound $J_{2m+1}(2\pi f_r R)^2 / f_r$ on the band, then $\omega_{2m, 0}$
lies between $\frac{2\pi (2m + 1) P_0 \Delta f}{R^2} m_{\mathrm{lo}}$ and
$\frac{2\pi (2m + 1) P_0 \Delta f}{R^2} m_{\mathrm{hi}}$. -/
theorem radialZernikeSpectralWeight_uniformBand_narrow_bound {P₀ fc df R mlo mhi : ℝ}
    (hP₀ : 0 ≤ P₀) (hdf : 0 ≤ df) (hlow : 0 < fc - df / 2) (hR : R ≠ 0) (m : ℕ)
    (hlo : ∀ fr ∈ Icc (fc - df / 2) (fc + df / 2),
      mlo ≤ Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr)
    (hhi : ∀ fr ∈ Icc (fc - df / 2) (fc + df / 2),
      Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr ≤ mhi) :
    (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) * mlo ≤
        radialZernikeSpectralWeight
          (fun fr ↦ if fc - df / 2 ≤ fr ∧ fr ≤ fc + df / 2 then P₀ else 0) R m ∧
      radialZernikeSpectralWeight
          (fun fr ↦ if fc - df / 2 ≤ fr ∧ fr ≤ fc + df / 2 then P₀ else 0) R m ≤
        (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) * mhi := by
  have hab : fc - df / 2 ≤ fc + df / 2 := by linarith
  rw [radialZernikeSpectralWeight_uniformBand P₀ hlow.le hab hR m]
  let ψ : ℝ → ℝ := fun fr ↦
    Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr
  have hψ_cont : ContinuousOn ψ (Icc (fc - df / 2) (fc + df / 2)) := by
    refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ (lt_of_lt_of_le hlow hx.1).ne'
    exact ((Real.continuous_besselJ_natCast (2 * m + 1)).comp
      (by fun_prop : Continuous fun fr : ℝ ↦ 2 * Real.pi * fr * R)).pow 2 |>.continuousOn
  have hψ_int : IntervalIntegrable ψ volume (fc - df / 2) (fc + df / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hψ_cont.integrableOn_compact isCompact_Icc)
  have hlen : (fc + df / 2) - (fc - df / 2) = df := by ring
  have hint_lo : df * mlo ≤ ∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr := by
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hψ_int hlo
    simpa [intervalIntegral.integral_const, smul_eq_mul, hlen] using h1
  have hint_hi : (∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr) ≤ df * mhi := by
    have h2 := intervalIntegral.integral_mono_on hab hψ_int intervalIntegrable_const hhi
    simpa [intervalIntegral.integral_const, smul_eq_mul, hlen] using h2
  have hpref_nonneg : 0 ≤ 2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg Real.two_pi_pos.le (by positivity)) hP₀) (sq_nonneg R)
  constructor
  · calc (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) * mlo
        = (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) * (df * mlo) := by ring
      _ ≤ (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) *
            ∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr :=
          mul_le_mul_of_nonneg_left hint_lo hpref_nonneg
  · calc (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) *
            ∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr
        ≤ (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) * (df * mhi) :=
          mul_le_mul_of_nonneg_left hint_hi hpref_nonneg
      _ = (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) * mhi := by ring

/-- **Exact narrow-band mean-value representation** (`RDF_17_T.tex:770`): for any band
$[f_c - \Delta f / 2, f_c + \Delta f / 2]$ with $\Delta f \ge 0$, $f_c - \Delta f / 2 > 0$,
and $R \ne 0$, there exists an effective frequency
$f_* \in [f_c - \Delta f / 2, f_c + \Delta f / 2]$ such that
$\omega_{2m, 0} = \frac{2\pi (2m + 1) P_0 \Delta f}{R^2}
\frac{J_{2m + 1}(2\pi f_* R)^2}{f_*}$. -/
theorem exists_radialZernikeSpectralWeight_uniformBand_narrow_eq (P₀ : ℝ) {fc df R : ℝ}
    (hdf : 0 ≤ df) (hlow : 0 < fc - df / 2) (hR : R ≠ 0) (m : ℕ) :
    ∃ fstar ∈ Icc (fc - df / 2) (fc + df / 2),
      radialZernikeSpectralWeight
          (fun fr ↦ if fc - df / 2 ≤ fr ∧ fr ≤ fc + df / 2 then P₀ else 0) R m =
        (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) *
          (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fstar * R) ^ 2 / fstar) := by
  rcases eq_or_lt_of_le hdf with rfl | hdf_pos
  · refine ⟨fc, ?_, ?_⟩
    · simp
    · rw [radialZernikeSpectralWeight_uniformBand P₀ (by linarith) (by linarith) hR m]
      simp
  · have hab : fc - df / 2 < fc + df / 2 := by linarith
    let ψ : ℝ → ℝ := fun fr ↦
      Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr
    have hψ_cont : ContinuousOn ψ (Icc (fc - df / 2) (fc + df / 2)) := by
      refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ (lt_of_lt_of_le hlow hx.1).ne'
      exact ((Real.continuous_besselJ_natCast (2 * m + 1)).comp
        (by fun_prop : Continuous fun fr : ℝ ↦ 2 * Real.pi * fr * R)).pow 2 |>.continuousOn
    have hne : (Icc (fc - df / 2) (fc + df / 2)).Nonempty := nonempty_Icc.mpr hab.le
    obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := isCompact_Icc.exists_isMinOn hne hψ_cont
    obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ := isCompact_Icc.exists_isMaxOn hne hψ_cont
    have hψ_int : IntervalIntegrable ψ volume (fc - df / 2) (fc + df / 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (hψ_cont.integrableOn_compact isCompact_Icc)
    have hlen : (fc + df / 2) - (fc - df / 2) = df := by ring
    have hlo : df * ψ xmin ≤ ∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr := by
      have h1 := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hψ_int
        fun x hx ↦ hxmin_le hx
      simpa [intervalIntegral.integral_const, smul_eq_mul, hlen] using h1
    have hhi : (∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr) ≤ df * ψ xmax := by
      have h2 := intervalIntegral.integral_mono_on hab.le hψ_int intervalIntegrable_const
        fun x hx ↦ hxmax_ge hx
      simpa [intervalIntegral.integral_const, smul_eq_mul, hlen] using h2
    let avg : ℝ := (∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr) / df
    have havg_mem : avg ∈ Icc (ψ xmin) (ψ xmax) :=
      ⟨(le_div_iff₀' hdf_pos).mpr hlo, (div_le_iff₀' hdf_pos).mpr hhi⟩
    have hmem_img : avg ∈ ψ '' Icc (fc - df / 2) (fc + df / 2) :=
      isPreconnected_Icc.intermediate_value hxmin_mem hxmax_mem hψ_cont havg_mem
    rcases hmem_img with ⟨fstar, hfstar_mem, hfstar_eq⟩
    refine ⟨fstar, hfstar_mem, ?_⟩
    rw [radialZernikeSpectralWeight_uniformBand P₀ hlow.le hab.le hR m]
    have hint_eq : (∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr) = df * ψ fstar := by
      rw [hfstar_eq]
      dsimp [avg]
      field_simp [hdf_pos.ne']
    change (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) *
        (∫ fr in (fc - df / 2)..(fc + df / 2), ψ fr) =
      (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ * df / R ^ 2) * ψ fstar
    rw [hint_eq]
    ring

end UniformBandPSD

/-! ### 2. Case II: Isotropic Gaussian PSD and Super-Exponential Modal Cutoff -/

section GaussianPSD

/-- **Two-dimensional integral of the isotropic Gaussian PSD** (`RDF_17_T.tex:399`):
for $\sigma_f > 0$,
$$\int_{\mathbb{R}^2} P_0 \exp\!\left(-\frac{\|f\|^2}{2\sigma_f^2}\right)\mathrm{d}f
  = 2\pi \sigma_f^2 P_0.$$ -/
theorem integral_gaussianPSD (P₀ : ℝ) {σf : ℝ} (hσf : 0 < σf) :
    (∫ f : EuclideanSpace ℝ (Fin 2), gaussianPSD P₀ σf f) =
      2 * Real.pi * σf ^ 2 * P₀ := by
  rw [integral_euclideanFin2_eq_prod]
  let b : ℝ := 1 / (2 * σf ^ 2)
  have hb : 0 < b := by positivity
  have hprod : (fun p : ℝ × ℝ ↦ gaussianPSD P₀ σf !₂[p.1, p.2]) =
      fun p : ℝ × ℝ ↦ (P₀ * Real.exp (-b * p.1 ^ 2)) * Real.exp (-b * p.2 ^ 2) := by
    ext p
    rw [gaussianPSD_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : -((p.1 ^ 2 + p.2 ^ 2) / (2 * σf ^ 2)) =
        (-b * p.1 ^ 2) + (-b * p.2 ^ 2) := by
      dsimp [b]
      ring
    rw [hexp, Real.exp_add]
    ring
  rw [hprod, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ P₀ * Real.exp (-b * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-b * y ^ 2)),
    MeasureTheory.integral_const_mul, integral_gaussian b]
  have hsq : Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) = Real.pi / b :=
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hb.le)
  calc P₀ * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)
      = P₀ * (Real.pi / b) := by rw [mul_assoc, hsq]
    _ = 2 * Real.pi * σf ^ 2 * P₀ := by
        dsimp [b]
        field_simp [hσf.ne']

/-- **Gaussian PSD peak amplitude from surface height variance** (`RDF_17_T.tex:399`):
if $\sigma_f > 0$ and the total integrated Gaussian PSD equals $\sigma_h^2$, then
$P_0 = \frac{\sigma_h^2}{2\pi \sigma_f^2}$. -/
theorem gaussianPSD_amplitude_of_variance {P₀ σf σh : ℝ} (hσf : 0 < σf)
    (hvar : (∫ f : EuclideanSpace ℝ (Fin 2), gaussianPSD P₀ σf f) = σh ^ 2) :
    P₀ = σh ^ 2 / (2 * Real.pi * σf ^ 2) := by
  rw [integral_gaussianPSD P₀ hσf] at hvar
  have hden : 2 * Real.pi * σf ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hden]
  linarith

/-- **Gaussian PSD height variance in terms of correlation length** (`RDF_17_T.tex:374, 399`):
when $\sigma_f = \mathrm{freqStdOfCorrLen}(l_c) = 1 / (2\pi l_c)$ with $l_c > 0$,
$$\int_{\mathbb{R}^2} \mathrm{gaussianPSD}(P_0, \sigma_f)(f)\,\mathrm{d}f
  = \frac{P_0}{2\pi l_c^2}.$$ -/
theorem gaussianPSD_variance_of_corrLen (P₀ : ℝ) {lc : ℝ} (hlc : 0 < lc) :
    (∫ f : EuclideanSpace ℝ (Fin 2), gaussianPSD P₀ (freqStdOfCorrLen lc) f) =
      P₀ / (2 * Real.pi * lc ^ 2) := by
  have hσf : 0 < freqStdOfCorrLen lc := by
    rw [freqStdOfCorrLen_def]
    positivity
  rw [integral_gaussianPSD P₀ hσf, freqStdOfCorrLen_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hlc.ne']

/-- **Gaussian angular scatter standard deviation** (`RDF_17_T.tex:374, 403`):
$\sigma_\theta = \frac{\lambda}{2\pi l_c} = \lambda \sigma_f$. -/
theorem gaussianAngularStd_eq_lam_mul_freqStd (lam lc : ℝ) :
    gaussianAngularStd lam lc = lam * freqStdOfCorrLen lc := by
  rw [gaussianAngularStd_def, freqStdOfCorrLen_def]
  ring

/-- **Exact radially symmetric Zernike spectral weight for a Gaussian PSD**
(`RDF_17_T.tex:797, 805`): for $R \ne 0$,
$$\omega_{2m, 0} = \frac{2\pi (2m + 1) P_0}{R^2} \int_0^\infty
  \exp\!\left(-\frac{f_r^2}{2\sigma_f^2}\right)
  \frac{J_{2m + 1}(2\pi f_r R)^2}{f_r}\,\mathrm{d}f_r.$$ -/
theorem radialZernikeSpectralWeight_gaussian (P₀ σf : ℝ) {R : ℝ} (hR : R ≠ 0) (m : ℕ) :
    radialZernikeSpectralWeight (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2)))) R m =
      (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) *
        ∫ fr in Ioi (0 : ℝ),
          Real.exp (-(fr ^ 2 / (2 * σf ^ 2))) *
            (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr) := by
  rw [radialZernikeSpectralWeight_def]
  have hcongr : EqOn
      (fun fr : ℝ ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2))) *
        (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / (fr * R) ^ 2) * fr)
      (fun fr : ℝ ↦ (P₀ / R ^ 2) *
        (Real.exp (-(fr ^ 2 / (2 * σf ^ 2))) *
          (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr)))
      (Ioi (0 : ℝ)) := by
    intro fr hfr
    have hfr_ne : fr ≠ 0 := (mem_Ioi.mp hfr).ne'
    field_simp [hfr_ne, hR]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]
  ring

private lemma integrableOn_exp_neg_sq_mul_odd_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun fr : ℝ ↦ Real.exp (-(b * fr ^ 2)) * fr ^ (2 * k + 1)) (Ioi (0 : ℝ)) := by
  have hs : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
  have hbase := integrableOn_rpow_mul_exp_neg_mul_sq hb hs
  refine hbase.congr_fun (fun fr _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, neg_mul]
  ring

private lemma integral_Ioi_exp_neg_sq_mul_odd_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ fr in Ioi (0 : ℝ), Real.exp (-(b * fr ^ 2)) * fr ^ (2 * k + 1)) =
      (k.factorial : ℝ) / (2 * b ^ (k + 1)) := by
  have heq : EqOn
      (fun fr : ℝ ↦ Real.exp (-(b * fr ^ 2)) * fr ^ (2 * k + 1))
      (fun fr : ℝ ↦ fr ^ ((2 * (k : ℝ) + 1)) * Real.exp (-b * fr ^ (2 : ℝ)))
      (Ioi (0 : ℝ)) := by
    intro fr _
    dsimp only
    have hcast : (2 * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast, Real.rpow_two, neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < 2 * (k : ℝ) + 1) hb]
  have hexp1 : -(2 * (k : ℝ) + 1 + 1) / 2 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hexp2 : (2 * (k : ℝ) + 1 + 1) / 2 = (k : ℝ) + 1 := by ring
  rw [hexp1, hexp2, Real.rpow_neg hb.le, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  field_simp [hb.ne']

/-- Nonnegativity of Gaussian radial Zernike spectral weights for $P_0 \ge 0$, $\sigma_f > 0$,
and $R > 0$. -/
theorem radialZernikeSpectralWeight_gaussian_nonneg {P₀ σf R : ℝ}
    (hP₀ : 0 ≤ P₀) (R_ne : R ≠ 0) (m : ℕ) :
    0 ≤ radialZernikeSpectralWeight
      (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2)))) R m := by
  rw [radialZernikeSpectralWeight_gaussian P₀ σf R_ne m]
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg Real.two_pi_pos.le
      (by positivity)) hP₀) (sq_nonneg R)) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun fr hfr ↦ ?_
  exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (mem_Ioi.mp hfr).le)

/-- **Exact factorial upper bound on Gaussian radial Zernike spectral weights**:
for $P_0 \ge 0$, $\sigma_f > 0$, $R > 0$, and any radial half-order $m \in \mathbb{N}$,
$$\omega_{2m, 0} \le 2\pi^3 (2m + 1) P_0 \sigma_f^2
  \frac{(2m)!}{((2m + 1)!)^2} (2 \pi^2 \sigma_f^2 R^2)^{2m}
  = \frac{2\pi^3 P_0 \sigma_f^2}{2m + 1} \frac{(2 \pi^2 \sigma_f^2 R^2)^{2m}}{(2m)!}.$$ -/
theorem radialZernikeSpectralWeight_gaussian_le_factorial {P₀ σf R : ℝ}
    (hP₀ : 0 ≤ P₀) (hσf : 0 < σf) (hR : 0 < R) (m : ℕ) :
    radialZernikeSpectralWeight (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2)))) R m ≤
      (2 * Real.pi ^ 3 * P₀ * σf ^ 2 / (2 * (m : ℝ) + 1)) *
        ((2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
  rw [radialZernikeSpectralWeight_gaussian P₀ σf hR.ne' m]
  let b : ℝ := 1 / (2 * σf ^ 2)
  have hb : 0 < b := by positivity
  let C : ℝ := (Real.pi * R) ^ (4 * m + 2) / (((2 * m + 1).factorial : ℝ) ^ 2)
  let f : ℝ → ℝ := fun fr ↦
    Real.exp (-(fr ^ 2 / (2 * σf ^ 2))) *
      (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr)
  let dom : ℝ → ℝ := fun fr ↦ C * (Real.exp (-(b * fr ^ 2)) * fr ^ (4 * m + 1))
  have h4m : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div ?_ continuousOn_id
      fun x hx ↦ (mem_Ioi.mp hx).ne')
    exact ((Real.continuous_besselJ_natCast (2 * m + 1)).comp
      (by fun_prop : Continuous fun fr : ℝ ↦ 2 * Real.pi * fr * R)).pow 2 |>.continuousOn
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_exp_neg_sq_mul_odd_pow hb (2 * m)
    rw [h4m] at h1
    exact h1.const_mul C
  have hf_le_dom : ∀ fr ∈ Ioi (0 : ℝ), f fr ≤ dom fr := by
    intro fr hfr
    have hfr_pos : 0 < fr := mem_Ioi.mp hfr
    have harg_nonneg : 0 ≤ 2 * Real.pi * fr * R := by positivity
    have hbes := besselJ_natCast_sq_le_pow_div_factorial (2 * m + 1) harg_nonneg
    have hhalf : (2 * Real.pi * fr * R) / 2 = Real.pi * R * fr := by ring
    rw [hhalf] at hbes
    have hdiv : Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr ≤
        C * fr ^ (4 * m + 1) := by
      calc Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr
          ≤ ((Real.pi * R * fr) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) ^ 2 / fr :=
            div_le_div_of_nonneg_right hbes hfr_pos.le
        _ = C * fr ^ (4 * m + 1) := by
            dsimp [C]
            have hnum : ((Real.pi * R * fr) ^ (2 * m + 1)) ^ 2 =
                (Real.pi * R) ^ (4 * m + 2) * (fr ^ (4 * m + 1) * fr) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ,
                show (2 * m + 1) * 2 = 4 * m + 2 by omega]
            rw [div_pow, hnum]
            field_simp [hfr_pos.ne']
    have hexp_eq : -(fr ^ 2 / (2 * σf ^ 2)) = -(b * fr ^ 2) := by dsimp [b]; ring
    dsimp [f, dom]
    rw [hexp_eq]
    calc Real.exp (-(b * fr ^ 2)) *
            (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / fr)
        ≤ Real.exp (-(b * fr ^ 2)) * (C * fr ^ (4 * m + 1)) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)
      _ = C * (Real.exp (-(b * fr ^ 2)) * fr ^ (4 * m + 1)) := by ring
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    refine hdom_int.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with fr hfr
    have hf_nonneg : 0 ≤ f fr :=
      mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (mem_Ioi.mp hfr).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    exact hf_le_dom fr hfr
  have hint_le : (∫ fr in Ioi (0 : ℝ), f fr) ≤ ∫ fr in Ioi (0 : ℝ), dom fr :=
    setIntegral_mono_on hf_int hdom_int measurableSet_Ioi hf_le_dom
  have hdom_eval : (∫ fr in Ioi (0 : ℝ), dom fr) =
      C * (((2 * m).factorial : ℝ) / (2 * b ^ (2 * m + 1))) := by
    dsimp [dom]
    have heval := integral_Ioi_exp_neg_sq_mul_odd_pow hb (2 * m)
    rw [h4m] at heval
    rw [MeasureTheory.integral_const_mul, heval]
  have hpref_nonneg : 0 ≤ 2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg Real.two_pi_pos.le (by positivity)) hP₀) (sq_nonneg R)
  calc (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) * ∫ fr in Ioi (0 : ℝ), f fr
      ≤ (2 * Real.pi * (2 * (m : ℝ) + 1) * P₀ / R ^ 2) * ∫ fr in Ioi (0 : ℝ), dom fr :=
        mul_le_mul_of_nonneg_left hint_le hpref_nonneg
    _ = (2 * Real.pi ^ 3 * P₀ * σf ^ 2 / (2 * (m : ℝ) + 1)) *
          ((2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
        rw [hdom_eval]
        dsimp [C, b]
        have hfac : ((2 * m + 1).factorial : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [hfac]
        have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have hmfac : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow_piR : (Real.pi * R) ^ (4 * m + 2) =
            Real.pi ^ 2 * R ^ 2 * (Real.pi ^ 2 * R ^ 2) ^ (2 * m) := by
          rw [mul_pow, show 4 * m + 2 = 2 + 2 * (2 * m) by omega,
            pow_add, pow_add, pow_mul, pow_mul, mul_pow]
          ring
        have hpow_b : (1 / (2 * σf ^ 2)) ^ (2 * m + 1) =
            (1 / (2 * σf ^ 2)) * (1 / (2 * σf ^ 2)) ^ (2 * m) := by
          rw [pow_succ']
        rw [hpow_piR, hpow_b, one_div_pow]
        have h2s : (2 * σf ^ 2) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by positivity)
        have h2s1 : 2 * σf ^ 2 ≠ 0 := by positivity
        have hcomb : (Real.pi ^ 2 * R ^ 2) ^ (2 * m) * (2 * σf ^ 2) ^ (2 * m) =
            (2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) := by
          rw [← mul_pow]
          congr 1
          ring
        field_simp [hR.ne', hm1, hmfac, h2s, h2s1]
        linear_combination (Real.pi ^ 2 * P₀) * hcomb

/-- **Super-exponential cutoff decay of Gaussian PSD radial Zernike weights**
(`RDF_17_T.tex:845–874`): applying Stirling's lower bound to `(2m)!` shows that for all
$P_0 \ge 0$, $\sigma_f > 0$, $R > 0$, and $m \ge 1$,
$$\omega_{2m, 0} \le \frac{2\pi^3 P_0 \sigma_f^2}{2m + 1}
  \left(\frac{e \pi^2 \sigma_f^2 R^2}{m}\right)^{2m},$$
establishing super-exponential $(C / m)^{2m}$ decay once $m > e \pi^2 \sigma_f^2 R^2$. -/
theorem radialZernikeSpectralWeight_gaussian_le_superExp {P₀ σf R : ℝ}
    (hP₀ : 0 ≤ P₀) (hσf : 0 < σf) (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) :
    radialZernikeSpectralWeight (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2)))) R m ≤
      (2 * Real.pi ^ 3 * P₀ * σf ^ 2 / (2 * (m : ℝ) + 1)) *
        (Real.exp 1 * Real.pi ^ 2 * σf ^ 2 * R ^ 2 / (m : ℝ)) ^ (2 * m) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstirling := Stirling.le_factorial_stirling (2 * m)
  have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * Real.pi * (2 * m : ℕ)) := by
    rw [Real.one_le_sqrt]
    have hm1 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hpow_le_fac : ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) ≤ ((2 * m).factorial : ℝ) := by
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    calc ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)
        = 1 * (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) := by rw [one_mul, hcast]
      _ ≤ Real.sqrt (2 * Real.pi * (2 * m : ℕ)) *
            (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hsqrt_ge_one (by positivity)
      _ ≤ ((2 * m).factorial : ℝ) := hstirling
  have hpos_pow : 0 < ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by positivity
  have hratio_le :
      (2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
        (Real.exp 1 * Real.pi ^ 2 * σf ^ 2 * R ^ 2 / (m : ℝ)) ^ (2 * m) := by
    calc (2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) / ((2 * m).factorial : ℝ)
        ≤ (2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) ^ (2 * m) /
            (((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_pow hpow_le_fac
      _ = ((2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2) / ((2 * (m : ℝ)) / Real.exp 1)) ^ (2 * m) := by
          rw [← div_pow]
      _ = (Real.exp 1 * Real.pi ^ 2 * σf ^ 2 * R ^ 2 / (m : ℝ)) ^ (2 * m) := by
          congr 1
          have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp [hm_pos.ne', he]
  refine (radialZernikeSpectralWeight_gaussian_le_factorial hP₀ hσf hR m).trans ?_
  exact mul_le_mul_of_nonneg_left hratio_le (by positivity)

/-- **Correlation-length form of the Gaussian Zernike cutoff bound**
(`RDF_17_T.tex:857–875, 1140–1141`): expressed via $\sigma_f = \mathrm{freqStdOfCorrLen}(l_c) =
1 / (2\pi l_c)$, for $P_0 \ge 0$, $l_c > 0$, $R > 0$, and $m \ge 1$,
$$\omega_{2m, 0} \le \frac{\pi P_0}{2 (2m + 1) l_c^2}
  \left(\frac{e R^2}{4 m l_c^2}\right)^{2m},$$
which decays super-exponentially once the radial order $2m$ exceeds $(e / 2) (R / l_c)^2$. -/
theorem radialZernikeSpectralWeight_gaussian_le_corrLen_cutoff {P₀ lc R : ℝ}
    (hP₀ : 0 ≤ P₀) (hlc : 0 < lc) (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) :
    radialZernikeSpectralWeight
        (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * freqStdOfCorrLen lc ^ 2)))) R m ≤
      (Real.pi * P₀ / (2 * (2 * (m : ℝ) + 1) * lc ^ 2)) *
        (Real.exp 1 * R ^ 2 / (4 * (m : ℝ) * lc ^ 2)) ^ (2 * m) := by
  have hσf : 0 < freqStdOfCorrLen lc := by
    rw [freqStdOfCorrLen_def]
    positivity
  refine (radialZernikeSpectralWeight_gaussian_le_superExp hP₀ hσf hR hm).trans_eq ?_
  rw [freqStdOfCorrLen_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hpref : 2 * Real.pi ^ 3 * P₀ * (1 / (2 * Real.pi * lc)) ^ 2 / (2 * (m : ℝ) + 1) =
      Real.pi * P₀ / (2 * (2 * (m : ℝ) + 1) * lc ^ 2) := by
    field_simp [hpi, hlc.ne', hm1_ne]
  have hbase : Real.exp 1 * Real.pi ^ 2 * (1 / (2 * Real.pi * lc)) ^ 2 * R ^ 2 / (m : ℝ) =
      Real.exp 1 * R ^ 2 / (4 * (m : ℝ) * lc ^ 2) := by
    field_simp [hpi, hlc.ne', hm_ne]
    ring
  rw [hpref, hbase]

/-- **Vanishing of high-order Gaussian radial Zernike weights**:
$\lim_{m \to \infty} \omega_{2m, 0} = 0$ for every $P_0 \ge 0$, $\sigma_f > 0$, and $R > 0$. -/
theorem tendsto_radialZernikeSpectralWeight_gaussian_atTop {P₀ σf R : ℝ}
    (hP₀ : 0 ≤ P₀) (hσf : 0 < σf) (hR : 0 < R) :
    Tendsto
      (fun m : ℕ ↦ radialZernikeSpectralWeight
        (fun fr ↦ P₀ * Real.exp (-(fr ^ 2 / (2 * σf ^ 2)))) R m)
      atTop (𝓝 0) := by
  let A : ℝ := 2 * Real.pi ^ 2 * σf ^ 2 * R ^ 2
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ A ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop A
  have heven_tendsto : Tendsto (fun m : ℕ ↦ A ^ (2 * m) / ((2 * m).factorial : ℝ)) atTop (𝓝 0) :=
    hpow_tendsto.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hbound_tendsto : Tendsto
      (fun m : ℕ ↦ (2 * Real.pi ^ 3 * P₀ * σf ^ 2) *
        (A ^ (2 * m) / ((2 * m).factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using heven_tendsto.const_mul (2 * Real.pi ^ 3 * P₀ * σf ^ 2)
  refine squeeze_zero
    (fun m ↦ radialZernikeSpectralWeight_gaussian_nonneg hP₀ hR.ne' m)
    (fun m ↦ ?_) hbound_tendsto
  refine (radialZernikeSpectralWeight_gaussian_le_factorial hP₀ hσf hR m).trans ?_
  have hdiv_le : 2 * Real.pi ^ 3 * P₀ * σf ^ 2 / (2 * (m : ℝ) + 1) ≤
      2 * Real.pi ^ 3 * P₀ * σf ^ 2 :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)

/-- Concrete optical mirror cutoff benchmark (`RDF_17_T.tex:1153–1157`): for a mirror of radius
$R = 0.2\,\mathrm{m}$ and correlation length $l_c = 1\,\mathrm{mm} = 10^{-3}\,\mathrm{m}$, the
characteristic dimensionless spatial-frequency cutoff parameter is
$2\pi R / l_c = 400\pi$, and $\sigma_f R = 100 / \pi$ (`2π R σ_f = 200`). -/
theorem gaussian_cutoff_parameter_mirror_benchmark :
    2 * Real.pi * (0.2 : ℝ) / 1e-3 = 400 * Real.pi ∧
      (0.2 : ℝ) * (2 * Real.pi * freqStdOfCorrLen 1e-3) = 200 := by
  rw [freqStdOfCorrLen_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · ring
  · field_simp [hpi]
    norm_num

/-- Normalized cutoff benchmark (`RDF_17_T.tex:1255–1257`): when $R / l_c = 10 / \pi$ (so that
$2\pi R / l_c = 20$), the dimensionless cutoff base in
`radialZernikeSpectralWeight_gaussian_le_corrLen_cutoff` at $N = 50$ ($m = 25$) satisfies
$\frac{e R^2}{4 m l_c^2} = \frac{e}{\pi^2} < \frac{1}{3} < 1$, confirming rapid decay. -/
theorem gaussian_cutoff_parameter_normalized_benchmark :
    let R : ℝ := 10 / Real.pi
    let lc : ℝ := 1
    2 * Real.pi * R / lc = 20 ∧
      Real.exp 1 * R ^ 2 / (4 * (25 : ℝ) * lc ^ 2) < 1 / 3 := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp [hpi]
    ring
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hden_pos : 0 < 4 * (25 : ℝ) * (1 : ℝ) ^ 2 := by norm_num
    have hR2 : (10 / Real.pi) ^ 2 < (100 : ℝ) / 9 := by
      rw [div_pow]
      have h9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_lt_iff₀ hden_pos]
    nlinarith

end GaussianPSD

/-! ### 3. Power-Law PSD High-Frequency Truncation Error -/

section PowerLawTruncation

/-- **High-frequency truncation error scaling for power-law PSDs** (`RDF_17_T.tex:1234–1237`):
for a radial power-law spectrum $\mathrm{PSD}(f_r) = C f_r^{-p}$ with $C \ge 0$, spectral slope
$p > 2$, and cutoff frequency $f_{\max} > 0$,
$$\epsilon_{\mathrm{trunc}}
  = \sqrt{2\pi \int_{f_{\max}}^\infty C f_r^{-p} f_r\,\mathrm{d}f_r}
  = \sqrt{\frac{2\pi C}{p - 2}}\,f_{\max}^{1 - p / 2}.$$ -/
theorem truncationError_powerLaw {C p fmax : ℝ}
    (hC : 0 ≤ C) (hp : 2 < p) (hfmax : 0 < fmax) :
    truncationError (fun fr ↦ C * fr ^ (-p)) fmax =
      Real.sqrt (2 * Real.pi * C / (p - 2)) * fmax ^ (1 - p / 2) := by
  rw [truncationError_def]
  have heq : EqOn (fun fr : ℝ ↦ C * fr ^ (-p) * fr)
      (fun fr : ℝ ↦ C * fr ^ (1 - p)) (Ioi fmax) := by
    intro fr hfr
    dsimp only
    have hfr_pos : 0 < fr := hfmax.trans (mem_Ioi.mp hfr)
    rw [mul_assoc, ← Real.rpow_add_one hfr_pos.ne']
    congr 2
    ring
  have hexp_lt : 1 - p < -1 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt hexp_lt hfmax]
  have h1p : (1 - p) + 1 = -(p - 2) := by ring
  rw [h1p]
  have hp2_pos : 0 < p - 2 := by linarith
  have hinside : 2 * Real.pi * (C * (-fmax ^ (-(p - 2)) / -(p - 2))) =
      (2 * Real.pi * C / (p - 2)) * (fmax ^ (1 - p / 2)) ^ 2 := by
    have hrpow_sq : (fmax ^ (1 - p / 2)) ^ 2 = fmax ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hfmax.le]
      congr 1
      push_cast
      ring
    rw [hrpow_sq]
    field_simp [hp2_pos.ne']
  rw [hinside, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.rpow_nonneg hfmax.le _)]

end PowerLawTruncation

end Papers.arxiv_2505_01019
