module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17958.Defs
public import Papers.arxiv_2508_17958.ResidueIntegral
public import Papers.arxiv_2508_17958.SphericalFourier
public import Papers.arxiv_2508_17958.WhiteNoise

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Spatial Correlation of the Laplacian Stochastic Backscatter Differentials

Final derivation of the screened-Laplacian Green's function convergence and the exact exponential
spatial correlation for *Stochastic Backscatter Model for Unstructured Solvers*
(`arXiv:2508.17958v1`), formalized under standard Lean axioms.

## Main declarations

- `tendsto_ball_integral_screenedGreen_invFourier`: convergence of the truncated 3D inverse
  Fourier integral over `Metric.ball 0 R` to `screenedGreen b x` for `x ≠ 0`.
- `integrable_screenedGreen_mul_shift`, `integral_screenedGreen_mul_translate`,
  `integral_screenedGreen_mul_eq_selfConvolution`, `fourierPhys_screenedGreen_selfConvolution`:
  translation invariance, self-convolution reduction, and 3D Fourier transform `(1 + b² ‖κ‖²)⁻²`
  of the Green's function self-convolution.
- `integral_Ioi_mul_sin_div_one_add_sq_sq`, `invFourier_sq_eq_exp_div`,
  `integral_screenedGreen_mul_eq_exp`: closed-form evaluation of the half-line squared sine
  integral, the global 3D inverse Fourier integral, and the overlap integral
  `∫ G(x - x') G(y - x') dx' = exp (-‖x - y‖ / b) / (8 π b³)` via continuous truncation and
  Fourier inversion.
- `smoothedDifferentialSpatial_covariance`, `smoothedDifferential_covariance`: main stochastic
  backscatter spatial and space-time correlation theorems.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Section 2, Eq. (8) (`eq:green`, line 73) & Eqs. (24)–(25) (lines 157, 162):
  `tendsto_ball_integral_screenedGreen_invFourier`.
- Section 3, Eqs. (28)–(29) (lines 184–192): `integrable_screenedGreen_mul_shift`,
  `integral_screenedGreen_mul_translate`, `integral_screenedGreen_mul_eq_selfConvolution`.
- Section 3, Eq. (30) (line 197): `fourierPhys_screenedGreen_selfConvolution`.
- Section 3, Eqs. (31)–(32) (lines 201, 205): `integral_Ioi_mul_sin_div_one_add_sq_sq`,
  `invFourier_sq_eq_exp_div`, `integral_screenedGreen_mul_eq_exp`.
- Section 3, Eq. (33) (line 209): `smoothedDifferentialSpatial_covariance`,
  `smoothedDifferential_covariance`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped Convolution FourierTransform RealInnerProductSpace

/-! ### 1. Convergence of the Green's Function Inverse Fourier Integral -/

section GreenConvergence

/-- For `b > 0` and `x ≠ 0`, the truncated 3D inverse Fourier integral of `(1 + b² ‖κ‖²)⁻¹`
over `Metric.ball 0 R` converges to `screenedGreen b x` as `R → ∞`. -/
theorem tendsto_ball_integral_screenedGreen_invFourier {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 (screenedGreen b x : ℂ)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hα : 0 < ‖x‖ / b := div_pos hx0 hb
  have hsin := tendsto_integral_mul_sin_div_one_add_sq hα
  have hbR : Tendsto (fun R : ℝ ↦ b * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).2 tendsto_id
  have hscale := (hsin.comp hbR).const_mul (2 * Real.pi ^ 2 * b ^ 2 * ‖x‖)⁻¹
  have hval : (2 * Real.pi ^ 2 * b ^ 2 * ‖x‖)⁻¹ * (Real.pi / 2 * Real.exp (-(‖x‖ / b))) =
      screenedGreen b x := by
    rw [screenedGreen_of_ne_zero b hx, neg_div]
    field_simp [hb.ne', Real.pi_ne_zero, hx0.ne']
    ring
  have hlim_C :
      Tendsto
        (fun R : ℝ ↦
          (((2 * Real.pi ^ 2 * b ^ 2 * ‖x‖)⁻¹ *
            ∫ u in (0 : ℝ)..(b * R), u * Real.sin ((‖x‖ / b) * u) / (1 + u ^ 2) : ℝ) : ℂ))
        atTop (𝓝 (screenedGreen b x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hval ▸ hscale)
  refine hlim_C.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (invFourier_ball_screenedGreen_eq_radial_sine hb hx hR).symm

end GreenConvergence

/-! ### 2. Translation Invariance and Self-Convolution Fourier Transform -/

section SelfConvolution

/-- For `b > 0` and any `x, y ∈ ℝ³`, the shifted product `x' ↦ G(x - x') * G(y - x')` is
integrable over `ℝ³`. -/
theorem integrable_screenedGreen_mul_shift {b : ℝ} (hb : 0 < b)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin 3) ↦
      screenedGreen b (x - x') * screenedGreen b (y - x')) volume := by
  have hshift : ∀ z : EuclideanSpace ℝ (Fin 3),
      MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b (z - x')) 2 volume := by
    intro z
    have heq : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b (z - x')) =
        fun x' ↦ screenedGreen b (x' - z) := by
      ext x'
      rw [← screenedGreen_neg, neg_sub]
    rw [heq]
    exact (memLp_two_screenedGreen hb).comp_measurePreserving
      (measurePreserving_sub_right volume z)
  exact memLp_one_iff_integrable.mp ((hshift x).fun_mul (hshift y))

/-- Translation invariance of the spatial overlap integral `∫ G(x - x') G(y - x') dx'`. -/
theorem integral_screenedGreen_mul_translate {b : ℝ} (hb : 0 < b)
    (x y a : EuclideanSpace ℝ (Fin 3)) :
    ∫ x' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b ((x + a) - x') * screenedGreen b ((y + a) - x') =
      ∫ x' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b (x - x') * screenedGreen b (y - x') := by
  let f₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x' ↦ screenedGreen b ((x + a) - x') * screenedGreen b ((y + a) - x')
  let f₂ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x' ↦ screenedGreen b (x - x') * screenedGreen b (y - x')
  have h1_int : Integrable f₁ volume := integrable_screenedGreen_mul_shift hb (x + a) (y + a)
  have h2_int : Integrable f₂ volume := integrable_screenedGreen_mul_shift hb x y
  have h1_nn : 0 ≤ᵐ[volume] f₁ := Filter.Eventually.of_forall fun x' ↦
    mul_nonneg (screenedGreen_nonneg b _) (screenedGreen_nonneg b _)
  have h2_nn : 0 ≤ᵐ[volume] f₂ := Filter.Eventually.of_forall fun x' ↦
    mul_nonneg (screenedGreen_nonneg b _) (screenedGreen_nonneg b _)
  have hI1_nn : 0 ≤ ∫ x', f₁ x' :=
    integral_nonneg fun x' ↦ mul_nonneg (screenedGreen_nonneg b _) (screenedGreen_nonneg b _)
  have hI2_nn : 0 ≤ ∫ x', f₂ x' :=
    integral_nonneg fun x' ↦ mul_nonneg (screenedGreen_nonneg b _) (screenedGreen_nonneg b _)
  have hl : ENNReal.ofReal (∫ x', f₁ x') = ENNReal.ofReal (∫ x', f₂ x') := by
    rw [ofReal_integral_eq_lintegral_ofReal h1_int h1_nn,
      ofReal_integral_eq_lintegral_ofReal h2_int h2_nn]
    have hshift : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (f₁ x')) =
        fun x' ↦ ENNReal.ofReal (f₂ (x' - a)) := by
      ext x'
      dsimp only [f₁, f₂]
      have hx : (x + a) - x' = x - (x' - a) := by abel
      have hy : (y + a) - x' = y - (x' - a) := by abel
      rw [hx, hy]
    rw [hshift, lintegral_sub_right_eq_self (fun x' ↦ ENNReal.ofReal (f₂ x')) a]
  change ∫ x', f₁ x' = ∫ x', f₂ x'
  rw [← ENNReal.toReal_ofReal hI1_nn, ← ENNReal.toReal_ofReal hI2_nn, hl]

/-- Reduction of the spatial overlap integral `∫ G(x - x') G(y - x') dx'` to the self-convolution
of `screenedGreen b` evaluated at `x - y`. -/
theorem integral_screenedGreen_mul_eq_selfConvolution {b : ℝ} (hb : 0 < b)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b (x - x') * screenedGreen b (y - x') =
      ∫ r' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b ((x - y) - r') * screenedGreen b r' := by
  have htrans := (integral_screenedGreen_mul_translate hb x y (-y)).symm
  refine htrans.trans (integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_))
  dsimp only
  rw [add_neg_cancel, zero_sub, screenedGreen_neg, ← sub_eq_add_neg x y]

/-- The 3D Fourier transform of the self-convolution of `screenedGreen b` equals
`(1 + b² ‖κ‖²)⁻²`. -/
theorem fourierPhys_screenedGreen_selfConvolution {b : ℝ} (hb : 0 < b)
    (κ : EuclideanSpace ℝ (Fin 3)) :
    ∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, r⟫_ℝ : ℂ)) *
          ((∫ r' : EuclideanSpace ℝ (Fin 3),
            screenedGreen b (r - r') * screenedGreen b r' : ℝ) : ℂ) =
      (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
  let Gc : EuclideanSpace ℝ (Fin 3) → ℂ := fun z ↦ (screenedGreen b z : ℂ)
  have hGc_int : Integrable Gc volume := (integrable_screenedGreen hb).ofReal
  have hconv_eq : ∀ r : EuclideanSpace ℝ (Fin 3),
      ((∫ r' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b (r - r') * screenedGreen b r' : ℝ) : ℂ) =
        (Gc ⋆[ContinuousLinearMap.mul ℂ ℂ] Gc) r := by
    intro r
    rw [convolution_mul_swap, ← integral_complex_ofReal]
    simp [Gc]
  let ξ : EuclideanSpace ℝ (Fin 3) := (2 * Real.pi)⁻¹ • κ
  have hexp_eq : ∀ r : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-Complex.I * (⟪κ, r⟫_ℝ : ℂ)) = (Real.fourierChar (-⟪r, ξ⟫_ℝ) : ℂ) := by
    intro r
    rw [Real.fourierChar_apply]
    congr 1
    dsimp only [ξ]
    rw [inner_smul_right, real_inner_comm r κ]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hlhs :
      (∫ r : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, r⟫_ℝ : ℂ)) *
          ((∫ r' : EuclideanSpace ℝ (Fin 3),
            screenedGreen b (r - r') * screenedGreen b r' : ℝ) : ℂ)) =
      𝓕 (Gc ⋆[ContinuousLinearMap.mul ℂ ℂ] Gc) ξ := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [hconv_eq r, hexp_eq r, Circle.smul_def, smul_eq_mul]
  have hFG : 𝓕 Gc ξ = (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Real.fourier_eq]
    have hre : (∫ x : EuclideanSpace ℝ (Fin 3), Real.fourierChar (-⟪x, ξ⟫_ℝ) • Gc x) =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (screenedGreen b x : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, ← hexp_eq x]
    rw [hre, fourierPhys_screenedGreen hb κ]
  rw [hlhs, Real.fourier_mul_convolution_eq hGc_int hGc_int ξ, hFG, ← Complex.ofReal_mul,
    ← pow_two]

end SelfConvolution

/-! ### 3. Closed-Form Inverse Fourier Integral and Self-Convolution -/

section InverseFourierSq

/-- Half-line squared sine integral `∫_0^∞ u sin(α u) / (1 + u²)² du = (π α / 4) e^{-α}` for
`α > 0`. -/
theorem integral_Ioi_mul_sin_div_one_add_sq_sq {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.sin (α * u) / (1 + u ^ 2) ^ 2 =
      Real.pi * α / 4 * Real.exp (-α) := by
  let f : ℝ → ℝ := fun u ↦ u * Real.sin (α * u) / (1 + u ^ 2) ^ 2
  have hf_cont : Continuous f :=
    ((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div
      (by fun_prop) fun u ↦ ne_of_gt (by positivity : 0 < (1 + u ^ 2) ^ 2))
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_inv_one_add_sq.integrableOn.mono' hf_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2)]
    have hu_le : |u * Real.sin (α * u)| ≤ 1 + u ^ 2 := by
      rw [abs_mul, abs_of_pos hu]
      calc u * |Real.sin (α * u)|
          ≤ u * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hu.le
        _ = u := mul_one u
        _ ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    calc |u * Real.sin (α * u)| / (1 + u ^ 2) ^ 2
        ≤ (1 + u ^ 2) / (1 + u ^ 2) ^ 2 := by gcongr
      _ = (1 + u ^ 2)⁻¹ := by
          rw [pow_two (1 + u ^ 2), div_mul_cancel_left₀ (by positivity)]
  have htend_lhs : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, f u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), f u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id
  have hibp : ∀ R : ℝ,
      ∫ u in (0 : ℝ)..R, f u =
        -Real.sin (α * R) / (2 * (1 + R ^ 2)) +
          (α / 2) * ∫ u in (0 : ℝ)..R, Real.cos (α * u) / (1 + u ^ 2) := by
    intro R
    let U : ℝ → ℝ := fun u ↦ Real.sin (α * u)
    let U' : ℝ → ℝ := fun u ↦ α * Real.cos (α * u)
    let V : ℝ → ℝ := fun u ↦ -(2 * (1 + u ^ 2))⁻¹
    let V' : ℝ → ℝ := fun u ↦ u / (1 + u ^ 2) ^ 2
    have hU : ∀ u ∈ Set.uIcc 0 R, HasDerivAt U (U' u) u := fun u _ ↦
      (((hasDerivAt_id' u).const_mul α).sin).congr_deriv (by dsimp only [U']; ring)
    have hV : ∀ u ∈ Set.uIcc 0 R, HasDerivAt V (V' u) u := fun u _ ↦ by
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x ^ 2)) (4 * u) u :=
        (((hasDerivAt_pow 2 u).const_add 1).const_mul 2).congr_deriv (by ring)
      refine ((hden.inv (by positivity : 2 * (1 + u ^ 2) ≠ 0)).neg).congr_deriv ?_
      dsimp only [V']
      field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]
      ring
    have hU'_int : IntervalIntegrable U' volume 0 R :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 R
    have hV'_int : IntervalIntegrable V' volume 0 R :=
      ((by fun_prop (disch := intro u; positivity) : Continuous V')).intervalIntegrable 0 R
    have heq : (∫ u in (0 : ℝ)..R, f u) = ∫ u in (0 : ℝ)..R, U u * V' u :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp only [f, U, V']; ring
    have hrem : (∫ u in (0 : ℝ)..R, U' u * V u) =
        -(α / 2) * ∫ u in (0 : ℝ)..R, Real.cos (α * u) / (1 + u ^ 2) := by
      have hfn : (fun u : ℝ ↦ U' u * V u) =
          fun u ↦ -(α / 2) * (Real.cos (α * u) / (1 + u ^ 2)) := by
        ext u
        dsimp only [U', V]
        field_simp
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int, hrem]
    dsimp only [U, V]
    simp only [mul_zero, Real.sin_zero, zero_mul, sub_zero]
    ring
  have hterm1 : Tendsto (fun R : ℝ ↦ -Real.sin (α * R) / (2 * (1 + R ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (1 + R ^ 2))]
    have hden : 2 * R ≤ 2 * (1 + R ^ 2) := by nlinarith
    calc |Real.sin (α * R)| / (2 * (1 + R ^ 2))
        ≤ 1 / (2 * (1 + R ^ 2)) := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ 1 / (2 * R) := by gcongr
      _ = 2⁻¹ * R⁻¹ := by ring
  have hcos_int : IntegrableOn (fun u : ℝ ↦ Real.cos (α * u) / (1 + u ^ 2))
      (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_inv_one_add_sq.integrableOn.mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div
        (by fun_prop) fun u ↦ ne_of_gt (by positivity : 0 < 1 + u ^ 2)
        ).aestronglyMeasurable.restrict ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    calc |Real.cos (α * u)| / (1 + u ^ 2) ≤ 1 / (1 + u ^ 2) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = (1 + u ^ 2)⁻¹ := one_div _
  have hterm2 : Tendsto (fun R : ℝ ↦ (α / 2) * ∫ u in (0 : ℝ)..R, Real.cos (α * u) / (1 + u ^ 2))
      atTop (𝓝 (Real.pi * α / 4 * Real.exp (-α))) := by
    have hbase := (intervalIntegral_tendsto_integral_Ioi 0 hcos_int tendsto_id).const_mul (α / 2)
    rw [integral_Ioi_cos_div_one_add_sq hα] at hbase
    simpa [show (α / 2) * (Real.pi / 2 * Real.exp (-α)) = Real.pi * α / 4 * Real.exp (-α) by
      ring] using hbase
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  exact tendsto_nhds_unique htend_lhs (hsum.congr fun R ↦ (hibp R).symm)

/-- Closed-form evaluation of the 3D inverse Fourier integral of `(1 + b² ‖κ‖²)⁻²` for every
`r ∈ ℝ³`. -/
theorem invFourier_sq_eq_exp_div {b : ℝ} (hb : 0 < b) (r : EuclideanSpace ℝ (Fin 3)) :
    ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ κ : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ) =
      ((Real.exp (-‖r‖ / b) / (8 * Real.pi * b ^ 3) : ℝ) : ℂ) := by
  by_cases hr : r = 0
  · subst hr
    rw [invFourier_sq_zero hb]
    simp [one_div]
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    rw [invFourier_sq_eq_radial_sine hb hr,
      integral_Ioi_mul_sin_div_one_add_sq_sq (div_pos hr_pos hb)]
    congr 1
    rw [neg_div]
    field_simp [hb.ne', Real.pi_ne_zero, hr_pos.ne']
    ring

private def truncGreen (b : ℝ) (M : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if z = 0 then (M : ℝ) else min (screenedGreen b z) (M : ℝ)

private lemma continuous_truncGreen {b : ℝ} (hb : 0 < b) (M : ℕ) :
    Continuous (truncGreen b M) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    let c : ℝ := 4 * Real.pi * b ^ 2
    have hc : 0 < c := by positivity
    let δ : ℝ := min b (Real.exp (-1) / (c * ((M : ℝ) + 1)))
    have hδ : 0 < δ := lt_min hb (by positivity)
    have hloc : truncGreen b M =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun _ ↦ (M : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hδ] with z hz
      by_cases hz0 : z = 0
      · simp [truncGreen, hz0]
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_lt : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hlt_b : ‖z‖ < b := hz_lt.trans_le (min_le_left _ _)
        have hlt_exp : ‖z‖ < Real.exp (-1) / (c * ((M : ℝ) + 1)) :=
          hz_lt.trans_le (min_le_right _ _)
        have hexp_gt : Real.exp (-1) < Real.exp (-‖z‖ / b) := by
          apply Real.exp_lt_exp.mpr
          rw [neg_div, neg_lt_neg_iff]
          exact (div_lt_one hb).mpr hlt_b
        have hmul : c * ‖z‖ * ((M : ℝ) + 1) < Real.exp (-‖z‖ / b) := by
          have h1 := (lt_div_iff₀ (by positivity : 0 < c * ((M : ℝ) + 1))).mp hlt_exp
          have h2 : c * ‖z‖ * ((M : ℝ) + 1) = ‖z‖ * (c * ((M : ℝ) + 1)) := by ring
          linarith
        have hG_gt : (M : ℝ) ≤ screenedGreen b z := by
          rw [screenedGreen_of_ne_zero b hz0]
          have h1 : (M : ℝ) + 1 < Real.exp (-‖z‖ / b) / (c * ‖z‖) :=
            (lt_div_iff₀ (mul_pos hc hnz)).mpr (by linarith)
          dsimp only [c] at h1
          linarith
        dsimp only [truncGreen]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hz0 h).elim), min_eq_right hG_gt]
    exact continuousAt_const.congr hloc.symm
  · have hcont_away : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
        min (Real.exp (-‖z‖ / b) / (4 * Real.pi * b ^ 2 * ‖z‖)) (M : ℝ)) z₀ := by
      have hnz₀ : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
      refine continuous_min.continuousAt.comp (ContinuousAt.prodMk ?_ continuousAt_const)
      refine ContinuousAt.div
        (Real.continuous_exp.comp (continuous_norm.neg.div_const b)).continuousAt ?_ ?_
      · exact (continuous_const.mul continuous_norm).continuousAt
      · exact mul_ne_zero (by positivity) hnz₀
    refine hcont_away.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z (hz : z ≠ 0)
    dsimp only [truncGreen]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), screenedGreen_of_ne_zero b hz]

private lemma norm_truncGreen_le (b : ℝ) (M : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖truncGreen b M z‖ ≤ (M : ℝ) := by
  by_cases hz : z = 0
  · subst hz
    simp [truncGreen]
  · have hnonneg : 0 ≤ truncGreen b M z := by
      dsimp only [truncGreen]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
      exact le_min (screenedGreen_nonneg b z) (Nat.cast_nonneg M)
    have hle : truncGreen b M z ≤ (M : ℝ) := by
      dsimp only [truncGreen]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
      exact min_le_right _ _
    rw [Real.norm_of_nonneg hnonneg]
    exact hle

private lemma continuous_screenedGreen_selfConvolution {b : ℝ} (hb : 0 < b) :
    Continuous (screenedGreen b ⋆[ContinuousLinearMap.mul ℝ ℝ] screenedGreen b) := by
  let G := screenedGreen b
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hcont_conv : ∀ M : ℕ, Continuous (truncGreen b M ⋆[L] G) := fun M ↦
    BddAbove.continuous_convolution_left_of_integrable L
      ⟨(M : ℝ), Set.forall_mem_range.mpr (norm_truncGreen_le b M)⟩
      (continuous_truncGreen hb M) (integrable_screenedGreen hb)
  have hbound : ∀ M : ℕ, ∀ r : EuclideanSpace ℝ (Fin 3),
      dist ((truncGreen b M ⋆[L] G) r) ((G ⋆[L] G) r) ≤
        √(∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2) *
          √(∫ t : EuclideanSpace ℝ (Fin 3), G t ^ 2) := by
    intro M r
    have hint1 : Integrable (fun t : EuclideanSpace ℝ (Fin 3) ↦ G (r - t) * G t) volume := by
      refine (integrable_screenedGreen_mul_shift hb r 0).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [G]
    have hint2 : Integrable (fun t : EuclideanSpace ℝ (Fin 3) ↦
        truncGreen b M (r - t) * G t) volume := by
      have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin 3) ↦
          truncGreen b M (r - t) * G t) volume :=
        ((continuous_truncGreen hb M).comp (continuous_const.sub continuous_id)
          ).aestronglyMeasurable.mul (measurable_screenedGreen b).aestronglyMeasurable
      refine ((integrable_screenedGreen hb).const_mul (M : ℝ)).mono' hmeas
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (screenedGreen_nonneg b t)]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm ▸ norm_truncGreen_le b M (r - t))
        (screenedGreen_nonneg b t)
    have hdiff_eq : (G ⋆[L] G) r - (truncGreen b M ⋆[L] G) r =
        ∫ t : EuclideanSpace ℝ (Fin 3), (G (r - t) - truncGreen b M (r - t)) * G t := by
      rw [convolution_mul_swap, convolution_mul_swap, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    have hmemLp_diff_base : MemLp (fun z : EuclideanSpace ℝ (Fin 3) ↦ |G z - truncGreen b M z|)
        (ENNReal.ofReal 2) volume := by
      have hnorm2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hm_abs : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ |G z - truncGreen b M z|) :=
        continuous_abs.measurable.comp
          ((measurable_screenedGreen b).sub (continuous_truncGreen hb M).measurable)
      rw [hnorm2, memLp_two_iff_integrable_sq hm_abs.aestronglyMeasurable]
      refine (integrable_sq_screenedGreen hb).mono'
        (hm_abs.pow_const 2).aestronglyMeasurable ?_
      have hnull : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [hnull] with z (hz : z ≠ 0)
      have hGM : truncGreen b M z = min (G z) (M : ℝ) := by
        dsimp only [truncGreen]
        exact ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)
      have h0le : 0 ≤ G z - truncGreen b M z := by
        rw [hGM]; exact sub_nonneg.mpr (min_le_left _ _)
      have hleG : G z - truncGreen b M z ≤ G z := by
        rw [hGM]
        have : 0 ≤ min (G z) (M : ℝ) := le_min (screenedGreen_nonneg b z) (Nat.cast_nonneg M)
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]
      exact pow_le_pow_left₀ h0le hleG 2
    have hmemLp_diff : MemLp (fun t : EuclideanSpace ℝ (Fin 3) ↦
        |G (r - t) - truncGreen b M (r - t)|) (ENNReal.ofReal 2) volume :=
      hmemLp_diff_base.comp_measurePreserving (Measure.measurePreserving_sub_left volume r)
    have hmemLp_G :
        MemLp (fun t : EuclideanSpace ℝ (Fin 3) ↦ |G t|) (ENNReal.ofReal 2) volume := by
      have hnorm2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [hnorm2]
      exact (memLp_two_screenedGreen hb).abs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hmemLp_diff hmemLp_G
    have htrans_sq :
        ∫ t : EuclideanSpace ℝ (Fin 3), |G (r - t) - truncGreen b M (r - t)| ^ (2 : ℝ) =
          ∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2 := by
      simp_rw [Real.rpow_two, sq_abs]
      exact integral_sub_left_eq_self (fun z ↦ (G z - truncGreen b M z) ^ 2) volume r
    have hG_sq : ∫ t : EuclideanSpace ℝ (Fin 3), |G t| ^ (2 : ℝ) =
        ∫ t : EuclideanSpace ℝ (Fin 3), G t ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs]
    rw [Real.dist_eq, abs_sub_comm, hdiff_eq]
    calc |∫ t : EuclideanSpace ℝ (Fin 3), (G (r - t) - truncGreen b M (r - t)) * G t|
        ≤ ∫ t : EuclideanSpace ℝ (Fin 3), |(G (r - t) - truncGreen b M (r - t)) * G t| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t : EuclideanSpace ℝ (Fin 3) ↦ (G (r - t) - truncGreen b M (r - t)) * G t)
      _ = ∫ t : EuclideanSpace ℝ (Fin 3), |G (r - t) - truncGreen b M (r - t)| * |G t| := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ abs_mul _ _)
      _ ≤ (∫ t : EuclideanSpace ℝ (Fin 3), |G (r - t) - truncGreen b M (r - t)| ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) * (∫ t : EuclideanSpace ℝ (Fin 3), |G t| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
      _ = √(∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2) *
            √(∫ t : EuclideanSpace ℝ (Fin 3), G t ^ 2) := by
          rw [htrans_sq, hG_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq_tendsto :
      Tendsto (fun M : ℕ ↦ ∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2)
        atTop (𝓝 0) := by
    have hnull : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    have hlim0 : (∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hlim0]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ G z ^ 2) ?_
      (integrable_sq_screenedGreen hb) ?_ ?_
    · exact fun M ↦ (((measurable_screenedGreen b).sub
        (continuous_truncGreen hb M).measurable).pow_const 2).aestronglyMeasurable
    · intro M
      filter_upwards [hnull] with z (hz : z ≠ 0)
      have hGM : truncGreen b M z = min (G z) (M : ℝ) := by
        dsimp only [truncGreen]
        exact ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)
      have h0le : 0 ≤ G z - truncGreen b M z := by
        rw [hGM]; exact sub_nonneg.mpr (min_le_left _ _)
      have hleG : G z - truncGreen b M z ≤ G z := by
        rw [hGM]
        have : 0 ≤ min (G z) (M : ℝ) := le_min (screenedGreen_nonneg b z) (Nat.cast_nonneg M)
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h0le hleG 2
    · filter_upwards [hnull] with z (hz : z ≠ 0)
      have hM : ∀ᶠ M : ℕ in atTop, (G z - truncGreen b M z) ^ 2 = 0 := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (G z)] with M hM
        have hGM : truncGreen b M z = G z := by
          dsimp only [truncGreen]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), min_eq_left hM]
        rw [hGM, sub_self, sq, mul_zero]
      exact tendsto_const_nhds.congr' (hM.mono fun _ h ↦ h.symm)
  have hcoeff_tendsto :
      Tendsto (fun M : ℕ ↦
        √(∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2) *
          √(∫ t : EuclideanSpace ℝ (Fin 3), G t ^ 2))
        atTop (𝓝 0) := by
    have hsqrt : Tendsto
        (fun M : ℕ ↦ √(∫ z : EuclideanSpace ℝ (Fin 3), (G z - truncGreen b M z) ^ 2))
        atTop (𝓝 0) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    simpa using hsqrt.mul_const _
  have hunif : TendstoUniformly (fun M : ℕ ↦ truncGreen b M ⋆[L] G) (G ⋆[L] G) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hcoeff_tendsto.eventually (gt_mem_nhds hε)] with M hM r
    rw [dist_comm]
    exact (hbound M r).trans_lt hM
  exact hunif.continuous (Filter.Eventually.of_forall hcont_conv).frequently

/-- Closed-form evaluation of the spatial overlap integral
`∫ G(x - x') G(y - x') dx' = exp (-‖x - y‖ / b) / (8 π b³)`. -/
theorem integral_screenedGreen_mul_eq_exp {b : ℝ} (hb : 0 < b)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x' : EuclideanSpace ℝ (Fin 3),
        screenedGreen b (x - x') * screenedGreen b (y - x') =
      Real.exp (-‖x - y‖ / b) / (8 * Real.pi * b ^ 3) := by
  let H : EuclideanSpace ℝ (Fin 3) → ℝ :=
    screenedGreen b ⋆[ContinuousLinearMap.mul ℝ ℝ] screenedGreen b
  let HC : EuclideanSpace ℝ (Fin 3) → ℂ := fun r ↦ (H r : ℂ)
  have hH_apply : ∀ r : EuclideanSpace ℝ (Fin 3),
      H r = ∫ r' : EuclideanSpace ℝ (Fin 3), screenedGreen b (r - r') * screenedGreen b r' :=
    fun r ↦ convolution_mul_swap
  have hHC_cont : Continuous HC :=
    Complex.continuous_ofReal.comp (continuous_screenedGreen_selfConvolution hb)
  have hHC_int : Integrable HC volume :=
    ((integrable_screenedGreen hb).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_screenedGreen hb)).ofReal
  have hFHC_eq : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      𝓕 HC ξ = (((1 + b ^ 2 * ‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_eq]
    have hre : (∫ r : EuclideanSpace ℝ (Fin 3), Real.fourierChar (-⟪r, ξ⟫_ℝ) • HC r) =
        ∫ r : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ξ, r⟫_ℝ : ℂ)) *
            ((∫ r' : EuclideanSpace ℝ (Fin 3),
              screenedGreen b (r - r') * screenedGreen b r' : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only [HC]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hH_apply r,
        real_inner_smul_left, real_inner_comm ξ r]
      congr 2
      push_cast
      ring
    rw [hre, fourierPhys_screenedGreen_selfConvolution hb ((2 * Real.pi) • ξ)]
  have hFHC_int : Integrable (𝓕 HC) volume := by
    have hbase : Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦
        (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) volume := by
      refine (integrable_cexp_div_one_add_sq_sq hb 0).congr
        (Filter.Eventually.of_forall fun κ ↦ ?_)
      simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
      push_cast
      rw [inv_pow]
    have hcomp := hbase.comp_smul (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact hcomp.congr (Filter.Eventually.of_forall fun ξ ↦ (hFHC_eq ξ).symm)
  have hinv := congrFun (hHC_cont.fourierInv_fourier_eq hHC_int hFHC_int) (x - y)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv_eval : 𝓕⁻ (𝓕 HC) (x - y) =
      ((2 * Real.pi)⁻¹ ^ 3 : ℂ) * ∫ κ : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪κ, x - y⟫_ℝ : ℂ)) /
          ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ) := by
    rw [Real.fourierInv_eq]
    have hcongr :
        (∫ ξ : EuclideanSpace ℝ (Fin 3), Real.fourierChar ⟪ξ, x - y⟫_ℝ • 𝓕 HC ξ) =
        ∫ ξ : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * (⟪(2 * Real.pi) • ξ, x - y⟫_ℝ : ℂ)) /
            ((1 + b ^ 2 * ‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) ^ 2 : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [hFHC_eq ξ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_left]
      push_cast
      rw [div_eq_mul_inv, inv_pow]
      congr 2
      ring
    rw [hcongr, Measure.integral_comp_smul_of_nonneg volume
        (fun κ : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * (⟪κ, x - y⟫_ℝ : ℂ)) /
            ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ))
        (2 * Real.pi) (hR := h2pi_pos.le),
      finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      ← inv_pow]
    push_cast
    rfl
  have hval_C : HC (x - y) = ((Real.exp (-‖x - y‖ / b) / (8 * Real.pi * b ^ 3) : ℝ) : ℂ) := by
    rw [← hinv, hinv_eval, invFourier_sq_eq_exp_div hb (x - y)]
  have hval_R : H (x - y) = Real.exp (-‖x - y‖ / b) / (8 * Real.pi * b ^ 3) :=
    Complex.ofReal_injective hval_C
  rw [integral_screenedGreen_mul_eq_selfConvolution hb x y, ← hH_apply (x - y)]
  exact hval_R

end InverseFourierSq

/-! ### 4. Main Spatial Correlation Theorems -/

section MainTheorems

/-- Spatial correlation of the purely spatial smoothed stochastic differentials `dW_i(x)`. -/
theorem smoothedDifferentialSpatial_covariance
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, smoothedDifferentialSpatial V b hb i x ω *
        smoothedDifferentialSpatial V b hb j y ω ∂P =
      if i = j then (8 / Real.pi) * Real.exp (-‖x - y‖ / b) else 0 := by
  rw [smoothedDifferentialSpatial_covariance_eq_integral hV hb i j x y,
    integral_screenedGreen_mul_eq_exp hb x y]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  · simp [hij]

/-- Space-time correlation of the smoothed stochastic differentials `dW_i(x, ψ)` tested against
temporal `L²` functions `ψ₁, ψ₂`. -/
theorem smoothedDifferential_covariance
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3))
    (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, smoothedDifferential V b hb i x ψ₁ ω *
        smoothedDifferential V b hb j y ψ₂ ω ∂P =
      if i = j then (8 / Real.pi) * (∫ t : ℝ, ψ₁ t * ψ₂ t) * Real.exp (-‖x - y‖ / b) else 0 := by
  rw [smoothedDifferential_covariance_eq_integral hV hb i j x y ψ₁ ψ₂,
    integral_screenedGreen_mul_eq_exp hb x y]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  · simp [hij]

end MainTheorems

end Papers.arxiv_2508_17958

end
