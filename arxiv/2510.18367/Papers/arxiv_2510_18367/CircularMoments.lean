module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic
public import TauCeti.Probability.Distributions.WrappedCauchy.Density

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Trigonometric, Fourier, and Haar moment identities on `AddCircle (2 * π)`

This module centralizes shared circle trigonometric, Fourier character, Haar interval-integral,
and trigonometric moment identities for the von Mises (`vonMisesMeasure`) and wrapped Cauchy
(`wrappedCauchyMeasure`) distributions on `AddCircle (2 * π)`.

## Main declarations

* `Papers.arxiv_2510_18367.vonMises_integral_fourier_sub`,
  `Papers.arxiv_2510_18367.vonMises_integral_cos_lift`,
  `Papers.arxiv_2510_18367.vonMises_integral_sin_lift`,
  `Papers.arxiv_2510_18367.vonMises_integral_cos_sub`,
  `Papers.arxiv_2510_18367.vonMises_integral_sin_sub`,
  `Papers.arxiv_2510_18367.vonMises_intervalIntegral_cos_sub`,
  `Papers.arxiv_2510_18367.vonMises_intervalIntegral_sin_sub`,
  `Papers.arxiv_2510_18367.vonMises_integral_cos_sub_other`: centered and shifted Fourier,
  cosine, and sine moments of the von Mises distribution.
* `Papers.arxiv_2510_18367.wrappedCauchy_integral_fourier_sub`,
  `Papers.arxiv_2510_18367.wrappedCauchy_integral_cos_lift`,
  `Papers.arxiv_2510_18367.wrappedCauchy_integral_sin_lift`,
  `Papers.arxiv_2510_18367.wrappedCauchy_integral_cos_sub`,
  `Papers.arxiv_2510_18367.wrappedCauchy_integral_sin_sub`,
  `Papers.arxiv_2510_18367.wrappedCauchy_integral_cos_sub_other`: centered and shifted Fourier,
  cosine, and sine moments of the wrapped Cauchy distribution.

## Source correspondence

* Source: `arXiv:2510.18367v2` (`West_circle_arxiv_v2.tex`), Section 3 and Appendix A, equations
  `\eqref{mom_vM}` and `\eqref{mom_WC}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosCM : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Circle trigonometric, Fourier, and Haar integral identities -/

theorem fourier_natCast_coe (n : ℕ) (x : ℝ) :
    fourier (n : ℤ) (x : AddCircle (2 * π)) = Complex.exp ((((n : ℝ) * x : ℝ) : ℂ) * I) := by
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_pi_pos.ne'
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem fourier_natCast_re (n : ℕ) (α : AddCircle (2 * π)) :
    (fourier (n : ℤ) α).re = Real.cos_periodic.lift (n • α) := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [fourier_natCast_coe, Complex.exp_ofReal_mul_I_re, ← nsmul_eq_mul, ← AddCircle.coe_nsmul,
      Function.Periodic.lift_coe]

theorem fourier_natCast_im (n : ℕ) (α : AddCircle (2 * π)) :
    (fourier (n : ℤ) α).im = Real.sin_periodic.lift (n • α) := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [fourier_natCast_coe, Complex.exp_ofReal_mul_I_im, ← nsmul_eq_mul, ← AddCircle.coe_nsmul,
      Function.Periodic.lift_coe]

theorem cos_periodic_lift_toReal (n : ℕ) (α : Real.Angle) :
    Real.cos ((n : ℝ) * Real.Angle.toReal α) =
      Real.cos_periodic.lift (n • (α : AddCircle (2 * π))) := by
  calc Real.cos ((n : ℝ) * Real.Angle.toReal α)
      = Real.cos_periodic.lift (n • ((Real.Angle.toReal α : ℝ) : AddCircle (2 * π))) := by
        rw [← AddCircle.coe_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul]
    _ = Real.cos_periodic.lift (n • (α : AddCircle (2 * π))) :=
        congrArg (fun x : Real.Angle ↦ Real.cos_periodic.lift (n • (x : AddCircle (2 * π))))
          (Real.Angle.coe_toReal α)

theorem sin_periodic_lift_toReal (n : ℕ) (α : Real.Angle) :
    Real.sin ((n : ℝ) * Real.Angle.toReal α) =
      Real.sin_periodic.lift (n • (α : AddCircle (2 * π))) := by
  calc Real.sin ((n : ℝ) * Real.Angle.toReal α)
      = Real.sin_periodic.lift (n • ((Real.Angle.toReal α : ℝ) : AddCircle (2 * π))) := by
        rw [← AddCircle.coe_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul]
    _ = Real.sin_periodic.lift (n • (α : AddCircle (2 * π))) :=
        congrArg (fun x : Real.Angle ↦ Real.sin_periodic.lift (n • (x : AddCircle (2 * π))))
          (Real.Angle.coe_toReal α)

theorem angle_cos_eq_cos_periodic_lift (α : AddCircle (2 * π)) :
    Real.Angle.cos α = Real.cos_periodic.lift α := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe]
    exact Real.Angle.cos_coe x

theorem fourier_sub_eq_mul (n : ℤ) (θ m : AddCircle (2 * π)) :
    fourier n (θ - m) = fourier (-n) m * fourier n θ := by
  rw [fourier_apply, fourier_apply, fourier_apply, sub_eq_neg_add, zsmul_add, neg_zsmul,
    smul_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul]

theorem fourier_neg_mul_self (n : ℤ) (m : AddCircle (2 * π)) :
    fourier (-n) m * fourier n m = 1 := by
  rw [← fourier_sub_eq_mul, sub_self, fourier_apply, zsmul_zero, AddCircle.toCircle_zero,
    Circle.coe_one]

theorem sin_periodic_lift_sq_add_cos_periodic_lift_sq (α : AddCircle (2 * π)) :
    Real.sin_periodic.lift α ^ 2 + Real.cos_periodic.lift α ^ 2 = 1 := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]
    exact Real.sin_sq_add_cos_sq x

theorem cos_periodic_lift_two_nsmul (α : AddCircle (2 * π)) :
    Real.cos_periodic.lift (2 • α) = 2 * Real.cos_periodic.lift α ^ 2 - 1 := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [← AddCircle.coe_nsmul, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
      nsmul_eq_mul, Nat.cast_ofNat, Real.cos_two_mul]

theorem sin_periodic_lift_two_nsmul (α : AddCircle (2 * π)) :
    Real.sin_periodic.lift (2 • α) =
      2 * Real.sin_periodic.lift α * Real.cos_periodic.lift α := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [← AddCircle.coe_nsmul, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
      Function.Periodic.lift_coe, nsmul_eq_mul, Nat.cast_ofNat, Real.sin_two_mul]

theorem continuous_cos_periodic_lift :
    Continuous fun α : AddCircle (2 * π) ↦ Real.cos_periodic.lift α := by
  have h : (fun α : AddCircle (2 * π) ↦ Real.cos_periodic.lift α) =
      fun α ↦ (fourier (1 : ℤ) α).re := by
    funext α
    simpa using (fourier_natCast_re 1 α).symm
  rw [h]
  exact Complex.continuous_re.comp (fourier (1 : ℤ)).continuous

theorem continuous_sin_periodic_lift :
    Continuous fun α : AddCircle (2 * π) ↦ Real.sin_periodic.lift α := by
  have h : (fun α : AddCircle (2 * π) ↦ Real.sin_periodic.lift α) =
      fun α ↦ (fourier (1 : ℤ) α).im := by
    funext α
    simpa using (fourier_natCast_im 1 α).symm
  rw [h]
  exact Complex.continuous_im.comp (fourier (1 : ℤ)).continuous

theorem continuous_cos_periodic_lift_sub (m : AddCircle (2 * π)) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (θ - m) :=
  continuous_cos_periodic_lift.comp (continuous_id.sub continuous_const)

theorem continuous_sin_periodic_lift_sub (m : AddCircle (2 * π)) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.sin_periodic.lift (θ - m) :=
  continuous_sin_periodic_lift.comp (continuous_id.sub continuous_const)

theorem continuous_cos_periodic_lift_nsmul (n : ℕ) (m : AddCircle (2 * π)) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (n • (θ - m)) := by
  have h : (fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (n • (θ - m))) =
      fun θ ↦ (fourier (n : ℤ) (θ - m)).re :=
    funext fun θ ↦ (fourier_natCast_re n (θ - m)).symm
  rw [h]
  exact Complex.continuous_re.comp
    ((fourier (n : ℤ)).continuous.comp (continuous_id.sub continuous_const))

theorem continuous_sin_periodic_lift_nsmul (n : ℕ) (m : AddCircle (2 * π)) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.sin_periodic.lift (n • (θ - m)) := by
  have h : (fun θ : AddCircle (2 * π) ↦ Real.sin_periodic.lift (n • (θ - m))) =
      fun θ ↦ (fourier (n : ℤ) (θ - m)).im :=
    funext fun θ ↦ (fourier_natCast_im n (θ - m)).symm
  rw [h]
  exact Complex.continuous_im.comp
    ((fourier (n : ℤ)).continuous.comp (continuous_id.sub continuous_const))

theorem abs_sin_periodic_lift_le_one (α : AddCircle (2 * π)) :
    |Real.sin_periodic.lift α| ≤ 1 := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe]
    exact Real.abs_sin_le_one x

theorem cos_periodic_lift_nsmul_sub_add (n : ℕ) (θ : AddCircle (2 * π)) (μP μQ : ℝ) :
    Real.cos_periodic.lift (n • (θ - (μQ : AddCircle (2 * π)))) =
      Real.cos_periodic.lift (n • (θ - (μP : AddCircle (2 * π)))) *
          Real.cos ((n : ℝ) * (μP - μQ)) -
        Real.sin_periodic.lift (n • (θ - (μP : AddCircle (2 * π)))) *
          Real.sin ((n : ℝ) * (μP - μQ)) := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
      Function.Periodic.lift_coe, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
      nsmul_eq_mul, nsmul_eq_mul]
    have hsplit : (n : ℝ) * (x - μQ) = (n : ℝ) * (x - μP) + (n : ℝ) * (μP - μQ) := by ring
    rw [hsplit, Real.cos_add]

theorem integral_haarAddCircle_eq_intervalIntegral (f : AddCircle (2 * π) → ℝ) :
    ∫ θ, f θ ∂AddCircle.haarAddCircle =
      (2 * π)⁻¹ * ∫ x in -π..π, f (x : AddCircle (2 * π)) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show -π + 2 * π = π by ring, smul_eq_mul]

theorem integrable_haarAddCircle_of_continuous
    {f : AddCircle (2 * π) → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_haarAddCircle_shift_sub (m : AddCircle (2 * π))
    (g : AddCircle (2 * π) → ℝ) :
    ∫ θ, g (θ - m) ∂AddCircle.haarAddCircle =
      (2 * π)⁻¹ * ∫ x in -π..π, g (x : AddCircle (2 * π)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (-m))
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    measurePreserving_add_right AddCircle.haarAddCircle (-m)
  have hshift : ∫ θ, g (θ - m) ∂AddCircle.haarAddCircle = ∫ θ, g θ ∂AddCircle.haarAddCircle := by
    have hcomp := hmp.integral_comp (MeasurableEquiv.addRight (-m)).measurableEmbedding g
    simpa only [MeasurableEquiv.coe_addRight, sub_eq_add_neg] using hcomp
  rw [hshift, integral_haarAddCircle_eq_intervalIntegral]

theorem intervalIntegral_pi_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x in -π..π, f x = 0 := by
  have hneg : ∫ x in -π..π, f (-x) = ∫ x in -π..π, f x := by
    simp [neg_neg]
  simp_rw [hf, intervalIntegral.integral_neg] at hneg
  linarith

theorem integrable_vonMisesMeasure_of_continuous
    {f : AddCircle (2 * π) → ℝ} (hf : Continuous f) (m : AddCircle (2 * π))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable f (vonMisesMeasure m κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem vonMisesMeasure_eq_withDensity_ofReal (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    vonMisesMeasure mP κ =
      AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (vonMisesPDFReal mP κ θ) := by
  rw [vonMisesMeasure_of_nonneg hκ, vonMisesPDF_def]

theorem wrappedCauchyMeasure_eq_withDensity_ofReal (mQ : AddCircle (2 * π))
    {γ : ℝ≥0} (hγ : 0 < γ) :
    wrappedCauchyMeasure mQ γ =
      AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (wrappedCauchyPDFReal mQ γ θ) := by
  rw [wrappedCauchyMeasure_eq_withDensity mQ hγ]
  congr 1
  ext θ
  exact wrappedCauchyPDF_apply mQ γ θ

/-! ### Trigonometric moments of the von Mises distribution -/

/-- Centered Fourier moment `E_P[e^{i n (θ - m_P)}] = I_n(κ) / I_0(κ)` of the von Mises law
for `0 ≤ κ` and `n : ℕ`. -/
theorem vonMises_integral_fourier_sub (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ, fourier (n : ℤ) (θ - mP) ∂vonMisesMeasure mP κ =
      ((Real.besselI n κ / Real.besselI 0 κ : ℝ) : ℂ) := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) θ) (vonMisesMeasure mP κ) :=
    (fourier (n : ℤ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [fourier_sub_eq_mul]
  rw [integral_const_mul, integral_fourier_vonMisesMeasure mP hκ (n : ℤ), Int.natAbs_natCast,
    ← mul_assoc, fourier_neg_mul_self, one_mul]

/-- Cosine moment `E_P[cos(n(θ - m_P))] = I_n(κ) / I_0(κ)` of the von Mises distribution on
`AddCircle (2 * π)`. -/
theorem vonMises_integral_cos_lift (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ, Real.cos_periodic.lift (n • (θ - mP)) ∂vonMisesMeasure mP κ =
      Real.besselI n κ / Real.besselI 0 κ := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) (θ - mP)) (vonMisesMeasure mP κ) :=
    ((fourier (n : ℤ)).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := congrArg Complex.re (vonMises_integral_fourier_sub mP hκ n)
  rw [← RCLike.re_to_complex, ← integral_re hint] at hre
  simpa only [RCLike.re_to_complex, fourier_natCast_re, Complex.ofReal_re] using hre

/-- Sine moment `E_P[sin(n(θ - m_P))] = 0` of the von Mises distribution on
`AddCircle (2 * π)`. -/
theorem vonMises_integral_sin_lift (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ, Real.sin_periodic.lift (n • (θ - mP)) ∂vonMisesMeasure mP κ = 0 := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) (θ - mP)) (vonMisesMeasure mP κ) :=
    ((fourier (n : ℤ)).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him := congrArg Complex.im (vonMises_integral_fourier_sub mP hκ n)
  rw [← RCLike.im_to_complex, ← integral_im hint] at him
  simpa only [RCLike.im_to_complex, fourier_natCast_im, Complex.ofReal_im] using him

/-- Cosine moment `E_P[cos(n · toReal(θ - m_P))] = I_n(κ) / I_0(κ)` of the von Mises distribution
in canonical angular representatives. -/
theorem vonMises_integral_cos_sub (mP : Real.Angle) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ : Real.Angle, Real.cos ((n : ℝ) * Real.Angle.toReal (θ - mP)) ∂vonMisesMeasure mP κ =
      Real.besselI n κ / Real.besselI 0 κ := by
  simp_rw [cos_periodic_lift_toReal n]
  exact vonMises_integral_cos_lift mP hκ n

/-- Sine moment `E_P[sin(n · toReal(θ - m_P))] = 0` of the von Mises distribution in canonical
angular representatives. -/
theorem vonMises_integral_sin_sub (mP : Real.Angle) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ : Real.Angle, Real.sin ((n : ℝ) * Real.Angle.toReal (θ - mP)) ∂vonMisesMeasure mP κ =
      0 := by
  simp_rw [sin_periodic_lift_toReal n]
  exact vonMises_integral_sin_lift mP hκ n

/-- Real-representative interval integral form of the von Mises cosine moment on `[-π, π]`. -/
theorem vonMises_intervalIntegral_cos_sub (μP : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    (2 * π)⁻¹ * ∫ x in -π..π, Real.cos ((n : ℝ) * (x - μP)) * vonMisesPDFReal μP κ x =
      Real.besselI n κ / Real.besselI 0 κ := by
  have h := vonMises_integral_cos_lift (μP : AddCircle (2 * π)) hκ n
  rw [vonMisesMeasure_of_nonneg hκ,
    integral_withDensity_eq_integral_toReal_smul (measurable_vonMisesPDF _ _)
      (ae_of_all _ fun _ ↦ by rw [vonMisesPDF_def]; exact ENNReal.ofReal_lt_top),
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show -π + 2 * π = π by ring] at h
  rw [← h, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [toReal_vonMisesPDF, smul_eq_mul, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul,
    Function.Periodic.lift_coe, nsmul_eq_mul, mul_comm]

/-- Real-representative interval integral form of the von Mises sine moment on `[-π, π]`. -/
theorem vonMises_intervalIntegral_sin_sub (μP : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ x in -π..π, Real.sin ((n : ℝ) * (x - μP)) * vonMisesPDFReal μP κ x = 0 := by
  have h := vonMises_integral_sin_lift (μP : AddCircle (2 * π)) hκ n
  rw [vonMisesMeasure_of_nonneg hκ,
    integral_withDensity_eq_integral_toReal_smul (measurable_vonMisesPDF _ _)
      (ae_of_all _ fun _ ↦ by rw [vonMisesPDF_def]; exact ENNReal.ofReal_lt_top),
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show -π + 2 * π = π by ring] at h
  have h2π : (2 * π)⁻¹ ≠ 0 := inv_ne_zero two_pi_pos.ne'
  rw [smul_eq_mul] at h
  have h0 := (mul_eq_zero.mp h).resolve_left h2π
  rw [← h0]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [toReal_vonMisesPDF, smul_eq_mul, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul,
    Function.Periodic.lift_coe, nsmul_eq_mul, mul_comm]

/-- Cosine moment of the von Mises law `vM(μ_P, κ)` centered at another location `μ_Q`:
`E_P[cos(n(θ - μ_Q))] = (I_n(κ) / I_0(κ)) cos(n(μ_P - μ_Q))`. -/
theorem vonMises_integral_cos_sub_other (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∫ θ, Real.cos_periodic.lift (n • (θ - (μQ : AddCircle (2 * π))))
        ∂vonMisesMeasure (μP : AddCircle (2 * π)) κ =
      (Real.besselI n κ / Real.besselI 0 κ) * Real.cos ((n : ℝ) * (μP - μQ)) := by
  have : IsProbabilityMeasure (vonMisesMeasure (μP : AddCircle (2 * π)) κ) :=
    isProbabilityMeasure_vonMisesMeasure _ hκ
  have hcos_int :
      Integrable (fun θ ↦ Real.cos_periodic.lift (n • (θ - (μP : AddCircle (2 * π)))))
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ) :=
    (continuous_cos_periodic_lift_nsmul n _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsin_int :
      Integrable (fun θ ↦ Real.sin_periodic.lift (n • (θ - (μP : AddCircle (2 * π)))))
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ) :=
    (continuous_sin_periodic_lift_nsmul n _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [cos_periodic_lift_nsmul_sub_add n _ μP μQ]
  rw [integral_sub (hcos_int.mul_const _) (hsin_int.mul_const _), integral_mul_const,
    integral_mul_const, vonMises_integral_cos_lift _ hκ n, vonMises_integral_sin_lift _ hκ n]
  ring

/-! ### Trigonometric moments of the wrapped Cauchy distribution -/

/-- Centered Fourier moment `E_Q[e^{i n (θ - m_Q)}] = e^{-γ n}` of the wrapped Cauchy law for
`γ : ℝ≥0` and `n : ℕ`. -/
theorem wrappedCauchy_integral_fourier_sub (mQ : AddCircle (2 * π)) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ, fourier (n : ℤ) (θ - mQ) ∂wrappedCauchyMeasure mQ γ =
      ((Real.exp (-(γ : ℝ)) ^ n : ℝ) : ℂ) := by
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) θ) (wrappedCauchyMeasure mQ γ) :=
    (fourier (n : ℤ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [fourier_sub_eq_mul]
  rw [integral_const_mul, integral_fourier_wrappedCauchyMeasure mQ γ (n : ℤ), ← mul_assoc,
    fourier_neg_mul_self, one_mul, Int.cast_natCast, Nat.abs_cast, Complex.ofReal_inj,
    ← Real.exp_nat_mul]
  congr 1
  ring

/-- Cosine moment `E_Q[cos(n(θ - m_Q))] = e^{-γ n}` of the wrapped Cauchy distribution on
`AddCircle (2 * π)`. -/
theorem wrappedCauchy_integral_cos_lift (mQ : AddCircle (2 * π)) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ, Real.cos_periodic.lift (n • (θ - mQ)) ∂wrappedCauchyMeasure mQ γ =
      Real.exp (-(γ : ℝ)) ^ n := by
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) (θ - mQ)) (wrappedCauchyMeasure mQ γ) :=
    ((fourier (n : ℤ)).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := congrArg Complex.re (wrappedCauchy_integral_fourier_sub mQ γ n)
  rw [← RCLike.re_to_complex, ← integral_re hint] at hre
  simpa only [RCLike.re_to_complex, fourier_natCast_re, Complex.ofReal_re] using hre

/-- Sine moment `E_Q[sin(n(θ - m_Q))] = 0` of the wrapped Cauchy distribution on
`AddCircle (2 * π)`. -/
theorem wrappedCauchy_integral_sin_lift (mQ : AddCircle (2 * π)) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ, Real.sin_periodic.lift (n • (θ - mQ)) ∂wrappedCauchyMeasure mQ γ = 0 := by
  have hint : Integrable (fun θ ↦ fourier (n : ℤ) (θ - mQ)) (wrappedCauchyMeasure mQ γ) :=
    ((fourier (n : ℤ)).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him := congrArg Complex.im (wrappedCauchy_integral_fourier_sub mQ γ n)
  rw [← RCLike.im_to_complex, ← integral_im hint] at him
  simpa only [RCLike.im_to_complex, fourier_natCast_im, Complex.ofReal_im] using him

/-- Cosine moment `E_Q[cos(n · toReal(θ - m_Q))] = e^{-γ n}` of the wrapped Cauchy distribution
in canonical angular representatives. -/
theorem wrappedCauchy_integral_cos_sub (mQ : Real.Angle) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ : Real.Angle, Real.cos ((n : ℝ) * Real.Angle.toReal (θ - mQ)) ∂wrappedCauchyMeasure mQ γ =
      Real.exp (-(γ : ℝ)) ^ n := by
  simp_rw [cos_periodic_lift_toReal n]
  exact wrappedCauchy_integral_cos_lift mQ γ n

/-- Sine moment `E_Q[sin(n · toReal(θ - m_Q))] = 0` of the wrapped Cauchy distribution in
canonical angular representatives. -/
theorem wrappedCauchy_integral_sin_sub (mQ : Real.Angle) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ : Real.Angle, Real.sin ((n : ℝ) * Real.Angle.toReal (θ - mQ)) ∂wrappedCauchyMeasure mQ γ =
      0 := by
  simp_rw [sin_periodic_lift_toReal n]
  exact wrappedCauchy_integral_sin_lift mQ γ n

/-- Cosine moment of the wrapped Cauchy law `WC(μ_Q, γ)` centered at another location `μ_P`:
`E_Q[cos(n(θ - μ_P))] = e^{-γ n} cos(n(μ_P - μ_Q))`. -/
theorem wrappedCauchy_integral_cos_sub_other (μP μQ : ℝ) (γ : ℝ≥0) (n : ℕ) :
    ∫ θ, Real.cos_periodic.lift (n • (θ - (μP : AddCircle (2 * π))))
        ∂wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ =
      Real.exp (-(γ : ℝ)) ^ n * Real.cos ((n : ℝ) * (μP - μQ)) := by
  have hcos_int :
      Integrable (fun θ ↦ Real.cos_periodic.lift (n • (θ - (μQ : AddCircle (2 * π)))))
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ) :=
    (continuous_cos_periodic_lift_nsmul n _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsin_int :
      Integrable (fun θ ↦ Real.sin_periodic.lift (n • (θ - (μQ : AddCircle (2 * π)))))
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ) :=
    (continuous_sin_periodic_lift_nsmul n _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [cos_periodic_lift_nsmul_sub_add n _ μQ μP]
  rw [integral_sub (hcos_int.mul_const _) (hsin_int.mul_const _), integral_mul_const,
    integral_mul_const, wrappedCauchy_integral_cos_lift _ γ n,
    wrappedCauchy_integral_sin_lift _ γ n]
  have hcos_symm : Real.cos ((n : ℝ) * (μQ - μP)) = Real.cos ((n : ℝ) * (μP - μQ)) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  rw [hcos_symm]
  ring

end Papers.arxiv_2510_18367
