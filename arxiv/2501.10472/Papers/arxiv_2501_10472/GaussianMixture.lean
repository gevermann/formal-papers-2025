module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Diego Krapf, "Evaluating Gaussianity of heterogeneous fractional
   Brownian motion", arXiv:2501.10472 (v2), https://arxiv.org/abs/2501.10472, DOI:
   https://doi.org/10.1088/1751-8121/adc9e5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_10472.Defs
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Kurtosis, Hellinger Distance, and Gaussian Mixture Extremal Bounds

Formalization of the Gaussian kurtosis baseline (Section 3, `\label{eq:kurtosis_gen}`), the
squared Hellinger distance between probability density functions on `ℝ` (Section 6,
`\label{hellinger}`), and the closed-form kurtosis and extremal bounds for two-component
zero-mean Gaussian mixtures (Appendix A, `\label{appendix:kurtosis_gaussian_mixture}`,
`\label{eq:kurtosis_wrt_p}`), including verification of the corrected maximum-kurtosis mixing
weight `p_max = 1 / 11` at `c = 10` (see `README.md#formalization-notes`).

## Main results

- `Papers.«arxiv-2501.10472».kurtosis_gaussianReal_zero`,
  `Papers.«arxiv-2501.10472».central_kurtosis_gaussianReal`: Gaussian kurtosis equals `3`
  (Section 3).
- `Papers.«arxiv-2501.10472».pdfHellingerSq_comm`,
  `Papers.«arxiv-2501.10472».pdfHellingerSq_eq_one_sub_hellingerAffinity`,
  `Papers.«arxiv-2501.10472».two_mul_pdfHellingerSq_eq_hellingerSq`,
  `Papers.«arxiv-2501.10472».pdfHellingerSq_nonneg`,
  `Papers.«arxiv-2501.10472».pdfHellingerSq_le_one`,
  `Papers.«arxiv-2501.10472».pdfHellingerSq_eq_zero_iff`,
  `Papers.«arxiv-2501.10472».pdfHellingerSq_gaussianReal`: symmetry, `[0, 1]` bounds,
  definiteness, measure-theoretic equivalence, and closed-form Gaussian Hellinger distance
  (Section 6, `\label{hellinger}`).
- `Papers.«arxiv-2501.10472».kurtosis_gaussianMixtureMeasure`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosis_eq_ratio`,
  `Papers.«arxiv-2501.10472».three_le_gaussianMixtureKurtosisRatio`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_eq_three_iff`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_le_max`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_at_argmax`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_eq_max_iff`: exact mixture kurtosis,
  super-Gaussian lower bound `K ≥ 3`, and extremal upper bound `K_max(c) = 3 (c + 1)^2 / (4 c)`
  achieved uniquely at `p_max = 1 / (c + 1)` for `c ≠ 1` (Appendix A).
- `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_ten_at_true_argmax`,
  `Papers.«arxiv-2501.10472».gaussianMixtureKurtosisRatio_ten_at_ten_elevenths_ne`: exact
  evaluation at `c = 10` verifying `p_max = 1 / 11` (`K = 363 / 40`) and refuting the
  typographical `p_max = 10 / 11` (`K = 33033 / 10201 ≠ 363 / 40`).
-/

public section

namespace Papers.arxiv_2501_10472

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Real

/-! ### Section 3: Kurtosis of Gaussian Distributions -/

/-- The kurtosis of a centered Gaussian distribution `N(0, v)` with positive variance `v > 0`
equals `3` (Section 3, `\label{eq:kurtosis_gen}`). -/
theorem kurtosis_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v) :
    kurtosis id (gaussianReal 0 v) = 3 := by
  rw [kurtosis_def]
  have h4 : (∫ x, (id x) ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    simpa only [id_eq, sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have h2 : (∫ x, (id x) ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    simpa only [id_eq, sq, add_zero, mul_zero] using
      TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv.ne'
  rw [h4, h2]
  field_simp

/-- The standardized fourth central moment `𝔼[(X - μ)^4] / (𝔼[(X - μ)^2])^2` of any Gaussian
distribution `N(μ, v)` with positive variance `v > 0` equals `3` (Section 3). -/
theorem central_kurtosis_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (∫ x, (x - μ) ^ 4 ∂gaussianReal μ v) / (∫ x, (x - μ) ^ 2 ∂gaussianReal μ v) ^ 2 = 3 := by
  have h4 : (∫ x, (x - μ) ^ 4 ∂gaussianReal μ v) = 3 * (v : ℝ) ^ 2 :=
    TauCeti.Probability.integral_sub_pow_four_gaussianReal μ v
  have h2 : (∫ x, (x - μ) ^ 2 ∂gaussianReal μ v) = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv.ne'
  rw [h4, h2]
  field_simp

/-! ### Section 6: Hellinger Distance Between Probability Density Functions -/

/-- Symmetry of the squared Hellinger distance between probability density functions
(Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_comm (p q : ℝ → ℝ) :
    pdfHellingerSq p q = pdfHellingerSq q p := by
  rw [pdfHellingerSq_def, pdfHellingerSq_def]
  simp_rw [mul_comm]

/-- A nonnegative density `p : ℝ → ℝ` with unit Lebesgue integral defines a probability measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem isProbabilityMeasure_withDensity_ofReal {p : ℝ → ℝ}
    (hp_int : ∫⁻ x, ENNReal.ofReal (p x) = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) where
  measure_univ := by
    rw [withDensity_apply' _ Set.univ, setLIntegral_univ, hp_int]

/-- Connection between the PDF squared Hellinger distance `H²(p, q)` and the measure-theoretic
Hellinger affinity `hellingerAffinity μp μq` for densities `p, q` on `ℝ`
(Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_eq_one_sub_hellingerAffinity {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_int : ∫⁻ x, ENNReal.ofReal (p x) = 1) (hq_int : ∫⁻ x, ENNReal.ofReal (q x) = 1) :
    pdfHellingerSq p q =
      1 - hellingerAffinity (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) := by
  set μp := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set μq := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsProbabilityMeasure μp := isProbabilityMeasure_withDensity_ofReal hp_int
  have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_ofReal hq_int
  have hμp_ac : μp ≪ volume := withDensity_absolutelyContinuous _ _
  have hμq_ac : μq ≪ volume := withDensity_absolutelyContinuous _ _
  have hrn_p : μp.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hp_meas)
  have hrn_q : μq.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (q x) :=
    Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hq_meas)
  rw [pdfHellingerSq_def, hellingerAffinity_eq_integral_of_ac hμp_ac hμq_ac]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn_p, hrn_q] with x hxp hxq
  rw [hxp, hxq, ENNReal.toReal_ofReal (hp_nonneg x), ENNReal.toReal_ofReal (hq_nonneg x)]

/-- Twice the PDF squared Hellinger distance `H²(p, q)` equals the measure-theoretic squared
Hellinger distance `hellingerSq μp μq` for probability densities `p, q` on `ℝ`
(Section 6, `\label{hellinger}`). -/
theorem two_mul_pdfHellingerSq_eq_hellingerSq {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_int : ∫⁻ x, ENNReal.ofReal (p x) = 1) (hq_int : ∫⁻ x, ENNReal.ofReal (q x) = 1) :
    2 * pdfHellingerSq p q =
      hellingerSq (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) := by
  set μp := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set μq := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsProbabilityMeasure μp := isProbabilityMeasure_withDensity_ofReal hp_int
  have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_ofReal hq_int
  rw [pdfHellingerSq_eq_one_sub_hellingerAffinity hp_meas hq_meas hp_nonneg hq_nonneg hp_int hq_int,
    ← hellingerSq_eq_two_mul_one_sub_hellingerAffinity]

/-- Nonnegativity `0 ≤ H²(p, q)` of the PDF squared Hellinger distance for probability densities
`p, q` on `ℝ` (Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_nonneg {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_int : ∫⁻ x, ENNReal.ofReal (p x) = 1) (hq_int : ∫⁻ x, ENNReal.ofReal (q x) = 1) :
    0 ≤ pdfHellingerSq p q := by
  set μp := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set μq := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsProbabilityMeasure μp := isProbabilityMeasure_withDensity_ofReal hp_int
  have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_ofReal hq_int
  rw [pdfHellingerSq_eq_one_sub_hellingerAffinity hp_meas hq_meas hp_nonneg hq_nonneg hp_int hq_int]
  linarith [hellingerAffinity_le_one μp μq]

/-- Upper bound `H²(p, q) ≤ 1` on the PDF squared Hellinger distance
(Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_le_one (p q : ℝ → ℝ) :
    pdfHellingerSq p q ≤ 1 := by
  rw [pdfHellingerSq_def]
  have hnonneg : 0 ≤ ∫ x, Real.sqrt (p x * q x) :=
    integral_nonneg fun x ↦ Real.sqrt_nonneg (p x * q x)
  linarith

/-- Definiteness of the PDF squared Hellinger distance: `H²(p, q) = 0` if and only if `p = q`
Lebesgue almost everywhere (Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_eq_zero_iff {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_int : ∫⁻ x, ENNReal.ofReal (p x) = 1) (hq_int : ∫⁻ x, ENNReal.ofReal (q x) = 1) :
    pdfHellingerSq p q = 0 ↔ p =ᵐ[volume] q := by
  set μp := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  set μq := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsProbabilityMeasure μp := isProbabilityMeasure_withDensity_ofReal hp_int
  have : IsProbabilityMeasure μq := isProbabilityMeasure_withDensity_ofReal hq_int
  have h1 : pdfHellingerSq p q = 0 ↔ 2 * pdfHellingerSq p q = 0 := by norm_num
  have hwd : μp = μq ↔ (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[volume] (fun x ↦ ENNReal.ofReal (q x)) :=
    withDensity_eq_iff_of_sigmaFinite (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable
      (ENNReal.measurable_ofReal.comp hq_meas).aemeasurable
  rw [h1, two_mul_pdfHellingerSq_eq_hellingerSq hp_meas hq_meas hp_nonneg hq_nonneg hp_int hq_int,
    hellingerSq_eq_zero_iff, hwd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hp_nonneg x) (hq_nonneg x)).mp hx
  · filter_upwards [h] with x hx
    rw [hx]

/-- Pointwise geometric-mean factorization of two centered Gaussian densities:
`√(f_{v₁}(x) f_{v₂}(x)) = √(2 √(v₁ v₂) / (v₁ + v₂)) f_{2 v₁ v₂ / (v₁ + v₂)}(x)`. -/
private lemma sqrt_gaussianPDFReal_mul_gaussianPDFReal {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (x : ℝ) :
    Real.sqrt (gaussianPDFReal 0 v₁ x * gaussianPDFReal 0 v₂ x) =
      Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
        gaussianPDFReal 0 ⟨2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂), by positivity⟩ x := by
  set a : ℝ := (v₁ : ℝ)
  set b : ℝ := (v₂ : ℝ)
  have ha : 0 < a := hv₁
  have hb : 0 < b := hv₂
  set vm : ℝ≥0 := ⟨2 * a * b / (a + b), by positivity⟩
  rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero]
  set c₁ := (√(2 * π * a))⁻¹
  set c₂ := (√(2 * π * b))⁻¹
  set cm := (√(2 * π * (vm : ℝ)))⁻¹
  set α := Real.sqrt (2 * Real.sqrt (a * b) / (a + b))
  have hmul : (c₁ * Real.exp (-x ^ 2 / (2 * a))) * (c₂ * Real.exp (-x ^ 2 / (2 * b))) =
      (c₁ * c₂) * (Real.exp (-x ^ 2 / (2 * (vm : ℝ)))) ^ 2 := by
    rw [sq, mul_mul_mul_comm, ← Real.exp_add]
    have hexp : -(x * x) / (2 * a) + -(x * x) / (2 * b) =
        -(x * x) / (2 * (2 * a * b / (a + b))) + -(x * x) / (2 * (2 * a * b / (a + b))) := by
      field_simp
      ring
    rw [hexp, Real.exp_add, ← sq]
    rfl
  rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_nonneg _), ← mul_assoc]
  congr 1
  have hL_nonneg : 0 ≤ Real.sqrt (c₁ * c₂) := Real.sqrt_nonneg _
  have hR_nonneg : 0 ≤ α * cm := by positivity
  refine (sq_eq_sq₀ hL_nonneg hR_nonneg).mp ?_
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hc₁_sq : c₁ ^ 2 = (2 * π * a)⁻¹ := by
    dsimp only [c₁]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hc₂_sq : c₂ ^ 2 = (2 * π * b)⁻¹ := by
    dsimp only [c₂]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hcm_sq : cm ^ 2 = (2 * π * (vm : ℝ))⁻¹ := by
    dsimp only [cm]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hL4 : (c₁ * c₂) ^ 2 = ((2 * π * Real.sqrt (a * b)) ^ 2)⁻¹ := by
    rw [mul_pow, hc₁_sq, hc₂_sq, ← mul_inv]
    congr 1
    calc (2 * π * a) * (2 * π * b)
        = (2 * π) ^ 2 * (a * b) := by ring
      _ = (2 * π) ^ 2 * (Real.sqrt (a * b)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = (2 * π * Real.sqrt (a * b)) ^ 2 := by ring
  have hR4 : (2 * Real.sqrt (a * b) / (a + b) * cm ^ 2) ^ 2 =
      ((2 * π * Real.sqrt (a * b)) ^ 2)⁻¹ := by
    rw [hcm_sq]
    change (2 * Real.sqrt (a * b) / (a + b) * (2 * π * (2 * a * b / (a + b)))⁻¹) ^ 2 =
      ((2 * π * Real.sqrt (a * b)) ^ 2)⁻¹
    have hsqrt_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
    have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp
    nlinarith [Real.sq_sqrt (mul_pos ha hb).le]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hL4.trans hR4.symm)

/-- Closed-form squared Hellinger distance between two centered Gaussian densities
`N(0, v₁)` and `N(0, v₂)` (`v₁, v₂ > 0`):
`H²(f_{v₁}, f_{v₂}) = 1 - √(2 √(v₁ v₂) / (v₁ + v₂))` (Section 6, `\label{hellinger}`). -/
theorem pdfHellingerSq_gaussianReal {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    pdfHellingerSq (gaussianPDFReal 0 v₁) (gaussianPDFReal 0 v₂) =
      1 - Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) := by
  rw [pdfHellingerSq_def]
  congr 1
  set vm : ℝ≥0 := ⟨2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂), by positivity⟩
  have hvm_ne : vm ≠ 0 := by
    intro h
    have h0 : 2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) = 0 := congrArg NNReal.toReal h
    have hpos : 0 < 2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) := by positivity
    linarith
  simp_rw [sqrt_gaussianPDFReal_mul_gaussianPDFReal hv₁ hv₂]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hvm_ne, mul_one]

/-! ### Appendix A: Kurtosis and Extremal Bounds of Two-Component Gaussian Mixtures -/

/-- For `0 ≤ p ≤ 1`, the two-component zero-mean Gaussian mixture measure
`p N(0, σ₁²) + (1 - p) N(0, σ₂²)` is a probability measure
(Appendix A, `\label{appendix:kurtosis_gaussian_mixture}`). -/
theorem isProbabilityMeasure_gaussianMixtureMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ₁Sq σ₂Sq : ℝ≥0) :
    IsProbabilityMeasure (gaussianMixtureMeasure p σ₁Sq σ₂Sq) where
  measure_univ := by
    rw [gaussianMixtureMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num

/-- For positive component variances `σ₁², σ₂² > 0` and `0 ≤ p ≤ 1`, the Gaussian mixture
measure has Lebesgue density `p f₁(x) + (1 - p) f₂(x)`
(Appendix A, `\label{appendix:kurtosis_gaussian_mixture}`). -/
theorem gaussianMixtureMeasure_eq_withDensity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ₁Sq σ₂Sq : ℝ≥0} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) :
    gaussianMixtureMeasure p σ₁Sq σ₂Sq =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianMixturePDF p σ₁Sq σ₂Sq x) := by
  rw [gaussianMixtureMeasure_def, gaussianReal_of_var_ne_zero 0 hσ₁.ne',
    gaussianReal_of_var_ne_zero 0 hσ₂.ne',
    ← withDensity_smul _ (measurable_gaussianPDF 0 σ₁Sq),
    ← withDensity_smul _ (measurable_gaussianPDF 0 σ₂Sq),
    ← withDensity_add_left ((measurable_gaussianPDF 0 σ₁Sq).const_smul _)]
  congr 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianMixturePDF_def]
  rw [ENNReal.ofReal_add (mul_nonneg hp0 (gaussianPDFReal_nonneg 0 σ₁Sq x))
      (mul_nonneg (sub_nonneg.mpr hp1) (gaussianPDFReal_nonneg 0 σ₂Sq x)),
    ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
  rfl

private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_pow two_ne_zero
  simpa only [id_eq, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs] using h

private lemma integrable_pow_four_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
  have heq : (fun x : ℝ ↦ ‖id x‖ ^ (4 : ℕ)) = fun x : ℝ ↦ x ^ 4 := by
    ext x
    simp only [id_eq, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  rwa [heq] at h

/-- Second moment `𝔼[X^2] = p σ₁² + (1 - p) σ₂²` of a two-component zero-mean Gaussian mixture
(Appendix A, Eq. 28). -/
theorem integral_sq_gaussianMixtureMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ₁Sq σ₂Sq : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianMixtureMeasure p σ₁Sq σ₂Sq) = p * (σ₁Sq : ℝ) + (1 - p) * (σ₂Sq : ℝ) := by
  rw [gaussianMixtureMeasure_def,
    integral_add_measure ((integrable_sq_gaussianReal_zero σ₁Sq).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_sq_gaussianReal_zero σ₂Sq).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    smul_eq_mul, smul_eq_mul,
    TauCeti.Probability.integral_sq_gaussianReal 0 σ₁Sq,
    TauCeti.Probability.integral_sq_gaussianReal 0 σ₂Sq]
  ring

/-- Fourth moment `𝔼[X^4] = 3 (p σ₁⁴ + (1 - p) σ₂⁴)` of a two-component zero-mean Gaussian
mixture (Appendix A, Eq. 29). -/
theorem integral_pow_four_gaussianMixtureMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ₁Sq σ₂Sq : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianMixtureMeasure p σ₁Sq σ₂Sq) =
      3 * (p * (σ₁Sq : ℝ) ^ 2 + (1 - p) * (σ₂Sq : ℝ) ^ 2) := by
  rw [gaussianMixtureMeasure_def,
    integral_add_measure
      ((integrable_pow_four_gaussianReal_zero σ₁Sq).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_pow_four_gaussianReal_zero σ₂Sq).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    smul_eq_mul, smul_eq_mul]
  have h1 : (∫ x, x ^ 4 ∂gaussianReal 0 σ₁Sq) = 3 * (σ₁Sq : ℝ) ^ 2 := by
    simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 σ₁Sq
  have h2 : (∫ x, x ^ 4 ∂gaussianReal 0 σ₂Sq) = 3 * (σ₂Sq : ℝ) ^ 2 := by
    simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 σ₂Sq
  rw [h1, h2]
  ring

/-- Closed-form kurtosis `K = 3 (p σ₁⁴ + (1 - p) σ₂⁴) / (p σ₁² + (1 - p) σ₂²)²` of a
two-component zero-mean Gaussian mixture (Appendix A, Eq. 30). -/
theorem kurtosis_gaussianMixtureMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ₁Sq σ₂Sq : ℝ≥0) :
    kurtosis id (gaussianMixtureMeasure p σ₁Sq σ₂Sq) =
      gaussianMixtureKurtosis p σ₁Sq σ₂Sq := by
  rw [kurtosis_def, gaussianMixtureKurtosis_def]
  simp only [id_eq]
  rw [integral_pow_four_gaussianMixtureMeasure hp0 hp1 σ₁Sq σ₂Sq,
    integral_sq_gaussianMixtureMeasure hp0 hp1 σ₁Sq σ₂Sq]

/-- Dimensionless variance-ratio form `K(p, c) = 3 (p c² + (1 - p)) / (p c + (1 - p))²` with
`c = σ₁² / σ₂²` for `σ₂² > 0` (Appendix A, Eq. 31 `\label{eq:kurtosis_wrt_p}`). -/
theorem gaussianMixtureKurtosis_eq_ratio (p σ₁Sq : ℝ) {σ₂Sq : ℝ} (hσ₂ : 0 < σ₂Sq) :
    gaussianMixtureKurtosis p σ₁Sq σ₂Sq =
      gaussianMixtureKurtosisRatio p (σ₁Sq / σ₂Sq) := by
  rw [gaussianMixtureKurtosis_def, gaussianMixtureKurtosisRatio_def]
  have hσ₂_ne : σ₂Sq ≠ 0 := hσ₂.ne'
  field_simp

private lemma mixture_denom_pos {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    0 < p * c + (1 - p) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · norm_num
  · linarith [mul_pos hp_pos hc]

/-- Excess kurtosis of a two-component zero-mean Gaussian mixture over the Gaussian baseline `3`:
`K(p, c) - 3 = 3 p (1 - p) (c - 1)² / (p c + (1 - p))²` (Appendix A). -/
theorem gaussianMixtureKurtosisRatio_sub_three {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) :
    gaussianMixtureKurtosisRatio p c - 3 =
      3 * p * (1 - p) * (c - 1) ^ 2 / (p * c + (1 - p)) ^ 2 := by
  rw [gaussianMixtureKurtosisRatio_def]
  have hd : p * c + (1 - p) ≠ 0 := (mixture_denom_pos hp0 hp1 hc).ne'
  field_simp
  ring

/-- Super-Gaussian lower bound `3 ≤ K(p, c)` for any two-component zero-mean Gaussian mixture
with `0 ≤ p ≤ 1` and variance ratio `c > 0` (Appendix A). -/
theorem three_le_gaussianMixtureKurtosisRatio {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) :
    3 ≤ gaussianMixtureKurtosisRatio p c := by
  have hsub := gaussianMixtureKurtosisRatio_sub_three hp0 hp1 hc
  have hnonneg : 0 ≤ 3 * p * (1 - p) * (c - 1) ^ 2 / (p * c + (1 - p)) ^ 2 := by
    have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  linarith

/-- Characterization of the Gaussian equality case `K(p, c) = 3`: for `0 ≤ p ≤ 1` and `c > 0`,
`K(p, c) = 3` holds if and only if `p = 0`, `p = 1`, or `c = 1` (Appendix A). -/
theorem gaussianMixtureKurtosisRatio_eq_three_iff {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) :
    gaussianMixtureKurtosisRatio p c = 3 ↔ p = 0 ∨ p = 1 ∨ c = 1 := by
  rw [← sub_eq_zero, gaussianMixtureKurtosisRatio_sub_three hp0 hp1 hc, div_eq_zero_iff]
  have hd : (p * c + (1 - p)) ^ 2 ≠ 0 := pow_ne_zero 2 (mixture_denom_pos hp0 hp1 hc).ne'
  simp only [hd, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq,
    not_false_eq_true, pow_eq_zero_iff, sub_eq_zero]
  tauto

private lemma gaussianMixtureKurtosisMax_sub_ratio {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) :
    gaussianMixtureKurtosisMax c - gaussianMixtureKurtosisRatio p c =
      3 * (c - 1) ^ 2 * (p * (c + 1) - 1) ^ 2 / (4 * c * (p * c + (1 - p)) ^ 2) := by
  rw [gaussianMixtureKurtosisMax_def, gaussianMixtureKurtosisRatio_def]
  have hc_ne : c ≠ 0 := hc.ne'
  have hd : p * c + (1 - p) ≠ 0 := (mixture_denom_pos hp0 hp1 hc).ne'
  rw [div_sub_div _ _ (by positivity) (pow_ne_zero 2 hd),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Extremal upper bound `K(p, c) ≤ K_max(c) = 3 (c + 1)² / (4 c)` for all `0 ≤ p ≤ 1` and
variance ratio `c > 0` (Section 4, Eq. 24; Appendix A, Eq. 33). -/
theorem gaussianMixtureKurtosisRatio_le_max {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) :
    gaussianMixtureKurtosisRatio p c ≤ gaussianMixtureKurtosisMax c := by
  have hsub := gaussianMixtureKurtosisMax_sub_ratio hp0 hp1 hc
  have hnonneg :
      0 ≤ 3 * (c - 1) ^ 2 * (p * (c + 1) - 1) ^ 2 / (4 * c * (p * c + (1 - p)) ^ 2) := by
    positivity
  linarith

/-- Achievement of the extremal kurtosis bound at `p_max = 1 / (c + 1)` for `c > 0`:
`K(1 / (c + 1), c) = K_max(c)` (Appendix A, Eqs. 32–33). -/
theorem gaussianMixtureKurtosisRatio_at_argmax {c : ℝ} (hc : 0 < c) :
    gaussianMixtureKurtosisRatio (1 / (c + 1)) c = gaussianMixtureKurtosisMax c := by
  have hp0 : 0 ≤ 1 / (c + 1) := by positivity
  have hp1 : 1 / (c + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsub := gaussianMixtureKurtosisMax_sub_ratio hp0 hp1 hc
  have hc1_ne : c + 1 ≠ 0 := by linarith
  have hzero : 1 / (c + 1) * (c + 1) - 1 = 0 := by field_simp; ring
  rw [hzero] at hsub
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at hsub
  linarith

/-- Uniqueness of the maximizer `p_max = 1 / (c + 1)` when `c ≠ 1`: for `0 ≤ p ≤ 1` and `c > 0`
with `c ≠ 1`, `K(p, c) = K_max(c)` if and only if `p = 1 / (c + 1)` (Appendix A, Eq. 32). -/
theorem gaussianMixtureKurtosisRatio_eq_max_iff {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hc1 : c ≠ 1) :
    gaussianMixtureKurtosisRatio p c = gaussianMixtureKurtosisMax c ↔ p = 1 / (c + 1) := by
  rw [eq_comm, ← sub_eq_zero, gaussianMixtureKurtosisMax_sub_ratio hp0 hp1 hc, div_eq_zero_iff]
  have hc_ne : c ≠ 0 := hc.ne'
  have hc1_pos : c + 1 ≠ 0 := by linarith
  have hd : p * c + (1 - p) ≠ 0 := (mixture_denom_pos hp0 hp1 hc).ne'
  have hdenom : 4 * c * (p * c + (1 - p)) ^ 2 ≠ 0 := by positivity
  have hc_sub : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  simp only [hdenom, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq,
    not_false_eq_true, pow_eq_zero_iff, hc_sub]
  constructor
  · intro h
    have h1 : p * (c + 1) = 1 := sub_eq_zero.mp h
    exact eq_div_of_mul_eq hc1_pos h1
  · intro hp
    rw [hp, div_mul_cancel₀ _ hc1_pos, sub_self]

/-! ### Appendix A Erratum Verification (`c = 10`, `p_max = 1 / 11` vs `10 / 11`) -/

/-- Exact evaluation at `c = 10` and the true maximizer `p_max = 1 / (10 + 1) = 1 / 11`,
yielding `K(1 / 11, 10) = 363 / 40 = K_max(10)` (Appendix A). -/
theorem gaussianMixtureKurtosisRatio_ten_at_true_argmax :
    gaussianMixtureKurtosisRatio (1 / 11) 10 = 363 / 40 ∧
      gaussianMixtureKurtosisMax 10 = 363 / 40 := by
  rw [gaussianMixtureKurtosisRatio_def, gaussianMixtureKurtosisMax_def]
  norm_num

/-- Counterexample refuting the typographical slip `p_max = 10 / 11` at `c = 10` in Appendix A:
`K(10 / 11, 10) = 33033 / 10201 ≠ 3 * (121 / 40)`. -/
theorem gaussianMixtureKurtosisRatio_ten_at_ten_elevenths_ne :
    gaussianMixtureKurtosisRatio (10 / 11) 10 = 33033 / 10201 ∧
      gaussianMixtureKurtosisRatio (10 / 11) 10 ≠ 3 * (121 / 40) := by
  rw [gaussianMixtureKurtosisRatio_def]
  norm_num

end Papers.arxiv_2501_10472
