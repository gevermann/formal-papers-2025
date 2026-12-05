module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Delong, Selim Gatti, Mario V.
   Wüthrich, "Calibration Bands for Mean Estimates within the Exponential Dispersion Family",
   arXiv:2503.18896, https://arxiv.org/abs/2503.18896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2503_18896.CalibrationBands
public import TauCeti.Probability.Quantile
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Moments.Determinacy

/-!
# Continuous EDF Calibration Bands (Gamma and Normal)

Reproductive Exponential Dispersion Family (EDF) calibration bands for the Gamma and Normal
families, closed-form single-observation bounds and simultaneous bands via Gamma and standard
Gaussian quantiles, inverse-standard-deviation alternative normal bands with homoscedastic
coincidence, and a rate-vs-scale Gamma quantile counterexample for `arXiv:2503.18896` under
standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2503.18896».gammaEDF`, `gammaEDF_singleLowerBound`, `gammaEDF_singleUpperBound`,
  `gammaEDF_calibrationLowerBand`, `gammaEDF_calibrationUpperBand`,
  `gammaEDF_calibrationBand_coverage`, `gammaEDF_scale_param_counterexample`.
* `Papers.«arxiv-2503.18896».normalEDF`, `normalEDF_singleLowerBound`,
  `normalEDF_singleUpperBound`, `normalEDF_calibrationLowerBand`, `normalEDF_calibrationUpperBand`,
  `normalEDF_calibrationBand_coverage`, `normalEDF_heteroscedastic_coverage`.
* `Papers.«arxiv-2503.18896».altNormalLowerBand`, `altNormalUpperBand`, `altNormalBand_coverage`,
  `altNormalLowerBand_const_eq`, `altNormalUpperBand_const_eq`.

## Source correspondence
* Section 5.2, Proposition 5.2, `\label{prop continuous distributions}`, `\label{L_i gamma}`,
  `\label{U_i gamma}`, `\label{L_i normal}`, `\label{U_i normal}` (lines 514–542, 1844–1884).
* Section 5.2, Remark 5.3, `\label{remark}` (lines 545–568).

## Formalization notes
* Section 5.1 (line 494) vs. Proposition 5.2, eqs. (5.8)–(5.9) (lines 521–528, 1851–1856) in
  `arXiv:2503.18896v2` (`Manuscript_ArXiv.tex`): line 494 defines $q_\Gamma(\delta; \gamma, c)$
  with *scale* parameter $c$, whereas eqs. (5.8)–(5.9) require $c = Z_{j:k}$ to be the **rate**
  parameter (`ProbabilityTheory.gammaMeasure γ c`), witnessed by
  `gammaEDF_scale_param_counterexample`.
-/

public section
namespace Papers.arxiv_2503_18896
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

private lemma eq_bot_of_forall_lt_coe {e : EReal} (h : ∀ r : ℝ, e < (r : EReal)) : e = ⊥ := by
  induction e using EReal.rec with
  | bot => rfl | coe r => exact absurd (h r) (lt_irrefl _) | top => exact absurd (h 0) not_top_lt
private lemma eq_top_of_forall_coe_lt {e : EReal} (h : ∀ r : ℝ, (r : EReal) < e) : e = ⊤ := by
  induction e using EReal.rec with
  | bot => exact absurd (h 0) not_lt_bot | coe r => exact absurd (h r) (lt_irrefl _) | top => rfl
private lemma delta_mem_Ioo_of_pos {α : ℝ} (hα : 1 - α ∈ Set.Ioo 0 1) {k : ℕ} (hk : 0 < k) :
    α / (2 * (k : ℝ)) ∈ Set.Ioo 0 1 :=
  have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  ⟨div_pos (by linarith [hα.2]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hα.1])⟩

/-! ### Reproductive Gamma Exponential Dispersion Family -/

/-- Reproductive Gamma EDF on `ℝ` with canonical domain `(-∞, 0)` and cumulant `θ ↦ -log (-θ)`. -/
noncomputable def gammaEDF : ExponentialDispersionFamily where
  domain := Set.Iio 0
  cumulant θ := -Real.log (-θ)
  indexSet := Set.Ioi 0
  baseMeasure w := ProbabilityTheory.gammaMeasure w w
  normalizer w y := w * y
  indexSet_nonempty := ⟨1, zero_lt_one⟩
  indexSet_pos _ hw := hw
  add_mem_indexSet _ _ hw₁ hw₂ := add_pos hw₁ hw₂
  sigmaFinite_baseMeasure _ _ := inferInstance
  measurable_normalizer _ _ := by fun_prop
  mem_domain_iff w hw θ := by
    have hw_pos : 0 < w := hw
    have heq : (fun y ↦ Real.exp (w * θ * y + w * y)) =
        fun y ↦ Real.exp ((w * (θ + 1)) * id y) := by ext y; simp only [id_eq]; ring_nf
    have hint := Set.ext_iff.mp
      (TauCeti.Probability.integrableExpSet_id_gammaMeasure hw_pos hw_pos) (w * (θ + 1))
    simp only [integrableExpSet, mem_ofPred_eq, mem_Iio] at hint ⊢
    rw [heq, hint]; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  integral_density_eq_one w hw θ hθ := by
    have hw_pos : 0 < w := hw; have hθ_neg : θ < 0 := hθ
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hw_pos hw_pos
      (by nlinarith : w * (θ + 1) < w)
    have hrew : (fun y ↦ Real.exp ((y * θ - -Real.log (-θ)) * w + w * y)) =
        fun y ↦ Real.exp (w * Real.log (-θ)) * Real.exp ((w * (θ + 1)) * id y) := by
      ext y; rw [id_eq, ← Real.exp_add]; congr 1; ring
    rw [hrew, integral_const_mul]
    change Real.exp (w * Real.log (-θ)) * mgf id (gammaMeasure w w) (w * (θ + 1)) = 1
    rw [hmgf, mul_div_cancel_left₀ _ hw_pos.ne', show 1 - (θ + 1) = -θ by ring,
      Real.rpow_def_of_pos (neg_pos.mpr hθ_neg), ← Real.exp_add,
      show w * Real.log (-θ) + Real.log (-θ) * -w = 0 by ring, Real.exp_zero]

@[simp, grind =] lemma gammaEDF_domain : gammaEDF.domain = Set.Iio 0 := by rfl
@[simp, grind =] lemma gammaEDF_cumulant (θ : ℝ) : gammaEDF.cumulant θ = -Real.log (-θ) := by rfl
@[simp, grind =] lemma gammaEDF_indexSet : gammaEDF.indexSet = Set.Ioi 0 := by rfl
@[simp, grind =] lemma gammaEDF_baseMeasure (w : ℝ) :
    gammaEDF.baseMeasure w = ProbabilityTheory.gammaMeasure w w := by rfl
@[simp, grind =] lemma gammaEDF_normalizer (w y : ℝ) : gammaEDF.normalizer w y = w * y := by rfl
private lemma deriv_gammaEDF_cumulant {θ : ℝ} (hθ : θ < 0) :
    deriv gammaEDF.cumulant θ = -1 / θ := by
  have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log (-x)) (-((-1) / (-θ))) θ :=
    (((hasDerivAt_id θ).neg).log (neg_pos.mpr hθ).ne').neg
  rw [neg_div_neg_eq, ← neg_div] at hlog; exact hlog.deriv
private lemma iteratedDeriv_two_gammaEDF_cumulant {θ : ℝ} (hθ : θ < 0) :
    iteratedDeriv 2 gammaEDF.cumulant θ = 1 / θ ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv gammaEDF.cumulant =ᶠ[𝓝 θ] fun x ↦ -x⁻¹ := by
    filter_upwards [Iio_mem_nhds hθ] with x hx; rw [deriv_gammaEDF_cumulant hx, neg_div, one_div]
  have hd : HasDerivAt (fun x : ℝ ↦ -x⁻¹) (-(-(θ ^ 2)⁻¹)) θ := (hasDerivAt_inv hθ.ne).fun_neg
  rw [heq.deriv_eq, hd.deriv, neg_neg, one_div]
/-- `gammaEDF` satisfies `ExponentialDispersionFamily.IsNondegenerate`. -/
theorem gammaEDF_isNondegenerate : gammaEDF.IsNondegenerate := by
  rw [ExponentialDispersionFamily.isNondegenerate_iff, gammaEDF_domain, interior_Iio]
  refine ⟨⟨-1, by norm_num⟩, fun w hw c hc ↦ ?_⟩
  have hw_pos : 0 < w := hw; have := isProbabilityMeasure_gammaMeasure hw_pos hw_pos
  rw [gammaEDF_baseMeasure] at hc
  have hadd := measure_add_measure_compl (μ := gammaMeasure w w) (measurableSet_singleton c)
  rw [measure_singleton, zero_add, measure_univ, hc] at hadd; exact zero_ne_one hadd
/-- The mean space of `gammaEDF` is `(0, ∞)`. -/
theorem gammaEDF_meanSpace : gammaEDF.meanSpace = Set.Ioi 0 := by
  ext μ; rw [ExponentialDispersionFamily.mem_meanSpace_iff, gammaEDF_domain, interior_Iio]
  refine ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ ?_, fun hμ ↦ ⟨-1 / μ, div_neg_of_neg_of_pos neg_one_lt_zero hμ, ?_⟩⟩
  · rw [deriv_gammaEDF_cumulant hθ]; exact div_pos_of_neg_of_neg neg_one_lt_zero hθ
  · rw [deriv_gammaEDF_cumulant (div_neg_of_neg_of_pos neg_one_lt_zero hμ)]; field_simp
/-- The lower endpoint of `gammaEDF.meanSpace` in `EReal` is `0`. -/
@[simp, grind =] theorem gammaEDF_meanInf : gammaEDF.meanInf = 0 := by
  rw [ExponentialDispersionFamily.meanInf_def, gammaEDF_meanSpace]
  refine le_antisymm ?_ (le_sInf fun _ ⟨μ, hμ, h⟩ ↦ h ▸ EReal.coe_nonneg.mpr (le_of_lt hμ))
  induction h : sInf (Real.toEReal '' Set.Ioi 0) using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h ▸ sInf_le (mem_image_of_mem _ one_pos)) (EReal.coe_lt_top 1).not_ge
  | coe r => exact EReal.coe_nonpos.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.mp (h ▸ sInf_le (mem_image_of_mem Real.toEReal hε))])
/-- The upper endpoint of `gammaEDF.meanSpace` in `EReal` is `⊤`. -/
@[simp, grind =] theorem gammaEDF_meanSup : gammaEDF.meanSup = ⊤ := by
  rw [ExponentialDispersionFamily.meanSup_def, gammaEDF_meanSpace]
  exact eq_top_of_forall_coe_lt fun r ↦
    (EReal.coe_lt_coe_iff.mpr ((le_max_left r 0).trans_lt (lt_add_one _))).trans_le
      (le_sSup (mem_image_of_mem _ (by simp only [mem_Ioi]; positivity)))
/-- Canonical link evaluation for `gammaEDF`: `h(μ) = -1 / μ` for `0 < μ`. -/
@[simp, grind =] theorem gammaEDF_canonicalLink_apply {μ : ℝ} (hμ : 0 < μ) :
    gammaEDF.canonicalLink μ = -1 / μ := by
  have hθ : -1 / μ ∈ interior gammaEDF.domain := by
    rw [gammaEDF_domain, interior_Iio]; exact div_neg_of_neg_of_pos neg_one_lt_zero hμ
  have hd : deriv gammaEDF.cumulant (-1 / μ) = μ := by
    rw [deriv_gammaEDF_cumulant (div_neg_of_neg_of_pos neg_one_lt_zero hμ)]; field_simp
  rw [← hd, gammaEDF.canonicalLink_deriv_cumulant gammaEDF_isNondegenerate hθ, hd]
/-- Variance function evaluation for `gammaEDF`: `V(μ) = μ ^ 2` for `0 < μ`. -/
@[simp, grind =] theorem gammaEDF_varianceFun_apply {μ : ℝ} (hμ : 0 < μ) :
    gammaEDF.varianceFun μ = μ ^ 2 := by
  rw [ExponentialDispersionFamily.varianceFun_def, gammaEDF_canonicalLink_apply hμ,
    iteratedDeriv_two_gammaEDF_cumulant (div_neg_of_neg_of_pos neg_one_lt_zero hμ)]; field_simp
/-- Identification of `gammaEDF.edfMeasure θ v φ` with `gammaMeasure (v / φ) (-(v / φ) * θ)`. -/
theorem gammaEDF_edfMeasure_eq_gammaMeasure {θ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hθ : θ < 0) :
    gammaEDF.edfMeasure θ v φ = ProbabilityTheory.gammaMeasure (v / φ) (-(v / φ) * θ) := by
  set w := v / φ; have hw : 0 < w := div_pos hv hφ
  set r := -w * θ; have hr : 0 < r := by simp only [r]; nlinarith
  have hw_mem : v / φ ∈ gammaEDF.indexSet := hw
  have hθ_int : θ ∈ interior gammaEDF.domain := by simpa [gammaEDF_domain, interior_Iio] using hθ
  have := gammaEDF.isProbabilityMeasure_edfMeasure hw_mem (interior_subset hθ_int)
  have := isProbabilityMeasure_gammaMeasure hw hr
  refine TauCeti.Measure.ext_of_mgf
    (gammaEDF.zero_mem_interior_integrableExpSet_edfMeasure hw_mem hθ_int) ?_
  filter_upwards [Iio_mem_nhds hr] with t ht
  have ht_lt : t < r := ht
  have hdom : θ + (φ / v) * t < 0 := by
    rw [show θ + (φ / v) * t = -(r - t) / w by simp only [r, w]; field_simp; ring]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ht_lt)) hw
  have h1mr : 0 < 1 - t / r := by rw [sub_pos, div_lt_one hr]; exact ht_lt
  rw [gammaEDF.mgf_id_edfMeasure hw_mem hθ hdom,
    TauCeti.Probability.mgf_id_gammaMeasure hw hr ht_lt, gammaEDF_cumulant, gammaEDF_cumulant,
    show -(θ + (φ / v) * t) = (-θ) * (1 - t / r) by simp only [r, w]; field_simp [hθ.ne]; ring,
    Real.log_mul (neg_pos.mpr hθ).ne' h1mr.ne', Real.rpow_def_of_pos h1mr]
  congr 1; simp only [w]; ring
/-- Mean-parameterized bridge: `gammaEDF.edfMeasure (gammaEDF.canonicalLink μ) v φ` has shape
`v / φ` and rate `v / (φ * μ)`. -/
theorem gammaEDF_edfMeasure_canonicalLink {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ) :
    gammaEDF.edfMeasure (gammaEDF.canonicalLink μ) v φ =
      ProbabilityTheory.gammaMeasure (v / φ) (v / (φ * μ)) := by
  rw [gammaEDF_canonicalLink_apply hμ,
    gammaEDF_edfMeasure_eq_gammaMeasure hv hφ (div_neg_of_neg_of_pos neg_one_lt_zero hμ)]
  congr 1; field_simp
private lemma gammaEDF_edfCdf_and_leftCdf {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ)
    (y : ℝ) :
    gammaEDF.edfCdf (gammaEDF.canonicalLink μ) v φ y =
      TauCeti.regularizedGamma (v / φ) ((v / (φ * μ)) * y) ∧
    gammaEDF.edfLeftCdf (gammaEDF.canonicalLink μ) v φ y =
      TauCeti.regularizedGamma (v / φ) ((v / (φ * μ)) * y) := by
  have ha := div_pos hv hφ; have hr := div_pos hv (mul_pos hφ hμ)
  have := isProbabilityMeasure_gammaMeasure ha hr
  exact ⟨by rw [ExponentialDispersionFamily.edfCdf_def, gammaEDF_edfMeasure_canonicalLink hv hφ hμ,
      TauCeti.Probability.cdf_gammaMeasure_eq ha hr],
    by rw [ExponentialDispersionFamily.edfLeftCdf_def, gammaEDF_edfMeasure_canonicalLink hv hφ hμ,
      measureReal_congr Iio_ae_eq_Iic, TauCeti.Probability.measureReal_Iic_gammaMeasure ha hr]⟩
/-- Closed-form single-observation lower bound for `gammaEDF` across all `y : ℝ`. -/
theorem gammaEDF_singleLowerBound {δ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1)
    (y : ℝ) : gammaEDF.singleLowerBound δ y v φ =
      ((if 0 < y then (v / φ) / (ProbabilityTheory.gammaMeasure (v / φ) y).quantile (1 - δ)
        else 0 : ℝ) : EReal) := by
  have ha := div_pos hv hφ; have h1δ : 1 - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  by_cases hy : 0 < y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    set q := (ProbabilityTheory.gammaMeasure (v / φ) y).quantile (1 - δ)
    have hq_eq : q = TauCeti.inverseRegularizedGamma (v / φ) (1 - δ) / y :=
      TauCeti.Probability.quantile_gammaMeasure ha hy
    have hq_pos : 0 < q := hq_eq ▸ div_pos (TauCeti.inverseRegularizedGamma_pos ha h1δ) hy
    refine gammaEDF.singleLowerBound_eq_coe_of_mem_of_inter_Ici
      (by rw [gammaEDF_meanSpace]; exact div_pos ha hq_pos) ?_
    ext μ; simp only [mem_sep_iff, mem_inter_iff, mem_Ici, and_congr_right_iff]; intro hμ
    have hμ_pos : 0 < μ := by rwa [gammaEDF_meanSpace] at hμ
    rw [(gammaEDF_edfCdf_and_leftCdf hv hφ hμ_pos y).2, ← not_lt,
      ← TauCeti.inverseRegularizedGamma_lt_iff ha h1δ, not_lt,
      show (v / (φ * μ)) * y = ((v / φ) / μ) * y by field_simp,
      ← le_div_iff₀ hy, ← hq_eq, div_le_iff₀ hμ_pos, div_le_iff₀ hq_pos, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, EReal.coe_zero, ← gammaEDF_meanInf]
    refine gammaEDF.singleLowerBound_eq_meanInf_of_forall ⟨-1, by simp⟩ fun μ hμ ↦ ?_
    have hμ_pos : 0 < μ := by rwa [gammaEDF_meanSpace] at hμ
    rw [(gammaEDF_edfCdf_and_leftCdf hv hφ hμ_pos y).2,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
        (mul_nonpos_of_nonneg_of_nonpos (div_pos hv (mul_pos hφ hμ_pos)).le (not_lt.mp hy))]
    exact h1δ.1.le
/-- Closed-form single-observation upper bound for `gammaEDF` across all `y : ℝ`. -/
theorem gammaEDF_singleUpperBound {δ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1)
    (y : ℝ) : gammaEDF.singleUpperBound δ y v φ =
      ((if 0 < y then (v / φ) / (ProbabilityTheory.gammaMeasure (v / φ) y).quantile δ
        else 0 : ℝ) : EReal) := by
  have ha := div_pos hv hφ
  by_cases hy : 0 < y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    set q := (ProbabilityTheory.gammaMeasure (v / φ) y).quantile δ
    have hq_eq : q = TauCeti.inverseRegularizedGamma (v / φ) δ / y :=
      TauCeti.Probability.quantile_gammaMeasure ha hy
    have hq_pos : 0 < q := hq_eq ▸ div_pos (TauCeti.inverseRegularizedGamma_pos ha hδ) hy
    refine gammaEDF.singleUpperBound_eq_coe_of_mem_of_inter_Iic
      (by rw [gammaEDF_meanSpace]; exact div_pos ha hq_pos) ?_
    ext μ; simp only [mem_sep_iff, mem_inter_iff, mem_Iic, and_congr_right_iff]; intro hμ
    have hμ_pos : 0 < μ := by rwa [gammaEDF_meanSpace] at hμ
    rw [(gammaEDF_edfCdf_and_leftCdf hv hφ hμ_pos y).1,
      ← TauCeti.inverseRegularizedGamma_le_iff ha hδ,
      show (v / (φ * μ)) * y = ((v / φ) / μ) * y by field_simp,
      ← div_le_iff₀ hy, ← hq_eq, le_div_iff₀ hμ_pos, le_div_iff₀ hq_pos, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, EReal.coe_zero, ← gammaEDF_meanInf]
    refine gammaEDF.singleUpperBound_eq_meanInf_of_empty (eq_empty_of_forall_notMem fun μ hμ ↦ ?_)
    have hμ_pos : 0 < μ := by simpa [gammaEDF_meanSpace] using hμ.1
    have h0 := hμ.2
    rw [(gammaEDF_edfCdf_and_leftCdf hv hφ hμ_pos y).1,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
        (mul_nonpos_of_nonneg_of_nonpos (div_pos hv (mul_pos hφ hμ_pos)).le (not_lt.mp hy))] at h0
    exact not_le_of_gt hδ.1 h0
/-- Explicit closed-form Gamma lower calibration band over any ordered pair set `J`. -/
theorem gammaEDF_calibrationLowerBand {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r : Fin n → ℝ) {v : Fin n → ℝ} (hv : ∀ m, 0 < v m) (y : Fin n → ℝ)
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    gammaEDF.calibrationLowerBand J r v y φ α i = (0 : EReal) ⊔
      (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦ ((if 0 < weightedPartialMean v y p.1 p.2 then
        (aggVolume v p.1 p.2 / φ) / (ProbabilityTheory.gammaMeasure (aggVolume v p.1 p.2 / φ)
          (weightedPartialMean v y p.1 p.2)).quantile (1 - α / (2 * (J.card : ℝ)))
        else 0 : ℝ) : EReal) := by
  rw [ExponentialDispersionFamily.calibrationLowerBand_def,
    ExponentialDispersionFamily.lowerBandAtDelta_def, gammaEDF_meanInf]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  · exact congrArg ((0 : EReal) ⊔ ·) <| Finset.sup_congr rfl fun p hp ↦ gammaEDF_singleLowerBound
      (aggVolume_pos (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) fun m _ ↦ hv m)
      hφ (delta_mem_Ioo_of_pos hα hJne.card_pos) _
/-- Explicit closed-form Gamma upper calibration band over any ordered pair set `J`. -/
theorem gammaEDF_calibrationUpperBand {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r : Fin n → ℝ) {v : Fin n → ℝ} (hv : ∀ m, 0 < v m) (y : Fin n → ℝ)
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    gammaEDF.calibrationUpperBand J r v y φ α i =
      (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦ ((if 0 < weightedPartialMean v y p.1 p.2 then
        (aggVolume v p.1 p.2 / φ) / (ProbabilityTheory.gammaMeasure (aggVolume v p.1 p.2 / φ)
          (weightedPartialMean v y p.1 p.2)).quantile (α / (2 * (J.card : ℝ)))
        else 0 : ℝ) : EReal) := by
  rw [ExponentialDispersionFamily.calibrationUpperBand_def,
    ExponentialDispersionFamily.upperBandAtDelta_def, gammaEDF_meanSup, top_inf_eq]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  · exact Finset.inf_congr rfl fun p hp ↦ gammaEDF_singleUpperBound
      (aggVolume_pos (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) fun m _ ↦ hv m)
      hφ (delta_mem_Ioo_of_pos hα hJne.card_pos) _

/-- Simultaneous `1 - α` coverage of Gamma calibration bands for independent Gamma responses. -/
theorem gammaEDF_calibrationBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {μ v : Fin n → ℝ} {φ α : ℝ}
    (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (hv : ∀ i, 0 < v i) (hμ : ∀ i, 0 < μ i)
    (hmono : Monotone μ) {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (ProbabilityTheory.gammaMeasure (v i / φ) (v i / (φ * μ i))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      gammaEDF.calibrationLowerBand J μ v (fun m ↦ Y m ω) φ α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤ gammaEDF.calibrationUpperBand J μ v (fun m ↦ Y m ω) φ α i} := by
  have hμ_mem : ∀ i, μ i ∈ gammaEDF.meanSpace := fun i ↦ by rw [gammaEDF_meanSpace]; exact hμ i
  have hθ : ∀ i, gammaEDF.canonicalLink (μ i) ∈ interior gammaEDF.domain :=
    fun i ↦ gammaEDF.canonicalLink_mem_interior (hμ_mem i)
  have hw : ∀ i, v i / φ ∈ gammaEDF.indexSet := fun i ↦ div_pos (hv i) hφ
  have hr : ∀ ⦃a b : Fin n⦄, μ a ≤ μ b →
      gammaEDF.canonicalLink (μ a) ≤ gammaEDF.canonicalLink (μ b) := fun a b hab ↦
    (gammaEDF.strictMonoOn_canonicalLink gammaEDF_isNondegenerate).monotoneOn
      (hμ_mem a) (hμ_mem b) hab
  have hlaw_edf : ∀ i,
      HasLaw (Y i) (gammaEDF.edfMeasure (gammaEDF.canonicalLink (μ i)) (v i) φ) P :=
    fun i ↦ (gammaEDF_edfMeasure_canonicalLink (hv i) hφ (hμ i)).symm ▸ hlaw i
  have hmean : ∀ i, ∫ x, Y i x ∂P = μ i := fun i ↦
    (gammaEDF.integral_of_hasLaw_edfMeasure (hlaw_edf i) (hw i) (hθ i)).trans
      (gammaEDF.deriv_cumulant_canonicalLink (hμ_mem i))
  simpa only [hmean] using gammaEDF.calibrationBand_coverage_of_ranking gammaEDF_isNondegenerate
    hJ hφ hα hw hθ (fun _ _ hab ↦ hr (hmono hab)) hr hindep hlaw_edf

/-- Counterexample showing that interpreting the second argument of `q_Γ` as a scale parameter `c`
(rate `1 / c`) violates `gammaEDF.singleLowerBound` and nominal `1 - α = 1 / 2` coverage. -/
theorem gammaEDF_scale_param_counterexample :
    gammaEDF.singleLowerBound (1 / 4) 2 1 1 ≠
      ((1 / (ProbabilityTheory.gammaMeasure 1 (1 / 2)).quantile (3 / 4) : ℝ) : EReal) ∧
    (ProbabilityTheory.gammaMeasure 1 (1 / 10)).real
      {y : ℝ | 0 < y ∧ 1 / (ProbabilityTheory.gammaMeasure 1 (1 / y)).quantile (3 / 4) ≤ 10 ∧
        10 ≤ 1 / (ProbabilityTheory.gammaMeasure 1 (1 / y)).quantile (1 / 4)} < 1 / 2 := by
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  constructor
  · rw [gammaEDF_singleLowerBound one_pos one_pos h14 2]
    norm_num only [div_one, Nat.ofNat_pos, ↓reduceIte, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    intro heq; have hreal := EReal.coe_eq_coe_iff.mp heq
    rw [TauCeti.Probability.quantile_gammaMeasure one_pos (by norm_num : (0 : ℝ) < 2),
      TauCeti.Probability.quantile_gammaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 2),
      TauCeti.inverseRegularizedGamma_one h34] at hreal
    have hne : -Real.log (1 - (3 / 4 : ℝ)) ≠ 0 :=
      (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).ne'
    field_simp [hne] at hreal; linarith
  · have := isProbabilityMeasure_gammaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 10)
    have hlog_ge : (1 / 4 : ℝ) ≤ -Real.log (1 - 1 / 4) := by
      have h1 := Real.log_le_log (by norm_num)
        (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)))
      rw [Real.log_exp] at h1; norm_num at h1 ⊢; linarith
    have hsub : {y : ℝ | 0 < y ∧
        1 / (ProbabilityTheory.gammaMeasure 1 (1 / y)).quantile (3 / 4) ≤ 10 ∧
        10 ≤ 1 / (ProbabilityTheory.gammaMeasure 1 (1 / y)).quantile (1 / 4)} ⊆
        Set.Iic (2 / 5 : ℝ) := by
      rintro y ⟨hy, _, hup⟩
      have hq : (ProbabilityTheory.gammaMeasure 1 (1 / y)).quantile (1 / 4) =
          -Real.log (1 - 1 / 4) * y := by
        rw [TauCeti.Probability.quantile_gammaMeasure one_pos (one_div_pos.mpr hy),
          TauCeti.inverseRegularizedGamma_one h14]; field_simp [hy.ne']
      rw [hq, le_div_iff₀ (mul_pos (by linarith) hy)] at hup; rw [mem_Iic]; nlinarith
    have hle := measureReal_mono (μ := ProbabilityTheory.gammaMeasure 1 (1 / 10)) hsub
    rw [TauCeti.Probability.measureReal_Iic_gammaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 10),
      show (1 / 10 : ℝ) * (2 / 5) = 1 / 25 by norm_num,
      TauCeti.regularizedGamma_one (by norm_num : (0 : ℝ) ≤ 1 / 25)] at hle
    linarith [Real.add_one_le_exp (-(1 / 25 : ℝ))]

/-! ### Reproductive Normal Exponential Dispersion Family & Heteroscedastic Remarks -/

/-- Reproductive Normal EDF on `ℝ` with canonical domain `ℝ` and cumulant `θ ↦ θ ^ 2 / 2`. -/
noncomputable def normalEDF : ExponentialDispersionFamily where
  domain := Set.univ
  cumulant θ := θ ^ 2 / 2
  indexSet := Set.Ioi 0
  baseMeasure w := ProbabilityTheory.gaussianReal 0 (1 / w).toNNReal
  normalizer _ _ := 0
  indexSet_nonempty := ⟨1, zero_lt_one⟩
  indexSet_pos _ hw := hw
  add_mem_indexSet _ _ hw₁ hw₂ := add_pos hw₁ hw₂
  sigmaFinite_baseMeasure _ _ := inferInstance
  measurable_normalizer _ _ := measurable_const
  mem_domain_iff w _ θ := by simp [integrable_exp_mul_gaussianReal (w * θ)]
  integral_density_eq_one w hw θ _ := by
    have hw_pos : 0 < w := hw
    have hrew : (fun y ↦ Real.exp ((y * θ - θ ^ 2 / 2) * w + 0)) =
        fun y ↦ Real.exp (-(w * θ ^ 2 / 2)) * Real.exp ((w * θ) * id y) := by
      ext y; rw [id_eq, ← Real.exp_add]; congr 1; ring
    rw [hrew, integral_const_mul]
    change Real.exp (-(w * θ ^ 2 / 2)) * mgf id (gaussianReal 0 (1 / w).toNNReal) (w * θ) = 1
    rw [mgf_id_gaussianReal]; dsimp only
    rw [Real.coe_toNNReal _ (one_div_pos.mpr hw_pos).le, ← Real.exp_add,
      show -(w * θ ^ 2 / 2) + (0 * (w * θ) + 1 / w * (w * θ) ^ 2 / 2) = 0 by
        field_simp [hw_pos.ne']; ring, Real.exp_zero]

@[simp, grind =] lemma normalEDF_domain : normalEDF.domain = Set.univ := by rfl
@[simp, grind =] lemma normalEDF_cumulant (θ : ℝ) : normalEDF.cumulant θ = θ ^ 2 / 2 := by rfl
@[simp, grind =] lemma normalEDF_indexSet : normalEDF.indexSet = Set.Ioi 0 := by rfl
@[simp, grind =] lemma normalEDF_baseMeasure (w : ℝ) :
    normalEDF.baseMeasure w = ProbabilityTheory.gaussianReal 0 (1 / w).toNNReal := by rfl
@[simp, grind =] lemma normalEDF_normalizer (w y : ℝ) : normalEDF.normalizer w y = 0 := by rfl
private lemma deriv_normalEDF_cumulant (θ : ℝ) : deriv normalEDF.cumulant θ = θ := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * θ ^ (2 - 1) * 1) / 2) θ :=
    ((hasDerivAt_id θ).pow 2).div_const 2
  change deriv (fun x : ℝ ↦ x ^ 2 / 2) θ = θ; rw [hd.deriv]; ring
private lemma iteratedDeriv_two_normalEDF_cumulant (θ : ℝ) :
    iteratedDeriv 2 normalEDF.cumulant θ = 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_normalEDF_cumulant, deriv_id'']
/-- `normalEDF` satisfies `ExponentialDispersionFamily.IsNondegenerate`. -/
theorem normalEDF_isNondegenerate : normalEDF.IsNondegenerate := by
  rw [ExponentialDispersionFamily.isNondegenerate_iff, normalEDF_domain, interior_univ]
  refine ⟨⟨0, mem_univ 0⟩, fun w hw c hc ↦ ?_⟩
  have hv_ne : (1 / w).toNNReal ≠ 0 :=
    fun h0 ↦ by linarith [Real.toNNReal_eq_zero.mp h0, one_div_pos.mpr (hw : 0 < w)]
  have := nullSingletonClass_gaussianReal (μ := 0) hv_ne; rw [normalEDF_baseMeasure] at hc
  have hadd := measure_add_measure_compl (μ := gaussianReal 0 (1 / w).toNNReal)
    (measurableSet_singleton c)
  rw [measure_singleton, zero_add, measure_univ, hc] at hadd; exact zero_ne_one hadd
/-- The mean space of `normalEDF` is `Set.univ`. -/
@[simp, grind =] theorem normalEDF_meanSpace : normalEDF.meanSpace = Set.univ := by
  ext μ; simp [ExponentialDispersionFamily.mem_meanSpace_iff, deriv_normalEDF_cumulant]
/-- The lower endpoint of `normalEDF.meanSpace` in `EReal` is `⊥`. -/
@[simp, grind =] theorem normalEDF_meanInf : normalEDF.meanInf = ⊥ := by
  rw [ExponentialDispersionFamily.meanInf_def, normalEDF_meanSpace]
  exact eq_bot_of_forall_lt_coe fun r ↦ (sInf_le (mem_image_of_mem _ (mem_univ (r - 1)))).trans_lt
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
/-- The upper endpoint of `normalEDF.meanSpace` in `EReal` is `⊤`. -/
@[simp, grind =] theorem normalEDF_meanSup : normalEDF.meanSup = ⊤ := by
  rw [ExponentialDispersionFamily.meanSup_def, normalEDF_meanSpace]
  exact eq_top_of_forall_coe_lt fun r ↦ (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).trans_le
    (le_sSup (mem_image_of_mem _ (mem_univ (r + 1))))
/-- Canonical link evaluation for `normalEDF`: `h(μ) = μ` for all `μ : ℝ`. -/
@[simp, grind =] theorem normalEDF_canonicalLink_apply (μ : ℝ) :
    normalEDF.canonicalLink μ = μ := by
  have hd : deriv normalEDF.cumulant μ = μ := deriv_normalEDF_cumulant μ
  rw [← hd, normalEDF.canonicalLink_deriv_cumulant normalEDF_isNondegenerate (by simp), hd]
/-- Variance function evaluation for `normalEDF`: `V(μ) = 1` for all `μ : ℝ`. -/
@[simp, grind =] theorem normalEDF_varianceFun_apply (μ : ℝ) : normalEDF.varianceFun μ = 1 := by
  rw [ExponentialDispersionFamily.varianceFun_def, normalEDF_canonicalLink_apply,
    iteratedDeriv_two_normalEDF_cumulant]
/-- Identification of `normalEDF.edfMeasure θ v φ` with `gaussianReal θ (NNReal.mk (φ / v) ...)`. -/
theorem normalEDF_edfMeasure_eq_gaussianReal {θ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) :
    normalEDF.edfMeasure θ v φ =
      ProbabilityTheory.gaussianReal θ (NNReal.mk (φ / v) (div_pos hφ hv).le) := by
  have hw_mem : v / φ ∈ normalEDF.indexSet := div_pos hv hφ
  have := normalEDF.isProbabilityMeasure_edfMeasure hw_mem (mem_univ θ)
  refine TauCeti.Measure.ext_of_mgf
    (normalEDF.zero_mem_interior_integrableExpSet_edfMeasure hw_mem (by simp))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [normalEDF.mgf_id_edfMeasure hw_mem (mem_univ θ) (mem_univ _), mgf_id_gaussianReal]
  simp only [normalEDF_cumulant, NNReal.coe_mk]; congr 1; field_simp [hv.ne', hφ.ne']; ring
/-- Standard Gaussian quantile reflection identity: `Φ⁻¹(1 - δ) = -Φ⁻¹(δ)` for `δ ∈ (0, 1)`. -/
theorem quantile_gaussianReal_one_sub {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) =
      -(ProbabilityTheory.gaussianReal 0 1).quantile δ := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩,
    TauCeti.Probability.quantile_gaussianReal_zero_one hδ,
    show 2 * (1 - δ) - 1 = -(2 * δ - 1) by ring, Real.erfInv_neg, mul_neg]
private lemma cdf_gaussianReal_div_eq {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ (NNReal.mk (φ / v) (div_pos hφ hv).le))
      y = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (√(v / φ) * (y - μ)) := by
  have hvnn : NNReal.mk (φ / v) (div_pos hφ hv).le ≠ 0 :=
    fun h0 ↦ (div_pos hφ hv).ne' (congrArg NNReal.toReal h0)
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hvnn y]; congr 1
  rw [NNReal.coe_mk, Real.sqrt_div hφ.le v, Real.sqrt_div hv.le φ]
  field_simp [(Real.sqrt_pos.mpr hv).ne', (Real.sqrt_pos.mpr hφ).ne']
/-- Closed-form single-observation lower bound for `normalEDF`. -/
theorem normalEDF_singleLowerBound {δ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1)
    (y : ℝ) : normalEDF.singleLowerBound δ y v φ =
      ((y - (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) / √(v / φ) : ℝ) : EReal) := by
  have h1δ : 1 - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  have hs : 0 < √(v / φ) := Real.sqrt_pos.mpr (div_pos hv hφ)
  have hcont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn
    (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1)
  refine normalEDF.singleLowerBound_eq_coe_of_mem_of_inter_Ici (by simp) ?_
  ext μ; simp only [normalEDF_meanSpace, mem_univ, true_and, mem_inter_iff, mem_Ici, mem_ofPred_eq]
  have hvnn : NNReal.mk (φ / v) (div_pos hφ hv).le ≠ 0 :=
    fun h0 ↦ (div_pos hφ hv).ne' (congrArg NNReal.toReal h0)
  have := nullSingletonClass_gaussianReal (μ := μ) hvnn
  rw [ExponentialDispersionFamily.edfLeftCdf_def, normalEDF_canonicalLink_apply,
    normalEDF_edfMeasure_eq_gaussianReal hv hφ, measureReal_congr Iio_ae_eq_Iic,
    ← ProbabilityTheory.cdf_eq_real, cdf_gaussianReal_div_eq hv hφ y, ← not_lt,
    ← Measure.quantile_lt_iff (gaussianReal 0 1) hcont hmono h1δ.1 h1δ.2, not_lt,
    mul_comm √(v / φ), ← le_div_iff₀ hs, sub_le_comm]
/-- Closed-form single-observation upper bound for `normalEDF`. -/
theorem normalEDF_singleUpperBound {δ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1)
    (y : ℝ) : normalEDF.singleUpperBound δ y v φ =
      ((y - (ProbabilityTheory.gaussianReal 0 1).quantile δ / √(v / φ) : ℝ) : EReal) := by
  have hs : 0 < √(v / φ) := Real.sqrt_pos.mpr (div_pos hv hφ)
  refine normalEDF.singleUpperBound_eq_coe_of_mem_of_inter_Iic (by simp) ?_
  ext μ; simp only [normalEDF_meanSpace, mem_univ, true_and, mem_inter_iff, mem_Iic, mem_ofPred_eq]
  rw [ExponentialDispersionFamily.edfCdf_def, normalEDF_canonicalLink_apply,
    normalEDF_edfMeasure_eq_gaussianReal hv hφ, cdf_gaussianReal_div_eq hv hφ y,
    ← Measure.quantile_le_iff (gaussianReal 0 1) hδ.1 hδ.2,
    mul_comm √(v / φ), ← div_le_iff₀ hs, le_sub_comm]
/-- Explicit closed-form Normal lower calibration band over any ordered pair set `J`. -/
theorem normalEDF_calibrationLowerBand {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r : Fin n → ℝ) {v : Fin n → ℝ} (hv : ∀ m, 0 < v m) (y : Fin n → ℝ)
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationLowerBand J r v y φ α i = (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
      ((weightedPartialMean v y p.1 p.2 - (ProbabilityTheory.gaussianReal 0 1).quantile
        (1 - α / (2 * (J.card : ℝ))) / √(aggVolume v p.1 p.2 / φ) : ℝ) : EReal) := by
  rw [ExponentialDispersionFamily.calibrationLowerBand_def,
    ExponentialDispersionFamily.lowerBandAtDelta_def, normalEDF_meanInf, bot_sup_eq]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  · exact Finset.sup_congr rfl fun p hp ↦ normalEDF_singleLowerBound
      (aggVolume_pos (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) fun m _ ↦ hv m)
      hφ (delta_mem_Ioo_of_pos hα hJne.card_pos) _
/-- Explicit closed-form Normal upper calibration band over any ordered pair set `J`. -/
theorem normalEDF_calibrationUpperBand {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r : Fin n → ℝ) {v : Fin n → ℝ} (hv : ∀ m, 0 < v m) (y : Fin n → ℝ)
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationUpperBand J r v y φ α i = (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦
      ((weightedPartialMean v y p.1 p.2 - (ProbabilityTheory.gaussianReal 0 1).quantile
        (α / (2 * (J.card : ℝ))) / √(aggVolume v p.1 p.2 / φ) : ℝ) : EReal) := by
  rw [ExponentialDispersionFamily.calibrationUpperBand_def,
    ExponentialDispersionFamily.upperBandAtDelta_def, normalEDF_meanSup, top_inf_eq]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  · exact Finset.inf_congr rfl fun p hp ↦ normalEDF_singleUpperBound
      (aggVolume_pos (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) fun m _ ↦ hv m)
      hφ (delta_mem_Ioo_of_pos hα hJne.card_pos) _
/-- Simultaneous `1 - α` coverage of Normal calibration bands for independent Gaussian responses. -/
theorem normalEDF_calibrationBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {μ v : Fin n → ℝ} {φ α : ℝ}
    (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) (hv : ∀ i, 0 < v i) (hmono : Monotone μ)
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i)
      (ProbabilityTheory.gaussianReal (μ i) (NNReal.mk (φ / v i) (div_pos hφ (hv i)).le)) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      normalEDF.calibrationLowerBand J μ v (fun m ↦ Y m ω) φ α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤ normalEDF.calibrationUpperBand J μ v (fun m ↦ Y m ω) φ α i} := by
  have hw : ∀ i, v i / φ ∈ normalEDF.indexSet := fun i ↦ div_pos (hv i) hφ
  have hθ : ∀ i, μ i ∈ interior normalEDF.domain := fun _ ↦ by simp
  have hlaw_edf : ∀ i, HasLaw (Y i) (normalEDF.edfMeasure (μ i) (v i) φ) P :=
    fun i ↦ (normalEDF_edfMeasure_eq_gaussianReal (hv i) hφ).symm ▸ hlaw i
  have hmean : ∀ i, ∫ x, Y i x ∂P = μ i := fun i ↦
    (normalEDF.integral_of_hasLaw_edfMeasure (hlaw_edf i) (hw i) (hθ i)).trans
      (deriv_normalEDF_cumulant _)
  simpa only [hmean] using normalEDF.calibrationBand_coverage normalEDF_isNondegenerate hJ hφ hα hw
    hθ hmono hindep hlaw_edf
/-- Heteroscedastic normal calibration band coverage via `v i = 1 / σ i ^ 2` and `φ = 1`. -/
theorem normalEDF_heteroscedastic_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {μ σ : Fin n → ℝ} {α : ℝ}
    (hα : 1 - α ∈ Set.Ioo 0 1) (hσ : ∀ i, 0 < σ i) (hmono : Monotone μ) {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i)
      (ProbabilityTheory.gaussianReal (μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg _))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      normalEDF.calibrationLowerBand J μ (fun m ↦ 1 / σ m ^ 2) (fun m ↦ Y m ω) 1 α i ≤
        ((μ i : ℝ) : EReal) ∧ ((μ i : ℝ) : EReal) ≤
        normalEDF.calibrationUpperBand J μ (fun m ↦ 1 / σ m ^ 2) (fun m ↦ Y m ω) 1 α i} := by
  refine normalEDF_calibrationBand_coverage hJ one_pos hα
    (fun i ↦ one_div_pos.mpr (pow_pos (hσ i) 2)) hmono hindep fun i ↦ ?_
  convert hlaw i using 2; ext; simp
private lemma weightedPartialMean_const {n : ℕ} {c : ℝ} (hc : c ≠ 0) (y : Fin n → ℝ)
    (j k : Fin n) :
    weightedPartialMean (fun _ ↦ c) y j k = weightedPartialMean (fun _ ↦ 1) y j k := by
  have hagg : aggVolume (fun _ : Fin n ↦ c) j k = c * aggVolume (fun _ : Fin n ↦ 1) j k := by
    rw [aggVolume_def, aggVolume_def, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_comm]
  rw [weightedPartialMean_def, weightedPartialMean_def, hagg,
    show (∑ m ∈ Finset.Icc j k, c * y m) = c * ∑ m ∈ Finset.Icc j k, 1 * y m by
      simp_rw [one_mul, ← Finset.mul_sum]]
  rcases eq_or_ne (aggVolume (fun _ : Fin n ↦ 1) j k) 0 with h0 | hne
  · rw [h0, mul_zero, div_zero, zero_mul, zero_mul]
  · field_simp [hc, hne]
/-- Homoscedastic equivalence of `v = 1 / σ ^ 2, φ = 1` and `v = 1, φ = σ ^ 2` for lower bands. -/
theorem normalEDF_calibrationLowerBand_inv_sq_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r y : Fin n → ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationLowerBand J r (fun _ ↦ 1 / σ ^ 2) y 1 α i =
      normalEDF.calibrationLowerBand J r (fun _ ↦ 1) y (σ ^ 2) α i := by
  rw [normalEDF_calibrationLowerBand hJ r (fun _ ↦ one_div_pos.mpr (pow_pos hσ 2)) y one_pos hα i,
    normalEDF_calibrationLowerBand hJ r (fun _ ↦ one_pos) y (pow_pos hσ 2) hα i]
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  rw [weightedPartialMean_const (one_div_pos.mpr (pow_pos hσ 2)).ne']; congr 4
  simp only [aggVolume_def, Finset.sum_const, nsmul_eq_mul, mul_one, div_one, mul_one_div]
/-- Homoscedastic equivalence of `v = 1 / σ ^ 2, φ = 1` and `v = 1, φ = σ ^ 2` for upper bands. -/
theorem normalEDF_calibrationUpperBand_inv_sq_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r y : Fin n → ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    normalEDF.calibrationUpperBand J r (fun _ ↦ 1 / σ ^ 2) y 1 α i =
      normalEDF.calibrationUpperBand J r (fun _ ↦ 1) y (σ ^ 2) α i := by
  rw [normalEDF_calibrationUpperBand hJ r (fun _ ↦ one_div_pos.mpr (pow_pos hσ 2)) y one_pos hα i,
    normalEDF_calibrationUpperBand hJ r (fun _ ↦ one_pos) y (pow_pos hσ 2) hα i]
  refine Finset.inf_congr rfl fun p _ ↦ ?_
  rw [weightedPartialMean_const (one_div_pos.mpr (pow_pos hσ 2)).ne']; congr 4
  simp only [aggVolume_def, Finset.sum_const, nsmul_eq_mul, mul_one, div_one, mul_one_div]
/-- Alternative inverse-standard-deviation lower calibration band `L̃^α_{Y, i}`. -/
noncomputable def altNormalLowerBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r σ y : Fin n → ℝ)
    (α : ℝ) (i : Fin n) : EReal := (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
  ((weightedPartialMean (fun m ↦ 1 / σ m) y p.1 p.2 -
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / (2 * (J.card : ℝ))) *
      √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) / aggVolume (fun m ↦ 1 / σ m) p.1 p.2 : ℝ) : EReal)
lemma altNormalLowerBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r σ y : Fin n → ℝ)
    (α : ℝ) (i : Fin n) : altNormalLowerBand J r σ y α i =
  (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦ ((weightedPartialMean (fun m ↦ 1 / σ m) y p.1 p.2 -
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / (2 * (J.card : ℝ))) *
      √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) / aggVolume (fun m ↦ 1 / σ m) p.1 p.2 : ℝ) : EReal) :=
  by rfl
/-- Alternative inverse-standard-deviation upper calibration band `Ũ^α_{Y, i}`. -/
noncomputable def altNormalUpperBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r σ y : Fin n → ℝ)
    (α : ℝ) (i : Fin n) : EReal := (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦
  ((weightedPartialMean (fun m ↦ 1 / σ m) y p.1 p.2 -
    (ProbabilityTheory.gaussianReal 0 1).quantile (α / (2 * (J.card : ℝ))) *
      √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) / aggVolume (fun m ↦ 1 / σ m) p.1 p.2 : ℝ) : EReal)
lemma altNormalUpperBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r σ y : Fin n → ℝ)
    (α : ℝ) (i : Fin n) : altNormalUpperBand J r σ y α i =
  (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦ ((weightedPartialMean (fun m ↦ 1 / σ m) y p.1 p.2 -
    (ProbabilityTheory.gaussianReal 0 1).quantile (α / (2 * (J.card : ℝ))) *
      √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) / aggVolume (fun m ↦ 1 / σ m) p.1 p.2 : ℝ) : EReal) :=
  by rfl
private lemma card_Icc_fin_cast {n : ℕ} {j k : Fin n} (hjk : j ≤ k) :
    ((Finset.Icc j k).card : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) + 1 := by
  have hjle : j.1 ≤ k.1 := Fin.le_def.mp hjk
  rw [Fin.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
private lemma hasLaw_finset_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    s.aemeasurable_fun_sum fun i _ ↦ (hlaw i).aemeasurable
  have hint : integrableExpSet id (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) = Set.univ := by
    ext t; exact ⟨fun _ ↦ mem_univ t, fun _ ↦ integrable_exp_mul_gaussianReal t⟩
  refine ⟨hmeas, (TauCeti.Measure.ext_of_mgf (by simp [hint])
    (Filter.Eventually.of_forall fun t ↦ ?_)).symm⟩
  rw [mgf_id_map hmeas, mgf_id_gaussianReal, show (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i by
      ext ω; rw [Finset.sum_apply], hindep.mgf_sum₀ (fun i ↦ (hlaw i).aemeasurable) s,
    Finset.prod_congr rfl fun i _ ↦ mgf_gaussianReal (hlaw i) t, ← Real.exp_sum]
  dsimp only; congr 1; push_cast; simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
private lemma weightedPartialMean_mem_Icc {n : ℕ} {v μ : Fin n → ℝ} {j k : Fin n} (hjk : j ≤ k)
    (hv : ∀ m, 0 < v m) (hmono : Monotone μ) :
    μ j ≤ weightedPartialMean v μ j k ∧ weightedPartialMean v μ j k ≤ μ k := by
  have hV := aggVolume_pos hjk fun m _ ↦ hv m
  have hlo : aggVolume v j k * μ j ≤ ∑ m ∈ Finset.Icc j k, v m * μ m := by
    rw [aggVolume_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (hmono (Finset.mem_Icc.mp hm).1) (hv m).le
  have hhi : ∑ m ∈ Finset.Icc j k, v m * μ m ≤ aggVolume v j k * μ k := by
    rw [aggVolume_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (hmono (Finset.mem_Icc.mp hm).2) (hv m).le
  exact ⟨by simpa only [weightedPartialMean_def, inv_mul_cancel_left₀ hV.ne', one_div] using
      mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hV.le),
    by simpa only [weightedPartialMean_def, inv_mul_cancel_left₀ hV.ne', one_div] using
      mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hV.le)⟩
/-- Simultaneous finite-sample `1 - α` coverage of `(altNormalLowerBand, altNormalUpperBand)`. -/
theorem altNormalBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {μ σ : Fin n → ℝ} {α : ℝ}
    (hα : 1 - α ∈ Set.Ioo 0 1) (hσ : ∀ i, 0 < σ i) (hmono : Monotone μ) {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i)
      (ProbabilityTheory.gaussianReal (μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg _))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      altNormalLowerBand J μ σ (fun m ↦ Y m ω) α i ≤ ((μ i : ℝ) : EReal) ∧
      ((μ i : ℝ) : EReal) ≤ altNormalUpperBand J μ σ (fun m ↦ Y m ω) α i} := by
  have := hindep.isProbabilityMeasure
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · rw [show {ω | ∀ i : Fin n,
        altNormalLowerBand ∅ μ σ (fun m ↦ Y m ω) α i ≤ ((μ i : ℝ) : EReal) ∧
        ((μ i : ℝ) : EReal) ≤ altNormalUpperBand ∅ μ σ (fun m ↦ Y m ω) α i} = Set.univ by
      ext ω; simp [altNormalLowerBand_def, altNormalUpperBand_def], probReal_univ]; exact hα.2.le
  · set δ := α / (2 * (J.card : ℝ))
    have hδ : δ ∈ Set.Ioo 0 1 := delta_mem_Ioo_of_pos hα hJne.card_pos
    let vt : Fin n → ℝ := fun m ↦ 1 / σ m
    have hvt : ∀ m, 0 < vt m := fun m ↦ one_div_pos.mpr (hσ m)
    let W : Fin n → Ω → ℝ := fun m ω ↦ vt m * Y m ω
    have hindepW : iIndepFun W P := hindep.comp (fun m y ↦ vt m * y) fun _ ↦ measurable_const_mul _
    have hlawW : ∀ m, HasLaw (W m) (gaussianReal (vt m * μ m) 1) P := fun m ↦ by
      convert gaussianReal_const_mul (hlaw m) (vt m) using 2
      ext; simp only [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk, vt]; field_simp [(hσ m).ne']
    let Z : Fin n × Fin n → Ω → ℝ := fun p ω ↦ weightedPartialMean vt (fun m ↦ Y m ω) p.1 p.2
    let sd : Fin n × Fin n → ℝ := fun p ↦ √((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1) / aggVolume vt p.1 p.2
    let E₁ : Fin n × Fin n → Set Ω :=
      fun p ↦ {ω | μ p.1 ≤ Z p ω - (gaussianReal 0 1).quantile δ * sd p}
    let E₂ : Fin n × Fin n → Set Ω :=
      fun p ↦ {ω | Z p ω - (gaussianReal 0 1).quantile (1 - δ) * sd p ≤ μ p.2}
    have hZ_meas : ∀ p, AEMeasurable (Z p) P := fun p ↦ by
      simp_rw [Z, weightedPartialMean_def]
      exact ((Finset.Icc p.1 p.2).aemeasurable_fun_sum fun m _ ↦
        (hlawW m).aemeasurable).const_mul (1 / aggVolume vt p.1 p.2)
    have hn₁ : ∀ p, NullMeasurableSet (E₁ p) P := fun p ↦ (hZ_meas p).nullMeasurable
      (measurableSet_le measurable_const (measurable_id.sub measurable_const))
    have hn₂ : ∀ p, NullMeasurableSet (E₂ p) P := fun p ↦ (hZ_meas p).nullMeasurable
      (measurableSet_le (measurable_id.sub measurable_const) measurable_const)
    have hpair : ∀ p ∈ J, 1 - 2 * δ ≤ P.real (E₁ p ∩ E₂ p) := fun p hp ↦ by
      have hjk := isOrderedPairSet_iff.mp hJ p hp
      have hV_pos := aggVolume_pos hjk fun m _ ↦ hvt m
      have hc_pos : 0 < (p.2.1 : ℝ) - (p.1.1 : ℝ) + 1 :=
        card_Icc_fin_cast hjk ▸ Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr hjk).card_pos
      set veff := aggVolume vt p.1 p.2 ^ 2 / ((p.2.1 : ℝ) - (p.1.1 : ℝ) + 1)
      have hveff : 0 < veff := div_pos (pow_pos hV_pos 2) hc_pos
      set M := weightedPartialMean vt μ p.1 p.2
      have hZ_edf : HasLaw (Z p) (normalEDF.edfMeasure M veff 1) P := by
        rw [normalEDF_edfMeasure_eq_gaussianReal hveff one_pos]
        have hstep := gaussianReal_const_mul
          (hasLaw_finset_sum_gaussianReal (Finset.Icc p.1 p.2) hindepW hlawW)
          (1 / aggVolume vt p.1 p.2)
        rw [show (fun ω ↦ 1 / aggVolume vt p.1 p.2 * ∑ i ∈ Finset.Icc p.1 p.2, W i ω) = Z p from
          funext fun _ ↦ (weightedPartialMean_def vt _ p.1 p.2).symm] at hstep
        refine (show gaussianReal _ _ = gaussianReal M _ from ?_) ▸ hstep; congr 1
        · exact (weightedPartialMean_def vt μ p.1 p.2).symm
        · ext; simp only [NNReal.coe_mk, NNReal.coe_mul, Finset.sum_const, nsmul_eq_mul,
            NNReal.coe_natCast, mul_one, card_Icc_fin_cast hjk, veff]
          field_simp [hV_pos.ne', hc_pos.ne']
      have hmean : ∫ x, Z p x ∂P = M :=
        (normalEDF.integral_of_hasLaw_edfMeasure hZ_edf (div_pos hveff one_pos) (by simp)).trans
          (deriv_normalEDF_cumulant _)
      have hsd_eq : ∀ q : ℝ, q / √(veff / 1) = q * sd p := fun q ↦ by
        simp only [div_one, veff, sd]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hV_pos.le]
        field_simp [hV_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
      obtain ⟨hM_lo, hM_hi⟩ := weightedPartialMean_mem_Icc hjk hvt hmono
      have hp₁ : 1 - δ ≤ P.real (E₁ p) :=
        (hmean ▸ normalEDF.prob_expectation_le_singleUpperBound_ge normalEDF_isNondegenerate
          (div_pos hveff one_pos) (by simp) hδ hZ_edf).trans (measureReal_mono fun ω hω ↦ by
            rw [mem_ofPred_eq, normalEDF_singleUpperBound hveff one_pos hδ, EReal.coe_le_coe_iff,
              hsd_eq] at hω; exact hM_lo.trans hω)
      have hp₂ : 1 - δ ≤ P.real (E₂ p) :=
        (hmean ▸ normalEDF.prob_singleLowerBound_le_expectation_ge normalEDF_isNondegenerate
          (div_pos hveff one_pos) (by simp) hδ hZ_edf).trans (measureReal_mono fun ω hω ↦ by
            rw [mem_ofPred_eq, normalEDF_singleLowerBound hveff one_pos hδ, EReal.coe_le_coe_iff,
              hsd_eq] at hω; exact hω.trans hM_hi)
      have hu := compl_inter (E₁ p) (E₂ p) ▸ measureReal_union_le (μ := P) (E₁ p)ᶜ (E₂ p)ᶜ
      linarith [probReal_compl_eq_one_sub₀ ((hn₁ p).inter (hn₂ p)),
        probReal_compl_eq_one_sub₀ (hn₁ p), probReal_compl_eq_one_sub₀ (hn₂ p)]
    have hInt : NullMeasurableSet (⋂ p ∈ J, E₁ p ∩ E₂ p) P :=
      NullMeasurableSet.biInter J.countable_toSet fun p _ ↦ (hn₁ p).inter (hn₂ p)
    have hub : P.real (⋂ p ∈ J, E₁ p ∩ E₂ p)ᶜ ≤ α := by
      rw [show (⋂ p ∈ J, E₁ p ∩ E₂ p)ᶜ = ⋃ p ∈ J, (E₁ p ∩ E₂ p)ᶜ by ext; simp]
      refine (measureReal_biUnion_finset_le J _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * δ) fun p hp ↦ ?_).trans ?_)
      · linarith [probReal_compl_eq_one_sub₀ ((hn₁ p).inter (hn₂ p)), hpair p hp]
      · simp only [Finset.sum_const, nsmul_eq_mul, δ]
        field_simp [(Nat.cast_ne_zero.mpr hJne.card_pos.ne' : (J.card : ℝ) ≠ 0)]; exact le_rfl
    refine (by linarith [probReal_compl_eq_one_sub₀ hInt] :
      1 - α ≤ P.real (⋂ p ∈ J, E₁ p ∩ E₂ p)).trans (measureReal_mono fun ω hω i ↦ ⟨?_, ?_⟩)
    · rw [altNormalLowerBand_def]; refine Finset.sup_le fun p hp ↦ EReal.coe_le_coe_iff.mpr ?_
      obtain ⟨hpJ, hμp⟩ := Finset.mem_filter.mp hp
      rw [mul_div_assoc]; exact (Set.mem_iInter₂.mp hω p hpJ).2.trans hμp
    · rw [altNormalUpperBand_def]; refine Finset.le_inf fun p hp ↦ EReal.coe_le_coe_iff.mpr ?_
      obtain ⟨hpJ, hμp⟩ := Finset.mem_filter.mp hp
      rw [mul_div_assoc]; exact hμp.trans (Set.mem_iInter₂.mp hω p hpJ).1
private lemma altNormal_term_const_eq {n : ℕ} {j k : Fin n} (hjk : j ≤ k) (y : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    weightedPartialMean (fun _ ↦ 1 / σ) y j k -
        q * √((k.1 : ℝ) - (j.1 : ℝ) + 1) / aggVolume (fun _ ↦ 1 / σ) j k =
      weightedPartialMean (fun _ ↦ 1) y j k - q / √(aggVolume (fun _ ↦ 1) j k / σ ^ 2) := by
  set m := (k.1 : ℝ) - (j.1 : ℝ) + 1
  have hm : 0 < m := by
    dsimp only [m]; linarith [show (j.1 : ℝ) ≤ k.1 from Nat.cast_le.mpr (Fin.le_def.mp hjk)]
  rw [weightedPartialMean_const (one_div_pos.mpr hσ).ne',
    show aggVolume (fun _ : Fin n ↦ 1 / σ) j k = m / σ by
      rw [aggVolume_def, Finset.sum_const, nsmul_eq_mul, card_Icc_fin_cast hjk, mul_one_div],
    show aggVolume (fun _ : Fin n ↦ (1 : ℝ)) j k = m by
      rw [aggVolume_def, Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_fin_cast hjk],
    Real.sqrt_div hm.le, Real.sqrt_sq hσ.le]
  congr 1; field_simp [hσ.ne', (Real.sqrt_pos.mpr hm).ne', hm.ne']
  rw [sq, Real.mul_self_sqrt hm.le]
/-- Under constant `σ_m = σ > 0`, `altNormalLowerBand` equals `normalEDF.calibrationLowerBand`. -/
theorem altNormalLowerBand_const_eq {n : ℕ} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    (r y : Fin n → ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    altNormalLowerBand J r (fun _ ↦ σ) y α i =
      normalEDF.calibrationLowerBand J r (fun _ ↦ 1) y (σ ^ 2) α i := by
  rw [altNormalLowerBand_def, normalEDF_calibrationLowerBand hJ r (fun _ ↦ one_pos) y
    (pow_pos hσ 2) hα i]
  exact Finset.sup_congr rfl fun p hp ↦ congrArg Real.toEReal <|
    altNormal_term_const_eq (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) y hσ _
/-- Under constant `σ_m = σ > 0`, `altNormalUpperBand` equals `normalEDF.calibrationUpperBand`. -/
theorem altNormalUpperBand_const_eq {n : ℕ} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    (r y : Fin n → ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    altNormalUpperBand J r (fun _ ↦ σ) y α i =
      normalEDF.calibrationUpperBand J r (fun _ ↦ 1) y (σ ^ 2) α i := by
  rw [altNormalUpperBand_def, normalEDF_calibrationUpperBand hJ r (fun _ ↦ one_pos) y
    (pow_pos hσ 2) hα i]
  exact Finset.inf_congr rfl fun p hp ↦ congrArg Real.toEReal <|
    altNormal_term_const_eq (isOrderedPairSet_iff.mp hJ p (Finset.mem_filter.mp hp).1) y hσ _

end Papers.arxiv_2503_18896
