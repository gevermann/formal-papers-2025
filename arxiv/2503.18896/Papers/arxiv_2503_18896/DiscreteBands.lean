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

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2503_18896.CalibrationBands
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Quantile
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Moments.Determinacy

/-!
# Additive-to-Reproductive Duality and Discrete EDF Calibration Bands

Additive-to-reproductive duality (`\label{duality transform}`) and closed-form calibration bands
(`\label{sec discrete distributions}`, `\label{prop discrete distributions}`) for the binomial,
Poisson, and negative binomial Exponential Dispersion Families in `arXiv:2503.18896` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».weightedPartialMean_duality`,
  `aggVolume_mul_weightedPartialMean_duality_div`,
  `ExponentialDispersionFamily.additiveCalibrationBand_coverage`,
  `additiveCalibrationBand_coverage_mean`: additive-to-reproductive duality identities and
  simultaneous `1 - α` coverage for additive EDF count responses.
* `Papers.«arxiv-2503.18896».binomialEDF`, `binomialEDF_singleLowerBound`,
  `binomialEDF_singleUpperBound`, `binomialEDF_calibrationLowerBand_eq`,
  `binomialEDF_calibrationUpperBand_eq`, `binomialEDF_calibrationBand_coverage`: reproductive
  binomial EDF and closed-form Beta-quantile calibration bands.
* `Papers.«arxiv-2503.18896».poissonEDF`, `poissonEDF_singleLowerBound`,
  `poissonEDF_singleUpperBound`, `poissonEDF_calibrationLowerBand_eq`,
  `poissonEDF_calibrationUpperBand_eq`, `poissonEDF_calibrationBand_coverage`: reproductive
  Poisson EDF and closed-form Gamma-quantile calibration bands.
* `Papers.«arxiv-2503.18896».negBinomialEDF`, `negBinomialEDF_singleLowerBound`,
  `negBinomialEDF_singleUpperBound`, `negBinomialEDF_calibrationLowerBand_eq`,
  `negBinomialEDF_calibrationUpperBand_eq`, `negBinomialEDF_calibrationBand_coverage`:
  reproductive negative binomial EDF and closed-form Beta-odds calibration bands.

## Source correspondence

* Section 5.1, `\label{duality transform}` (`Manuscript_ArXiv.tex`, lines 448–463):
  `weightedPartialMean_duality`, `aggVolume_mul_weightedPartialMean_duality_div`,
  `additiveCalibrationBand_coverage`, `additiveCalibrationBand_coverage_mean`.
* Section 5.1, Proposition 5.1, `\label{prop discrete distributions}`, `\label{L_i bin}`,
  `\label{U_i bin}`, `\label{L_i pois}`, `\label{U_i pois}`, `\label{L_i neg bin}`,
  `\label{U_i neg bin}` (`Manuscript_ArXiv.tex`, lines 465–507, 1750–1838): `binomialEDF`,
  `binomialEDF_calibrationLowerBand_eq`, `binomialEDF_calibrationUpperBand_eq`,
  `binomialEDF_calibrationBand_coverage`, `poissonEDF`, `poissonEDF_calibrationLowerBand_eq`,
  `poissonEDF_calibrationUpperBand_eq`, `poissonEDF_calibrationBand_coverage`, `negBinomialEDF`,
  `negBinomialEDF_calibrationLowerBand_eq`, `negBinomialEDF_calibrationUpperBand_eq`,
  `negBinomialEDF_calibrationBand_coverage`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

private lemma sInf_image_toEReal_eq_coe {S : Set ℝ} {c : ℝ} (hne : S.Nonempty)
    (hlb : ∀ x ∈ S, c ≤ x) (hclose : ∀ ε > 0, ∃ x ∈ S, x < c + ε) :
    sInf (Real.toEReal '' S) = (c : EReal) := by
  refine le_antisymm (sInf_le_iff_forall_lt.mpr (EReal.forall.mpr ⟨by simp,
      fun _ ↦ ⟨_, ⟨hne.some, hne.some_mem, rfl⟩, EReal.coe_lt_top _⟩, fun r hr ↦ ?_⟩))
    (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hlb x hx))
  obtain ⟨x, hx, _⟩ := hclose (r - c) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr))
  exact ⟨x, ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
private lemma sSup_image_toEReal_eq_coe {S : Set ℝ} {c : ℝ} (hne : S.Nonempty)
    (hub : ∀ x ∈ S, x ≤ c) (hclose : ∀ ε > 0, ∃ x ∈ S, c - ε < x) :
    sSup (Real.toEReal '' S) = (c : EReal) := by
  refine le_antisymm (sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hub x hx))
    (le_sSup_iff_forall_lt.mpr (EReal.forall.mpr ⟨fun _ ↦ ⟨_, ⟨hne.some, hne.some_mem, rfl⟩,
      EReal.bot_lt_coe _⟩, by simp, fun r hr ↦ ?_⟩))
  obtain ⟨x, hx, _⟩ := hclose (c - r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr))
  exact ⟨x, ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
private lemma sInf_image_toEReal_Ioi_zero : sInf (Real.toEReal '' Set.Ioi 0) = 0 :=
  sInf_image_toEReal_eq_coe ⟨1, zero_lt_one⟩ (fun _ h ↦ h.le) fun ε hε ↦
    ⟨ε / 2, half_pos hε, by linarith⟩
private lemma sSup_image_toEReal_Ioi_zero : sSup (Real.toEReal '' Set.Ioi 0) = ⊤ :=
  sSup_eq_top.mpr <| EReal.forall.mpr ⟨fun _ ↦ ⟨1, ⟨1, zero_lt_one, rfl⟩, EReal.bot_lt_coe _⟩,
    fun h ↦ (lt_irrefl _ h).elim, fun r _ ↦ ⟨max r 0 + 1,
      ⟨max r 0 + 1, lt_of_le_of_lt (le_max_right r 0) (lt_add_one _), rfl⟩,
      EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_left r 0) (lt_add_one _))⟩⟩
private lemma quantile_betaMeasure_mem_Ioo {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Ioo 0 1) : (betaMeasure a b).quantile u ∈ Set.Ioo 0 1 :=
  TauCeti.Probability.quantile_betaMeasure ha hb hu ▸
    TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu.2
private lemma quantile_gammaMeasure_one_pos {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Ioo 0 1) :
    0 < (gammaMeasure a 1).quantile u :=
  TauCeti.inverseRegularizedGamma_eq_quantile ha ▸ TauCeti.inverseRegularizedGamma_pos ha hu
private lemma one_sub_cdf_le_iff (μ : Measure ℝ) {δ x : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - cdf μ x ≤ 1 - δ ↔ μ.quantile δ ≤ x := by
  rw [Measure.quantile_le_iff μ hδ.1 hδ.2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma le_one_sub_regBeta_iff {a b δ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    δ ≤ 1 - TauCeti.regularizedIncompleteBeta a b x ↔ x ≤ (betaMeasure a b).quantile (1 - δ) := by
  have h1δ : 1 - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  have hq := quantile_betaMeasure_mem_Ioo ha hb h1δ
  have h := (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).le_iff_le
    ⟨hx.1.le, hx.2.le⟩ ⟨hq.1.le, hq.2.le⟩
  rw [TauCeti.Probability.quantile_betaMeasure ha hb h1δ] at h ⊢
  rw [TauCeti.regularizedIncompleteBeta_inverse ha hb h1δ.1 h1δ.2] at h
  exact ⟨fun hle ↦ h.mp (by linarith), fun hle ↦ by linarith [h.mpr hle]⟩
private lemma le_one_sub_regGamma_iff {a δ x : ℝ} (ha : 0 < a) (hδ : δ ∈ Set.Ioo 0 1) :
    δ ≤ 1 - TauCeti.regularizedGamma a x ↔ x ≤ (gammaMeasure a 1).quantile (1 - δ) := by
  rw [← TauCeti.inverseRegularizedGamma_eq_quantile ha, ← not_lt (b := x),
    TauCeti.inverseRegularizedGamma_lt_iff ha ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩, not_lt]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma meanSpace_and_canonicalLink (F : ExponentialDispersionFamily)
    (hnd : F.IsNondegenerate) {M : Set ℝ} {L : ℝ → ℝ}
    (hfwd : ∀ θ ∈ interior F.domain, deriv F.cumulant θ ∈ M)
    (hbwd : ∀ μ ∈ M, L μ ∈ interior F.domain ∧ deriv F.cumulant (L μ) = μ) :
    F.meanSpace = M ∧ ∀ ⦃μ : ℝ⦄, μ ∈ M → F.canonicalLink μ = L μ :=
  ⟨Set.ext fun μ ↦ F.mem_meanSpace_iff.trans
      ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ hfwd θ hθ, fun hμ ↦ ⟨L μ, (hbwd μ hμ).1, (hbwd μ hμ).2⟩⟩,
    fun μ hμ ↦ by
      have h := F.canonicalLink_deriv_cumulant hnd (hbwd μ hμ).1; rwa [(hbwd μ hμ).2] at h⟩
private lemma sigmaFinite_map_div (ν : Measure ℕ) [IsProbabilityMeasure ν] (w : ℝ) :
    SigmaFinite (ν.map fun k : ℕ ↦ (k : ℝ) / w) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν)
    (f := fun k : ℕ ↦ (k : ℝ) / w) (by fun_prop)).mpr inferInstance
  infer_instance
private lemma map_div_eq_map_cast {ν : Measure ℕ} {w : ℝ} :
    (ν.map fun k : ℕ ↦ (k : ℝ) / w) = (ν.map (Nat.cast : ℕ → ℝ)).map fun x : ℝ ↦ x / w :=
  (Measure.map_map (g := fun x : ℝ ↦ x / w) (f := (Nat.cast : ℕ → ℝ))
    (by fun_prop) (by fun_prop)).symm
private lemma map_div_integrable_iff {ν : Measure ℕ} {w A B : ℝ} (g : ℝ → ℝ) (hg : Measurable g)
    (h : ∀ x : ℝ, g (x / w) = A + B * x) :
    Integrable (fun y ↦ Real.exp (g y)) (ν.map fun k : ℕ ↦ (k : ℝ) / w) ↔
      Integrable (fun x : ℝ ↦ Real.exp (B * x)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  rw [map_div_eq_map_cast, integrable_map_measure hg.exp.aestronglyMeasurable (by fun_prop),
    show ((fun y ↦ Real.exp (g y)) ∘ fun x : ℝ ↦ x / w) =
      fun x : ℝ ↦ Real.exp A * Real.exp (B * x) by
      ext x; simp only [Function.comp_apply, h x, Real.exp_add],
    integrable_const_mul_iff (Real.exp_pos A).ne'.isUnit]
private lemma map_div_integral_exp {ν : Measure ℕ} {w A B : ℝ} (g : ℝ → ℝ) (hg : Measurable g)
    (h : ∀ x : ℝ, g (x / w) = A + B * x) :
    ∫ y, Real.exp (g y) ∂(ν.map fun k : ℕ ↦ (k : ℝ) / w) =
      Real.exp A * mgf id (ν.map (Nat.cast : ℕ → ℝ)) B := by
  rw [map_div_eq_map_cast, integral_map (by fun_prop) hg.exp.aestronglyMeasurable]
  simp_rw [h, Real.exp_add, integral_const_mul, mgf, id_eq]
private lemma map_div_compl_singleton_ne_zero {ν : Measure ℕ} {w : ℝ} (hw : 0 < w)
    (h0 : ν {0} ≠ 0) (h1 : ν {1} ≠ 0) (c : ℝ) :
    (ν.map fun k : ℕ ↦ (k : ℝ) / w) ({c}ᶜ) ≠ 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c).compl]; intro hnull
  rcases eq_or_ne c 0 with rfl | hc
  · exact h1 (measure_mono_null (fun k hk ↦ by
      rw [mem_singleton_iff.mp hk]; exact div_ne_zero (by norm_num) hw.ne') hnull)
  · exact h0 (measure_mono_null
      (fun k hk ↦ by rw [mem_singleton_iff.mp hk]; simpa using hc.symm) hnull)
private lemma edfMeasure_eq_map_div_of_mgf (F : ExponentialDispersionFamily) {v φ θ w : ℝ}
    (hw_mem : v / φ ∈ F.indexSet) (hvφ : v / φ = w) (hθ : θ ∈ interior F.domain)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hmgf : ∀ s : ℝ, θ + s ∈ F.domain →
      Real.exp (w * (F.cumulant (θ + s) - F.cumulant θ)) = mgf id (ν.map (Nat.cast : ℕ → ℝ)) s) :
    F.edfMeasure θ v φ = ν.map fun k : ℕ ↦ (k : ℝ) / w := by
  have : IsProbabilityMeasure (ν.map fun k : ℕ ↦ (k : ℝ) / w) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine TauCeti.Measure.ext_of_mgf (F.zero_mem_interior_integrableExpSet_edfMeasure hw_mem hθ) ?_
  filter_upwards [(isOpen_interior.preimage
    (by fun_prop : Continuous fun t ↦ θ + (φ / v) * t)).mem_nhds (by simpa using hθ)] with t ht
  have htw : φ / v * t = t / w := by rw [← inv_div, hvφ, inv_mul_eq_div]
  rw [F.mgf_id_edfMeasure hw_mem (interior_subset hθ) (interior_subset ht), hvφ, htw,
    hmgf (t / w) (htw ▸ interior_subset ht), map_div_eq_map_cast,
    congrFun (mgf_id_map (by fun_prop)) t]
  simp only [mgf, id_eq]; congr 1 with x; ring_nf
private lemma hasLaw_rescaled_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ}
    {ν : Measure ℕ} {μ_edf : Measure ℝ} {v φ w : ℝ} (hw : v / φ = w)
    (hedf : μ_edf = ν.map fun k : ℕ ↦ (k : ℝ) / w) (hN : HasLaw N ν P) :
    HasLaw (fun ω ↦ φ * (N ω : ℝ) / v) μ_edf P := by
  rw [show (fun ω ↦ φ * (N ω : ℝ) / v) = fun ω ↦ (N ω : ℝ) / w by
    ext ω; rw [← hw, div_div_eq_mul_div, mul_comm], hedf]
  exact HasLaw.fun_comp ⟨(by fun_prop : Measurable fun k : ℕ ↦ (k : ℝ) / w).aemeasurable, rfl⟩ hN
private lemma discrete_singleLowerBound_eq (F : ExponentialDispersionFamily)
    (hne : (interior F.domain).Nonempty) (hinf : F.meanInf = 0) {l : ℕ} {δ z v φ : ℝ}
    (hw : 0 < v / φ) (hz : z = (l : ℝ) / (v / φ)) (hδ : δ ∈ Set.Ioo 0 1)
    (ν : ∀ μ, μ ∈ F.meanSpace → Measure ℕ) (hbridge : ∀ μ (hμ : μ ∈ F.meanSpace),
      F.edfMeasure (F.canonicalLink μ) v φ = (ν μ hμ).map fun k : ℕ ↦ (k : ℝ) / (v / φ))
    (c : ℝ) (hc : 0 < l → c ∈ F.meanSpace) (hiff : ∀ (_ : 0 < l) μ (hμ : μ ∈ F.meanSpace),
      ((ν μ hμ).real (Set.Iic (l - 1)) ≤ 1 - δ ↔ c ≤ μ)) :
    F.singleLowerBound δ z v φ = ((if 0 < z then c else 0 : ℝ) : EReal) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [show z = 0 by simp [hz], ite_eq_right (not_lt.mpr le_rfl),
      F.singleLowerBound_eq_meanInf_of_forall hne, hinf, EReal.coe_zero]
    intro μ hμ; rw [F.edfLeftCdf_def, hbridge μ hμ,
      map_measureReal_apply (by fun_prop) measurableSet_Iio,
      show ((fun k : ℕ ↦ (k : ℝ) / (v / φ)) ⁻¹' Set.Iio 0) = ∅ by
        ext k; simp [div_nonneg (Nat.cast_nonneg k) hw.le], measureReal_empty]; linarith [hδ.2]
  · rw [ite_eq_left (by rw [hz]; positivity)]
    refine F.singleLowerBound_eq_coe_of_mem_of_inter_Ici (hc hl) ?_
    ext μ; simp only [mem_sep_iff, mem_inter_iff, mem_Ici, and_congr_right_iff]; intro hμ
    rw [F.edfLeftCdf_def, hbridge μ hμ, hz, map_measureReal_apply (by fun_prop) measurableSet_Iio,
      show ((fun k : ℕ ↦ (k : ℝ) / (v / φ)) ⁻¹' Set.Iio ((l : ℝ) / (v / φ))) = Set.Iic (l - 1) by
        ext k; simp only [mem_preimage, mem_Iio, div_lt_div_iff_of_pos_right hw, Nat.cast_lt,
          mem_Iic]; omega]
    exact hiff hl μ hμ
private lemma discrete_singleUpperBound_eq (F : ExponentialDispersionFamily) {l : ℕ}
    {δ z v φ c : ℝ} (hw_mem : v / φ ∈ F.indexSet) (hz : z = (l : ℝ) / (v / φ))
    (ν : ∀ μ, μ ∈ F.meanSpace → Measure ℕ) (hbridge : ∀ μ (hμ : μ ∈ F.meanSpace),
      F.edfMeasure (F.canonicalLink μ) v φ = (ν μ hμ).map fun k : ℕ ↦ (k : ℝ) / (v / φ))
    (hc : c ∈ F.meanSpace)
    (hiff : ∀ μ (hμ : μ ∈ F.meanSpace), (δ ≤ (ν μ hμ).real (Set.Iic l) ↔ μ ≤ c)) :
    F.singleUpperBound δ z v φ = (c : EReal) := by
  have hw : 0 < v / φ := F.indexSet_pos hw_mem
  refine F.singleUpperBound_eq_coe_of_mem_of_inter_Iic hc ?_
  ext μ; simp only [mem_sep_iff, mem_inter_iff, mem_Iic, and_congr_right_iff]; intro hμ
  rw [F.edfCdf_eq_measureReal_Iic hw_mem (interior_subset (F.canonicalLink_mem_interior hμ)),
    hbridge μ hμ, hz, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    show ((fun k : ℕ ↦ (k : ℝ) / (v / φ)) ⁻¹' Set.Iic ((l : ℝ) / (v / φ))) = Set.Iic l by
      ext k; simp only [mem_preimage, mem_Iic, div_le_div_iff_of_pos_right hw, Nat.cast_le]]
  exact hiff μ hμ
private lemma bonferroni_delta_mem_Ioo {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 1 - α ∈ Set.Ioo 0 1) :
    α / (2 * (k : ℝ)) ∈ Set.Ioo 0 1 :=
  have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  ⟨div_pos (by linarith [hα.2]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hα.1])⟩
private lemma calibrationLowerBand_zero_eq (F : ExponentialDispersionFamily) (hinf : F.meanInf = 0)
    {n : ℕ} (J : Finset (Fin n × Fin n)) (rk v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n)
    (g : Fin n × Fin n → EReal) (hstep : ∀ (_ : J.Nonempty) (p : Fin n × Fin n), p ∈ J →
      F.singleLowerBound (α / (2 * (J.card : ℝ))) (weightedPartialMean v y p.1 p.2)
        (aggVolume v p.1 p.2) φ = g p) : F.calibrationLowerBand J rk v y φ α i =
      (0 : EReal) ⊔ (J.filter fun p ↦ rk p.2 ≤ rk i).sup g := by
  rw [F.calibrationLowerBand_def, F.lowerBandAtDelta_def, hinf]
  rcases J.eq_empty_or_nonempty with rfl | hJne; · simp
  exact congrArg _ (Finset.sup_congr rfl fun p hp ↦ hstep hJne p (Finset.mem_filter.mp hp).1)
private lemma calibrationUpperBand_eq_inf (F : ExponentialDispersionFamily)
    {n : ℕ} (J : Finset (Fin n × Fin n)) (rk v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n)
    (g : Fin n × Fin n → EReal) (hstep : ∀ (_ : J.Nonempty) (p : Fin n × Fin n), p ∈ J →
      F.singleUpperBound (α / (2 * (J.card : ℝ))) (weightedPartialMean v y p.1 p.2)
        (aggVolume v p.1 p.2) φ = g p) : F.calibrationUpperBand J rk v y φ α i =
      F.meanSup ⊓ (J.filter fun p ↦ rk i ≤ rk p.1).inf g := by
  rw [F.calibrationUpperBand_def, F.upperBandAtDelta_def]
  rcases J.eq_empty_or_nonempty with rfl | hJne; · simp
  exact congrArg _ (Finset.inf_congr rfl fun p hp ↦ hstep hJne p (Finset.mem_filter.mp hp).1)

/-! ### Additive-to-Reproductive Duality -/

/-- Duality identity for weighted partial means under `y r = φ * N r / v r` (`v r ≠ 0`). -/
theorem weightedPartialMean_duality {n : ℕ} {v : Fin n → ℝ} (N : Fin n → ℝ) {φ : ℝ} {j k : Fin n}
    (hv : ∀ r ∈ Finset.Icc j k, v r ≠ 0) : weightedPartialMean v (fun r ↦ φ * N r / v r) j k =
      φ * (∑ r ∈ Finset.Icc j k, N r) / aggVolume v j k := by
  rw [weightedPartialMean_def, show (∑ r ∈ Finset.Icc j k, v r * (φ * N r / v r)) =
      φ * ∑ r ∈ Finset.Icc j k, N r by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_; have := hv r hr; field_simp]
  ring

/-- Aggregated count identity `v_{j:k} * Z_{j:k} / φ = ∑ r ∈ Finset.Icc j k, N r` under duality. -/
theorem aggVolume_mul_weightedPartialMean_duality_div {n : ℕ} {v : Fin n → ℝ} (N : Fin n → ℝ)
    {φ : ℝ} {j k : Fin n} (hjk : j ≤ k) (hφ : 0 < φ) (hv : ∀ r ∈ Finset.Icc j k, 0 < v r) :
    aggVolume v j k * weightedPartialMean v (fun r ↦ φ * N r / v r) j k / φ =
      ∑ r ∈ Finset.Icc j k, N r := by
  have := (aggVolume_pos hjk hv).ne'; have := hφ.ne'
  rw [weightedPartialMean_duality N fun r hr ↦ (hv r hr).ne']; field_simp

namespace ExponentialDispersionFamily

/-- Simultaneous `1 - α` calibration-band coverage for independent additive-form EDF variables. -/
theorem additiveCalibrationBand_coverage (F : ExponentialDispersionFamily) (hnd : F.IsNondegenerate)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) {θ v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1)
    {N : Fin n → Ω → ℝ} (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain)
    (hmono : Monotone θ) (hindep : iIndepFun N P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ φ * N i ω / v i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n, F.calibrationLowerBand J θ v (fun m ↦ φ * N m ω / v m) φ α i ≤
        ((∫ x, (φ * N i x / v i) ∂P : ℝ) : EReal) ∧ ((∫ x, (φ * N i x / v i) ∂P : ℝ) : EReal) ≤
        F.calibrationUpperBand J θ v (fun m ↦ φ * N m ω / v m) φ α i} :=
  F.calibrationBand_coverage hnd hJ hφ hα hw hθ hmono
    (hindep.comp (fun i z ↦ φ * z / v i) fun _ ↦ by fun_prop) hlaw

/-- Simultaneous `1 - α` calibration-band coverage for independent additive-form EDF variables
ranked by the non-decreasing reproductive means `μ_i = E[φ * N_i / v_i]`. -/
theorem additiveCalibrationBand_coverage_mean (F : ExponentialDispersionFamily)
    (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {θ v : Fin n → ℝ} {φ α : ℝ}
    (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {N : Fin n → Ω → ℝ} (hw : ∀ i, v i / φ ∈ F.indexSet)
    (hθ : ∀ i, θ i ∈ interior F.domain) (hindep : iIndepFun N P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ φ * N i ω / v i) (F.edfMeasure (θ i) (v i) φ) P)
    (hmono_mean : Monotone fun i ↦ ∫ x, (φ * N i x / v i) ∂P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n, F.calibrationLowerBand J
          (fun k ↦ ∫ x, (φ * N k x / v k) ∂P) v (fun m ↦ φ * N m ω / v m) φ α i ≤
        ((∫ x, (φ * N i x / v i) ∂P : ℝ) : EReal) ∧ ((∫ x, (φ * N i x / v i) ∂P : ℝ) : EReal) ≤
        F.calibrationUpperBand J (fun k ↦ ∫ x, (φ * N k x / v k) ∂P) v
          (fun m ↦ φ * N m ω / v m) φ α i} := by
  refine F.calibrationBand_coverage_mean hnd hJ hφ hα hw hθ (fun a b hab ↦ ?_)
    (hindep.comp (fun i z ↦ φ * z / v i) fun _ ↦ by fun_prop) hlaw
  have h := hmono_mean hab; dsimp only at h
  rw [F.integral_of_hasLaw_edfMeasure (hlaw a) (hw a) (hθ a),
    F.integral_of_hasLaw_edfMeasure (hlaw b) (hw b) (hθ b)] at h
  exact ((F.strictMonoOn_deriv_cumulant hnd).le_iff_le (hθ a) (hθ b)).mp h

end ExponentialDispersionFamily

private lemma nat_count_calibrationBand_coverage (F : ExponentialDispersionFamily)
    (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {v μ : Fin n → ℝ} {φ α : ℝ}
    (hφ : 0 < φ) (hw : ∀ i, v i / φ ∈ F.indexSet) (hμ : ∀ i, μ i ∈ F.meanSpace) (hmono : Monotone μ)
    (hα : 1 - α ∈ Set.Ioo 0 1) {N : Fin n → Ω → ℕ} (hindep : iIndepFun N P)
    (hlawY : ∀ i, HasLaw (fun ω ↦ φ * (N i ω : ℝ) / v i)
      (F.edfMeasure (F.canonicalLink (μ i)) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.calibrationLowerBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i ≤ (μ i : EReal) ∧
      (μ i : EReal) ≤ F.calibrationUpperBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i} := by
  have hθ : ∀ i, F.canonicalLink (μ i) ∈ interior F.domain :=
    fun i ↦ F.canonicalLink_mem_interior (hμ i)
  have hindepR : iIndepFun (fun i ω ↦ (N i ω : ℝ)) P :=
    hindep.comp (fun _ k ↦ (k : ℝ)) fun _ ↦ .of_discrete
  have hmean : ∀ i, ∫ x, (φ * (N i x : ℝ) / v i) ∂P = μ i := fun i ↦
    (F.integral_of_hasLaw_edfMeasure (hlawY i) (hw i) (hθ i)).trans
      (F.deriv_cumulant_canonicalLink (hμ i))
  simpa only [hmean] using F.additiveCalibrationBand_coverage_mean hnd hJ hφ hα hw hθ hindepR hlawY
    (by simpa only [hmean] using hmono)
private lemma vz_div_eq {w z v φ : ℝ} (hw : w ≠ 0) (hv : v / φ = w) {l : ℕ} (hz : z = (l : ℝ) / w) :
    v * z / φ = (l : ℝ) := by
  rw [hz, show v * ((l : ℝ) / w) / φ = (v / φ) * ((l : ℝ) / w) by ring, hv, mul_div_cancel₀ _ hw]
private lemma count_agg_params {n : ℕ} {v y : Fin n → ℝ} {φ : ℝ} (hv : ∀ j, 0 < v j)
    (hy : ∀ j, ∃ l : ℕ, y j = (l : ℝ) * φ / v j) {j k : Fin n} (hjk : j ≤ k) :
    ∃ L : ℕ, 0 < aggVolume v j k ∧ weightedPartialMean v y j k = (L : ℝ) * φ / aggVolume v j k := by
  choose l hy_eq using hy; refine ⟨∑ r ∈ Finset.Icc j k, l r, aggVolume_pos hjk fun r _ ↦ hv r, ?_⟩
  rw [show y = fun r ↦ φ * (l r : ℝ) / v r by ext r; rw [hy_eq r]; ring,
    weightedPartialMean_duality _ fun r _ ↦ (hv r).ne', Nat.cast_sum]; ring

/-! ### Binomial Exponential Dispersion Family -/

private noncomputable abbrev halfI : I := ⟨1 / 2, by norm_num⟩

/-- Reproductive binomial EDF with domain `ℝ`, cumulant `log (1 + exp θ)`, and positive integer
weight ratios `w = m`. -/
noncomputable def binomialEDF : ExponentialDispersionFamily where
  domain := Set.univ
  cumulant := fun θ ↦ Real.log (1 + Real.exp θ)
  indexSet := {w : ℝ | ∃ m : ℕ, 0 < m ∧ w = (m : ℝ)}
  baseMeasure := fun w ↦ (ProbabilityTheory.binomial ⌊w⌋₊ halfI).map fun k : ℕ ↦ (k : ℝ) / w
  normalizer := fun w _ ↦ (⌊w⌋₊ : ℝ) * Real.log 2
  indexSet_nonempty := ⟨1, 1, zero_lt_one, by norm_num⟩
  indexSet_pos := by rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_pos.mpr hm
  add_mem_indexSet := by
    rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩; exact ⟨m₁ + m₂, by omega, by push_cast; rfl⟩
  sigmaFinite_baseMeasure := fun w _ ↦ sigmaFinite_map_div _ w
  measurable_normalizer := fun _ _ ↦ measurable_const
  mem_domain_iff := fun _ _ _ ↦ by
    simp only [mem_univ, true_iff, map_div_eq_map_cast]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (integrable_map_cast_binomial _)
  integral_density_eq_one := by
    rintro _ ⟨m, hm, rfl⟩ θ _; have := (Nat.cast_ne_zero (R := ℝ)).mpr hm.ne'
    have h1e : 0 < 1 + Real.exp θ := by positivity
    rw [Nat.floor_natCast, map_div_integral_exp _ (by fun_prop)
      (A := (m : ℝ) * Real.log (2 / (1 + Real.exp θ))) (B := θ)
      fun x ↦ by rw [Real.log_div two_ne_zero h1e.ne']; field_simp; ring,
      TauCeti.Probability.mgf_id_map_cast_binomial, Real.exp_nat_mul,
      Real.exp_log (div_pos two_pos h1e), ← mul_pow,
      show 2 / (1 + Real.exp θ) * (1 - (halfI : ℝ) + (halfI : ℝ) * Real.exp θ) = 1 by
        dsimp [halfI]; have := h1e.ne'; field_simp; ring, one_pow]

/-- `binomialEDF` satisfies the EDF nondegeneracy condition. -/
theorem binomialEDF_isNondegenerate : binomialEDF.IsNondegenerate := by
  refine binomialEDF.isNondegenerate_iff.mpr ⟨⟨0, by simp [binomialEDF]⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩ c; simp only [binomialEDF, Nat.floor_natCast]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine map_div_compl_singleton_ne_zero hm_pos ?_ ?_ c
  · rw [ProbabilityTheory.binomial_singleton, Nat.choose_zero_right]; dsimp [halfI]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [ProbabilityTheory.binomial_singleton, Nat.choose_one_right]; dsimp [halfI]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Derivative of the binomial cumulant: `(d/dθ) log (1 + exp θ) = exp θ / (1 + exp θ)`. -/
theorem deriv_binomialEDF_cumulant (θ : ℝ) :
    deriv binomialEDF.cumulant θ = Real.exp θ / (1 + Real.exp θ) := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (0 + Real.exp θ) θ :=
    (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_exp θ)
  simpa [binomialEDF] using (h.log (by positivity)).deriv

private lemma binomial_mean_aux : binomialEDF.meanSpace = Set.Ioo 0 1 ∧
    ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioo 0 1 → binomialEDF.canonicalLink μ = Real.log (μ / (1 - μ)) := by
  refine meanSpace_and_canonicalLink binomialEDF binomialEDF_isNondegenerate (fun θ _ ↦ ?_)
    fun μ ⟨h0, h1⟩ ↦ ⟨by simp [binomialEDF], ?_⟩
  · rw [deriv_binomialEDF_cumulant]
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos θ])⟩
  · have h1μ : 0 < 1 - μ := sub_pos.mpr h1; have := h1μ.ne'
    rw [deriv_binomialEDF_cumulant, Real.exp_log (div_pos h0 h1μ)]; field_simp; ring

/-- The mean parameter space of `binomialEDF` is `(0, 1)`. -/
theorem binomialEDF_meanSpace : binomialEDF.meanSpace = Set.Ioo 0 1 := binomial_mean_aux.1

/-- The extended-real infimum of `binomialEDF.meanSpace` is `0`. -/
theorem binomialEDF_meanInf : binomialEDF.meanInf = 0 :=
  binomialEDF.meanInf_def.trans <| binomialEDF_meanSpace ▸ sInf_image_toEReal_eq_coe
    ⟨1 / 2, by norm_num⟩ (fun _ h ↦ h.1.le) fun ε hε ↦ ⟨min (ε / 2) (1 / 2),
      ⟨by positivity, by linarith [min_le_right (ε / 2) (1 / 2)]⟩,
      by linarith [min_le_left (ε / 2) (1 / 2)]⟩

/-- The extended-real supremum of `binomialEDF.meanSpace` is `1`. -/
theorem binomialEDF_meanSup : binomialEDF.meanSup = 1 :=
  binomialEDF.meanSup_def.trans <| binomialEDF_meanSpace ▸ sSup_image_toEReal_eq_coe
    ⟨1 / 2, by norm_num⟩ (fun _ h ↦ h.2.le) fun ε hε ↦ ⟨1 - min (ε / 2) (1 / 2),
      ⟨by linarith [min_le_right (ε / 2) (1 / 2)], sub_lt_self 1 (by positivity)⟩,
      by linarith [min_le_left (ε / 2) (1 / 2)]⟩

/-- On `(0, 1)`, the canonical link of `binomialEDF` is `μ ↦ log (μ / (1 - μ))`. -/
theorem binomialEDF_canonicalLink_apply {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) :
    binomialEDF.canonicalLink μ = Real.log (μ / (1 - μ)) := binomial_mean_aux.2 hμ

/-- Bridge between `binomialEDF.edfMeasure` at `binomialEDF.canonicalLink μ` and rescaled `Bin`. -/
theorem binomialEDF_edfMeasure_canonicalLink {m : ℕ} (hm : 0 < m) {v φ μ : ℝ}
    (hv : v / φ = (m : ℝ)) (hμ : μ ∈ Set.Ioo 0 1) :
    binomialEDF.edfMeasure (binomialEDF.canonicalLink μ) v φ =
      (ProbabilityTheory.binomial m ⟨μ, hμ.1.le, hμ.2.le⟩).map fun k : ℕ ↦ (k : ℝ) / (m : ℝ) := by
  let q : I := ⟨μ, mem_of_subset_of_mem Ioo_subset_Icc_self hμ⟩
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2; have := h1μ.ne'
  refine edfMeasure_eq_map_div_of_mgf binomialEDF ⟨m, hm, hv⟩ hv (by simp [binomialEDF])
    (ProbabilityTheory.binomial m q) fun s _ ↦ ?_
  rw [TauCeti.Probability.mgf_id_map_cast_binomial, binomialEDF_canonicalLink_apply hμ]; dsimp [q]
  simp only [binomialEDF, Real.exp_nat_mul]
  rw [← Real.log_div (by positivity) (by positivity), Real.exp_log (by positivity), Real.exp_add,
    Real.exp_log (div_pos hμ.1 h1μ)]; congr 1; field_simp; ring

/-- Random-variable duality bridge for binomial counts `N ~ Bin(m, μ)`. -/
theorem hasLaw_binomialEDF_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {m : ℕ} (hm : 0 < m) {v φ μ : ℝ} (hv : v / φ = (m : ℝ)) (hμ : μ ∈ Set.Ioo 0 1)
    (hN : HasLaw N (ProbabilityTheory.binomial m ⟨μ, hμ.1.le, hμ.2.le⟩) P) :
    HasLaw (fun ω ↦ φ * (N ω : ℝ) / v)
      (binomialEDF.edfMeasure (binomialEDF.canonicalLink μ) v φ) P :=
  hasLaw_rescaled_nat hv (binomialEDF_edfMeasure_canonicalLink hm hv hμ) hN

/-- Closed-form single-observation lower bound for `binomialEDF` in terms of Beta quantiles. -/
theorem binomialEDF_singleLowerBound {m l : ℕ} (hm : 0 < m) (hlm : l ≤ m) {δ z v φ : ℝ}
    (hv : v / φ = (m : ℝ)) (hz : z = (l : ℝ) / (m : ℝ)) (hδ : δ ∈ Set.Ioo 0 1) :
    binomialEDF.singleLowerBound δ z v φ = ((if 0 < z then
      (betaMeasure (v * z / φ) (1 + v / φ - v * z / φ)).quantile δ else 0 : ℝ) : EReal) := by
  have hvz := vz_div_eq ((Nat.cast_ne_zero (R := ℝ)).mpr hm.ne') hv hz
  refine discrete_singleLowerBound_eq binomialEDF ⟨0, by simp [binomialEDF]⟩ binomialEDF_meanInf
    (hv ▸ Nat.cast_pos.mpr hm) (hv ▸ hz) hδ (fun μ hμ ↦ ProbabilityTheory.binomial m
      ⟨μ, mem_of_subset_of_mem Ioo_subset_Icc_self (binomialEDF_meanSpace ▸ hμ)⟩)
    (fun μ hμ ↦ hv ▸ binomialEDF_edfMeasure_canonicalLink hm hv (binomialEDF_meanSpace ▸ hμ)) _
    (fun hl ↦ ?_) fun hl μ _ ↦ ?_
  · rw [binomialEDF_meanSpace, hvz, hv]
    exact quantile_betaMeasure_mem_Ioo (Nat.cast_pos.mpr hl)
      (by linarith [Nat.cast_le (α := ℝ).mpr hlm]) hδ
  · have ha : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    have hb : 0 < 1 + (m : ℝ) - (l : ℝ) := by linarith [Nat.cast_le (α := ℝ).mpr hlm]
    rw [← Iic_def, TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta (by omega)]
    change TauCeti.regularizedIncompleteBeta ((m : ℝ) - ((l - 1 : ℕ) : ℝ))
      (((l - 1 : ℕ) : ℝ) + 1) (1 - μ) ≤ 1 - δ ↔ _
    rw [show ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) by exact_mod_cast Nat.sub_add_cancel hl,
      show (m : ℝ) - ((l - 1 : ℕ) : ℝ) = 1 + (m : ℝ) - (l : ℝ) by
        rw [Nat.cast_sub hl, Nat.cast_one]; ring,
      TauCeti.regularizedIncompleteBeta_symm hb ha (1 - μ), sub_sub_cancel, hvz, hv,
      ← TauCeti.Probability.cdf_betaMeasure_eq ha hb, one_sub_cdf_le_iff _ hδ]

/-- Closed-form single-observation upper bound for `binomialEDF` in terms of Beta quantiles. -/
theorem binomialEDF_singleUpperBound {m l : ℕ} (hm : 0 < m) (hlm : l ≤ m) {δ z v φ : ℝ}
    (hv : v / φ = (m : ℝ)) (hz : z = (l : ℝ) / (m : ℝ)) (hδ : δ ∈ Set.Ioo 0 1) :
    binomialEDF.singleUpperBound δ z v φ = ((if z < 1 then
      (betaMeasure (1 + v * z / φ) (v / φ - v * z / φ)).quantile (1 - δ) else 1 : ℝ) : EReal) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm; have hvz := vz_div_eq hm_pos.ne' hv hz
  have hw_mem : v / φ ∈ binomialEDF.indexSet := ⟨m, hm, hv⟩
  rcases hlm.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (by rw [hz, div_self hm_pos.ne']; exact not_lt.mpr le_rfl),
      binomialEDF.singleUpperBound_eq_meanSup_of_forall ⟨0, by simp [binomialEDF]⟩,
      binomialEDF_meanSup, EReal.coe_one]
    intro μ hμ; rw [binomialEDF_meanSpace] at hμ
    let p : I := ⟨μ, mem_of_subset_of_mem Ioo_subset_Icc_self hμ⟩
    rw [binomialEDF.edfCdf_eq_measureReal_Iic hw_mem (mem_univ _),
      binomialEDF_edfMeasure_canonicalLink hm hv hμ]
    change δ ≤ ((ProbabilityTheory.binomial l p).map fun k : ℕ ↦ (k : ℝ) / (l : ℝ)).real (Iic z)
    rw [hz, map_measureReal_apply (by fun_prop) measurableSet_Iic,
      show ((fun k : ℕ ↦ (k : ℝ) / (l : ℝ)) ⁻¹' Set.Iic ((l : ℝ) / (l : ℝ))) = {k | k ≤ l} by
        ext k; simp [div_le_div_iff_of_pos_right hm_pos],
      TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta le_rfl p, sub_self,
      TauCeti.regularizedIncompleteBeta_zero_left (by positivity) (sub_pos.mpr hμ.2).le]
    exact hδ.2.le
  · rw [ite_eq_left (by rw [hz, div_lt_one hm_pos]; exact Nat.cast_lt.mpr hlt)]
    have ha : 0 < 1 + (l : ℝ) := by positivity
    have hb : 0 < (m : ℝ) - (l : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    refine discrete_singleUpperBound_eq binomialEDF hw_mem (hv ▸ hz) (fun μ hμ ↦
      ProbabilityTheory.binomial m
        ⟨μ, mem_of_subset_of_mem Ioo_subset_Icc_self (binomialEDF_meanSpace ▸ hμ)⟩)
      (fun μ hμ ↦ hv ▸ binomialEDF_edfMeasure_canonicalLink hm hv (binomialEDF_meanSpace ▸ hμ))
      (by rw [binomialEDF_meanSpace, hvz, hv]
          exact quantile_betaMeasure_mem_Ioo ha hb ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩)
      fun μ hμ ↦ ?_
    have hμ' : μ ∈ Set.Ioo 0 1 := binomialEDF_meanSpace ▸ hμ
    rw [← Iic_def, TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta hlt.le]
    change δ ≤ TauCeti.regularizedIncompleteBeta ((m : ℝ) - (l : ℝ)) ((l : ℝ) + 1) (1 - μ) ↔ _
    rw [show (l : ℝ) + 1 = 1 + (l : ℝ) by ring,
      TauCeti.regularizedIncompleteBeta_symm hb ha (1 - μ), sub_sub_cancel, hvz, hv,
      le_one_sub_regBeta_iff ha hb hδ hμ']

private lemma binomial_agg_params {n : ℕ} {v y : Fin n → ℝ} {m : Fin n → ℕ} {φ : ℝ}
    (hm : ∀ j, 0 < m j) (hφ : 0 < φ) (hv : ∀ j, v j / φ = (m j : ℝ))
    (hy : ∀ j, ∃ l ≤ m j, y j = (l : ℝ) / (m j : ℝ)) {j k : Fin n} (hjk : j ≤ k) :
    ∃ M L : ℕ, 0 < M ∧ L ≤ M ∧ aggVolume v j k / φ = (M : ℝ) ∧
      weightedPartialMean v y j k = (L : ℝ) / (M : ℝ) := by
  choose l hl hy_eq using hy
  have hM : 0 < ∑ r ∈ Finset.Icc j k, m r :=
    Finset.sum_pos (fun r _ ↦ hm r) (Finset.nonempty_Icc.mpr hjk)
  have hV : aggVolume v j k / φ = ((∑ r ∈ Finset.Icc j k, m r : ℕ) : ℝ) := by
    rw [aggVolume_def, Finset.sum_div, Nat.cast_sum]; exact Finset.sum_congr rfl fun r _ ↦ hv r
  refine ⟨_, ∑ r ∈ Finset.Icc j k, l r, hM, Finset.sum_le_sum fun r _ ↦ hl r, hV, ?_⟩
  have hvp : ∀ r, v r = (m r : ℝ) * φ := fun r ↦ (div_eq_iff hφ.ne').mp (hv r)
  have hv0 : ∀ r ∈ Finset.Icc j k, v r ≠ 0 := fun r _ ↦
    (hvp r).symm ▸ mul_ne_zero ((Nat.cast_ne_zero (R := ℝ)).mpr (hm r).ne') hφ.ne'
  rw [show y = fun r ↦ φ * (l r : ℝ) / v r by
      ext r; have := hφ.ne'; rw [hy_eq r, hvp r]; field_simp,
    weightedPartialMean_duality _ hv0, (div_eq_iff hφ.ne').mp hV, Nat.cast_sum, Nat.cast_sum]
  have := hφ.ne'; field_simp

/-- Explicit closed-form lower calibration band `L^α_{Y, i}` for `binomialEDF`. -/
theorem binomialEDF_calibrationLowerBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {m : Fin n → ℕ} {φ α : ℝ}
    (hm : ∀ j, 0 < m j) (hφ : 0 < φ) (hv : ∀ j, v j / φ = (m j : ℝ))
    (hy : ∀ j, ∃ l ≤ m j, y j = (l : ℝ) / (m j : ℝ)) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    binomialEDF.calibrationLowerBand J rk v y φ α i = (0 : EReal) ⊔
      (J.filter fun p ↦ rk p.2 ≤ rk i).sup fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        if 0 < zjk then (betaMeasure (vjk * zjk / φ) (1 + vjk / φ - vjk * zjk / φ)).quantile
          (α / (2 * (J.card : ℝ))) else 0 : ℝ) : EReal) :=
  calibrationLowerBand_zero_eq binomialEDF binomialEDF_meanInf J rk v y φ α i _ fun hJne p hp ↦
    let ⟨_, _, hM, hLM, hV, hZ⟩ := binomial_agg_params hm hφ hv hy (isOrderedPairSet_iff.mp hJ p hp)
    binomialEDF_singleLowerBound hM hLM hV hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα)

/-- Explicit closed-form upper calibration band `U^α_{Y, i}` for `binomialEDF`. -/
theorem binomialEDF_calibrationUpperBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {m : Fin n → ℕ} {φ α : ℝ}
    (hm : ∀ j, 0 < m j) (hφ : 0 < φ) (hv : ∀ j, v j / φ = (m j : ℝ))
    (hy : ∀ j, ∃ l ≤ m j, y j = (l : ℝ) / (m j : ℝ)) (hα : 1 - α ∈ Set.Ioo 0 1) (i : Fin n) :
    binomialEDF.calibrationUpperBand J rk v y φ α i = (1 : EReal) ⊓
      (J.filter fun p ↦ rk i ≤ rk p.1).inf fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        if zjk < 1 then (betaMeasure (1 + vjk * zjk / φ) (vjk / φ - vjk * zjk / φ)).quantile
          (1 - α / (2 * (J.card : ℝ))) else 1 : ℝ) : EReal) := by
  rw [calibrationUpperBand_eq_inf binomialEDF J rk v y φ α i _ fun hJne p hp ↦
    let ⟨_, _, hM, hLM, hV, hZ⟩ := binomial_agg_params hm hφ hv hy (isOrderedPairSet_iff.mp hJ p hp)
    binomialEDF_singleUpperBound hM hLM hV hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα),
    binomialEDF_meanSup]

/-- Simultaneous `1 - α` coverage of binomial calibration bands for independent `Bin(m_i, μ_i)`. -/
theorem binomialEDF_calibrationBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {m : Fin n → ℕ}
    (hm : ∀ i, 0 < m i) {v μ : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hv : ∀ i, v i / φ = (m i : ℝ))
    (hμ : ∀ i, μ i ∈ Set.Ioo 0 1) (hmono : Monotone μ) (hα : 1 - α ∈ Set.Ioo 0 1)
    {N : Fin n → Ω → ℕ} (hindep : iIndepFun N P)
    (hlaw : ∀ i, HasLaw (N i)
      (ProbabilityTheory.binomial (m i) ⟨μ i, (hμ i).1.le, (hμ i).2.le⟩) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      binomialEDF.calibrationLowerBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i ≤
        (μ i : EReal) ∧ (μ i : EReal) ≤
        binomialEDF.calibrationUpperBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i} :=
  nat_count_calibrationBand_coverage binomialEDF binomialEDF_isNondegenerate hJ hφ
    (fun i ↦ ⟨m i, hm i, hv i⟩) (fun i ↦ binomialEDF_meanSpace.symm ▸ hμ i) hmono hα hindep
    fun i ↦ hasLaw_binomialEDF_of_hasLaw_binomial (hm i) (hv i) (hμ i) (hlaw i)

/-! ### Poisson Exponential Dispersion Family -/

/-- Reproductive Poisson EDF with domain `ℝ`, cumulant `exp`, and weight-ratio set `(0, ∞)`. -/
noncomputable def poissonEDF : ExponentialDispersionFamily where
  domain := Set.univ
  cumulant := Real.exp
  indexSet := Set.Ioi 0
  baseMeasure := fun w ↦ (ProbabilityTheory.poissonMeasure w.toNNReal).map fun k : ℕ ↦ (k : ℝ) / w
  normalizer := fun w _ ↦ w
  indexSet_nonempty := ⟨1, zero_lt_one⟩
  indexSet_pos := fun _ hw ↦ hw
  add_mem_indexSet := fun _ _ hw₁ hw₂ ↦ add_pos hw₁ hw₂
  sigmaFinite_baseMeasure := fun w _ ↦ sigmaFinite_map_div _ w
  measurable_normalizer := fun _ _ ↦ measurable_const
  mem_domain_iff := fun w hw θ ↦ by
    have := (mem_Ioi.mp hw).ne'; simp only [mem_univ, true_iff]
    rw [map_div_integrable_iff _ (by fun_prop) (A := w) (B := θ) fun x ↦ by field_simp; ring]
    exact TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure w.toNNReal θ
  integral_density_eq_one := fun w hw θ _ ↦ by
    have hw_pos : 0 < w := mem_Ioi.mp hw; have := hw_pos.ne'
    have hmgf : mgf id Po(ℝ, w.toNNReal) θ = Real.exp ((w.toNNReal : ℝ) * (Real.exp θ - 1)) :=
      congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure w.toNNReal) θ
    rw [map_div_integral_exp _ (by fun_prop) (A := w * (1 - Real.exp θ)) (B := θ)
      fun x ↦ by field_simp; ring, hmgf, Real.coe_toNNReal w hw_pos.le, ← Real.exp_add]
    convert Real.exp_zero; ring

/-- `poissonEDF` satisfies the EDF nondegeneracy condition. -/
theorem poissonEDF_isNondegenerate : poissonEDF.IsNondegenerate :=
  poissonEDF.isNondegenerate_iff.mpr ⟨⟨0, by simp [poissonEDF]⟩, fun w hw c ↦
    have hw_ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw).ne'
    map_div_compl_singleton_ne_zero hw
      ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 0).mpr (Or.inl hw_ne))
      ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 1).mpr (Or.inl hw_ne)) c⟩

/-- Derivative of the Poisson cumulant: `(d/dθ) exp θ = exp θ`. -/
theorem deriv_poissonEDF_cumulant (θ : ℝ) : deriv poissonEDF.cumulant θ = Real.exp θ :=
  congrFun Real.deriv_exp θ

private lemma poisson_mean_aux : poissonEDF.meanSpace = Set.Ioi 0 ∧
    ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioi 0 → poissonEDF.canonicalLink μ = Real.log μ :=
  meanSpace_and_canonicalLink poissonEDF poissonEDF_isNondegenerate
    (fun θ _ ↦ deriv_poissonEDF_cumulant θ ▸ Real.exp_pos θ) fun μ hμ ↦
    ⟨by simp [poissonEDF], by rw [deriv_poissonEDF_cumulant, Real.exp_log hμ]⟩

/-- The mean parameter space of `poissonEDF` is `(0, ∞)`. -/
theorem poissonEDF_meanSpace : poissonEDF.meanSpace = Set.Ioi 0 := poisson_mean_aux.1

/-- The extended-real infimum of `poissonEDF.meanSpace` is `0`. -/
theorem poissonEDF_meanInf : poissonEDF.meanInf = 0 :=
  poissonEDF.meanInf_def.trans (poissonEDF_meanSpace ▸ sInf_image_toEReal_Ioi_zero)

/-- The extended-real supremum of `poissonEDF.meanSpace` is `⊤`. -/
theorem poissonEDF_meanSup : poissonEDF.meanSup = ⊤ :=
  poissonEDF.meanSup_def.trans (poissonEDF_meanSpace ▸ sSup_image_toEReal_Ioi_zero)

/-- On `(0, ∞)`, the canonical link of `poissonEDF` is `Real.log`. -/
theorem poissonEDF_canonicalLink_apply {μ : ℝ} (hμ : 0 < μ) :
    poissonEDF.canonicalLink μ = Real.log μ := poisson_mean_aux.2 hμ

/-- Bridge between `poissonEDF.edfMeasure` at `poissonEDF.canonicalLink μ` and rescaled `Po`. -/
theorem poissonEDF_edfMeasure_canonicalLink {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ) :
    poissonEDF.edfMeasure (poissonEDF.canonicalLink μ) v φ =
      (ProbabilityTheory.poissonMeasure ⟨(v / φ) * μ, by positivity⟩).map
        fun k : ℕ ↦ (k : ℝ) / (v / φ) := by
  let r : ℝ≥0 := ⟨(v / φ) * μ, by positivity⟩
  refine edfMeasure_eq_map_div_of_mgf poissonEDF (div_pos hv hφ) rfl (by simp [poissonEDF])
    (ProbabilityTheory.poissonMeasure r) fun s _ ↦ ?_
  have hmgf : mgf id Po(ℝ, r) s = Real.exp ((v / φ) * μ * (Real.exp s - 1)) :=
    congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) s
  rw [hmgf, poissonEDF_canonicalLink_apply hμ]
  simp only [poissonEDF, Real.exp_add, Real.exp_log hμ]; ring_nf

/-- Random-variable duality bridge for Poisson counts `N ~ Po((v / φ) * μ)`. -/
theorem hasLaw_poissonEDF_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ)
    (hN : HasLaw N (ProbabilityTheory.poissonMeasure ⟨(v / φ) * μ, by positivity⟩) P) :
    HasLaw (fun ω ↦ φ * (N ω : ℝ) / v)
      (poissonEDF.edfMeasure (poissonEDF.canonicalLink μ) v φ) P :=
  hasLaw_rescaled_nat rfl (poissonEDF_edfMeasure_canonicalLink hv hφ hμ) hN

private lemma poisson_edfMeasure_toNNReal {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ) :
    poissonEDF.edfMeasure (poissonEDF.canonicalLink μ) v φ =
      (ProbabilityTheory.poissonMeasure ((v / φ) * μ).toNNReal).map
        fun k : ℕ ↦ (k : ℝ) / (v / φ) := by
  rw [poissonEDF_edfMeasure_canonicalLink hv hφ hμ]; congr 2
  exact Subtype.ext (Real.coe_toNNReal _ (mul_nonneg (div_pos hv hφ).le hμ.le)).symm

/-- Closed-form single-observation lower bound for `poissonEDF` in terms of Gamma quantiles. -/
theorem poissonEDF_singleLowerBound {l : ℕ} {δ z v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hz : z = (l : ℝ) * φ / v) (hδ : δ ∈ Set.Ioo 0 1) : poissonEDF.singleLowerBound δ z v φ =
      ((if 0 < z then φ * (gammaMeasure (v * z / φ) 1).quantile δ / v else 0 : ℝ) : EReal) := by
  have hw : 0 < v / φ := div_pos hv hφ
  have hzw : z = (l : ℝ) / (v / φ) := by rw [hz, div_div_eq_mul_div]
  have hvz := vz_div_eq hw.ne' rfl hzw
  refine discrete_singleLowerBound_eq poissonEDF ⟨0, by simp [poissonEDF]⟩ poissonEDF_meanInf
    hw hzw hδ (fun μ _ ↦ ProbabilityTheory.poissonMeasure ((v / φ) * μ).toNNReal)
    (fun μ hμ ↦ poisson_edfMeasure_toNNReal hv hφ (mem_Ioi.mp (poissonEDF_meanSpace ▸ hμ))) _
    (fun hl ↦ ?_) fun hl μ hμ ↦ ?_
  · rw [poissonEDF_meanSpace, hvz]
    exact div_pos (mul_pos hφ (quantile_gammaMeasure_one_pos (Nat.cast_pos.mpr hl) hδ)) hv
  · have hμ' : 0 < μ := mem_Ioi.mp (poissonEDF_meanSpace ▸ hμ)
    rw [TauCeti.Probability.poissonMeasure_real_Iic, Real.coe_toNNReal _ (mul_nonneg hw.le hμ'.le),
      show ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) by exact_mod_cast Nat.sub_add_cancel hl, hvz,
      ← one_mul (v / φ * μ),
      ← TauCeti.Probability.cdf_gammaMeasure_eq (Nat.cast_pos.mpr hl) one_pos,
      one_sub_cdf_le_iff _ hδ, div_le_iff₀ hv, show v / φ * μ = μ * v / φ by ring,
      le_div_iff₀ hφ, mul_comm φ]

/-- Closed-form single-observation upper bound for `poissonEDF` in terms of Gamma quantiles. -/
theorem poissonEDF_singleUpperBound {l : ℕ} {δ z v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hz : z = (l : ℝ) * φ / v) (hδ : δ ∈ Set.Ioo 0 1) : poissonEDF.singleUpperBound δ z v φ =
      ((φ * (gammaMeasure (1 + v * z / φ) 1).quantile (1 - δ) / v : ℝ) : EReal) := by
  have hw : 0 < v / φ := div_pos hv hφ; have ha : 0 < 1 + (l : ℝ) := by positivity
  have hzw : z = (l : ℝ) / (v / φ) := by rw [hz, div_div_eq_mul_div]
  have hvz := vz_div_eq hw.ne' rfl hzw
  refine discrete_singleUpperBound_eq poissonEDF hw hzw
    (fun μ _ ↦ ProbabilityTheory.poissonMeasure ((v / φ) * μ).toNNReal)
    (fun μ hμ ↦ poisson_edfMeasure_toNNReal hv hφ (mem_Ioi.mp (poissonEDF_meanSpace ▸ hμ))) ?_
    fun μ hμ ↦ ?_
  · rw [poissonEDF_meanSpace, hvz]
    exact div_pos (mul_pos hφ (quantile_gammaMeasure_one_pos ha
      ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩)) hv
  · have hμ' : 0 < μ := mem_Ioi.mp (poissonEDF_meanSpace ▸ hμ)
    rw [TauCeti.Probability.poissonMeasure_real_Iic, Real.coe_toNNReal _ (mul_nonneg hw.le hμ'.le),
      show (l : ℝ) + 1 = 1 + (l : ℝ) by ring, hvz, le_one_sub_regGamma_iff ha hδ,
      le_div_iff₀ hv, show v / φ * μ = μ * v / φ by ring, div_le_iff₀ hφ, mul_comm φ]

/-- Explicit closed-form lower calibration band `L^α_{Y, i}` for `poissonEDF`. -/
theorem poissonEDF_calibrationLowerBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {φ α : ℝ} (hv : ∀ j, 0 < v j)
    (hφ : 0 < φ) (hy : ∀ j, ∃ l : ℕ, y j = (l : ℝ) * φ / v j) (hα : 1 - α ∈ Set.Ioo 0 1)
    (i : Fin n) : poissonEDF.calibrationLowerBand J rk v y φ α i = (0 : EReal) ⊔
      (J.filter fun p ↦ rk p.2 ≤ rk i).sup fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        if 0 < zjk then φ * (gammaMeasure (vjk * zjk / φ) 1).quantile (α / (2 * (J.card : ℝ))) /
          vjk else 0 : ℝ) : EReal) :=
  calibrationLowerBand_zero_eq poissonEDF poissonEDF_meanInf J rk v y φ α i _ fun hJne p hp ↦
    let ⟨_, hV, hZ⟩ := count_agg_params hv hy (isOrderedPairSet_iff.mp hJ p hp)
    poissonEDF_singleLowerBound hV hφ hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα)

/-- Explicit closed-form upper calibration band `U^α_{Y, i}` for `poissonEDF`. -/
theorem poissonEDF_calibrationUpperBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {φ α : ℝ} (hv : ∀ j, 0 < v j)
    (hφ : 0 < φ) (hy : ∀ j, ∃ l : ℕ, y j = (l : ℝ) * φ / v j) (hα : 1 - α ∈ Set.Ioo 0 1)
    (i : Fin n) : poissonEDF.calibrationUpperBand J rk v y φ α i =
      (J.filter fun p ↦ rk i ≤ rk p.1).inf fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        φ * (gammaMeasure (1 + vjk * zjk / φ) 1).quantile (1 - α / (2 * (J.card : ℝ))) /
          vjk : ℝ) : EReal) := by
  rw [calibrationUpperBand_eq_inf poissonEDF J rk v y φ α i _ fun hJne p hp ↦
    let ⟨_, hV, hZ⟩ := count_agg_params hv hy (isOrderedPairSet_iff.mp hJ p hp)
    poissonEDF_singleUpperBound hV hφ hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα),
    poissonEDF_meanSup, top_inf_eq]

/-- Simultaneous `1 - α` coverage of Poisson calibration bands for independent `Po` counts. -/
theorem poissonEDF_calibrationBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {v μ : Fin n → ℝ}
    {φ α : ℝ} (hv : ∀ i, 0 < v i) (hφ : 0 < φ) (hμ : ∀ i, 0 < μ i) (hmono : Monotone μ)
    (hα : 1 - α ∈ Set.Ioo 0 1) {N : Fin n → Ω → ℕ} (hindep : iIndepFun N P)
    (hlaw : ∀ i, HasLaw (N i) (ProbabilityTheory.poissonMeasure
      ⟨(v i / φ) * μ i, mul_nonneg (div_pos (hv i) hφ).le (hμ i).le⟩) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      poissonEDF.calibrationLowerBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i ≤
        (μ i : EReal) ∧ (μ i : EReal) ≤
        poissonEDF.calibrationUpperBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i} :=
  nat_count_calibrationBand_coverage poissonEDF poissonEDF_isNondegenerate hJ hφ
    (fun i ↦ div_pos (hv i) hφ) (fun i ↦ poissonEDF_meanSpace.symm ▸ hμ i) hmono hα hindep
    fun i ↦ hasLaw_poissonEDF_of_hasLaw_poissonMeasure (hv i) hφ (hμ i) (hlaw i)

/-! ### Negative Binomial Exponential Dispersion Family -/

private lemma negBin_tilt_eq (θ : ℝ) : (1 - (1 / 2 : ℝ)) * Real.exp (θ + Real.log 2) = Real.exp θ :=
  by rw [Real.exp_add, Real.exp_log two_pos]; ring

/-- Reproductive negative binomial EDF with domain `(-∞, 0)` and cumulant `-log (1 - exp θ)`. -/
noncomputable def negBinomialEDF : ExponentialDispersionFamily where
  domain := Set.Iio 0
  cumulant := fun θ ↦ -Real.log (1 - Real.exp θ)
  indexSet := Set.Ioi 0
  baseMeasure := fun w ↦
    (TauCeti.Probability.negativeBinomialMeasure w (1 / 2)).map fun k : ℕ ↦ (k : ℝ) / w
  normalizer := fun w y ↦ (w + w * y) * Real.log 2
  indexSet_nonempty := ⟨1, zero_lt_one⟩
  indexSet_pos := fun _ hw ↦ hw
  add_mem_indexSet := fun _ _ hw₁ hw₂ ↦ add_pos hw₁ hw₂
  sigmaFinite_baseMeasure := fun w hw ↦
    have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (r := w) (p := 1 / 2)
      hw.le (by norm_num) (by norm_num)
    sigmaFinite_map_div _ w
  measurable_normalizer := fun _ _ ↦ by fun_prop
  mem_domain_iff := fun w hw θ ↦ by
    have hw_pos : 0 < w := mem_Ioi.mp hw; have := hw_pos.ne'
    rw [map_div_integrable_iff _ (by fun_prop) (A := w * Real.log 2) (B := θ + Real.log 2)
      fun x ↦ by field_simp; ring, mem_Iio]
    let ν := (TauCeti.Probability.negativeBinomialMeasure w (1 / 2)).map (Nat.cast : ℕ → ℝ)
    change θ < 0 ↔ Integrable (fun x : ℝ ↦ Real.exp ((θ + Real.log 2) * x)) ν
    constructor
    · intro hθ
      have hmgf : ∫ x, Real.exp ((θ + Real.log 2) * x) ∂ν =
          ((1 / 2 : ℝ) / (1 - Real.exp θ)) ^ w := by
        have h : mgf id
            ((TauCeti.Probability.negativeBinomialMeasure w (1 / 2)).map (Nat.cast : ℕ → ℝ))
            (θ + Real.log 2) = ((1 / 2 : ℝ) / (1 - Real.exp θ)) ^ w := by
          rw [TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hw_pos.le (by norm_num)
            (by norm_num) (negBin_tilt_eq θ ▸ Real.exp_lt_one_iff.mpr hθ), negBin_tilt_eq]
          rfl
        simp only [mgf, id_eq] at h
        exact h
      by_contra hnot
      rw [integral_undef hnot] at hmgf
      exact (Real.rpow_pos_of_pos
        (div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ))) w).ne hmgf
    · intro hint
      by_contra hnot
      have hθ0 : 0 ≤ θ := not_lt.mp hnot
      set M := ∫ x, Real.exp ((θ + Real.log 2) * x) ∂ν
      have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      set C := max (1 : ℝ) ((M + 1) ^ (1 / w))
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set ε := min (1 / 2 : ℝ) (1 / (4 * C))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
      set u := Real.log (1 - ε)
      have hu_neg : u < 0 := Real.log_neg h1ε_pos (sub_lt_self 1 hε_pos)
      have hu_exp : 1 - Real.exp u = ε := by rw [Real.exp_log h1ε_pos]; ring
      have hmgf_u : ∫ x, Real.exp ((u + Real.log 2) * x) ∂ν = ((1 / 2 : ℝ) / ε) ^ w := by
        have h : mgf id
            ((TauCeti.Probability.negativeBinomialMeasure w (1 / 2)).map (Nat.cast : ℕ → ℝ))
            (u + Real.log 2) = ((1 / 2 : ℝ) / ε) ^ w := by
          rw [TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hw_pos.le (by norm_num)
            (by norm_num) (negBin_tilt_eq u ▸ Real.exp_lt_one_iff.mpr hu_neg),
            negBin_tilt_eq, hu_exp]
          rfl
        simp only [mgf, id_eq] at h
        exact h
      have hint_u : Integrable (fun x : ℝ ↦ Real.exp ((u + Real.log 2) * x)) ν := by
        by_contra hnu
        rw [integral_undef hnu] at hmgf_u
        exact (Real.rpow_pos_of_pos (div_pos (by norm_num) hε_pos) w).ne hmgf_u
      have hae_nonneg : ∀ᵐ x ∂ν, 0 ≤ x := by
        have hmeas : MeasurableSet {x : ℝ | (0 : ℝ) ≤ x} := measurableSet_Ici
        have hcast : AEMeasurable (Nat.cast : ℕ → ℝ)
            (TauCeti.Probability.negativeBinomialMeasure w (1 / 2)) :=
          Measurable.of_discrete.aemeasurable
        exact (ae_map_iff hcast hmeas).mpr (ae_of_all _ fun k : ℕ ↦ Nat.cast_nonneg k)
      have hle_M : ((1 / 2 : ℝ) / ε) ^ w ≤ M := by
        rw [← hmgf_u]
        exact integral_mono_ae hint_u hint (hae_nonneg.mono fun x hx ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
      have h4C : 4 * (C * ε) ≤ 1 := by
        have h1 : ε * (4 * C) ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mp
          (min_le_right (1 / 2 : ℝ) (1 / (4 * C)))
        linarith [show ε * (4 * C) = 4 * (C * ε) by ring]
      have hdiv_ge : 2 * C ≤ (1 / 2 : ℝ) / ε :=
        (le_div_iff₀ hε_pos).mpr (by linarith [show 2 * C * ε = 2 * (C * ε) by ring])
      have hC_lt : (M + 1) ^ (1 / w) < (1 / 2 : ℝ) / ε :=
        lt_of_le_of_lt (le_max_right (1 : ℝ) ((M + 1) ^ (1 / w))) (by linarith)
      have hpow_lt : M + 1 < ((1 / 2 : ℝ) / ε) ^ w := by
        have h1 := Real.rpow_lt_rpow
          (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M + 1) (1 / w)) hC_lt hw_pos
        rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ M + 1), one_div_mul_cancel hw_pos.ne',
          Real.rpow_one] at h1
        exact h1
      linarith
  integral_density_eq_one := fun w hw θ hθ ↦ by
    have hw_pos : 0 < w := mem_Ioi.mp hw; have := hw_pos.ne'; rw [mem_Iio] at hθ
    have h1e : 0 < 1 - Real.exp θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ)
    have hpos : 0 < 2 * (1 - Real.exp θ) := by positivity
    rw [map_div_integral_exp _ (by fun_prop) (A := Real.log (2 * (1 - Real.exp θ)) * w)
      (B := θ + Real.log 2) fun x ↦ by rw [Real.log_mul two_ne_zero h1e.ne']; field_simp; ring,
      TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hw_pos.le (by norm_num)
        (by norm_num) (negBin_tilt_eq θ ▸ Real.exp_lt_one_iff.mpr hθ), negBin_tilt_eq,
      show (1 / 2 : ℝ) / (1 - Real.exp θ) = (2 * (1 - Real.exp θ))⁻¹ by
        have := h1e.ne'; field_simp,
      Real.rpow_eq_pow, ← Real.rpow_def_of_pos hpos,
      ← Real.mul_rpow hpos.le (inv_nonneg.mpr hpos.le), mul_inv_cancel₀ hpos.ne', Real.one_rpow]

/-- `negBinomialEDF` satisfies the EDF nondegeneracy condition. -/
theorem negBinomialEDF_isNondegenerate : negBinomialEDF.IsNondegenerate :=
  negBinomialEDF.isNondegenerate_iff.mpr
    ⟨⟨-1, by simp [negBinomialEDF, isOpen_Iio.interior_eq]⟩, fun w hw c ↦
      have hcond : 0 < w ∧ (1 / 2 : ℝ) < 1 := ⟨hw, by norm_num⟩
      map_div_compl_singleton_ne_zero hw
        ((TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff
          hw.le (by norm_num) (by norm_num) 0).mpr (Or.inr hcond))
        ((TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff
          hw.le (by norm_num) (by norm_num) 1).mpr (Or.inr hcond)) c⟩

/-- Derivative of the negative binomial cumulant on `(-∞, 0)`. -/
theorem deriv_negBinomialEDF_cumulant {θ : ℝ} (hθ : θ < 0) :
    deriv negBinomialEDF.cumulant θ = Real.exp θ / (1 - Real.exp θ) := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp t) (0 - Real.exp θ) θ :=
    (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_exp θ)
  exact (HasDerivAt.neg (h.log (sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ)).ne')).deriv.trans
    (by ring)

private lemma negBinomial_mean_aux : negBinomialEDF.meanSpace = Set.Ioi 0 ∧
    ∀ ⦃μ : ℝ⦄, μ ∈ Set.Ioi 0 → negBinomialEDF.canonicalLink μ = Real.log (μ / (1 + μ)) := by
  have hint : interior negBinomialEDF.domain = Set.Iio 0 := isOpen_Iio.interior_eq
  refine meanSpace_and_canonicalLink negBinomialEDF negBinomialEDF_isNondegenerate
    (fun θ hθ ↦ ?_) fun μ hμ ↦ ?_
  · rw [hint, mem_Iio] at hθ; rw [deriv_negBinomialEDF_cumulant hθ]
    exact div_pos (Real.exp_pos θ) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ))
  · rw [mem_Ioi] at hμ; have h1μ : 0 < 1 + μ := by linarith
    have hθ : Real.log (μ / (1 + μ)) < 0 :=
      Real.log_neg (div_pos hμ h1μ) ((div_lt_one h1μ).mpr (by linarith))
    exact ⟨hint.symm ▸ hθ, by
      rw [deriv_negBinomialEDF_cumulant hθ, Real.exp_log (div_pos hμ h1μ)]; field_simp; ring⟩

/-- The mean parameter space of `negBinomialEDF` is `(0, ∞)`. -/
theorem negBinomialEDF_meanSpace : negBinomialEDF.meanSpace = Set.Ioi 0 := negBinomial_mean_aux.1

/-- The extended-real infimum of `negBinomialEDF.meanSpace` is `0`. -/
theorem negBinomialEDF_meanInf : negBinomialEDF.meanInf = 0 :=
  negBinomialEDF.meanInf_def.trans (negBinomialEDF_meanSpace ▸ sInf_image_toEReal_Ioi_zero)

/-- The extended-real supremum of `negBinomialEDF.meanSpace` is `⊤`. -/
theorem negBinomialEDF_meanSup : negBinomialEDF.meanSup = ⊤ :=
  negBinomialEDF.meanSup_def.trans (negBinomialEDF_meanSpace ▸ sSup_image_toEReal_Ioi_zero)

/-- On `(0, ∞)`, the canonical link of `negBinomialEDF` is `μ ↦ log (μ / (1 + μ))`. -/
theorem negBinomialEDF_canonicalLink_apply {μ : ℝ} (hμ : 0 < μ) :
    negBinomialEDF.canonicalLink μ = Real.log (μ / (1 + μ)) := negBinomial_mean_aux.2 hμ

/-- Bridge between `negBinomialEDF.edfMeasure` at `canonicalLink μ` and rescaled `NegBin`. -/
theorem negBinomialEDF_edfMeasure_canonicalLink {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hμ : 0 < μ) : negBinomialEDF.edfMeasure (negBinomialEDF.canonicalLink μ) v φ =
      (TauCeti.Probability.negativeBinomialMeasure (v / φ) (1 / (1 + μ))).map
        fun k : ℕ ↦ (k : ℝ) / (v / φ) := by
  have hw : 0 < v / φ := div_pos hv hφ
  set p := 1 / (1 + μ); have hp : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1p : 1 - p = μ / (1 + μ) := by simp only [p]; field_simp; ring
  have h1p_pos : 0 < 1 - p := h1p ▸ div_pos hμ (by linarith)
  have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hw.le hp hp1.le
  refine edfMeasure_eq_map_div_of_mgf negBinomialEDF hw rfl
    (negBinomialEDF.canonicalLink_mem_interior (negBinomialEDF_meanSpace.symm ▸ hμ)) _ fun s hs ↦ ?_
  rw [negBinomialEDF_canonicalLink_apply hμ, ← h1p] at hs ⊢
  have hs1 : (1 - p) * Real.exp s < 1 := by
    rw [← Real.exp_log h1p_pos, ← Real.exp_add]; exact Real.exp_lt_one_iff.mpr hs
  rw [TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hw.le hp hp1.le hs1]
  simp only [negBinomialEDF, Real.exp_add, Real.exp_log h1p_pos, sub_sub_cancel, Real.rpow_eq_pow]
  rw [mul_comm (v / φ), Real.rpow_def_of_pos (div_pos hp (sub_pos.mpr hs1)),
    Real.log_div hp.ne' (sub_pos.mpr hs1).ne']; congr 1; ring

/-- Random-variable duality bridge for negative binomial counts. -/
theorem hasLaw_negBinomialEDF_of_hasLaw_negativeBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → ℕ} {v φ μ : ℝ} (hv : 0 < v) (hφ : 0 < φ) (hμ : 0 < μ)
    (hN : HasLaw N (TauCeti.Probability.negativeBinomialMeasure (v / φ) (1 / (1 + μ))) P) :
    HasLaw (fun ω ↦ φ * (N ω : ℝ) / v)
      (negBinomialEDF.edfMeasure (negBinomialEDF.canonicalLink μ) v φ) P :=
  hasLaw_rescaled_nat rfl (negBinomialEDF_edfMeasure_canonicalLink hv hφ hμ) hN

private lemma odds_le_iff {q μ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hμ : 0 < μ) :
    q ≤ μ / (1 + μ) ↔ q / (1 - q) ≤ μ := by
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (sub_pos.mpr hq.2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma le_odds_iff {q μ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hμ : 0 < μ) :
    μ / (1 + μ) ≤ q ↔ μ ≤ q / (1 - q) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (sub_pos.mpr hq.2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma negBin_Iic_eq {w μ : ℝ} (hw : 0 < w) (hμ : 0 < μ) (k : ℕ) :
    (TauCeti.Probability.negativeBinomialMeasure w (1 / (1 + μ))).real (Set.Iic k) =
      1 - TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) w (μ / (1 + μ)) ∧
      μ / (1 + μ) ∈ Set.Ioo 0 1 :=
  ⟨by rw [TauCeti.Probability.negativeBinomialMeasure_real_Iic hw (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)),
      TauCeti.regularizedIncompleteBeta_symm hw (by positivity),
      show 1 - 1 / (1 + μ) = μ / (1 + μ) by field_simp; ring],
    by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Closed-form single-observation lower bound for `negBinomialEDF` via Beta quantiles. -/
theorem negBinomialEDF_singleLowerBound {l : ℕ} {δ z v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hz : z = (l : ℝ) * φ / v) (hδ : δ ∈ Set.Ioo 0 1) : negBinomialEDF.singleLowerBound δ z v φ =
      ((if 0 < z then let q := (betaMeasure (v * z / φ) (v / φ)).quantile δ; q / (1 - q)
        else 0 : ℝ) : EReal) := by
  have hw : 0 < v / φ := div_pos hv hφ
  have hzw : z = (l : ℝ) / (v / φ) := by rw [hz, div_div_eq_mul_div]
  have hvz := vz_div_eq hw.ne' rfl hzw
  refine discrete_singleLowerBound_eq negBinomialEDF
    ⟨-1, by simp [negBinomialEDF, isOpen_Iio.interior_eq]⟩ negBinomialEDF_meanInf hw hzw hδ
    (fun μ _ ↦ TauCeti.Probability.negativeBinomialMeasure (v / φ) (1 / (1 + μ)))
    (fun μ hμ ↦ negBinomialEDF_edfMeasure_canonicalLink hv hφ
      (mem_Ioi.mp (negBinomialEDF_meanSpace ▸ hμ))) _ (fun hl ↦ ?_) fun hl μ hμ ↦ ?_
  · rw [negBinomialEDF_meanSpace, hvz]
    have hq := quantile_betaMeasure_mem_Ioo (Nat.cast_pos.mpr hl) hw hδ
    exact div_pos hq.1 (sub_pos.mpr hq.2)
  · have hμ' : 0 < μ := mem_Ioi.mp (negBinomialEDF_meanSpace ▸ hμ)
    have ha : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    rw [(negBin_Iic_eq hw hμ' (l - 1)).1,
      show ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) by exact_mod_cast Nat.sub_add_cancel hl, hvz,
      ← TauCeti.Probability.cdf_betaMeasure_eq ha hw, one_sub_cdf_le_iff _ hδ,
      odds_le_iff (quantile_betaMeasure_mem_Ioo ha hw hδ) hμ']

/-- Closed-form single-observation upper bound for `negBinomialEDF` via Beta quantiles. -/
theorem negBinomialEDF_singleUpperBound {l : ℕ} {δ z v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hz : z = (l : ℝ) * φ / v) (hδ : δ ∈ Set.Ioo 0 1) : negBinomialEDF.singleUpperBound δ z v φ =
      ((let q := (betaMeasure (1 + v * z / φ) (v / φ)).quantile (1 - δ)
        q / (1 - q) : ℝ) : EReal) := by
  have hw : 0 < v / φ := div_pos hv hφ; have ha : 0 < 1 + (l : ℝ) := by positivity
  have hzw : z = (l : ℝ) / (v / φ) := by rw [hz, div_div_eq_mul_div]
  have hvz := vz_div_eq hw.ne' rfl hzw
  have hq := quantile_betaMeasure_mem_Ioo ha hw ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  refine discrete_singleUpperBound_eq negBinomialEDF hw hzw
    (fun μ _ ↦ TauCeti.Probability.negativeBinomialMeasure (v / φ) (1 / (1 + μ)))
    (fun μ hμ ↦ negBinomialEDF_edfMeasure_canonicalLink hv hφ
      (mem_Ioi.mp (negBinomialEDF_meanSpace ▸ hμ)))
    (by rw [negBinomialEDF_meanSpace, hvz]; exact div_pos hq.1 (sub_pos.mpr hq.2)) fun μ hμ ↦ ?_
  have hμ' : 0 < μ := mem_Ioi.mp (negBinomialEDF_meanSpace ▸ hμ)
  obtain ⟨hcdf, hmem⟩ := negBin_Iic_eq hw hμ' l
  rw [hcdf, show (l : ℝ) + 1 = 1 + (l : ℝ) by ring, hvz, le_one_sub_regBeta_iff ha hw hδ hmem,
    le_odds_iff hq hμ']

/-- Explicit closed-form lower calibration band `L^α_{Y, i}` for `negBinomialEDF`. -/
theorem negBinomialEDF_calibrationLowerBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {φ α : ℝ} (hv : ∀ j, 0 < v j)
    (hφ : 0 < φ) (hy : ∀ j, ∃ l : ℕ, y j = (l : ℝ) * φ / v j) (hα : 1 - α ∈ Set.Ioo 0 1)
    (i : Fin n) : negBinomialEDF.calibrationLowerBand J rk v y φ α i = (0 : EReal) ⊔
      (J.filter fun p ↦ rk p.2 ≤ rk i).sup fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        if 0 < zjk then
          let q := (betaMeasure (vjk * zjk / φ) (vjk / φ)).quantile (α / (2 * (J.card : ℝ)))
          q / (1 - q) else 0 : ℝ) : EReal) :=
  calibrationLowerBand_zero_eq negBinomialEDF negBinomialEDF_meanInf J rk v y φ α i _
    fun hJne p hp ↦
      let ⟨_, hV, hZ⟩ := count_agg_params hv hy (isOrderedPairSet_iff.mp hJ p hp)
      negBinomialEDF_singleLowerBound hV hφ hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα)

/-- Explicit closed-form upper calibration band `U^α_{Y, i}` for `negBinomialEDF`. -/
theorem negBinomialEDF_calibrationUpperBand_eq {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (rk : Fin n → ℝ) {v y : Fin n → ℝ} {φ α : ℝ} (hv : ∀ j, 0 < v j)
    (hφ : 0 < φ) (hy : ∀ j, ∃ l : ℕ, y j = (l : ℝ) * φ / v j) (hα : 1 - α ∈ Set.Ioo 0 1)
    (i : Fin n) : negBinomialEDF.calibrationUpperBand J rk v y φ α i =
      (J.filter fun p ↦ rk i ≤ rk p.1).inf fun p ↦ ((let vjk := aggVolume v p.1 p.2
        let zjk := weightedPartialMean v y p.1 p.2
        let q := (betaMeasure (1 + vjk * zjk / φ) (vjk / φ)).quantile
          (1 - α / (2 * (J.card : ℝ)))
        q / (1 - q) : ℝ) : EReal) := by
  rw [calibrationUpperBand_eq_inf negBinomialEDF J rk v y φ α i _ fun hJne p hp ↦
    let ⟨_, hV, hZ⟩ := count_agg_params hv hy (isOrderedPairSet_iff.mp hJ p hp)
    negBinomialEDF_singleUpperBound hV hφ hZ (bonferroni_delta_mem_Ioo hJne.card_pos hα),
    negBinomialEDF_meanSup, top_inf_eq]

/-- Simultaneous `1 - α` coverage of negative binomial calibration bands for independent counts. -/
theorem negBinomialEDF_calibrationBand_coverage {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {v μ : Fin n → ℝ}
    {φ α : ℝ} (hv : ∀ i, 0 < v i) (hφ : 0 < φ) (hμ : ∀ i, 0 < μ i) (hmono : Monotone μ)
    (hα : 1 - α ∈ Set.Ioo 0 1) {N : Fin n → Ω → ℕ} (hindep : iIndepFun N P)
    (hlaw : ∀ i, HasLaw (N i)
      (TauCeti.Probability.negativeBinomialMeasure (v i / φ) (1 / (1 + μ i))) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      negBinomialEDF.calibrationLowerBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i ≤
        (μ i : EReal) ∧ (μ i : EReal) ≤
        negBinomialEDF.calibrationUpperBand J μ v (fun r ↦ φ * (N r ω : ℝ) / v r) φ α i} :=
  nat_count_calibrationBand_coverage negBinomialEDF negBinomialEDF_isNondegenerate hJ hφ
    (fun i ↦ div_pos (hv i) hφ) (fun i ↦ negBinomialEDF_meanSpace.symm ▸ hμ i) hmono hα hindep
    fun i ↦ hasLaw_negBinomialEDF_of_hasLaw_negativeBinomialMeasure (hv i) hφ (hμ i) (hlaw i)

end Papers.arxiv_2503_18896
