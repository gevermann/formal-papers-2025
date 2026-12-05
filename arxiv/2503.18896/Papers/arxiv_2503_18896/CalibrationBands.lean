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

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.IsotonicRegression.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2503_18896.ExponentialDispersion
import PaperLib.Statistics.IsotonicRegression.MinMax
import TauCeti.Probability.Quantile

/-!
# Stochastic Ordering, Single-Observation Bounds, and Calibration Bands

This module formalizes stochastic ordering of Exponential Dispersion Families (EDFs),
single-observation confidence bounds on the mean, stochastic bounds for weighted partial averages
of independent EDF responses, simultaneous finite-sample calibration bands over ordered index pairs,
and isotonic-regression non-crossing bands for `arXiv:2503.18896` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.meanInf`, `meanSup`, `edfCdf`,
  `edfLeftCdf`: extended-real endpoints of `F.meanSpace` and right- and left-continuous EDF CDFs.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.isLikelihoodRatioDominated_edfDensityReal`,
  `isStochasticallyDominated_edfMeasure_of_le`, and
  `isStochasticallyDominated_edfMeasure_canonicalLink`: likelihood-ratio and stochastic dominance.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.singleLowerBound`, `singleUpperBound`,
  `prob_singleLowerBound_le_expectation_ge`, `prob_expectation_le_singleUpperBound_ge`:
  single-observation bounds `l^δ`, `u^δ` in `EReal`, ray characterizations, and `1 - δ` coverage.
* `Papers.«arxiv-2503.18896».aggVolume`, `weightedPartialMean`,
  `ExponentialDispersionFamily.isStochasticallyDominated_weightedPartialMean_lower`,
  `isStochasticallyDominated_weightedPartialMean_upper`,
  `prob_mean_le_singleUpperBound_weightedPartialMean`,
  `prob_singleLowerBound_weightedPartialMean_le_mean`: aggregated volumes `v_{j:k}`, weighted
  partial means `Z_{j:k}`, two-sided stochastic bounds, and endpoint mean bounds.
* `Papers.«arxiv-2503.18896».IsOrderedPairSet`, `fullOrderedPairs`, `distinctOrderedPairs`,
  `IsMaximalDistinctIndexSet`, `ExponentialDispersionFamily.calibrationLowerBand`,
  `calibrationUpperBand`, `calibrationBand_coverage`: simultaneous `1 - α` calibration bands.
* `Papers.«arxiv-2503.18896».isotonicMeanEstimator`,
  `ExponentialDispersionFamily.nonCrossingLowerBand`, `nonCrossingUpperBand`,
  `nonCrossingLowerBand_le_nonCrossingUpperBand`, `nonCrossingBand_coverage`: weighted isotonic
  least-squares estimator and non-crossing calibration bands preserving `1 - α` coverage.

## Source correspondence

* Section 3.2, `\label{likelihood ratio order}`, `\label{stochastic order EDF}` (lines 251–292,
  1650–1660): `edfCdf`, `edfLeftCdf`, `isLikelihoodRatioDominated_edfDensityReal`,
  `isStochasticallyDominated_edfMeasure_of_le`,
  `isStochasticallyDominated_edfMeasure_canonicalLink`, `antitoneOn_edfCdf_canonicalLink`.
* Section 3.2, `\label{bound one EDF}`, `\label{lower bound delta}`, `\label{upper bound delta}`
  (lines 294–307, 1663–1687): `singleLowerBound`, `singleUpperBound`,
  `prob_singleLowerBound_le_expectation_ge`, `prob_expectation_le_singleUpperBound_ge`.
* Section 3.2, `\label{sum j k}`, `\label{aggregated volume}`, `\label{stochastic bound j k}`,
  `\label{last corollary}` (lines 313–342, 1689–1733): `aggVolume`, `weightedPartialMean`,
  `isStochasticallyDominated_weightedPartialMean_lower`,
  `isStochasticallyDominated_weightedPartialMean_upper`,
  `prob_mean_le_singleUpperBound_weightedPartialMean`,
  `prob_singleLowerBound_weightedPartialMean_le_mean`.
* Section 4.1–4.2, `\label{prob bound J}`, `\label{theo calibration bands}`, `\label{L_i general}`,
  `\label{U_i general}` (lines 346–414, 1735–1747): `meanInf`, `meanSup`, `IsOrderedPairSet`,
  `fullOrderedPairs`, `distinctOrderedPairs`, `IsMaximalDistinctIndexSet`, `lowerBandAtDelta`,
  `upperBandAtDelta`, `calibrationLowerBand`, `calibrationUpperBand`, `calibrationBand_coverage`.
* Section 4.3, `\label{isotonic estimator}`, `\label{cal not crossing}` (lines 415–433):
  `isotonicMeanEstimator`, `nonCrossingLowerBand`, `nonCrossingUpperBand`,
  `nonCrossingLowerBand_le_nonCrossingUpperBand`, `nonCrossingBand_coverage`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

private lemma sInf_image_toEReal_eq_coe {S : Set ℝ} {c : ℝ} (hne : S.Nonempty)
    (hlb : ∀ x ∈ S, c ≤ x) (hclose : ∀ ε > 0, ∃ x ∈ S, x < c + ε) :
    sInf (Real.toEReal '' S) = (c : EReal) := by
  refine le_antisymm ?_ (le_sInf fun x hx ↦ ?_)
  · obtain ⟨x₀, hx₀⟩ := hne
    have hlow : sInf (Real.toEReal '' S) ≤ (x₀ : EReal) := sInf_le ⟨x₀, hx₀, rfl⟩
    induction hval : sInf (Real.toEReal '' S) using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd (hval ▸ hlow) (not_le_of_gt (EReal.coe_lt_top x₀))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      obtain ⟨x, hx, hxlt⟩ := hclose (r - c) (sub_pos.mpr hlt)
      have hr : (r : EReal) ≤ (x : EReal) := hval ▸ sInf_le ⟨x, hx, rfl⟩
      linarith [EReal.coe_le_coe_iff.mp hr]
  · rcases hx with ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hlb x hx)

private lemma sSup_image_toEReal_eq_coe {S : Set ℝ} {c : ℝ} (hne : S.Nonempty)
    (hub : ∀ x ∈ S, x ≤ c) (hclose : ∀ ε > 0, ∃ x ∈ S, c - ε < x) :
    sSup (Real.toEReal '' S) = (c : EReal) := by
  refine le_antisymm (sSup_le fun x hx ↦ ?_) ?_
  · rcases hx with ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hub x hx)
  · obtain ⟨x₀, hx₀⟩ := hne
    have hhi : (x₀ : EReal) ≤ sSup (Real.toEReal '' S) := le_sSup ⟨x₀, hx₀, rfl⟩
    induction hval : sSup (Real.toEReal '' S) using EReal.rec with
    | bot => exact absurd (hval ▸ hhi) (not_le_of_gt (EReal.bot_lt_coe x₀))
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      obtain ⟨x, hx, hxgt⟩ := hclose (c - r) (sub_pos.mpr hlt)
      have hr : (x : EReal) ≤ (r : EReal) := hval ▸ le_sSup ⟨x, hx, rfl⟩
      linarith [EReal.coe_le_coe_iff.mp hr]

/-! ### EDF Mean-Space Endpoints, Distribution Functions, and Stochastic Ordering -/

namespace ExponentialDispersionFamily

section StochasticOrdering

variable (F : ExponentialDispersionFamily)

/-- Extended-real infimum `inf (κ'(Θ°))` of the mean parameter space `F.meanSpace`. -/
noncomputable def meanInf : EReal := sInf (Real.toEReal '' F.meanSpace)

lemma meanInf_def : F.meanInf = sInf (Real.toEReal '' F.meanSpace) := by rfl

/-- Extended-real supremum `sup (κ'(Θ°))` of the mean parameter space `F.meanSpace`. -/
noncomputable def meanSup : EReal := sSup (Real.toEReal '' F.meanSpace)

lemma meanSup_def : F.meanSup = sSup (Real.toEReal '' F.meanSpace) := by rfl

/-- Every mean `μ ∈ F.meanSpace` is bounded below by `F.meanInf` in `EReal`. -/
lemma meanInf_le_coe {μ : ℝ} (hμ : μ ∈ F.meanSpace) : F.meanInf ≤ (μ : EReal) :=
  sInf_le ⟨μ, hμ, rfl⟩

/-- Every mean `μ ∈ F.meanSpace` is bounded above by `F.meanSup` in `EReal`. -/
lemma coe_le_meanSup {μ : ℝ} (hμ : μ ∈ F.meanSpace) : (μ : EReal) ≤ F.meanSup :=
  le_sSup ⟨μ, hμ, rfl⟩

/-- When `interior F.domain` is nonempty, `F.meanInf ≤ F.meanSup`. -/
lemma meanInf_le_meanSup (hne : (interior F.domain).Nonempty) : F.meanInf ≤ F.meanSup := by
  obtain ⟨θ, hθ⟩ := hne
  have hμ : deriv F.cumulant θ ∈ F.meanSpace := F.mem_meanSpace_iff.mpr ⟨θ, hθ, rfl⟩
  exact (F.meanInf_le_coe hμ).trans (F.coe_le_meanSup hμ)

/-- Right-continuous cumulative distribution function `y ↦ F(y; θ, v, φ, κ)` of `F.edfMeasure`. -/
noncomputable def edfCdf (θ v φ y : ℝ) : ℝ :=
  ProbabilityTheory.cdf (F.edfMeasure θ v φ) y

lemma edfCdf_def (θ v φ y : ℝ) :
    F.edfCdf θ v φ y = ProbabilityTheory.cdf (F.edfMeasure θ v φ) y := by rfl

/-- For `v / φ ∈ F.indexSet` and `θ ∈ F.domain`, `F.edfCdf θ v φ y` equals the probability mass of
`Set.Iic y` under `F.edfMeasure θ v φ`. -/
lemma edfCdf_eq_measureReal_Iic {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain)
    (y : ℝ) : F.edfCdf θ v φ y = (F.edfMeasure θ v φ).real (Set.Iic y) := by
  have := F.isProbabilityMeasure_edfMeasure hw hθ
  exact ProbabilityTheory.cdf_eq_real (F.edfMeasure θ v φ) y

/-- Left-continuous cumulative distribution function `y ↦ F*(y; θ, v, φ, κ) = P(Y < y)` of
`F.edfMeasure θ v φ`. -/
noncomputable def edfLeftCdf (θ v φ y : ℝ) : ℝ :=
  (F.edfMeasure θ v φ).real (Set.Iio y)

lemma edfLeftCdf_def (θ v φ y : ℝ) :
    F.edfLeftCdf θ v φ y = (F.edfMeasure θ v φ).real (Set.Iio y) := by rfl

/-- For `v / φ ∈ F.indexSet` and `θ ∈ F.domain`, `F.edfLeftCdf θ v φ y ≤ F.edfCdf θ v φ y`. -/
lemma edfLeftCdf_le_edfCdf {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain) (y : ℝ) :
    F.edfLeftCdf θ v φ y ≤ F.edfCdf θ v φ y := by
  have := F.isProbabilityMeasure_edfMeasure hw hθ
  rw [edfLeftCdf_def, F.edfCdf_eq_measureReal_Iic hw hθ]
  exact measureReal_mono Iio_subset_Iic_self

private lemma isLikelihoodRatioDominated_edfDensityReal_of_div_pos {θ₁ θ₂ v φ : ℝ}
    (hw : 0 < v / φ) (hθ : θ₁ ≤ θ₂) :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (F.edfDensityReal θ₁ v φ) (F.edfDensityReal θ₂ v φ) := by
  have hφv : 0 < φ / v := inv_div v φ ▸ inv_pos.mpr hw
  refine ProbabilityTheory.isLikelihoodRatioDominated_of_monotone_div
    (F.edfDensityReal_pos θ₁ v φ) (F.edfDensityReal_nonneg θ₂ v φ) fun y₁ y₂ hy ↦ ?_
  dsimp only
  rw [F.edfDensityReal_div_edfDensityReal, F.edfDensityReal_div_edfDensityReal]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hφv.le)
  linarith [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hθ)]

/-- Likelihood-ratio dominance of EDF densities: for `0 < v`, `0 < φ`, and `θ₁ ≤ θ₂`,
`F.edfDensityReal θ₁ v φ` is likelihood-ratio dominated by `F.edfDensityReal θ₂ v φ`. -/
theorem isLikelihoodRatioDominated_edfDensityReal {θ₁ θ₂ v φ : ℝ} (hv : 0 < v) (hφ : 0 < φ)
    (hθ : θ₁ ≤ θ₂) :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (F.edfDensityReal θ₁ v φ) (F.edfDensityReal θ₂ v φ) :=
  F.isLikelihoodRatioDominated_edfDensityReal_of_div_pos (div_pos hv hφ) hθ

/-- Stochastic dominance of EDF measures in the canonical parameter: for `v / φ ∈ F.indexSet` and
`θ₁ ≤ θ₂` in `F.domain`, `F.edfMeasure θ₁ v φ` is stochastically dominated by
`F.edfMeasure θ₂ v φ`. -/
theorem isStochasticallyDominated_edfMeasure_of_le {θ₁ θ₂ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ₁ : θ₁ ∈ F.domain) (hθ₂ : θ₂ ∈ F.domain) (hθ : θ₁ ≤ θ₂) :
    ProbabilityTheory.IsStochasticallyDominated (F.edfMeasure θ₁ v φ) (F.edfMeasure θ₂ v φ) := by
  have := F.isProbabilityMeasure_edfMeasure hw hθ₁
  have := F.isProbabilityMeasure_edfMeasure hw hθ₂
  have hlr := F.isLikelihoodRatioDominated_edfDensityReal_of_div_pos (F.indexSet_pos hw) hθ
  have : IsFiniteMeasure
      ((F.baseMeasure (v / φ)).withDensity fun y ↦ ENNReal.ofReal (F.edfDensityReal θ₁ v φ y)) := by
    rw [← edfMeasure_def]; infer_instance
  have hmass :
      ((F.baseMeasure (v / φ)).withDensity fun y ↦ ENNReal.ofReal (F.edfDensityReal θ₁ v φ y))
        Set.univ =
      ((F.baseMeasure (v / φ)).withDensity fun y ↦ ENNReal.ofReal (F.edfDensityReal θ₂ v φ y))
        Set.univ := by
    rw [← edfMeasure_def, ← edfMeasure_def, measure_univ, measure_univ]
  rw [edfMeasure_def, edfMeasure_def]
  exact hlr.isStochasticallyDominated_withDensity
    (F.measurable_edfDensityReal hw) (F.measurable_edfDensityReal hw) hmass

/-- Stochastic dominance of EDF measures parameterized by the mean via `F.canonicalLink`: under
`F.IsNondegenerate`, for `v / φ ∈ F.indexSet` and `μ₁ ≤ μ₂` in `F.meanSpace`,
`F.edfMeasure (F.canonicalLink μ₁) v φ` is stochastically dominated by
`F.edfMeasure (F.canonicalLink μ₂) v φ`. -/
theorem isStochasticallyDominated_edfMeasure_canonicalLink (hnd : F.IsNondegenerate)
    {v φ μ₁ μ₂ : ℝ} (hw : v / φ ∈ F.indexSet) (hμ₁ : μ₁ ∈ F.meanSpace) (hμ₂ : μ₂ ∈ F.meanSpace)
    (hμ : μ₁ ≤ μ₂) :
    ProbabilityTheory.IsStochasticallyDominated
      (F.edfMeasure (F.canonicalLink μ₁) v φ) (F.edfMeasure (F.canonicalLink μ₂) v φ) :=
  F.isStochasticallyDominated_edfMeasure_of_le hw
    (interior_subset (F.canonicalLink_mem_interior hμ₁))
    (interior_subset (F.canonicalLink_mem_interior hμ₂))
    ((F.strictMonoOn_canonicalLink hnd).monotoneOn hμ₁ hμ₂ hμ)

/-- Random-variable form of EDF stochastic ordering in the mean parameter: if `Y₁` and `Y₂` have
laws `F.edfMeasure (F.canonicalLink μ₁) v φ` and `F.edfMeasure (F.canonicalLink μ₂) v φ` with
`μ₁ ≤ μ₂` in `F.meanSpace`, then `P₁.map Y₁` is stochastically dominated by `P₂.map Y₂`. -/
theorem isStochasticallyDominated_map_of_hasLaw_canonicalLink
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Y₁ : Ω₁ → ℝ} {Y₂ : Ω₂ → ℝ} {v φ μ₁ μ₂ : ℝ} (hnd : F.IsNondegenerate)
    (hw : v / φ ∈ F.indexSet) (hμ₁ : μ₁ ∈ F.meanSpace) (hμ₂ : μ₂ ∈ F.meanSpace) (hμ : μ₁ ≤ μ₂)
    (hlaw₁ : HasLaw Y₁ (F.edfMeasure (F.canonicalLink μ₁) v φ) P₁)
    (hlaw₂ : HasLaw Y₂ (F.edfMeasure (F.canonicalLink μ₂) v φ) P₂) :
    ProbabilityTheory.IsStochasticallyDominated (P₁.map Y₁) (P₂.map Y₂) := by
  rw [hlaw₁.map_eq, hlaw₂.map_eq]
  exact F.isStochasticallyDominated_edfMeasure_canonicalLink hnd hw hμ₁ hμ₂ hμ

/-- `y ↦ F.edfCdf θ v φ y` is monotone on `ℝ`. -/
theorem monotone_edfCdf_y (θ v φ : ℝ) : Monotone (F.edfCdf θ v φ) :=
  ProbabilityTheory.monotone_cdf (F.edfMeasure θ v φ)

/-- For `v / φ ∈ F.indexSet` and `θ ∈ F.domain`, `y ↦ F.edfLeftCdf θ v φ y` is monotone on `ℝ`. -/
theorem monotone_edfLeftCdf_y {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain) :
    Monotone (F.edfLeftCdf θ v φ) := by
  have := F.isProbabilityMeasure_edfMeasure hw hθ
  exact fun _ _ hy ↦ measureReal_mono (Iio_subset_Iio hy)

/-- Under `F.IsNondegenerate` and `v / φ ∈ F.indexSet`, `μ ↦ F.edfCdf (F.canonicalLink μ) v φ y`
is antitone on `F.meanSpace` for every fixed `y : ℝ`. -/
theorem antitoneOn_edfCdf_canonicalLink (hnd : F.IsNondegenerate) {v φ : ℝ}
    (hw : v / φ ∈ F.indexSet) (y : ℝ) :
    AntitoneOn (fun μ ↦ F.edfCdf (F.canonicalLink μ) v φ y) F.meanSpace := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset (F.canonicalLink_mem_interior hμ₁))
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset (F.canonicalLink_mem_interior hμ₂))
  have hst := F.isStochasticallyDominated_edfMeasure_canonicalLink hnd hw hμ₁ hμ₂ hμ
  exact (ProbabilityTheory.isStochasticallyDominated_iff_cdf_le _ _).mp hst y

/-- Under `F.IsNondegenerate` and `v / φ ∈ F.indexSet`, `μ ↦ F.edfLeftCdf (F.canonicalLink μ) v φ y`
is antitone on `F.meanSpace` for every fixed `y : ℝ`. -/
theorem antitoneOn_edfLeftCdf_canonicalLink (hnd : F.IsNondegenerate) {v φ : ℝ}
    (hw : v / φ ∈ F.indexSet) (y : ℝ) :
    AntitoneOn (fun μ ↦ F.edfLeftCdf (F.canonicalLink μ) v φ y) F.meanSpace := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset (F.canonicalLink_mem_interior hμ₁))
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset (F.canonicalLink_mem_interior hμ₂))
  have hst := F.isStochasticallyDominated_edfMeasure_canonicalLink hnd hw hμ₁ hμ₂ hμ
  dsimp only; rw [edfLeftCdf_def, edfLeftCdf_def, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (hst.measure_lowerSet_le measurableSet_Iio (IsLowerSet.Iio y))

end StochasticOrdering

/-! ### Single-Observation Mean Bounds and Coverage -/

section SingleBounds

variable (F : ExponentialDispersionFamily)

/-- Single-observation lower confidence bound `l^δ(y, v, φ, κ)` in `EReal`: the infimum of
`μ ∈ F.meanSpace` with `F*(y; h(μ), v, φ, κ) ≤ 1 - δ`, capped at `F.meanSup` when empty. -/
noncomputable def singleLowerBound (δ y v φ : ℝ) : EReal :=
  F.meanSup ⊓ sInf (Real.toEReal ''
    {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ})

lemma singleLowerBound_def (δ y v φ : ℝ) :
    F.singleLowerBound δ y v φ = F.meanSup ⊓ sInf (Real.toEReal ''
      {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ}) := by rfl

/-- Single-observation upper confidence bound `u^δ(y, v, φ, κ)` in `EReal`: the supremum of
`μ ∈ F.meanSpace` with `F(y; h(μ), v, φ, κ) ≥ δ`, floored at `F.meanInf` when empty. -/
noncomputable def singleUpperBound (δ y v φ : ℝ) : EReal :=
  F.meanInf ⊔ sSup (Real.toEReal '' {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y})

lemma singleUpperBound_def (δ y v φ : ℝ) :
    F.singleUpperBound δ y v φ = F.meanInf ⊔ sSup (Real.toEReal ''
      {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y}) := by rfl

/-- When the feasible set is nonempty, `F.singleLowerBound` equals its `sInf` in `EReal`. -/
lemma singleLowerBound_eq_sInf_of_nonempty {δ y v φ : ℝ}
    (hne : {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ}.Nonempty) :
    F.singleLowerBound δ y v φ = sInf (Real.toEReal ''
      {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ}) := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hle : sInf (Real.toEReal ''
      {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ}) ≤ (μ₀ : EReal) :=
    sInf_le ⟨μ₀, hμ₀, rfl⟩
  rw [singleLowerBound_def, inf_eq_right]; exact hle.trans (F.coe_le_meanSup hμ₀.1)

/-- When the feasible set is empty, `F.singleLowerBound` equals `F.meanSup`. -/
lemma singleLowerBound_eq_meanSup_of_empty {δ y v φ : ℝ}
    (hemp : {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ} = ∅) :
    F.singleLowerBound δ y v φ = F.meanSup := by
  rw [singleLowerBound_def, hemp, image_empty, sInf_empty, inf_top_eq]

/-- When the feasible set is nonempty, `F.singleUpperBound` equals its `sSup` in `EReal`. -/
lemma singleUpperBound_eq_sSup_of_nonempty {δ y v φ : ℝ}
    (hne : {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y}.Nonempty) :
    F.singleUpperBound δ y v φ = sSup (Real.toEReal ''
      {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y}) := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  rw [singleUpperBound_def, sup_eq_right]
  exact (F.meanInf_le_coe hμ₀.1).trans (le_sSup ⟨μ₀, hμ₀, rfl⟩)

/-- When the feasible set is empty, `F.singleUpperBound` equals `F.meanInf`. -/
lemma singleUpperBound_eq_meanInf_of_empty {δ y v φ : ℝ}
    (hemp : {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y} = ∅) :
    F.singleUpperBound δ y v φ = F.meanInf := by
  rw [singleUpperBound_def, hemp, image_empty, sSup_empty, sup_bot_eq]

/-- `F.singleLowerBound` is bounded below by `F.meanInf` when `interior F.domain` is nonempty. -/
lemma meanInf_le_singleLowerBound (hne : (interior F.domain).Nonempty) (δ y v φ : ℝ) :
    F.meanInf ≤ F.singleLowerBound δ y v φ := by
  rw [singleLowerBound_def]
  refine le_inf (F.meanInf_le_meanSup hne) (le_sInf fun x hx ↦ ?_)
  rcases hx with ⟨μ, hμ, rfl⟩; exact F.meanInf_le_coe hμ.1

/-- `F.singleLowerBound` is always bounded above by `F.meanSup`. -/
lemma singleLowerBound_le_meanSup (δ y v φ : ℝ) : F.singleLowerBound δ y v φ ≤ F.meanSup :=
  inf_le_left

/-- `F.singleUpperBound` is always bounded below by `F.meanInf`. -/
lemma meanInf_le_singleUpperBound (δ y v φ : ℝ) : F.meanInf ≤ F.singleUpperBound δ y v φ :=
  le_sup_left

/-- `F.singleUpperBound` is bounded above by `F.meanSup` when `interior F.domain` is nonempty. -/
lemma singleUpperBound_le_meanSup (hne : (interior F.domain).Nonempty) (δ y v φ : ℝ) :
    F.singleUpperBound δ y v φ ≤ F.meanSup := by
  rw [singleUpperBound_def]
  refine sup_le (F.meanInf_le_meanSup hne) (sSup_le fun x hx ↦ ?_)
  rcases hx with ⟨μ, hμ, rfl⟩; exact F.coe_le_meanSup hμ.1

/-- Any `μ ∈ F.meanSpace` with `F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ` dominates
`F.singleLowerBound δ y v φ`. -/
lemma singleLowerBound_le_coe_of_edfLeftCdf_le {δ y v φ μ : ℝ} (hμ : μ ∈ F.meanSpace)
    (h : F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ) :
    F.singleLowerBound δ y v φ ≤ (μ : EReal) :=
  inf_le_of_right_le (sInf_le ⟨μ, ⟨hμ, h⟩, rfl⟩)

/-- Any `μ ∈ F.meanSpace` with `δ ≤ F.edfCdf (F.canonicalLink μ) v φ y` is dominated by
`F.singleUpperBound δ y v φ`. -/
lemma coe_le_singleUpperBound_of_le_edfCdf {δ y v φ μ : ℝ} (hμ : μ ∈ F.meanSpace)
    (h : δ ≤ F.edfCdf (F.canonicalLink μ) v φ y) :
    (μ : EReal) ≤ F.singleUpperBound δ y v φ :=
  le_sup_of_le_right (le_sSup ⟨μ, ⟨hμ, h⟩, rfl⟩)

/-- If `F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ` on `F.meanSpace` and `interior F.domain`
is nonempty, then `F.singleLowerBound δ y v φ = F.meanInf`. -/
lemma singleLowerBound_eq_meanInf_of_forall (hne : (interior F.domain).Nonempty) {δ y v φ : ℝ}
    (h : ∀ μ ∈ F.meanSpace, F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ) :
    F.singleLowerBound δ y v φ = F.meanInf := by
  have hset : {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ} = F.meanSpace :=
    sep_eq_self_iff_mem_true.mpr h
  obtain ⟨θ, hθ⟩ := hne
  have hne_m : F.meanSpace.Nonempty := ⟨deriv F.cumulant θ, F.mem_meanSpace_iff.mpr ⟨θ, hθ, rfl⟩⟩
  rw [F.singleLowerBound_eq_sInf_of_nonempty (hset.symm ▸ hne_m), hset, meanInf_def]

/-- If `δ ≤ F.edfCdf (F.canonicalLink μ) v φ y` on `F.meanSpace` and `interior F.domain` is
nonempty, then `F.singleUpperBound δ y v φ = F.meanSup`. -/
lemma singleUpperBound_eq_meanSup_of_forall (hne : (interior F.domain).Nonempty) {δ y v φ : ℝ}
    (h : ∀ μ ∈ F.meanSpace, δ ≤ F.edfCdf (F.canonicalLink μ) v φ y) :
    F.singleUpperBound δ y v φ = F.meanSup := by
  have hset : {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y} = F.meanSpace :=
    sep_eq_self_iff_mem_true.mpr h
  obtain ⟨θ, hθ⟩ := hne
  have hne_m : F.meanSpace.Nonempty := ⟨deriv F.cumulant θ, F.mem_meanSpace_iff.mpr ⟨θ, hθ, rfl⟩⟩
  rw [F.singleUpperBound_eq_sSup_of_nonempty (hset.symm ▸ hne_m), hset, meanSup_def]

/-- Closed-form right-ray characterization of `F.singleLowerBound` when the feasible set equals
`F.meanSpace ∩ Set.Ici c`. -/
theorem singleLowerBound_eq_coe_of_inter_Ici {δ y v φ c : ℝ}
    (hset : {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ} =
      F.meanSpace ∩ Set.Ici c)
    (hne : (F.meanSpace ∩ Set.Ici c).Nonempty)
    (hclose : ∀ ε > 0, ∃ μ ∈ F.meanSpace ∩ Set.Ici c, μ < c + ε) :
    F.singleLowerBound δ y v φ = (c : EReal) := by
  rw [F.singleLowerBound_eq_sInf_of_nonempty (hset.symm ▸ hne), hset]
  exact sInf_image_toEReal_eq_coe hne (fun _ hx ↦ hx.2) hclose

/-- Specialization of `singleLowerBound_eq_coe_of_inter_Ici` when `c ∈ F.meanSpace`. -/
theorem singleLowerBound_eq_coe_of_mem_of_inter_Ici {δ y v φ c : ℝ} (hc : c ∈ F.meanSpace)
    (hset : {μ ∈ F.meanSpace | F.edfLeftCdf (F.canonicalLink μ) v φ y ≤ 1 - δ} =
      F.meanSpace ∩ Set.Ici c) :
    F.singleLowerBound δ y v φ = (c : EReal) :=
  F.singleLowerBound_eq_coe_of_inter_Ici hset ⟨c, hc, le_rfl⟩
    fun _ hε ↦ ⟨c, ⟨hc, le_rfl⟩, lt_add_of_pos_right c hε⟩

/-- Closed-form left-ray characterization of `F.singleUpperBound` when the feasible set equals
`F.meanSpace ∩ Set.Iic c`. -/
theorem singleUpperBound_eq_coe_of_inter_Iic {δ y v φ c : ℝ}
    (hset : {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y} =
      F.meanSpace ∩ Set.Iic c)
    (hne : (F.meanSpace ∩ Set.Iic c).Nonempty)
    (hclose : ∀ ε > 0, ∃ μ ∈ F.meanSpace ∩ Set.Iic c, c - ε < μ) :
    F.singleUpperBound δ y v φ = (c : EReal) := by
  rw [F.singleUpperBound_eq_sSup_of_nonempty (hset.symm ▸ hne), hset]
  exact sSup_image_toEReal_eq_coe hne (fun _ hx ↦ hx.2) hclose

/-- Specialization of `singleUpperBound_eq_coe_of_inter_Iic` when `c ∈ F.meanSpace`. -/
theorem singleUpperBound_eq_coe_of_mem_of_inter_Iic {δ y v φ c : ℝ} (hc : c ∈ F.meanSpace)
    (hset : {μ ∈ F.meanSpace | δ ≤ F.edfCdf (F.canonicalLink μ) v φ y} =
      F.meanSpace ∩ Set.Iic c) :
    F.singleUpperBound δ y v φ = (c : EReal) :=
  F.singleUpperBound_eq_coe_of_inter_Iic hset ⟨c, hc, le_rfl⟩
    fun _ hε ↦ ⟨c, ⟨hc, le_rfl⟩, sub_lt_self c hε⟩

/-- For `v / φ ∈ F.indexSet`, `y ↦ F.singleLowerBound δ y v φ` is monotone on `ℝ`. -/
theorem monotone_singleLowerBound_y {v φ : ℝ} (hw : v / φ ∈ F.indexSet) (δ : ℝ) :
    Monotone (fun y ↦ F.singleLowerBound δ y v φ) := by
  intro y₁ y₂ hy; dsimp only; rw [singleLowerBound_def, singleLowerBound_def]
  refine inf_le_inf_left F.meanSup (sInf_le_sInf <| image_mono ?_)
  rintro μ ⟨hμ₁, hμ₂⟩
  exact ⟨hμ₁,
    (F.monotone_edfLeftCdf_y hw (interior_subset (F.canonicalLink_mem_interior hμ₁)) hy).trans hμ₂⟩

/-- `y ↦ F.singleUpperBound δ y v φ` is monotone on `ℝ`. -/
theorem monotone_singleUpperBound_y (δ v φ : ℝ) :
    Monotone (fun y ↦ F.singleUpperBound δ y v φ) := by
  intro y₁ y₂ hy; dsimp only; rw [singleUpperBound_def, singleUpperBound_def]
  refine sup_le_sup_left (sSup_le_sSup <| image_mono ?_) F.meanInf
  rintro μ ⟨hμ₁, hμ₂⟩
  exact ⟨hμ₁, hμ₂.trans (F.monotone_edfCdf_y (F.canonicalLink μ) v φ hy)⟩

/-- For `v / φ ∈ F.indexSet`, `y ↦ F.singleLowerBound δ y v φ` is Borel measurable. -/
theorem measurable_singleLowerBound_y {v φ : ℝ} (hw : v / φ ∈ F.indexSet) (δ : ℝ) :
    Measurable (fun y ↦ F.singleLowerBound δ y v φ) :=
  (F.monotone_singleLowerBound_y hw δ).measurable

/-- `y ↦ F.singleUpperBound δ y v φ` is Borel measurable. -/
theorem measurable_singleUpperBound_y (δ v φ : ℝ) :
    Measurable (fun y ↦ F.singleUpperBound δ y v φ) :=
  (F.monotone_singleUpperBound_y δ v φ).measurable

/-- `δ ↦ F.singleLowerBound δ y v φ` is monotone on `ℝ`. -/
theorem monotone_singleLowerBound_delta (y v φ : ℝ) :
    Monotone (fun δ ↦ F.singleLowerBound δ y v φ) := by
  intro δ₁ δ₂ hδ; dsimp only; rw [singleLowerBound_def, singleLowerBound_def]
  refine inf_le_inf_left F.meanSup (sInf_le_sInf <| image_mono ?_)
  rintro μ ⟨hμ₁, hμ₂⟩; exact ⟨hμ₁, by linarith⟩

/-- `δ ↦ F.singleUpperBound δ y v φ` is antitone on `ℝ`. -/
theorem antitone_singleUpperBound_delta (y v φ : ℝ) :
    Antitone (fun δ ↦ F.singleUpperBound δ y v φ) := by
  intro δ₁ δ₂ hδ; dsimp only; rw [singleUpperBound_def, singleUpperBound_def]
  refine sup_le_sup_left (sSup_le_sSup <| image_mono ?_) F.meanInf
  rintro μ ⟨hμ₁, hμ₂⟩; exact ⟨hμ₁, by linarith⟩

/-- Measure form of single-observation lower `1 - δ` coverage under `F.edfMeasure θ v φ`. -/
theorem measureReal_singleLowerBound_le_deriv_ge (hnd : F.IsNondegenerate) {θ v φ δ : ℝ}
    (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ interior F.domain) (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ (F.edfMeasure θ v φ).real
      {y : ℝ | F.singleLowerBound δ y v φ ≤ ((deriv F.cumulant θ : ℝ) : EReal)} := by
  set ν := F.edfMeasure θ v φ
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset hθ)
  set μ₀ := deriv F.cumulant θ
  have hμ₀ : μ₀ ∈ F.meanSpace := F.mem_meanSpace_iff.mpr ⟨θ, hθ, rfl⟩
  have hlink : F.canonicalLink μ₀ = θ := F.canonicalLink_deriv_cumulant hnd hθ
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ.1
  set q := ν.upperQuantile (1 - δ)
  have hsub : Set.Iic q ⊆ {y : ℝ | F.singleLowerBound δ y v φ ≤ (μ₀ : EReal)} := fun y hy ↦ by
    refine F.singleLowerBound_le_coe_of_edfLeftCdf_le hμ₀ ?_
    rw [hlink, edfLeftCdf_def]; exact (Measure.le_upperQuantile_iff ν h1δ_pos h1δ_lt).mp hy
  have hcdf : 1 - δ ≤ ν.real (Set.Iic q) :=
    ProbabilityTheory.cdf_eq_real ν q ▸ Measure.le_cdf_upperQuantile ν h1δ_lt
  exact hcdf.trans (measureReal_mono hsub)

/-- Measure form of single-observation upper `1 - δ` coverage under `F.edfMeasure θ v φ`. -/
theorem measureReal_deriv_le_singleUpperBound_ge (hnd : F.IsNondegenerate) {θ v φ δ : ℝ}
    (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ interior F.domain) (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ (F.edfMeasure θ v φ).real
      {y : ℝ | ((deriv F.cumulant θ : ℝ) : EReal) ≤ F.singleUpperBound δ y v φ} := by
  set ν := F.edfMeasure θ v φ
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset hθ)
  set μ₀ := deriv F.cumulant θ
  have hμ₀ : μ₀ ∈ F.meanSpace := F.mem_meanSpace_iff.mpr ⟨θ, hθ, rfl⟩
  have hlink : F.canonicalLink μ₀ = θ := F.canonicalLink_deriv_cumulant hnd hθ
  set q := ν.quantile δ
  have hsub : Set.Ici q ⊆ {y : ℝ | (μ₀ : EReal) ≤ F.singleUpperBound δ y v φ} := fun y hy ↦ by
    refine F.coe_le_singleUpperBound_of_le_edfCdf hμ₀ ?_
    rw [hlink, edfCdf_def]; exact (Measure.quantile_le_iff ν hδ.1 hδ.2).mp hy
  have htail : 1 - δ ≤ ν.real (Set.Ici q) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    linarith [Measure.measureReal_Iio_quantile_le ν hδ.1]
  exact htail.trans (measureReal_mono hsub)

/-- Single-observation lower confidence bound: `P(l^δ(Y, v, φ, κ) ≤ 𝔼[Y]) ≥ 1 - δ`. -/
theorem prob_singleLowerBound_le_expectation_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ v φ δ : ℝ} (hnd : F.IsNondegenerate) (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) (hδ : δ ∈ Set.Ioo 0 1)
    (hlaw : HasLaw Y (F.edfMeasure θ v φ) P) :
    1 - δ ≤ P.real {ω | F.singleLowerBound δ (Y ω) v φ ≤ ((∫ x, Y x ∂P : ℝ) : EReal)} := by
  rw [F.integral_of_hasLaw_edfMeasure hlaw hw hθ]
  have hmeas : MeasurableSet
      {y : ℝ | F.singleLowerBound δ y v φ ≤ ((deriv F.cumulant θ : ℝ) : EReal)} :=
    measurableSet_Iic.preimage (F.measurable_singleLowerBound_y hw δ)
  have hmap : (F.edfMeasure θ v φ).real
      {y : ℝ | F.singleLowerBound δ y v φ ≤ ((deriv F.cumulant θ : ℝ) : EReal)} =
      P.real {ω | F.singleLowerBound δ (Y ω) v φ ≤ ((deriv F.cumulant θ : ℝ) : EReal)} := by
    rw [← hlaw.map_eq, map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hmeas]; rfl
  exact hmap ▸ F.measureReal_singleLowerBound_le_deriv_ge hnd hw hθ hδ

/-- Single-observation upper confidence bound: `P(𝔼[Y] ≤ u^δ(Y, v, φ, κ)) ≥ 1 - δ`. -/
theorem prob_expectation_le_singleUpperBound_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ v φ δ : ℝ} (hnd : F.IsNondegenerate) (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) (hδ : δ ∈ Set.Ioo 0 1)
    (hlaw : HasLaw Y (F.edfMeasure θ v φ) P) :
    1 - δ ≤ P.real {ω | ((∫ x, Y x ∂P : ℝ) : EReal) ≤ F.singleUpperBound δ (Y ω) v φ} := by
  rw [F.integral_of_hasLaw_edfMeasure hlaw hw hθ]
  have hmeas : MeasurableSet
      {y : ℝ | ((deriv F.cumulant θ : ℝ) : EReal) ≤ F.singleUpperBound δ y v φ} :=
    measurableSet_Ici.preimage (F.measurable_singleUpperBound_y δ v φ)
  have hmap : (F.edfMeasure θ v φ).real
      {y : ℝ | ((deriv F.cumulant θ : ℝ) : EReal) ≤ F.singleUpperBound δ y v φ} =
      P.real {ω | ((deriv F.cumulant θ : ℝ) : EReal) ≤ F.singleUpperBound δ (Y ω) v φ} := by
    rw [← hlaw.map_eq, map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hmeas]; rfl
  exact hmap ▸ F.measureReal_deriv_le_singleUpperBound_ge hnd hw hθ hδ

end SingleBounds

end ExponentialDispersionFamily

/-! ### Aggregated Volumes, Weighted Partial Means, and Stochastic Bounds -/

/-- Aggregated volume `v_{j:k} = ∑ i ∈ Finset.Icc j k, v i` over the discrete index interval
`[j, k]`. -/
def aggVolume {n : ℕ} (v : Fin n → ℝ) (j k : Fin n) : ℝ := ∑ i ∈ Finset.Icc j k, v i

lemma aggVolume_def {n : ℕ} (v : Fin n → ℝ) (j k : Fin n) :
    aggVolume v j k = ∑ i ∈ Finset.Icc j k, v i := by rfl

@[simp, grind =]
lemma aggVolume_self {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : aggVolume v i i = v i := by
  simp only [aggVolume_def, Finset.Icc_self, Finset.sum_singleton]

/-- When `j ≤ k` and `0 < v i` on `Finset.Icc j k`, `0 < aggVolume v j k`. -/
lemma aggVolume_pos {n : ℕ} {v : Fin n → ℝ} {j k : Fin n} (hjk : j ≤ k)
    (hv : ∀ i ∈ Finset.Icc j k, 0 < v i) : 0 < aggVolume v j k :=
  Finset.sum_pos hv (Finset.nonempty_Icc.mpr hjk)

/-- Weighted partial average `Z_{j:k} = (1 / v_{j:k}) * ∑ i ∈ Finset.Icc j k, v i * y i`. -/
noncomputable def weightedPartialMean {n : ℕ} (v y : Fin n → ℝ) (j k : Fin n) : ℝ :=
  (1 / aggVolume v j k) * ∑ i ∈ Finset.Icc j k, v i * y i

lemma weightedPartialMean_def {n : ℕ} (v y : Fin n → ℝ) (j k : Fin n) :
    weightedPartialMean v y j k =
      (1 / aggVolume v j k) * ∑ i ∈ Finset.Icc j k, v i * y i := by rfl

lemma weightedPartialMean_self {n : ℕ} {v : Fin n → ℝ} (y : Fin n → ℝ) {i : Fin n}
    (hvi : v i ≠ 0) : weightedPartialMean v y i i = y i := by
  rw [weightedPartialMean_def, aggVolume_self, Finset.Icc_self, Finset.sum_singleton]; field_simp

/-- Clearing-denominator identity `aggVolume v j k * weightedPartialMean v y j k = ∑ ...`. -/
lemma aggVolume_mul_weightedPartialMean {n : ℕ} {v : Fin n → ℝ} (y : Fin n → ℝ) {j k : Fin n}
    (hv : 0 < aggVolume v j k) :
    aggVolume v j k * weightedPartialMean v y j k = ∑ i ∈ Finset.Icc j k, v i * y i := by
  rw [weightedPartialMean_def, ← mul_assoc, mul_one_div_cancel hv.ne', one_mul]

/-- Continuity of `y ↦ weightedPartialMean v y j k` on `Fin n → ℝ`. -/
lemma continuous_weightedPartialMean {n : ℕ} (v : Fin n → ℝ) (j k : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ weightedPartialMean v y j k) := by
  unfold weightedPartialMean; fun_prop

/-- Measurability of `y ↦ weightedPartialMean v y j k` on `Fin n → ℝ`. -/
lemma measurable_weightedPartialMean {n : ℕ} (v : Fin n → ℝ) (j k : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ weightedPartialMean v y j k) :=
  (continuous_weightedPartialMean v j k).measurable

namespace ExponentialDispersionFamily

section PartialSums

variable (F : ExponentialDispersionFamily)

/-- Closure of `F.indexSet` under `aggVolume` when `j ≤ k` and `v i / φ ∈ F.indexSet`. -/
lemma aggVolume_div_mem_indexSet {n : ℕ} {v : Fin n → ℝ} {φ : ℝ} {j k : Fin n} (hjk : j ≤ k)
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet) :
    aggVolume v j k / φ ∈ F.indexSet :=
  F.sum_div_mem_indexSet (Finset.nonempty_Icc.mpr hjk) hw

private lemma map_pi_weightedPartialMean_const {n : ℕ} {v : Fin n → ℝ} {θ₀ φ : ℝ} {j k : Fin n}
    (hjk : j ≤ k) (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet) (hθ₀ : θ₀ ∈ interior F.domain) :
    (Measure.pi fun i : ↥(Finset.Icc j k) ↦ F.edfMeasure θ₀ (v i.1) φ).map
      (fun x : ↥(Finset.Icc j k) → ℝ ↦ (1 / aggVolume v j k) * ∑ i, v i.1 * x i) =
      F.edfMeasure θ₀ (aggVolume v j k) φ := by
  set s := Finset.Icc j k
  set μ : ↥s → Measure ℝ := fun i ↦ F.edfMeasure θ₀ (v i.1) φ
  have : ∀ i : ↥s, IsProbabilityMeasure (μ i) :=
    fun i ↦ F.isProbabilityMeasure_edfMeasure (hw i.1 i.2) (interior_subset hθ₀)
  have hne : (Finset.univ : Finset ↥s).Nonempty := by
    rw [Finset.univ_eq_attach]; exact (Finset.nonempty_Icc.mpr hjk).attach
  have hindep : iIndepFun (fun (i : ↥s) (x : ↥s → ℝ) ↦ x i) (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i ∈ (Finset.univ : Finset ↥s),
      HasLaw (fun x : ↥s → ℝ ↦ x i) (F.edfMeasure θ₀ (v i.1) φ) (Measure.pi μ) :=
    fun i _ ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval μ i).map_eq⟩
  have hconv := F.hasLaw_weightedAvg_edfMeasure hne (fun i _ ↦ hw i.1 i.2) hθ₀ hindep hlaw
  have hsum_v : (∑ i : ↥s, v i.1) = aggVolume v j k := by
    rw [Finset.univ_eq_attach, s.sum_attach v, aggVolume_def]
  simpa only [hsum_v] using hconv.map_eq

private lemma map_weightedPartialMean_eq_map_pi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin n → Ω → ℝ} {θ v : Fin n → ℝ} {φ : ℝ} {j k : Fin n}
    (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    P.map (fun ω ↦ weightedPartialMean v (fun m ↦ Y m ω) j k) =
      (Measure.pi fun i : ↥(Finset.Icc j k) ↦ F.edfMeasure (θ i.1) (v i.1) φ).map
        (fun x : ↥(Finset.Icc j k) → ℝ ↦ (1 / aggVolume v j k) * ∑ i, v i.1 * x i) := by
  set s := Finset.Icc j k
  have := hindep.isProbabilityMeasure
  have hindep_s : iIndepFun (fun (i : ↥s) ω ↦ Y i.1 ω) P := iIndepFun_iff_finset.mp hindep s
  have hpi : P.map (fun ω (i : ↥s) ↦ Y i.1 ω) =
      Measure.pi fun i : ↥s ↦ F.edfMeasure (θ i.1) (v i.1) φ :=
    (hindep_s.map_fun_eq_pi_map fun (i : ↥s) ↦ (hlaw i.1 i.2).aemeasurable).trans
      (congrArg Measure.pi (funext fun i : ↥s ↦ (hlaw i.1 i.2).map_eq))
  let g : (↥s → ℝ) → ℝ := fun x ↦ (1 / aggVolume v j k) * ∑ i, v i.1 * x i
  have hg_meas : Measurable g := by fun_prop
  have htuple_meas : AEMeasurable (fun ω (i : ↥s) ↦ Y i.1 ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i.1 i.2).aemeasurable
  rw [← hpi, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable htuple_meas]
  congr 1 with ω; simp only [Function.comp_apply, g, weightedPartialMean_def]
  rw [Finset.univ_eq_attach, s.sum_attach fun i ↦ v i * Y i ω]

private lemma monotone_weightedPartialMean_pi {n : ℕ} {v : Fin n → ℝ} {φ : ℝ} {j k : Fin n}
    (hjk : j ≤ k) (hφ : 0 < φ) (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet) :
    Monotone fun x : ↥(Finset.Icc j k) → ℝ ↦ (1 / aggVolume v j k) * ∑ i, v i.1 * x i := by
  have hV_pos : 0 < aggVolume v j k :=
    F.pos_of_div_mem_indexSet hφ (F.aggVolume_div_mem_indexSet hjk hw)
  exact fun x y hxy ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxy i) (F.pos_of_div_mem_indexSet hφ (hw i.1 i.2)).le)
    (one_div_nonneg.mpr hV_pos.le)

/-- Lower stochastic dominance bound on `Z_{j:k}`: for independent EDF responses with `θ j ≤ θ i`
on `Finset.Icc j k`, `F.edfMeasure (θ j) (aggVolume v j k) φ` is stochastically dominated by the
law of `weightedPartialMean v Y j k`. -/
theorem isStochasticallyDominated_weightedPartialMean_lower {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k) {θ v : Fin n → ℝ} {φ : ℝ} (hφ : 0 < φ)
    {Y : Fin n → Ω → ℝ} (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ j ≤ θ i) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    ProbabilityTheory.IsStochasticallyDominated
      (F.edfMeasure (θ j) (aggVolume v j k) φ)
      (P.map fun ω ↦ weightedPartialMean v (fun m ↦ Y m ω) j k) := by
  set s := Finset.Icc j k
  have hj_mem : j ∈ s := Finset.left_mem_Icc.mpr hjk
  set μ_lo : ↥s → Measure ℝ := fun i ↦ F.edfMeasure (θ j) (v i.1) φ
  set μ_mid : ↥s → Measure ℝ := fun i ↦ F.edfMeasure (θ i.1) (v i.1) φ
  have : ∀ i : ↥s, IsProbabilityMeasure (μ_lo i) :=
    fun i ↦ F.isProbabilityMeasure_edfMeasure (hw i.1 i.2) (interior_subset (hθ j hj_mem))
  have hcoord : ∀ i : ↥s, ProbabilityTheory.IsStochasticallyDominated (μ_lo i) (μ_mid i) :=
    fun i ↦ F.isStochasticallyDominated_edfMeasure_of_le (hw i.1 i.2)
      (interior_subset (hθ j hj_mem)) (interior_subset (hθ i.1 i.2)) (hmono i.1 i.2)
  rw [← F.map_pi_weightedPartialMean_const hjk hw (hθ j hj_mem),
    F.map_weightedPartialMean_eq_map_pi hindep hlaw]
  exact (ProbabilityTheory.IsStochasticallyDominated.pi hcoord).map
    (F.monotone_weightedPartialMean_pi hjk hφ hw) (by fun_prop)

/-- Upper stochastic dominance bound on `Z_{j:k}`: for independent EDF responses with `θ i ≤ θ k`
on `Finset.Icc j k`, the law of `weightedPartialMean v Y j k` is stochastically dominated by
`F.edfMeasure (θ k) (aggVolume v j k) φ`. -/
theorem isStochasticallyDominated_weightedPartialMean_upper {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k) {θ v : Fin n → ℝ} {φ : ℝ} (hφ : 0 < φ)
    {Y : Fin n → Ω → ℝ} (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ i ≤ θ k) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    ProbabilityTheory.IsStochasticallyDominated
      (P.map fun ω ↦ weightedPartialMean v (fun m ↦ Y m ω) j k)
      (F.edfMeasure (θ k) (aggVolume v j k) φ) := by
  set s := Finset.Icc j k
  have hk_mem : k ∈ s := Finset.right_mem_Icc.mpr hjk
  set μ_mid : ↥s → Measure ℝ := fun i ↦ F.edfMeasure (θ i.1) (v i.1) φ
  set μ_hi : ↥s → Measure ℝ := fun i ↦ F.edfMeasure (θ k) (v i.1) φ
  have : ∀ i : ↥s, IsProbabilityMeasure (μ_mid i) :=
    fun i ↦ F.isProbabilityMeasure_edfMeasure (hw i.1 i.2) (interior_subset (hθ i.1 i.2))
  have hcoord : ∀ i : ↥s, ProbabilityTheory.IsStochasticallyDominated (μ_mid i) (μ_hi i) :=
    fun i ↦ F.isStochasticallyDominated_edfMeasure_of_le (hw i.1 i.2)
      (interior_subset (hθ i.1 i.2)) (interior_subset (hθ k hk_mem)) (hmono i.1 i.2)
  rw [F.map_weightedPartialMean_eq_map_pi hindep hlaw,
    ← F.map_pi_weightedPartialMean_const hjk hw (hθ k hk_mem)]
  exact (ProbabilityTheory.IsStochasticallyDominated.pi hcoord).map
    (F.monotone_weightedPartialMean_pi hjk hφ hw) (by fun_prop)

private lemma aemeasurable_weightedPartialMean_of_aemeasurable {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (v : Fin n → ℝ) {Y : Fin n → Ω → ℝ} (j k : Fin n)
    (hY : ∀ i ∈ Finset.Icc j k, AEMeasurable (Y i) P) :
    AEMeasurable (fun ω ↦ weightedPartialMean v (fun m ↦ Y m ω) j k) P :=
  ((Finset.Icc j k).aemeasurable_fun_sum fun i hi ↦
    (hY i hi).const_mul (v i)).const_mul (1 / aggVolume v j k)

/-- Upper confidence bound on `κ'(θ j)` via `Z_{j:k}`: `P(κ'(θ j) ≤ u^δ(Z_{j:k})) ≥ 1 - δ`. -/
theorem prob_mean_le_singleUpperBound_weightedPartialMean (hnd : F.IsNondegenerate) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k)
    {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ j ≤ θ i) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - δ ≤ P.real {ω | ((deriv F.cumulant (θ j) : ℝ) : EReal) ≤
      F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ} := by
  have hj_mem : j ∈ Finset.Icc j k := Finset.left_mem_Icc.mpr hjk
  have hV : aggVolume v j k / φ ∈ F.indexSet := F.aggVolume_div_mem_indexSet hjk hw
  have hZ_meas := aemeasurable_weightedPartialMean_of_aemeasurable v j k fun i hi ↦
    (hlaw i hi).aemeasurable
  set U : Set ℝ :=
    {y : ℝ | ((deriv F.cumulant (θ j) : ℝ) : EReal) ≤ F.singleUpperBound δ y (aggVolume v j k) φ}
  have hU_meas : MeasurableSet U :=
    measurableSet_Ici.preimage (F.measurable_singleUpperBound_y δ (aggVolume v j k) φ)
  have hU_upper : IsUpperSet U :=
    fun _ _ hy hy₁ ↦ hy₁.trans (F.monotone_singleUpperBound_y δ (aggVolume v j k) φ hy)
  have hst := F.isStochasticallyDominated_weightedPartialMean_lower hjk hφ hw hθ hmono hindep hlaw
  have := F.isProbabilityMeasure_edfMeasure hV (interior_subset (hθ j hj_mem))
  have := hst.isProbabilityMeasure_right
  have h1 := F.measureReal_deriv_le_singleUpperBound_ge hnd hV (hθ j hj_mem) hδ
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) (hst.measure_upperSet_le hU_meas hU_upper)
  rw [← measureReal_def, ← measureReal_def,
    map_measureReal_apply_of_aemeasurable hZ_meas hU_meas] at h2
  exact h1.trans h2

/-- Expectation form of `prob_mean_le_singleUpperBound_weightedPartialMean` with `𝔼[Y j]`. -/
theorem prob_expectation_le_singleUpperBound_weightedPartialMean (hnd : F.IsNondegenerate) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k)
    {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ j ≤ θ i) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - δ ≤ P.real {ω | ((∫ x, Y j x ∂P : ℝ) : EReal) ≤
      F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ} := by
  have hj_mem : j ∈ Finset.Icc j k := Finset.left_mem_Icc.mpr hjk
  rw [F.integral_of_hasLaw_edfMeasure (hlaw j hj_mem) (hw j hj_mem) (hθ j hj_mem)]
  exact F.prob_mean_le_singleUpperBound_weightedPartialMean hnd hjk hφ hδ hw hθ hmono hindep hlaw

/-- Lower confidence bound on `κ'(θ k)` via `Z_{j:k}`: `P(l^δ(Z_{j:k}) ≤ κ'(θ k)) ≥ 1 - δ`. -/
theorem prob_singleLowerBound_weightedPartialMean_le_mean (hnd : F.IsNondegenerate) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k)
    {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ i ≤ θ k) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - δ ≤ P.real {ω |
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ ≤
        ((deriv F.cumulant (θ k) : ℝ) : EReal)} := by
  have hk_mem : k ∈ Finset.Icc j k := Finset.right_mem_Icc.mpr hjk
  have hV : aggVolume v j k / φ ∈ F.indexSet := F.aggVolume_div_mem_indexSet hjk hw
  have hZ_meas := aemeasurable_weightedPartialMean_of_aemeasurable v j k fun i hi ↦
    (hlaw i hi).aemeasurable
  set L : Set ℝ :=
    {y : ℝ | F.singleLowerBound δ y (aggVolume v j k) φ ≤ ((deriv F.cumulant (θ k) : ℝ) : EReal)}
  have hL_meas : MeasurableSet L :=
    measurableSet_Iic.preimage (F.measurable_singleLowerBound_y hV δ)
  have hL_lower : IsLowerSet L :=
    fun _ _ hy hy₂ ↦ (F.monotone_singleLowerBound_y hV δ hy).trans hy₂
  have hst := F.isStochasticallyDominated_weightedPartialMean_upper hjk hφ hw hθ hmono hindep hlaw
  have := F.isProbabilityMeasure_edfMeasure hV (interior_subset (hθ k hk_mem))
  have := hst.isProbabilityMeasure_left
  have h1 := F.measureReal_singleLowerBound_le_deriv_ge hnd hV (hθ k hk_mem) hδ
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) (hst.measure_lowerSet_le hL_meas hL_lower)
  rw [← measureReal_def, ← measureReal_def,
    map_measureReal_apply_of_aemeasurable hZ_meas hL_meas] at h2
  exact h1.trans h2

/-- Expectation form of `prob_singleLowerBound_weightedPartialMean_le_mean` with `𝔼[Y k]`. -/
theorem prob_singleLowerBound_weightedPartialMean_le_expectation (hnd : F.IsNondegenerate) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k)
    {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono : ∀ i ∈ Finset.Icc j k, θ i ≤ θ k) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - δ ≤ P.real {ω |
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ ≤
        ((∫ x, Y k x ∂P : ℝ) : EReal)} := by
  have hk_mem : k ∈ Finset.Icc j k := Finset.right_mem_Icc.mpr hjk
  rw [F.integral_of_hasLaw_edfMeasure (hlaw k hk_mem) (hw k hk_mem) (hθ k hk_mem)]
  exact F.prob_singleLowerBound_weightedPartialMean_le_mean hnd hjk hφ hδ hw hθ hmono hindep hlaw

end PartialSums

end ExponentialDispersionFamily

/-! ### Ordered Pair Sets, Union Bounds, and Calibration Bands -/

/-- A finite set `J` of index pairs `(j, k) ∈ Fin n × Fin n` is an ordered pair set if `j ≤ k` for
every `(j, k) ∈ J`. -/
def IsOrderedPairSet {n : ℕ} (J : Finset (Fin n × Fin n)) : Prop := ∀ p ∈ J, p.1 ≤ p.2

lemma isOrderedPairSet_def {n : ℕ} (J : Finset (Fin n × Fin n)) :
    IsOrderedPairSet J = (∀ p ∈ J, p.1 ≤ p.2) := by rfl

@[simp, grind =]
lemma isOrderedPairSet_iff {n : ℕ} {J : Finset (Fin n × Fin n)} :
    IsOrderedPairSet J ↔ ∀ p ∈ J, p.1 ≤ p.2 := by rfl

lemma IsOrderedPairSet.subset {n : ℕ} {J₁ J₂ : Finset (Fin n × Fin n)} (h₂ : IsOrderedPairSet J₂)
    (hsub : J₁ ⊆ J₂) : IsOrderedPairSet J₁ := fun p hp ↦ h₂ p (hsub hp)

/-- The full set `J^{full} = {(j, k) ∈ Fin n × Fin n | j ≤ k}` of all ordered index pairs. -/
def fullOrderedPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2

lemma fullOrderedPairs_def (n : ℕ) :
    fullOrderedPairs n = Finset.univ.filter fun p ↦ p.1 ≤ p.2 := by rfl

@[simp, grind =]
lemma mem_fullOrderedPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ fullOrderedPairs n ↔ p.1 ≤ p.2 := by
  simp only [fullOrderedPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]

lemma isOrderedPairSet_fullOrderedPairs (n : ℕ) : IsOrderedPairSet (fullOrderedPairs n) :=
  fun _ hp ↦ mem_fullOrderedPairs_iff.mp hp

lemma subset_fullOrderedPairs_of_isOrderedPairSet {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) : J ⊆ fullOrderedPairs n :=
  fun p hp ↦ mem_fullOrderedPairs_iff.mpr (hJ p hp)

/-- Cardinality identity `|(fullOrderedPairs n)| = n * (n + 1) / 2`. -/
theorem card_fullOrderedPairs (n : ℕ) : (fullOrderedPairs n).card = n * (n + 1) / 2 := by
  set lo := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  set hi := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1
  set diag := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2
  have hdiag_card : diag.card = n := by
    have heq : diag = Finset.univ.image fun i : Fin n ↦ (i, i) := by
      ext ⟨a, b⟩; simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨i, ha, hb⟩ ↦ ha.symm.trans hb⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hswap : hi = lo.image Prod.swap := by
    ext ⟨a, b⟩; simp only [hi, lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨b, a, h, rfl, rfl⟩, fun ⟨x, y, hxy, h1, h2⟩ ↦ h1 ▸ h2 ▸ hxy⟩
  have hcard_hi : hi.card = lo.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hfull_eq : fullOrderedPairs n = diag ∪ lo := by
    ext p; simp only [mem_fullOrderedPairs_iff, Finset.mem_union, diag, lo, Finset.mem_filter,
      Finset.mem_univ, true_and, le_iff_eq_or_lt]
  have hdisj₁ : Disjoint diag lo := Finset.disjoint_filter.mpr fun _ _ heq hlt ↦ heq.not_lt hlt
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = fullOrderedPairs n ∪ hi := by
    ext p; simp only [Finset.mem_univ, Finset.mem_union, mem_fullOrderedPairs_iff, hi,
      Finset.mem_filter, true_and, le_or_gt]
  have hdisj₂ : Disjoint (fullOrderedPairs n) hi :=
    Finset.disjoint_left.mpr fun _ hle hgt ↦
      (mem_fullOrderedPairs_iff.mp hle).not_gt (Finset.mem_filter.mp hgt).2
  have hcard_full : (fullOrderedPairs n).card = n + lo.card := by
    rw [hfull_eq, Finset.card_union_of_disjoint hdisj₁, hdiag_card]
  have hcard_univ : n * n = (fullOrderedPairs n).card + lo.card := by
    have h := congrArg Finset.card huniv
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj₂, hcard_hi] using h
  have hmul : n * (n + 1) = n * n + n := Nat.mul_add_one n n
  omega

/-- Ordered index pairs `J^{distinct} = {(j, k) ∈ D ×ˢ D | j ≤ k}` restricted to a subset `D`. -/
def distinctOrderedPairs {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (D ×ˢ D).filter fun p ↦ p.1 ≤ p.2

lemma distinctOrderedPairs_def {n : ℕ} (D : Finset (Fin n)) :
    distinctOrderedPairs D = (D ×ˢ D).filter fun p ↦ p.1 ≤ p.2 := by rfl

@[simp, grind =]
lemma mem_distinctOrderedPairs_iff {n : ℕ} {D : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ distinctOrderedPairs D ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ≤ p.2 := by
  simp only [distinctOrderedPairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma isOrderedPairSet_distinctOrderedPairs {n : ℕ} (D : Finset (Fin n)) :
    IsOrderedPairSet (distinctOrderedPairs D) :=
  fun _ hp ↦ (mem_distinctOrderedPairs_iff.mp hp).2.2

/-- A subset `D : Finset (Fin n)` is a maximal tie-free index set for `θ` if `θ` is injective on
`D` and `D` has maximum cardinality among all subsets on which `θ` is injective. -/
def IsMaximalDistinctIndexSet {n : ℕ} (θ : Fin n → ℝ) (D : Finset (Fin n)) : Prop :=
  Set.InjOn θ D ∧ ∀ D' : Finset (Fin n), Set.InjOn θ D' → D'.card ≤ D.card

lemma isMaximalDistinctIndexSet_def {n : ℕ} (θ : Fin n → ℝ) (D : Finset (Fin n)) :
    IsMaximalDistinctIndexSet θ D =
      (Set.InjOn θ D ∧ ∀ D' : Finset (Fin n), Set.InjOn θ D' → D'.card ≤ D.card) := by rfl

@[simp, grind =]
lemma isMaximalDistinctIndexSet_iff {n : ℕ} {θ : Fin n → ℝ} {D : Finset (Fin n)} :
    IsMaximalDistinctIndexSet θ D ↔
      Set.InjOn θ D ∧ ∀ D' : Finset (Fin n), Set.InjOn θ D' → D'.card ≤ D.card := by rfl

/-- Every parameter vector `θ : Fin n → ℝ` admits a maximal tie-free index subset `D`. -/
theorem exists_isMaximalDistinctIndexSet {n : ℕ} (θ : Fin n → ℝ) :
    ∃ D : Finset (Fin n), IsMaximalDistinctIndexSet θ D := by
  classical
  let S := Finset.univ.filter fun D : Finset (Fin n) ↦ Set.InjOn θ D
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  have himg : (S.image Finset.card).Nonempty := hne.image Finset.card
  obtain ⟨D, hDS, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image Finset.card) himg)
  refine ⟨D, (Finset.mem_filter.mp hDS).2, fun D' hD' ↦ hmax ▸ Finset.le_max' _ _ ?_⟩
  exact Finset.mem_image.mpr ⟨D', Finset.mem_filter.mpr ⟨Finset.mem_univ D', hD'⟩, rfl⟩

private lemma probReal_compl_nullMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : NullMeasurableSet E P) :
    P.real Eᶜ = 1 - P.real E := by
  have hadd := measure_add_measure_compl₀ (μ := P) hE
  rw [measure_univ] at hadd
  have hreal : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ), hadd, ENNReal.toReal_one]
  linarith

private lemma probReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} (h₁ : NullMeasurableSet E₁ P)
    (h₂ : NullMeasurableSet E₂ P) {a₁ a₂ : ℝ} (ha₁ : 1 - a₁ ≤ P.real E₁)
    (ha₂ : 1 - a₂ ≤ P.real E₂) : 1 - (a₁ + a₂) ≤ P.real (E₁ ∩ E₂) := by
  have hcompl := probReal_compl_nullMeasurable (h₁.inter h₂)
  have hsub : P.real (E₁ ∩ E₂)ᶜ ≤ P.real E₁ᶜ + P.real E₂ᶜ := by
    rw [compl_inter, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P E₁ᶜ) (measure_ne_top P E₂ᶜ)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      (measure_union_le E₁ᶜ E₂ᶜ)
  linarith [probReal_compl_nullMeasurable h₁, probReal_compl_nullMeasurable h₂]

private lemma probReal_forall_finset_ge {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset α) {E : α → Set Ω}
    (hnull : ∀ a ∈ s, NullMeasurableSet (E a) P) {c : ℝ}
    (hc : ∀ a ∈ s, 1 - c ≤ P.real (E a)) :
    1 - (s.card : ℝ) * c ≤ P.real {ω | ∀ a ∈ s, ω ∈ E a} := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hset : {ω | ∀ b ∈ Finset.cons a t hat, ω ∈ E b} = E a ∩ {ω | ∀ b ∈ t, ω ∈ E b} := by
      ext ω; simp only [Finset.mem_cons, forall_eq_or_imp, mem_ofPred_eq, mem_inter_iff]
    have ht_null : NullMeasurableSet {ω | ∀ b ∈ t, ω ∈ E b} P := by
      rw [show {ω | ∀ b ∈ t, ω ∈ E b} = ⋂ b ∈ t, E b by ext ω; simp]
      exact NullMeasurableSet.biInter t.countable_toSet fun b hb ↦
        hnull b (Finset.mem_cons_of_mem hb)
    have hstep := probReal_inter_ge (hnull a (Finset.mem_cons_self a t)) ht_null
      (hc a (Finset.mem_cons_self a t))
      (ih (fun b hb ↦ hnull b (Finset.mem_cons_of_mem hb))
        fun b hb ↦ hc b (Finset.mem_cons_of_mem hb))
    rw [hset, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

namespace ExponentialDispersionFamily

section CalibrationBands

variable (F : ExponentialDispersionFamily)

/-- Simultaneous `1 - 2 * δ` coverage for a single ordered pair `j ≤ k`: both
`κ'(θ j) ≤ u^δ(Z_{j:k})` and `l^δ(Z_{j:k}) ≤ κ'(θ k)` hold with probability at least `1 - 2 * δ`. -/
theorem prob_pair_singleBounds_ge (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {j k : Fin n} (hjk : j ≤ k) {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ)
    (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i ∈ Finset.Icc j k, v i / φ ∈ F.indexSet)
    (hθ : ∀ i ∈ Finset.Icc j k, θ i ∈ interior F.domain)
    (hmono_lo : ∀ i ∈ Finset.Icc j k, θ j ≤ θ i)
    (hmono_hi : ∀ i ∈ Finset.Icc j k, θ i ≤ θ k) (hindep : iIndepFun Y P)
    (hlaw : ∀ i ∈ Finset.Icc j k, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - 2 * δ ≤ P.real {ω |
      ((deriv F.cumulant (θ j) : ℝ) : EReal) ≤
        F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ ∧
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) j k) (aggVolume v j k) φ ≤
        ((deriv F.cumulant (θ k) : ℝ) : EReal)} := by
  have := hindep.isProbabilityMeasure
  have hV : aggVolume v j k / φ ∈ F.indexSet := F.aggVolume_div_mem_indexSet hjk hw
  have hZ_meas := aemeasurable_weightedPartialMean_of_aemeasurable v j k fun i hi ↦
    (hlaw i hi).aemeasurable
  have hnull₁ := hZ_meas.nullMeasurable
    ((measurableSet_Ici : MeasurableSet (Set.Ici ((deriv F.cumulant (θ j) : ℝ) : EReal))).preimage
      (F.measurable_singleUpperBound_y δ (aggVolume v j k) φ))
  have hnull₂ := hZ_meas.nullMeasurable
    ((measurableSet_Iic : MeasurableSet (Set.Iic ((deriv F.cumulant (θ k) : ℝ) : EReal))).preimage
      (F.measurable_singleLowerBound_y hV δ))
  have hstep := probReal_inter_ge hnull₁ hnull₂
    (F.prob_mean_le_singleUpperBound_weightedPartialMean hnd hjk hφ hδ hw hθ hmono_lo hindep hlaw)
    (F.prob_singleLowerBound_weightedPartialMean_le_mean hnd hjk hφ hδ hw hθ hmono_hi hindep hlaw)
  exact (by ring : 1 - 2 * δ = 1 - (δ + δ)).trans_le hstep

/-- Simultaneous `1 - 2 * |J| * δ` union-bound coverage across an arbitrary set `J` of ordered
index pairs: with probability at least `1 - 2 * J.card * δ`, both endpoint bounds hold for every
`(j, k) ∈ J`. -/
theorem prob_forall_orderedPairs_singleBounds_ge (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - 2 * (J.card : ℝ) * δ ≤ P.real {ω | ∀ p ∈ J,
      ((deriv F.cumulant (θ p.1) : ℝ) : EReal) ≤
        F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ∧
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ≤
        ((deriv F.cumulant (θ p.2) : ℝ) : EReal)} := by
  have := hindep.isProbabilityMeasure
  have hstep := probReal_forall_finset_ge (P := P) J
    (E := fun p ↦ {ω |
      ((deriv F.cumulant (θ p.1) : ℝ) : EReal) ≤
        F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ∧
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ≤
        ((deriv F.cumulant (θ p.2) : ℝ) : EReal)})
    (fun p hp ↦ by
      have hV := F.aggVolume_div_mem_indexSet (hJ p hp) fun i _ ↦ hw i
      have hZ := aemeasurable_weightedPartialMean_of_aemeasurable v p.1 p.2 fun i _ ↦
        (hlaw i).aemeasurable
      exact (hZ.nullMeasurable (measurableSet_Ici.preimage
        (F.measurable_singleUpperBound_y δ (aggVolume v p.1 p.2) φ))).inter
        (hZ.nullMeasurable (measurableSet_Iic.preimage (F.measurable_singleLowerBound_y hV δ))))
    (c := 2 * δ)
    (fun p hp ↦ F.prob_pair_singleBounds_ge hnd (hJ p hp) hφ hδ (fun i _ ↦ hw i) (fun i _ ↦ hθ i)
      (fun _ hi ↦ hmono (Finset.mem_Icc.mp hi).1) (fun _ hi ↦ hmono (Finset.mem_Icc.mp hi).2)
      hindep fun i _ ↦ hlaw i)
  exact (by ring : 1 - 2 * (J.card : ℝ) * δ = 1 - (J.card : ℝ) * (2 * δ)).trans_le hstep

/-- Expectation form of `prob_forall_orderedPairs_singleBounds_ge` with `𝔼[Y p.1]` and
`𝔼[Y p.2]`. -/
theorem prob_forall_orderedPairs_singleBounds_expectation_ge (hnd : F.IsNondegenerate) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) {θ v : Fin n → ℝ} {φ δ : ℝ} (hφ : 0 < φ) (hδ : δ ∈ Set.Ioo 0 1)
    {Y : Fin n → Ω → ℝ} (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain)
    (hmono : Monotone θ) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - 2 * (J.card : ℝ) * δ ≤ P.real {ω | ∀ p ∈ J,
      ((∫ x, Y p.1 x ∂P : ℝ) : EReal) ≤
        F.singleUpperBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ∧
      F.singleLowerBound δ (weightedPartialMean v (fun m ↦ Y m ω) p.1 p.2)
          (aggVolume v p.1 p.2) φ ≤
        ((∫ x, Y p.2 x ∂P : ℝ) : EReal)} := by
  have heq : ∀ i, ∫ x, Y i x ∂P = deriv F.cumulant (θ i) :=
    fun i ↦ F.integral_of_hasLaw_edfMeasure (hlaw i) (hw i) (hθ i)
  simp_rw [heq]
  exact F.prob_forall_orderedPairs_singleBounds_ge hnd hJ hφ hδ hw hθ hmono hindep hlaw

/-- Lower calibration band `L_{Y, i}` at level `δ` with respect to ranking `r` and pair set `J`,
adopting the empty-slice convention `sup ∅ = F.meanInf`. -/
noncomputable def lowerBandAtDelta {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ δ : ℝ) (i : Fin n) : EReal :=
  F.meanInf ⊔ (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
    F.singleLowerBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ

lemma lowerBandAtDelta_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ δ : ℝ) (i : Fin n) :
    F.lowerBandAtDelta J r v y φ δ i = F.meanInf ⊔ (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
      F.singleLowerBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ := by rfl

/-- Upper calibration band `U_{Y, i}` at level `δ` with respect to ranking `r` and pair set `J`,
adopting the empty-slice convention `inf ∅ = F.meanSup`. -/
noncomputable def upperBandAtDelta {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ δ : ℝ) (i : Fin n) : EReal :=
  F.meanSup ⊓ (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦
    F.singleUpperBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ

lemma upperBandAtDelta_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ δ : ℝ) (i : Fin n) :
    F.upperBandAtDelta J r v y φ δ i = F.meanSup ⊓ (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦
      F.singleUpperBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ := by rfl

/-- Simultaneous lower calibration band `L^α_{Y, i}` at `δ = α / (2 * J.card)`. -/
noncomputable def calibrationLowerBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) : EReal :=
  F.lowerBandAtDelta J r v y φ (α / (2 * (J.card : ℝ))) i

lemma calibrationLowerBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) :
    F.calibrationLowerBand J r v y φ α i =
      F.lowerBandAtDelta J r v y φ (α / (2 * (J.card : ℝ))) i := by rfl

/-- Simultaneous upper calibration band `U^α_{Y, i}` at `δ = α / (2 * J.card)`. -/
noncomputable def calibrationUpperBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) : EReal :=
  F.upperBandAtDelta J r v y φ (α / (2 * (J.card : ℝ))) i

lemma calibrationUpperBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) :
    F.calibrationUpperBand J r v y φ α i =
      F.upperBandAtDelta J r v y φ (α / (2 * (J.card : ℝ))) i := by rfl

/-- When `{p ∈ J | r p.2 ≤ r i} = ∅`, `F.lowerBandAtDelta` equals `F.meanInf`. -/
lemma lowerBandAtDelta_eq_meanInf_of_filter_empty {n : ℕ} {J : Finset (Fin n × Fin n)}
    {r : Fin n → ℝ} (v y : Fin n → ℝ) (φ δ : ℝ) {i : Fin n}
    (hemp : J.filter (fun p ↦ r p.2 ≤ r i) = ∅) :
    F.lowerBandAtDelta J r v y φ δ i = F.meanInf := by
  rw [lowerBandAtDelta_def, hemp, Finset.sup_empty, sup_bot_eq]

/-- When `{p ∈ J | r i ≤ r p.1} = ∅`, `F.upperBandAtDelta` equals `F.meanSup`. -/
lemma upperBandAtDelta_eq_meanSup_of_filter_empty {n : ℕ} {J : Finset (Fin n × Fin n)}
    {r : Fin n → ℝ} (v y : Fin n → ℝ) (φ δ : ℝ) {i : Fin n}
    (hemp : J.filter (fun p ↦ r i ≤ r p.1) = ∅) :
    F.upperBandAtDelta J r v y φ δ i = F.meanSup := by
  rw [upperBandAtDelta_def, hemp, Finset.inf_empty, inf_top_eq]

/-- When `interior F.domain` and `{p ∈ J | r p.2 ≤ r i}` are nonempty, `F.lowerBandAtDelta` equals
the `Finset.sup` over `{p ∈ J | r p.2 ≤ r i}`. -/
lemma lowerBandAtDelta_eq_sup_of_filter_nonempty (hne_dom : (interior F.domain).Nonempty) {n : ℕ}
    {J : Finset (Fin n × Fin n)} {r : Fin n → ℝ} (v y : Fin n → ℝ) (φ δ : ℝ) {i : Fin n}
    (hne : (J.filter fun p ↦ r p.2 ≤ r i).Nonempty) :
    F.lowerBandAtDelta J r v y φ δ i = (J.filter fun p ↦ r p.2 ≤ r i).sup fun p ↦
      F.singleLowerBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ := by
  obtain ⟨p₀, hp₀⟩ := hne
  let g : Fin n × Fin n → EReal := fun p ↦
    F.singleLowerBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ
  have h1 : F.meanInf ≤ g p₀ := F.meanInf_le_singleLowerBound hne_dom δ _ _ φ
  have h2 : g p₀ ≤ (J.filter fun p ↦ r p.2 ≤ r i).sup g := Finset.le_sup hp₀
  rw [lowerBandAtDelta_def, sup_eq_right]
  exact h1.trans h2

/-- When `interior F.domain` and `{p ∈ J | r i ≤ r p.1}` are nonempty, `F.upperBandAtDelta` equals
the `Finset.inf` over `{p ∈ J | r i ≤ r p.1}`. -/
lemma upperBandAtDelta_eq_inf_of_filter_nonempty (hne_dom : (interior F.domain).Nonempty) {n : ℕ}
    {J : Finset (Fin n × Fin n)} {r : Fin n → ℝ} (v y : Fin n → ℝ) (φ δ : ℝ) {i : Fin n}
    (hne : (J.filter fun p ↦ r i ≤ r p.1).Nonempty) :
    F.upperBandAtDelta J r v y φ δ i = (J.filter fun p ↦ r i ≤ r p.1).inf fun p ↦
      F.singleUpperBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ := by
  obtain ⟨p₀, hp₀⟩ := hne
  let g : Fin n × Fin n → EReal := fun p ↦
    F.singleUpperBound δ (weightedPartialMean v y p.1 p.2) (aggVolume v p.1 p.2) φ
  have h1 : (J.filter fun p ↦ r i ≤ r p.1).inf g ≤ g p₀ := Finset.inf_le hp₀
  have h2 : g p₀ ≤ F.meanSup := F.singleUpperBound_le_meanSup hne_dom δ _ _ φ
  rw [upperBandAtDelta_def, inf_eq_right]
  exact h1.trans h2

/-- Two rankings inducing the same preorder produce identical lower bands. -/
lemma lowerBandAtDelta_congr_ranking {n : ℕ} (J : Finset (Fin n × Fin n)) {r₁ r₂ : Fin n → ℝ}
    (hr : ∀ a b, r₁ a ≤ r₁ b ↔ r₂ a ≤ r₂ b) (v y : Fin n → ℝ) (φ δ : ℝ) (i : Fin n) :
    F.lowerBandAtDelta J r₁ v y φ δ i = F.lowerBandAtDelta J r₂ v y φ δ i := by
  rw [lowerBandAtDelta_def, lowerBandAtDelta_def]; congr 2
  exact Finset.filter_congr fun p _ ↦ hr p.2 i

/-- Two rankings inducing the same preorder produce identical upper bands. -/
lemma upperBandAtDelta_congr_ranking {n : ℕ} (J : Finset (Fin n × Fin n)) {r₁ r₂ : Fin n → ℝ}
    (hr : ∀ a b, r₁ a ≤ r₁ b ↔ r₂ a ≤ r₂ b) (v y : Fin n → ℝ) (φ δ : ℝ) (i : Fin n) :
    F.upperBandAtDelta J r₁ v y φ δ i = F.upperBandAtDelta J r₂ v y φ δ i := by
  rw [upperBandAtDelta_def, upperBandAtDelta_def]; congr 2
  exact Finset.filter_congr fun p _ ↦ hr i p.1

/-- Under `F.IsNondegenerate` and `θ i ∈ interior F.domain`, ranking by `κ'(θ i)` yields the same
lower calibration band as ranking by `θ i`. -/
theorem calibrationLowerBand_deriv_cumulant_eq (hnd : F.IsNondegenerate) {n : ℕ}
    (J : Finset (Fin n × Fin n)) {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ interior F.domain)
    (v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.calibrationLowerBand J (fun m ↦ deriv F.cumulant (θ m)) v y φ α i =
      F.calibrationLowerBand J θ v y φ α i :=
  F.lowerBandAtDelta_congr_ranking J
    (fun a b ↦ (F.strictMonoOn_deriv_cumulant hnd).le_iff_le (hθ a) (hθ b)) v y φ _ i

/-- Under `F.IsNondegenerate` and `θ i ∈ interior F.domain`, ranking by `κ'(θ i)` yields the same
upper calibration band as ranking by `θ i`. -/
theorem calibrationUpperBand_deriv_cumulant_eq (hnd : F.IsNondegenerate) {n : ℕ}
    (J : Finset (Fin n × Fin n)) {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ interior F.domain)
    (v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.calibrationUpperBand J (fun m ↦ deriv F.cumulant (θ m)) v y φ α i =
      F.calibrationUpperBand J θ v y φ α i :=
  F.upperBandAtDelta_congr_ranking J
    (fun a b ↦ (F.strictMonoOn_deriv_cumulant hnd).le_iff_le (hθ a) (hθ b)) v y φ _ i

/-- Fixed-`δ` monotonicity of `F.lowerBandAtDelta` under `J₁ ⊆ J₂`. -/
theorem lowerBandAtDelta_mono_pairs {n : ℕ} {J₁ J₂ : Finset (Fin n × Fin n)} (hJ : J₁ ⊆ J₂)
    (r v y : Fin n → ℝ) (φ δ : ℝ) (i : Fin n) :
    F.lowerBandAtDelta J₁ r v y φ δ i ≤ F.lowerBandAtDelta J₂ r v y φ δ i :=
  sup_le_sup_left (Finset.sup_mono (Finset.filter_subset_filter _ hJ)) F.meanInf

/-- Fixed-`δ` antitonicity of `F.upperBandAtDelta` under `J₁ ⊆ J₂`. -/
theorem upperBandAtDelta_anti_pairs {n : ℕ} {J₁ J₂ : Finset (Fin n × Fin n)} (hJ : J₁ ⊆ J₂)
    (r v y : Fin n → ℝ) (φ δ : ℝ) (i : Fin n) :
    F.upperBandAtDelta J₂ r v y φ δ i ≤ F.upperBandAtDelta J₁ r v y φ δ i :=
  inf_le_inf_left F.meanSup (Finset.inf_mono (Finset.filter_subset_filter _ hJ))

/-- Fixed-`J` monotonicity of `F.lowerBandAtDelta` in `δ`. -/
theorem lowerBandAtDelta_mono_delta {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (i : Fin n) :
    F.lowerBandAtDelta J r v y φ δ₁ i ≤ F.lowerBandAtDelta J r v y φ δ₂ i :=
  sup_le_sup_left (Finset.sup_mono_fun fun _ _ ↦
    F.monotone_singleLowerBound_delta _ _ _ hδ) F.meanInf

/-- Fixed-`J` antitonicity of `F.upperBandAtDelta` in `δ`. -/
theorem upperBandAtDelta_anti_delta {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (i : Fin n) :
    F.upperBandAtDelta J r v y φ δ₂ i ≤ F.upperBandAtDelta J r v y φ δ₁ i :=
  inf_le_inf_left F.meanSup <| Finset.le_inf fun _ hp ↦
    (Finset.inf_le hp).trans (F.antitone_singleUpperBound_delta _ _ _ hδ)

private lemma measurable_finset_sup_ereal {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {g : α → Ω → EReal} (hg : ∀ a ∈ s, Measurable (g a)) :
    Measurable fun ω ↦ s.sup fun a ↦ g a ω := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | cons a t hat ih =>
    simp only [Finset.sup_cons]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

private lemma measurable_finset_inf_ereal {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {g : α → Ω → EReal} (hg : ∀ a ∈ s, Measurable (g a)) :
    Measurable fun ω ↦ s.inf fun a ↦ g a ω := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.inf_empty]; exact measurable_const
  | cons a t hat ih =>
    simp only [Finset.inf_cons]
    exact (hg a (Finset.mem_cons_self a t)).min (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

/-- Measurability of `y ↦ F.calibrationLowerBand J r v y φ α i` on `Fin n → ℝ`. -/
theorem measurable_calibrationLowerBand {n : ℕ} {J : Finset (Fin n × Fin n)}
    (hJ : IsOrderedPairSet J) (r : Fin n → ℝ) {v : Fin n → ℝ} {φ : ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (α : ℝ) (i : Fin n) :
    Measurable fun y : Fin n → ℝ ↦ F.calibrationLowerBand J r v y φ α i := by
  refine measurable_const.max (measurable_finset_sup_ereal _ fun p hp ↦ ?_)
  have hVp : aggVolume v p.1 p.2 / φ ∈ F.indexSet :=
    F.aggVolume_div_mem_indexSet (hJ p (Finset.mem_filter.mp hp).1) fun m _ ↦ hw m
  exact (F.measurable_singleLowerBound_y hVp _).comp (measurable_weightedPartialMean v p.1 p.2)

/-- Measurability of `y ↦ F.calibrationUpperBand J r v y φ α i` on `Fin n → ℝ`. -/
theorem measurable_calibrationUpperBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r v : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) :
    Measurable fun y : Fin n → ℝ ↦ F.calibrationUpperBand J r v y φ α i :=
  measurable_const.min <| measurable_finset_inf_ereal _ fun p _ ↦
    (F.measurable_singleUpperBound_y _ _ φ).comp (measurable_weightedPartialMean v p.1 p.2)

/-- Simultaneous finite-sample `1 - α` coverage of `(L^α_{Y, i}, U^α_{Y, i})` for any ordered pair
set `J` and any ranking `r` compatible with `θ` (`r a ≤ r b → θ a ≤ θ b`). -/
theorem calibrationBand_coverage_of_ranking (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ r v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hr : ∀ ⦃a b : Fin n⦄, r a ≤ r b → θ a ≤ θ b) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.calibrationLowerBand J r v (fun m ↦ Y m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.calibrationUpperBand J r v (fun m ↦ Y m ω) φ α i} := by
  have := hindep.isProbabilityMeasure
  have hmean : ∀ i, ∫ x, Y i x ∂P = deriv F.cumulant (θ i) :=
    fun i ↦ F.integral_of_hasLaw_edfMeasure (hlaw i) (hw i) (hθ i)
  have hμ_mem : ∀ i, deriv F.cumulant (θ i) ∈ F.meanSpace :=
    fun i ↦ F.mem_meanSpace_iff.mpr ⟨θ i, hθ i, rfl⟩
  simp_rw [hmean]
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · have huniv : {ω | ∀ i : Fin n,
        F.calibrationLowerBand ∅ r v (fun m ↦ Y m ω) φ α i ≤
          ((deriv F.cumulant (θ i) : ℝ) : EReal) ∧
        ((deriv F.cumulant (θ i) : ℝ) : EReal) ≤
          F.calibrationUpperBand ∅ r v (fun m ↦ Y m ω) φ α i} = Set.univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro i
      rw [calibrationLowerBand_def, lowerBandAtDelta_eq_meanInf_of_filter_empty _ _ _ _ _
          (by simp : (∅ : Finset (Fin n × Fin n)).filter (fun p ↦ r p.2 ≤ r i) = ∅),
        calibrationUpperBand_def, upperBandAtDelta_eq_meanSup_of_filter_empty _ _ _ _ _
          (by simp : (∅ : Finset (Fin n × Fin n)).filter (fun p ↦ r i ≤ r p.1) = ∅)]
      exact ⟨F.meanInf_le_coe (hμ_mem i), F.coe_le_meanSup (hμ_mem i)⟩
    rw [huniv, probReal_univ]; exact hα.2.le
  · set δ := α / (2 * (J.card : ℝ))
    have hcard_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJne.card_pos
    have hcard_ge : (1 : ℝ) ≤ J.card := Nat.one_le_cast.mpr hJne.card_pos
    have hα_pos : 0 < α := by linarith [hα.2]
    have hα_lt : α < 1 := by linarith [hα.1]
    have hδ : δ ∈ Set.Ioo 0 1 := ⟨div_pos hα_pos (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩
    have h2Jδ : 2 * (J.card : ℝ) * δ = α := by simp only [δ]; field_simp
    have hpair := F.prob_forall_orderedPairs_singleBounds_ge hnd hJ hφ hδ hw hθ hmono hindep hlaw
    rw [h2Jδ] at hpair
    refine hpair.trans (measureReal_mono fun ω hω i ↦ ⟨?_, ?_⟩)
    · rw [calibrationLowerBand_def, lowerBandAtDelta_def]
      refine sup_le (F.meanInf_le_coe (hμ_mem i)) (Finset.sup_le fun p hp ↦ ?_)
      obtain ⟨hpJ, hrp⟩ := Finset.mem_filter.mp hp
      exact (hω p hpJ).2.trans (EReal.coe_le_coe_iff.mpr <|
        (F.strictMonoOn_deriv_cumulant hnd).monotoneOn (hθ p.2) (hθ i) (hr hrp))
    · rw [calibrationUpperBand_def, upperBandAtDelta_def]
      refine le_inf (F.coe_le_meanSup (hμ_mem i)) (Finset.le_inf fun p hp ↦ ?_)
      obtain ⟨hpJ, hrp⟩ := Finset.mem_filter.mp hp
      exact (EReal.coe_le_coe_iff.mpr <|
        (F.strictMonoOn_deriv_cumulant hnd).monotoneOn (hθ i) (hθ p.1) (hr hrp)).trans (hω p hpJ).1

/-- Simultaneous finite-sample `1 - α` coverage of `(L^α_{Y, i}, U^α_{Y, i})` ranked by `θ`. -/
theorem calibrationBand_coverage (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {θ v : Fin n → ℝ}
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.calibrationLowerBand J θ v (fun m ↦ Y m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.calibrationUpperBand J θ v (fun m ↦ Y m ω) φ α i} :=
  F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono (fun _ _ h ↦ h) hindep hlaw

/-- Simultaneous `1 - α` coverage when ranked by the true means `i ↦ ∫ x, Y i x ∂P`. -/
theorem calibrationBand_coverage_mean (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.calibrationLowerBand J (fun k ↦ ∫ x, Y k x ∂P) v (fun m ↦ Y m ω) φ α i ≤
        ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤
        F.calibrationUpperBand J (fun k ↦ ∫ x, Y k x ∂P) v (fun m ↦ Y m ω) φ α i} := by
  refine F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono (fun a b hab ↦ ?_) hindep
    hlaw
  rw [F.integral_of_hasLaw_edfMeasure (hlaw a) (hw a) (hθ a),
    F.integral_of_hasLaw_edfMeasure (hlaw b) (hw b) (hθ b)] at hab
  exact ((F.strictMonoOn_deriv_cumulant hnd).le_iff_le (hθ a) (hθ b)).mp hab

/-- Simultaneous `1 - α` coverage when ranked purely by index position `i ↦ (i : ℝ)`. -/
theorem calibrationBand_coverage_index (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.calibrationLowerBand J (fun k : Fin n ↦ (k : ℝ)) v (fun m ↦ Y m ω) φ α i ≤
        ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤
        F.calibrationUpperBand J (fun k : Fin n ↦ (k : ℝ)) v (fun m ↦ Y m ω) φ α i} :=
  F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono
    (fun _ _ hab ↦ hmono (Fin.le_def.mpr (Nat.cast_le.mp hab))) hindep hlaw

end CalibrationBands

end ExponentialDispersionFamily

/-! ### Weighted Isotonic Mean Estimator and Non-Crossing Calibration Bands -/

/-- Weighted isotonic least-squares estimator `μ̂^{Iso}(y, v)` on `Fin n` solving
`min_{μ_1 ≤ … ≤ μ_n} ∑ i, v i * (y i - μ i)^2`. -/
noncomputable def isotonicMeanEstimator {n : ℕ} (y v : Fin n → ℝ) : Fin n → ℝ :=
  ProbabilityTheory.isotoneLSE id v y

lemma isotonicMeanEstimator_def {n : ℕ} (y v : Fin n → ℝ) :
    isotonicMeanEstimator y v = ProbabilityTheory.isotoneLSE id v y := by rfl

/-- `isotonicMeanEstimator y v` is monotone (`μ̂_i ≤ μ̂_j` for `i ≤ j`). -/
theorem monotone_isotonicMeanEstimator {n : ℕ} (y v : Fin n → ℝ) :
    Monotone (isotonicMeanEstimator y v) :=
  ProbabilityTheory.mem_isotoneCone_iff_monotone.mp
    (ProbabilityTheory.isotoneLSE_mem_isotoneCone id v y)

/-- Under strictly positive volumes `0 < v i`, `isotonicMeanEstimator y v` minimizes the weighted
least-squares objective `∑ i, v i * (y i - μ i) ^ 2` over all monotone vectors `μ : Fin n → ℝ`. -/
theorem isMinOn_isotonicMeanEstimator {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    (y : Fin n → ℝ) :
    IsMinOn (fun μ : Fin n → ℝ ↦ ∑ i, v i * (y i - μ i) ^ 2) {μ : Fin n → ℝ | Monotone μ}
      (isotonicMeanEstimator y v) := by
  have hcone : {μ : Fin n → ℝ | Monotone μ} =
      ProbabilityTheory.isotoneCone (id : Fin n → Fin n) := by
    ext μ; exact ProbabilityTheory.mem_isotoneCone_iff_monotone.symm
  rw [hcone, isotonicMeanEstimator_def]
  exact ProbabilityTheory.isMinOn_weightedSqLoss_isotoneLSE hv y

/-- Coordinatewise continuity of `y ↦ isotonicMeanEstimator y v i` on `Fin n → ℝ`. -/
theorem continuous_isotonicMeanEstimator {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    Continuous fun y : Fin n → ℝ ↦ isotonicMeanEstimator y v i := by
  by_cases hv : ∀ k, 0 < v k
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, isotonicMeanEstimator_def, isotonicMeanEstimator_def,
      ProbabilityTheory.isotoneLSE_apply, ProbabilityTheory.isotoneLSE_apply]
    have habs : |-ProbabilityTheory.antitoneLSE id v (-y₁) i -
        -ProbabilityTheory.antitoneLSE id v (-y₂) i| =
        |ProbabilityTheory.antitoneLSE id v (-y₁) i -
          ProbabilityTheory.antitoneLSE id v (-y₂) i| := by rw [← abs_neg]; ring_nf
    rw [habs]
    refine ProbabilityTheory.abs_antitoneLSE_sub_le hv dist_nonneg (fun k ↦ ?_) i
    have hk : |(-y₁) k - (-y₂) k| = dist (y₁ k) (y₂ k) := by
      simp only [Pi.neg_apply, Real.dist_eq]; rw [← abs_neg]; ring_nf
    exact hk.trans_le (dist_le_pi_dist y₁ y₂ k)
  · have hzero : (fun y : Fin n → ℝ ↦ isotonicMeanEstimator y v i) = fun _ ↦ 0 := by
      ext y; rw [isotonicMeanEstimator_def, ProbabilityTheory.isotoneLSE_apply,
        ProbabilityTheory.antitoneLSE_of_not_forall_pos hv (-y), Pi.zero_apply, neg_zero]
    rw [hzero]; exact continuous_const

/-- Coordinatewise Borel measurability of `y ↦ isotonicMeanEstimator y v i` on `Fin n → ℝ`. -/
theorem measurable_isotonicMeanEstimator {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    Measurable fun y : Fin n → ℝ ↦ isotonicMeanEstimator y v i :=
  (continuous_isotonicMeanEstimator v i).measurable

namespace ExponentialDispersionFamily

section NonCrossingBands

variable (F : ExponentialDispersionFamily)

/-- Non-crossing lower calibration band `L̃^α_{Y, i} = min(L^α_{Y, i}, μ̂^{Iso}_i(Y, v))`. -/
noncomputable def nonCrossingLowerBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) : EReal :=
  F.calibrationLowerBand J r v y φ α i ⊓ ((isotonicMeanEstimator y v i : ℝ) : EReal)

lemma nonCrossingLowerBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) :
    F.nonCrossingLowerBand J r v y φ α i =
      F.calibrationLowerBand J r v y φ α i ⊓ ((isotonicMeanEstimator y v i : ℝ) : EReal) := by rfl

/-- Non-crossing upper calibration band `Ũ^α_{Y, i} = max(U^α_{Y, i}, μ̂^{Iso}_i(Y, v))`. -/
noncomputable def nonCrossingUpperBand {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) : EReal :=
  F.calibrationUpperBand J r v y φ α i ⊔ ((isotonicMeanEstimator y v i : ℝ) : EReal)

lemma nonCrossingUpperBand_def {n : ℕ} (J : Finset (Fin n × Fin n)) (r v y : Fin n → ℝ)
    (φ α : ℝ) (i : Fin n) :
    F.nonCrossingUpperBand J r v y φ α i =
      F.calibrationUpperBand J r v y φ α i ⊔ ((isotonicMeanEstimator y v i : ℝ) : EReal) := by rfl

lemma nonCrossingLowerBand_le_calibrationLowerBand {n : ℕ} (J : Finset (Fin n × Fin n))
    (r v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.nonCrossingLowerBand J r v y φ α i ≤ F.calibrationLowerBand J r v y φ α i :=
  inf_le_left

lemma calibrationUpperBand_le_nonCrossingUpperBand {n : ℕ} (J : Finset (Fin n × Fin n))
    (r v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.calibrationUpperBand J r v y φ α i ≤ F.nonCrossingUpperBand J r v y φ α i :=
  le_sup_left

/-- Non-crossing property: `L̃^α_{Y, i} ≤ Ũ^α_{Y, i}` holds unconditionally at every index `i`. -/
theorem nonCrossingLowerBand_le_nonCrossingUpperBand {n : ℕ} (J : Finset (Fin n × Fin n))
    (r v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.nonCrossingLowerBand J r v y φ α i ≤ F.nonCrossingUpperBand J r v y φ α i :=
  inf_le_right.trans le_sup_right

/-- Simultaneous finite-sample `1 - α` coverage of `(L̃^α_{Y, i}, Ũ^α_{Y, i})` for any compatible
ranking `r`. -/
theorem nonCrossingBand_coverage_of_ranking (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ r v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hr : ∀ ⦃a b : Fin n⦄, r a ≤ r b → θ a ≤ θ b) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.nonCrossingLowerBand J r v (fun m ↦ Y m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.nonCrossingUpperBand J r v (fun m ↦ Y m ω) φ α i} := by
  have := hindep.isProbabilityMeasure
  refine (F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono hr hindep hlaw).trans
    (measureReal_mono fun ω hω i ↦ ⟨?_, ?_⟩)
  · exact (F.nonCrossingLowerBand_le_calibrationLowerBand J r v _ φ α i).trans (hω i).1
  · exact (hω i).2.trans (F.calibrationUpperBand_le_nonCrossingUpperBand J r v _ φ α i)

/-- Simultaneous finite-sample `1 - α` coverage of `(L̃^α_{Y, i}, Ũ^α_{Y, i})` ranked by `θ`. -/
theorem nonCrossingBand_coverage (hnd : F.IsNondegenerate) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {θ v : Fin n → ℝ}
    {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Set.Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P) :
    1 - α ≤ P.real {ω | ∀ i : Fin n,
      F.nonCrossingLowerBand J θ v (fun m ↦ Y m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
      ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.nonCrossingUpperBand J θ v (fun m ↦ Y m ω) φ α i} :=
  F.nonCrossingBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono (fun _ _ h ↦ h) hindep hlaw

end NonCrossingBands

end ExponentialDispersionFamily

end Papers.arxiv_2503_18896
