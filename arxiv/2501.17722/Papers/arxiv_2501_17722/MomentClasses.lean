module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Cumulative Distribution Function Moment Classes, Quantile Continuity, and Sen Tail Classes

Foundational cumulative distribution function classes for nonparametric inference on integrated
quantiles: one- and two-sided moment classes, population mean and nonzero-mean moment classes,
Lebesgue–Stieltjes quantile pushforward identities, interior quantile continuity, and power-law
tail classes with moment sufficient conditions.

## Main declarations

* `Papers.«arxiv-2501.17722».IsUpperMomentCdf`, `Papers.«arxiv-2501.17722».IsLowerMomentCdf`,
  `Papers.«arxiv-2501.17722».IsMomentCdf`, `Papers.«arxiv-2501.17722».cdfMean`,
  `Papers.«arxiv-2501.17722».IsNonzeroMeanMomentCdf`.
* `Papers.«arxiv-2501.17722».measurable_genInvCdf`,
  `Papers.«arxiv-2501.17722».measurePreserving_genInvCdf`,
  `Papers.«arxiv-2501.17722».integrableOn_comp_genInvCdf_iff`,
  `Papers.«arxiv-2501.17722».setIntegral_comp_genInvCdf`,
  `Papers.«arxiv-2501.17722».continuousAt_genInvCdf_iff`.
* `Papers.«arxiv-2501.17722».IsUpperTailCdf`, `Papers.«arxiv-2501.17722».IsLowerTailCdf`,
  `Papers.«arxiv-2501.17722».IsSenTailCdf`,
  `Papers.«arxiv-2501.17722».isSenTailCdf_iff_upper_and_lower`,
  `Papers.«arxiv-2501.17722».isSenTailCdf_iff_tendsto_abs_ge`,
  `Papers.«arxiv-2501.17722».exists_isSenTailCdf_and_upperMoment_iff`,
  `Papers.«arxiv-2501.17722».exists_isSenTailCdf_and_lowerMoment_iff`.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{ill-mean-0}`: `cdfMean`, `cdfMean_eq_integral_stieltjes`.
* `\label{note-quant}`, `\label{cont-quantile}`: `continuousAt_genInvCdf_iff`.
* Sections 3, 5, 6, and 7.3 moment classes ($\mathcal{F}^+_r$, $\mathcal{F}^-_r$, $\mathcal{F}_r$,
  $\mathcal{F}^{\mu \neq 0}_r$): `IsUpperMomentCdf`, `IsLowerMomentCdf`, `IsMomentCdf`,
  `IsNonzeroMeanMomentCdf`, `isUpperMomentCdf_one_iff_integrableOn_Ioo`,
  `isUpperMomentCdf_two_iff_integrableOn_sq_Ioo`, `isLowerMomentCdf_one_iff_integrableOn_Ioo`,
  `isLowerMomentCdf_two_iff_integrableOn_sq_Ioo`, `isMomentCdf_one_iff_integrableOn_Ioo`.
* `\label{example-upper2}`, `\label{note+epsilon}`, `\label{req-upper}`, `\label{example-lower2}`,
  `\label{note-epsilon}`, `\label{req-lower}`, `\label{example-middle2}`: `IsUpperTailCdf`,
  `IsLowerTailCdf`, `IsSenTailCdf`, `isSenTailCdf_iff_upper_and_lower`,
  `isSenTailCdf_iff_tendsto_abs_ge`, `IsUpperMomentCdf.isUpperTailCdf`,
  `IsLowerMomentCdf.isLowerTailCdf`, `exists_isSenTailCdf_and_upperMoment_iff`,
  `exists_isSenTailCdf_of_upperMoment_one_of_lowerMoment`,
  `exists_isSenTailCdf_and_lowerMoment_iff`,
  `exists_isSenTailCdf_of_lowerMoment_one_of_upperMoment`, `IsMomentCdf.isSenTailCdf`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma ioo_ae_eq_union {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  rw [(Set.Ioc_union_Ioo_eq_Ioo hab.le hbc).symm]
  exact (Ioo_ae_eq_Ioc.symm).union .rfl

section MomentDefs

/-- Upper `r`-th moment class $\mathcal{F}^+_r$ of cumulative distribution functions. -/
def IsUpperMomentCdf (r : ℝ) (F : ℝ → ℝ) : Prop :=
  IsCdf F ∧ IntegrableOn (fun u ↦ (max (genInvCdf F u) 0) ^ r) (Set.Ioo 0 1)

@[simp, grind =] theorem isUpperMomentCdf_iff {r : ℝ} {F : ℝ → ℝ} :
    IsUpperMomentCdf r F ↔
      IsCdf F ∧ IntegrableOn (fun u ↦ (max (genInvCdf F u) 0) ^ r) (Set.Ioo 0 1) := Iff.rfl

/-- Lower `r`-th moment class $\mathcal{F}^-_r$ of cumulative distribution functions. -/
def IsLowerMomentCdf (r : ℝ) (F : ℝ → ℝ) : Prop :=
  IsCdf F ∧ IntegrableOn (fun u ↦ (max (-genInvCdf F u) 0) ^ r) (Set.Ioo 0 1)

@[simp, grind =] theorem isLowerMomentCdf_iff {r : ℝ} {F : ℝ → ℝ} :
    IsLowerMomentCdf r F ↔
      IsCdf F ∧ IntegrableOn (fun u ↦ (max (-genInvCdf F u) 0) ^ r) (Set.Ioo 0 1) := Iff.rfl

/-- Two-sided `r`-th moment class $\mathcal{F}_r = \mathcal{F}^+_r \cap \mathcal{F}^-_r$. -/
def IsMomentCdf (r : ℝ) (F : ℝ → ℝ) : Prop := IsUpperMomentCdf r F ∧ IsLowerMomentCdf r F

@[simp, grind =] theorem isMomentCdf_iff {r : ℝ} {F : ℝ → ℝ} :
    IsMomentCdf r F ↔ IsUpperMomentCdf r F ∧ IsLowerMomentCdf r F := Iff.rfl

/-- Population quantile mean $\mu = \int_0^1 F^{-1}(u)\,\mathrm{d}u$ of `F`. -/
noncomputable def cdfMean (F : ℝ → ℝ) : ℝ := ∫ u in Set.Ioo 0 1, genInvCdf F u

theorem cdfMean_def : cdfMean = fun F ↦ ∫ u in Set.Ioo 0 1, genInvCdf F u := (rfl)

@[simp, grind =] theorem cdfMean_apply (F : ℝ → ℝ) :
    cdfMean F = ∫ u in Set.Ioo 0 1, genInvCdf F u := (rfl)

/-- Nonzero-mean `r`-th moment class $\mathcal{F}^{\mu \neq 0}_r$ (`IsMomentCdf r F` and
`cdfMean F ≠ 0`). -/
def IsNonzeroMeanMomentCdf (r : ℝ) (F : ℝ → ℝ) : Prop := IsMomentCdf r F ∧ cdfMean F ≠ 0

@[simp, grind =] theorem isNonzeroMeanMomentCdf_iff {r : ℝ} {F : ℝ → ℝ} :
    IsNonzeroMeanMomentCdf r F ↔ IsMomentCdf r F ∧ cdfMean F ≠ 0 := Iff.rfl

/-- Extract `IsCdf F` from `IsUpperMomentCdf r F`. -/
theorem IsUpperMomentCdf.isCdf {r : ℝ} {F : ℝ → ℝ} (hF : IsUpperMomentCdf r F) : IsCdf F := hF.1
/-- Extract quantile positive-part integrability from `IsUpperMomentCdf r F`. -/
theorem IsUpperMomentCdf.integrableOn_max_rpow {r : ℝ} {F : ℝ → ℝ} (hF : IsUpperMomentCdf r F) :
    IntegrableOn (fun u ↦ (max (genInvCdf F u) 0) ^ r) (Set.Ioo 0 1) := hF.2
/-- Extract `IsCdf F` from `IsLowerMomentCdf r F`. -/
theorem IsLowerMomentCdf.isCdf {r : ℝ} {F : ℝ → ℝ} (hF : IsLowerMomentCdf r F) : IsCdf F := hF.1
/-- Extract quantile negative-part integrability from `IsLowerMomentCdf r F`. -/
theorem IsLowerMomentCdf.integrableOn_max_neg_rpow {r : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf r F) :
    IntegrableOn (fun u ↦ (max (-genInvCdf F u) 0) ^ r) (Set.Ioo 0 1) := hF.2
/-- Extract `IsUpperMomentCdf r F` from `IsMomentCdf r F`. -/
theorem IsMomentCdf.upper {r : ℝ} {F : ℝ → ℝ} (hF : IsMomentCdf r F) : IsUpperMomentCdf r F := hF.1
/-- Extract `IsLowerMomentCdf r F` from `IsMomentCdf r F`. -/
theorem IsMomentCdf.lower {r : ℝ} {F : ℝ → ℝ} (hF : IsMomentCdf r F) : IsLowerMomentCdf r F := hF.2
/-- Extract `IsCdf F` from `IsMomentCdf r F`. -/
theorem IsMomentCdf.isCdf {r : ℝ} {F : ℝ → ℝ} (hF : IsMomentCdf r F) : IsCdf F := hF.1.1
/-- Extract `IsMomentCdf r F` from `IsNonzeroMeanMomentCdf r F`. -/
theorem IsNonzeroMeanMomentCdf.isMomentCdf {r : ℝ} {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf r F) : IsMomentCdf r F := hF.1
/-- Extract `IsUpperMomentCdf r F` from `IsNonzeroMeanMomentCdf r F`. -/
theorem IsNonzeroMeanMomentCdf.upper {r : ℝ} {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf r F) :
    IsUpperMomentCdf r F := hF.1.1
/-- Extract `IsLowerMomentCdf r F` from `IsNonzeroMeanMomentCdf r F`. -/
theorem IsNonzeroMeanMomentCdf.lower {r : ℝ} {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf r F) :
    IsLowerMomentCdf r F := hF.1.2
/-- Extract `IsCdf F` from `IsNonzeroMeanMomentCdf r F`. -/
theorem IsNonzeroMeanMomentCdf.isCdf {r : ℝ} {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf r F) :
    IsCdf F := hF.1.1.1
/-- Extract `cdfMean F ≠ 0` from `IsNonzeroMeanMomentCdf r F`. -/
theorem IsNonzeroMeanMomentCdf.cdfMean_ne_zero {r : ℝ} {F : ℝ → ℝ}
    (hF : IsNonzeroMeanMomentCdf r F) : cdfMean F ≠ 0 := hF.2

end MomentDefs

/-! ### Quantile measurability, Stieltjes pushforward, and moment equivalences -/

section QuantileAndMoments

/-- For any cumulative distribution function `F`, `genInvCdf F` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) : Measurable (genInvCdf F) := by
  have h := Measure.measurable_quantile hF.toStieltjesFunction.measure
  rwa [funext hF.quantile_measure] at h

/-- For `IsCdf F`, `genInvCdf F` pushes Lebesgue measure restricted to `(0, 1)` forward to the
Lebesgue–Stieltjes probability measure of `F`. -/
theorem measurePreserving_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) :
    MeasurePreserving (genInvCdf F) (volume.restrict (Set.Ioo (0 : ℝ) 1))
      hF.toStieltjesFunction.measure := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have h := Measure.measurePreserving_quantile hF.toStieltjesFunction.measure
  rwa [funext hF.quantile_measure] at h

/-- If `X : Ω → ℝ` is `AEMeasurable` on a probability space `(Ω, P)` with cumulative distribution
function `F`, then `P.map X` coincides with the Lebesgue–Stieltjes measure of `F`. -/
theorem map_eq_stieltjesMeasure_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) :
    P.map X = hF.toStieltjesFunction.measure := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_cdf (P.map X) x, ← ofReal_cdf hF.toStieltjesFunction.measure x,
    Measure.cdf_map P X hX x, hF.cdf_measure]
  exact congrArg ENNReal.ofReal (hFX x)

/-- For `IsCdf F`, `0 < p₁`, and `p₂ < 1`, `genInvCdf F` is integrable on `Set.Ioo p₁ p₂`. -/
theorem integrableOn_genInvCdf_Ioo {F : ℝ → ℝ} (hF : IsCdf F) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) : IntegrableOn (genInvCdf F) (Set.Ioo p₁ p₂) := by
  rcases le_or_gt p₂ p₁ with hle | _
  · rw [Set.Ioo_eq_empty (not_lt.mpr hle)]; exact integrableOn_empty
  · refine (integrableOn_const (C := max |genInvCdf F p₁| |genInvCdf F p₂|)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (measurable_genInvCdf hF).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))
    have h1 := hF.genInvCdf_mono hp₁ hu.1.le (hu.2.trans hp₂)
    have h2 := hF.genInvCdf_mono (hp₁.trans hu.1) hu.2.le hp₂
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (genInvCdf F p₁), le_max_left |genInvCdf F p₁| |genInvCdf F p₂|],
      by linarith [le_abs_self (genInvCdf F p₂), le_max_right |genInvCdf F p₁| |genInvCdf F p₂|]⟩

/-- Pushforward integrability equivalence for `genInvCdf F` and the Stieltjes measure of `F`. -/
theorem integrableOn_comp_genInvCdf_iff {F : ℝ → ℝ} (hF : IsCdf F) {g : ℝ → ℝ}
    (hg : Measurable g) :
    IntegrableOn (fun u ↦ g (genInvCdf F u)) (Set.Ioo 0 1) ↔
      Integrable g hF.toStieltjesFunction.measure :=
  (measurePreserving_genInvCdf hF).integrable_comp hg.aestronglyMeasurable

/-- Pushforward integral identity for `genInvCdf F` and the Stieltjes measure of `F`. -/
theorem setIntegral_comp_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u in Set.Ioo 0 1, g (genInvCdf F u) = ∫ x, g x ∂hF.toStieltjesFunction.measure := by
  rw [← (measurePreserving_genInvCdf hF).map_eq,
    integral_map (measurable_genInvCdf hF).aemeasurable hg.aestronglyMeasurable]

/-- For `IsCdf F`, `cdfMean F` equals the first moment `∫ x, x` under the Stieltjes measure of
`F`. -/
theorem cdfMean_eq_integral_stieltjes {F : ℝ → ℝ} (hF : IsCdf F) :
    cdfMean F = ∫ x, x ∂hF.toStieltjesFunction.measure :=
  setIntegral_comp_genInvCdf hF measurable_id

/-- Characterization of `IsUpperMomentCdf r F` via `x ↦ (max x 0) ^ r` under the Stieltjes
measure of `F`. -/
theorem isUpperMomentCdf_iff_integrable {r : ℝ} {F : ℝ → ℝ} (hF : IsCdf F) :
    IsUpperMomentCdf r F ↔
      Integrable (fun x : ℝ ↦ (max x 0) ^ r) hF.toStieltjesFunction.measure := by
  rw [isUpperMomentCdf_iff, and_iff_right hF]
  exact integrableOn_comp_genInvCdf_iff hF (g := fun x : ℝ ↦ (max x 0) ^ r) (by fun_prop)

/-- Characterization of `IsLowerMomentCdf r F` via `x ↦ (max (-x) 0) ^ r` under the Stieltjes
measure of `F`. -/
theorem isLowerMomentCdf_iff_integrable {r : ℝ} {F : ℝ → ℝ} (hF : IsCdf F) :
    IsLowerMomentCdf r F ↔
      Integrable (fun x : ℝ ↦ (max (-x) 0) ^ r) hF.toStieltjesFunction.measure := by
  rw [isLowerMomentCdf_iff, and_iff_right hF]
  exact integrableOn_comp_genInvCdf_iff hF (g := fun x : ℝ ↦ (max (-x) 0) ^ r) (by fun_prop)

/-- `IsUpperMomentCdf 1 F` holds iff `x ↦ max x 0` is integrable under the Stieltjes measure of
`F`. -/
theorem isUpperMomentCdf_one_iff_integrable {F : ℝ → ℝ} (hF : IsCdf F) :
    IsUpperMomentCdf 1 F ↔ Integrable (fun x : ℝ ↦ max x 0) hF.toStieltjesFunction.measure := by
  simpa only [Real.rpow_one] using isUpperMomentCdf_iff_integrable (r := 1) hF

/-- `IsUpperMomentCdf 2 F` holds iff `x ↦ (max x 0) ^ 2` is integrable under the Stieltjes measure
of `F`. -/
theorem isUpperMomentCdf_two_iff_integrable {F : ℝ → ℝ} (hF : IsCdf F) :
    IsUpperMomentCdf 2 F ↔
      Integrable (fun x : ℝ ↦ (max x 0) ^ 2) hF.toStieltjesFunction.measure := by
  simpa only [Real.rpow_two] using isUpperMomentCdf_iff_integrable (r := 2) hF

/-- `IsLowerMomentCdf 1 F` holds iff `x ↦ max (-x) 0` is integrable under the Stieltjes measure of
`F`. -/
theorem isLowerMomentCdf_one_iff_integrable {F : ℝ → ℝ} (hF : IsCdf F) :
    IsLowerMomentCdf 1 F ↔ Integrable (fun x : ℝ ↦ max (-x) 0) hF.toStieltjesFunction.measure := by
  simpa only [Real.rpow_one] using isLowerMomentCdf_iff_integrable (r := 1) hF

/-- `IsLowerMomentCdf 2 F` holds iff `x ↦ (max (-x) 0) ^ 2` is integrable under the Stieltjes
measure of `F`. -/
theorem isLowerMomentCdf_two_iff_integrable {F : ℝ → ℝ} (hF : IsCdf F) :
    IsLowerMomentCdf 2 F ↔
      Integrable (fun x : ℝ ↦ (max (-x) 0) ^ 2) hF.toStieltjesFunction.measure := by
  simpa only [Real.rpow_two] using isLowerMomentCdf_iff_integrable (r := 2) hF

private lemma integrableOn_ioo_rpow_mono {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ u, 0 ≤ f u)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : IntegrableOn (fun u ↦ (f u) ^ r) (Set.Ioo 0 1)) :
    IntegrableOn (fun u ↦ (f u) ^ s) (Set.Ioo 0 1) := by
  refine (hr.add (integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).mono'
    (hf.pow_const s).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u _ ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn u) s), Pi.add_apply]
  rcases le_total (f u) 1 with h1 | h1
  · have hle1 : (f u) ^ s ≤ 1 := by
      simpa using Real.rpow_le_rpow (hnn u) h1 hs.le
    linarith [Real.rpow_nonneg (hnn u) r]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hsr]

/-- Monotonicity of `IsUpperMomentCdf` in the moment exponent for `0 < s ≤ r`. -/
theorem IsUpperMomentCdf.mono_exponent {s r : ℝ} {F : ℝ → ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hF : IsUpperMomentCdf r F) : IsUpperMomentCdf s F :=
  ⟨hF.1, integrableOn_ioo_rpow_mono ((measurable_genInvCdf hF.1).max measurable_const)
    (fun _ ↦ le_max_right _ _) hs hsr hF.2⟩

/-- Monotonicity of `IsLowerMomentCdf` in the moment exponent for `0 < s ≤ r`. -/
theorem IsLowerMomentCdf.mono_exponent {s r : ℝ} {F : ℝ → ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hF : IsLowerMomentCdf r F) : IsLowerMomentCdf s F :=
  ⟨hF.1, integrableOn_ioo_rpow_mono ((measurable_genInvCdf hF.1).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hs hsr hF.2⟩

/-- Monotonicity of `IsMomentCdf` in the moment exponent for `0 < s ≤ r`. -/
theorem IsMomentCdf.mono_exponent {s r : ℝ} {F : ℝ → ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hF : IsMomentCdf r F) : IsMomentCdf s F :=
  ⟨hF.1.mono_exponent hs hsr, hF.2.mono_exponent hs hsr⟩

/-- Every cumulative distribution function in $\mathcal{F}^+_2$ belongs to $\mathcal{F}^+_1$. -/
theorem IsUpperMomentCdf.to_one {F : ℝ → ℝ} (hF : IsUpperMomentCdf 2 F) : IsUpperMomentCdf 1 F :=
  hF.mono_exponent zero_lt_one one_le_two

/-- Every cumulative distribution function in $\mathcal{F}^-_2$ belongs to $\mathcal{F}^-_1$. -/
theorem IsLowerMomentCdf.to_one {F : ℝ → ℝ} (hF : IsLowerMomentCdf 2 F) : IsLowerMomentCdf 1 F :=
  hF.mono_exponent zero_lt_one one_le_two

/-- Every cumulative distribution function in $\mathcal{F}_2$ belongs to $\mathcal{F}_1$. -/
theorem IsMomentCdf.to_one {F : ℝ → ℝ} (hF : IsMomentCdf 2 F) : IsMomentCdf 1 F :=
  ⟨hF.1.to_one, hF.2.to_one⟩

/-- Every cumulative distribution function in $\mathcal{F}^{\mu \neq 0}_2$ belongs to
$\mathcal{F}^{\mu \neq 0}_1$. -/
theorem IsNonzeroMeanMomentCdf.to_one {F : ℝ → ℝ} (hF : IsNonzeroMeanMomentCdf 2 F) :
    IsNonzeroMeanMomentCdf 1 F :=
  ⟨hF.1.to_one, hF.2⟩

private lemma integrableOn_ioo_tail_iff {g : ℝ → ℝ} (hgm : Measurable g)
    (hmono : MonotoneOn g (Set.Ioo 0 1)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (k : ℕ) (hk : k ≠ 0) :
    IntegrableOn (fun u ↦ (max (g u) 0) ^ k) (Set.Ioo 0 1) ↔
      IntegrableOn (fun u ↦ |g u| ^ k) (Set.Ioo p 1) := by
  have hfin (a b : ℝ) : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine ⟨fun h ↦ ((h.mono_set (Set.Ioo_subset_Ioo hp.1.le le_rfl)).add
      (integrableOn_const (C := |g p| ^ k) (hfin p 1))).mono'
      ((continuous_abs.measurable.comp hgm).pow_const k).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)),
    fun h ↦ (integrableOn_congr_set_ae (ioo_ae_eq_union hp.1 hp.2)).mpr
      (integrableOn_union.mpr ⟨(integrableOn_const (C := (max (g p) 0) ^ k) (hfin 0 p)).mono'
          ((hgm.max measurable_const).pow_const k).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)),
        h.mono' ((hgm.max measurable_const).pow_const k).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u _ ↦ ?_))⟩)⟩
  · have hm := hmono ⟨hp.1, hp.2⟩ ⟨hp.1.trans hu.1, hu.2⟩ hu.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), Pi.add_apply]
    rcases le_total 0 (g u) with h0 | h0
    · rw [abs_of_nonneg h0, max_eq_left h0]; linarith [pow_nonneg (abs_nonneg (g p)) k]
    · rw [abs_of_nonpos h0, max_eq_right h0, zero_pow hk, zero_add]
      exact pow_le_pow_left₀ (by linarith) (by linarith [neg_abs_le (g p)]) k
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max_right 0 (hmono ⟨hu.1, hu.2.trans hp.2⟩ ⟨hp.1, hp.2⟩ hu.2.le)) k
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) k

private lemma integrableOn_ioo_head_iff {g : ℝ → ℝ} (hgm : Measurable g)
    (hmono : MonotoneOn g (Set.Ioo 0 1)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (k : ℕ) (hk : k ≠ 0) :
    IntegrableOn (fun u ↦ (max (-g u) 0) ^ k) (Set.Ioo 0 1) ↔
      IntegrableOn (fun u ↦ |g u| ^ k) (Set.Ioo 0 p) := by
  have hfin (a b : ℝ) : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine ⟨fun h ↦ ((h.mono_set (Set.Ioo_subset_Ioo le_rfl hp.2.le)).add
      (integrableOn_const (C := |g p| ^ k) (hfin 0 p))).mono'
      ((continuous_abs.measurable.comp hgm).pow_const k).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)),
    fun h ↦ (integrableOn_congr_set_ae (ioo_ae_eq_union hp.1 hp.2)).mpr
      (integrableOn_union.mpr ⟨h.mono'
          ((hgm.neg.max measurable_const).pow_const k).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u _ ↦ ?_)),
        (integrableOn_const (C := (max (-g p) 0) ^ k) (hfin p 1)).mono'
          ((hgm.neg.max measurable_const).pow_const k).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))⟩)⟩
  · have hm := hmono ⟨hu.1, hu.2.trans hp.2⟩ ⟨hp.1, hp.2⟩ hu.2.le
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), Pi.add_apply]
    rcases le_total 0 (g u) with h0 | h0
    · rw [abs_of_nonneg h0, max_eq_right (by linarith), zero_pow hk, zero_add]
      exact pow_le_pow_left₀ h0 (hm.trans (le_abs_self _)) k
    · rw [abs_of_nonpos h0, max_eq_left (by linarith)]; linarith [pow_nonneg (abs_nonneg (g p)) k]
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) k
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max_right 0 (neg_le_neg (hmono ⟨hp.1, hp.2⟩ ⟨hp.1.trans hu.1, hu.2⟩ hu.1.le))) k

/-- For `p ∈ Set.Ioo 0 1`, `IsUpperMomentCdf 1 F` holds iff `genInvCdf F` is integrable on
`Set.Ioo p 1`. -/
theorem isUpperMomentCdf_one_iff_integrableOn_Ioo {F : ℝ → ℝ} (hF : IsCdf F) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : IsUpperMomentCdf 1 F ↔ IntegrableOn (genInvCdf F) (Set.Ioo p 1) := by
  rw [isUpperMomentCdf_iff, and_iff_right hF]
  have h := integrableOn_ioo_tail_iff (measurable_genInvCdf hF) hF.monotoneOn_genInvCdf hp 1
    one_ne_zero
  simp_rw [Real.rpow_one, pow_one] at h ⊢; rw [h]
  exact ⟨fun h1 ↦ h1.mono' (measurable_genInvCdf hF).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp), fun h1 ↦ h1.norm⟩

/-- For `p ∈ Set.Ioo 0 1`, `IsUpperMomentCdf 2 F` holds iff `u ↦ (genInvCdf F u) ^ 2` is integrable
on `Set.Ioo p 1`. -/
theorem isUpperMomentCdf_two_iff_integrableOn_sq_Ioo {F : ℝ → ℝ} (hF : IsCdf F) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    IsUpperMomentCdf 2 F ↔ IntegrableOn (fun u ↦ (genInvCdf F u) ^ 2) (Set.Ioo p 1) := by
  rw [isUpperMomentCdf_iff, and_iff_right hF]; simp_rw [Real.rpow_two]
  rw [integrableOn_ioo_tail_iff (measurable_genInvCdf hF) hF.monotoneOn_genInvCdf hp 2 two_ne_zero]
  simp_rw [sq_abs]

/-- For `p ∈ Set.Ioo 0 1`, `IsLowerMomentCdf 1 F` holds iff `genInvCdf F` is integrable on
`Set.Ioo 0 p`. -/
theorem isLowerMomentCdf_one_iff_integrableOn_Ioo {F : ℝ → ℝ} (hF : IsCdf F) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : IsLowerMomentCdf 1 F ↔ IntegrableOn (genInvCdf F) (Set.Ioo 0 p) := by
  rw [isLowerMomentCdf_iff, and_iff_right hF]
  have h := integrableOn_ioo_head_iff (measurable_genInvCdf hF) hF.monotoneOn_genInvCdf hp 1
    one_ne_zero
  simp_rw [Real.rpow_one, pow_one] at h ⊢; rw [h]
  exact ⟨fun h1 ↦ h1.mono' (measurable_genInvCdf hF).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp), fun h1 ↦ h1.norm⟩

/-- For `p ∈ Set.Ioo 0 1`, `IsLowerMomentCdf 2 F` holds iff `u ↦ (genInvCdf F u) ^ 2` is integrable
on `Set.Ioo 0 p`. -/
theorem isLowerMomentCdf_two_iff_integrableOn_sq_Ioo {F : ℝ → ℝ} (hF : IsCdf F) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    IsLowerMomentCdf 2 F ↔ IntegrableOn (fun u ↦ (genInvCdf F u) ^ 2) (Set.Ioo 0 p) := by
  rw [isLowerMomentCdf_iff, and_iff_right hF]; simp_rw [Real.rpow_two]
  rw [integrableOn_ioo_head_iff (measurable_genInvCdf hF) hF.monotoneOn_genInvCdf hp 2 two_ne_zero]
  simp_rw [sq_abs]

/-- For `r > 0`, `IsMomentCdf r F` holds iff `x ↦ |x| ^ r` is integrable under the Stieltjes
measure of `F`. -/
theorem isMomentCdf_iff_integrable_abs_rpow {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ} (hF : IsCdf F) :
    IsMomentCdf r F ↔ Integrable (fun x : ℝ ↦ |x| ^ r) hF.toStieltjesFunction.measure := by
  rw [isMomentCdf_iff, isUpperMomentCdf_iff_integrable hF, isLowerMomentCdf_iff_integrable hF]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ (hpos.add hneg).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_),
    fun habs ↦ ⟨habs.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_),
      habs.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)⟩⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r), Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith), Real.zero_rpow hr.ne',
        add_zero]
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith), Real.zero_rpow hr.ne',
        zero_add]
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) r)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self x) (abs_nonneg x)) hr.le
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) r)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (neg_le_abs x) (abs_nonneg x)) hr.le

/-- `IsMomentCdf 1 F` holds iff `id` is integrable under the Stieltjes measure of `F`. -/
theorem isMomentCdf_one_iff_integrable_id {F : ℝ → ℝ} (hF : IsCdf F) :
    IsMomentCdf 1 F ↔ Integrable id hF.toStieltjesFunction.measure := by
  rw [isMomentCdf_iff_integrable_abs_rpow zero_lt_one hF]; simp_rw [Real.rpow_one]
  exact ⟨fun h ↦ h.mono' aestronglyMeasurable_id (Eventually.of_forall fun x ↦ by simp),
    fun h ↦ h.norm⟩

/-- `IsMomentCdf 1 F` holds iff `genInvCdf F` is integrable on `Set.Ioo 0 1`. -/
theorem isMomentCdf_one_iff_integrableOn_Ioo {F : ℝ → ℝ} (hF : IsCdf F) :
    IsMomentCdf 1 F ↔ IntegrableOn (genInvCdf F) (Set.Ioo 0 1) := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [isMomentCdf_one_iff_integrable_id hF, ← Measure.integrableOn_quantile_iff,
    funext hF.quantile_measure]

/-- `IsMomentCdf 2 F` holds iff `u ↦ (genInvCdf F u) ^ 2` is integrable on `Set.Ioo 0 1`. -/
theorem isMomentCdf_two_iff_integrableOn_sq_Ioo {F : ℝ → ℝ} (hF : IsCdf F) :
    IsMomentCdf 2 F ↔ IntegrableOn (fun u ↦ (genInvCdf F u) ^ 2) (Set.Ioo 0 1) := by
  rw [isMomentCdf_iff_integrable_abs_rpow zero_lt_two hF,
    ← integrableOn_comp_genInvCdf_iff hF (g := fun x : ℝ ↦ |x| ^ (2 : ℝ)) (by fun_prop)]
  simp_rw [Real.rpow_two, sq_abs]

/-- Any cumulative distribution function vanishing on `(-∞, 0)` belongs to `IsLowerMomentCdf r`
for every `r > 0`. -/
theorem isLowerMomentCdf_of_eq_zero_of_neg {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ} (hF : IsCdf F)
    (hneg : ∀ x < 0, F x = 0) : IsLowerMomentCdf r F := by
  refine ⟨hF, (integrableOn_zero (s := Set.Ioo (0 : ℝ) 1)).congr_fun (fun u hu ↦ ?_)
    measurableSet_Ioo⟩
  have h0 : 0 ≤ genInvCdf F u := by
    by_contra! hlt; linarith [hu.1, (hF.genInvCdf_le_iff hu.1 hu.2).mp le_rfl, hneg _ hlt]
  simp [max_eq_right (neg_nonpos.mpr h0), Real.zero_rpow hr.ne']

/-- Strict-increase characterization of continuity of `genInvCdf F` at an interior level
`p ∈ Set.Ioo 0 1`. -/
theorem continuousAt_genInvCdf_iff {F : ℝ → ℝ} (hF : IsCdf F) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (genInvCdf F) p ↔
      ∀ ε > 0, F (genInvCdf F p - ε) < p ∧ p < F (genInvCdf F p + ε) := by
  refine ⟨fun hcont ε hε ↦ ⟨(hF.lt_genInvCdf_iff hp.1 hp.2).mp (sub_lt_self _ hε), ?_⟩,
    fun hstrict ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩
  · by_contra! hle
    linarith [ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hp.2) fun u hu ↦
        hF.le_genInvCdf_of_lt hu.2 (hle.trans_lt hu.1))]
  · obtain ⟨hleft, hright⟩ := hstrict (ε / 2) (half_pos hε)
    set δ₁ := min (p - F (genInvCdf F p - ε / 2)) (F (genInvCdf F p + ε / 2) - p)
    set δ₂ := min p (1 - p); set δ := min δ₁ δ₂
    refine ⟨δ, lt_min (lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright))
      (lt_min hp.1 (sub_pos.mpr hp.2)), fun u hu ↦ ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hδ₁ := min_le_left δ₁ δ₂; have hδ₂ := min_le_right δ₁ δ₂; have hab := abs_lt.mp hu
    have hu0 : 0 < u := by linarith [hδ₂.trans (min_le_left p (1 - p))]
    have hu1 : u < 1 := by linarith [hδ₂.trans (min_le_right p (1 - p))]
    have hlow : genInvCdf F p - ε / 2 < genInvCdf F u :=
      (hF.lt_genInvCdf_iff hu0 hu1).mpr (by linarith [hδ₁.trans (min_le_left _ _)])
    have hhigh : genInvCdf F u ≤ genInvCdf F p + ε / 2 :=
      (hF.genInvCdf_le_iff hu0 hu1).mpr (by linarith [hδ₁.trans (min_le_right _ _)])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end QuantileAndMoments

/-! ### Power-law tail classes and one-sided moment sufficient conditions -/

section SenTailClasses

/-- Upper power-law tail class $\mathcal{T}^+_\varepsilon$: `0 < ε`, `IsCdf F`, and
`x ^ ε * (1 - F x) → 0` as `x → +∞`. -/
def IsUpperTailCdf (ε : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x)) atTop (𝓝 0)

@[simp, grind =] theorem isUpperTailCdf_iff {ε : ℝ} {F : ℝ → ℝ} :
    IsUpperTailCdf ε F ↔
      0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x)) atTop (𝓝 0) := Iff.rfl

/-- Lower power-law tail class $\mathcal{T}^-_\varepsilon$: `0 < ε`, `IsCdf F`, and
`|x| ^ ε * F x → 0` as `x → -∞`. -/
def IsLowerTailCdf (ε : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ |x| ^ ε * F x) atBot (𝓝 0)

@[simp, grind =] theorem isLowerTailCdf_iff {ε : ℝ} {F : ℝ → ℝ} :
    IsLowerTailCdf ε F ↔
      0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ |x| ^ ε * F x) atBot (𝓝 0) := Iff.rfl

/-- Two-sided Sen power-law tail class $\mathcal{T}_\varepsilon$: `0 < ε`, `IsCdf F`, and
`x ^ ε * (1 - F x + F (-x)) → 0` as `x → +∞`. -/
def IsSenTailCdf (ε : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x + F (-x))) atTop (𝓝 0)

@[simp, grind =] theorem isSenTailCdf_iff {ε : ℝ} {F : ℝ → ℝ} :
    IsSenTailCdf ε F ↔
      0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x + F (-x))) atTop (𝓝 0) := Iff.rfl

/-- Extract `0 < ε` from `IsUpperTailCdf ε F`. -/
theorem IsUpperTailCdf.pos {ε : ℝ} {F : ℝ → ℝ} (h : IsUpperTailCdf ε F) : 0 < ε := h.1
/-- Extract `IsCdf F` from `IsUpperTailCdf ε F`. -/
theorem IsUpperTailCdf.isCdf {ε : ℝ} {F : ℝ → ℝ} (h : IsUpperTailCdf ε F) : IsCdf F := h.2.1
/-- Extract upper tail decay from `IsUpperTailCdf ε F`. -/
theorem IsUpperTailCdf.tendsto {ε : ℝ} {F : ℝ → ℝ} (h : IsUpperTailCdf ε F) :
    Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x)) atTop (𝓝 0) := h.2.2

/-- Extract `0 < ε` from `IsLowerTailCdf ε F`. -/
theorem IsLowerTailCdf.pos {ε : ℝ} {F : ℝ → ℝ} (h : IsLowerTailCdf ε F) : 0 < ε := h.1
/-- Extract `IsCdf F` from `IsLowerTailCdf ε F`. -/
theorem IsLowerTailCdf.isCdf {ε : ℝ} {F : ℝ → ℝ} (h : IsLowerTailCdf ε F) : IsCdf F := h.2.1
/-- Extract lower tail decay at `-∞` from `IsLowerTailCdf ε F`. -/
theorem IsLowerTailCdf.tendsto {ε : ℝ} {F : ℝ → ℝ} (h : IsLowerTailCdf ε F) :
    Tendsto (fun x : ℝ ↦ |x| ^ ε * F x) atBot (𝓝 0) := h.2.2

/-- Extract `0 < ε` from `IsSenTailCdf ε F`. -/
theorem IsSenTailCdf.pos {ε : ℝ} {F : ℝ → ℝ} (h : IsSenTailCdf ε F) : 0 < ε := h.1
/-- Extract `IsCdf F` from `IsSenTailCdf ε F`. -/
theorem IsSenTailCdf.isCdf {ε : ℝ} {F : ℝ → ℝ} (h : IsSenTailCdf ε F) : IsCdf F := h.2.1
/-- Extract two-sided tail decay from `IsSenTailCdf ε F`. -/
theorem IsSenTailCdf.tendsto {ε : ℝ} {F : ℝ → ℝ} (h : IsSenTailCdf ε F) :
    Tendsto (fun x : ℝ ↦ x ^ ε * (1 - F x + F (-x))) atTop (𝓝 0) := h.2.2

/-- Equivalence of `IsLowerTailCdf ε F` with `x ^ ε * F (-x) → 0` as `x → +∞`. -/
theorem isLowerTailCdf_iff_tendsto_atTop {ε : ℝ} {F : ℝ → ℝ} :
    IsLowerTailCdf ε F ↔
      0 < ε ∧ IsCdf F ∧ Tendsto (fun x : ℝ ↦ x ^ ε * F (-x)) atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (h.comp tendsto_neg_atTop_atBot).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [abs_of_nonneg hx]
  · refine (h.comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx; simp [abs_of_nonpos hx]

/-- Decomposition $\mathcal{T}_\varepsilon = \mathcal{T}^+_\varepsilon \cap
\mathcal{T}^-_\varepsilon$. -/
theorem isSenTailCdf_iff_upper_and_lower {ε : ℝ} {F : ℝ → ℝ} :
    IsSenTailCdf ε F ↔ IsUpperTailCdf ε F ∧ IsLowerTailCdf ε F := by
  rw [isSenTailCdf_iff, isUpperTailCdf_iff, isLowerTailCdf_iff_tendsto_atTop]
  refine ⟨fun ⟨hε, hF, hlim⟩ ↦
      ⟨⟨hε, hF, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_⟩,
       ⟨hε, hF, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_⟩⟩,
    fun ⟨⟨hε, hF, h_up⟩, ⟨_, _, h_low⟩⟩ ↦
      ⟨hε, hF, by simpa only [mul_add, add_zero] using h_up.add h_low⟩⟩ <;>
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  · exact mul_nonneg (Real.rpow_nonneg hx ε) (sub_nonneg.mpr (hF.le_one x))
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hF.nonneg (-x)))
      (Real.rpow_nonneg hx ε)
  · exact mul_nonneg (Real.rpow_nonneg hx ε) (hF.nonneg (-x))
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sub_nonneg.mpr (hF.le_one x)))
      (Real.rpow_nonneg hx ε)

/-- Monotonicity of `IsUpperTailCdf` for `0 < δ ≤ ε`. -/
theorem IsUpperTailCdf.mono {δ ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (h : IsUpperTailCdf ε F) : IsUpperTailCdf δ F := by
  refine ⟨hδ, h.isCdf, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tendsto ?_
    ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) δ)
      (sub_nonneg.mpr (h.isCdf.le_one x))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hδε)
      (sub_nonneg.mpr (h.isCdf.le_one x))

/-- Monotonicity of `IsLowerTailCdf` for `0 < δ ≤ ε`. -/
theorem IsLowerTailCdf.mono {δ ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (h : IsLowerTailCdf ε F) : IsLowerTailCdf δ F := by
  rw [isLowerTailCdf_iff_tendsto_atTop] at h ⊢
  refine ⟨hδ, h.2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.2.2 ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) δ) (h.2.1.nonneg (-x))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hδε) (h.2.1.nonneg (-x))

/-- Monotonicity of `IsSenTailCdf` for `0 < δ ≤ ε`. -/
theorem IsSenTailCdf.mono {δ ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (h : IsSenTailCdf ε F) : IsSenTailCdf δ F := by
  rw [isSenTailCdf_iff_upper_and_lower] at h ⊢
  exact ⟨h.1.mono hδ hδε, h.2.mono hδ hδε⟩

/-- Equivalence between `IsSenTailCdf ε F` and `x ^ ε * P(|X| ≥ x) → 0` as `x → +∞` for a random
variable `X` with cumulative distribution function `F`. -/
theorem isSenTailCdf_iff_tendsto_abs_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {ε : ℝ} (hε : 0 < ε) :
    IsSenTailCdf ε F ↔ Tendsto (fun x : ℝ ↦ x ^ ε * P.real {ω | x ≤ |X ω|}) atTop (𝓝 0) := by
  rw [isSenTailCdf_iff, and_iff_right hε, and_iff_right hF]
  have h_gt (t : ℝ) : P.real (X ⁻¹' Set.Ioi t) = 1 - F t := by
    have hcompl : X ⁻¹' Set.Ioi t = (X ⁻¹' Set.Iic t)ᶜ := by ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub₀ (hX.nullMeasurable measurableSet_Iic)]
    exact congrArg (1 - ·) (hFX t)
  constructor
  · intro hlim
    have hhalf : Tendsto (fun x : ℝ ↦
        (2 : ℝ) ^ ε * ((x / 2) ^ ε * (1 - F (x / 2) + F (-(x / 2))))) atTop (𝓝 0) := by
      have hc := (hlim.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))).const_mul
        ((2 : ℝ) ^ ε)
      simp only [Function.comp_def, id_eq, ← div_eq_mul_inv, mul_zero] at hc
      exact hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact mul_nonneg (Real.rpow_nonneg hx.le ε) measureReal_nonneg)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hsub : {ω | x ≤ |X ω|} ⊆ X ⁻¹' Set.Ioi (x / 2) ∪ X ⁻¹' Set.Iic (-(x / 2)) :=
            fun ω hω ↦ by
              change x ≤ |X ω| at hω
              rcases le_abs.mp hω with h1 | h1
              · exact Or.inl (show x / 2 < X ω by linarith)
              · exact Or.inr (show X ω ≤ -(x / 2) by linarith)
          have hprob : P.real {ω | x ≤ |X ω|} ≤ 1 - F (x / 2) + F (-(x / 2)) :=
            (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by rw [h_gt (x / 2)]; exact congrArg (_ + ·) (hFX (-(x / 2)))))
          have hpow : x ^ ε = (2 : ℝ) ^ ε * (x / 2) ^ ε := by
            rw [← Real.mul_rpow zero_le_two (by positivity)]; ring_nf
          rw [hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg (by positivity) ε))
            (Real.rpow_nonneg zero_le_two ε))
  · intro hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact mul_nonneg (Real.rpow_nonneg hx.le ε)
            (add_nonneg (sub_nonneg.mpr (hF.le_one x)) (hF.nonneg (-x))))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hdisj : Disjoint (X ⁻¹' Set.Ioi x) (X ⁻¹' Set.Iic (-x)) :=
            Set.disjoint_left.mpr fun ω h1 h2 ↦ by
              change x < X ω at h1; change X ω ≤ -x at h2; linarith
          have hsub : X ⁻¹' Set.Ioi x ∪ X ⁻¹' Set.Iic (-x) ⊆ {ω | x ≤ |X ω|} := fun ω hω ↦ by
            rcases hω with h1 | h1
            · change x < X ω at h1; exact le_abs.mpr (Or.inl h1.le)
            · change X ω ≤ -x at h1; exact le_abs.mpr (Or.inr (show x ≤ -X ω by linarith))
          have h_union :
              P.real (X ⁻¹' Set.Ioi x ∪ X ⁻¹' Set.Iic (-x)) = 1 - F x + F (-x) := by
            rw [measureReal_union₀ (hX.nullMeasurable measurableSet_Iic) hdisj.aedisjoint
              (measure_ne_top P _) (measure_ne_top P _), h_gt x]
            exact congrArg (_ + ·) (hFX (-x))
          exact mul_le_mul_of_nonneg_left (h_union ▸ measureReal_mono hsub)
            (Real.rpow_nonneg hx.le ε))

private lemma tendsto_rpow_mul_measureReal_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) {S : ℝ → Set ℝ}
    (hS_meas : ∀ x, MeasurableSet (S x)) (hS_vanish : ∀ y, ∀ᶠ x in atTop, y ∉ S x)
    {ε : ℝ} (hε : 0 < ε) (hint : Integrable (fun y ↦ (g y) ^ ε) μ)
    (hle : ∀ x > 0, ∀ y ∈ S x, x ≤ g y) :
    Tendsto (fun x : ℝ ↦ x ^ ε * μ.real (S x)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ ∫ y, (S x).indicator (fun z ↦ (g z) ^ ε) y ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun y ↦ (g y) ^ ε)
      (Eventually.of_forall fun x ↦
        ((hg_meas.pow_const ε).indicator (hS_meas x)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (hg_nn z) ε) y)]
        exact Set.indicator_le_self' (fun z _ ↦ Real.rpow_nonneg (hg_nn z) ε) y)
      hint
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hS_vanish y] with x hx
        exact (Set.indicator_of_notMem hx _).symm))
    rwa [integral_const, smul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact mul_nonneg (Real.rpow_nonneg hx.le ε) measureReal_nonneg)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, integral_indicator (hS_meas x)]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hint.integrableOn
          (hS_meas x) fun y hy ↦ Real.rpow_le_rpow hx.le (hle x hx y hy) hε.le)

/-- Every `F` in `IsUpperMomentCdf ε F` with `0 < ε` belongs to `IsUpperTailCdf ε F`. -/
theorem IsUpperMomentCdf.isUpperTailCdf_self {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf ε F) : IsUpperTailCdf ε F := by
  have : IsProbabilityMeasure hF.1.toStieltjesFunction.measure := hF.1.isProbabilityMeasure_measure
  set μ := hF.1.toStieltjesFunction.measure
  have hlim := tendsto_rpow_mul_measureReal_atTop (μ := μ) (g := fun y ↦ max y 0)
    (measurable_id.max measurable_const) (fun _ ↦ le_max_right _ _) (S := Set.Ioi)
    (fun _ ↦ measurableSet_Ioi)
    (fun y ↦ by filter_upwards [eventually_ge_atTop y] with x hx; exact not_lt.mpr hx)
    hε ((isUpperMomentCdf_iff_integrable hF.1).mp hF)
    (fun _ _ y hy ↦ hy.le.trans (le_max_left y 0))
  refine ⟨hε, hF.1, hlim.congr fun x ↦ ?_⟩
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hF.1.cdf_measure]

/-- Every `F` in `IsUpperMomentCdf r F` belongs to `IsUpperTailCdf ε F` for `0 < ε ≤ r`. -/
theorem IsUpperMomentCdf.isUpperTailCdf {r ε : ℝ} {F : ℝ → ℝ} (hF : IsUpperMomentCdf r F)
    (hε0 : 0 < ε) (hεr : ε ≤ r) : IsUpperTailCdf ε F :=
  (hF.mono_exponent hε0 hεr).isUpperTailCdf_self hε0

/-- Every `F` in `IsLowerMomentCdf ε F` with `0 < ε` belongs to `IsLowerTailCdf ε F`. -/
theorem IsLowerMomentCdf.isLowerTailCdf_self {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf ε F) : IsLowerTailCdf ε F := by
  have : IsProbabilityMeasure hF.1.toStieltjesFunction.measure := hF.1.isProbabilityMeasure_measure
  set μ := hF.1.toStieltjesFunction.measure
  have hlim := tendsto_rpow_mul_measureReal_atTop (μ := μ) (g := fun y ↦ max (-y) 0)
    (measurable_id.neg.max measurable_const) (fun _ ↦ le_max_right _ _) (S := fun x ↦ Set.Iic (-x))
    (fun _ ↦ measurableSet_Iic)
    (fun y ↦ by
      filter_upwards [eventually_gt_atTop (-y)] with x hx
      exact not_le.mpr (neg_lt.mp hx))
    hε ((isLowerMomentCdf_iff_integrable hF.1).mp hF)
    (fun _ _ y hy ↦ (le_neg.mpr hy).trans (le_max_left (-y) 0))
  refine isLowerTailCdf_iff_tendsto_atTop.mpr ⟨hε, hF.1, hlim.congr fun x ↦ ?_⟩
  rw [← cdf_eq_real, hF.1.cdf_measure]

/-- Every `F` in `IsLowerMomentCdf r F` belongs to `IsLowerTailCdf ε F` for `0 < ε ≤ r`. -/
theorem IsLowerMomentCdf.isLowerTailCdf {r ε : ℝ} {F : ℝ → ℝ} (hF : IsLowerMomentCdf r F)
    (hε0 : 0 < ε) (hεr : ε ≤ r) : IsLowerTailCdf ε F :=
  (hF.mono_exponent hε0 hεr).isLowerTailCdf_self hε0

/-- Every `F` in `IsMomentCdf ε F` with `0 < ε` belongs to `IsSenTailCdf ε F`. -/
theorem IsMomentCdf.isSenTailCdf {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ} (hF : IsMomentCdf ε F) :
    IsSenTailCdf ε F :=
  isSenTailCdf_iff_upper_and_lower.mpr ⟨hF.1.isUpperTailCdf_self hε, hF.2.isLowerTailCdf_self hε⟩

/-- Reformulation of `∃ ε > 0, IsUpperMomentCdf 1 F ∧ IsSenTailCdf ε F` via `IsLowerTailCdf ε F`. -/
theorem exists_isSenTailCdf_and_upperMoment_iff {F : ℝ → ℝ} :
    (∃ ε > 0, IsUpperMomentCdf 1 F ∧ IsSenTailCdf ε F) ↔
      ∃ ε > 0, IsUpperMomentCdf 1 F ∧ IsLowerTailCdf ε F := by
  constructor
  · rintro ⟨ε, hε, hF, hSen⟩
    exact ⟨ε, hε, hF, (isSenTailCdf_iff_upper_and_lower.mp hSen).2⟩
  · rintro ⟨ε, hε, hF, hLow⟩
    have hm : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    exact ⟨min ε (1 / 2), hm, hF, isSenTailCdf_iff_upper_and_lower.mpr
      ⟨hF.isUpperTailCdf hm ((min_le_right _ _).trans (by norm_num)),
        hLow.mono hm (min_le_left _ _)⟩⟩

/-- Moment sufficient condition for `IsUpperMomentCdf 1 F` and `IsSenTailCdf`: if
`IsUpperMomentCdf 1 F` and `IsLowerMomentCdf ε F` hold for some `ε > 0`, then `F` belongs to
`IsSenTailCdf ε' F` for some `ε' > 0`. -/
theorem exists_isSenTailCdf_of_upperMoment_one_of_lowerMoment {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) {ε : ℝ} (hε : 0 < ε) (hLow : IsLowerMomentCdf ε F) :
    ∃ ε' > 0, IsUpperMomentCdf 1 F ∧ IsSenTailCdf ε' F :=
  exists_isSenTailCdf_and_upperMoment_iff.mpr ⟨ε, hε, hF, hLow.isLowerTailCdf_self hε⟩

/-- Reformulation of `∃ ε > 0, IsLowerMomentCdf 1 F ∧ IsSenTailCdf ε F` via `IsUpperTailCdf ε F`. -/
theorem exists_isSenTailCdf_and_lowerMoment_iff {F : ℝ → ℝ} :
    (∃ ε > 0, IsLowerMomentCdf 1 F ∧ IsSenTailCdf ε F) ↔
      ∃ ε > 0, IsLowerMomentCdf 1 F ∧ IsUpperTailCdf ε F := by
  constructor
  · rintro ⟨ε, hε, hF, hSen⟩
    exact ⟨ε, hε, hF, (isSenTailCdf_iff_upper_and_lower.mp hSen).1⟩
  · rintro ⟨ε, hε, hF, hUp⟩
    have hm : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    exact ⟨min ε (1 / 2), hm, hF, isSenTailCdf_iff_upper_and_lower.mpr
      ⟨hUp.mono hm (min_le_left _ _),
        hF.isLowerTailCdf hm ((min_le_right _ _).trans (by norm_num))⟩⟩

/-- Moment sufficient condition for `IsLowerMomentCdf 1 F` and `IsSenTailCdf`: if
`IsLowerMomentCdf 1 F` and `IsUpperMomentCdf ε F` hold for some `ε > 0`, then `F` belongs to
`IsSenTailCdf ε' F` for some `ε' > 0`. -/
theorem exists_isSenTailCdf_of_lowerMoment_one_of_upperMoment {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) {ε : ℝ} (hε : 0 < ε) (hUp : IsUpperMomentCdf ε F) :
    ∃ ε' > 0, IsLowerMomentCdf 1 F ∧ IsSenTailCdf ε' F :=
  exists_isSenTailCdf_and_lowerMoment_iff.mpr ⟨ε, hε, hF, hUp.isUpperTailCdf_self hε⟩

end SenTailClasses

end Papers.arxiv_2501_17722
