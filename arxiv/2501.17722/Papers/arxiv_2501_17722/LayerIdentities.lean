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

public import Papers.arxiv_2501_17722.ExcessObservables

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Deterministic Integrated-Quantile Remainder Identities, Vervaat Process, and Endpoint Example

Asymmetric integrated-quantile remainder $\mathrm{Rem}(p; F, G)$, its nonnegativity, symmetrization,
and Kolmogorov supremum bound; upper, lower, middle, and full-line integrated-quantile difference
identities; the Vervaat process representation; and the $U[0,1]$ versus $U[0,2]$ endpoint truncation
counterexample.

## Main declarations

* `Papers.«arxiv-2501.17722».quantileRem`, `Papers.«arxiv-2501.17722».quantileRem_nonneg`,
  `Papers.«arxiv-2501.17722».quantileRem_add_symm`,
  `Papers.«arxiv-2501.17722».quantileRem_le_intervalIntegral_sub`,
  `Papers.«arxiv-2501.17722».quantileRem_le_mul_kolmogorovCdfDist`,
  `Papers.«arxiv-2501.17722».abs_quantileRem_le_mul_kolmogorovCdfDist`: remainder functional,
  nonnegativity, symmetrization, and Kolmogorov supremum bounds.
* `Papers.«arxiv-2501.17722».IsUpperMomentCdf.integrableOn_sub_Ioi`,
  `Papers.«arxiv-2501.17722».IsUpperMomentCdf.setIntegral_Ioo_genInvCdf_sub`,
  `Papers.«arxiv-2501.17722».IsUpperMomentCdf.upperLayerInt_sub_eq`: upper-layer integrated-quantile
  difference identities.
* `Papers.«arxiv-2501.17722».IsLowerMomentCdf.integrableOn_sub_Iic`,
  `Papers.«arxiv-2501.17722».IsLowerMomentCdf.setIntegral_Ioo_genInvCdf_sub`,
  `Papers.«arxiv-2501.17722».IsLowerMomentCdf.lowerLayerInt_sub_eq`: lower-layer integrated-quantile
  difference identities.
* `Papers.«arxiv-2501.17722».vervaatProcess`,
  `Papers.«arxiv-2501.17722».IsLowerMomentCdf.vervaatProcess_eq_quantileRem`,
  `Papers.«arxiv-2501.17722».IsLowerMomentCdf.vervaatProcess_nonneg`,
  `Papers.«arxiv-2501.17722».vervaatProcess_uniform_Icc`: general Vervaat process, exact equality
  with `quantileRem`, nonnegativity, and uniform-on-`[0, 1]` Bahadur–Kiefer integral reduction.
* `Papers.«arxiv-2501.17722».setIntegral_Ioo_middle_genInvCdf_sub`,
  `Papers.«arxiv-2501.17722».middleLayerInt_sub_eq`: middle-layer integrated-quantile difference
  identities.
* `Papers.«arxiv-2501.17722».IsMomentCdf.integrable_sub`,
  `Papers.«arxiv-2501.17722».IsMomentCdf.setIntegral_genInvCdf_sub_eq_integral_sub`,
  `Papers.«arxiv-2501.17722».IsMomentCdf.cdfMean_sub_eq_integral_sub`: full-line integrated-quantile
  identities.
* `Papers.«arxiv-2501.17722».uniform_counterexample_endpoint_integral`,
  `Papers.«arxiv-2501.17722».qq_1lower_integral_limit_counterexample`: $U[0,1]$ versus $U[0,2]$
  endpoint truncation and Appendix A.2 `\eqref{qq-1lower}` integral-limit counterexamples.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):

* `\label{note-0}`, `\label{eq-0}`, `\label{proof-eq-0}`, `\label{example-lower2a}`:
  `IsMomentCdf.integrable_sub`, `IsMomentCdf.setIntegral_genInvCdf_sub_eq_integral_sub`,
  `IsMomentCdf.cdfMean_sub_eq_integral_sub`, `IsMomentCdf.upperLayerInt_sub_add_lowerLayerInt_sub`.
* `\label{theorem-0upper}`, `\label{eq-1upper}`, `\label{qq-3upper}`, `\label{r-prop-0upper}`,
  `\label{r-prop-1upper}`, `\label{note-rem}`, `\label{note-symm}`: `quantileRem`,
  `quantileRem_nonneg`, `quantileRem_add_symm`, `quantileRem_le_intervalIntegral_sub`,
  `quantileRem_le_mul_kolmogorovCdfDist`, `abs_quantileRem_le_mul_kolmogorovCdfDist`,
  `IsUpperMomentCdf.integrableOn_sub_Ioi`, `IsUpperMomentCdf.setIntegral_Ioo_genInvCdf_sub`,
  `IsUpperMomentCdf.upperLayerInt_sub_eq`, `IsUpperMomentCdf.setIntegral_Ioi_sub_eq_one_sub_sub`.
* `\label{theorem-0lower}`, `\label{eq-1lower}`, `\eqref{qq-1lower}`, `\label{note-vervaat}`:
  `IsLowerMomentCdf.integrableOn_sub_Iic`, `IsLowerMomentCdf.setIntegral_Ioo_genInvCdf_sub`,
  `IsLowerMomentCdf.lowerLayerInt_sub_eq`, `IsLowerMomentCdf.setIntegral_Iic_sub_eq`,
  `qq_1lower_integral_limit_counterexample`, `vervaatProcess`,
  `IsLowerMomentCdf.vervaatProcess_eq_quantileRem`, `IsLowerMomentCdf.vervaatProcess_nonneg`,
  `vervaatProcess_uniform_Icc`.
* `\label{theorem-0middle}`, `\label{eq-1middle}`, `\label{note-4}`, `\label{ex-counter}`:
  `setIntegral_Ioo_middle_genInvCdf_sub`, `middleLayerInt_sub_eq`,
  `uniform_counterexample_endpoint_integral`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private interval-splitting helpers -/

private lemma ioo_ae_eq_union_ident {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  rw [(Set.Ioc_union_Ioo_eq_Ioo hab.le hbc).symm]
  exact (Ioo_ae_eq_Ioc.symm).union .rfl

private lemma setIntegral_ioo_split_ident {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u :=
  (setIntegral_congr_set (ioo_ae_eq_union_ident hab hbc)).trans <|
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioo
      (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hbc.le))
      (hf.mono_set (Set.Ioo_subset_Ioo hab.le le_rfl))

private lemma ioi_eq_ioc_union_ioi {a b : ℝ} (hab : a ≤ b) :
    Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
  ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  exact ⟨fun h ↦ (le_or_gt x b).imp (fun h1 ↦ ⟨h, h1⟩) id,
    fun h ↦ h.elim (fun h1 ↦ h1.1) hab.trans_lt⟩

private lemma iic_eq_iic_union_ioc {a b : ℝ} (hab : a ≤ b) :
    Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
  ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
  exact ⟨fun h ↦ (le_or_gt x a).imp id (fun h1 ↦ ⟨h1, h⟩),
    fun h ↦ h.elim (fun h1 ↦ h1.trans hab) (fun h2 ↦ h2.2)⟩

private lemma intervalIntegrable_of_isCdf {F : ℝ → ℝ} (hF : IsCdf F) (a b : ℝ) :
    IntervalIntegrable F volume a b := by
  refine intervalIntegrable_iff.mpr ((integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).mono'
    hF.monotone.measurable.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x

/-! ### Remainder functional, nonnegativity, symmetrization, and Kolmogorov bounds -/

section RemainderProperties

/-- Asymmetric integrated-quantile remainder `∫ x in genInvCdf G p..genInvCdf F p, (G x - p)`. -/
noncomputable def quantileRem (p : ℝ) (F G : ℝ → ℝ) : ℝ :=
  ∫ x in genInvCdf G p..genInvCdf F p, (G x - p)

theorem quantileRem_def (p : ℝ) :
    quantileRem p = fun F G ↦ ∫ x in genInvCdf G p..genInvCdf F p, (G x - p) := (rfl)

@[simp, grind =]
theorem quantileRem_apply (p : ℝ) (F G : ℝ → ℝ) :
    quantileRem p F G = ∫ x in genInvCdf G p..genInvCdf F p, (G x - p) := (rfl)

/-- At `G = F`, the integrated-quantile remainder vanishes. -/
theorem quantileRem_self (p : ℝ) (F : ℝ → ℝ) : quantileRem p F F = 0 := by
  rw [quantileRem_apply, intervalIntegral.integral_same]

/-- Remainder nonnegativity: `0 ≤ quantileRem p F G` for `IsCdf G` and `p ∈ (0, 1)`. -/
theorem quantileRem_nonneg {F G : ℝ → ℝ} (hG : IsCdf G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ quantileRem p F G := by
  rw [quantileRem_apply]
  rcases le_total (genInvCdf G p) (genInvCdf F p) with hle | hle
  · exact intervalIntegral.integral_nonneg hle fun x hx ↦
      sub_nonneg.mpr ((hG.genInvCdf_le_iff hp.1 hp.2).mp hx.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      neg_nonneg.mpr (sub_nonpos.mpr ((hG.lt_genInvCdf_iff hp.1 hp.2).mp hx.2).le)

/-- Remainder symmetrization identity:
`quantileRem p F G + quantileRem p G F = ∫ x in genInvCdf G p..genInvCdf F p, (G x - F x)`. -/
theorem quantileRem_add_symm {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (p : ℝ) :
    quantileRem p F G + quantileRem p G F =
      ∫ x in genInvCdf G p..genInvCdf F p, (G x - F x) := by
  rw [quantileRem_apply, quantileRem_apply, intervalIntegral.integral_symm (genInvCdf G p),
    ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_of_isCdf hG _ _).sub intervalIntegrable_const)
      ((intervalIntegrable_of_isCdf hF _ _).sub intervalIntegrable_const)]
  congr 1; ext x; ring

/-- Interval-integral upper bound on `quantileRem p F G` for `IsCdf F`, `IsCdf G`, and
`p ∈ (0, 1)`. -/
theorem quantileRem_le_intervalIntegral_sub {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    quantileRem p F G ≤ ∫ x in genInvCdf G p..genInvCdf F p, (G x - F x) := by
  linarith [quantileRem_add_symm hF hG p, quantileRem_nonneg hF (F := G) hp]

/-- Kolmogorov supremum upper bound on `quantileRem p F G` for `IsCdf F`, `IsCdf G`, and
`p ∈ (0, 1)`. -/
theorem quantileRem_le_mul_kolmogorovCdfDist {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    quantileRem p F G ≤ |genInvCdf G p - genInvCdf F p| * kolmogorovCdfDist G F := by
  have hbdd := bddAbove_range_abs_sub_of_Icc hG.mem_Icc hF.mem_Icc
  calc quantileRem p F G
      ≤ ∫ x in genInvCdf G p..genInvCdf F p, (G x - F x) :=
        quantileRem_le_intervalIntegral_sub hF hG hp
    _ ≤ |∫ x in genInvCdf G p..genInvCdf F p, (G x - F x)| := le_abs_self _
    _ ≤ kolmogorovCdfDist G F * |genInvCdf F p - genInvCdf G p| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
          (a := genInvCdf G p) (b := genInvCdf F p) (f := fun x ↦ G x - F x)
          (C := kolmogorovCdfDist G F) fun x _ ↦ by
            simpa only [Real.norm_eq_abs] using abs_sub_le_kolmogorovCdfDist hbdd x
    _ = |genInvCdf G p - genInvCdf F p| * kolmogorovCdfDist G F := by
        rw [abs_sub_comm, mul_comm]

/-- Absolute Kolmogorov supremum bound on `quantileRem p F G` for `IsCdf F`, `IsCdf G`, and
`p ∈ (0, 1)`. -/
theorem abs_quantileRem_le_mul_kolmogorovCdfDist {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    |quantileRem p F G| ≤ |genInvCdf G p - genInvCdf F p| * kolmogorovCdfDist G F := by
  rw [abs_of_nonneg (quantileRem_nonneg hG hp)]
  exact quantileRem_le_mul_kolmogorovCdfDist hF hG hp

end RemainderProperties

/-! ### Upper, lower, middle, and full-line integrated-quantile identities -/

section DeterministicIdentities

/-- `F - G` is integrable on `Set.Ioi (genInvCdf F p)` when `F, G` belong to `IsUpperMomentCdf 1`
and `p ∈ (0, 1)`. -/
theorem IsUpperMomentCdf.integrableOn_sub_Ioi {F G : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    (hG : IsUpperMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IntegrableOn (fun x ↦ F x - G x) (Set.Ioi (genInvCdf F p)) := by
  have hG_int_F : IntegrableOn (fun x ↦ 1 - G x) (Set.Ioi (genInvCdf F p)) := by
    rcases le_total (genInvCdf G p) (genInvCdf F p) with hle | hle
    · exact (hG.integrableOn_one_sub_Ioi hp).mono_set (Set.Ioi_subset_Ioi hle)
    · rw [ioi_eq_ioc_union_ioi hle]
      exact ((intervalIntegrable_const.sub (intervalIntegrable_of_isCdf hG.isCdf _ _)).1).union
        (hG.integrableOn_one_sub_Ioi hp)
  have hfun : (fun x ↦ F x - G x) = fun x ↦ (1 - G x) - (1 - F x) := by ext x; ring
  rw [hfun]; exact hG_int_F.sub (hF.integrableOn_one_sub_Ioi hp)

/-- Survival-integral difference identity on `Set.Ioi (genInvCdf F p)` for `IsUpperMomentCdf 1`. -/
theorem IsUpperMomentCdf.setIntegral_Ioi_sub_eq_one_sub_sub {F G : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hG : IsUpperMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ x in Set.Ioi (genInvCdf F p), (F x - G x) =
      (∫ x in Set.Ioi (genInvCdf F p), (1 - G x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) := by
  have hF_tail := hF.integrableOn_one_sub_Ioi hp
  have hG_tail_F : IntegrableOn (fun x ↦ 1 - G x) (Set.Ioi (genInvCdf F p)) := by
    have hfun : (fun x ↦ 1 - G x) = fun x ↦ (F x - G x) + (1 - F x) := by ext x; ring
    rw [hfun]; exact (hF.integrableOn_sub_Ioi hG hp).add hF_tail
  rw [← integral_sub hG_tail_F hF_tail]; congr 1; ext x; ring

/-- Upper-layer integrated-quantile difference identity for `F, G` in `IsUpperMomentCdf 1` and
`p ∈ (0, 1)`. -/
theorem IsUpperMomentCdf.setIntegral_Ioo_genInvCdf_sub {F G : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    (hG : IsUpperMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ u in Set.Ioo p 1, (genInvCdf G u - genInvCdf F u) =
      (∫ x in Set.Ioi (genInvCdf F p), (F x - G x)) - quantileRem p F G := by
  have hG_tail := hG.integrableOn_one_sub_Ioi hp
  have hG_split : ∫ x in Set.Ioi (genInvCdf G p), (1 - G x) =
      (∫ x in genInvCdf G p..genInvCdf F p, (1 - G x)) +
      ∫ x in Set.Ioi (genInvCdf F p), (1 - G x) := by
    rcases le_total (genInvCdf G p) (genInvCdf F p) with hle | hle
    · have hdisj : Disjoint (Set.Ioc (genInvCdf G p) (genInvCdf F p)) (Set.Ioi (genInvCdf F p)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
      rw [intervalIntegral.integral_of_le hle, ioi_eq_ioc_union_ioi hle,
        setIntegral_union hdisj measurableSet_Ioi
          (hG_tail.mono_set Set.Ioc_subset_Ioi_self) (hG_tail.mono_set (Set.Ioi_subset_Ioi hle))]
    · have hdisj : Disjoint (Set.Ioc (genInvCdf F p) (genInvCdf G p)) (Set.Ioi (genInvCdf G p)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
        ioi_eq_ioc_union_ioi hle, setIntegral_union hdisj measurableSet_Ioi
          (intervalIntegrable_const.sub (intervalIntegrable_of_isCdf hG.isCdf _ _)).1 hG_tail]
      ring
  have hrem_eq : quantileRem p F G =
      (1 - p) * (genInvCdf F p - genInvCdf G p) -
      ∫ x in genInvCdf G p..genInvCdf F p, (1 - G x) := by
    rw [quantileRem_apply,
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_of_isCdf hG.isCdf _ _),
      intervalIntegral.integral_sub (intervalIntegrable_of_isCdf hG.isCdf _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [integral_sub ((isUpperMomentCdf_one_iff_integrableOn_Ioo hG.isCdf hp).mp hG)
      ((isUpperMomentCdf_one_iff_integrableOn_Ioo hF.isCdf hp).mp hF),
    ← upperLayerInt_apply, ← upperLayerInt_apply, hG.upperLayerInt_eq_add_setIntegral hp,
    hF.upperLayerInt_eq_add_setIntegral hp, hG_split,
    hF.setIntegral_Ioi_sub_eq_one_sub_sub hG hp, hrem_eq]; ring

/-- Difference of `upperLayerInt` observables in terms of the tail difference integral and
`quantileRem`. -/
theorem IsUpperMomentCdf.upperLayerInt_sub_eq {F G : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    (hG : IsUpperMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    upperLayerInt G p - upperLayerInt F p =
      (∫ x in Set.Ioi (genInvCdf F p), (F x - G x)) - quantileRem p F G := by
  rw [upperLayerInt_apply, upperLayerInt_apply,
    ← integral_sub ((isUpperMomentCdf_one_iff_integrableOn_Ioo hG.isCdf hp).mp hG)
      ((isUpperMomentCdf_one_iff_integrableOn_Ioo hF.isCdf hp).mp hF),
    hF.setIntegral_Ioo_genInvCdf_sub hG hp]

/-- `F - G` is integrable on `Set.Iic (genInvCdf F p)` when `F, G` belong to `IsLowerMomentCdf 1`
and `p ∈ (0, 1)`. -/
theorem IsLowerMomentCdf.integrableOn_sub_Iic {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IntegrableOn (fun x ↦ F x - G x) (Set.Iic (genInvCdf F p)) := by
  have hG_int_F : IntegrableOn G (Set.Iic (genInvCdf F p)) := by
    rcases le_total (genInvCdf F p) (genInvCdf G p) with hle | hle
    · exact (hG.integrableOn_Iic hp).mono_set (Set.Iic_subset_Iic.mpr hle)
    · rw [iic_eq_iic_union_ioc hle]
      exact (hG.integrableOn_Iic hp).union (intervalIntegrable_of_isCdf hG.isCdf _ _).1
  exact (hF.integrableOn_Iic hp).sub hG_int_F

/-- Lower-tail CDF difference integral split on `Set.Iic (genInvCdf F p)` for
`IsLowerMomentCdf 1`. -/
theorem IsLowerMomentCdf.setIntegral_Iic_sub_eq {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ x in Set.Iic (genInvCdf F p), (F x - G x) =
      (∫ x in Set.Iic (genInvCdf F p), F x) - ∫ x in Set.Iic (genInvCdf F p), G x := by
  have hF_tail := hF.integrableOn_Iic hp
  have hG_tail_F : IntegrableOn G (Set.Iic (genInvCdf F p)) := by
    have hfun : G = fun x ↦ F x - (F x - G x) := by ext x; ring
    rw [hfun]; exact hF_tail.sub (hF.integrableOn_sub_Iic hG hp)
  exact integral_sub hF_tail hG_tail_F

/-- Lower-layer integrated-quantile difference identity for `F, G` in `IsLowerMomentCdf 1` and
`p ∈ (0, 1)`. -/
theorem IsLowerMomentCdf.setIntegral_Ioo_genInvCdf_sub {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ u in Set.Ioo 0 p, (genInvCdf G u - genInvCdf F u) =
      (∫ x in Set.Iic (genInvCdf F p), (F x - G x)) + quantileRem p F G := by
  have hG_tail := hG.integrableOn_Iic hp
  have hG_split : ∫ x in Set.Iic (genInvCdf G p), G x =
      (∫ x in Set.Iic (genInvCdf F p), G x) + ∫ x in genInvCdf F p..genInvCdf G p, G x := by
    rcases le_total (genInvCdf F p) (genInvCdf G p) with hle | hle
    · have hdisj : Disjoint (Set.Iic (genInvCdf F p)) (Set.Ioc (genInvCdf F p) (genInvCdf G p)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
      rw [intervalIntegral.integral_of_le hle, iic_eq_iic_union_ioc hle,
        setIntegral_union hdisj measurableSet_Ioc
          (hG_tail.mono_set (Set.Iic_subset_Iic.mpr hle))
          (hG_tail.mono_set Set.Ioc_subset_Iic_self)]
    · have hdisj : Disjoint (Set.Iic (genInvCdf G p)) (Set.Ioc (genInvCdf G p) (genInvCdf F p)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
        iic_eq_iic_union_ioc hle,
        setIntegral_union hdisj measurableSet_Ioc hG_tail
          (intervalIntegrable_of_isCdf hG.isCdf _ _).1]
      ring
  have hrem_eq : quantileRem p F G =
      p * (genInvCdf G p - genInvCdf F p) - ∫ x in genInvCdf F p..genInvCdf G p, G x := by
    rw [quantileRem_apply,
      intervalIntegral.integral_sub (intervalIntegrable_of_isCdf hG.isCdf _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm (genInvCdf F p)]
    ring
  rw [integral_sub ((isLowerMomentCdf_one_iff_integrableOn_Ioo hG.isCdf hp).mp hG)
      ((isLowerMomentCdf_one_iff_integrableOn_Ioo hF.isCdf hp).mp hF),
    ← lowerLayerInt_apply, ← lowerLayerInt_apply, hG.lowerLayerInt_eq_sub_setIntegral hp,
    hF.lowerLayerInt_eq_sub_setIntegral hp, hG_split, hF.setIntegral_Iic_sub_eq hG hp, hrem_eq]
  ring

/-- Difference of `lowerLayerInt` observables in terms of the lower-tail difference integral and
`quantileRem`. -/
theorem IsLowerMomentCdf.lowerLayerInt_sub_eq {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    lowerLayerInt G p - lowerLayerInt F p =
      (∫ x in Set.Iic (genInvCdf F p), (F x - G x)) + quantileRem p F G := by
  rw [lowerLayerInt_apply, lowerLayerInt_apply,
    ← integral_sub ((isLowerMomentCdf_one_iff_integrableOn_Ioo hG.isCdf hp).mp hG)
      ((isLowerMomentCdf_one_iff_integrableOn_Ioo hF.isCdf hp).mp hF),
    hF.setIntegral_Ioo_genInvCdf_sub hG hp]

/-- General Vervaat process functional
`(lowerLayerInt G p - lowerLayerInt F p) + ∫ x in Set.Iic (genInvCdf F p), (G x - F x)`. -/
noncomputable def vervaatProcess (F G : ℝ → ℝ) (p : ℝ) : ℝ :=
  (lowerLayerInt G p - lowerLayerInt F p) + ∫ x in Set.Iic (genInvCdf F p), (G x - F x)

theorem vervaatProcess_def (F G : ℝ → ℝ) :
    vervaatProcess F G = fun p ↦
      (lowerLayerInt G p - lowerLayerInt F p) + ∫ x in Set.Iic (genInvCdf F p), (G x - F x) :=
  (rfl)

@[simp, grind =]
theorem vervaatProcess_apply (F G : ℝ → ℝ) (p : ℝ) :
    vervaatProcess F G p =
      (lowerLayerInt G p - lowerLayerInt F p) + ∫ x in Set.Iic (genInvCdf F p), (G x - F x) :=
  (rfl)

/-- For `F, G` in `IsLowerMomentCdf 1` and `p ∈ (0, 1)`, `vervaatProcess F G p` coincides with
`quantileRem p F G`. -/
theorem IsLowerMomentCdf.vervaatProcess_eq_quantileRem {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    vervaatProcess F G p = quantileRem p F G := by
  have hneg : ∫ x in Set.Iic (genInvCdf F p), (G x - F x) =
      -(∫ x in Set.Iic (genInvCdf F p), (F x - G x)) := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [vervaatProcess_apply, hF.lowerLayerInt_sub_eq hG hp, hneg]; ring

/-- Nonnegativity of the Vervaat process `0 ≤ vervaatProcess F G p` for `F, G` in
`IsLowerMomentCdf 1` and `p ∈ (0, 1)`. -/
theorem IsLowerMomentCdf.vervaatProcess_nonneg {F G : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    (hG : IsLowerMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ vervaatProcess F G p := by
  rw [hF.vervaatProcess_eq_quantileRem hG hp]
  exact quantileRem_nonneg hG.isCdf hp

/-- Middle-layer integrated-quantile difference identity for arbitrary cumulative distribution
functions `F`, `G` and `0 < p₁ < p₂ < 1`. -/
theorem setIntegral_Ioo_middle_genInvCdf_sub {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    ∫ u in Set.Ioo p₁ p₂, (genInvCdf G u - genInvCdf F u) =
      (∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - G x)) +
        quantileRem p₂ F G - quantileRem p₁ F G := by
  have hG_add : ∫ x in genInvCdf G p₁..genInvCdf G p₂, G x =
      (∫ x in genInvCdf G p₁..genInvCdf F p₁, G x) +
      (∫ x in genInvCdf F p₁..genInvCdf F p₂, G x) +
      ∫ x in genInvCdf F p₂..genInvCdf G p₂, G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_isCdf hG _ _) (intervalIntegrable_of_isCdf hG _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_isCdf hG _ _) (intervalIntegrable_of_isCdf hG _ _)]
  have hrem (p : ℝ) : quantileRem p F G =
      (∫ x in genInvCdf G p..genInvCdf F p, G x) - p * (genInvCdf F p - genInvCdf G p) := by
    rw [quantileRem_apply,
      intervalIntegral.integral_sub (intervalIntegrable_of_isCdf hG _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [integral_sub (integrableOn_genInvCdf_Ioo hG hp₁ hp₂) (integrableOn_genInvCdf_Ioo hF hp₁ hp₂),
    ← middleLayerInt_apply, ← middleLayerInt_apply,
    middleLayerInt_eq_sub_intervalIntegral hG hp₁ hp₁₂ hp₂,
    middleLayerInt_eq_sub_intervalIntegral hF hp₁ hp₁₂ hp₂,
    intervalIntegral.integral_sub (intervalIntegrable_of_isCdf hF _ _)
      (intervalIntegrable_of_isCdf hG _ _),
    hG_add, intervalIntegral.integral_symm (genInvCdf G p₂) (genInvCdf F p₂), hrem p₁, hrem p₂]
  ring

/-- Difference of `middleLayerInt` observables in terms of the interval CDF integral and endpoint
remainders. -/
theorem middleLayerInt_sub_eq {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    middleLayerInt G p₁ p₂ - middleLayerInt F p₁ p₂ =
      (∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - G x)) +
        quantileRem p₂ F G - quantileRem p₁ F G := by
  rw [middleLayerInt_apply, middleLayerInt_apply,
    ← integral_sub (integrableOn_genInvCdf_Ioo hG hp₁ hp₂) (integrableOn_genInvCdf_Ioo hF hp₁ hp₂),
    setIntegral_Ioo_middle_genInvCdf_sub hF hG hp₁ hp₁₂ hp₂]

/-- `F - G` is integrable on `ℝ` when `F, G` belong to `IsMomentCdf 1`. -/
theorem IsMomentCdf.integrable_sub {F G : ℝ → ℝ} (hF : IsMomentCdf 1 F) (hG : IsMomentCdf 1 G) :
    Integrable (fun x ↦ F x - G x) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := genInvCdf F (1 / 2))]
  exact (hF.lower.integrableOn_sub_Iic hG.lower hp).union
    (hF.upper.integrableOn_sub_Ioi hG.upper hp)

/-- Full-line integrated-quantile identity for `F, G` in `IsMomentCdf 1`:
`∫ u in Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u) = ∫ x : ℝ, (F x - G x)`. -/
theorem IsMomentCdf.setIntegral_genInvCdf_sub_eq_integral_sub {F G : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    (hG : IsMomentCdf 1 G) :
    ∫ u in Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u) = ∫ x : ℝ, (F x - G x) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hint_q : IntegrableOn (fun u ↦ genInvCdf G u - genInvCdf F u) (Set.Ioo 0 1) :=
    ((isMomentCdf_one_iff_integrableOn_Ioo hG.isCdf).mp hG).sub
      ((isMomentCdf_one_iff_integrableOn_Ioo hF.isCdf).mp hF)
  have hdisj : Disjoint (Set.Iic (genInvCdf F (1 / 2))) (Set.Ioi (genInvCdf F (1 / 2))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1
  calc ∫ u in Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u)
      = (∫ u in Set.Ioo 0 (1 / 2), (genInvCdf G u - genInvCdf F u)) +
        ∫ u in Set.Ioo (1 / 2) 1, (genInvCdf G u - genInvCdf F u) :=
        setIntegral_ioo_split_ident hp.1 hp.2 hint_q
    _ = (∫ x in Set.Iic (genInvCdf F (1 / 2)), (F x - G x)) +
        ∫ x in Set.Ioi (genInvCdf F (1 / 2)), (F x - G x) := by
        rw [hF.lower.setIntegral_Ioo_genInvCdf_sub hG.lower hp,
          hF.upper.setIntegral_Ioo_genInvCdf_sub hG.upper hp]; ring
    _ = ∫ x in Set.Iic (genInvCdf F (1 / 2)) ∪ Set.Ioi (genInvCdf F (1 / 2)), (F x - G x) :=
        (setIntegral_union hdisj measurableSet_Ioi
          (hF.lower.integrableOn_sub_Iic hG.lower hp)
          (hF.upper.integrableOn_sub_Ioi hG.upper hp)).symm
    _ = ∫ x : ℝ, (F x - G x) := by rw [Set.Iic_union_Ioi, setIntegral_univ]

/-- Difference of population quantile means `cdfMean G - cdfMean F = ∫ x : ℝ, (F x - G x)` for
`F, G` in `IsMomentCdf 1`. -/
theorem IsMomentCdf.cdfMean_sub_eq_integral_sub {F G : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    (hG : IsMomentCdf 1 G) :
    cdfMean G - cdfMean F = ∫ x : ℝ, (F x - G x) := by
  rw [cdfMean_apply, cdfMean_apply,
    ← integral_sub ((isMomentCdf_one_iff_integrableOn_Ioo hG.isCdf).mp hG)
      ((isMomentCdf_one_iff_integrableOn_Ioo hF.isCdf).mp hF),
    hF.setIntegral_genInvCdf_sub_eq_integral_sub hG]

/-- Sum of upper- and lower-layer differences equals `∫ x : ℝ, (F x - G x)` for `F, G` in
`IsMomentCdf 1` and `p ∈ (0, 1)`. -/
theorem IsMomentCdf.upperLayerInt_sub_add_lowerLayerInt_sub {F G : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    (hG : IsMomentCdf 1 G) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (upperLayerInt G p - upperLayerInt F p) + (lowerLayerInt G p - lowerLayerInt F p) =
      ∫ x : ℝ, (F x - G x) := by
  have h1 := lowerLayerInt_add_upperLayerInt_eq_cdfMean hF hp
  have h2 := lowerLayerInt_add_upperLayerInt_eq_cdfMean hG hp
  linarith [hF.cdfMean_sub_eq_integral_sub hG]

end DeterministicIdentities

/-! ### Uniform Vervaat reduction and endpoint truncation counterexample -/

section UniformVervaatAndCounterexample

private lemma cdf_uniform_Icc {a : ℝ} (ha : 0 < a) (x : ℝ) :
    cdf ((ENNReal.ofReal a)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) a)) x =
      if x < 0 then 0 else if x ≤ a then x / a else 1 := by
  set μ : Measure ℝ := (ENNReal.ofReal a)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) a)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top⟩
  rw [cdf_eq_real, Measure.real]
  simp only [μ, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply measurableSet_Iic,
    smul_eq_mul]
  split_ifs with h0 ha_le
  · have hinter : Set.Iic x ∩ Set.Icc 0 a = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ (hy.2.1.trans hy.1).not_gt h0
    simp [hinter]
  · push Not at h0
    have hinter : Set.Iic x ∩ Set.Icc 0 a = Set.Icc 0 x := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ha_le⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal h0, inv_mul_eq_div]
  · push Not at ha_le
    have hinter : Set.Iic x ∩ Set.Icc 0 a = Set.Icc 0 a := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans ha_le.le, h⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_one]

private lemma genInvCdf_uniform_Icc {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    genInvCdf (cdf ((ENNReal.ofReal a)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) a))) u = a * u := by
  have hF : IsCdf (cdf ((ENNReal.ofReal a)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) a))) :=
    isCdf_cdf _
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [hF.genInvCdf_le_iff hu.1 hu.2, cdf_uniform_Icc ha x]
  split_ifs with h0 ha_le
  · exact ⟨fun h ↦ absurd h (not_le.mpr hu.1),
      fun h ↦ absurd h (not_le.mpr (h0.trans (mul_pos ha hu.1)))⟩
  · exact ⟨fun h ↦ by linarith [(le_div_iff₀ ha).mp h],
      fun h ↦ (le_div_iff₀ ha).mpr (by linarith)⟩
  · push Not at ha_le
    exact ⟨fun _ ↦ (mul_lt_of_lt_one_right ha hu.2).le.trans ha_le.le, fun _ ↦ hu.2.le⟩

/-- For the uniform distribution `F = cdf (volume.restrict (Set.Icc 0 1))` and any cumulative
distribution function `G` vanishing on `(-∞, 0)`, the Vervaat process at `p ∈ (0, 1)` reduces to
the lower-layer Bahadur–Kiefer integral `∫ u in Set.Ioo 0 p, ((G⁻¹ u - u) + (G u - u))`. -/
theorem vervaatProcess_uniform_Icc {G : ℝ → ℝ} (hG : IsCdf G) (hG_neg : ∀ x < 0, G x = 0)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let F : ℝ → ℝ := cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
    vervaatProcess F G p =
      ∫ u in Set.Ioo 0 p, ((genInvCdf G u - u) + (G u - u)) := by
  intro F
  have hF_c : IsCdf F := isCdf_cdf _
  have hF_eq : F = cdf ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1)) := by simp [F]
  have hF_val (x : ℝ) : F x = if x < 0 then 0 else if x ≤ 1 then x else 1 := by
    rw [hF_eq, cdf_uniform_Icc zero_lt_one x]; simp
  have hFp : genInvCdf F p = p := by
    rw [hF_eq, genInvCdf_uniform_Icc zero_lt_one hp, one_mul]
  have hF_low : IsLowerMomentCdf 1 F :=
    isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one hF_c fun x hx ↦ by
      rw [hF_val x, ite_eq_left hx]
  have hG_low : IsLowerMomentCdf 1 G := isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one hG hG_neg
  have hint_G := (isLowerMomentCdf_one_iff_integrableOn_Ioo hG hp).mp hG_low
  have hint_F := (isLowerMomentCdf_one_iff_integrableOn_Ioo hF_c hp).mp hF_low
  have hq_congr : ∀ u ∈ Set.Ioo 0 p, genInvCdf G u - genInvCdf F u = genInvCdf G u - u :=
    fun u hu ↦ by rw [hF_eq, genInvCdf_uniform_Icc zero_lt_one ⟨hu.1, hu.2.trans hp.2⟩, one_mul]
  have hint_q : IntegrableOn (fun u ↦ genInvCdf G u - u) (Set.Ioo 0 p) :=
    (hint_G.sub hint_F).congr_fun hq_congr measurableSet_Ioo
  have hlow : lowerLayerInt G p - lowerLayerInt F p = ∫ u in Set.Ioo 0 p, (genInvCdf G u - u) := by
    rw [lowerLayerInt_apply, lowerLayerInt_apply, ← integral_sub hint_G hint_F]
    exact setIntegral_congr_fun measurableSet_Ioo hq_congr
  have hiic : Set.Iic p = Set.Iio 0 ∪ Set.Icc 0 p := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun h ↦ (lt_or_ge x 0).imp id fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.le.trans hp.1.le) And.right⟩
  have hzero_neg : ∀ x ∈ Set.Iio (0 : ℝ), G x - F x = 0 := fun x hx ↦ by
    rw [hG_neg x hx, hF_val x, ite_eq_left (Set.mem_Iio.mp hx), sub_self]
  have hint_GF : IntegrableOn (fun x ↦ G x - F x) (Set.Iic p) := by
    rw [← hFp]
    exact (hF_low.integrableOn_sub_Iic hG_low hp).neg.congr_fun
      (fun x _ ↦ by simp [Pi.neg_apply]) measurableSet_Iic
  have hint_GF_icc : IntegrableOn (fun x ↦ G x - F x) (Set.Icc 0 p) :=
    hint_GF.mono_set fun _ h ↦ h.2
  have hc_congr : ∀ u ∈ Set.Ioo 0 p, G u - F u = G u - u := fun u hu ↦ by
    rw [hF_val u, ite_eq_right (not_lt.mpr hu.1.le), ite_eq_left (hu.2.trans hp.2).le]
  have hint_c : IntegrableOn (fun u ↦ G u - u) (Set.Ioo 0 p) :=
    (hint_GF_icc.mono_set Set.Ioo_subset_Icc_self).congr_fun hc_congr measurableSet_Ioo
  have hcdf_int : ∫ x in Set.Iic (genInvCdf F p), (G x - F x) =
      ∫ u in Set.Ioo 0 p, (G u - u) := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 p) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iio.mp h1).not_ge h2.1
    rw [hFp, hiic, setIntegral_union hdisj measurableSet_Icc
        (hint_GF.mono_set fun _ h ↦ (Set.mem_Iio.mp h).le.trans hp.1.le) hint_GF_icc,
      setIntegral_eq_zero_of_forall_eq_zero hzero_neg, zero_add, integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hc_congr
  rw [vervaatProcess_apply, hlow, hcdf_int, ← integral_add hint_q hint_c]

/-- At `p = 0`, the uniform Vervaat process vanishes for every cumulative distribution function `G`
vanishing on `(-∞, 0)`. -/
theorem vervaatProcess_uniform_zero {G : ℝ → ℝ} (hG_neg : ∀ x < 0, G x = 0) :
    let F : ℝ → ℝ := cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
    vervaatProcess F G 0 = 0 := by
  intro F
  have hF_eq : F = cdf ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1)) := by simp [F]
  rw [vervaatProcess_apply, lowerLayerInt_zero, lowerLayerInt_zero, sub_self, zero_add,
    (isCdf_cdf _).genInvCdf_of_nonpos le_rfl, setIntegral_congr_set Iio_ae_eq_Iic.symm]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [hG_neg x hx, hF_eq, cdf_uniform_Icc zero_lt_one x, ite_eq_left (Set.mem_Iio.mp hx),
      sub_self]

/-- For $U[0,1]$ and $U[0,2]$, the full-line integral of `F - G` equals
`1 / 2 = ∫ u in Set.Ioo 0 1, (G⁻¹ u - F⁻¹ u)`, whereas truncating to
`[F⁻¹(0), F⁻¹(1)] = [0, 1]` gives `1 / 4 ≠ 1 / 2`. -/
theorem uniform_counterexample_endpoint_integral :
    let F : ℝ → ℝ := cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
    let G : ℝ → ℝ := cdf ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 2))
    genInvCdf F 0 = 0 ∧
      genInvCdf F 1 = 1 ∧
      (∫ u in Set.Ioo (0 : ℝ) 1, (genInvCdf G u - genInvCdf F u)) = 1 / 2 ∧
      (∫ x : ℝ, (F x - G x)) = 1 / 2 ∧
      (∫ x in genInvCdf F 0..genInvCdf F 1, (F x - G x)) = 1 / 4 ∧
      (∫ x in genInvCdf F 0..genInvCdf F 1, (F x - G x)) ≠
        ∫ u in Set.Ioo (0 : ℝ) 1, (genInvCdf G u - genInvCdf F u) := by
  intro F G
  have hF_eq : F = cdf ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1)) := by simp [F]
  have hG_eq : G = cdf ((ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 2)) := by simp [G]
  have hF_val (x : ℝ) : F x = if x < 0 then 0 else if x ≤ 1 then x else 1 := by
    rw [hF_eq, cdf_uniform_Icc zero_lt_one x]; simp
  have hG_val (x : ℝ) : G x = if x < 0 then 0 else if x ≤ 2 then x / 2 else 1 := by
    rw [hG_eq, cdf_uniform_Icc zero_lt_two x]
  have hF0 : genInvCdf F 0 = 0 := (isCdf_cdf _).genInvCdf_of_nonpos le_rfl
  have hF1 : genInvCdf F 1 = 1 := by
    rw [genInvCdf_apply]
    have hset : {x : ℝ | 1 ≤ F x} = Set.Ici 1 := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_Ici, hF_val x]
      split_ifs with h0 h1
      · exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd (h.trans_lt h0) (by norm_num)⟩
      · exact ⟨fun h ↦ h, fun h ↦ h⟩
      · push Not at h1; exact ⟨fun _ ↦ h1.le, fun _ ↦ le_rfl⟩
    rw [hset, csInf_Ici]
  have hq : ∫ u in Set.Ioo (0 : ℝ) 1, (genInvCdf G u - genInvCdf F u) = 1 / 2 := by
    have hc : ∫ u in Set.Ioo (0 : ℝ) 1, (genInvCdf G u - genInvCdf F u) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hG_eq, hF_eq, genInvCdf_uniform_Icc zero_lt_two hu,
          genInvCdf_uniform_Icc zero_lt_one hu]; ring
    rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  have htrunc : ∫ x in (0 : ℝ)..1, (F x - G x) = 1 / 4 := by
    have hc : ∫ x in (0 : ℝ)..1, (F x - G x) = ∫ x in (0 : ℝ)..1, (x / 2) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [hF_val x, hG_val x, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2,
          ite_eq_right (not_lt.mpr hx.1), ite_eq_left (by linarith [hx.2])]; ring
    rw [hc, intervalIntegral.integral_div, integral_id]; norm_num
  have hfull : ∫ x : ℝ, (F x - G x) = 1 / 2 := by
    have hsupp : ∀ x ∉ Set.Ioc (0 : ℝ) 2, F x - G x = 0 := by
      intro x hx; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx0 | hx2
      · rcases hx0.lt_or_eq with hlt | rfl
        · rw [hF_val x, hG_val x, ite_eq_left hlt, ite_eq_left hlt, sub_self]
        · rw [hF_val 0, hG_val 0]; norm_num
      · rw [hF_val x, hG_val x, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith), sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have h12 : ∫ x in (1 : ℝ)..2, (F x - G x) = 1 / 4 := by
      have hc : ∫ x in (1 : ℝ)..2, (F x - G x) = ∫ x in (1 : ℝ)..2, (1 - x / 2) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
          rw [hF_val x, hG_val x, ite_eq_right (by linarith [hx.1]),
            ite_eq_right (not_le.mpr hx.1), ite_eq_right (by linarith [hx.1]), ite_eq_left hx.2])
      have hdiv : IntervalIntegrable (fun x : ℝ ↦ x / 2) volume 1 2 :=
        (continuous_id.div_const 2).intervalIntegrable 1 2
      rw [hc, intervalIntegral.integral_sub intervalIntegrable_const hdiv,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]; norm_num
    have hint1 : IntervalIntegrable (fun x ↦ F x - G x) volume 0 1 :=
      (intervalIntegrable_of_isCdf (isCdf_cdf _) 0 1).sub
        (intervalIntegrable_of_isCdf (isCdf_cdf _) 0 1)
    have hint2 : IntervalIntegrable (fun x ↦ F x - G x) volume 1 2 :=
      (intervalIntegrable_of_isCdf (isCdf_cdf _) 1 2).sub
        (intervalIntegrable_of_isCdf (isCdf_cdf _) 1 2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, htrunc, h12]; norm_num
  rw [hF0, hF1]
  exact ⟨rfl, rfl, hq, hfull, htrunc, by linarith⟩

/-- Counterexample to the printed upper-tail limits $\int_p^1$ on the left-hand side of
`\eqref{qq-1lower}`: for $F \sim U[0, 1]$, $G \sim U[0, 2]$, and $p = 1 / 2$, both $F$ and $G$
belong to $\mathcal{F}^-_1$, the right-hand side of `\eqref{qq-1lower}` equals
$\int_0^{1/2} (G^{-1}(u) - F^{-1}(u))\,\mathrm{d}u = 1 / 8$, whereas
$\int_{1/2}^1 (G^{-1}(u) - F^{-1}(u))\,\mathrm{d}u = 3 / 8 \neq 1 / 8$. -/
theorem qq_1lower_integral_limit_counterexample :
    let F : ℝ → ℝ := cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
    let G : ℝ → ℝ := cdf ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 2))
    let p : ℝ := 1 / 2
    let rhs : ℝ := p * (genInvCdf G p - genInvCdf F p) -
      (∫ x in Set.Iic (genInvCdf G p), G x) + ∫ x in Set.Iic (genInvCdf F p), F x
    IsLowerMomentCdf 1 F ∧
      IsLowerMomentCdf 1 G ∧
      (∫ u in Set.Ioo 0 p, (genInvCdf G u - genInvCdf F u)) = rhs ∧
      rhs = 1 / 8 ∧
      (∫ u in Set.Ioo p 1, (genInvCdf G u - genInvCdf F u)) = 3 / 8 ∧
      (∫ u in Set.Ioo p 1, (genInvCdf G u - genInvCdf F u)) ≠ rhs := by
  intro F G p rhs
  have hF_eq : F = cdf ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1)) := by simp [F]
  have hG_eq : G = cdf ((ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 2)) := by simp [G]
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  have hF_low : IsLowerMomentCdf 1 F :=
    isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one (isCdf_cdf _) fun x hx ↦ by
      rw [hF_eq, cdf_uniform_Icc zero_lt_one x, ite_eq_left hx]
  have hG_low : IsLowerMomentCdf 1 G :=
    isLowerMomentCdf_of_eq_zero_of_neg zero_lt_one (isCdf_cdf _) fun x hx ↦ by
      rw [hG_eq, cdf_uniform_Icc zero_lt_two x, ite_eq_left hx]
  have hlow_eq : (∫ u in Set.Ioo 0 p, (genInvCdf G u - genInvCdf F u)) = rhs := by
    rw [integral_sub ((isLowerMomentCdf_one_iff_integrableOn_Ioo hG_low.isCdf hp).mp hG_low)
        ((isLowerMomentCdf_one_iff_integrableOn_Ioo hF_low.isCdf hp).mp hF_low),
      ← lowerLayerInt_apply, ← lowerLayerInt_apply, hG_low.lowerLayerInt_eq_sub_setIntegral hp,
      hF_low.lowerLayerInt_eq_sub_setIntegral hp]
    dsimp only [rhs]; ring
  have hlow_val : (∫ u in Set.Ioo 0 p, (genInvCdf G u - genInvCdf F u)) = 1 / 8 := by
    have hc : (∫ u in Set.Ioo 0 p, (genInvCdf G u - genInvCdf F u)) = ∫ u in Set.Ioo 0 p, u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hp.2⟩
        rw [hG_eq, hF_eq, genInvCdf_uniform_Icc zero_lt_two hu01,
          genInvCdf_uniform_Icc zero_lt_one hu01]; ring
    rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.1.le, integral_id]
    norm_num [p]
  have hup_val : (∫ u in Set.Ioo p 1, (genInvCdf G u - genInvCdf F u)) = 3 / 8 := by
    have hc : (∫ u in Set.Ioo p 1, (genInvCdf G u - genInvCdf F u)) = ∫ u in Set.Ioo p 1, u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hu.1, hu.2⟩
        rw [hG_eq, hF_eq, genInvCdf_uniform_Icc zero_lt_two hu01,
          genInvCdf_uniform_Icc zero_lt_one hu01]; ring
    rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, integral_id]
    norm_num [p]
  exact ⟨hF_low, hG_low, hlow_eq, hlow_eq.symm.trans hlow_val, hup_val,
    by rw [hup_val, ← hlow_eq, hlow_val]; norm_num⟩

end UniformVervaatAndCounterexample

end Papers.arxiv_2501_17722
